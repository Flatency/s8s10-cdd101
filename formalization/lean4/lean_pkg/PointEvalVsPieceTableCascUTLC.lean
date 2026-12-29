/-!
# Sprint 68 — Track 68B4 (`s8s10-cdd101`):
# Unified Flat-Memoizer Barrier Against `CombShiftDAG(k)` / `CascUTLC_BF(k)`:
# `FusedDetLCRangeTable` (Coalesce ON & OFF), `PointEvalMemo`, 1-Bit `TopSignMemo`,
# Explicit `PAHomeo` Breakpoints, & Thompson-`F` Tree-Pair Diagrams (`TPD`)
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses depend on ZERO foundational
   assumptions).
### Headline Theorems Proved
1. **`combShiftDAG_closed_form_orbit_and_bumps`**:
   On `combShiftDAG k` (`6 * k + 7` Thompson-`F` `BF`-mode gates, well-formed `DAGWF`):
   - `B_k = evalDAG (combShiftDAG k) (combGate k k)` is an exact `2^k`-bump comb
     supported on `(1, 1 + 2^{k+1}]` with `B_k(x) ≥ x` everywhere and localized bumps
     on `(1 + 2m, 3 + 2m]` for all `m < 2^k`.
   - `F_0 = evalDAG (combShiftDAG k) (stepGate k)` advances `orbitPt m := 2m + 3 - 2^{-(m+1)}`
     to `orbitPt (m + 1)` for every `m < 2^k`.
   - `F_k = evalDAG (combShiftDAG k) (iterGate k k)` maps `5/2 = orbitPt 0 ↦ orbitPt (2^k)`,
     fixes odd integers up to shift `+ 2^{k+1}`, and pushes every even integer `2m + 2`
     (`m < 2^k`) strictly above `2m + 2 + 2^{k+1}` by at least `+1/2`.
2. **`combShiftDAG_rangeTable_exp_lower_bound` (Paradigm a)**:
   On `Q = 1` root query `(iterGate k k, 5/2)`, `FusedDetLCRangeTable` incurs `≥ 2^k`
   entries at BOTH `stepGate k` and `combGate k k` (coalescing OFF) AND for ANY sound
   coalesced affine table covering the visited orbit points (coalescing ON, including
   dyadic coalescing and arbitrary sound piecewise-affine merging!).
3. **`combShiftDAG_pointEvalMemo_exp_lower_bound` & `combShiftDAG_topSignMemo_exp_lower_bound` (Paradigm b)**:
   - Pure canonical `PointEvalMemo` (`(gate, canonDyad x) ↦ out`) incurs `≥ 2^k` distinct
     `(stepGate k, [x]_Eqv)` misses AND `≥ 2^k` distinct `(combGate k k, [x]_Eqv)` misses.
   - Even 1-bit `TopSignMemo` (`g(x) ≥ θ`, with `O(1)` `lift`-peeling and `genx`/`genX`
     inverse threshold propagation) incurs `≥ 2^k - 1` intermediate `PointEvalMemo` misses
     PLUS `≥ 1` leaf `TopSignMemo` miss = `≥ 2^k` total distinct `(stepGate k, x)` misses
     for EVERY threshold `θ > 0` (including `θ = 1`)!
4. **`combShiftDAG_paHomeo_and_tpd_exp_lower_bound` (Paradigm c)**:
   For EVERY `k ≥ 1` and ALL THREE gates `B_k`, `F_0`, AND `F_k`, EVERY sound `PAHomeo`
   has `≥ 2^k` affine pieces (`≥ 2^k - 1` interior breakpoints) and EVERY valid Thompson-`F`
   Tree-Pair Diagram (`TPD`) has `≥ 2^k` leaves!
5. **`theorem_cascUTLC_defeats_all_flat_memoizers` & `∅`-Assumption `by decide +kernel` Witnesses (`k = 3, 4`)**.
-/

namespace S8S10.PointEvalVsPieceTableCascUTLC

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad`, Canonical `canonDyad`,
--            Monotone `DyadHomeo`, & Constructive List/Arithmetic Helpers
-- =============================================================================

structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def three : Dyad := ⟨3, 0⟩
def negOne : Dyad := ⟨-1, 0⟩
def halfOne : Dyad := ⟨1, 1⟩
def threeHalves : Dyad := ⟨3, 1⟩
def fiveHalves : Dyad := ⟨5, 1⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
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
theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega
theorem ofNat_pow2 (e : Nat) : Int.ofNat (2 ^ e) = (2 ^ e : Int) := by
  induction e with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.pow_succ, ← ih]; rfl
theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with | inl _ => omega | inr _ => omega
theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega
theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega
def leb (a b : Dyad) : Bool :=
  if a.exp = b.exp then decide (a.num ≤ b.num)
  else if a.exp < b.exp then decide (a.num * Int.ofNat (2 ^ (b.exp - a.exp)) ≤ b.num)
  else decide (a.num ≤ b.num * Int.ofNat (2 ^ (a.exp - b.exp)))
def ltb (a b : Dyad) : Bool :=
  if a.exp = b.exp then decide (a.num < b.num)
  else if a.exp < b.exp then decide (a.num * Int.ofNat (2 ^ (b.exp - a.exp)) < b.num)
  else decide (a.num < b.num * Int.ofNat (2 ^ (a.exp - b.exp)))
def eqvb (a b : Dyad) : Bool :=
  if a.exp = b.exp then decide (a.num = b.num)
  else if a.exp < b.exp then decide (a.num * Int.ofNat (2 ^ (b.exp - a.exp)) = b.num)
  else decide (a.num = b.num * Int.ofNat (2 ^ (a.exp - b.exp)))
private theorem pow2_split {e1 e2 : Nat} (h : e1 ≤ e2) :
    (2 ^ e2 : Int) = (2 ^ (e2 - e1) : Int) * (2 ^ e1 : Int) := by
  rw [← Int.pow_add]; congr 1; omega
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb Le
  by_cases he : a.exp = b.exp
  · simp only [he, ite_true, decide_eq_true_iff]
    exact ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int b.exp)),
           int_mul_le_cancel_right_pos (pow2_pos_int b.exp)⟩
  · simp only [he, ite_false]
    by_cases hlt : a.exp < b.exp
    · simp only [hlt, ite_true, decide_eq_true_iff, ofNat_pow2]
      rw [pow2_split (Nat.le_of_lt hlt), ← Int.mul_assoc]
      exact ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int a.exp)),
             int_mul_le_cancel_right_pos (pow2_pos_int a.exp)⟩
    · simp only [hlt, ite_false, decide_eq_true_iff, ofNat_pow2]
      rw [pow2_split (by omega : b.exp ≤ a.exp), ← Int.mul_assoc]
      exact ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int b.exp)),
             int_mul_le_cancel_right_pos (pow2_pos_int b.exp)⟩
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb Lt
  by_cases he : a.exp = b.exp
  · simp only [he, ite_true, decide_eq_true_iff]
    exact ⟨fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int b.exp),
           int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)⟩
  · simp only [he, ite_false]
    by_cases hlt : a.exp < b.exp
    · simp only [hlt, ite_true, decide_eq_true_iff, ofNat_pow2]
      rw [pow2_split (Nat.le_of_lt hlt), ← Int.mul_assoc]
      exact ⟨fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int a.exp),
             int_mul_lt_cancel_right_pos (pow2_pos_int a.exp)⟩
    · simp only [hlt, ite_false, decide_eq_true_iff, ofNat_pow2]
      rw [pow2_split (by omega : b.exp ≤ a.exp), ← Int.mul_assoc]
      exact ⟨fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int b.exp),
             int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)⟩
theorem eqvb_true_iff {a b : Dyad} : eqvb a b = true ↔ Eqv a b := by
  unfold eqvb Eqv
  by_cases he : a.exp = b.exp
  · simp only [he, ite_true, decide_eq_true_iff]
    exact ⟨fun h => by rw [h], int_mul_cancel_right_pos (pow2_pos_int b.exp)⟩
  · simp only [he, ite_false]
    by_cases hlt : a.exp < b.exp
    · simp only [hlt, ite_true, decide_eq_true_iff, ofNat_pow2]
      rw [pow2_split (Nat.le_of_lt hlt), ← Int.mul_assoc]
      exact ⟨fun h => by rw [h], int_mul_cancel_right_pos (pow2_pos_int a.exp)⟩
    · simp only [hlt, ite_false, decide_eq_true_iff, ofNat_pow2]
      rw [pow2_split (by omega : b.exp ≤ a.exp), ← Int.mul_assoc]
      exact ⟨fun h => by rw [h], int_mul_cancel_right_pos (pow2_pos_int b.exp)⟩
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  have h : leb a b = false ↔ ¬ Le a b := by
    cases hb : leb a b <;> simp [← leb_true_iff, hb]
  rw [h]; unfold Le Lt; exact Int.not_le
theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by
  have h : ltb a b = false ↔ ¬ Lt a b := by
    cases hb : ltb a b <;> simp [← ltb_true_iff, hb]
  rw [h]; unfold Le Lt; exact Int.not_lt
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
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem ne_eqv_of_lt {a b : Dyad} (h : Lt a b) : ¬ Eqv a b := by unfold Lt at h; unfold Eqv; omega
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
def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def addAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * Int.ofNat (2 ^ (b.exp - a.exp)) + b.num, b.exp⟩
  else ⟨a.num + b.num * Int.ofNat (2 ^ (a.exp - b.exp)), a.exp⟩
def subAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * Int.ofNat (2 ^ (b.exp - a.exp)) - b.num, b.exp⟩
  else ⟨a.num - b.num * Int.ofNat (2 ^ (a.exp - b.exp)), a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + Int.ofNat (2 ^ a.exp), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - Int.ofNat (2 ^ a.exp), a.exp⟩
def addNat (n : Nat) (a : Dyad) : Dyad := ⟨a.num + (n : Int) * (2 ^ a.exp : Int), a.exp⟩
def subNat (a : Dyad) (n : Nat) : Dyad := ⟨a.num - (n : Int) * (2 ^ a.exp : Int), a.exp⟩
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
    else ⟨a.num * Int.ofNat (2 ^ (k - a.exp)), 0⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩

/-- Constructive canonicalization of dyadic rationals (`canonDyad a = canonDyad b ↔ Eqv a b`). -/
def stripPow2 : Nat → Int → Dyad
  | 0, n => ⟨n, 0⟩
  | e + 1, n => if n % 2 = 0 then stripPow2 e (n / 2) else ⟨n, e + 1⟩
def canonDyad (d : Dyad) : Dyad :=
  if d.num = 0 then ⟨0, 0⟩ else stripPow2 d.exp d.num
theorem stripPow2_eqv : ∀ (e : Nat) (n : Int), Eqv (stripPow2 e n) ⟨n, e⟩
  | 0, _ => eqv_refl _
  | e + 1, n => by
    unfold stripPow2
    by_cases h2 : n % 2 = 0
    · simp only [h2, ite_true]
      have ih := stripPow2_eqv e (n / 2)
      have hstep : Eqv ⟨n / 2, e⟩ ⟨n, e + 1⟩ := by
        unfold Eqv; dsimp only; rw [Int.pow_succ]
        have hdiv : n / 2 * 2 = n := by omega
        calc (n / 2) * ((2 ^ e : Int) * 2) = (n / 2 * 2) * (2 ^ e : Int) := by ac_rfl
          _ = n * (2 ^ e : Int) := by rw [hdiv]
      exact eqv_trans ih hstep
    · simp only [h2, ite_false]; exact eqv_refl _
theorem stripPow2_reduced : ∀ (e : Nat) (n : Int), n ≠ 0 →
    (stripPow2 e n).num ≠ 0 ∧ ((stripPow2 e n).exp = 0 ∨ (stripPow2 e n).num % 2 ≠ 0)
  | 0, n, hn => ⟨hn, Or.inl rfl⟩
  | e + 1, n, hn => by
    unfold stripPow2
    by_cases h2 : n % 2 = 0
    · simp only [h2, ite_true]
      exact stripPow2_reduced e (n / 2) (by omega)
    · simp only [h2, ite_false]
      exact ⟨hn, Or.inr h2⟩
theorem canonDyad_eqv (d : Dyad) : Eqv (canonDyad d) d := by
  unfold canonDyad
  by_cases h0 : d.num = 0
  · simp only [h0, ite_true, Eqv]; simp
  · simp only [h0, ite_false]; exact stripPow2_eqv d.exp d.num
theorem canonDyad_reduced (d : Dyad) :
    (canonDyad d).num = 0 ∧ (canonDyad d).exp = 0 ∨
    ((canonDyad d).num ≠ 0 ∧ ((canonDyad d).exp = 0 ∨ (canonDyad d).num % 2 ≠ 0)) := by
  unfold canonDyad
  by_cases h0 : d.num = 0
  · simp only [h0, ite_true]; exact Or.inl ⟨trivial, trivial⟩
  · simp only [h0, ite_false]; exact Or.inr (stripPow2_reduced d.exp d.num h0)
private theorem int_mul_pow2_pos_mod2 (x : Int) (k : Nat) (hk : 0 < k) :
    (x * (2 ^ k : Int)) % 2 = 0 := by
  cases k with
  | zero => exact False.elim (by omega)
  | succ k' =>
    rw [Int.pow_succ, ← Int.mul_assoc]; omega
private theorem canon_exp_not_lt {a b : Dyad} (hce : Eqv a b) (hlt : a.exp < b.exp)
    (hbRed : b.exp = 0 ∨ b.num % 2 ≠ 0) : False := by
  have hbOdd : b.num % 2 ≠ 0 := by cases hbRed with | inl hz => omega | inr ho => exact ho
  unfold Eqv at hce
  rw [pow2_split (Nat.le_of_lt hlt), ← Int.mul_assoc] at hce
  have hnum := int_mul_cancel_right_pos (pow2_pos_int a.exp) hce
  have hmod := int_mul_pow2_pos_mod2 a.num (b.exp - a.exp) (by omega)
  rw [hnum] at hmod; exact hbOdd hmod
theorem canonDyad_eq_of_eqv {a b : Dyad} (h : Eqv a b) : canonDyad a = canonDyad b := by
  have hce : Eqv (canonDyad a) (canonDyad b) :=
    eqv_trans (canonDyad_eqv a) (eqv_trans h (eqv_symm (canonDyad_eqv b)))
  rcases canonDyad_reduced a with ⟨ha0, hae⟩ | ⟨haNe, haRed⟩
  · rcases canonDyad_reduced b with ⟨hb0, hbe⟩ | ⟨hbNe, _⟩
    · cases ca : canonDyad a; cases cb : canonDyad b
      rw [ca] at ha0 hae; rw [cb] at hb0 hbe; dsimp only at ha0 hae hb0 hbe; subst ha0; subst hae; subst hb0; subst hbe; rfl
    · unfold Eqv at hce; rw [ha0, Int.zero_mul] at hce
      have hp := pow2_pos_int (canonDyad a).exp
      cases Int.mul_eq_zero.mp hce.symm with | inl hz => exact False.elim (hbNe hz) | inr hz => omega
  · rcases canonDyad_reduced b with ⟨hb0, _⟩ | ⟨hbNe, hbRed⟩
    · unfold Eqv at hce; rw [hb0, Int.zero_mul] at hce
      have hp := pow2_pos_int (canonDyad b).exp
      cases Int.mul_eq_zero.mp hce with | inl hz => exact False.elim (haNe hz) | inr hz => omega
    · have hexp : (canonDyad a).exp = (canonDyad b).exp := by
        by_cases h1 : (canonDyad a).exp < (canonDyad b).exp
        · exact False.elim (canon_exp_not_lt hce h1 hbRed)
        · by_cases h2 : (canonDyad b).exp < (canonDyad a).exp
          · exact False.elim (canon_exp_not_lt (eqv_symm hce) h2 haRed)
          · omega
      unfold Eqv at hce; rw [hexp] at hce
      have hnum := int_mul_cancel_right_pos (pow2_pos_int (canonDyad b).exp) hce
      cases ca : canonDyad a; cases cb : canonDyad b
      rw [ca, cb] at hnum hexp; dsimp only at hnum hexp; subst hnum; subst hexp; rfl
theorem canonDyad_eq_iff (a b : Dyad) : canonDyad a = canonDyad b ↔ Eqv a b :=
  ⟨fun h => eqv_trans (eqv_symm (canonDyad_eqv a)) (by rw [h]; exact canonDyad_eqv b),
   canonDyad_eq_of_eqv⟩
theorem addAlign_eqv_add (a b : Dyad) : Eqv (addAlign a b) (add a b) := by
  unfold addAlign add Eqv
  by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true, ofNat_pow2]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false, ofNat_pow2]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by
      rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int),
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]
theorem subAlign_eqv_sub (a b : Dyad) : Eqv (subAlign a b) (sub a b) := by
  unfold subAlign sub Eqv
  by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true, ofNat_pow2]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false, ofNat_pow2]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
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
      have hpow : (2 ^ a.exp : Int) = (2 ^ k : Int) * (2 ^ (a.exp - k) : Int) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow, Int.mul_assoc]
    · simp only [h, ite_false, ofNat_pow2]
      have hpow : (2 ^ k : Int) = (2 ^ (k - a.exp) : Int) * (2 ^ a.exp : Int) := by
        rw [← Int.pow_add]; congr 1; omega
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
theorem sub_add_right_cancel (a b c : Dyad) : Eqv (sub (add a c) (add b c)) (sub a b) := by
  unfold Eqv sub add; dsimp only
  simp only [Int.pow_add, Int.sub_mul, Int.add_mul]
  have t1 : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) =
            a.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int))) := by ac_rfl
  have t2 : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) =
            b.num * (2 ^ a.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int))) := by ac_rfl
  have t3 : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) =
            c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := by ac_rfl
  rw [t1, t2, t3]; omega
theorem add_lt_iff_lt_sub {a b c : Dyad} : Lt a (add b c) ↔ Lt (sub a c) b := by
  unfold Lt add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by ac_rfl
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by ac_rfl
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_le_iff_le_sub {a b c : Dyad} : Le (add b c) a ↔ Le b (sub a c) := by
  unfold Le add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by ac_rfl
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by ac_rfl
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  simp only [Eqv, dbl] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne, ofNat_pow2] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne, ofNat_pow2] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem addNat_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (addNat n a) (addNat n b) := by
  simp only [Eqv, addNat] at h ⊢
  rw [Int.add_mul, Int.add_mul, h]
  have e : (n : Int) * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = (n : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
  rw [e]
theorem subNat_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (subNat a n) (subNat b n) := by
  simp only [Eqv, subNat] at h ⊢
  rw [Int.sub_mul, Int.sub_mul, h]
  have e : (n : Int) * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = (n : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
  rw [e]
theorem addNat_addNat (n1 n2 : Nat) (a : Dyad) :
    Eqv (addNat n2 (addNat n1 a)) (addNat (n1 + n2) a) := by
  unfold Eqv addNat; dsimp only; congr 1
  have hcast : ((n1 + n2 : Nat) : Int) = (n1 : Int) + (n2 : Int) := Int.natCast_add n1 n2
  rw [hcast, Int.add_mul]; omega
theorem subNat_subNat (n1 n2 : Nat) (a : Dyad) :
    Eqv (subNat (subNat a n1) n2) (subNat a (n1 + n2)) := by
  unfold Eqv subNat; dsimp only; congr 1
  have hcast : ((n1 + n2 : Nat) : Int) = (n1 : Int) + (n2 : Int) := Int.natCast_add n1 n2
  rw [hcast, Int.add_mul]; omega
theorem addNat_subNat_cancel (n : Nat) (a : Dyad) : Eqv (addNat n (subNat a n)) a := by
  unfold Eqv addNat subNat; dsimp only; congr 1; omega
theorem subNat_addNat_cancel (n : Nat) (a : Dyad) : Eqv (subNat (addNat n a) n) a := by
  unfold Eqv addNat subNat; dsimp only; congr 1; omega
theorem addOne_eqv_addNat1 (a : Dyad) : Eqv (addOne a) (addNat 1 a) := by
  unfold Eqv addOne addNat; dsimp only; simp
theorem subOne_eqv_subNat1 (a : Dyad) : Eqv (subOne a) (subNat a 1) := by
  unfold Eqv subOne subNat; dsimp only; simp
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by
  unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by
  unfold Eqv subOne sub one; dsimp only; simp
theorem half_le_half {a b : Dyad} : Le (half a) (half b) ↔ Le a b := by
  unfold Le half; dsimp only; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_le_cancel_right_pos (by decide), fun h => Int.mul_le_mul_of_nonneg_right h (by decide)⟩
theorem dbl_le_dbl {a b : Dyad} : Le (dbl a) (dbl b) ↔ Le a b := by
  unfold Le dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem addOne_le_addOne {a b : Dyad} : Le (addOne a) (addOne b) ↔ Le a b := by
  unfold Le addOne; dsimp only; simp only [ofNat_pow2]
  rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem subOne_le_subOne {a b : Dyad} : Le (subOne a) (subOne b) ↔ Le a b := by
  unfold Le subOne; dsimp only; simp only [ofNat_pow2]
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem addNat_le_addNat (n : Nat) {a b : Dyad} : Le (addNat n a) (addNat n b) ↔ Le a b := by
  unfold Le addNat; dsimp only; rw [Int.add_mul, Int.add_mul]
  have e : (n : Int) * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = (n : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
  rw [e]; exact ⟨fun h => by omega, fun h => by omega⟩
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
    have e1 : a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) := by ac_rfl
    have e2 : b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) := by ac_rfl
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
    have e1 : a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) := by ac_rfl
    have e2 : b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) := by ac_rfl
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
-- Monotone Dyadic Thompson-`F` Homeomorphisms (`DyadHomeo`)
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

namespace DyadHomeo

def Mono (h : DyadHomeo) : Prop :=
  ∀ {x y : Dyad}, Dyad.Le x y → Dyad.Le (h.fwd x) (h.fwd y)
def id : DyadHomeo where
  fwd x := x
  congr h := h
def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)
private theorem leb_eq_of_eqv {x y t : Dyad} (hxy : Dyad.Eqv x y) : Dyad.leb x t = Dyad.leb y t := by
  cases hx : Dyad.leb x t <;> cases hy : Dyad.leb y t
  · rfl
  · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
      ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
  · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
      ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
  · rfl
def genxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def genXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def genx : DyadHomeo where
  fwd := genxFwd
  congr {x y} hxy := by
    unfold genxFwd; rw [leb_eq_of_eqv hxy]; cases Dyad.leb y Dyad.one
    · exact Dyad.addOne_congr hxy
    · exact Dyad.dbl_congr hxy
def genX : DyadHomeo where
  fwd := genXFwd
  congr {x y} hxy := by
    unfold genXFwd; rw [leb_eq_of_eqv hxy]; cases Dyad.leb y Dyad.two
    · exact Dyad.subOne_congr hxy
    · exact Dyad.half_congr hxy
def lift (h : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (h.fwd (Dyad.subOne x))
  congr {x y} hxy := by
    rw [leb_eq_of_eqv hxy]; cases Dyad.leb y Dyad.one
    · exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))
    · exact hxy
def betaFreeBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX
theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx genxFwd; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx genxFwd; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX genXFwd; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX genXFwd; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_ge_two {x : Dyad} (h : Dyad.Le Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  cases h2 : Dyad.leb x Dyad.two with
  | false => exact genX_of_gt_two (Dyad.leb_false_iff.mp h2)
  | true =>
    have hle := Dyad.leb_true_iff.mp h2
    refine Dyad.eqv_trans (genX_of_le_two hle) ?_
    simp only [Dyad.Eqv, Dyad.Le, Dyad.two, Dyad.half, Dyad.subOne, Dyad.ofNat_pow2] at h hle ⊢
    rw [Int.pow_succ]
    have hx2 : x.num = 2 * (2 ^ x.exp : Int) := by omega
    rw [hx2]
    have hdiff : 2 * (2 ^ x.exp : Int) - (2 ^ x.exp : Int) = (2 ^ x.exp : Int) := by omega
    rw [hdiff]; ac_rfl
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
theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genX.fwd (genx.fwd x)) x := by
  cases hx : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.leb_true_iff.mp hx
    have h1 := genx_of_le_one hx1
    have hd2 : Dyad.Le (Dyad.dbl x) Dyad.two := by simp only [Dyad.Le, Dyad.dbl, Dyad.one, Dyad.two] at hx1 ⊢; omega
    exact Dyad.eqv_trans (genX.congr h1) (Dyad.eqv_trans (genX_of_le_two hd2)
      (by simp only [Dyad.Eqv, Dyad.half, Dyad.dbl]; rw [Int.pow_succ]; ac_rfl))
  | false =>
    have hx1 := Dyad.leb_false_iff.mp hx
    have h1 := genx_of_gt_one hx1
    have ha2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      simp only [Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two, Dyad.ofNat_pow2] at hx1 ⊢; omega
    exact Dyad.eqv_trans (genX.congr h1) (Dyad.eqv_trans (genX_of_gt_two ha2)
      (by simp only [Dyad.Eqv, Dyad.subOne, Dyad.addOne, Dyad.ofNat_pow2]; congr 1; omega))
theorem genX_genx_cancel (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases hx : Dyad.leb x Dyad.two with
  | true =>
    have hx2 := Dyad.leb_true_iff.mp hx
    have h1 := genX_of_le_two hx2
    have hh1 : Dyad.Le (Dyad.half x) Dyad.one := by
      simp only [Dyad.Le, Dyad.half, Dyad.one, Dyad.two] at hx2 ⊢; rw [Int.pow_succ]; omega
    exact Dyad.eqv_trans (genx.congr h1) (Dyad.eqv_trans (genx_of_le_one hh1)
      (by simp only [Dyad.Eqv, Dyad.dbl, Dyad.half]; rw [Int.pow_succ]; ac_rfl))
  | false =>
    have hx2 := Dyad.leb_false_iff.mp hx
    have h1 := genX_of_gt_two hx2
    have hs1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      simp only [Dyad.Lt, Dyad.subOne, Dyad.one, Dyad.two, Dyad.ofNat_pow2] at hx2 ⊢; omega
    exact Dyad.eqv_trans (genx.congr h1) (Dyad.eqv_trans (genx_of_gt_one hs1)
      (by simp only [Dyad.Eqv, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2]; congr 1; omega))
theorem genx_mono : Mono genx := by
  intro x y hxy
  cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
  · exact (Dyad.le_congr (genx_of_gt_one (Dyad.leb_false_iff.mp hx)) (genx_of_gt_one (Dyad.leb_false_iff.mp hy))).mpr (Dyad.addOne_le_addOne.mpr hxy)
  · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) hxy) (Dyad.leb_true_iff.mp hy)))
  · have hx1 := Dyad.leb_true_iff.mp hx; have hy1 := Dyad.leb_false_iff.mp hy
    have hd : Dyad.Le (Dyad.dbl x) Dyad.two := by simp only [Dyad.Le, Dyad.dbl, Dyad.one, Dyad.two] at hx1 ⊢; omega
    have ha : Dyad.Le Dyad.two (Dyad.addOne y) := by simp only [Dyad.Le, Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two, Dyad.ofNat_pow2] at hy1 ⊢; omega
    exact (Dyad.le_congr (genx_of_le_one hx1) (genx_of_gt_one hy1)).mpr (Dyad.le_trans hd ha)
  · exact (Dyad.le_congr (genx_of_le_one (Dyad.leb_true_iff.mp hx)) (genx_of_le_one (Dyad.leb_true_iff.mp hy))).mpr (Dyad.dbl_le_dbl.mpr hxy)
theorem genX_mono : Mono genX := by
  intro x y hxy
  cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
  · exact (Dyad.le_congr (genX_of_gt_two (Dyad.leb_false_iff.mp hx)) (genX_of_gt_two (Dyad.leb_false_iff.mp hy))).mpr (Dyad.subOne_le_subOne.mpr hxy)
  · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) hxy) (Dyad.leb_true_iff.mp hy)))
  · have hx2 := Dyad.leb_true_iff.mp hx; have hy2 := Dyad.leb_false_iff.mp hy
    have hh : Dyad.Le (Dyad.half x) Dyad.one := by simp only [Dyad.Le, Dyad.half, Dyad.one, Dyad.two] at hx2 ⊢; rw [Int.pow_succ]; omega
    have hs : Dyad.Le Dyad.one (Dyad.subOne y) := by simp only [Dyad.Le, Dyad.Lt, Dyad.subOne, Dyad.one, Dyad.two, Dyad.ofNat_pow2] at hy2 ⊢; omega
    exact (Dyad.le_congr (genX_of_le_two hx2) (genX_of_gt_two hy2)).mpr (Dyad.le_trans hh hs)
  · exact (Dyad.le_congr (genX_of_le_two (Dyad.leb_true_iff.mp hx)) (genX_of_le_two (Dyad.leb_true_iff.mp hy))).mpr (Dyad.half_le_half.mpr hxy)
theorem genx_le_iff_le_genX (x θ : Dyad) : Dyad.Le θ (genx.fwd x) ↔ Dyad.Le (genX.fwd θ) x :=
  ⟨fun h => (Dyad.le_congr (Dyad.eqv_refl _) (genx_genX_cancel x)).mp (genX_mono h),
   fun h => (Dyad.le_congr (genX_genx_cancel θ) (Dyad.eqv_refl _)).mp (genx_mono h)⟩
theorem genX_le_iff_le_genx (x θ : Dyad) : Dyad.Le θ (genX.fwd x) ↔ Dyad.Le (genx.fwd θ) x :=
  ⟨fun h => (Dyad.le_congr (Dyad.eqv_refl _) (genX_genx_cancel x)).mp (genx_mono h),
   fun h => (Dyad.le_congr (genx_genX_cancel θ) (Dyad.eqv_refl _)).mp (genX_mono h)⟩
theorem lift_mono {u : DyadHomeo}
    (hpos : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero (u.fwd z))
    (hmono : Mono u) : Mono (lift u) := by
  intro x y hxy
  cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
  · exact (Dyad.le_congr (lift_of_gt_one u (Dyad.leb_false_iff.mp hx)) (lift_of_gt_one u (Dyad.leb_false_iff.mp hy))).mpr
      (Dyad.addOne_le_addOne.mpr (hmono (Dyad.subOne_le_subOne.mpr hxy)))
  · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) hxy) (Dyad.leb_true_iff.mp hy)))
  · have hx1 := Dyad.leb_true_iff.mp hx; have hy1 := Dyad.leb_false_iff.mp hy
    have hu := hpos (Dyad.subOne y) (by simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hy1 ⊢; omega)
    have h1a : Dyad.Le Dyad.one (Dyad.addOne (u.fwd (Dyad.subOne y))) := by
      simp only [Dyad.Le, Dyad.Lt, Dyad.zero, Dyad.one, Dyad.addOne, Dyad.ofNat_pow2] at hu ⊢; omega
    exact (Dyad.le_congr (lift_of_le_one u hx1) (lift_of_gt_one u hy1)).mpr (Dyad.le_trans hx1 h1a)
  · exact (Dyad.le_congr (lift_of_le_one u (Dyad.leb_true_iff.mp hx)) (lift_of_le_one u (Dyad.leb_true_iff.mp hy))).mpr hxy

end DyadHomeo

theorem genx_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (DyadHomeo.genx.fwd x) := by
  unfold DyadHomeo.genx DyadHomeo.genxFwd; dsimp only
  cases Dyad.leb x Dyad.one
  · simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.addOne, Dyad.ofNat_pow2] at hx ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  · simp only [ite_true, Dyad.Lt, Dyad.zero, Dyad.dbl] at hx ⊢; omega
theorem genX_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (DyadHomeo.genX.fwd x) := by
  unfold DyadHomeo.genX DyadHomeo.genXFwd; dsimp only
  cases h : Dyad.leb x Dyad.two
  · have h2 := Dyad.leb_false_iff.mp h
    simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.two, Dyad.subOne, Dyad.ofNat_pow2] at h2 ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  · simp only [ite_true, Dyad.Lt, Dyad.zero, Dyad.half] at hx ⊢; omega
theorem lift_pos {u : DyadHomeo} (hu : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (u.fwd y))
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((DyadHomeo.lift u).fwd x) := by
  unfold DyadHomeo.lift; dsimp only
  cases h : Dyad.leb x Dyad.one
  · have h1 := Dyad.leb_false_iff.mp h
    have hu_pos := hu (Dyad.subOne x) (by simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at h1 ⊢; omega)
    simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.addOne, Dyad.ofNat_pow2] at hu_pos ⊢
    have := Dyad.pow2_pos_int (u.fwd (Dyad.subOne x)).exp; omega
  · simp only [ite_true]; exact hx

-- =============================================================================
-- SECTION 1: Executable `CompDAG`, `CombShiftDAG(k)` (`6k + 7` Gates),
--            & Exact Closed-Form Bump/Orbit Semantics
-- =============================================================================

inductive DAGGate where
  | id
  | genx
  | genX
  | lift (u : Nat)
  | bfBridge (u : Nat)
  | cat (u v : Nat)
  deriving DecidableEq, Repr
def DAGWF (dag : List DAGGate) : Prop :=
  ∀ i : Nat, i < dag.length →
    match dag.getD i .id with
    | .id | .genx | .genX => True
    | .lift u | .bfBridge u => u < i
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
      | id | genx | genX => rfl
      | lift u | bfBridge u =>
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
    have hgate := hwf v hv; unfold evalDAGAux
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
    | cat u w =>
      rw [hg] at hgate
      exact ih w (Nat.lt_trans hgate.2 hv) (by omega) _ (ih u (Nat.lt_trans hgate.1 hv) (by omega) x hx)
theorem evalDAG_mono {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → DyadHomeo.Mono (evalDAGAux dag fuel v) := by
  intro fuel
  induction fuel with
  | zero => intro v _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf
    have hgate := hwf v hv; unfold evalDAGAux
    cases hg : dag.getD v .id with
    | id => dsimp only; intro _ _ h; exact h
    | genx => dsimp only; intro _ _ h; exact DyadHomeo.genx_mono h
    | genX => dsimp only; intro _ _ h; exact DyadHomeo.genX_mono h
    | lift u =>
      rw [hg] at hgate; dsimp only; intro x y hxy
      exact DyadHomeo.lift_mono
        (evalDAG_pos hwf f u (Nat.lt_trans hgate hv) (by omega))
        (ih u (Nat.lt_trans hgate hv) (by omega)) hxy
    | bfBridge u =>
      rw [hg] at hgate; dsimp only; intro x y hxy
      exact DyadHomeo.genX_mono (DyadHomeo.lift_mono
        (evalDAG_pos hwf f u (Nat.lt_trans hgate hv) (by omega))
        (ih u (Nat.lt_trans hgate hv) (by omega)) hxy)
    | cat u w =>
      rw [hg] at hgate; dsimp only; intro x y hxy
      exact ih w (Nat.lt_trans hgate.2 hv) (by omega) (ih u (Nat.lt_trans hgate.1 hv) (by omega) hxy)

/-- Helper to build indexed lists `[f 0, f 1, ..., f (n - 1)]`. -/
def buildListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | start, count + 1 => f start :: buildListAux f (start + 1) count
def buildList {α : Type} (f : Nat → α) (n : Nat) : List α := buildListAux f 0 n
theorem buildListAux_length {α : Type} (f : Nat → α) :
    ∀ (s n : Nat), (buildListAux f s n).length = n
  | _, 0 => rfl
  | s, n + 1 => by simp [buildListAux, buildListAux_length f (s + 1) n]
theorem buildList_length {α : Type} (f : Nat → α) (n : Nat) : (buildList f n).length = n :=
  buildListAux_length f 0 n
theorem buildListAux_getD {α : Type} (f : Nat → α) (d : α) :
    ∀ (s n i : Nat), i < n → (buildListAux f s n).getD i d = f (s + i)
  | _, 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | s, n + 1, 0, _ => by simp [buildListAux]
  | s, n + 1, i + 1, hi => by
    simp only [buildListAux, List.getD, List.getElem?_cons_succ]
    have h := buildListAux_getD f d (s + 1) n i (by omega)
    simp only [List.getD] at h; rw [h]; congr 1; omega
theorem buildList_getD {α : Type} (f : Nat → α) (d : α) (n i : Nat) (hi : i < n) :
    (buildList f n).getD i d = f i := by
  simpa [buildList, Nat.zero_add] using buildListAux_getD f d 0 n i hi

-- =============================================================================
-- `CombShiftDAG(k)` (`6 * k + 7` Gates): Exact Thompson-`F` Comb + Shift + Iter
-- =============================================================================

def xPowGate : Nat → Nat | 0 => 0 | j + 1 => 6 + 2 * j
def XPowGate : Nat → Nat | 0 => 1 | j + 1 => 7 + 2 * j
def combGate (k : Nat) : Nat → Nat | 0 => 4 | j + 1 => 6 + 2 * k + 3 * j + 2
def stepGate (k : Nat) : Nat := 6 + 5 * k
def iterGate (k : Nat) : Nat → Nat | 0 => stepGate k | j + 1 => stepGate k + j + 1
def combShiftGate (k i : Nat) : DAGGate :=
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
def combShiftDAG (k : Nat) : List DAGGate :=
  buildList (combShiftGate k) (6 * k + 7)
theorem combShiftDAG_length (k : Nat) : (combShiftDAG k).length = 6 * k + 7 :=
  buildList_length _ _
theorem xPowGate_lt_step (j : Nat) : xPowGate j ≤ 6 + 2 * j := by
  cases j <;> simp [xPowGate] <;> omega
theorem XPowGate_lt_step (j : Nat) : XPowGate j ≤ 7 + 2 * j := by
  cases j <;> simp [XPowGate] <;> omega
theorem combGate_lt_step (k j : Nat) (hj : j ≤ k) : combGate k j < 6 + 5 * k := by
  cases j <;> simp [combGate] <;> omega
theorem combShiftDAG_getD (k i : Nat) (hi : i < 6 * k + 7) :
    (combShiftDAG k).getD i .id = combShiftGate k i :=
  buildList_getD (combShiftGate k) .id (6 * k + 7) i hi
theorem combShiftDAG_wf (k : Nat) : DAGWF (combShiftDAG k) := by
  intro i hi; rw [combShiftDAG_length] at hi; rw [combShiftDAG_getD k i hi]; unfold combShiftGate
  by_cases h0 : i = 0; · simp [h0]
  by_cases h1 : i = 1; · simp [h1]
  by_cases h2 : i = 2; · simp [h2]
  by_cases h3 : i = 3; · simp [h3]
  by_cases h4 : i = 4; · simp [h4]
  by_cases h5 : i = 5; · simp [h5]
  simp only [h0, h1, h2, h3, h4, h5, ite_false]
  by_cases h6 : i < 6 + 2 * k
  · simp only [h6, ite_true]
    by_cases hp : (i - 6) % 2 = 0
    · simp only [hp, ite_true]
      have hlt : xPowGate ((i - 6) / 2) < i := by cases hdiv : (i - 6) / 2 <;> simp [xPowGate] <;> omega
      exact ⟨hlt, hlt⟩
    · simp only [hp, ite_false]
      have hlt : XPowGate ((i - 6) / 2) < i := by cases hdiv : (i - 6) / 2 <;> simp [XPowGate] <;> omega
      exact ⟨hlt, hlt⟩
  simp only [h6, ite_false]
  by_cases h7 : i < 6 + 5 * k
  · simp only [h7, ite_true]
    by_cases hr0 : (i - (6 + 2 * k)) % 3 = 0
    · simp only [hr0, ite_true]
      exact ⟨by simp [XPowGate]; omega, by cases hq : (i - (6 + 2 * k)) / 3 <;> simp [combGate] <;> omega⟩
    simp only [hr0, ite_false]
    by_cases hr1 : (i - (6 + 2 * k)) % 3 = 1
    · simp only [hr1, ite_true]; exact ⟨by omega, by simp [xPowGate]; omega⟩
    · simp only [hr1, ite_false]
      exact ⟨by cases hq : (i - (6 + 2 * k)) / 3 <;> simp [combGate] <;> omega, by omega⟩
  simp only [h7, ite_false]
  by_cases h8 : i = 6 + 5 * k
  · simp only [h8, ite_true]; exact ⟨combGate_lt_step k k (Nat.le_refl k), by omega⟩
  · simp only [h8, ite_false]
    have hlt : iterGate k (i - (6 + 5 * k + 1)) < i := by cases hq : i - (6 + 5 * k + 1) <;> simp [iterGate, stepGate] <;> omega
    exact ⟨hlt, hlt⟩

/-- Helper unfolding `evalDAG` at a `.cat u w` or `.lift u` gate. -/
theorem evalDAG_at_cat {dag : List DAGGate} (hwf : DAGWF dag) {v u w : Nat}
    (hv : v < dag.length) (hg : dag.getD v .id = .cat u w) :
    evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
  have hgate := hwf v hv; rw [hg] at hgate
  change evalDAGAux dag (v + 1) v = _
  unfold evalDAGAux; rw [hg]; dsimp only
  rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.1 hv) hgate.1,
      evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.2 hv) hgate.2]
theorem evalDAG_at_lift {dag : List DAGGate} (hwf : DAGWF dag) {v u : Nat}
    (hv : v < dag.length) (hg : dag.getD v .id = .lift u) :
    evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := by
  have hgate := hwf v hv; rw [hg] at hgate
  change evalDAGAux dag (v + 1) v = _
  unfold evalDAGAux; rw [hg]; dsimp only
  rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate hv) hgate]
private theorem combShiftGate_ge6 {k i : Nat} (hi : 6 ≤ i) :
    combShiftGate k i =
      if i < 6 + 2 * k then
        let d := i - 6; let j := d / 2
        if d % 2 = 0 then .cat (xPowGate j) (xPowGate j) else .cat (XPowGate j) (XPowGate j)
      else if i < 6 + 5 * k then
        let d := i - (6 + 2 * k); let j := d / 3; let r := d % 3
        if r = 0 then .cat (XPowGate (j + 1)) (combGate k j)
        else if r = 1 then .cat (6 + 2 * k + 3 * j) (xPowGate (j + 1))
        else .cat (combGate k j) (6 + 2 * k + 3 * j + 1)
      else if i = 6 + 5 * k then .cat (combGate k k) 5
      else let j := i - (6 + 5 * k + 1); .cat (iterGate k j) (iterGate k j) := by
  unfold combShiftGate
  have h0 : ¬ (i = 0) := by omega
  have h1 : ¬ (i = 1) := by omega
  have h2 : ¬ (i = 2) := by omega
  have h3 : ¬ (i = 3) := by omega
  have h4 : ¬ (i = 4) := by omega
  have h5 : ¬ (i = 5) := by omega
  simp only [h0, h1, h2, h3, h4, h5, ite_false]
theorem combShiftDAG_getD_xPow (k j : Nat) (hj : j < k) :
    (combShiftDAG k).getD (xPowGate (j + 1)) .id = .cat (xPowGate j) (xPowGate j) := by
  rw [combShiftDAG_getD k _ (by simp [xPowGate]; omega), combShiftGate_ge6 (by simp [xPowGate])]
  simp only [xPowGate, show 6 + 2 * j < 6 + 2 * k by omega, show (6 + 2 * j - 6) % 2 = 0 by omega,
             show (6 + 2 * j - 6) / 2 = j by omega, ite_true]
theorem combShiftDAG_getD_XPow (k j : Nat) (hj : j < k) :
    (combShiftDAG k).getD (XPowGate (j + 1)) .id = .cat (XPowGate j) (XPowGate j) := by
  rw [combShiftDAG_getD k _ (by simp [XPowGate]; omega), combShiftGate_ge6 (by simp [XPowGate]; omega)]
  simp only [XPowGate, show 7 + 2 * j < 6 + 2 * k by omega, show ¬ ((7 + 2 * j - 6) % 2 = 0) by omega,
             show (7 + 2 * j - 6) / 2 = j by omega, ite_false, ite_true]
theorem combShiftDAG_getD_comb (k j : Nat) (hj : j < k) :
    (combShiftDAG k).getD (6 + 2 * k + 3 * j) .id = .cat (XPowGate (j + 1)) (combGate k j) ∧
    (combShiftDAG k).getD (6 + 2 * k + 3 * j + 1) .id = .cat (6 + 2 * k + 3 * j) (xPowGate (j + 1)) ∧
    (combShiftDAG k).getD (combGate k (j + 1)) .id = .cat (combGate k j) (6 + 2 * k + 3 * j + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [combShiftDAG_getD k _ (by omega), combShiftGate_ge6 (by omega)]
    simp only [show ¬ (6 + 2 * k + 3 * j < 6 + 2 * k) by omega, show 6 + 2 * k + 3 * j < 6 + 5 * k by omega,
               show (6 + 2 * k + 3 * j - (6 + 2 * k)) % 3 = 0 by omega,
               show (6 + 2 * k + 3 * j - (6 + 2 * k)) / 3 = j by omega, ite_false, ite_true]
  · rw [combShiftDAG_getD k _ (by omega), combShiftGate_ge6 (by omega)]
    simp only [show ¬ (6 + 2 * k + 3 * j + 1 < 6 + 2 * k) by omega, show 6 + 2 * k + 3 * j + 1 < 6 + 5 * k by omega,
               show ¬ ((6 + 2 * k + 3 * j + 1 - (6 + 2 * k)) % 3 = 0) by omega, ite_false, ite_true]
    simp only [show (6 + 2 * k + 3 * j + 1 - (6 + 2 * k)) % 3 = 1 by omega,
               show (6 + 2 * k + 3 * j + 1 - (6 + 2 * k)) / 3 = j by omega, ite_true]
  · rw [combShiftDAG_getD k _ (by simp [combGate]; omega), combShiftGate_ge6 (by simp [combGate]; omega)]
    simp only [combGate, show ¬ (6 + 2 * k + 3 * j + 2 < 6 + 2 * k) by omega,
               show 6 + 2 * k + 3 * j + 2 < 6 + 5 * k by omega,
               show ¬ ((6 + 2 * k + 3 * j + 2 - (6 + 2 * k)) % 3 = 0) by omega,
               show ¬ ((6 + 2 * k + 3 * j + 2 - (6 + 2 * k)) % 3 = 1) by omega,
               show (6 + 2 * k + 3 * j + 2 - (6 + 2 * k)) / 3 = j by omega, ite_false, ite_true]
theorem combShiftDAG_getD_step (k : Nat) :
    (combShiftDAG k).getD (stepGate k) .id = .cat (combGate k k) 5 := by
  rw [combShiftDAG_getD k _ (by simp [stepGate]; omega), combShiftGate_ge6 (by simp [stepGate])]
  simp only [stepGate, show ¬ (6 + 5 * k < 6 + 2 * k) by omega, show ¬ (6 + 5 * k < 6 + 5 * k) by omega, ite_false, ite_true]
theorem combShiftDAG_getD_iter (k j : Nat) (hj : j < k) :
    (combShiftDAG k).getD (iterGate k (j + 1)) .id = .cat (iterGate k j) (iterGate k j) := by
  rw [combShiftDAG_getD k _ (by simp [iterGate, stepGate]; omega), combShiftGate_ge6 (by simp [iterGate, stepGate]; omega)]
  simp only [iterGate, stepGate, show ¬ (6 + 5 * k + j + 1 < 6 + 2 * k) by omega,
             show ¬ (6 + 5 * k + j + 1 < 6 + 5 * k) by omega, show ¬ (6 + 5 * k + j + 1 = 6 + 5 * k) by omega,
             show 6 + 5 * k + j + 1 - (6 + 5 * k + 1) = j by omega, ite_false]

/-- Exact evaluation of `xPowGate j` on `x > 1`: adds `2^j`. -/
theorem evalDAG_xPowGate_gt_one (k : Nat) :
    ∀ j, j ≤ k → ∀ x : Dyad, Dyad.Lt Dyad.one x →
      Dyad.Eqv ((evalDAG (combShiftDAG k) (xPowGate j)).fwd x) (Dyad.addNat (2 ^ j) x) := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    have h0 : (combShiftDAG k).getD 0 .id = .genx := by
      rw [combShiftDAG_getD k _ (by omega)]; rfl
    have hev : evalDAG (combShiftDAG k) 0 = DyadHomeo.genx := by
      unfold evalDAG evalDAGAux; rw [h0]
    simp only [xPowGate, hev, Nat.pow_zero]
    exact Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hx) (Dyad.addOne_eqv_addNat1 x)
  | succ j' ih =>
    intro hj x hx
    have hcat := evalDAG_at_cat (combShiftDAG_wf k)
      (by rw [combShiftDAG_length]; simp [xPowGate]; omega)
      (combShiftDAG_getD_xPow k j' (by omega))
    rw [hcat]; unfold DyadHomeo.comp; dsimp only
    have h1 := ih (by omega) x hx
    have hgt1 : Dyad.Lt Dyad.one (Dyad.addNat (2 ^ j') x) := by
      simp only [Dyad.Lt, Dyad.one, Dyad.addNat] at hx ⊢
      have hp := Dyad.pow2_pos_int x.exp
      have h2j : (0 : Int) ≤ ((2 ^ j' : Nat) : Int) * (2 ^ x.exp : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hp)
      omega
    have h2 := ih (by omega) (Dyad.addNat (2 ^ j') x) hgt1
    have h3 := Dyad.eqv_trans ((evalDAG (combShiftDAG k) (xPowGate j')).congr h1) h2
    have hsum : 2 ^ j' + 2 ^ j' = 2 ^ (j' + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    exact Dyad.eqv_trans h3 (by rw [← hsum]; exact Dyad.addNat_addNat (2 ^ j') (2 ^ j') x)

/-- Exact evaluation of `XPowGate j` on `x > 1 + 2^j`: subtracts `2^j`. -/
theorem evalDAG_XPowGate_gt (k : Nat) :
    ∀ j, j ≤ k → ∀ x : Dyad, Dyad.Lt (Dyad.ofNat (1 + 2 ^ j)) x →
      Dyad.Eqv ((evalDAG (combShiftDAG k) (XPowGate j)).fwd x) (Dyad.subNat x (2 ^ j)) := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    have h1 : (combShiftDAG k).getD 1 .id = .genX := by
      rw [combShiftDAG_getD k _ (by omega)]; rfl
    have hev : evalDAG (combShiftDAG k) 1 = DyadHomeo.genX := by
      unfold evalDAG evalDAGAux; rw [h1]
    simp only [XPowGate, hev, Nat.pow_zero]
    have hx2 : Dyad.Lt Dyad.two x := by
      simp only [Dyad.Lt, Dyad.ofNat, Dyad.two] at hx ⊢; omega
    exact Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx2) (Dyad.subOne_eqv_subNat1 x)
  | succ j' ih =>
    intro hj x hx
    have hcat := evalDAG_at_cat (combShiftDAG_wf k)
      (by rw [combShiftDAG_length]; simp [XPowGate]; omega)
      (combShiftDAG_getD_XPow k j' (by omega))
    rw [hcat]; unfold DyadHomeo.comp; dsimp only
    have hpow : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_two]
    have hx' : Dyad.Lt (Dyad.ofNat (1 + 2 ^ j')) x := by
      simp only [Dyad.Lt, Dyad.ofNat] at hx ⊢
      have hle : ((1 + 2 ^ j' : Nat) : Int) ≤ ((1 + 2 ^ (j' + 1) : Nat) : Int) := by
        have hnat : 1 + 2 ^ j' ≤ 1 + 2 ^ (j' + 1) := by rw [hpow]; exact Nat.add_le_add_left (Nat.le_add_right _ _) 1
        exact Int.ofNat_le.mpr hnat
      have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Dyad.pow2_pos_int x.exp))
      omega
    have h1 := ih (by omega) x hx'
    have hsub : Dyad.Lt (Dyad.ofNat (1 + 2 ^ j')) (Dyad.subNat x (2 ^ j')) := by
      simp only [Dyad.Lt, Dyad.ofNat, Dyad.subNat, Int.pow_zero, Int.mul_one] at hx ⊢
      have hcast : ((1 + 2 ^ (j' + 1) : Nat) : Int) = ((1 + 2 ^ j' : Nat) : Int) + ((2 ^ j' : Nat) : Int) := by
        have : 1 + 2 ^ (j' + 1) = (1 + 2 ^ j') + 2 ^ j' := by rw [hpow]; omega
        rw [this, Int.natCast_add]
      rw [hcast, Int.add_mul] at hx; omega
    have h2 := ih (by omega) (Dyad.subNat x (2 ^ j')) hsub
    have h3 := Dyad.eqv_trans ((evalDAG (combShiftDAG k) (XPowGate j')).congr h1) h2
    exact Dyad.eqv_trans h3 (by rw [hpow]; exact Dyad.subNat_subNat (2 ^ j') (2 ^ j') x)

/-- Exact evaluation of gate `5` (`x_0^2`) on `x > 1`: adds `2`. -/
theorem evalDAG_gate5_gt_one (k : Nat) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((evalDAG (combShiftDAG k) 5).fwd x) (Dyad.addNat 2 x) := by
  have h5 : (combShiftDAG k).getD 5 .id = .cat 0 0 := by
    rw [combShiftDAG_getD k _ (by omega)]; rfl
  have hcat := evalDAG_at_cat (combShiftDAG_wf k) (by rw [combShiftDAG_length]; omega) h5
  rw [hcat]; unfold DyadHomeo.comp; dsimp only
  have h1 := evalDAG_xPowGate_gt_one k 0 (Nat.zero_le k) x hx
  simp only [xPowGate, Nat.pow_zero] at h1
  have hgt : Dyad.Lt Dyad.one (Dyad.addNat 1 x) := by
    simp only [Dyad.Lt, Dyad.one, Dyad.addNat] at hx ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  have h2 := evalDAG_xPowGate_gt_one k 0 (Nat.zero_le k) (Dyad.addNat 1 x) hgt
  simp only [xPowGate, Nat.pow_zero] at h2
  exact Dyad.eqv_trans ((evalDAG (combShiftDAG k) 0).congr h1)
    (Dyad.eqv_trans h2 (Dyad.addNat_addNat 1 1 x))

/-- Direct characterization of the base bump `B_0 = evalDAG (combShiftDAG k) 4` (`lift (cat genx (lift genX))`). -/
def baseBump : DyadHomeo :=
  DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX))
theorem evalDAG_gate4_eq_baseBump (k : Nat) : evalDAG (combShiftDAG k) 4 = baseBump := by
  have g : ∀ i, i < 5 → (combShiftDAG k).getD i .id = combShiftGate k i := fun i hi => combShiftDAG_getD k i (by omega)
  have e0 : evalDAG (combShiftDAG k) 0 = DyadHomeo.genx := by unfold evalDAG evalDAGAux; rw [g 0 (by omega)]; rfl
  have e1 : evalDAG (combShiftDAG k) 1 = DyadHomeo.genX := by unfold evalDAG evalDAGAux; rw [g 1 (by omega)]; rfl
  have e2 : evalDAG (combShiftDAG k) 2 = DyadHomeo.lift DyadHomeo.genX := by
    rw [evalDAG_at_lift (combShiftDAG_wf k) (by rw [combShiftDAG_length]; omega) (by rw [g 2 (by omega)]; rfl), e1]
  have e3 : evalDAG (combShiftDAG k) 3 = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX) := by
    rw [evalDAG_at_cat (combShiftDAG_wf k) (by rw [combShiftDAG_length]; omega) (by rw [g 3 (by omega)]; rfl), e0, e2]
  rw [evalDAG_at_lift (combShiftDAG_wf k) (by rw [combShiftDAG_length]; omega) (by rw [g 4 (by omega)]; rfl), e3]; rfl
theorem baseBump_le_one {x : Dyad} (hx : Dyad.Le x Dyad.one) : Dyad.Eqv (baseBump.fwd x) x :=
  DyadHomeo.lift_of_le_one _ hx
theorem baseBump_ge_three {x : Dyad} (hx : Dyad.Le Dyad.three x) : Dyad.Eqv (baseBump.fwd x) x := by
  have hp := Dyad.pow2_pos_int x.exp
  have hx1 : Dyad.Lt Dyad.one x := by simp only [Dyad.Le, Dyad.Lt, Dyad.one, Dyad.three] at hx ⊢; omega
  have hsub2 : Dyad.Lt Dyad.one (Dyad.subOne x) := by simp only [Dyad.Le, Dyad.Lt, Dyad.one, Dyad.three, Dyad.subOne, Dyad.ofNat_pow2] at hx ⊢; omega
  have ha1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.subOne x)) := by simp only [Dyad.Le, Dyad.Lt, Dyad.one, Dyad.three, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2] at hx ⊢; omega
  have hge2 : Dyad.Le Dyad.two (Dyad.subOne (Dyad.addOne (Dyad.subOne x))) := by simp only [Dyad.Le, Dyad.two, Dyad.three, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2] at hx ⊢; omega
  have hmid : Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)).fwd (Dyad.subOne x)) (Dyad.subOne x) := by
    unfold DyadHomeo.comp; dsimp only
    exact Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr (DyadHomeo.genx_of_gt_one hsub2))
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one DyadHomeo.genX ha1)
        (Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genX_of_ge_two hge2))
          (by simp only [Dyad.Eqv, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2]; congr 1; omega)))
  exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1)
    (Dyad.eqv_trans (Dyad.addOne_congr hmid) (by simp only [Dyad.Eqv, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2]; congr 1; omega))
theorem baseBump_ge_self {x : Dyad} (_hx : Dyad.Lt Dyad.zero x) : Dyad.Le x (baseBump.fwd x) := by
  have hp := Dyad.pow2_pos_int x.exp
  cases h1 : Dyad.leb x Dyad.one with
  | true => exact Dyad.le_of_eqv (Dyad.eqv_symm (baseBump_le_one (Dyad.leb_true_iff.mp h1)))
  | false =>
    have hx1 := Dyad.leb_false_iff.mp h1
    have hL1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hx1
    cases h2 : Dyad.leb (Dyad.subOne x) Dyad.one with
    | true =>
      have hs1 := Dyad.leb_true_iff.mp h2; have hgx := DyadHomeo.genx_of_le_one hs1
      cases h3 : Dyad.leb (Dyad.dbl (Dyad.subOne x)) Dyad.one with
      | true =>
        have hcomp : Dyad.Eqv (baseBump.fwd x) (Dyad.addOne (Dyad.dbl (Dyad.subOne x))) :=
          Dyad.eqv_trans hL1 (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx) (DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp h3))))
        refine (Dyad.le_congr (Dyad.eqv_refl x) hcomp).mpr ?_
        simp only [Dyad.Le, Dyad.Lt, Dyad.one, Dyad.addOne, Dyad.dbl, Dyad.subOne, Dyad.ofNat_pow2] at hx1 ⊢
        apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt hp); omega
      | false =>
        have hsd2 : Dyad.Le (Dyad.subOne (Dyad.dbl (Dyad.subOne x))) Dyad.two := by simp only [Dyad.Le, Dyad.one, Dyad.two, Dyad.dbl, Dyad.subOne, Dyad.ofNat_pow2] at hs1 ⊢; omega
        have hcomp : Dyad.Eqv (baseBump.fwd x) (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.dbl (Dyad.subOne x)))))) :=
          Dyad.eqv_trans hL1 (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx)
            (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ (Dyad.leb_false_iff.mp h3)) (Dyad.addOne_congr (DyadHomeo.genX_of_le_two hsd2)))))
        refine (Dyad.le_congr (Dyad.eqv_refl x) hcomp).mpr ?_
        simp only [Dyad.Le, Dyad.addOne, Dyad.half, Dyad.dbl, Dyad.subOne, Dyad.ofNat_pow2]; rw [Int.pow_succ]
        have eL : x.num * ((2 ^ x.exp : Int) * 2) = x.num * 2 * (2 ^ x.exp : Int) := by ac_rfl
        rw [eL]; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp)
    | false =>
      have hs1 := Dyad.leb_false_iff.mp h2; have hgx := DyadHomeo.genx_of_gt_one hs1
      have ha1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.subOne x)) := by simp only [Dyad.Lt, Dyad.one, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2] at hs1 ⊢; omega
      have hl2 := DyadHomeo.lift_of_gt_one DyadHomeo.genX ha1
      cases h3 : Dyad.leb (Dyad.subOne (Dyad.addOne (Dyad.subOne x))) Dyad.two with
      | true =>
        have ht2 := Dyad.leb_true_iff.mp h3
        have hcomp : Dyad.Eqv (baseBump.fwd x) (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.addOne (Dyad.subOne x)))))) :=
          Dyad.eqv_trans hL1 (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx)
            (Dyad.eqv_trans hl2 (Dyad.addOne_congr (DyadHomeo.genX_of_le_two ht2)))))
        refine (Dyad.le_congr (Dyad.eqv_refl x) hcomp).mpr ?_
        simp only [Dyad.Le, Dyad.two, Dyad.addOne, Dyad.half, Dyad.subOne, Dyad.ofNat_pow2] at ht2 ⊢; rw [Int.pow_succ]
        have eL : x.num * ((2 ^ x.exp : Int) * 2) = x.num * 2 * (2 ^ x.exp : Int) := by ac_rfl
        rw [eL]; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp)
      | false =>
        have hcomp : Dyad.Eqv (baseBump.fwd x) (Dyad.addOne (Dyad.addOne (Dyad.subOne (Dyad.subOne (Dyad.addOne (Dyad.subOne x)))))) :=
          Dyad.eqv_trans hL1 (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx)
            (Dyad.eqv_trans hl2 (Dyad.addOne_congr (DyadHomeo.genX_of_gt_two (Dyad.leb_false_iff.mp h3))))))
        refine (Dyad.le_congr (Dyad.eqv_refl x) hcomp).mpr ?_
        simp only [Dyad.Le, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2]
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp)
theorem baseBump_on_two_to_three {x : Dyad} (h2 : Dyad.Lt Dyad.two x) (h3 : Dyad.Le x Dyad.three) :
    Dyad.Eqv (baseBump.fwd x) (Dyad.half (Dyad.addNat 3 x)) := by
  have hp := Dyad.pow2_pos_int x.exp
  have hx1 : Dyad.Lt Dyad.one x := by simp only [Dyad.Lt, Dyad.one, Dyad.two] at h2 ⊢; omega
  have hs1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by simp only [Dyad.Lt, Dyad.one, Dyad.two, Dyad.subOne, Dyad.ofNat_pow2] at h2 ⊢; omega
  have ha1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.subOne x)) := by simp only [Dyad.Lt, Dyad.one, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2] at hs1 ⊢; omega
  have ht2 : Dyad.Le (Dyad.subOne (Dyad.addOne (Dyad.subOne x))) Dyad.two := by simp only [Dyad.Le, Dyad.two, Dyad.three, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2] at h3 ⊢; omega
  have hcomp : Dyad.Eqv (baseBump.fwd x) (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.addOne (Dyad.subOne x)))))) :=
    Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1) (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr (DyadHomeo.genx_of_gt_one hs1))
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ ha1) (Dyad.addOne_congr (DyadHomeo.genX_of_le_two ht2)))))
  refine Dyad.eqv_trans hcomp ?_
  simp only [Dyad.Eqv, Dyad.addOne, Dyad.half, Dyad.subOne, Dyad.addNat, Dyad.ofNat_pow2]; congr 1; rw [Int.pow_succ]; omega
theorem baseBump_at_threeHalves : Dyad.Eqv (baseBump.fwd Dyad.threeHalves) Dyad.two := by decide
theorem baseBump_at_two : Dyad.Eqv (baseBump.fwd Dyad.two) Dyad.fiveHalves := by decide
theorem baseBump_preserves_band {x : Dyad} (h1 : Dyad.Lt Dyad.one x) (h3 : Dyad.Le x Dyad.three) :
    Dyad.Lt Dyad.one (baseBump.fwd x) ∧ Dyad.Le (baseBump.fwd x) Dyad.three := by
  have hx0 : Dyad.Lt Dyad.zero x := by
    simp only [Dyad.Lt, Dyad.zero, Dyad.one] at h1 ⊢; have := Dyad.pow2_pos_int x.exp; omega
  have hge := baseBump_ge_self hx0
  have hmono : DyadHomeo.Mono baseBump := by
    rw [← evalDAG_gate4_eq_baseBump 0]
    exact evalDAG_mono (combShiftDAG_wf 0) 5 4 (by rw [combShiftDAG_length]; omega) (by omega)
  have hle3 := Dyad.le_trans (hmono h3) (Dyad.le_of_eqv (baseBump_ge_three (Dyad.le_refl Dyad.three)))
  exact ⟨Dyad.lt_of_lt_of_le h1 hge, hle3⟩

/-- **Exact Closed-Form `2^j`-Bump Comb Specification (`evalDAG_combGate_spec`)**:
    For every `j ≤ k`, `B_j := evalDAG (combShiftDAG k) (combGate k j)` satisfies:
    1. `B_j(x) ≈ x` for `x ≤ 1` OR `x ≥ 1 + 2^{j+1}`,
    2. `B_j(x) ≥ x` for all `x > 0`,
    3. For every `m < 2^j` and `x ∈ (1 + 2m, 3 + 2m]`, `B_j(x) ≈ 2m + B_0(x - 2m)`. -/
theorem evalDAG_combGate_spec (k : Nat) :
    ∀ j, j ≤ k →
      let Bj := evalDAG (combShiftDAG k) (combGate k j)
      (∀ x : Dyad, Dyad.Le x Dyad.one → Dyad.Eqv (Bj.fwd x) x) ∧
      (∀ x : Dyad, Dyad.Le (Dyad.ofNat (1 + 2 ^ (j + 1))) x → Dyad.Eqv (Bj.fwd x) x) ∧
      (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x (Bj.fwd x)) ∧
      (∀ m : Nat, m < 2 ^ j → ∀ x : Dyad,
        Dyad.Lt (Dyad.ofNat (1 + 2 * m)) x → Dyad.Le x (Dyad.ofNat (3 + 2 * m)) →
        Dyad.Eqv (Bj.fwd x) (Dyad.addNat (2 * m) (baseBump.fwd (Dyad.subNat x (2 * m))))) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hB0 : evalDAG (combShiftDAG k) (combGate k 0) = baseBump := evalDAG_gate4_eq_baseBump k
    dsimp only; rw [hB0]
    refine ⟨fun x hx => baseBump_le_one hx, fun x hx => baseBump_ge_three hx,
            fun x hx => baseBump_ge_self hx, ?_⟩
    intro m hm x hlo hhi
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    have hsub0 : Dyad.Eqv (Dyad.subNat x 0) x := by simp only [Dyad.Eqv, Dyad.subNat]; simp
    have hadd0 : ∀ y, Dyad.Eqv (Dyad.addNat 0 y) y := fun y => by simp only [Dyad.Eqv, Dyad.addNat]; simp
    exact Dyad.eqv_symm (Dyad.eqv_trans (hadd0 _) (baseBump.congr hsub0))
  | succ j' ih =>
    intro hj
    rcases ih (by omega) with ⟨hLe1, hGeHi, hGeSelf, hBump⟩
    rcases combShiftDAG_getD_comb k j' (by omega) with ⟨hg0, hg1, hg2⟩
    have hL : (combShiftDAG k).length = 6 * k + 7 := combShiftDAG_length k
    have hc2 := evalDAG_at_cat (combShiftDAG_wf k) (by rw [hL]; simp [combGate]; omega) hg2
    have hc1 := evalDAG_at_cat (combShiftDAG_wf k) (by rw [hL]; omega) hg1
    have hc0 := evalDAG_at_cat (combShiftDAG_wf k) (by rw [hL]; omega) hg0
    let Bj := evalDAG (combShiftDAG k) (combGate k j')
    let Bj1 := evalDAG (combShiftDAG k) (combGate k (j' + 1))
    let Sx := evalDAG (combShiftDAG k) (xPowGate (j' + 1))
    let SX := evalDAG (combShiftDAG k) (XPowGate (j' + 1))
    have hdecomp : ∀ x : Dyad, Bj1.fwd x = Sx.fwd (Bj.fwd (SX.fwd (Bj.fwd x))) := by
      intro x; change (evalDAG (combShiftDAG k) (combGate k (j' + 1))).fwd x = _
      rw [hc2, hc1, hc0]; rfl
    have hX_le1 : ∀ y : Dyad, Dyad.Le y (Dyad.ofNat (1 + 2 ^ (j' + 1))) →
        Dyad.Le (SX.fwd y) Dyad.one := by
      intro y hy
      have hSX_mono : DyadHomeo.Mono SX :=
        evalDAG_mono (combShiftDAG_wf k) (XPowGate (j' + 1) + 1) (XPowGate (j' + 1))
          (by rw [hL]; simp [XPowGate]; omega) (Nat.lt_succ_self _)
      -- SX(1 + 2^{j'+1}) = 1! Prove via induction on r <= k: SX_r(1 + 2^r) ≈ 1
      have hSX_at : ∀ r ≤ k, Dyad.Eqv ((evalDAG (combShiftDAG k) (XPowGate r)).fwd (Dyad.ofNat (1 + 2 ^ r))) Dyad.one := by
        intro r
        induction r with
        | zero =>
          intro _
          have h1g : (combShiftDAG k).getD 1 .id = .genX := by rw [combShiftDAG_getD k _ (by omega)]; rfl
          have e1 : evalDAG (combShiftDAG k) 1 = DyadHomeo.genX := by unfold evalDAG evalDAGAux; rw [h1g]
          simp only [XPowGate, e1]; decide
        | succ r' ihr =>
          intro hr
          have hcX := evalDAG_at_cat (combShiftDAG_wf k)
            (by rw [hL]; simp [XPowGate]; omega) (combShiftDAG_getD_XPow k r' (by omega))
          rw [hcX]; unfold DyadHomeo.comp; dsimp only
          have hgt : Dyad.Lt (Dyad.ofNat (1 + 2 ^ r')) (Dyad.ofNat (1 + 2 ^ (r' + 1))) := by
            simp only [Dyad.Lt, Dyad.ofNat]
            have : 2 ^ r' < 2 ^ (r' + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow r' 2 (by decide); omega
            omega
          have hs1 := evalDAG_XPowGate_gt k r' (by omega) (Dyad.ofNat (1 + 2 ^ (r' + 1))) hgt
          have heqv : Dyad.Eqv (Dyad.subNat (Dyad.ofNat (1 + 2 ^ (r' + 1))) (2 ^ r')) (Dyad.ofNat (1 + 2 ^ r')) := by
            simp only [Dyad.Eqv, Dyad.subNat, Dyad.ofNat]
            have hp : 2 ^ (r' + 1) = 2 ^ r' + 2 ^ r' := by rw [Nat.pow_succ, Nat.mul_two]
            have hc : ((1 + (2 ^ r' + 2 ^ r') : Nat) : Int) = ((1 + 2 ^ r' : Nat) : Int) + ((2 ^ r' : Nat) : Int) := by
              rw [← Nat.add_assoc, Int.natCast_add]
            rw [hp, hc]; omega
          exact Dyad.eqv_trans ((evalDAG (combShiftDAG k) (XPowGate r')).congr (Dyad.eqv_trans hs1 heqv)) (ihr (by omega))
      exact Dyad.le_trans (hSX_mono hy) (Dyad.le_of_eqv (hSX_at (j' + 1) hj))
    have hSX_Sx_cancel : ∀ y : Dyad, Dyad.Eqv (Sx.fwd (SX.fwd y)) y := by
      -- Induction on r <= k: xPowGate r and XPowGate r are exact inverses!
      have aux : ∀ r ≤ k, ∀ y : Dyad,
          Dyad.Eqv ((evalDAG (combShiftDAG k) (xPowGate r)).fwd ((evalDAG (combShiftDAG k) (XPowGate r)).fwd y)) y := by
        intro r
        induction r with
        | zero =>
          intro _ y
          have h0g : (combShiftDAG k).getD 0 .id = .genx := by rw [combShiftDAG_getD k _ (by omega)]; rfl
          have h1g : (combShiftDAG k).getD 1 .id = .genX := by rw [combShiftDAG_getD k _ (by omega)]; rfl
          have e0 : evalDAG (combShiftDAG k) 0 = DyadHomeo.genx := by unfold evalDAG evalDAGAux; rw [h0g]
          have e1 : evalDAG (combShiftDAG k) 1 = DyadHomeo.genX := by unfold evalDAG evalDAGAux; rw [h1g]
          simp only [xPowGate, XPowGate, e0, e1]; exact DyadHomeo.genX_genx_cancel y
        | succ r' ihr =>
          intro hr y
          have hcx := evalDAG_at_cat (combShiftDAG_wf k) (by rw [hL]; simp [xPowGate]; omega)
            (combShiftDAG_getD_xPow k r' (by omega))
          have hcX := evalDAG_at_cat (combShiftDAG_wf k) (by rw [hL]; simp [XPowGate]; omega)
            (combShiftDAG_getD_XPow k r' (by omega))
          rw [hcx, hcX]; unfold DyadHomeo.comp; dsimp only
          have s1 := ihr (by omega) ((evalDAG (combShiftDAG k) (XPowGate r')).fwd y)
          exact Dyad.eqv_trans ((evalDAG (combShiftDAG k) (xPowGate r')).congr s1) (ihr (by omega) y)
      exact aux (j' + 1) hj
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1) x ≤ 1 => Bj1(x) ≈ x
      intro x hx
      rw [hdecomp]
      have h1 := hLe1 x hx
      have hle : Dyad.Le x (Dyad.ofNat (1 + 2 ^ (j' + 1))) := by
        refine Dyad.le_trans hx ?_; simp only [Dyad.Le, Dyad.one, Dyad.ofNat, Int.pow_zero, Int.mul_one]
        have : 1 ≤ 1 + 2 ^ (j' + 1) := Nat.le_add_right 1 _
        exact Int.ofNat_le.mpr this
      have hSX1 : Dyad.Le (SX.fwd x) Dyad.one := hX_le1 x hle
      have h2 := hLe1 (SX.fwd x) hSX1
      exact Dyad.eqv_trans (Sx.congr (Bj.congr (SX.congr h1)))
        (Dyad.eqv_trans (Sx.congr h2) (hSX_Sx_cancel x))
    · -- (2) x ≥ 1 + 2^{j'+2} => Bj1(x) ≈ x
      intro x hx
      rw [hdecomp]
      have hpow : 2 ^ (j' + 2) = 2 ^ (j' + 1) + 2 ^ (j' + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      have hx_ge1 : Dyad.Le (Dyad.ofNat (1 + 2 ^ (j' + 1))) x := by
        refine Dyad.le_trans ?_ hx; simp only [Dyad.Le, Dyad.ofNat, Int.pow_zero, Int.mul_one]
        have hnat : 1 + 2 ^ (j' + 1) ≤ 1 + 2 ^ (j' + 2) := by rw [hpow]; exact Nat.add_le_add_left (Nat.le_add_right _ _) 1
        exact Int.ofNat_le.mpr hnat
      have h1 := hGeHi x hx_ge1
      have hx_gt : Dyad.Lt (Dyad.ofNat (1 + 2 ^ (j' + 1))) x := by
        refine Dyad.lt_of_lt_of_le ?_ hx; simp only [Dyad.Lt, Dyad.ofNat, Int.pow_zero, Int.mul_one]
        have hpos : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_pow _ _ (by decide)
        have hnat : 1 + 2 ^ (j' + 1) < 1 + 2 ^ (j' + 2) := by rw [hpow]; omega
        exact Int.ofNat_lt.mpr hnat
      have h2 := evalDAG_XPowGate_gt k (j' + 1) hj x hx_gt
      have hsub_ge : Dyad.Le (Dyad.ofNat (1 + 2 ^ (j' + 1))) (Dyad.subNat x (2 ^ (j' + 1))) := by
        simp only [Dyad.Le, Dyad.ofNat, Dyad.subNat] at hx ⊢
        have hc : ((1 + 2 ^ (j' + 2) : Nat) : Int) = ((1 + 2 ^ (j' + 1) : Nat) : Int) + ((2 ^ (j' + 1) : Nat) : Int) := by
          have : 1 + 2 ^ (j' + 2) = (1 + 2 ^ (j' + 1)) + 2 ^ (j' + 1) := by rw [hpow]; omega
          rw [this, Int.natCast_add]
        rw [hc, Int.add_mul] at hx; omega
      have h3 := hGeHi (Dyad.subNat x (2 ^ (j' + 1))) hsub_ge
      have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subNat x (2 ^ (j' + 1))) := by
        refine Dyad.lt_of_lt_of_le ?_ hsub_ge; simp only [Dyad.Lt, Dyad.one, Dyad.ofNat]
        have : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_pow _ _ (by decide); omega
      have h4 := evalDAG_xPowGate_gt_one k (j' + 1) hj (Dyad.subNat x (2 ^ (j' + 1))) hsub_gt1
      have hc12 : Dyad.Eqv (SX.fwd (Bj.fwd x)) (Dyad.subNat x (2 ^ (j' + 1))) :=
        Dyad.eqv_trans (SX.congr h1) h2
      have hc3 := Dyad.eqv_trans (Bj.congr hc12) h3
      exact Dyad.eqv_trans (Sx.congr hc3) (Dyad.eqv_trans h4 (Dyad.addNat_subNat_cancel (2 ^ (j' + 1)) x))
    · -- (3) x > 0 => Bj1(x) ≥ x
      intro x hx
      rw [hdecomp]
      have h1 := hGeSelf x hx
      have hpos1 : Dyad.Lt Dyad.zero (Bj.fwd x) := Dyad.lt_of_lt_of_le hx h1
      have hpos2 : Dyad.Lt Dyad.zero (SX.fwd (Bj.fwd x)) :=
        evalDAG_pos (combShiftDAG_wf k) (XPowGate (j' + 1) + 1) (XPowGate (j' + 1))
          (by rw [hL]; simp [XPowGate]; omega) (Nat.lt_succ_self _) _ hpos1
      have h2 := hGeSelf (SX.fwd (Bj.fwd x)) hpos2
      have hSx_mono : DyadHomeo.Mono Sx :=
        evalDAG_mono (combShiftDAG_wf k) (xPowGate (j' + 1) + 1) (xPowGate (j' + 1))
          (by rw [hL]; simp [xPowGate]; omega) (Nat.lt_succ_self _)
      have h3 := hSx_mono h2
      have h4 := (Dyad.le_congr (hSX_Sx_cancel (Bj.fwd x)) (Dyad.eqv_refl _)).mp h3
      exact Dyad.le_trans h1 h4
    · -- (4) m < 2^{j'+1}, x ∈ (1 + 2m, 3 + 2m] => Bj1(x) ≈ 2m + B_0(x - 2m)
      intro m hm x hlo hhi
      rw [hdecomp]
      by_cases hlow : m < 2 ^ j'
      · -- Low half: first Bj applies bump m, output stays ≤ 1 + 2^{j'+1}, so second shifted Bj is id!
        have h1 := hBump m hlow x hlo hhi
        have hsub_band : Dyad.Lt Dyad.one (Dyad.subNat x (2 * m)) ∧ Dyad.Le (Dyad.subNat x (2 * m)) Dyad.three := by
          simp only [Dyad.Lt, Dyad.Le, Dyad.one, Dyad.three, Dyad.ofNat, Dyad.subNat] at hlo hhi ⊢
          have hc1 : ((1 + 2 * m : Nat) : Int) = 1 + ((2 * m : Nat) : Int) := Int.natCast_add 1 (2 * m)
          have hc3 : ((3 + 2 * m : Nat) : Int) = 3 + ((2 * m : Nat) : Int) := Int.natCast_add 3 (2 * m)
          rw [hc1, Int.add_mul] at hlo; rw [hc3, Int.add_mul] at hhi; exact ⟨by omega, by omega⟩
        have hb_le3 := (baseBump_preserves_band hsub_band.1 hsub_band.2).2
        have hy_le : Dyad.Le (Bj.fwd x) (Dyad.ofNat (1 + 2 ^ (j' + 1))) := by
          refine (Dyad.le_congr h1 (Dyad.eqv_refl _)).mpr ?_
          have h3m : 3 + 2 * m ≤ 1 + 2 ^ (j' + 1) := by rw [Nat.pow_succ]; omega
          simp only [Dyad.Le, Dyad.three, Dyad.addNat, Dyad.ofNat] at hb_le3 ⊢
          have hp := Dyad.pow2_pos_int (baseBump.fwd (Dyad.subNat x (2 * m))).exp
          have hleI : (3 + ((2 * m : Nat) : Int)) ≤ ((1 + 2 ^ (j' + 1) : Nat) : Int) := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hleI (Int.le_of_lt hp)
          rw [Int.add_mul] at hmul; omega
        have hSX1 : Dyad.Le (SX.fwd (Bj.fwd x)) Dyad.one := hX_le1 (Bj.fwd x) hy_le
        have h2 := hLe1 (SX.fwd (Bj.fwd x)) hSX1
        exact Dyad.eqv_trans (Sx.congr h2) (Dyad.eqv_trans (hSX_Sx_cancel (Bj.fwd x)) h1)
      · -- High half: m = 2^{j'} + m', first Bj is id, SX shifts down by 2^{j'+1}, second Bj applies bump m', Sx shifts back!
        have hm' : m - 2 ^ j' < 2 ^ j' := by rw [Nat.pow_succ] at hm; omega
        have h2m : 2 * m = 2 ^ (j' + 1) + 2 * (m - 2 ^ j') := by rw [Nat.pow_succ]; omega
        have hx_gt : Dyad.Lt (Dyad.ofNat (1 + 2 ^ (j' + 1))) x := by
          refine Dyad.lt_of_le_of_lt ?_ hlo; simp only [Dyad.Le, Dyad.ofNat]; omega
        have h1 := hGeHi x (Dyad.le_of_lt hx_gt)
        have h2 := evalDAG_XPowGate_gt k (j' + 1) hj x hx_gt
        have hsub_lo : Dyad.Lt (Dyad.ofNat (1 + 2 * (m - 2 ^ j'))) (Dyad.subNat x (2 ^ (j' + 1))) := by
          simp only [Dyad.Lt, Dyad.ofNat, Dyad.subNat] at hlo ⊢
          have hc : ((1 + 2 * m : Nat) : Int) = ((1 + 2 * (m - 2 ^ j') : Nat) : Int) + ((2 ^ (j' + 1) : Nat) : Int) := by
            have : 1 + 2 * m = (1 + 2 * (m - 2 ^ j')) + 2 ^ (j' + 1) := by omega
            rw [this, Int.natCast_add]
          rw [hc, Int.add_mul] at hlo; omega
        have hsub_hi : Dyad.Le (Dyad.subNat x (2 ^ (j' + 1))) (Dyad.ofNat (3 + 2 * (m - 2 ^ j'))) := by
          simp only [Dyad.Le, Dyad.ofNat, Dyad.subNat] at hhi ⊢
          have hc : ((3 + 2 * m : Nat) : Int) = ((3 + 2 * (m - 2 ^ j') : Nat) : Int) + ((2 ^ (j' + 1) : Nat) : Int) := by
            have : 3 + 2 * m = (3 + 2 * (m - 2 ^ j')) + 2 ^ (j' + 1) := by omega
            rw [this, Int.natCast_add]
          rw [hc, Int.add_mul] at hhi; omega
        have h3 := hBump (m - 2 ^ j') hm' (Dyad.subNat x (2 ^ (j' + 1))) hsub_lo hsub_hi
        have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subNat x (2 ^ (j' + 1))) := by
          refine Dyad.lt_of_le_of_lt ?_ hsub_lo; simp only [Dyad.Le, Dyad.one, Dyad.ofNat]; omega
        have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subNat x (2 ^ (j' + 1))) := by
          refine Dyad.lt_trans ?_ hsub_gt1; decide
        have hBj_gt1 : Dyad.Lt Dyad.one (Bj.fwd (Dyad.subNat x (2 ^ (j' + 1)))) :=
          Dyad.lt_of_lt_of_le hsub_gt1 (hGeSelf _ hsub_pos)
        have h4 := evalDAG_xPowGate_gt_one k (j' + 1) hj (Bj.fwd (Dyad.subNat x (2 ^ (j' + 1)))) hBj_gt1
        have hchain := Dyad.eqv_trans (Sx.congr (Bj.congr (Dyad.eqv_trans (SX.congr h1) h2))) h4
        have hadd := Dyad.eqv_trans hchain (Dyad.addNat_congr (2 ^ (j' + 1)) h3)
        have hcomb1 := Dyad.eqv_trans hadd (Dyad.addNat_addNat (2 * (m - 2 ^ j')) (2 ^ (j' + 1)) _)
        have hcomb2 : Dyad.Eqv (Dyad.subNat (Dyad.subNat x (2 ^ (j' + 1))) (2 * (m - 2 ^ j'))) (Dyad.subNat x (2 * m)) := by
          rw [h2m]; exact Dyad.subNat_subNat (2 ^ (j' + 1)) (2 * (m - 2 ^ j')) x
        have hsum_comm : 2 * (m - 2 ^ j') + 2 ^ (j' + 1) = 2 * m := by omega
        rw [hsum_comm] at hcomb1
        exact Dyad.eqv_trans hcomb1 (Dyad.addNat_congr (2 * m) (baseBump.congr hcomb2))

/-- The exact cascading orbit point `orbitPt m := 2m + 3 - 2^{-(m+1)}`. -/
def orbitPt (m : Nat) : Dyad :=
  ⟨((2 * m + 3 : Nat) : Int) * (2 ^ (m + 1) : Int) - 1, m + 1⟩
theorem orbitPt_zero_eqv : Dyad.Eqv (orbitPt 0) Dyad.fiveHalves := by decide
theorem orbitPt_pos (m : Nat) : Dyad.Lt Dyad.zero (orbitPt m) := by
  simp only [Dyad.Lt, Dyad.zero, orbitPt]
  have hp : (1 : Int) ≤ (2 ^ (m + 1) : Int) := by have := Dyad.pow2_pos_int (m + 1); omega
  have h3 : (3 : Int) ≤ ((2 * m + 3 : Nat) : Int) := by omega
  have hmul : (3 : Int) * 1 ≤ ((2 * m + 3 : Nat) : Int) * (2 ^ (m + 1) : Int) :=
    Int.mul_le_mul h3 hp (by decide) (by omega)
  omega
theorem orbitPt_bounds (m : Nat) :
    Dyad.Lt (Dyad.ofNat (2 + 2 * m)) (orbitPt m) ∧
    Dyad.Lt (orbitPt m) (Dyad.ofNat (3 + 2 * m)) := by
  simp only [Dyad.Lt, Dyad.ofNat, orbitPt]
  have hp2 : (2 : Int) ≤ (2 ^ (m + 1) : Int) := by
    rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
  have hcast : ((2 * m + 3 : Nat) : Int) = ((2 + 2 * m : Nat) : Int) + 1 := by omega
  have hcast3 : ((2 * m + 3 : Nat) : Int) = ((3 + 2 * m : Nat) : Int) := by omega
  constructor
  · rw [hcast, Int.add_mul, Int.one_mul]; omega
  · rw [hcast3]; omega
theorem orbitPt_strict_mono {m1 m2 : Nat} (h : m1 < m2) :
    Dyad.Lt (orbitPt m1) (orbitPt m2) := by
  have b1 := (orbitPt_bounds m1).2
  have b2 := (orbitPt_bounds m2).1
  have hmid : Dyad.Le (Dyad.ofNat (3 + 2 * m1)) (Dyad.ofNat (2 + 2 * m2)) := by
    simp only [Dyad.Le, Dyad.ofNat]; omega
  exact Dyad.lt_trans b1 (Dyad.lt_of_le_of_lt hmid b2)

/-- Exact single-step orbit law for `F_0 = stepGate k`:
    1. `F_0(x) ≥ x + 2` for all `x ≥ 1`,
    2. `F_0(2m + 1) ≈ 2m + 3` for all `m`,
    3. `F_0(2m + 2) ≈ 2m + 9/2` for all `m < 2^k`,
    4. **`F_0(orbitPt m) ≈ orbitPt (m + 1)`** for all `m < 2^k`! -/
theorem evalDAG_stepGate_spec (k : Nat) :
    let F0 := evalDAG (combShiftDAG k) (stepGate k)
    (∀ x : Dyad, Dyad.Lt Dyad.one x → Dyad.Le (Dyad.addNat 2 x) (F0.fwd x)) ∧
    (∀ m : Nat, Dyad.Eqv (F0.fwd (Dyad.ofNat (2 * m + 1))) (Dyad.ofNat (2 * m + 3))) ∧
    (∀ m : Nat, m < 2 ^ k →
      Dyad.Eqv (F0.fwd (Dyad.ofNat (2 * m + 2))) (Dyad.addNat (2 * m + 2) Dyad.fiveHalves)) ∧
    (∀ m : Nat, m < 2 ^ k → Dyad.Eqv (F0.fwd (orbitPt m)) (orbitPt (m + 1))) := by
  have hcat := evalDAG_at_cat (combShiftDAG_wf k)
    (by rw [combShiftDAG_length]; simp [stepGate]; omega) (combShiftDAG_getD_step k)
  rcases evalDAG_combGate_spec k k (Nat.le_refl k) with ⟨hLe1, hGeHi, hGeSelf, hBump⟩
  dsimp only
  rw [hcat]
  let Bk := evalDAG (combShiftDAG k) (combGate k k)
  let G5 := evalDAG (combShiftDAG k) 5
  have hG5_mono : DyadHomeo.Mono G5 :=
    evalDAG_mono (combShiftDAG_wf k) 6 5 (by rw [combShiftDAG_length]; omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) x > 1 => F0(x) ≥ x + 2
    intro x hx
    unfold DyadHomeo.comp; dsimp only
    have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hx
    have hge := hGeSelf x hx0
    have h1 := hG5_mono hge
    have h2 := evalDAG_gate5_gt_one k hx
    exact (Dyad.le_congr h2 (Dyad.eqv_refl _)).mp h1
  · -- (2) F0(2m + 1) ≈ 2m + 3
    intro m
    unfold DyadHomeo.comp; dsimp only
    have hBk_odd : Dyad.Eqv (Bk.fwd (Dyad.ofNat (2 * m + 1))) (Dyad.ofNat (2 * m + 1)) := by
      cases m with
      | zero => exact hLe1 Dyad.one (Dyad.le_refl Dyad.one)
      | succ m' =>
        by_cases hlt : m' < 2 ^ k
        · have hlo : Dyad.Lt (Dyad.ofNat (1 + 2 * m')) (Dyad.ofNat (2 * (m' + 1) + 1)) := by
            simp only [Dyad.Lt, Dyad.ofNat]; omega
          have hhi : Dyad.Le (Dyad.ofNat (2 * (m' + 1) + 1)) (Dyad.ofNat (3 + 2 * m')) := by
            simp only [Dyad.Le, Dyad.ofNat]; omega
          have hb := hBump m' hlt (Dyad.ofNat (2 * (m' + 1) + 1)) hlo hhi
          have hsub3 : Dyad.Eqv (Dyad.subNat (Dyad.ofNat (2 * (m' + 1) + 1)) (2 * m')) Dyad.three := by
            simp only [Dyad.Eqv, Dyad.subNat, Dyad.ofNat, Dyad.three]; omega
          have hb3 := Dyad.eqv_trans (baseBump.congr hsub3) (baseBump_ge_three (Dyad.le_refl Dyad.three))
          have hfin : Dyad.Eqv (Dyad.addNat (2 * m') Dyad.three) (Dyad.ofNat (2 * (m' + 1) + 1)) := by
            simp only [Dyad.Eqv, Dyad.addNat, Dyad.three, Dyad.ofNat]; omega
          exact Dyad.eqv_trans hb (Dyad.eqv_trans (Dyad.addNat_congr (2 * m') hb3) hfin)
        · have hge : Dyad.Le (Dyad.ofNat (1 + 2 ^ (k + 1))) (Dyad.ofNat (2 * (m' + 1) + 1)) := by
            simp only [Dyad.Le, Dyad.ofNat]; rw [Nat.pow_succ]; omega
          exact hGeHi _ hge
    cases m with
    | zero =>
      -- G5(1) = genx(genx(1)) = genx(2) = 3!
      have h5 : (combShiftDAG k).getD 5 .id = .cat 0 0 := by rw [combShiftDAG_getD k _ (by omega)]; rfl
      have h0 : (combShiftDAG k).getD 0 .id = .genx := by rw [combShiftDAG_getD k _ (by omega)]; rfl
      have e0 : evalDAG (combShiftDAG k) 0 = DyadHomeo.genx := by unfold evalDAG evalDAGAux; rw [h0]
      have e5 : G5 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by
        dsimp only [G5]; rw [evalDAG_at_cat (combShiftDAG_wf k) (by rw [combShiftDAG_length]; omega) h5, e0]
      exact Dyad.eqv_trans (G5.congr hBk_odd) (by rw [e5]; decide)
    | succ m' =>
      have hgt1 : Dyad.Lt Dyad.one (Dyad.ofNat (2 * (m' + 1) + 1)) := by
        simp only [Dyad.Lt, Dyad.one, Dyad.ofNat]; omega
      have h5 := evalDAG_gate5_gt_one k hgt1
      have hadd : Dyad.Eqv (Dyad.addNat 2 (Dyad.ofNat (2 * (m' + 1) + 1))) (Dyad.ofNat (2 * (m' + 1) + 3)) := by
        simp only [Dyad.Eqv, Dyad.addNat, Dyad.ofNat]; omega
      exact Dyad.eqv_trans (G5.congr hBk_odd) (Dyad.eqv_trans h5 hadd)
  · -- (3) m < 2^k => F0(2m + 2) ≈ 2m + 2 + 5/2
    intro m hm
    unfold DyadHomeo.comp; dsimp only
    have hlo : Dyad.Lt (Dyad.ofNat (1 + 2 * m)) (Dyad.ofNat (2 * m + 2)) := by
      simp only [Dyad.Lt, Dyad.ofNat]; omega
    have hhi : Dyad.Le (Dyad.ofNat (2 * m + 2)) (Dyad.ofNat (3 + 2 * m)) := by
      simp only [Dyad.Le, Dyad.ofNat]; omega
    have hb := hBump m hm (Dyad.ofNat (2 * m + 2)) hlo hhi
    have hsub2 : Dyad.Eqv (Dyad.subNat (Dyad.ofNat (2 * m + 2)) (2 * m)) Dyad.two := by
      simp only [Dyad.Eqv, Dyad.subNat, Dyad.ofNat, Dyad.two]; omega
    have hb2 := Dyad.eqv_trans hb (Dyad.addNat_congr (2 * m) (Dyad.eqv_trans (baseBump.congr hsub2) baseBump_at_two))
    have hgt1 : Dyad.Lt Dyad.one (Dyad.addNat (2 * m) Dyad.fiveHalves) := by
      simp only [Dyad.Lt, Dyad.one, Dyad.addNat, Dyad.fiveHalves]; omega
    have h5 := evalDAG_gate5_gt_one k hgt1
    have hcomb := Dyad.addNat_addNat (2 * m) 2 Dyad.fiveHalves
    exact Dyad.eqv_trans (G5.congr hb2) (Dyad.eqv_trans h5 hcomb)
  · -- (4) m < 2^k => F0(orbitPt m) ≈ orbitPt (m + 1)
    intro m hm
    unfold DyadHomeo.comp; dsimp only
    have hbnd := orbitPt_bounds m
    have hlo : Dyad.Lt (Dyad.ofNat (1 + 2 * m)) (orbitPt m) :=
      Dyad.lt_of_le_of_lt (by simp only [Dyad.Le, Dyad.ofNat]; omega) hbnd.1
    have hhi : Dyad.Le (orbitPt m) (Dyad.ofNat (3 + 2 * m)) := Dyad.le_of_lt hbnd.2
    have hb := hBump m hm (orbitPt m) hlo hhi
    have hsub_gt2 : Dyad.Lt Dyad.two (Dyad.subNat (orbitPt m) (2 * m)) := by
      have h1 := hbnd.1
      simp only [Dyad.Lt, Dyad.two, Dyad.ofNat, Dyad.subNat] at h1 ⊢
      have hc : ((2 + 2 * m : Nat) : Int) = 2 + ((2 * m : Nat) : Int) := Int.natCast_add 2 (2 * m)
      rw [hc, Int.add_mul] at h1; omega
    have hsub_le3 : Dyad.Le (Dyad.subNat (orbitPt m) (2 * m)) Dyad.three := by
      have h2 := hbnd.2
      simp only [Dyad.Le, Dyad.Lt, Dyad.three, Dyad.ofNat, Dyad.subNat] at h2 ⊢
      have hc : ((3 + 2 * m : Nat) : Int) = 3 + ((2 * m : Nat) : Int) := Int.natCast_add 3 (2 * m)
      rw [hc, Int.add_mul] at h2; omega
    have hbb := baseBump_on_two_to_three hsub_gt2 hsub_le3
    have hmid := Dyad.eqv_trans hb (Dyad.addNat_congr (2 * m) hbb)
    have hgt1 : Dyad.Lt Dyad.one (Dyad.addNat (2 * m) (Dyad.half (Dyad.addNat 3 (Dyad.subNat (orbitPt m) (2 * m))))) := by
      have h2 := hsub_gt2
      simp only [Dyad.Lt, Dyad.one, Dyad.two, Dyad.addNat, Dyad.half, Dyad.subNat] at h2 ⊢
      rw [Int.pow_succ]
      have hp := Dyad.pow2_pos_int (orbitPt m).exp
      have hnn : (0 : Int) ≤ ((2 * m : Nat) : Int) * ((2 ^ (orbitPt m).exp : Int) * 2) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (Int.mul_pos hp (by decide)))
      omega
    have h5 := evalDAG_gate5_gt_one k hgt1
    refine Dyad.eqv_trans (G5.congr hmid) (Dyad.eqv_trans h5 ?_)
    simp only [Dyad.Eqv, Dyad.addNat, Dyad.half, Dyad.subNat, orbitPt]
    rw [Int.pow_succ (2 : Int) (m + 1)]
    congr 1
    have hstep : ((2 * (m + 1) + 3 : Nat) : Int) = ((2 * m : Nat) : Int) + 5 := by omega
    have h3 : ((2 * m + 3 : Nat) : Int) = ((2 * m : Nat) : Int) + 3 := Int.natCast_add (2 * m) 3
    rw [hstep, h3]
    simp only [Int.add_mul]
    have e1 : ((2 * m : Nat) : Int) * ((2 ^ (m + 1) : Int) * 2) = ((2 * m : Nat) : Int) * (2 ^ (m + 1) : Int) * 2 := (Int.mul_assoc _ _ _).symm
    omega

/-- Exact closed-form specification for the iterated gate `F_j = iterGate k j = F_0^{2^j}`! -/
theorem evalDAG_iterGate_spec (k : Nat) :
    ∀ j, j ≤ k →
      let Fj := evalDAG (combShiftDAG k) (iterGate k j)
      (∀ x : Dyad, Dyad.Lt Dyad.one x → Dyad.Le (Dyad.addNat (2 * 2 ^ j) x) (Fj.fwd x)) ∧
      (∀ m : Nat, Dyad.Eqv (Fj.fwd (Dyad.ofNat (2 * m + 1))) (Dyad.ofNat (2 * m + 1 + 2 * 2 ^ j))) ∧
      (∀ m : Nat, m < 2 ^ k →
        Dyad.Le (Dyad.addNat (2 * m + 2 + 2 * 2 ^ j) Dyad.halfOne) (Fj.fwd (Dyad.ofNat (2 * m + 2)))) ∧
      (∀ m : Nat, m + 2 ^ j ≤ 2 ^ k →
        Dyad.Eqv (Fj.fwd (orbitPt m)) (orbitPt (m + 2 ^ j))) := by
  intro j
  induction j with
  | zero =>
    intro _
    rcases evalDAG_stepGate_spec k with ⟨hGe, hOdd, hEven, hOrb⟩
    simp only [iterGate, Nat.pow_zero, Nat.mul_one]
    refine ⟨hGe, fun m => by simpa [Nat.add_assoc] using hOdd m, ?_, hOrb⟩
    intro m hm
    have he := hEven m hm
    refine (Dyad.le_congr (Dyad.eqv_refl _) he).mpr ?_
    simp only [Dyad.Le, Dyad.addNat, Dyad.halfOne, Dyad.fiveHalves]; omega
  | succ j' ih =>
    intro hj
    rcases ih (by omega) with ⟨hGe, hOdd, hEven, hOrb⟩
    have hcat := evalDAG_at_cat (combShiftDAG_wf k)
      (by rw [combShiftDAG_length]; simp [iterGate, stepGate]; omega)
      (combShiftDAG_getD_iter k j' (by omega))
    dsimp only; rw [hcat]
    let Fj := evalDAG (combShiftDAG k) (iterGate k j')
    have hFj_mono : DyadHomeo.Mono Fj :=
      evalDAG_mono (combShiftDAG_wf k) (iterGate k j' + 1) (iterGate k j')
        (by rw [combShiftDAG_length]; cases j' <;> simp [iterGate, stepGate] <;> omega) (Nat.lt_succ_self _)
    have hpow : 2 * 2 ^ (j' + 1) = 2 * 2 ^ j' + 2 * 2 ^ j' := by rw [Nat.pow_succ]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      unfold DyadHomeo.comp; dsimp only
      have h1 := hGe x hx
      have hgt1 : Dyad.Lt Dyad.one (Fj.fwd x) := by
        have hle : Dyad.Le x (Dyad.addNat (2 * 2 ^ j') x) := by
          simp only [Dyad.Le, Dyad.addNat]
          apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt (Dyad.pow2_pos_int x.exp))
          have := Int.mul_nonneg (Int.natCast_nonneg (2 * 2 ^ j')) (Int.le_of_lt (Dyad.pow2_pos_int x.exp))
          omega
        exact Dyad.lt_of_lt_of_le hx (Dyad.le_trans hle h1)
      have h2 := hGe (Fj.fwd x) hgt1
      have h3 := Dyad.le_trans (Dyad.addNat_le_addNat (2 * 2 ^ j') |>.mpr h1) h2
      have h4 := Dyad.addNat_addNat (2 * 2 ^ j') (2 * 2 ^ j') x
      rw [hpow]
      exact (Dyad.le_congr h4 (Dyad.eqv_refl _)).mp h3
    · intro m
      unfold DyadHomeo.comp; dsimp only
      have h1 := hOdd m
      have h2 := hOdd (m + 2 ^ j')
      have heq1 : 2 * (m + 2 ^ j') + 1 = 2 * m + 1 + 2 * 2 ^ j' := by omega
      rw [heq1] at h2
      have heq2 : 2 * m + 1 + 2 * 2 ^ j' + 2 * 2 ^ j' = 2 * m + 1 + 2 * 2 ^ (j' + 1) := by omega
      rw [heq2] at h2
      exact Dyad.eqv_trans (Fj.congr h1) h2
    · intro m hm
      unfold DyadHomeo.comp; dsimp only
      have h1 := hEven m hm
      have hgt1 : Dyad.Lt Dyad.one (Dyad.addNat (2 * m + 2 + 2 * 2 ^ j') Dyad.halfOne) := by
        simp only [Dyad.Lt, Dyad.one, Dyad.addNat, Dyad.halfOne]; omega
      have h2 := hGe _ hgt1
      have h3 := Dyad.le_trans h2 (hFj_mono h1)
      have h4 := Dyad.addNat_addNat (2 * m + 2 + 2 * 2 ^ j') (2 * 2 ^ j') Dyad.halfOne
      have hsum : 2 * m + 2 + 2 * 2 ^ j' + 2 * 2 ^ j' = 2 * m + 2 + 2 * 2 ^ (j' + 1) := by omega
      rw [hsum] at h4
      exact (Dyad.le_congr h4 (Dyad.eqv_refl _)).mp h3
    · intro m hm
      unfold DyadHomeo.comp; dsimp only
      have hpow1 : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_two]
      have h1 := hOrb m (by omega)
      have h2 := hOrb (m + 2 ^ j') (by omega)
      have hfin := Dyad.eqv_trans (Fj.congr h1) h2
      have heq : m + 2 ^ j' + 2 ^ j' = m + 2 ^ (j' + 1) := by omega
      rwa [heq] at hfin

-- =============================================================================
-- SECTION 2: PARADIGM (a) — `FusedDetLCRangeTable` (Coalesce OFF & Arbitrary
--            Sound Coalescing ON), 3-Point Convexity Non-Collinearity, &
--            Constructive Pigeonhole Lower Bound (`≥ 2^k`)
-- =============================================================================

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

/-- Interval convexity of `MergedBitPiece.InDom`. -/
theorem inDom_convex {pc : MergedBitPiece} {x y z : Dyad}
    (hx : pc.InDom x) (hz : pc.InDom z) (hxy : Dyad.Le x y) (hyz : Dyad.Le y z) :
    pc.InDom y := by
  refine ⟨Dyad.lt_of_lt_of_le hx.1 hxy, ?_⟩
  cases hhi : pc.hi with
  | none => trivial
  | some u =>
    have hzu := hz.2; rw [hhi] at hzu
    exact Dyad.le_trans hyz hzu
def apply (pc : MergedBitPiece) (x : Dyad) : Dyad :=
  Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset
theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)

/-- **Universal 3-Point Non-Collinearity Affine Exclusion Lemma**:
    For ANY affine piece `pc` sound for `h`, if `pc` covers `a, b, c` with equal step
    `b - a ≈ c - b`, then `h(b) - h(a) ≈ h(c) - h(b)`! -/
theorem affine_piece_equal_step {pc : MergedBitPiece} {h : DyadHomeo}
    (hs : pc.Sound h) {a b c : Dyad}
    (ha : pc.InDom a) (hb : pc.InDom b) (hc : pc.InDom c)
    (hstep : Dyad.Eqv (Dyad.sub b a) (Dyad.sub c b)) :
    Dyad.Eqv (Dyad.sub (h.fwd b) (h.fwd a)) (Dyad.sub (h.fwd c) (h.fwd b)) := by
  have hba : Dyad.Eqv (Dyad.sub (h.fwd b) (h.fwd a)) (Dyad.scale2 (Dyad.sub b a) pc.slope) := by
    have h1 := Dyad.sub_congr (Dyad.eqv_trans (hs b hb) (pc.apply_eqv_std b))
                              (Dyad.eqv_trans (hs a ha) (pc.apply_eqv_std a))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.sub_add_right_cancel _ _ _)
      (Dyad.eqv_symm (Dyad.scale2_sub_dyad b a pc.slope)))
  have hcb : Dyad.Eqv (Dyad.sub (h.fwd c) (h.fwd b)) (Dyad.scale2 (Dyad.sub c b) pc.slope) := by
    have h1 := Dyad.sub_congr (Dyad.eqv_trans (hs c hc) (pc.apply_eqv_std c))
                              (Dyad.eqv_trans (hs b hb) (pc.apply_eqv_std b))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.sub_add_right_cancel _ _ _)
      (Dyad.eqv_symm (Dyad.scale2_sub_dyad c b pc.slope)))
  exact Dyad.eqv_trans hba (Dyad.eqv_trans (Dyad.scale2_congr pc.slope hstep) (Dyad.eqv_symm hcb))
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
    rw [h1, h2]; simp only [Dyad.Lt, Dyad.add, Dyad.sub, Dyad.one]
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
      rw [h1, h2]; simp only [Dyad.Le, Dyad.add, Dyad.sub, Dyad.one]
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
theorem pieceGenx_sound (x : Dyad) : (pieceGenx x).Sound DyadHomeo.genx := by
  unfold pieceGenx; cases Dyad.leb x Dyad.one
  · intro y hy
    have h1 := DyadHomeo.genx_of_gt_one hy.1
    have h2 := Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std y)
      (Dyad.add_congr (Dyad.scale2_zero y) (Dyad.eqv_refl Dyad.one))
    exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_eqv_add_one y)) (Dyad.eqv_symm h2)
  · intro y hy
    exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one hy.2)
      (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std y) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_one y))))
theorem pieceGenX_sound (x : Dyad) : (pieceGenX x).Sound DyadHomeo.genX := by
  unfold pieceGenX; cases Dyad.leb x Dyad.two
  · intro y hy
    have h1 := DyadHomeo.genX_of_gt_two hy.1
    have h2 := Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std y)
      (Dyad.add_congr (Dyad.scale2_zero y) (Dyad.eqv_refl Dyad.negOne))
    have h3 : Dyad.Eqv (Dyad.subOne y) (Dyad.add y Dyad.negOne) := by
      simp only [Dyad.Eqv, Dyad.subOne, Dyad.add, Dyad.negOne, Dyad.ofNat_pow2]; simp
      have hsub : y.num - (2 ^ y.exp : Int) = y.num + -(2 ^ y.exp : Int) := by omega
      rw [hsub]
    exact Dyad.eqv_trans (Dyad.eqv_trans h1 h3) (Dyad.eqv_symm h2)
  · intro y hy
    exact Dyad.eqv_trans (DyadHomeo.genX_of_le_two hy.2)
      (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std y) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one y))))
theorem pieceGenx_inDom {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : (pieceGenx x).InDom x := by
  unfold pieceGenx; cases h : Dyad.leb x Dyad.one
  · exact ⟨Dyad.leb_false_iff.mp h, trivial⟩
  · exact ⟨hx, Dyad.leb_true_iff.mp h⟩
theorem pieceGenX_inDom {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : (pieceGenX x).InDom x := by
  unfold pieceGenX; cases h : Dyad.leb x Dyad.two
  · exact ⟨Dyad.leb_false_iff.mp h, trivial⟩
  · exact ⟨hx, Dyad.leb_true_iff.mp h⟩
theorem pieceLiftLow_sound (u : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift u) := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.lift_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))
theorem pieceBFFirewall_sound (u : DyadHomeo) : pieceBFFirewall.Sound (DyadHomeo.betaFreeBridge u) := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.betaFreeBridge_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceBFFirewall.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))

end MergedBitPiece

/-- Constructive `List.filter` length drop when at least one element fails `p`. -/
theorem filter_length_lt_of_exists_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∃ a ∈ xs, p a = false) → (xs.filter p).length < xs.length
  | [], ⟨_, hm, _⟩ => by cases hm
  | x :: rest, ⟨a, hm, hpa⟩ => by
    cases hpx : p x with
    | false =>
      simp only [List.filter, hpx]
      have hle : (rest.filter p).length ≤ rest.length := List.length_filter_le p rest
      simp only [List.length_cons]; omega
    | true =>
      simp only [List.filter, hpx, List.length_cons]
      cases hm with
      | head => rw [hpx] at hpa; cases hpa
      | tail _ hmr =>
        have ih := filter_length_lt_of_exists_false p rest ⟨a, hmr, hpa⟩
        omega

/-- **Universal Constructive Affine-Covering Pigeonhole Lower Bound (`sound_covering_length_ge`)**:
    If `xs` is a list of points such that NO single sound affine piece of `h` can cover two
    distinct elements of `xs`, then EVERY sound piece table `tbl` covering all `x ∈ xs`
    MUST satisfy `xs.length ≤ tbl.length`! (Covers BOTH coalescing-OFF and ANY sound coalescing-ON!) -/
theorem sound_covering_length_ge (h : DyadHomeo) :
    ∀ (xs : List Dyad) (tbl : List MergedBitPiece),
      (∀ pc ∈ tbl, pc.Sound h) →
      (∀ x ∈ xs, ∃ pc ∈ tbl, pc.InDom x) →
      xs.Pairwise (fun x y => ∀ pc : MergedBitPiece, pc.Sound h → pc.InDom x → ¬ pc.InDom y) →
      xs.length ≤ tbl.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: rest, tbl, hsound, hcov, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hsep, hpw_rest⟩
    rcases hcov x (List.Mem.head _) with ⟨pcx, hpcx_mem, hpcx_dom⟩
    let tbl' := tbl.filter (fun pc => !pc.inDomBool x)
    have hlt : tbl'.length < tbl.length := by
      apply filter_length_lt_of_exists_false
      refine ⟨pcx, hpcx_mem, ?_⟩
      rw [(pcx.inDomBool_true_iff x).mpr hpcx_dom]; rfl
    have hsound' : ∀ pc ∈ tbl', pc.Sound h := fun pc hm =>
      hsound pc (List.mem_filter.mp hm).1
    have hcov' : ∀ y ∈ rest, ∃ pc ∈ tbl', pc.InDom y := by
      intro y hy
      rcases hcov y (List.Mem.tail _ hy) with ⟨pcy, hpcy_mem, hpcy_dom⟩
      refine ⟨pcy, List.mem_filter.mpr ⟨hpcy_mem, ?_⟩, hpcy_dom⟩
      cases hb : pcy.inDomBool x with
      | false => rfl
      | true =>
        exact False.elim (hsep y hy pcy (hsound pcy hpcy_mem) ((pcy.inDomBool_true_iff x).mp hb) hpcy_dom)
    have ih := sound_covering_length_ge h rest tbl' hsound' hcov' hpw_rest
    simp only [List.length_cons]; omega
private theorem orbit_mid_three_inDom {m1 m2 : Nat} (hlt : m1 < m2) {pc : MergedBitPiece}
    (h1 : pc.InDom (orbitPt m1)) (h2 : pc.InDom (orbitPt m2)) :
    let a := Dyad.ofNat (3 + 2 * m1)
    let b := Dyad.addNat (2 * (m1 + 1)) Dyad.threeHalves
    let c := Dyad.ofNat (4 + 2 * m1)
    pc.InDom a ∧ pc.InDom b ∧ pc.InDom c ∧ Dyad.Eqv (Dyad.sub b a) (Dyad.sub c b) := by
  have hb1 := orbitPt_bounds m1; have hb2 := orbitPt_bounds m2
  refine ⟨MergedBitPiece.inDom_convex h1 h2 (Dyad.le_of_lt hb1.2)
            (Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat]; omega) (Dyad.le_of_lt hb2.1)),
          MergedBitPiece.inDom_convex h1 h2
            (Dyad.le_trans (Dyad.le_of_lt hb1.2) (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves]; omega))
            (Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves]; omega) (Dyad.le_of_lt hb2.1)),
          MergedBitPiece.inDom_convex h1 h2
            (Dyad.le_trans (Dyad.le_of_lt hb1.2) (by simp only [Dyad.Le, Dyad.ofNat]; omega))
            (Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat]; omega) (Dyad.le_of_lt hb2.1)),
          by simp only [Dyad.Eqv, Dyad.sub, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves]; omega⟩
private theorem combGate_at_mid_b (k m1 : Nat) (hm : m1 + 1 < 2 ^ k) :
    Dyad.Eqv ((evalDAG (combShiftDAG k) (combGate k k)).fwd (Dyad.addNat (2 * (m1 + 1)) Dyad.threeHalves))
      (Dyad.ofNat (4 + 2 * m1)) := by
  rcases evalDAG_combGate_spec k k (Nat.le_refl k) with ⟨_, _, _, hBump⟩
  let b := Dyad.addNat (2 * (m1 + 1)) Dyad.threeHalves
  have hb := hBump (m1 + 1) hm b
    (by simp only [Dyad.Lt, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, b]; omega)
    (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, b]; omega)
  have hfin : Dyad.Eqv (Dyad.addNat (2 * (m1 + 1)) Dyad.two) (Dyad.ofNat (4 + 2 * m1)) := by
    simp only [Dyad.Eqv, Dyad.addNat, Dyad.two, Dyad.ofNat]; omega
  exact Dyad.eqv_trans hb (Dyad.eqv_trans (Dyad.addNat_congr (2 * (m1 + 1))
    (Dyad.eqv_trans (baseBump.congr (Dyad.subNat_addNat_cancel _ _)) baseBump_at_threeHalves)) hfin)

/-- **3-Point Non-Collinearity Separation on `B_k` (`combGate k k`)** -/
theorem combGate_no_piece_covers_two_orbitPts (k : Nat) {m1 m2 : Nat}
    (hlt : m1 < m2) (hm2 : m2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (combShiftDAG k) (combGate k k)))
    (h1 : pc.InDom (orbitPt m1)) (h2 : pc.InDom (orbitPt m2)) : False := by
  rcases orbit_mid_three_inDom hlt h1 h2 with ⟨ha_in, hb_in, hc_in, hstep⟩
  have heq := MergedBitPiece.affine_piece_equal_step hs ha_in hb_in hc_in hstep
  rcases evalDAG_combGate_spec k k (Nat.le_refl k) with ⟨_, _, _, hBump⟩
  let a := Dyad.ofNat (3 + 2 * m1); let c := Dyad.ofNat (4 + 2 * m1)
  have hfa : Dyad.Eqv ((evalDAG (combShiftDAG k) (combGate k k)).fwd a) a := by
    have hb := hBump m1 (by omega) a (by simp only [Dyad.Lt, Dyad.ofNat, a]; omega) (Dyad.le_refl _)
    have hsub3 : Dyad.Eqv (Dyad.subNat a (2 * m1)) Dyad.three := by simp only [Dyad.Eqv, Dyad.subNat, Dyad.ofNat, Dyad.three, a]; omega
    have hfin : Dyad.Eqv (Dyad.addNat (2 * m1) Dyad.three) a := by simp only [Dyad.Eqv, Dyad.addNat, Dyad.three, Dyad.ofNat, a]; omega
    exact Dyad.eqv_trans hb (Dyad.eqv_trans (Dyad.addNat_congr (2 * m1)
      (Dyad.eqv_trans (baseBump.congr hsub3) (baseBump_ge_three (Dyad.le_refl Dyad.three)))) hfin)
  have hfb := combGate_at_mid_b k m1 (by omega)
  have hfc : Dyad.Eqv ((evalDAG (combShiftDAG k) (combGate k k)).fwd c) (Dyad.addNat (2 * (m1 + 1)) Dyad.fiveHalves) := by
    have hb := hBump (m1 + 1) (by omega) c (by simp only [Dyad.Lt, Dyad.ofNat, c]; omega) (by simp only [Dyad.Le, Dyad.ofNat, c]; omega)
    have hsub : Dyad.Eqv (Dyad.subNat c (2 * (m1 + 1))) Dyad.two := by simp only [Dyad.Eqv, Dyad.subNat, Dyad.ofNat, Dyad.two, c]; omega
    exact Dyad.eqv_trans hb (Dyad.addNat_congr (2 * (m1 + 1)) (Dyad.eqv_trans (baseBump.congr hsub) baseBump_at_two))
  have hbad := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_congr hfb hfa)) (Dyad.eqv_trans heq (Dyad.sub_congr hfc hfb))
  simp only [Dyad.Eqv, Dyad.sub, Dyad.ofNat, Dyad.addNat, Dyad.fiveHalves, a] at hbad; omega

/-- **3-Point Non-Collinearity Separation on `F_0` (`stepGate k`)** -/
theorem stepGate_no_piece_covers_two_orbitPts (k : Nat) {m1 m2 : Nat}
    (hlt : m1 < m2) (hm2 : m2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (combShiftDAG k) (stepGate k)))
    (h1 : pc.InDom (orbitPt m1)) (h2 : pc.InDom (orbitPt m2)) : False := by
  rcases orbit_mid_three_inDom hlt h1 h2 with ⟨ha_in, hb_in, hc_in, hstep⟩
  have heq := MergedBitPiece.affine_piece_equal_step hs ha_in hb_in hc_in hstep
  have hcat := evalDAG_at_cat (combShiftDAG_wf k)
    (by rw [combShiftDAG_length]; simp [stepGate]; omega) (combShiftDAG_getD_step k)
  have hfa : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGate k)).fwd (Dyad.ofNat (3 + 2 * m1))) (Dyad.ofNat (5 + 2 * m1)) := by
    have h := (evalDAG_stepGate_spec k).2.1 (m1 + 1)
    have h1a : 2 * (m1 + 1) + 1 = 3 + 2 * m1 := by omega
    have h2a : 2 * (m1 + 1) + 3 = 5 + 2 * m1 := by omega
    rw [h1a, h2a] at h; exact h
  have hfb : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGate k)).fwd (Dyad.addNat (2 * (m1 + 1)) Dyad.threeHalves)) (Dyad.ofNat (6 + 2 * m1)) := by
    rw [hcat]; unfold DyadHomeo.comp; dsimp only
    have h5 := evalDAG_gate5_gt_one k (by simp only [Dyad.Lt, Dyad.one, Dyad.ofNat]; omega : Dyad.Lt Dyad.one (Dyad.ofNat (4 + 2 * m1)))
    have hfin5 : Dyad.Eqv (Dyad.addNat 2 (Dyad.ofNat (4 + 2 * m1))) (Dyad.ofNat (6 + 2 * m1)) := by simp only [Dyad.Eqv, Dyad.addNat, Dyad.ofNat]; omega
    exact Dyad.eqv_trans ((evalDAG (combShiftDAG k) 5).congr (combGate_at_mid_b k m1 (by omega))) (Dyad.eqv_trans h5 hfin5)
  have hfc : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGate k)).fwd (Dyad.ofNat (4 + 2 * m1))) (Dyad.addNat (4 + 2 * m1) Dyad.fiveHalves) := by
    have h := (evalDAG_stepGate_spec k).2.2.1 (m1 + 1) (by omega)
    have h1c : 2 * (m1 + 1) + 2 = 4 + 2 * m1 := by omega
    rw [h1c] at h; exact h
  have hbad := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_congr hfb hfa)) (Dyad.eqv_trans heq (Dyad.sub_congr hfc hfb))
  simp only [Dyad.Eqv, Dyad.sub, Dyad.ofNat, Dyad.addNat, Dyad.fiveHalves] at hbad; omega

/-- **3-Point Non-Collinearity Separation on `F_k` (`iterGate k k`)**:
    For any `m1 < m2 < 2^k`, NO sound affine piece of `F_k` can cover both `2*m1 + 2` and `2*m2 + 2`! -/
theorem iterGate_no_piece_covers_two_evenPts (k : Nat) {m1 m2 : Nat}
    (hlt : m1 < m2) (hm2 : m2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (combShiftDAG k) (iterGate k k)))
    (h1 : pc.InDom (Dyad.ofNat (2 * m1 + 2))) (h2 : pc.InDom (Dyad.ofNat (2 * m2 + 2))) : False := by
  let a := Dyad.ofNat (2 * m1 + 2)
  let b := Dyad.ofNat (2 * m1 + 3)
  let c := Dyad.ofNat (2 * m1 + 4)
  have hb_in : pc.InDom b := MergedBitPiece.inDom_convex h1 h2
    (by simp only [Dyad.Le, Dyad.ofNat, b]; omega)
    (by simp only [Dyad.Le, Dyad.ofNat, b]; omega)
  have hc_in : pc.InDom c := MergedBitPiece.inDom_convex h1 h2
    (by simp only [Dyad.Le, Dyad.ofNat, c]; omega)
    (by simp only [Dyad.Le, Dyad.ofNat, c]; omega)
  have hstep : Dyad.Eqv (Dyad.sub b a) (Dyad.sub c b) := by
    simp only [Dyad.Eqv, Dyad.sub, Dyad.ofNat, a, b, c]; omega
  have heq := MergedBitPiece.affine_piece_equal_step hs h1 hb_in hc_in hstep
  rcases evalDAG_iterGate_spec k k (Nat.le_refl k) with ⟨_, hOdd, hEven, _⟩
  let Fk := evalDAG (combShiftDAG k) (iterGate k k)
  have hfa := hEven m1 (by omega)
  have hfb := hOdd (m1 + 1)
  have hfc := hEven (m1 + 1) (by omega)
  have h1b : 2 * (m1 + 1) + 1 = 2 * m1 + 3 := by omega
  rw [h1b] at hfb
  have h1c : 2 * (m1 + 1) + 2 = 2 * m1 + 4 := by omega
  rw [h1c] at hfc
  -- Fk(b) - Fk(a) <= 1/2 < 3/2 <= Fk(c) - Fk(b) => contradiction with Fk(b) - Fk(a) ≈ Fk(c) - Fk(b)!
  have hL_lt : Dyad.Lt (Dyad.sub (Fk.fwd b) (Fk.fwd a)) Dyad.one := by
    have hfb' : Dyad.Le (Fk.fwd b) (Dyad.ofNat (2 * m1 + 3 + 2 * 2 ^ k)) := Dyad.le_of_eqv hfb
    change (Dyad.addNat (2 * m1 + 2 + 2 * 2 ^ k) Dyad.halfOne).Le (Fk.fwd a) at hfa
    have h21 : (2 : Int) ^ 1 = 2 := rfl
    simp only [Dyad.Le, Dyad.Lt, Dyad.sub, Dyad.addNat, Dyad.ofNat, Dyad.halfOne, Dyad.one,
               Int.pow_zero, h21, Int.mul_one, Int.one_mul] at hfa hfb' ⊢
    have hp1 := Dyad.pow2_pos_int (Fk.fwd a).exp
    have hp2 := Dyad.pow2_pos_int (Fk.fwd b).exp
    rw [Int.pow_add]
    have hmul1 := Int.mul_le_mul_of_nonneg_right hfa (Int.le_of_lt hp2)
    have hmul2 := Int.mul_le_mul_of_nonneg_right hfb' (Int.le_of_lt hp1)
    have hmul3 : (2 : Int) * ((Fk.fwd b).num * (2 ^ (Fk.fwd a).exp : Int)) ≤
                 (2 : Int) * (((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) * (2 ^ (Fk.fwd b).exp : Int) * (2 ^ (Fk.fwd a).exp : Int)) := by
      have := Int.mul_le_mul_of_nonneg_left hmul2 (by decide : (0 : Int) ≤ 2); simpa [Int.mul_assoc] using this
    have e1 : (1 + ((2 * m1 + 2 + 2 * 2 ^ k : Nat) : Int) * 2) * (2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) =
              (2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) +
              2 * (((2 * m1 + 2 + 2 * 2 ^ k : Nat) : Int) * ((2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int))) := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul]; congr 1; ac_rfl
    have e2 : (Fk.fwd a).num * 2 * (2 ^ (Fk.fwd b).exp : Int) =
              2 * ((Fk.fwd a).num * (2 ^ (Fk.fwd b).exp : Int)) := by ac_rfl
    have e3 : ((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) * (2 ^ (Fk.fwd b).exp : Int) * (2 ^ (Fk.fwd a).exp : Int) =
              ((2 * m1 + 2 + 2 * 2 ^ k : Nat) : Int) * ((2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int)) +
              (2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) := by
      have hc : ((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) = ((2 * m1 + 2 + 2 * 2 ^ k : Nat) : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.add_mul, Int.one_mul]; congr 1 <;> ac_rfl
    have hprod : (0 : Int) < (2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) := Int.mul_pos hp1 hp2
    rw [e1, e2] at hmul1; rw [e3, Int.mul_add] at hmul3
    have hswap : (2 ^ (Fk.fwd b).exp : Int) * (2 ^ (Fk.fwd a).exp : Int) = (2 ^ (Fk.fwd a).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) := Int.mul_comm _ _
    rw [hswap]; omega
  have hR_gt : Dyad.Lt Dyad.one (Dyad.sub (Fk.fwd c) (Fk.fwd b)) := by
    have hfbU : Dyad.Le (Fk.fwd b) (Dyad.ofNat (2 * m1 + 3 + 2 * 2 ^ k)) := Dyad.le_of_eqv hfb
    change (Dyad.addNat (2 * m1 + 4 + 2 * 2 ^ k) Dyad.halfOne).Le (Fk.fwd c) at hfc
    have h21 : (2 : Int) ^ 1 = 2 := rfl
    simp only [Dyad.Le, Dyad.Lt, Dyad.sub, Dyad.addNat, Dyad.ofNat, Dyad.halfOne, Dyad.one,
               Int.pow_zero, h21, Int.mul_one, Int.one_mul] at hfc hfbU ⊢
    have hp1 := Dyad.pow2_pos_int (Fk.fwd c).exp
    have hp2 := Dyad.pow2_pos_int (Fk.fwd b).exp
    rw [Int.pow_add]
    have hmul1 := Int.mul_le_mul_of_nonneg_right hfc (Int.le_of_lt hp2)
    have hmul2 := Int.mul_le_mul_of_nonneg_right hfbU (Int.le_of_lt hp1)
    have hmul3 : (2 : Int) * ((Fk.fwd b).num * (2 ^ (Fk.fwd c).exp : Int)) ≤
                 (2 : Int) * (((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) * (2 ^ (Fk.fwd b).exp : Int) * (2 ^ (Fk.fwd c).exp : Int)) := by
      have := Int.mul_le_mul_of_nonneg_left hmul2 (by decide : (0 : Int) ≤ 2); simpa [Int.mul_assoc] using this
    have e1 : (1 + ((2 * m1 + 4 + 2 * 2 ^ k : Nat) : Int) * 2) * (2 ^ (Fk.fwd c).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) =
              3 * ((2 ^ (Fk.fwd c).exp : Int) * (2 ^ (Fk.fwd b).exp : Int)) +
              2 * (((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) * ((2 ^ (Fk.fwd c).exp : Int) * (2 ^ (Fk.fwd b).exp : Int))) := by
      have hc : (1 + ((2 * m1 + 4 + 2 * 2 ^ k : Nat) : Int) * 2) = 3 + 2 * ((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) := by omega
      rw [hc, Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
    have e2 : (Fk.fwd c).num * 2 * (2 ^ (Fk.fwd b).exp : Int) =
              2 * ((Fk.fwd c).num * (2 ^ (Fk.fwd b).exp : Int)) := by ac_rfl
    have e3 : ((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) * (2 ^ (Fk.fwd b).exp : Int) * (2 ^ (Fk.fwd c).exp : Int) =
              ((2 * m1 + 3 + 2 * 2 ^ k : Nat) : Int) * ((2 ^ (Fk.fwd c).exp : Int) * (2 ^ (Fk.fwd b).exp : Int)) := by ac_rfl
    have hprod : (0 : Int) < (2 ^ (Fk.fwd c).exp : Int) * (2 ^ (Fk.fwd b).exp : Int) := Int.mul_pos hp1 hp2
    rw [e1, e2] at hmul1; rw [e3] at hmul3; omega
  have hL_gt := (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm heq)).mp hR_gt
  exact Dyad.lt_irrefl (Dyad.lt_trans hL_lt hL_gt)

-- Generic flat-list indexed gate-table map shared by `RangeTable`, `PointEvalMemo`, & `TopSignMemo`
def getSlots {α : Type} : List (List α) → Nat → List α
  | [], _ => []
  | h :: _, 0 => h
  | _ :: t, n + 1 => getSlots t n
def insertSlots {α : Type} : List (List α) → Nat → α → List (List α)
  | [], 0, a => [[a]]
  | [], n + 1, a => [] :: insertSlots [] n a
  | h :: t, 0, a => (a :: h) :: t
  | h :: t, n + 1, a => h :: insertSlots t n a
theorem getSlots_insertSlots {α : Type} : ∀ (s : List (List α)) (v i : Nat) (a : α),
    getSlots (insertSlots s v a) i = if i = v then a :: getSlots s i else getSlots s i
  | [], 0, 0, _ => rfl
  | [], 0, _ + 1, _ => rfl
  | [], _ + 1, 0, _ => rfl
  | [], v + 1, i + 1, a => by
    simp only [insertSlots, getSlots, getSlots_insertSlots [] v i a, Nat.succ.injEq]
  | _ :: _, 0, 0, _ => rfl
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: t, v + 1, i + 1, a => by
    simp only [insertSlots, getSlots, getSlots_insertSlots t v i a, Nat.succ.injEq]

structure GateMap (α : Type) where
  slots : List (List α)
def getMap {α : Type} (c : GateMap α) (v : Nat) : List α := getSlots c.slots v
instance {α : Type} : CoeFun (GateMap α) (fun _ => Nat → List α) := ⟨getMap⟩
def emptyMap {α : Type} : GateMap α := ⟨[]⟩
def insertMap {α : Type} (c : GateMap α) (v : Nat) (a : α) : GateMap α :=
  ⟨insertSlots c.slots v a⟩
theorem emptyMap_apply {α : Type} (i : Nat) : getMap (emptyMap : GateMap α) i = [] := rfl
theorem insertMap_apply {α : Type} (c : GateMap α) (v i : Nat) (a : α) :
    getMap (insertMap c v a) i = if i = v then a :: getMap c i else getMap c i :=
  getSlots_insertSlots c.slots v i a
def MapSub {α : Type} (c1 c2 : GateMap α) : Prop := ∀ i : Nat, ∀ a ∈ c1 i, a ∈ c2 i
def sumMapLens {α : Type} (c : GateMap α) : Nat → Nat
  | 0 => 0
  | n + 1 => sumMapLens c n + (c n).length
theorem mapSub_refl {α : Type} (c : GateMap α) : MapSub c c := fun _ _ h => h
theorem mapSub_trans {α : Type} {c1 c2 c3 : GateMap α} (h1 : MapSub c1 c2) (h2 : MapSub c2 c3) :
    MapSub c1 c3 := fun i a hm => h2 i a (h1 i a hm)
theorem mapSub_insertMap {α : Type} (c : GateMap α) (v : Nat) (a : α) :
    MapSub c (insertMap c v a) := by
  intro i q hm; rw [insertMap_apply]
  by_cases h : i = v
  · subst h; simp only [ite_true, List.mem_cons]; exact Or.inr hm
  · simp only [h, ite_false]; exact hm
theorem sumMapLens_empty {α : Type} (S : Nat) : sumMapLens (emptyMap (α := α)) S = 0 := by
  induction S with | zero => rfl | succ n ih => simp [sumMapLens, emptyMap_apply, ih]
theorem sumMapLens_insertMap {α : Type} (c : GateMap α) (v : Nat) (a : α) :
    ∀ S : Nat, v < S → sumMapLens (insertMap c v a) S = sumMapLens c S + 1 := by
  intro S
  induction S with
  | zero => intro hv; omega
  | succ n ih =>
    intro hv; unfold sumMapLens
    by_cases hvn : v = n
    · subst hvn
      have aux : ∀ m, m ≤ v → sumMapLens (insertMap c v a) m = sumMapLens c m := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hm; unfold sumMapLens
          have hne : m' ≠ v := by omega
          have hmeq : (insertMap c v a) m' = c m' := by rw [insertMap_apply]; simp [hne]
          rw [hmeq, ihm (by omega)]
      rw [aux v (Nat.le_refl v), insertMap_apply]; simp; omega
    · have hne : n ≠ v := fun h => hvn h.symm
      have hcur : (insertMap c v a) n = c n := by rw [insertMap_apply]; simp [hne]
      rw [ih (by omega), hcur]; omega
theorem mapLen_le_sumMapLens {α : Type} (c : GateMap α) :
    ∀ (S v : Nat), v < S → (c v).length ≤ sumMapLens c S
  | 0, _, hv => by omega
  | n + 1, v, hv => by
    unfold sumMapLens
    by_cases hvn : v = n
    · subst hvn; omega
    · have ih := mapLen_le_sumMapLens c n v (by omega); omega

-- Executable `FusedDetLCRangeTable` (coalescing-OFF baseline) & `≥ 2^k` lower bound
abbrev DAGCache := GateMap MergedBitPiece
abbrev emptyCache : DAGCache := emptyMap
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
def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop :=
  ∀ v : Nat, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)
theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := by
  intro _ _ _ h; cases h
theorem cacheSound_insertMap {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hc : CacheSound dag c) (hp : pc.Sound (evalDAG dag v)) : CacheSound dag (insertMap c v pc) := by
  intro w hw p hmem; rw [insertMap_apply] at hmem
  by_cases h : w = v
  · subst h; simp only [ite_true, List.mem_cons] at hmem
    cases hmem with | inl heq => subst heq; exact hp | inr htail => exact hc w hw p htail
  · simp only [h, ite_false] at hmem; exact hc w hw p hmem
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

structure RTRes where
  piece  : MergedBitPiece
  out    : Dyad
  cache  : DAGCache
  misses : Nat
  calls  : Nat
def forceDyad {α : Type} (d : Dyad) (k : Dyad → α) : α :=
  match d with | ⟨n, e⟩ => k ⟨n, e⟩
theorem forceDyad_eq {α : Type} (d : Dyad) (k : Dyad → α) : forceDyad d k = k d := by cases d; rfl
def forcePiece {α : Type} (p : MergedBitPiece) (k : MergedBitPiece → α) : α :=
  match p with
  | ⟨⟨ln, le⟩, none, sl, ⟨on, oe⟩⟩ => k ⟨⟨ln, le⟩, none, sl, ⟨on, oe⟩⟩
  | ⟨⟨ln, le⟩, some ⟨hn, he⟩, sl, ⟨on, oe⟩⟩ => k ⟨⟨ln, le⟩, some ⟨hn, he⟩, sl, ⟨on, oe⟩⟩
theorem forcePiece_eq {α : Type} (p : MergedBitPiece) (k : MergedBitPiece → α) : forcePiece p k = k p := by
  rcases p with ⟨⟨_, _⟩, _ | ⟨_, _⟩, _, ⟨_, _⟩⟩ <;> rfl
def bindRT {α : Type} (r : RTRes) (k : MergedBitPiece → Dyad → DAGCache → Nat → Nat → α) : α :=
  match r with | ⟨p, o, c, m, n⟩ => k p o c m n
theorem bindRT_eq {α : Type} (r : RTRes) (k : MergedBitPiece → Dyad → DAGCache → Nat → Nat → α) :
    bindRT r k = k r.piece r.out r.cache r.misses r.calls := by cases r; rfl
def evalRangeTable (dag : List DAGGate) : Nat → DAGCache → Nat → Dyad → RTRes
  | 0, c, _, x => ⟨MergedBitPiece.pieceId, x, c, 0, 1⟩
  | fuel + 1, c, v, x =>
    match findCoveringPiece (c v) x with
    | some pc => forceDyad (pc.apply x) fun y => ⟨pc, y, c, 0, 1⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        forceDyad (MergedBitPiece.pieceId.apply x) fun y => ⟨MergedBitPiece.pieceId, y, insertMap c v MergedBitPiece.pieceId, 1, 1⟩
      | .genx =>
        forcePiece (MergedBitPiece.pieceGenx x) fun pc =>
        forceDyad (pc.apply x) fun y => ⟨pc, y, insertMap c v pc, 1, 1⟩
      | .genX =>
        forcePiece (MergedBitPiece.pieceGenX x) fun pc =>
        forceDyad (pc.apply x) fun y => ⟨pc, y, insertMap c v pc, 1, 1⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          forceDyad (MergedBitPiece.pieceLiftLow.apply x) fun y => ⟨MergedBitPiece.pieceLiftLow, y, insertMap c v MergedBitPiece.pieceLiftLow, 1, 1⟩
        else
          bindRT (evalRangeTable dag fuel c u (Dyad.subOne x)) fun p1 _ c1 m1 n1 =>
          forcePiece (MergedBitPiece.liftPiece p1) fun pc =>
          forceDyad (pc.apply x) fun y => ⟨pc, y, insertMap c1 v pc, m1 + 1, n1 + 1⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          forceDyad (MergedBitPiece.pieceBFFirewall.apply x) fun y => ⟨MergedBitPiece.pieceBFFirewall, y, insertMap c v MergedBitPiece.pieceBFFirewall, 1, 1⟩
        else
          bindRT (evalRangeTable dag fuel c u (Dyad.subOne x)) fun p1 _ c1 m1 n1 =>
          forcePiece (MergedBitPiece.liftPiece p1) fun pLift =>
          forcePiece (MergedBitPiece.comp pLift (MergedBitPiece.pieceGenX (pLift.apply x))) fun pc =>
          forceDyad (pc.apply x) fun y => ⟨pc, y, insertMap c1 v pc, m1 + 1, n1 + 1⟩
      | .cat u w =>
        bindRT (evalRangeTable dag fuel c u x) fun p1 o1 c1 m1 n1 =>
        bindRT (evalRangeTable dag fuel c1 w o1) fun p2 _ c2 m2 n2 =>
        forcePiece (MergedBitPiece.comp p1 p2) fun pc =>
        forceDyad (pc.apply x) fun y => ⟨pc, y, insertMap c2 v pc, m1 + m2 + 1, n1 + n2 + 1⟩
theorem evalRangeTable_preserves_gt {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel : Nat) (c : DAGCache) (v w : Nat) (x : Dyad),
      v < dag.length → v < fuel → v < w → (evalRangeTable dag fuel c v x).cache w = c w := by
  intro fuel
  induction fuel with
  | zero => intro _ v _ _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro c v w x hv hf hvw
    have hgate := hwf v hv; unfold evalRangeTable
    cases findCoveringPiece (c v) x with
    | some _ => simp only [forceDyad_eq]
    | none =>
      dsimp only; have hne : w ≠ v := by omega
      cases hg : dag.getD v .id with
      | id | genx | genX => simp [forcePiece_eq, forceDyad_eq, insertMap_apply, hne]
      | lift u | bfBridge u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp [forceDyad_eq, insertMap_apply, hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false, bindRT_eq, forcePiece_eq, forceDyad_eq, insertMap_apply, hne]
          exact ih c u w (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | cat u z =>
        rw [hg] at hgate; simp only [bindRT_eq, forcePiece_eq, forceDyad_eq, insertMap_apply, hne, ite_false]
        have h1 := ih c u w x (Nat.lt_trans hgate.1 hv) (by omega) (Nat.lt_trans hgate.1 hvw)
        have h2 := ih (evalRangeTable dag f c u x).cache z w (evalRangeTable dag f c u x).out
          (Nat.lt_trans hgate.2 hv) (by omega) (Nat.lt_trans hgate.2 hvw)
        rw [h2, h1]

theorem evalRangeTable_spec {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c →
      let r := evalRangeTable dag fuel c v x
      r.piece.Sound (evalDAG dag v) ∧
      r.piece.InDom x ∧
      r.piece ∈ r.cache v ∧
      Dyad.Eqv r.out ((evalDAG dag v).fwd x) ∧
      CacheSound dag r.cache ∧
      MapSub c r.cache ∧
      r.misses + sumMapLens c dag.length = sumMapLens r.cache dag.length ∧
      r.misses ≤ r.calls := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hc
    have hgate := hwf v hv
    have hdagEq : evalDAG dag v = evalDAGAux dag (f + 1) v := (evalDAG_eq_of_lt_fuel hwf hv hf).symm
    unfold evalRangeTable; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      simp only [forceDyad_eq]; rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩
      have hps := hc v hv pc hmem
      exact ⟨hps, hdom, hmem, Dyad.eqv_symm (hps x hdom), hc, mapSub_refl c, by omega, by omega⟩
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id =>
        simp only [forceDyad_eq]
        have hps : MergedBitPiece.pieceId.Sound (evalDAG dag v) := by rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact MergedBitPiece.pieceId_sound
        have hsum := sumMapLens_insertMap c v MergedBitPiece.pieceId dag.length hv
        exact ⟨hps, ⟨hx, trivial⟩, by simp [insertMap_apply], Dyad.eqv_symm (hps x ⟨hx, trivial⟩),
               cacheSound_insertMap hc hps, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
      | genx =>
        simp only [forcePiece_eq, forceDyad_eq]
        have hps : (MergedBitPiece.pieceGenx x).Sound (evalDAG dag v) := by rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact MergedBitPiece.pieceGenx_sound x
        have hdom := MergedBitPiece.pieceGenx_inDom hx; have hsum := sumMapLens_insertMap c v (MergedBitPiece.pieceGenx x) dag.length hv
        exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
               cacheSound_insertMap hc hps, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
      | genX =>
        simp only [forcePiece_eq, forceDyad_eq]
        have hps : (MergedBitPiece.pieceGenX x).Sound (evalDAG dag v) := by rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact MergedBitPiece.pieceGenX_sound x
        have hdom := MergedBitPiece.pieceGenX_inDom hx; have hsum := sumMapLens_insertMap c v (MergedBitPiece.pieceGenX x) dag.length hv
        exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
               cacheSound_insertMap hc hps, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
      | lift u =>
        rw [hg] at hgate; dsimp only
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := evalDAG_at_lift hwf hv hg
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true, forceDyad_eq]
          have hps : MergedBitPiece.pieceLiftLow.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceLiftLow_sound _
          have hdom : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hsum := sumMapLens_insertMap c v MergedBitPiece.pieceLiftLow dag.length hv
          exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
                 cacheSound_insertMap hc hps, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, bindRT_eq, forcePiece_eq, forceDyad_eq]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hx1 ⊢; omega
          have h1 := ih c u (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) hsub hc
          dsimp only at h1; rcases h1 with ⟨hp1, hd1, _, _, hc1, hsub1, hsum1, hmc1⟩
          have hps : (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).Sound (evalDAG dag v) := by
            rw [hsem]; exact MergedBitPiece.liftPiece_sound hp1
          have hdom : (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).InDom x :=
            (MergedBitPiece.liftPiece_inDom_iff _ x).mpr ⟨hx1, hd1⟩
          have hsum := sumMapLens_insertMap (evalRangeTable dag f c u (Dyad.subOne x)).cache v
            (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece) dag.length hv
          exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
                 cacheSound_insertMap hc1 hps, mapSub_trans hsub1 (mapSub_insertMap _ v _),
                 by rw [hsum, ← hsum1]; omega, by omega⟩
      | bfBridge u =>
        rw [hg] at hgate; dsimp only
        have hsem : evalDAG dag v = DyadHomeo.betaFreeBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only
          rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate hv) (by omega)]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true, forceDyad_eq]
          have hps : MergedBitPiece.pieceBFFirewall.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceBFFirewall_sound _
          have hdom : MergedBitPiece.pieceBFFirewall.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hsum := sumMapLens_insertMap c v MergedBitPiece.pieceBFFirewall dag.length hv
          exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
                 cacheSound_insertMap hc hps, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, bindRT_eq, forcePiece_eq, forceDyad_eq]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hx1 ⊢; omega
          have h1 := ih c u (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) hsub hc
          dsimp only at h1; rcases h1 with ⟨hp1, hd1, _, _, hc1, hsub1, hsum1, hmc1⟩
          have hpL : (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).Sound (DyadHomeo.lift (evalDAG dag u)) :=
            MergedBitPiece.liftPiece_sound hp1
          have hdL : (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).InDom x :=
            (MergedBitPiece.liftPiece_inDom_iff _ x).mpr ⟨hx1, hd1⟩
          have hyPos : Dyad.Lt Dyad.zero ((MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).apply x) := by
            have huPos : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero ((evalDAG dag u).fwd y) := fun y hy => by
              have hfu := evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate hv) (by omega : u < f)
              rw [← hfu]; exact evalDAG_pos hwf f u (Nat.lt_trans hgate hv) (by omega) y hy
            exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (hpL x hdL)).mp (lift_pos huPos hx)
          have hps : (MergedBitPiece.comp (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece)
              (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).apply x))).Sound (evalDAG dag v) := by
            rw [hsem]; exact MergedBitPiece.comp_sound hpL (MergedBitPiece.pieceGenX_sound _)
          have hdom : (MergedBitPiece.comp (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece)
              (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).apply x))).InDom x :=
            (MergedBitPiece.comp_inDom_iff _ _ x).mpr ⟨hdL, MergedBitPiece.pieceGenX_inDom hyPos⟩
          have hsum := sumMapLens_insertMap (evalRangeTable dag f c u (Dyad.subOne x)).cache v
            (MergedBitPiece.comp (MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece)
              (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece (evalRangeTable dag f c u (Dyad.subOne x)).piece).apply x))) dag.length hv
          exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
                 cacheSound_insertMap hc1 hps, mapSub_trans hsub1 (mapSub_insertMap _ v _),
                 by rw [hsum, ← hsum1]; omega, by omega⟩
      | cat u w =>
        rw [hg] at hgate; simp only [bindRT_eq, forcePiece_eq, forceDyad_eq]
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := evalDAG_at_cat hwf hv hg
        have h1 := ih c u x (Nat.lt_trans hgate.1 hv) (by omega) hx hc
        dsimp only at h1; rcases h1 with ⟨hp1, hd1, _, hout1, hc1, hsub1, hsum1, hmc1⟩
        have hyPos : Dyad.Lt Dyad.zero (evalRangeTable dag f c u x).out := by
          have huPos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
            have hfu := evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.1 hv) (by omega : u < f)
            rw [← hfu]; exact evalDAG_pos hwf f u (Nat.lt_trans hgate.1 hv) (by omega) x hx
          exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hout1)).mp huPos
        have h2 := ih (evalRangeTable dag f c u x).cache w (evalRangeTable dag f c u x).out
          (Nat.lt_trans hgate.2 hv) (by omega) hyPos hc1
        dsimp only at h2; rcases h2 with ⟨hp2, hd2, _, _, hc2, hsub2, hsum2, hmc2⟩
        have hps : (MergedBitPiece.comp (evalRangeTable dag f c u x).piece
            (evalRangeTable dag f (evalRangeTable dag f c u x).cache w (evalRangeTable dag f c u x).out).piece).Sound (evalDAG dag v) := by
          rw [hsem]; exact MergedBitPiece.comp_sound hp1 hp2
        have hdom : (MergedBitPiece.comp (evalRangeTable dag f c u x).piece
            (evalRangeTable dag f (evalRangeTable dag f c u x).cache w (evalRangeTable dag f c u x).out).piece).InDom x := by
          refine (MergedBitPiece.comp_inDom_iff _ _ x).mpr ⟨hd1, ?_⟩
          exact (MergedBitPiece.inDom_congr _ (Dyad.eqv_trans (Dyad.eqv_symm (hp1 x hd1)) (Dyad.eqv_symm hout1))).mpr hd2
        have hsum := sumMapLens_insertMap
          (evalRangeTable dag f (evalRangeTable dag f c u x).cache w (evalRangeTable dag f c u x).out).cache v
          (MergedBitPiece.comp (evalRangeTable dag f c u x).piece
            (evalRangeTable dag f (evalRangeTable dag f c u x).cache w (evalRangeTable dag f c u x).out).piece) dag.length hv
        exact ⟨hps, hdom, by simp [insertMap_apply], Dyad.eqv_symm (hps x hdom),
               cacheSound_insertMap hc2 hps, mapSub_trans hsub1 (mapSub_trans hsub2 (mapSub_insertMap _ v _)),
               by rw [hsum, ← hsum2, ← hsum1]; omega, by omega⟩

/-- Key 1-Lipschitz band preservation lemma for `F_0` on `[2n + 2, 2n + 3]`:
    `F_0` maps `[2n + 2, 2n + 3]` into `[2(n+1) + 2, 2(n+1) + 3]` with distance non-increasing! -/
theorem stepGate_band_contractive (k n : Nat) {x y : Dyad}
    (hlo : Dyad.Le (Dyad.ofNat (2 * n + 2)) x)
    (hxy : Dyad.Le x y)
    (hhi : Dyad.Le y (Dyad.ofNat (2 * n + 3))) :
    let F0 := evalDAG (combShiftDAG k) (stepGate k)
    Dyad.Le (Dyad.ofNat (2 * (n + 1) + 2)) (F0.fwd x) ∧
    Dyad.Le (F0.fwd x) (F0.fwd y) ∧
    Dyad.Le (F0.fwd y) (Dyad.ofNat (2 * (n + 1) + 3)) ∧
    Dyad.Le (Dyad.sub (F0.fwd y) (F0.fwd x)) (Dyad.sub y x) := by
  have hcat := evalDAG_at_cat (combShiftDAG_wf k)
    (by rw [combShiftDAG_length]; simp [stepGate]; omega) (combShiftDAG_getD_step k)
  rcases evalDAG_combGate_spec k k (Nat.le_refl k) with ⟨_, hGeHi, hGeSelf, hBump⟩
  dsimp only
  have hF0_mono : DyadHomeo.Mono (evalDAG (combShiftDAG k) (stepGate k)) :=
    evalDAG_mono (combShiftDAG_wf k) (stepGate k + 1) (stepGate k)
      (by rw [combShiftDAG_length]; simp [stepGate]; omega) (Nat.lt_succ_self _)
  have hmono_xy := hF0_mono hxy
  have hodd_hi := (evalDAG_stepGate_spec k).2.1 (n + 1)
  have h1hi : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have h2hi : 2 * (n + 1) + 3 = 2 * (n + 1) + 3 := rfl
  rw [h1hi] at hodd_hi
  have hF0_y_le : Dyad.Le ((evalDAG (combShiftDAG k) (stepGate k)).fwd y) (Dyad.ofNat (2 * (n + 1) + 3)) :=
    Dyad.le_trans (hF0_mono hhi) (Dyad.le_of_eqv hodd_hi)
  have hx_gt1 : Dyad.Lt Dyad.one x :=
    Dyad.lt_of_lt_of_le (by simp only [Dyad.Lt, Dyad.one, Dyad.ofNat]; omega) hlo
  have hF0_x_ge : Dyad.Le (Dyad.ofNat (2 * (n + 1) + 2)) ((evalDAG (combShiftDAG k) (stepGate k)).fwd x) := by
    have hge2 := (evalDAG_stepGate_spec k).1 x hx_gt1
    refine Dyad.le_trans ?_ hge2
    have hadd : Dyad.Le (Dyad.addNat 2 (Dyad.ofNat (2 * n + 2))) (Dyad.addNat 2 x) :=
      (Dyad.addNat_le_addNat 2).mpr hlo
    refine Dyad.le_trans ?_ hadd
    simp only [Dyad.Le, Dyad.addNat, Dyad.ofNat]; omega
  refine ⟨hF0_x_ge, hmono_xy, hF0_y_le, ?_⟩
  -- Now prove F0(y) - F0(x) ≤ y - x by splitting n < 2^k (slope 1/2!) vs n ≥ 2^k (slope 1!)
  rw [hcat]; unfold DyadHomeo.comp; dsimp only
  let Bk := evalDAG (combShiftDAG k) (combGate k k)
  let G5 := evalDAG (combShiftDAG k) 5
  have hy_gt1 : Dyad.Lt Dyad.one y := Dyad.lt_of_lt_of_le hx_gt1 hxy
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hx_gt1
  have hy0 : Dyad.Lt Dyad.zero y := Dyad.lt_trans (by decide) hy_gt1
  have hBx_gt1 : Dyad.Lt Dyad.one (Bk.fwd x) := Dyad.lt_of_lt_of_le hx_gt1 (hGeSelf x hx0)
  have hBy_gt1 : Dyad.Lt Dyad.one (Bk.fwd y) := Dyad.lt_of_lt_of_le hy_gt1 (hGeSelf y hy0)
  have h5x := evalDAG_gate5_gt_one k hBx_gt1
  have h5y := evalDAG_gate5_gt_one k hBy_gt1
  have hdiff5 : Dyad.Eqv (Dyad.sub (G5.fwd (Bk.fwd y)) (G5.fwd (Bk.fwd x)))
                         (Dyad.sub (Bk.fwd y) (Bk.fwd x)) := by
    have h1 := Dyad.sub_congr h5y h5x
    have h2 : Dyad.Eqv (Dyad.sub (Dyad.addNat 2 (Bk.fwd y)) (Dyad.addNat 2 (Bk.fwd x)))
                       (Dyad.sub (Bk.fwd y) (Bk.fwd x)) := by
      simp only [Dyad.Eqv, Dyad.sub, Dyad.addNat]
      congr 1; rw [Int.add_mul, Int.add_mul]
      have e : ((2 : Nat) : Int) * (2 ^ (Bk.fwd y).exp : Int) * (2 ^ (Bk.fwd x).exp : Int) =
               ((2 : Nat) : Int) * (2 ^ (Bk.fwd x).exp : Int) * (2 ^ (Bk.fwd y).exp : Int) := by ac_rfl
      rw [e]; omega
    exact Dyad.eqv_trans h1 h2
  refine (Dyad.le_congr hdiff5 (Dyad.eqv_refl _)).mpr ?_
  by_cases hn : n < 2 ^ k
  · -- Inside bump n: on [2n+2, 2n+3], Bk(z) = (z + 2n + 3)/2!
    have hBk_half : ∀ z : Dyad, Dyad.Le (Dyad.ofNat (2 * n + 2)) z → Dyad.Le z (Dyad.ofNat (2 * n + 3)) →
        Dyad.Eqv (Bk.fwd z) (Dyad.addNat (2 * n) (Dyad.half (Dyad.addNat 3 (Dyad.subNat z (2 * n))))) := by
      intro z hzlo hzhi
      have hlo' : Dyad.Lt (Dyad.ofNat (1 + 2 * n)) z :=
        Dyad.lt_of_lt_of_le (by simp only [Dyad.Lt, Dyad.ofNat]; omega) hzlo
      have hhi' : Dyad.Le z (Dyad.ofNat (3 + 2 * n)) := by
        refine Dyad.le_trans hzhi ?_; simp only [Dyad.Le, Dyad.ofNat]; omega
      have hb := hBump n hn z hlo' hhi'
      cases hgt : Dyad.ltb Dyad.two (Dyad.subNat z (2 * n)) with
      | true =>
        have hz2 := Dyad.ltb_true_iff.mp hgt
        have hz3 : Dyad.Le (Dyad.subNat z (2 * n)) Dyad.three := by
          simp only [Dyad.Le, Dyad.ofNat, Dyad.three, Dyad.subNat] at hzhi ⊢
          have hc : ((2 * n + 3 : Nat) : Int) = 3 + ((2 * n : Nat) : Int) := by omega
          rw [hc, Int.add_mul] at hzhi; omega
        exact Dyad.eqv_trans hb (Dyad.addNat_congr (2 * n) (baseBump_on_two_to_three hz2 hz3))
      | false =>
        have hle2 := Dyad.ltb_false_iff.mp hgt
        have hge2 : Dyad.Le Dyad.two (Dyad.subNat z (2 * n)) := by
          simp only [Dyad.Le, Dyad.ofNat, Dyad.two, Dyad.subNat] at hzlo ⊢
          have hc : ((2 * n + 2 : Nat) : Int) = 2 + ((2 * n : Nat) : Int) := by omega
          rw [hc, Int.add_mul] at hzlo; omega
        have heq2 : Dyad.Eqv (Dyad.subNat z (2 * n)) Dyad.two := by
          unfold Dyad.Le at hle2 hge2; unfold Dyad.Eqv; omega
        have hhalf2 : Dyad.Eqv Dyad.fiveHalves (Dyad.half (Dyad.addNat 3 (Dyad.subNat z (2 * n)))) := by
          refine Dyad.eqv_trans ?_ (Dyad.half_congr (Dyad.addNat_congr 3 (Dyad.eqv_symm heq2)))
          decide
        exact Dyad.eqv_trans hb (Dyad.addNat_congr (2 * n)
          (Dyad.eqv_trans (baseBump.congr heq2) (Dyad.eqv_trans baseBump_at_two hhalf2)))
    have hBx := hBk_half x hlo (Dyad.le_trans hxy hhi)
    have hBy := hBk_half y (Dyad.le_trans hlo hxy) hhi
    refine (Dyad.le_congr (Dyad.sub_congr hBy hBx) (Dyad.eqv_refl _)).mpr ?_
    simp only [Dyad.Le, Dyad.sub, Dyad.addNat, Dyad.half, Dyad.subNat] at hxy ⊢
    simp only [Int.pow_add, Int.pow_succ]
    have hx_sub : (y.num - ((2 * n : Nat) : Int) * (2 ^ y.exp : Int) + ((3 : Nat) : Int) * (2 ^ y.exp : Int) +
        ((2 * n : Nat) : Int) * ((2 ^ y.exp : Int) * 2)) * ((2 ^ x.exp : Int) * 2) -
        (x.num - ((2 * n : Nat) : Int) * (2 ^ x.exp : Int) + ((3 : Nat) : Int) * (2 ^ x.exp : Int) +
        ((2 * n : Nat) : Int) * ((2 ^ x.exp : Int) * 2)) * ((2 ^ y.exp : Int) * 2) =
        2 * (y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int)) := by
      have t1 : ((2 * n : Nat) : Int) * ((2 ^ y.exp : Int) * 2) * ((2 ^ x.exp : Int) * 2) =
                ((2 * n : Nat) : Int) * ((2 ^ x.exp : Int) * 2) * ((2 ^ y.exp : Int) * 2) := by ac_rfl
      have t2 : ((2 * n : Nat) : Int) * (2 ^ y.exp : Int) * ((2 ^ x.exp : Int) * 2) =
                ((2 * n : Nat) : Int) * (2 ^ x.exp : Int) * ((2 ^ y.exp : Int) * 2) := by ac_rfl
      have t3 : ((3 : Nat) : Int) * (2 ^ y.exp : Int) * ((2 ^ x.exp : Int) * 2) =
                ((3 : Nat) : Int) * (2 ^ x.exp : Int) * ((2 ^ y.exp : Int) * 2) := by ac_rfl
      rw [Int.add_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.add_mul, Int.sub_mul, t1, t2, t3]
      have t4 : y.num * ((2 ^ x.exp : Int) * 2) = 2 * (y.num * (2 ^ x.exp : Int)) := by ac_rfl
      have t5 : x.num * ((2 ^ y.exp : Int) * 2) = 2 * (x.num * (2 ^ y.exp : Int)) := by ac_rfl
      rw [t4, t5]; omega
    rw [hx_sub]
    have hp := Int.mul_pos (Dyad.pow2_pos_int y.exp) (Dyad.pow2_pos_int x.exp)
    have h4 : (2 ^ y.exp : Int) * 2 * ((2 ^ x.exp : Int) * 2) = 4 * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int)) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc (2 ^ y.exp : Int) * 2 * ((2 ^ x.exp : Int) * 2)
          = (2 * 2) * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int)) := by ac_rfl
        _ = 4 * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int)) := by rw [h22]
    rw [h4]
    have hnonneg : (0 : Int) ≤ y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hnonneg (Int.le_of_lt hp)) (by decide : (0 : Int) ≤ 2)
    have eL : 2 * (y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int)) * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int)) =
              2 * ((y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int)) * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int))) := by ac_rfl
    have eR : (y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int)) * (4 * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int))) =
              4 * ((y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int)) * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int))) := by ac_rfl
    rw [eL, eR]; omega
  · -- Outside comb (n ≥ 2^k): Bk(x) ≈ x and Bk(y) ≈ y!
    have hx_ge : Dyad.Le (Dyad.ofNat (1 + 2 ^ (k + 1))) x :=
      Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat]; rw [Nat.pow_succ]; omega) hlo
    have hy_ge : Dyad.Le (Dyad.ofNat (1 + 2 ^ (k + 1))) y := Dyad.le_trans hx_ge hxy
    exact Dyad.le_of_eqv (Dyad.sub_congr (hGeHi y hy_ge) (hGeHi x hx_ge))

/-- General iterated 1-Lipschitz band preservation for `F_r = iterGate k r` (`r ≤ k`)! -/
theorem iterGate_band_contractive (k : Nat) :
    ∀ r, r ≤ k → ∀ n : Nat, ∀ x y : Dyad,
      Dyad.Le (Dyad.ofNat (2 * n + 2)) x → Dyad.Le x y → Dyad.Le y (Dyad.ofNat (2 * n + 3)) →
      let Fr := evalDAG (combShiftDAG k) (iterGate k r)
      Dyad.Le (Dyad.ofNat (2 * (n + 2 ^ r) + 2)) (Fr.fwd x) ∧
      Dyad.Le (Fr.fwd x) (Fr.fwd y) ∧
      Dyad.Le (Fr.fwd y) (Dyad.ofNat (2 * (n + 2 ^ r) + 3)) ∧
      Dyad.Le (Dyad.sub (Fr.fwd y) (Fr.fwd x)) (Dyad.sub y x) := by
  intro r
  induction r with
  | zero =>
    intro _ n x y hlo hxy hhi
    simp only [iterGate, Nat.pow_zero]
    exact stepGate_band_contractive k n hlo hxy hhi
  | succ r' ih =>
    intro hr n x y hlo hxy hhi
    have hcat := evalDAG_at_cat (combShiftDAG_wf k)
      (by rw [combShiftDAG_length]; simp [iterGate, stepGate]; omega)
      (combShiftDAG_getD_iter k r' (by omega))
    dsimp only; rw [hcat]; unfold DyadHomeo.comp; dsimp only
    rcases ih (by omega) n x y hlo hxy hhi with ⟨h1lo, h1xy, h1hi, h1sub⟩
    rcases ih (by omega) (n + 2 ^ r') _ _ h1lo h1xy h1hi with ⟨h2lo, h2xy, h2hi, h2sub⟩
    have hpow : n + 2 ^ r' + 2 ^ r' = n + 2 ^ (r' + 1) := by rw [Nat.pow_succ]; omega
    rw [hpow] at h2lo h2hi
    exact ⟨h2lo, h2xy, h2hi, Dyad.le_trans h2sub h1sub⟩

/-- **Universal `iterGate k r` Orbit-Point Separation (`∀ r ≤ k`, `m1 < m2 < 2^k`)**:
    NO sound affine piece of `iterGate k r` can EVER cover both `orbitPt m1` and `orbitPt m2`! -/
theorem iterGate_no_piece_covers_two_orbitPts (k r : Nat) (hr : r ≤ k) {m1 m2 : Nat}
    (hlt : m1 < m2) (hm2 : m2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (combShiftDAG k) (iterGate k r)))
    (h1 : pc.InDom (orbitPt m1)) (h2 : pc.InDom (orbitPt m2)) : False := by
  cases r with
  | zero =>
    simp only [iterGate] at hs
    exact stepGate_no_piece_covers_two_orbitPts k hlt hm2 hs h1 h2
  | succ r' =>
    -- Use a = 2*(m1+1)+1, b = 2*(m1+1)+3/2, c = 2*(m1+1)+2 strictly between orbitPt m1 and orbitPt m2!
    let a := Dyad.ofNat (2 * (m1 + 1) + 1)
    let b := Dyad.addNat (2 * (m1 + 1)) Dyad.threeHalves
    let c := Dyad.ofNat (2 * (m1 + 1) + 2)
    have hb1 := orbitPt_bounds m1
    have hb2 := orbitPt_bounds m2
    have ha_in : pc.InDom a := MergedBitPiece.inDom_convex h1 h2
      (Dyad.le_trans (Dyad.le_of_lt hb1.2) (by simp only [Dyad.Le, Dyad.ofNat, a]; omega))
      (Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat, a]; omega) (Dyad.le_of_lt hb2.1))
    have hb_in : pc.InDom b := MergedBitPiece.inDom_convex h1 h2
      (Dyad.le_trans (Dyad.le_of_lt hb1.2) (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, b]; omega))
      (Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, b]; omega) (Dyad.le_of_lt hb2.1))
    have hc_in : pc.InDom c := MergedBitPiece.inDom_convex h1 h2
      (Dyad.le_trans (Dyad.le_of_lt hb1.2) (by simp only [Dyad.Le, Dyad.ofNat, c]; omega))
      (Dyad.le_trans (by simp only [Dyad.Le, Dyad.ofNat, c]; omega) (Dyad.le_of_lt hb2.1))
    have hstep : Dyad.Eqv (Dyad.sub b a) (Dyad.sub c b) := by
      simp only [Dyad.Eqv, Dyad.sub, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, a, b, c]; omega
    have heq := MergedBitPiece.affine_piece_equal_step hs ha_in hb_in hc_in hstep
    -- Unfold F_{r'+1} = F0 ; F0^{2^{r'+1}-1}: first step maps b -> 2*(m1+2)+2, c -> 2*(m1+2)+5/2!
    -- Even simpler: prove by induction on t: F0^t(b) - F0^t(a) ≥ 1 and F0^t(c) - F0^t(b) ≤ 1/2!
    -- Since F_{r'+1} = F_{r'} ; F_{r'} and F_{r'}(a) = a + 2*2^{r'}, wait:
    -- Directly prove `∀ j ≤ k, F_j(b) ≥ b + 2*2^j + 1/2` AND `F_j(c) - F_j(b) ≤ 1/2`!
    -- Check `F0(b) = 2*(m1+2)+2` and `F0(c) = 2*(m1+2)+5/2`, and ALL remaining steps keep `[F0(b), F0(c)]` in band `[2n+2, 2n+3]`!
    let F0 := evalDAG (combShiftDAG k) (stepGate k)
    have hF0_b : Dyad.Eqv (F0.fwd b) (Dyad.ofNat (2 * (m1 + 2) + 2)) := by
      have hcat := evalDAG_at_cat (combShiftDAG_wf k)
        (by rw [combShiftDAG_length]; simp [stepGate]; omega) (combShiftDAG_getD_step k)
      rcases evalDAG_combGate_spec k k (Nat.le_refl k) with ⟨_, _, _, hBump⟩
      dsimp only [F0]; rw [hcat]; unfold DyadHomeo.comp; dsimp only
      have hlo : Dyad.Lt (Dyad.ofNat (1 + 2 * (m1 + 1))) b := by
        simp only [Dyad.Lt, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, b]; omega
      have hhi : Dyad.Le b (Dyad.ofNat (3 + 2 * (m1 + 1))) := by
        simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.threeHalves, b]; omega
      have hb := hBump (m1 + 1) (by omega) b hlo hhi
      have hsub := Dyad.subNat_addNat_cancel (2 * (m1 + 1)) Dyad.threeHalves
      have hBk := Dyad.eqv_trans hb (Dyad.addNat_congr (2 * (m1 + 1))
        (Dyad.eqv_trans (baseBump.congr hsub) baseBump_at_threeHalves))
      have hgt1 : Dyad.Lt Dyad.one (Dyad.addNat (2 * (m1 + 1)) Dyad.two) := by
        simp only [Dyad.Lt, Dyad.one, Dyad.addNat, Dyad.two]; omega
      have h5 := evalDAG_gate5_gt_one k hgt1
      have hfin : Dyad.Eqv (Dyad.addNat 2 (Dyad.addNat (2 * (m1 + 1)) Dyad.two)) (Dyad.ofNat (2 * (m1 + 2) + 2)) := by
        simp only [Dyad.Eqv, Dyad.addNat, Dyad.two, Dyad.ofNat]; omega
      exact Dyad.eqv_trans ((evalDAG (combShiftDAG k) 5).congr hBk) (Dyad.eqv_trans h5 hfin)
    have hF0_c : Dyad.Eqv (F0.fwd c) (Dyad.addNat (2 * (m1 + 2)) Dyad.fiveHalves) := by
      have h := (evalDAG_stepGate_spec k).2.2.1 (m1 + 1) (by omega)
      have hc1 : 2 * (m1 + 1) + 2 = 2 * (m1 + 2) := by omega
      rw [hc1] at h; exact h
    -- Prove by induction on j ≤ k: F_j(b) ≥ 2*(m1+1) + 2*2^j + 2 AND F_j(c) - F_j(b) ≤ 1/2 AND F_j(b), F_j(c) ∈ band [2*(m1+1+2^j)+2, 2*(m1+1+2^j)+3]!
    have hBand : ∀ j ≤ k,
        let Fj := evalDAG (combShiftDAG k) (iterGate k j)
        Dyad.Le (Dyad.ofNat (2 * (m1 + 1 + 2 ^ j) + 2)) (Fj.fwd b) ∧
        Dyad.Le (Fj.fwd b) (Fj.fwd c) ∧
        Dyad.Le (Fj.fwd c) (Dyad.ofNat (2 * (m1 + 1 + 2 ^ j) + 3)) ∧
        Dyad.Le (Dyad.sub (Fj.fwd c) (Fj.fwd b)) Dyad.halfOne := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [iterGate, Nat.pow_zero]
        have hlo : Dyad.Le (Dyad.ofNat (2 * (m1 + 2) + 2)) (F0.fwd b) := Dyad.le_of_eqv (Dyad.eqv_symm hF0_b)
        have hbc : Dyad.Le (F0.fwd b) (F0.fwd c) :=
          (Dyad.le_congr hF0_b hF0_c).mpr
            (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.fiveHalves]; omega)
        have hhi : Dyad.Le (F0.fwd c) (Dyad.ofNat (2 * (m1 + 2) + 3)) :=
          (Dyad.le_congr hF0_c (Dyad.eqv_refl _)).mpr
            (by simp only [Dyad.Le, Dyad.ofNat, Dyad.addNat, Dyad.fiveHalves]; omega)
        have hsub : Dyad.Le (Dyad.sub (F0.fwd c) (F0.fwd b)) Dyad.halfOne :=
          (Dyad.le_congr (Dyad.sub_congr hF0_c hF0_b) (Dyad.eqv_refl _)).mpr
            (by simp only [Dyad.Le, Dyad.sub, Dyad.ofNat, Dyad.addNat, Dyad.fiveHalves, Dyad.halfOne]; omega)
        exact ⟨hlo, hbc, hhi, hsub⟩
      | succ j' ihj =>
        intro hj
        rcases ihj (by omega) with ⟨hlo, hbc, hhi, hsub⟩
        have hcat := evalDAG_at_cat (combShiftDAG_wf k)
          (by rw [combShiftDAG_length]; simp [iterGate, stepGate]; omega)
          (combShiftDAG_getD_iter k j' (by omega))
        dsimp only; rw [hcat]; unfold DyadHomeo.comp; dsimp only
        rcases iterGate_band_contractive k j' (by omega) (m1 + 1 + 2 ^ j') _ _ hlo hbc hhi with
          ⟨h2lo, h2bc, h2hi, h2sub⟩
        have hpow : m1 + 1 + 2 ^ j' + 2 ^ j' = m1 + 1 + 2 ^ (j' + 1) := by rw [Nat.pow_succ]; omega
        rw [hpow] at h2lo h2hi
        exact ⟨h2lo, h2bc, h2hi, Dyad.le_trans h2sub hsub⟩
    rcases hBand (r' + 1) hr with ⟨hBlo, _, _, hCB_le⟩
    have hFa := (evalDAG_iterGate_spec k (r' + 1) hr).2.1 (m1 + 1)
    let Fr := evalDAG (combShiftDAG k) (iterGate k (r' + 1))
    have hBA_ge1 : Dyad.Le Dyad.one (Dyad.sub (Fr.fwd b) (Fr.fwd a)) := by
      have hFa_le : Dyad.Le (Fr.fwd a) (Dyad.ofNat (2 * (m1 + 1) + 1 + 2 * 2 ^ (r' + 1))) := Dyad.le_of_eqv hFa
      change Dyad.Le (Dyad.ofNat (2 * (m1 + 1 + 2 ^ (r' + 1)) + 2)) (Fr.fwd b) at hBlo
      simp only [Dyad.Le, Dyad.one, Dyad.sub, Dyad.ofNat, Int.pow_zero, Int.mul_one, Int.one_mul] at hBlo hFa_le ⊢
      have hp1 := Dyad.pow2_pos_int (Fr.fwd b).exp
      have hp2 := Dyad.pow2_pos_int (Fr.fwd a).exp
      rw [Int.pow_add]
      have hm1 := Int.mul_le_mul_of_nonneg_right hBlo (Int.le_of_lt hp2)
      have hm2 := Int.mul_le_mul_of_nonneg_right hFa_le (Int.le_of_lt hp1)
      have hc : ((2 * (m1 + 1 + 2 ^ (r' + 1)) + 2 : Nat) : Int) =
                ((2 * (m1 + 1) + 1 + 2 * 2 ^ (r' + 1) : Nat) : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul] at hm1
      have e1 : ((2 * (m1 + 1) + 1 + 2 * 2 ^ (r' + 1) : Nat) : Int) * (2 ^ (Fr.fwd b).exp : Int) * (2 ^ (Fr.fwd a).exp : Int) =
                ((2 * (m1 + 1) + 1 + 2 * 2 ^ (r' + 1) : Nat) : Int) * (2 ^ (Fr.fwd a).exp : Int) * (2 ^ (Fr.fwd b).exp : Int) := by ac_rfl
      rw [Int.add_mul, e1] at hm1; omega
    have hCB_ge1 := (Dyad.le_congr (Dyad.eqv_refl Dyad.one) heq).mp hBA_ge1
    have hbad : Dyad.Le Dyad.one Dyad.halfOne := Dyad.le_trans hCB_ge1 hCB_le
    exact absurd hbad (by decide)

/-- Generic indexed point list `[f m, f (m+1), ..., f (m+n-1)]` shared by `orbitPt` and even points. -/
def seqList (f : Nat → Dyad) : Nat → Nat → List Dyad
  | _, 0 => []
  | m, n + 1 => f m :: seqList f (m + 1) n
theorem seqList_length (f : Nat → Dyad) (m n : Nat) : (seqList f m n).length = n := by
  induction n generalizing m with | zero => rfl | succ n' ih => simp [seqList, ih]
theorem mem_seqList_iff (f : Nat → Dyad) : ∀ (m n : Nat) (x : Dyad),
    x ∈ seqList f m n ↔ ∃ i, m ≤ i ∧ i < m + n ∧ x = f i := by
  intro m n; induction n generalizing m with
  | zero => intro x; simp only [seqList, List.not_mem_nil, false_iff]; rintro ⟨i, h1, h2, _⟩; omega
  | succ n' ih =>
    intro x; simp only [seqList, List.mem_cons, ih (m + 1) x]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨m, Nat.le_refl m, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      by_cases him : i = m
      · subst him; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, by omega, rfl⟩
abbrev orbitPtList (m n : Nat) : List Dyad := seqList orbitPt m n
theorem orbitPtList_length (m n : Nat) : (orbitPtList m n).length = n := seqList_length orbitPt m n
theorem mem_orbitPtList_iff (m n : Nat) (x : Dyad) :
    x ∈ orbitPtList m n ↔ ∃ i, m ≤ i ∧ i < m + n ∧ x = orbitPt i := mem_seqList_iff orbitPt m n x
theorem orbitPtList_pairwise_lt : ∀ (m n : Nat), (orbitPtList m n).Pairwise Dyad.Lt := by
  intro m n; induction n generalizing m with
  | zero => exact List.Pairwise.nil
  | succ n' ih =>
    simp only [orbitPtList, seqList]
    refine List.pairwise_cons.mpr ⟨?_, ih (m + 1)⟩
    intro y hy; rcases (mem_seqList_iff orbitPt (m + 1) n' y).mp hy with ⟨i, h1, _, rfl⟩
    exact orbitPt_strict_mono (by omega)

/-- Cache freshness invariant for `evalRangeTable` on `combShiftDAG k`:
    none of the cached pieces at `iterGate k 0..j` cover any future orbit point `orbitPt i` (`m ≤ i < 2^k`). -/
def RTCacheFreshFrom (c : DAGCache) (k j m : Nat) : Prop :=
  ∀ r, r ≤ j → ∀ pc ∈ c (iterGate k r), ∀ i, m ≤ i → i < 2 ^ k → ¬ pc.InDom (orbitPt i)

/-- **Structural Induction for `evalRangeTable` on `combShiftDAG k`**:
    Evaluating `iterGate k j` at `x ≈ orbitPt m` (`m + 2^j ≤ 2^k`) starting from any sound cache `c`
    fresh from `m` visits ALL `2^j` orbit points `{orbitPt m, ..., orbitPt (m + 2^j - 1)}` at BOTH
    `stepGate k` and `combGate k k`, leaves `r.cache` fresh from `m + 2^j`, and outputs `≈ orbitPt (m + 2^j)`! -/
theorem evalRangeTable_iterGate_covers_orbit (k : Nat) :
    ∀ (j : Nat), j ≤ k → ∀ (fuel : Nat) (c : DAGCache) (m : Nat) (x : Dyad),
      iterGate k j < fuel → m + 2 ^ j ≤ 2 ^ k →
      Dyad.Eqv x (orbitPt m) → CacheSound (combShiftDAG k) c → RTCacheFreshFrom c k j m →
      let r := evalRangeTable (combShiftDAG k) fuel c (iterGate k j) x
      Dyad.Eqv r.out (orbitPt (m + 2 ^ j)) ∧
      CacheSound (combShiftDAG k) r.cache ∧
      MapSub c r.cache ∧
      RTCacheFreshFrom r.cache k j (m + 2 ^ j) ∧
      (∀ i, m ≤ i → i < m + 2 ^ j →
        (∃ pc ∈ r.cache (stepGate k), pc.InDom (orbitPt i)) ∧
        (∃ pc ∈ r.cache (combGate k k), pc.InDom (orbitPt i))) ∧
      r.misses + sumMapLens c (combShiftDAG k).length = sumMapLens r.cache (combShiftDAG k).length ∧
      r.misses ≤ r.calls := by
  intro j
  induction j with
  | zero =>
    intro _ fuel c m x hfuel hm hxe hc hfresh
    have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
    have hv : stepGate k < (combShiftDAG k).length := by rw [hlen]; simp [stepGate]; omega
    have hxPos : Dyad.Lt Dyad.zero x :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxe)).mp (orbitPt_pos m)
    have hspec := evalRangeTable_spec hwf fuel c (stepGate k) x hv hfuel hxPos hc
    dsimp only [iterGate, Nat.pow_zero] at hspec hfuel hm hfresh ⊢
    rcases hspec with ⟨hp, hd, hmem, hout, hc', hsub, hsum, hmc⟩
    have hnone : findCoveringPiece (c (stepGate k)) x = none := by
      cases hf : findCoveringPiece (c (stepGate k)) x with
      | none => rfl
      | some pc =>
        rcases findCoveringPiece_spec hf with ⟨hpc_mem, hpc_dom⟩
        exact False.elim (hfresh 0 (Nat.le_refl 0) pc hpc_mem m (Nat.le_refl m) (by omega)
          ((MergedBitPiece.inDom_congr pc hxe).mp hpc_dom))
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f' =>
      have hget := combShiftDAG_getD_step k
      have hcomb_cov : ∃ pc ∈ (evalRangeTable (combShiftDAG k) (f' + 1) c (stepGate k) x).cache (combGate k k),
          pc.InDom (orbitPt m) := by
        unfold evalRangeTable; rw [hnone]; dsimp only; rw [hget]; simp only [bindRT_eq, forcePiece_eq, forceDyad_eq]
        have hcomb_lt : combGate k k < (combShiftDAG k).length := by
          rw [hlen]; have := combGate_lt_step k k (Nat.le_refl k); omega
        have hcomb_f : combGate k k < f' := by
          have := combGate_lt_step k k (Nat.le_refl k); simp [stepGate] at hfuel; omega
        have hr1 := evalRangeTable_spec hwf f' c (combGate k k) x hcomb_lt hcomb_f hxPos hc
        dsimp only at hr1; rcases hr1 with ⟨_, hd1, hmem1, hout1, hc1, _, _, _⟩
        have hyPos : Dyad.Lt Dyad.zero (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).out := by
          have hposB := evalDAG_pos hwf (combGate k k + 1) (combGate k k) hcomb_lt (Nat.lt_succ_self _) x hxPos
          exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hout1)).mp hposB
        have hr2 := evalRangeTable_spec hwf f' (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).cache 5
          (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).out
          (by rw [hlen]; omega) (by simp [stepGate] at hfuel; omega) hyPos hc1
        dsimp only at hr2; rcases hr2 with ⟨_, _, _, _, _, hsub2, _, _⟩
        exact ⟨_, mapSub_insertMap _ (stepGate k) _ (combGate k k) _ (hsub2 (combGate k k) _ hmem1),
               (MergedBitPiece.inDom_congr _ hxe).mp hd1⟩
      have hout_orb : Dyad.Eqv (evalRangeTable (combShiftDAG k) (f' + 1) c (stepGate k) x).out (orbitPt (m + 1)) :=
        Dyad.eqv_trans hout (Dyad.eqv_trans ((evalDAG (combShiftDAG k) (stepGate k)).congr hxe)
          ((evalDAG_stepGate_spec k).2.2.2 m (by omega)))
      have hfresh' : RTCacheFreshFrom (evalRangeTable (combShiftDAG k) (f' + 1) c (stepGate k) x).cache k 0 (m + 1) := by
        intro r hr pc hpc_mem i hi1 hi2
        have hr0 : r = 0 := by omega
        subst hr0; simp only [iterGate] at hpc_mem ⊢
        simp only [evalRangeTable] at hpc_mem; rw [hnone] at hpc_mem; dsimp only at hpc_mem
        rw [hget] at hpc_mem; simp only [bindRT_eq, forcePiece_eq, forceDyad_eq] at hpc_mem; rw [insertMap_apply] at hpc_mem; simp only [ite_true, List.mem_cons] at hpc_mem
        cases hpc_mem with
        | inl hnew =>
          subst hnew
          have hdom_m : (evalRangeTable (combShiftDAG k) (f' + 1) c (stepGate k) x).piece.InDom (orbitPt m) :=
            (MergedBitPiece.inDom_congr _ hxe).mp hd
          have hpc_eq : (evalRangeTable (combShiftDAG k) (f' + 1) c (stepGate k) x).piece =
              MergedBitPiece.comp (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).piece
                (evalRangeTable (combShiftDAG k) f' (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).cache 5
                  (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).out).piece := by
            rw [evalRangeTable]; rw [hnone]; dsimp only; rw [hget]; simp only [bindRT_eq, forcePiece_eq, forceDyad_eq]
          rw [← hpc_eq]; intro hdom_i
          exact stepGate_no_piece_covers_two_orbitPts k (by omega) hi2 hp hdom_m hdom_i
        | inr hold =>
          have hp2 := evalRangeTable_preserves_gt hwf f'
            (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).cache 5 (stepGate k)
            (evalRangeTable (combShiftDAG k) f' c (combGate k k) x).out
            (by rw [hlen]; omega) (by simp [stepGate] at hfuel; omega) (by simp [stepGate]; omega)
          have hp1 := evalRangeTable_preserves_gt hwf f' c (combGate k k) (stepGate k) x
            (by rw [hlen]; have := combGate_lt_step k k (Nat.le_refl k); omega)
            (by have := combGate_lt_step k k (Nat.le_refl k); simp [stepGate] at hfuel; omega)
            (combGate_lt_step k k (Nat.le_refl k))
          rw [hp2, hp1] at hold; exact hfresh 0 (Nat.le_refl 0) pc hold i (by omega) hi2
      refine ⟨hout_orb, hc', hsub, hfresh', ?_, hsum, hmc⟩
      intro i hi1 hi2
      have him : i = m := by omega
      subst him
      exact ⟨⟨_, hmem, (MergedBitPiece.inDom_congr _ hxe).mp hd⟩, hcomb_cov⟩
  | succ j' ih =>
    intro hj fuel c m x hfuel hm hxe hc hfresh
    have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
    have hv : iterGate k (j' + 1) < (combShiftDAG k).length := by rw [hlen]; simp [iterGate, stepGate]; omega
    have hpow : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_two]
    have hnone : findCoveringPiece (c (iterGate k (j' + 1))) x = none := by
      cases hf : findCoveringPiece (c (iterGate k (j' + 1))) x with
      | none => rfl
      | some pc =>
        rcases findCoveringPiece_spec hf with ⟨hpc_mem, hpc_dom⟩
        have hpos : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_pow _ _ (by decide)
        exact False.elim (hfresh (j' + 1) (Nat.le_refl _) pc hpc_mem m (Nat.le_refl m) (by omega)
          ((MergedBitPiece.inDom_congr pc hxe).mp hpc_dom))
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f' =>
      have hget := combShiftDAG_getD_iter k j' (by omega)
      have hj_lt_f : iterGate k j' < f' := by cases j' <;> simp [iterGate, stepGate] at hfuel ⊢ <;> omega
      have h2j_pos : 1 ≤ 2 ^ j' := Nat.one_le_pow _ _ (by decide)
      have hm1 : m + 2 ^ j' ≤ 2 ^ k := by rw [hpow] at hm; omega
      have hm2 : m + 2 ^ j' + 2 ^ j' ≤ 2 ^ k := by rw [hpow] at hm; omega
      have hr1 := ih (by omega) f' c m x hj_lt_f hm1 hxe hc (fun r hr => hfresh r (by omega))
      dsimp only at hr1; rcases hr1 with ⟨hout1, hc1, hsub1, hfresh1, hcov1, _, _⟩
      have hr2 := ih (by omega) f' (evalRangeTable (combShiftDAG k) f' c (iterGate k j') x).cache
        (m + 2 ^ j') (evalRangeTable (combShiftDAG k) f' c (iterGate k j') x).out
        hj_lt_f hm2 hout1 hc1 hfresh1
      dsimp only at hr2; rcases hr2 with ⟨_, _, hsub2, hfresh2, hcov2, _, _⟩
      have hxPos : Dyad.Lt Dyad.zero x :=
        (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxe)).mp (orbitPt_pos m)
      have hspec := evalRangeTable_spec hwf (f' + 1) c (iterGate k (j' + 1)) x hv hfuel hxPos hc
      dsimp only at hspec; rcases hspec with ⟨hp, hd, _, hout_s, hc', hsub', hsum', hmc'⟩
      have hunf : evalRangeTable (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x =
        let r1 := evalRangeTable (combShiftDAG k) f' c (iterGate k j') x
        let r2 := evalRangeTable (combShiftDAG k) f' r1.cache (iterGate k j') r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertMap r2.cache (iterGate k (j' + 1)) pc,
          r1.misses + r2.misses + 1, r1.calls + r2.calls + 1⟩ := by
        rw [evalRangeTable]; dsimp only; rw [hnone]; dsimp only; rw [hget]; simp only [bindRT_eq, forcePiece_eq, forceDyad_eq]
      have hout_fin : Dyad.Eqv (evalRangeTable (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).out
          (orbitPt (m + 2 ^ (j' + 1))) :=
        Dyad.eqv_trans hout_s (Dyad.eqv_trans ((evalDAG (combShiftDAG k) (iterGate k (j' + 1))).congr hxe)
          ((evalDAG_iterGate_spec k (j' + 1) hj).2.2.2 m hm))
      have hfresh' : RTCacheFreshFrom (evalRangeTable (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).cache
          k (j' + 1) (m + 2 ^ (j' + 1)) := by
        intro r hr pc hpc_mem i hi1 hi2
        rw [hunf] at hpc_mem; dsimp only at hpc_mem; rw [insertMap_apply] at hpc_mem
        by_cases hreq : r = j' + 1
        · subst hreq; simp only [ite_true, List.mem_cons] at hpc_mem
          cases hpc_mem with
          | inl hnew =>
            subst hnew
            have hdom_m : (evalRangeTable (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).piece.InDom (orbitPt m) :=
              (MergedBitPiece.inDom_congr _ hxe).mp hd
            rw [hunf] at hdom_m hp; dsimp only at hdom_m hp; intro hdom_i
            have hlt_mi : m < i := by have := Nat.one_le_pow (j' + 1) 2 (by decide); omega
            exact iterGate_no_piece_covers_two_orbitPts k (j' + 1) hj hlt_mi hi2 hp hdom_m hdom_i
          | inr hold =>
            have hlt_g : iterGate k j' < iterGate k (j' + 1) := by cases j' <;> simp [iterGate, stepGate] <;> omega
            have hj_lt_len : iterGate k j' < (combShiftDAG k).length := by
              rw [hlen]; cases j' <;> simp [iterGate, stepGate] <;> omega
            have hp2 := evalRangeTable_preserves_gt hwf f'
              (evalRangeTable (combShiftDAG k) f' c (iterGate k j') x).cache (iterGate k j') (iterGate k (j' + 1))
              (evalRangeTable (combShiftDAG k) f' c (iterGate k j') x).out hj_lt_len hj_lt_f hlt_g
            have hp1 := evalRangeTable_preserves_gt hwf f' c (iterGate k j') (iterGate k (j' + 1)) x hj_lt_len hj_lt_f hlt_g
            rw [hp2, hp1] at hold; exact hfresh (j' + 1) (Nat.le_refl _) pc hold i (by omega) hi2
        · have hne_g : iterGate k r ≠ iterGate k (j' + 1) := by cases r <;> simp [iterGate, stepGate] <;> omega
          simp only [hne_g, ite_false] at hpc_mem
          rw [hpow] at hi1; exact hfresh2 r (by omega) pc hpc_mem i (by omega) hi2
      have hcov' : ∀ i, m ≤ i → i < m + 2 ^ (j' + 1) →
          (∃ pc ∈ (evalRangeTable (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).cache (stepGate k), pc.InDom (orbitPt i)) ∧
          (∃ pc ∈ (evalRangeTable (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).cache (combGate k k), pc.InDom (orbitPt i)) := by
        intro i hi1 hi2; rw [hunf]; dsimp only
        by_cases hlow : i < m + 2 ^ j'
        · rcases hcov1 i hi1 hlow with ⟨⟨p1, hm1, hd1⟩, ⟨p2, hm2, hd2⟩⟩
          exact ⟨⟨p1, mapSub_insertMap _ _ _ _ _ (hsub2 _ _ hm1), hd1⟩,
                 ⟨p2, mapSub_insertMap _ _ _ _ _ (hsub2 _ _ hm2), hd2⟩⟩
        · rcases hcov2 i (by omega) (by omega) with ⟨⟨p1, hm1, hd1⟩, ⟨p2, hm2, hd2⟩⟩
          exact ⟨⟨p1, mapSub_insertMap _ _ _ _ _ hm1, hd1⟩,
                 ⟨p2, mapSub_insertMap _ _ _ _ _ hm2, hd2⟩⟩
      exact ⟨hout_fin, hc', hsub', hfresh', hcov', hsum', hmc'⟩
private theorem orbitPtList_pairwise_sep (k : Nat) (h : DyadHomeo)
    (hsep : ∀ {m1 m2 : Nat}, m1 < m2 → m2 < 2 ^ k → ∀ {pc : MergedBitPiece},
      pc.Sound h → pc.InDom (orbitPt m1) → ¬ pc.InDom (orbitPt m2)) :
    (orbitPtList 0 (2 ^ k)).Pairwise (fun x y => ∀ pc : MergedBitPiece, pc.Sound h → pc.InDom x → ¬ pc.InDom y) := by
  have aux : ∀ (m n : Nat), m + n ≤ 2 ^ k →
      (seqList orbitPt m n).Pairwise (fun x y => ∀ pc : MergedBitPiece, pc.Sound h → pc.InDom x → ¬ pc.InDom y) := by
    intro m n; induction n generalizing m with
    | zero => intro _; exact List.Pairwise.nil
    | succ n' ih =>
      intro hmn; simp only [seqList]
      refine List.pairwise_cons.mpr ⟨?_, ih (m + 1) (by omega)⟩
      intro y hy pc hps h1 h2; rcases (mem_seqList_iff orbitPt (m + 1) n' y).mp hy with ⟨i, hi1, hi2, rfl⟩
      exact hsep (by omega) (by omega) hps h1 h2
  exact aux 0 (2 ^ k) (by omega)

/-- **THEOREM 2 (PARADIGM a — `FusedDetLCRangeTable` Exponential Lower Bound, Coalesce OFF & ANY Sound Coalescing ON)** -/
theorem combShiftDAG_rangeTable_exp_lower_bound (k : Nat) :
    let dag := combShiftDAG k
    let r := evalRangeTable dag (dag.length) emptyCache (iterGate k k) Dyad.fiveHalves
    Dyad.Eqv r.out (orbitPt (2 ^ k)) ∧
    2 ^ k ≤ (r.cache (stepGate k)).length ∧
    2 ^ k ≤ (r.cache (combGate k k)).length ∧
    2 ^ k ≤ maxWidth r.cache dag.length ∧
    2 ^ k ≤ r.misses ∧
    2 ^ k ≤ r.calls ∧
    (∀ T : List MergedBitPiece,
      (∀ pc ∈ T, pc.Sound (evalDAG dag (stepGate k))) →
      (∀ i < 2 ^ k, ∃ pc ∈ T, pc.InDom (orbitPt i)) →
      2 ^ k ≤ T.length) ∧
    (∀ T : List MergedBitPiece,
      (∀ pc ∈ T, pc.Sound (evalDAG dag (combGate k k))) →
      (∀ i < 2 ^ k, ∃ pc ∈ T, pc.InDom (orbitPt i)) →
      2 ^ k ≤ T.length) := by
  have hlen := combShiftDAG_length k
  have hfuel : iterGate k k < (combShiftDAG k).length := by
    rw [hlen]; cases k <;> simp [iterGate, stepGate] <;> omega
  have hfresh0 : RTCacheFreshFrom emptyCache k k 0 := by intro _ _ _ hm; cases hm
  have hrun := evalRangeTable_iterGate_covers_orbit k k (Nat.le_refl k) (combShiftDAG k).length
    emptyCache 0 Dyad.fiveHalves hfuel (by omega) (Dyad.eqv_symm orbitPt_zero_eqv)
    (cacheSound_empty _) hfresh0
  dsimp only at hrun; rcases hrun with ⟨hout, hc', _, _, hcov, hsum, hmc⟩
  simp only [Nat.zero_add] at hout hcov
  have hco_step : ∀ T : List MergedBitPiece,
      (∀ pc ∈ T, pc.Sound (evalDAG (combShiftDAG k) (stepGate k))) →
      (∀ i < 2 ^ k, ∃ pc ∈ T, pc.InDom (orbitPt i)) → 2 ^ k ≤ T.length := by
    intro T hTs hTc
    have hle := sound_covering_length_ge _ (orbitPtList 0 (2 ^ k)) T hTs
      (fun x hx => by rcases (mem_orbitPtList_iff 0 (2 ^ k) x).mp hx with ⟨i, _, hi, rfl⟩; exact hTc i (by omega))
      (orbitPtList_pairwise_sep k _ (stepGate_no_piece_covers_two_orbitPts k))
    rwa [orbitPtList_length] at hle
  have hco_comb : ∀ T : List MergedBitPiece,
      (∀ pc ∈ T, pc.Sound (evalDAG (combShiftDAG k) (combGate k k))) →
      (∀ i < 2 ^ k, ∃ pc ∈ T, pc.InDom (orbitPt i)) → 2 ^ k ≤ T.length := by
    intro T hTs hTc
    have hle := sound_covering_length_ge _ (orbitPtList 0 (2 ^ k)) T hTs
      (fun x hx => by rcases (mem_orbitPtList_iff 0 (2 ^ k) x).mp hx with ⟨i, _, hi, rfl⟩; exact hTc i (by omega))
      (orbitPtList_pairwise_sep k _ (combGate_no_piece_covers_two_orbitPts k))
    rwa [orbitPtList_length] at hle
  have hstep_lt : stepGate k < (combShiftDAG k).length := by rw [hlen]; simp [stepGate]; omega
  have hcomb_lt : combGate k k < (combShiftDAG k).length := by
    rw [hlen]; have := combGate_lt_step k k (Nat.le_refl k); omega
  have hstep_ge := hco_step _ (hc' (stepGate k) hstep_lt) (fun i hi => (hcov i (Nat.zero_le i) hi).1)
  have hcomb_ge := hco_comb _ (hc' (combGate k k) hcomb_lt) (fun i hi => (hcov i (Nat.zero_le i) hi).2)
  have hmax_ge := Nat.le_trans hstep_ge (width_le_maxWidth _ _ (stepGate k) hstep_lt)
  have hmiss_ge : 2 ^ k ≤ (evalRangeTable (combShiftDAG k) (combShiftDAG k).length emptyCache (iterGate k k) Dyad.fiveHalves).misses := by
    rw [sumMapLens_empty, Nat.add_zero] at hsum
    have hw := mapLen_le_sumMapLens (evalRangeTable (combShiftDAG k) (combShiftDAG k).length emptyCache (iterGate k k) Dyad.fiveHalves).cache
      (combShiftDAG k).length (stepGate k) hstep_lt
    omega
  exact ⟨hout, hstep_ge, hcomb_ge, hmax_ge, hmiss_ge, Nat.le_trans hmiss_ge hmc, hco_step, hco_comb⟩

-- =============================================================================
-- SECTION 3: PARADIGM (b) — Canonical `PointEvalMemo` (`(gate, canonDyad x) ↦ y`)
--            & 1-Bit `TopSignMemo` (`(gate, canonDyad x, canonDyad θ) ↦ Bool`)
-- =============================================================================

/-- Constructive `List.filter` pigeonhole for pairwise distinct keys stored in a list `ys`. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Pairwise (· ≠ ·) → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hpw, hsub => by
    rcases List.pairwise_cons.mp hpw with ⟨hne, hpw_rest⟩
    let ys' := ys.filter (fun b => decide (b ≠ x))
    have hlt : ys'.length < ys.length := by
      apply filter_length_lt_of_exists_false
      refine ⟨x, hsub x (List.Mem.head _), ?_⟩
      simp
    have hsub' : ∀ a ∈ rest, a ∈ ys' := by
      intro a ha
      refine List.mem_filter.mpr ⟨hsub a (List.Mem.tail _ ha), ?_⟩
      have hne_ax : a ≠ x := fun heq => hne a ha heq.symm
      simp [hne_ax]
    have ih := nodup_subset_length_le rest ys' hpw_rest hsub'
    simp only [List.length_cons]; omega
abbrev PointCache := GateMap (Dyad × Dyad)
abbrev emptyPointCache : PointCache := emptyMap
def lookupPt : List (Dyad × Dyad) → Dyad → Option Dyad
  | [], _ => none
  | (k, v) :: rest, x => if k.exp == x.exp && k.num == x.num then some v else lookupPt rest x
def PtCacheSound (dag : List DAGGate) (c : PointCache) : Prop :=
  ∀ g < dag.length, ∀ kv ∈ c g, Dyad.Eqv kv.2 ((evalDAG dag g).fwd kv.1)
theorem lookupPt_spec {tbl : List (Dyad × Dyad)} {x y : Dyad}
    (h : lookupPt tbl x = some y) : (x, y) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupPt] at h
  | cons kv rest ih =>
    cases kv with
    | mk k v =>
      unfold lookupPt at h
      cases hkx : (k.exp == x.exp && k.num == x.num) with
      | true =>
        rw [hkx] at h; simp only [ite_true, Option.some.injEq] at h; subst h
        rcases Bool.and_eq_true_iff.mp hkx with ⟨he, hn⟩
        have he' := beq_iff_eq.mp he; have hn' := beq_iff_eq.mp hn
        cases k; cases x; simp only at he' hn'; subst he'; subst hn'; exact List.Mem.head _
      | false =>
        rw [hkx] at h; simp only [Bool.false_eq_true, ite_false] at h; exact List.Mem.tail _ (ih h)
theorem ptCacheSound_empty (dag : List DAGGate) : PtCacheSound dag emptyPointCache := by
  intro _ _ _ h; cases h
theorem ptCacheSound_insertMap {dag : List DAGGate} {c : PointCache} {g : Nat} {k v : Dyad}
    (hc : PtCacheSound dag c) (hv : Dyad.Eqv v ((evalDAG dag g).fwd k)) :
    PtCacheSound dag (insertMap c g (k, v)) := by
  intro w hw kv hm; rw [insertMap_apply] at hm
  by_cases h : w = g
  · subst h; simp only [ite_true, List.mem_cons] at hm
    cases hm with | inl heq => subst heq; exact hv | inr ht => exact hc w hw kv ht
  · simp only [h, ite_false] at hm; exact hc w hw kv hm

structure PtEvalRes where
  out    : Dyad
  cache  : PointCache
  misses : Nat
  calls  : Nat
def bindPT {α : Type} (r : PtEvalRes) (k : Dyad → PointCache → Nat → Nat → α) : α :=
  match r with | ⟨o, c, m, n⟩ => k o c m n
theorem bindPT_eq {α : Type} (r : PtEvalRes) (k : Dyad → PointCache → Nat → Nat → α) :
    bindPT r k = k r.out r.cache r.misses r.calls := by cases r; rfl

/-- Exact executable canonical `PointEvalMemo` evaluator `(gate_id, canonDyad x) ↦ out`! -/
def evalPointMemo (dag : List DAGGate) : Nat → PointCache → Nat → Dyad → PtEvalRes
  | 0, c, _, x => ⟨x, c, 0, 1⟩
  | fuel + 1, c, v, x =>
    forceDyad (Dyad.canonDyad x) fun cx =>
    match lookupPt (c v) cx with
    | some y => ⟨y, c, 0, 1⟩
    | none =>
      match dag.getD v .id with
      | .id => ⟨cx, insertMap c v (cx, cx), 1, 1⟩
      | .genx =>
        forceDyad (Dyad.canonDyad (DyadHomeo.genxFwd cx)) fun y =>
        ⟨y, insertMap c v (cx, y), 1, 1⟩
      | .genX =>
        forceDyad (Dyad.canonDyad (DyadHomeo.genXFwd cx)) fun y =>
        ⟨y, insertMap c v (cx, y), 1, 1⟩
      | .lift u =>
        if Dyad.leb cx Dyad.one then
          ⟨cx, insertMap c v (cx, cx), 1, 1⟩
        else
          bindPT (evalPointMemo dag fuel c u (Dyad.subOne cx)) fun o1 c1 m1 n1 =>
          forceDyad (Dyad.canonDyad (Dyad.addOne o1)) fun y =>
          ⟨y, insertMap c1 v (cx, y), m1 + 1, n1 + 1⟩
      | .bfBridge u =>
        if Dyad.leb cx Dyad.one then
          forceDyad (Dyad.canonDyad (Dyad.half cx)) fun y =>
          ⟨y, insertMap c v (cx, y), 1, 1⟩
        else
          bindPT (evalPointMemo dag fuel c u (Dyad.subOne cx)) fun o1 c1 m1 n1 =>
          forceDyad (Dyad.canonDyad (DyadHomeo.genXFwd (Dyad.addOne o1))) fun y =>
          ⟨y, insertMap c1 v (cx, y), m1 + 1, n1 + 1⟩
      | .cat u w =>
        bindPT (evalPointMemo dag fuel c u cx) fun o1 c1 m1 n1 =>
        bindPT (evalPointMemo dag fuel c1 w o1) fun o2 c2 m2 n2 =>
        ⟨o2, insertMap c2 v (cx, o2), m1 + m2 + 1, n1 + n2 + 1⟩
theorem evalPointMemo_preserves_gt {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel : Nat) (c : PointCache) (v w : Nat) (x : Dyad),
      v < dag.length → v < fuel → v < w → (evalPointMemo dag fuel c v x).cache w = c w := by
  intro fuel
  induction fuel with
  | zero => intro _ v _ _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro c v w x hv hf hvw
    have hgate := hwf v hv; unfold evalPointMemo; simp only [forceDyad_eq]
    cases lookupPt (c v) (Dyad.canonDyad x) with
    | some _ => rfl
    | none =>
      dsimp only; have hne : w ≠ v := by omega
      cases hg : dag.getD v .id with
      | id | genx | genX => simp [insertMap_apply, hne]
      | lift u | bfBridge u =>
        rw [hg] at hgate
        cases Dyad.leb (Dyad.canonDyad x) Dyad.one with
        | true => simp [insertMap_apply, hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false, bindPT_eq, insertMap_apply, hne]
          exact ih c u w (Dyad.subOne (Dyad.canonDyad x)) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | cat u z =>
        rw [hg] at hgate; simp only [bindPT_eq, insertMap_apply, hne, ite_false]
        have h1 := ih c u w (Dyad.canonDyad x) (Nat.lt_trans hgate.1 hv) (by omega) (Nat.lt_trans hgate.1 hvw)
        have h2 := ih (evalPointMemo dag f c u (Dyad.canonDyad x)).cache z w
          (evalPointMemo dag f c u (Dyad.canonDyad x)).out
          (Nat.lt_trans hgate.2 hv) (by omega) (Nat.lt_trans hgate.2 hvw)
        rw [h2, h1]

theorem evalPointMemo_spec {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel : Nat) (c : PointCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → PtCacheSound dag c →
      let r := evalPointMemo dag fuel c v x
      Dyad.Eqv r.out ((evalDAG dag v).fwd x) ∧
      (Dyad.canonDyad x, r.out) ∈ r.cache v ∧
      PtCacheSound dag r.cache ∧
      MapSub c r.cache ∧
      r.misses + sumMapLens c dag.length = sumMapLens r.cache dag.length ∧
      r.misses ≤ r.calls := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hc
    have hgate := hwf v hv
    have hdagEq : evalDAG dag v = evalDAGAux dag (f + 1) v := (evalDAG_eq_of_lt_fuel hwf hv hf).symm
    have hcx := Dyad.canonDyad_eqv x
    have hcxPos : Dyad.Lt Dyad.zero (Dyad.canonDyad x) :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hcx)).mp hx
    unfold evalPointMemo; simp only [forceDyad_eq]
    cases hlu : lookupPt (c v) (Dyad.canonDyad x) with
    | some y =>
      dsimp only; have hmem := lookupPt_spec hlu
      exact ⟨Dyad.eqv_trans (hc v hv _ hmem) ((evalDAG dag v).congr hcx), hmem, hc, mapSub_refl c, by omega, by omega⟩
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id =>
        dsimp only
        have heq : Dyad.Eqv (Dyad.canonDyad x) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact Dyad.eqv_refl _
        have hsum := sumMapLens_insertMap c v (Dyad.canonDyad x, Dyad.canonDyad x) dag.length hv
        exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
               ptCacheSound_insertMap hc heq, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
      | genx =>
        dsimp only
        have heq : Dyad.Eqv (Dyad.canonDyad (DyadHomeo.genx.fwd (Dyad.canonDyad x))) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact Dyad.canonDyad_eqv _
        have hsum := sumMapLens_insertMap c v (Dyad.canonDyad x, Dyad.canonDyad (DyadHomeo.genxFwd (Dyad.canonDyad x))) dag.length hv
        exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
               ptCacheSound_insertMap hc heq, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
      | genX =>
        dsimp only
        have heq : Dyad.Eqv (Dyad.canonDyad (DyadHomeo.genX.fwd (Dyad.canonDyad x))) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact Dyad.canonDyad_eqv _
        have hsum := sumMapLens_insertMap c v (Dyad.canonDyad x, Dyad.canonDyad (DyadHomeo.genXFwd (Dyad.canonDyad x))) dag.length hv
        exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
               ptCacheSound_insertMap hc heq, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
      | lift u =>
        rw [hg] at hgate; dsimp only
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := evalDAG_at_lift hwf hv hg
        cases hleb : Dyad.leb (Dyad.canonDyad x) Dyad.one with
        | true =>
          simp only [ite_true]
          have heq : Dyad.Eqv (Dyad.canonDyad x) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
            rw [hsem]; exact Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp hleb))
          have hsum := sumMapLens_insertMap c v (Dyad.canonDyad x, Dyad.canonDyad x) dag.length hv
          exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
                 ptCacheSound_insertMap hc heq, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, bindPT_eq]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.canonDyad x)) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hx1 ⊢; omega
          have h1 := ih c u (Dyad.subOne (Dyad.canonDyad x)) (Nat.lt_trans hgate hv) (by omega) hsub hc
          dsimp only at h1; rcases h1 with ⟨hout1, _, hc1, hsub1, hsum1, hmc1⟩
          have heq : Dyad.Eqv (Dyad.canonDyad (Dyad.addOne (evalPointMemo dag f c u (Dyad.subOne (Dyad.canonDyad x))).out))
                              ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
            rw [hsem]
            exact Dyad.eqv_trans (Dyad.canonDyad_eqv _) (Dyad.eqv_trans (Dyad.addOne_congr hout1)
              (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one (evalDAG dag u) hx1)))
          have hsum := sumMapLens_insertMap (evalPointMemo dag f c u (Dyad.subOne (Dyad.canonDyad x))).cache v
            (Dyad.canonDyad x, Dyad.canonDyad (Dyad.addOne (evalPointMemo dag f c u (Dyad.subOne (Dyad.canonDyad x))).out)) dag.length hv
          exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
                 ptCacheSound_insertMap hc1 heq, mapSub_trans hsub1 (mapSub_insertMap _ v _),
                 by rw [hsum, ← hsum1]; omega, by omega⟩
      | bfBridge u =>
        rw [hg] at hgate; dsimp only
        have hsem : evalDAG dag v = DyadHomeo.betaFreeBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only
          rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate hv) (by omega)]
        cases hleb : Dyad.leb (Dyad.canonDyad x) Dyad.one with
        | true =>
          simp only [ite_true]
          have heq : Dyad.Eqv (Dyad.canonDyad (Dyad.half (Dyad.canonDyad x))) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
            rw [hsem]; exact Dyad.eqv_trans (Dyad.canonDyad_eqv _)
              (Dyad.eqv_symm (DyadHomeo.betaFreeBridge_of_le_one _ (Dyad.leb_true_iff.mp hleb)))
          have hsum := sumMapLens_insertMap c v (Dyad.canonDyad x, Dyad.canonDyad (Dyad.half (Dyad.canonDyad x))) dag.length hv
          exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
                 ptCacheSound_insertMap hc heq, mapSub_insertMap c v _, by rw [hsum]; omega, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, bindPT_eq]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.canonDyad x)) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hx1 ⊢; omega
          have h1 := ih c u (Dyad.subOne (Dyad.canonDyad x)) (Nat.lt_trans hgate hv) (by omega) hsub hc
          dsimp only at h1; rcases h1 with ⟨hout1, _, hc1, hsub1, hsum1, hmc1⟩
          have heq : Dyad.Eqv (Dyad.canonDyad (DyadHomeo.genX.fwd (Dyad.addOne (evalPointMemo dag f c u (Dyad.subOne (Dyad.canonDyad x))).out)))
                              ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
            rw [hsem]; unfold DyadHomeo.betaFreeBridge DyadHomeo.comp; dsimp only
            exact Dyad.eqv_trans (Dyad.canonDyad_eqv _)
              (DyadHomeo.genX.congr (Dyad.eqv_trans (Dyad.addOne_congr hout1)
                (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one (evalDAG dag u) hx1))))
          have hsum := sumMapLens_insertMap (evalPointMemo dag f c u (Dyad.subOne (Dyad.canonDyad x))).cache v
            (Dyad.canonDyad x, Dyad.canonDyad (DyadHomeo.genXFwd (Dyad.addOne (evalPointMemo dag f c u (Dyad.subOne (Dyad.canonDyad x))).out))) dag.length hv
          exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
                 ptCacheSound_insertMap hc1 heq, mapSub_trans hsub1 (mapSub_insertMap _ v _),
                 by rw [hsum, ← hsum1]; omega, by omega⟩
      | cat u w =>
        rw [hg] at hgate; simp only [bindPT_eq]
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := evalDAG_at_cat hwf hv hg
        have h1 := ih c u (Dyad.canonDyad x) (Nat.lt_trans hgate.1 hv) (by omega) hcxPos hc
        dsimp only at h1; rcases h1 with ⟨hout1, _, hc1, hsub1, hsum1, hmc1⟩
        have hyPos : Dyad.Lt Dyad.zero (evalPointMemo dag f c u (Dyad.canonDyad x)).out := by
          have huPos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd (Dyad.canonDyad x)) := by
            have hfu := evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.1 hv) (by omega : u < f)
            rw [← hfu]; exact evalDAG_pos hwf f u (Nat.lt_trans hgate.1 hv) (by omega) _ hcxPos
          exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hout1)).mp huPos
        have h2 := ih (evalPointMemo dag f c u (Dyad.canonDyad x)).cache w
          (evalPointMemo dag f c u (Dyad.canonDyad x)).out (Nat.lt_trans hgate.2 hv) (by omega) hyPos hc1
        dsimp only at h2; rcases h2 with ⟨hout2, _, hc2, hsub2, hsum2, hmc2⟩
        have heq : Dyad.Eqv (evalPointMemo dag f (evalPointMemo dag f c u (Dyad.canonDyad x)).cache w
              (evalPointMemo dag f c u (Dyad.canonDyad x)).out).out ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hsem]; exact Dyad.eqv_trans hout2 ((evalDAG dag w).congr hout1)
        have hsum := sumMapLens_insertMap
          (evalPointMemo dag f (evalPointMemo dag f c u (Dyad.canonDyad x)).cache w
            (evalPointMemo dag f c u (Dyad.canonDyad x)).out).cache v
          (Dyad.canonDyad x, (evalPointMemo dag f (evalPointMemo dag f c u (Dyad.canonDyad x)).cache w
            (evalPointMemo dag f c u (Dyad.canonDyad x)).out).out) dag.length hv
        exact ⟨Dyad.eqv_trans heq ((evalDAG dag v).congr hcx), by simp [insertMap_apply],
               ptCacheSound_insertMap hc2 heq, mapSub_trans hsub1 (mapSub_trans hsub2 (mapSub_insertMap _ v _)),
               by rw [hsum, ← hsum2, ← hsum1]; omega, by omega⟩

/-- Freshness invariant for `PointEvalMemo` on `combShiftDAG k`. -/
def PtCacheFreshFrom (c : PointCache) (k j m : Nat) : Prop :=
  ∀ r, r ≤ j → ∀ i, m ≤ i → i < 2 ^ k → lookupPt (c (iterGate k r)) (Dyad.canonDyad (orbitPt i)) = none
theorem evalPointMemo_iterGate_records_orbit (k : Nat) :
    ∀ (j : Nat), j ≤ k → ∀ (fuel : Nat) (c : PointCache) (m : Nat) (x : Dyad),
      iterGate k j < fuel → m + 2 ^ j ≤ 2 ^ k →
      Dyad.Eqv x (orbitPt m) → PtCacheSound (combShiftDAG k) c → PtCacheFreshFrom c k j m →
      let r := evalPointMemo (combShiftDAG k) fuel c (iterGate k j) x
      Dyad.Eqv r.out (orbitPt (m + 2 ^ j)) ∧
      PtCacheSound (combShiftDAG k) r.cache ∧
      MapSub c r.cache ∧
      PtCacheFreshFrom r.cache k j (m + 2 ^ j) ∧
      (∀ i, m ≤ i → i < m + 2 ^ j →
        (∃ y, (Dyad.canonDyad (orbitPt i), y) ∈ r.cache (stepGate k)) ∧
        (∃ y, (Dyad.canonDyad (orbitPt i), y) ∈ r.cache (combGate k k))) ∧
      r.misses + sumMapLens c (combShiftDAG k).length = sumMapLens r.cache (combShiftDAG k).length ∧
      r.misses ≤ r.calls := by
  intro j
  induction j with
  | zero =>
    intro _ fuel c m x hfuel hm hxe hc hfresh
    have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
    have hv : stepGate k < (combShiftDAG k).length := by rw [hlen]; simp [stepGate]; omega
    have hcx_eq : Dyad.canonDyad x = Dyad.canonDyad (orbitPt m) := Dyad.canonDyad_eq_of_eqv hxe
    have hxPos : Dyad.Lt Dyad.zero x :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxe)).mp (orbitPt_pos m)
    have hspec := evalPointMemo_spec hwf fuel c (stepGate k) x hv hfuel hxPos hc
    dsimp only [iterGate, Nat.pow_zero] at hspec hfuel hm hfresh ⊢
    rcases hspec with ⟨hout, hmem, hc', hsub, hsum, hmc⟩
    have hnone : lookupPt (c (stepGate k)) (Dyad.canonDyad x) = none := by
      rw [hcx_eq]; exact hfresh 0 (Nat.le_refl 0) m (Nat.le_refl m) (by omega)
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f' =>
      have hget := combShiftDAG_getD_step k
      have hcomb_lt : combGate k k < (combShiftDAG k).length := by
        rw [hlen]; have := combGate_lt_step k k (Nat.le_refl k); omega
      have hcomb_f : combGate k k < f' := by
        have := combGate_lt_step k k (Nat.le_refl k); simp [stepGate] at hfuel; omega
      have hcxPos : Dyad.Lt Dyad.zero (Dyad.canonDyad x) :=
        (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm (Dyad.canonDyad_eqv x))).mp hxPos
      have hcomb_mem : ∃ y, (Dyad.canonDyad (orbitPt m), y) ∈
          (evalPointMemo (combShiftDAG k) (f' + 1) c (stepGate k) x).cache (combGate k k) := by
        unfold evalPointMemo; simp only [forceDyad_eq]; rw [hnone]; dsimp only; rw [hget]; simp only [bindPT_eq]
        have hr1 := evalPointMemo_spec hwf f' c (combGate k k) (Dyad.canonDyad x) hcomb_lt hcomb_f hcxPos hc
        dsimp only at hr1
        have hcx_idem : Dyad.canonDyad (Dyad.canonDyad x) = Dyad.canonDyad (orbitPt m) :=
          Dyad.canonDyad_eq_of_eqv (Dyad.eqv_trans (Dyad.canonDyad_eqv x) hxe)
        have hyPos : Dyad.Lt Dyad.zero (evalPointMemo (combShiftDAG k) f' c (combGate k k) (Dyad.canonDyad x)).out := by
          have hposB := evalDAG_pos hwf (combGate k k + 1) (combGate k k) hcomb_lt (Nat.lt_succ_self _) _ hcxPos
          exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hr1.1)).mp hposB
        have hr2 := evalPointMemo_spec hwf f' (evalPointMemo (combShiftDAG k) f' c (combGate k k) (Dyad.canonDyad x)).cache
          5 (evalPointMemo (combShiftDAG k) f' c (combGate k k) (Dyad.canonDyad x)).out
          (by rw [hlen]; omega) (by simp [stepGate] at hfuel; omega) hyPos hr1.2.2.1
        dsimp only at hr2; have hmem1 := hr1.2.1; rw [hcx_idem] at hmem1
        exact ⟨_, mapSub_insertMap _ (stepGate k) _ (combGate k k) _ (hr2.2.2.2.1 (combGate k k) _ hmem1)⟩
      have hout_orb : Dyad.Eqv (evalPointMemo (combShiftDAG k) (f' + 1) c (stepGate k) x).out (orbitPt (m + 1)) :=
        Dyad.eqv_trans hout (Dyad.eqv_trans ((evalDAG (combShiftDAG k) (stepGate k)).congr hxe)
          ((evalDAG_stepGate_spec k).2.2.2 m (by omega)))
      have hfresh' : PtCacheFreshFrom (evalPointMemo (combShiftDAG k) (f' + 1) c (stepGate k) x).cache k 0 (m + 1) := by
        intro r hr i hi1 hi2
        have hr0 : r = 0 := by omega
        subst hr0; simp only [iterGate]
        unfold evalPointMemo; simp only [forceDyad_eq]; rw [hnone]; dsimp only; rw [hget]; simp only [bindPT_eq]
        rw [insertMap_apply]; simp only [ite_true]; unfold lookupPt
        have hne : ((Dyad.canonDyad x).exp == (Dyad.canonDyad (orbitPt i)).exp &&
                    (Dyad.canonDyad x).num == (Dyad.canonDyad (orbitPt i)).num) = false := by
          cases hb : ((Dyad.canonDyad x).exp == (Dyad.canonDyad (orbitPt i)).exp &&
                      (Dyad.canonDyad x).num == (Dyad.canonDyad (orbitPt i)).num)
          · rfl
          · rcases Bool.and_eq_true_iff.mp hb with ⟨he, hn⟩
            have heq : Dyad.canonDyad x = Dyad.canonDyad (orbitPt i) := by
              have he' := beq_iff_eq.mp he; have hn' := beq_iff_eq.mp hn
              cases h1 : Dyad.canonDyad x; cases h2 : Dyad.canonDyad (orbitPt i)
              rw [h1, h2] at he' hn'; simp only at he' hn'; subst he'; subst hn'; rfl
            rw [hcx_eq] at heq
            exact False.elim (Dyad.ne_eqv_of_lt (orbitPt_strict_mono (by omega)) ((Dyad.canonDyad_eq_iff _ _).mp heq))
        simp only [hne, Bool.false_eq_true, ite_false]
        have hp2 := evalPointMemo_preserves_gt hwf f'
          (evalPointMemo (combShiftDAG k) f' c (combGate k k) (Dyad.canonDyad x)).cache 5 (stepGate k)
          (evalPointMemo (combShiftDAG k) f' c (combGate k k) (Dyad.canonDyad x)).out
          (by rw [hlen]; omega) (by simp [stepGate] at hfuel; omega) (by simp [stepGate]; omega)
        have hp1 := evalPointMemo_preserves_gt hwf f' c (combGate k k) (stepGate k) (Dyad.canonDyad x)
          hcomb_lt hcomb_f (combGate_lt_step k k (Nat.le_refl k))
        rw [hp2, hp1]; exact hfresh 0 (Nat.le_refl 0) i (by omega) hi2
      refine ⟨hout_orb, hc', hsub, hfresh', ?_, hsum, hmc⟩
      intro i hi1 hi2
      have him : i = m := by omega
      subst him; rw [hcx_eq] at hmem
      exact ⟨⟨_, hmem⟩, hcomb_mem⟩
  | succ j' ih =>
    intro hj fuel c m x hfuel hm hxe hc hfresh
    have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
    have hv : iterGate k (j' + 1) < (combShiftDAG k).length := by rw [hlen]; simp [iterGate, stepGate]; omega
    have hpow : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_two]
    have hcx_eq : Dyad.canonDyad x = Dyad.canonDyad (orbitPt m) := Dyad.canonDyad_eq_of_eqv hxe
    have hnone : lookupPt (c (iterGate k (j' + 1))) (Dyad.canonDyad x) = none := by
      have hpos : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_pow _ _ (by decide)
      rw [hcx_eq]; exact hfresh (j' + 1) (Nat.le_refl _) m (Nat.le_refl m) (by omega)
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f' =>
      have hget := combShiftDAG_getD_iter k j' (by omega)
      have hj_lt_f : iterGate k j' < f' := by cases j' <;> simp [iterGate, stepGate] at hfuel ⊢ <;> omega
      have h2j_pos : 1 ≤ 2 ^ j' := Nat.one_le_pow _ _ (by decide)
      have hm1 : m + 2 ^ j' ≤ 2 ^ k := by rw [hpow] at hm; omega
      have hm2 : m + 2 ^ j' + 2 ^ j' ≤ 2 ^ k := by rw [hpow] at hm; omega
      have hcx_orb : Dyad.Eqv (Dyad.canonDyad x) (orbitPt m) := Dyad.eqv_trans (Dyad.canonDyad_eqv x) hxe
      have hr1 := ih (by omega) f' c m (Dyad.canonDyad x) hj_lt_f hm1 hcx_orb hc (fun r hr => hfresh r (by omega))
      dsimp only at hr1; rcases hr1 with ⟨hout1, hc1, hsub1, hfresh1, hcov1, _, _⟩
      have hr2 := ih (by omega) f' (evalPointMemo (combShiftDAG k) f' c (iterGate k j') (Dyad.canonDyad x)).cache
        (m + 2 ^ j') (evalPointMemo (combShiftDAG k) f' c (iterGate k j') (Dyad.canonDyad x)).out
        hj_lt_f hm2 hout1 hc1 hfresh1
      dsimp only at hr2; rcases hr2 with ⟨_, _, hsub2, hfresh2, hcov2, _, _⟩
      have hxPos : Dyad.Lt Dyad.zero x :=
        (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxe)).mp (orbitPt_pos m)
      have hspec := evalPointMemo_spec hwf (f' + 1) c (iterGate k (j' + 1)) x hv hfuel hxPos hc
      dsimp only at hspec; rcases hspec with ⟨hout, _, hc', hsub', hsum', hmc'⟩
      have hunf : evalPointMemo (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x =
        let r1 := evalPointMemo (combShiftDAG k) f' c (iterGate k j') (Dyad.canonDyad x)
        let r2 := evalPointMemo (combShiftDAG k) f' r1.cache (iterGate k j') r1.out
        ⟨r2.out, insertMap r2.cache (iterGate k (j' + 1)) (Dyad.canonDyad x, r2.out),
          r1.misses + r2.misses + 1, r1.calls + r2.calls + 1⟩ := by
        rw [evalPointMemo]; simp only [forceDyad_eq]; rw [hnone]; dsimp only; rw [hget]; simp only [bindPT_eq]
      have hout_orb : Dyad.Eqv (evalPointMemo (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).out
          (orbitPt (m + 2 ^ (j' + 1))) :=
        Dyad.eqv_trans hout (Dyad.eqv_trans ((evalDAG (combShiftDAG k) (iterGate k (j' + 1))).congr hxe)
          ((evalDAG_iterGate_spec k (j' + 1) hj).2.2.2 m hm))
      have hfresh' : PtCacheFreshFrom (evalPointMemo (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).cache
          k (j' + 1) (m + 2 ^ (j' + 1)) := by
        intro r hr i hi1 hi2; rw [hunf]; dsimp only; rw [insertMap_apply]
        by_cases hreq : r = j' + 1
        · subst hreq; simp only [ite_true]; unfold lookupPt
          have hne : ((Dyad.canonDyad x).exp == (Dyad.canonDyad (orbitPt i)).exp &&
                      (Dyad.canonDyad x).num == (Dyad.canonDyad (orbitPt i)).num) = false := by
            cases hb : ((Dyad.canonDyad x).exp == (Dyad.canonDyad (orbitPt i)).exp &&
                        (Dyad.canonDyad x).num == (Dyad.canonDyad (orbitPt i)).num)
            · rfl
            · rcases Bool.and_eq_true_iff.mp hb with ⟨he, hn⟩
              have heq : Dyad.canonDyad x = Dyad.canonDyad (orbitPt i) := by
                have he' := beq_iff_eq.mp he; have hn' := beq_iff_eq.mp hn
                cases h1 : Dyad.canonDyad x; cases h2 : Dyad.canonDyad (orbitPt i)
                rw [h1, h2] at he' hn'; simp only at he' hn'; subst he'; subst hn'; rfl
              rw [hcx_eq] at heq
              have hlt_mi : m < i := by have := Nat.one_le_pow (j' + 1) 2 (by decide); omega
              exact False.elim (Dyad.ne_eqv_of_lt (orbitPt_strict_mono hlt_mi) ((Dyad.canonDyad_eq_iff _ _).mp heq))
          simp only [hne, Bool.false_eq_true, ite_false]
          have hlt_g : iterGate k j' < iterGate k (j' + 1) := by cases j' <;> simp [iterGate, stepGate] <;> omega
          have hj_lt_len : iterGate k j' < (combShiftDAG k).length := by
            rw [hlen]; cases j' <;> simp [iterGate, stepGate] <;> omega
          have hp2 := evalPointMemo_preserves_gt hwf f'
            (evalPointMemo (combShiftDAG k) f' c (iterGate k j') (Dyad.canonDyad x)).cache (iterGate k j') (iterGate k (j' + 1))
            (evalPointMemo (combShiftDAG k) f' c (iterGate k j') (Dyad.canonDyad x)).out hj_lt_len hj_lt_f hlt_g
          have hp1 := evalPointMemo_preserves_gt hwf f' c (iterGate k j') (iterGate k (j' + 1)) (Dyad.canonDyad x) hj_lt_len hj_lt_f hlt_g
          rw [hp2, hp1]; exact hfresh (j' + 1) (Nat.le_refl _) i (by omega) hi2
        · have hne_g : iterGate k r ≠ iterGate k (j' + 1) := by cases r <;> simp [iterGate, stepGate] <;> omega
          simp only [hne_g, ite_false]; rw [hpow] at hi1; exact hfresh2 r (by omega) i (by omega) hi2
      have hcov' : ∀ i, m ≤ i → i < m + 2 ^ (j' + 1) →
          (∃ y, (Dyad.canonDyad (orbitPt i), y) ∈ (evalPointMemo (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).cache (stepGate k)) ∧
          (∃ y, (Dyad.canonDyad (orbitPt i), y) ∈ (evalPointMemo (combShiftDAG k) (f' + 1) c (iterGate k (j' + 1)) x).cache (combGate k k)) := by
        intro i hi1 hi2; rw [hunf]; dsimp only
        by_cases hlow : i < m + 2 ^ j'
        · rcases hcov1 i hi1 hlow with ⟨⟨y1, hm1⟩, ⟨y2, hm2⟩⟩
          exact ⟨⟨y1, mapSub_insertMap _ _ _ _ _ (hsub2 _ _ hm1)⟩,
                 ⟨y2, mapSub_insertMap _ _ _ _ _ (hsub2 _ _ hm2)⟩⟩
        · rcases hcov2 i (by omega) (by omega) with ⟨⟨y1, hm1⟩, ⟨y2, hm2⟩⟩
          exact ⟨⟨y1, mapSub_insertMap _ _ _ _ _ hm1⟩,
                 ⟨y2, mapSub_insertMap _ _ _ _ _ hm2⟩⟩
      exact ⟨hout_orb, hc', hsub', hfresh', hcov', hsum', hmc'⟩
def canonOrbitList (m n : Nat) : List Dyad := (orbitPtList m n).map Dyad.canonDyad
theorem canonOrbitList_length (m n : Nat) : (canonOrbitList m n).length = n := by
  unfold canonOrbitList; rw [List.length_map, orbitPtList_length]
theorem canonOrbitList_pairwise_ne (m n : Nat) : (canonOrbitList m n).Pairwise (· ≠ ·) := by
  unfold canonOrbitList; rw [List.pairwise_map]
  exact (orbitPtList_pairwise_lt m n).imp (fun {a b} hlt heq =>
    Dyad.ne_eqv_of_lt hlt ((Dyad.canonDyad_eq_iff a b).mp heq))

/-- **THEOREM 3A (PARADIGM b — `PointEvalMemo` Exponential Lower Bound)** -/
theorem combShiftDAG_pointEvalMemo_exp_lower_bound (k : Nat) :
    let dag := combShiftDAG k
    let r := evalPointMemo dag dag.length emptyPointCache (iterGate k k) Dyad.fiveHalves
    Dyad.Eqv r.out (orbitPt (2 ^ k)) ∧
    2 ^ k ≤ (r.cache (stepGate k)).length ∧
    2 ^ k ≤ (r.cache (combGate k k)).length ∧
    2 ^ k ≤ r.misses ∧
    2 ^ k ≤ r.calls := by
  have hlen := combShiftDAG_length k
  have hfuel : iterGate k k < (combShiftDAG k).length := by
    rw [hlen]; cases k <;> simp [iterGate, stepGate] <;> omega
  have hfresh0 : PtCacheFreshFrom emptyPointCache k k 0 := by intro _ _ _ _ _; rfl
  have hrun := evalPointMemo_iterGate_records_orbit k k (Nat.le_refl k) (combShiftDAG k).length
    emptyPointCache 0 Dyad.fiveHalves hfuel (by omega) (Dyad.eqv_symm orbitPt_zero_eqv)
    (ptCacheSound_empty _) hfresh0
  dsimp only at hrun; rcases hrun with ⟨hout, _, _, _, hcov, hsum, hmc⟩
  simp only [Nat.zero_add] at hout hcov
  have hsub_step : ∀ a ∈ canonOrbitList 0 (2 ^ k),
      a ∈ ((evalPointMemo (combShiftDAG k) (combShiftDAG k).length emptyPointCache (iterGate k k) Dyad.fiveHalves).cache (stepGate k)).map Prod.fst := by
    intro a ha; rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases (mem_orbitPtList_iff 0 (2 ^ k) x).mp hx with ⟨i, _, hi, rfl⟩
    rcases (hcov i (Nat.zero_le i) (by omega)).1 with ⟨y, hmem⟩
    exact List.mem_map.mpr ⟨(Dyad.canonDyad (orbitPt i), y), hmem, rfl⟩
  have hsub_comb : ∀ a ∈ canonOrbitList 0 (2 ^ k),
      a ∈ ((evalPointMemo (combShiftDAG k) (combShiftDAG k).length emptyPointCache (iterGate k k) Dyad.fiveHalves).cache (combGate k k)).map Prod.fst := by
    intro a ha; rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases (mem_orbitPtList_iff 0 (2 ^ k) x).mp hx with ⟨i, _, hi, rfl⟩
    rcases (hcov i (Nat.zero_le i) (by omega)).2 with ⟨y, hmem⟩
    exact List.mem_map.mpr ⟨(Dyad.canonDyad (orbitPt i), y), hmem, rfl⟩
  have hstep_ge : 2 ^ k ≤ ((evalPointMemo (combShiftDAG k) (combShiftDAG k).length emptyPointCache (iterGate k k) Dyad.fiveHalves).cache (stepGate k)).length := by
    have h := nodup_subset_length_le (canonOrbitList 0 (2 ^ k)) _ (canonOrbitList_pairwise_ne 0 (2 ^ k)) hsub_step
    rwa [canonOrbitList_length, List.length_map] at h
  have hcomb_ge : 2 ^ k ≤ ((evalPointMemo (combShiftDAG k) (combShiftDAG k).length emptyPointCache (iterGate k k) Dyad.fiveHalves).cache (combGate k k)).length := by
    have h := nodup_subset_length_le (canonOrbitList 0 (2 ^ k)) _ (canonOrbitList_pairwise_ne 0 (2 ^ k)) hsub_comb
    rwa [canonOrbitList_length, List.length_map] at h
  have hmiss_ge : 2 ^ k ≤ (evalPointMemo (combShiftDAG k) (combShiftDAG k).length emptyPointCache (iterGate k k) Dyad.fiveHalves).misses := by
    rw [sumMapLens_empty, Nat.add_zero] at hsum
    have hstep_lt : stepGate k < (combShiftDAG k).length := by rw [hlen]; simp [stepGate]; omega
    have hw := mapLen_le_sumMapLens (evalPointMemo (combShiftDAG k) (combShiftDAG k).length emptyPointCache (iterGate k k) Dyad.fiveHalves).cache
      (combShiftDAG k).length (stepGate k) hstep_lt
    omega
  exact ⟨hout, hstep_ge, hcomb_ge, hmiss_ge, Nat.le_trans hmiss_ge hmc⟩

-- =============================================================================
-- Executable 1-Bit `TopSignMemo` (`(gate, canonDyad x, canonDyad θ) ↦ Bool`)
-- =============================================================================

abbrev TSCache := GateMap (Dyad × Dyad × Bool)
abbrev emptyTSCache : TSCache := emptyMap
def lookupTS : List (Dyad × Dyad × Bool) → Dyad → Dyad → Option Bool
  | [], _, _ => none
  | (kx, kt, b) :: rest, x, t =>
    if kx.exp == x.exp && kx.num == x.num && kt.exp == t.exp && kt.num == t.num then some b else lookupTS rest x t
def TSCacheSound (dag : List DAGGate) (c : TSCache) : Prop :=
  ∀ g < dag.length, ∀ e ∈ c g, (e.2.2 = true ↔ Dyad.Le e.2.1 ((evalDAG dag g).fwd e.1))
theorem lookupTS_spec {tbl : List (Dyad × Dyad × Bool)} {x t : Dyad} {b : Bool}
    (h : lookupTS tbl x t = some b) : (x, t, b) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupTS] at h
  | cons e rest ih =>
    rcases e with ⟨kx, kt, kb⟩; unfold lookupTS at h
    cases heq : (kx.exp == x.exp && kx.num == x.num && kt.exp == t.exp && kt.num == t.num) with
    | true =>
      rw [heq] at h; simp only [ite_true, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      cases kx; cases x; cases kt; cases t; simp only at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4; exact List.Mem.head _
    | false =>
      rw [heq] at h; simp only [Bool.false_eq_true, ite_false] at h; exact List.Mem.tail _ (ih h)
theorem tsCacheSound_empty (dag : List DAGGate) : TSCacheSound dag emptyTSCache := by
  intro _ _ _ h; cases h
theorem tsCacheSound_insertMap {dag : List DAGGate} {c : TSCache} {g : Nat} {kx kt : Dyad} {b : Bool}
    (hc : TSCacheSound dag c) (hb : b = true ↔ Dyad.Le kt ((evalDAG dag g).fwd kx)) :
    TSCacheSound dag (insertMap c g (kx, kt, b)) := by
  intro w hw e hm; rw [insertMap_apply] at hm
  by_cases h : w = g
  · subst h; simp only [ite_true, List.mem_cons] at hm
    cases hm with | inl heq => subst heq; exact hb | inr ht => exact hc w hw e ht
  · simp only [h, ite_false] at hm; exact hc w hw e hm

structure TopSignState where
  ptCache : PointCache
  tsCache : TSCache
def emptyTopSignState : TopSignState := ⟨emptyPointCache, emptyTSCache⟩

structure TSEvalRes where
  ans      : Bool
  state    : TopSignState
  ptMisses : Nat
  tsMisses : Nat
def bindTS {α : Type} (r : TSEvalRes) (k : Bool → PointCache → TSCache → Nat → Nat → α) : α :=
  match r with | ⟨a, ⟨ptc, tsc⟩, pm, tm⟩ => k a ptc tsc pm tm
theorem bindTS_eq {α : Type} (r : TSEvalRes) (k : Bool → PointCache → TSCache → Nat → Nat → α) :
    bindTS r k = k r.ans r.state.ptCache r.state.tsCache r.ptMisses r.tsMisses := by
  rcases r with ⟨_, ⟨_, _⟩, _, _⟩; rfl

/-- Exact executable 1-bit `TopSignMemo` (`g(x) ≥ θ`) with `O(1)` `lift`-peeling and
    `genx`/`genX` inverse threshold propagation. -/
def evalTopSignMemo (dag : List DAGGate) : Nat → TopSignState → Nat → Dyad → Dyad → TSEvalRes
  | 0, st, _, x, θ => ⟨Dyad.leb θ x, st, 0, 0⟩
  | fuel + 1, st, v, x, θ =>
    forceDyad (Dyad.canonDyad x) fun cx =>
    forceDyad (Dyad.canonDyad θ) fun cθ =>
    match lookupTS (st.tsCache v) cx cθ with
    | some b => ⟨b, st, 0, 0⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let b := Dyad.leb cθ cx
        ⟨b, ⟨st.ptCache, insertMap st.tsCache v (cx, cθ, b)⟩, 0, 1⟩
      | .genx =>
        let b := Dyad.leb (DyadHomeo.genXFwd cθ) cx
        ⟨b, ⟨st.ptCache, insertMap st.tsCache v (cx, cθ, b)⟩, 0, 1⟩
      | .genX =>
        let b := Dyad.leb (DyadHomeo.genxFwd cθ) cx
        ⟨b, ⟨st.ptCache, insertMap st.tsCache v (cx, cθ, b)⟩, 0, 1⟩
      | .lift u =>
        if Dyad.leb cθ Dyad.one then
          let b := if Dyad.leb cx Dyad.one then Dyad.leb cθ cx else true
          ⟨b, ⟨st.ptCache, insertMap st.tsCache v (cx, cθ, b)⟩, 0, 1⟩
        else if Dyad.leb cx Dyad.one then
          ⟨false, ⟨st.ptCache, insertMap st.tsCache v (cx, cθ, false)⟩, 0, 1⟩
        else
          bindTS (evalTopSignMemo dag fuel st u (Dyad.subOne cx) (Dyad.subOne cθ)) fun a1 ptc1 tsc1 pm1 tm1 =>
          ⟨a1, ⟨ptc1, insertMap tsc1 v (cx, cθ, a1)⟩, pm1, tm1 + 1⟩
      | .bfBridge _ =>
        bindPT (evalPointMemo dag (fuel + 1) st.ptCache v cx) fun o1 c1 m1 _ =>
        let b := Dyad.leb cθ o1
        ⟨b, ⟨c1, insertMap st.tsCache v (cx, cθ, b)⟩, m1, 1⟩
      | .cat u w =>
        bindPT (evalPointMemo dag fuel st.ptCache u cx) fun o1 c1 m1 _ =>
        bindTS (evalTopSignMemo dag fuel ⟨c1, st.tsCache⟩ w o1 cθ) fun a2 ptc2 tsc2 pm2 tm2 =>
        ⟨a2, ⟨ptc2, insertMap tsc2 v (cx, cθ, a2)⟩, m1 + pm2, tm2 + 1⟩

theorem evalTopSignMemo_spec {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel : Nat) (st : TopSignState) (v : Nat) (x θ : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero θ →
      PtCacheSound dag st.ptCache → TSCacheSound dag st.tsCache →
      let r := evalTopSignMemo dag fuel st v x θ
      (r.ans = true ↔ Dyad.Le θ ((evalDAG dag v).fwd x)) ∧
      (Dyad.canonDyad x, Dyad.canonDyad θ, r.ans) ∈ r.state.tsCache v ∧
      PtCacheSound dag r.state.ptCache ∧
      TSCacheSound dag r.state.tsCache ∧
      MapSub st.ptCache r.state.ptCache ∧
      MapSub st.tsCache r.state.tsCache ∧
      r.ptMisses + sumMapLens st.ptCache dag.length = sumMapLens r.state.ptCache dag.length ∧
      r.tsMisses + sumMapLens st.tsCache dag.length = sumMapLens r.state.tsCache dag.length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st v x θ hv hf hx hθ hpc htc
    have hgate := hwf v hv
    have hdagEq : evalDAG dag v = evalDAGAux dag (f + 1) v := (evalDAG_eq_of_lt_fuel hwf hv hf).symm
    have hcx := Dyad.canonDyad_eqv x; have hcθ := Dyad.canonDyad_eqv θ
    have hcxPos : Dyad.Lt Dyad.zero (Dyad.canonDyad x) :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hcx)).mp hx
    have hcθPos : Dyad.Lt Dyad.zero (Dyad.canonDyad θ) :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hcθ)).mp hθ
    have hcongr_le : Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) ↔
                     Dyad.Le θ ((evalDAG dag v).fwd x) :=
      Dyad.le_congr hcθ ((evalDAG dag v).congr hcx)
    unfold evalTopSignMemo; simp only [forceDyad_eq]
    cases hlu : lookupTS (st.tsCache v) (Dyad.canonDyad x) (Dyad.canonDyad θ) with
    | some b =>
      dsimp only; have hmem := lookupTS_spec hlu
      exact ⟨(htc v hv _ hmem).trans hcongr_le, hmem, hpc, htc, mapSub_refl _, mapSub_refl _, by omega, by omega⟩
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id =>
        dsimp only
        have hb : Dyad.leb (Dyad.canonDyad θ) (Dyad.canonDyad x) = true ↔
                  Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact Dyad.leb_true_iff
        have hsum := sumMapLens_insertMap st.tsCache v (Dyad.canonDyad x, Dyad.canonDyad θ, Dyad.leb (Dyad.canonDyad θ) (Dyad.canonDyad x)) dag.length hv
        exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc, tsCacheSound_insertMap htc hb,
               mapSub_refl _, mapSub_insertMap _ _ _, by omega, by rw [hsum]; omega⟩
      | genx =>
        dsimp only
        have hb : Dyad.leb (DyadHomeo.genX.fwd (Dyad.canonDyad θ)) (Dyad.canonDyad x) = true ↔
                  Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact Dyad.leb_true_iff.trans (DyadHomeo.genx_le_iff_le_genX _ _).symm
        have hsum := sumMapLens_insertMap st.tsCache v (Dyad.canonDyad x, Dyad.canonDyad θ, Dyad.leb (DyadHomeo.genXFwd (Dyad.canonDyad θ)) (Dyad.canonDyad x)) dag.length hv
        exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc, tsCacheSound_insertMap htc hb,
               mapSub_refl _, mapSub_insertMap _ _ _, by omega, by rw [hsum]; omega⟩
      | genX =>
        dsimp only
        have hb : Dyad.leb (DyadHomeo.genx.fwd (Dyad.canonDyad θ)) (Dyad.canonDyad x) = true ↔
                  Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; exact Dyad.leb_true_iff.trans (DyadHomeo.genX_le_iff_le_genx _ _).symm
        have hsum := sumMapLens_insertMap st.tsCache v (Dyad.canonDyad x, Dyad.canonDyad θ, Dyad.leb (DyadHomeo.genxFwd (Dyad.canonDyad θ)) (Dyad.canonDyad x)) dag.length hv
        exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc, tsCacheSound_insertMap htc hb,
               mapSub_refl _, mapSub_insertMap _ _ _, by omega, by rw [hsum]; omega⟩
      | lift u =>
        rw [hg] at hgate; dsimp only
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := evalDAG_at_lift hwf hv hg
        cases hθ1 : Dyad.leb (Dyad.canonDyad θ) Dyad.one with
        | true =>
          simp only [ite_true]; have hθle := Dyad.leb_true_iff.mp hθ1
          cases hx1 : Dyad.leb (Dyad.canonDyad x) Dyad.one with
          | true =>
            simp only [ite_true]
            have hL := DyadHomeo.lift_of_le_one (evalDAG dag u) (Dyad.leb_true_iff.mp hx1)
            have hb : Dyad.leb (Dyad.canonDyad θ) (Dyad.canonDyad x) = true ↔
                      Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
              rw [hsem]; exact Dyad.leb_true_iff.trans (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hL))
            have hsum := sumMapLens_insertMap st.tsCache v (Dyad.canonDyad x, Dyad.canonDyad θ, Dyad.leb (Dyad.canonDyad θ) (Dyad.canonDyad x)) dag.length hv
            exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc, tsCacheSound_insertMap htc hb,
                   mapSub_refl _, mapSub_insertMap _ _ _, by omega, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]; have hxgt := Dyad.leb_false_iff.mp hx1
            have hsubPos : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.canonDyad x)) := by
              simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hxgt ⊢; omega
            have huPos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd (Dyad.subOne (Dyad.canonDyad x))) := by
              have hfu := evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate hv) (by omega : u < f)
              rw [← hfu]; exact evalDAG_pos hwf f u (Nat.lt_trans hgate hv) (by omega) _ hsubPos
            have hgt1 : Dyad.Le Dyad.one ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
              rw [hsem]
              refine (Dyad.le_congr (Dyad.eqv_refl Dyad.one) (DyadHomeo.lift_of_gt_one (evalDAG dag u) hxgt)).mpr ?_
              simp only [Dyad.Le, Dyad.Lt, Dyad.zero, Dyad.one, Dyad.addOne, Dyad.ofNat_pow2] at huPos ⊢; omega
            have hb : true = true ↔ Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) :=
              ⟨fun _ => Dyad.le_trans hθle hgt1, fun _ => rfl⟩
            have hsum := sumMapLens_insertMap st.tsCache v (Dyad.canonDyad x, Dyad.canonDyad θ, true) dag.length hv
            exact ⟨⟨fun _ => hcongr_le.mp (Dyad.le_trans hθle hgt1), fun _ => trivial⟩,
                   by simp [insertMap_apply], hpc, tsCacheSound_insertMap htc hb,
                   mapSub_refl _, mapSub_insertMap _ _ _, by omega, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hθgt := Dyad.leb_false_iff.mp hθ1
          cases hx1 : Dyad.leb (Dyad.canonDyad x) Dyad.one with
          | true =>
            simp only [ite_true]; have hxle := Dyad.leb_true_iff.mp hx1
            have hL := DyadHomeo.lift_of_le_one (evalDAG dag u) hxle
            have hnot : ¬ Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
              rw [hsem]; intro hle
              exact Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hθgt (Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_refl _) hL).mp hle) hxle))
            have hb : false = true ↔ Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) :=
              ⟨fun h => Bool.noConfusion h, fun h => False.elim (hnot h)⟩
            have hsum := sumMapLens_insertMap st.tsCache v (Dyad.canonDyad x, Dyad.canonDyad θ, false) dag.length hv
            exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc, tsCacheSound_insertMap htc hb,
                   mapSub_refl _, mapSub_insertMap _ _ _, by omega, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, bindTS_eq]; have hxgt := Dyad.leb_false_iff.mp hx1
            have hsubX : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.canonDyad x)) := by
              simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hxgt ⊢; omega
            have hsubT : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.canonDyad θ)) := by
              simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne, Dyad.ofNat_pow2] at hθgt ⊢; omega
            have h1 := ih st u (Dyad.subOne (Dyad.canonDyad x)) (Dyad.subOne (Dyad.canonDyad θ))
              (Nat.lt_trans hgate hv) (by omega) hsubX hsubT hpc htc
            dsimp only at h1; rcases h1 with ⟨hans1, _, hpc1, htc1, hpsub1, htsub1, hpsum1, htsum1⟩
            have hL := DyadHomeo.lift_of_gt_one (evalDAG dag u) hxgt
            have hshift : Dyad.Le (Dyad.subOne (Dyad.canonDyad θ)) ((evalDAG dag u).fwd (Dyad.subOne (Dyad.canonDyad x))) ↔
                          Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
              rw [hsem]
              have hA : Dyad.Eqv (Dyad.addOne (Dyad.subOne (Dyad.canonDyad θ))) (Dyad.canonDyad θ) := by
                simp only [Dyad.Eqv, Dyad.addOne, Dyad.subOne, Dyad.ofNat_pow2]; congr 1; omega
              exact Dyad.addOne_le_addOne.symm.trans (Dyad.le_congr hA (Dyad.eqv_symm hL))
            have hb := hans1.trans hshift
            have hsum := sumMapLens_insertMap (evalTopSignMemo dag f st u (Dyad.subOne (Dyad.canonDyad x)) (Dyad.subOne (Dyad.canonDyad θ))).state.tsCache
              v (Dyad.canonDyad x, Dyad.canonDyad θ, (evalTopSignMemo dag f st u (Dyad.subOne (Dyad.canonDyad x)) (Dyad.subOne (Dyad.canonDyad θ))).ans) dag.length hv
            exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc1, tsCacheSound_insertMap htc1 hb,
                   hpsub1, mapSub_trans htsub1 (mapSub_insertMap _ _ _), hpsum1, by rw [hsum, ← htsum1]; omega⟩
      | bfBridge _ =>
        simp only [bindPT_eq]
        have hr1 := evalPointMemo_spec hwf (f + 1) st.ptCache v (Dyad.canonDyad x) hv hf hcxPos hpc
        dsimp only at hr1; rcases hr1 with ⟨hout1, _, hpc1, hpsub1, hpsum1, _⟩
        have hb : Dyad.leb (Dyad.canonDyad θ) (evalPointMemo dag (f + 1) st.ptCache v (Dyad.canonDyad x)).out = true ↔
                  Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) :=
          Dyad.leb_true_iff.trans (Dyad.le_congr (Dyad.eqv_refl _) hout1)
        have hsum := sumMapLens_insertMap st.tsCache v
          (Dyad.canonDyad x, Dyad.canonDyad θ, Dyad.leb (Dyad.canonDyad θ) (evalPointMemo dag (f + 1) st.ptCache v (Dyad.canonDyad x)).out) dag.length hv
        exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc1, tsCacheSound_insertMap htc hb,
               hpsub1, mapSub_insertMap _ _ _, hpsum1, by rw [hsum]; omega⟩
      | cat u w =>
        rw [hg] at hgate; simp only [bindPT_eq, bindTS_eq]
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := evalDAG_at_cat hwf hv hg
        have hr1 := evalPointMemo_spec hwf f st.ptCache u (Dyad.canonDyad x)
          (Nat.lt_trans hgate.1 hv) (by omega) hcxPos hpc
        dsimp only at hr1; rcases hr1 with ⟨hout1, _, hpc1, hpsub1, hpsum1, _⟩
        have hyPos : Dyad.Lt Dyad.zero (evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).out := by
          have huPos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd (Dyad.canonDyad x)) := by
            have hfu := evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.1 hv) (by omega : u < f)
            rw [← hfu]; exact evalDAG_pos hwf f u (Nat.lt_trans hgate.1 hv) (by omega) _ hcxPos
          exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hout1)).mp huPos
        have hr2 := ih ⟨(evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).cache, st.tsCache⟩
          w (evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).out (Dyad.canonDyad θ)
          (Nat.lt_trans hgate.2 hv) (by omega) hyPos hcθPos hpc1 htc
        dsimp only at hr2; rcases hr2 with ⟨hans2, _, hpc2, htc2, hpsub2, htsub2, hpsum2, htsum2⟩
        have hb : (evalTopSignMemo dag f ⟨(evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).cache, st.tsCache⟩
            w (evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).out (Dyad.canonDyad θ)).ans = true ↔
                  Dyad.Le (Dyad.canonDyad θ) ((evalDAG dag v).fwd (Dyad.canonDyad x)) := by
          rw [hsem]; unfold DyadHomeo.comp; dsimp only
          exact hans2.trans (Dyad.le_congr (Dyad.eqv_refl _) ((evalDAG dag w).congr hout1))
        have hsum := sumMapLens_insertMap
          (evalTopSignMemo dag f ⟨(evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).cache, st.tsCache⟩
            w (evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).out (Dyad.canonDyad θ)).state.tsCache
          v (Dyad.canonDyad x, Dyad.canonDyad θ,
            (evalTopSignMemo dag f ⟨(evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).cache, st.tsCache⟩
              w (evalPointMemo dag f st.ptCache u (Dyad.canonDyad x)).out (Dyad.canonDyad θ)).ans) dag.length hv
        exact ⟨hb.trans hcongr_le, by simp [insertMap_apply], hpc2, tsCacheSound_insertMap htc2 hb,
               mapSub_trans hpsub1 hpsub2, mapSub_trans htsub2 (mapSub_insertMap _ _ _),
               by rw [← hpsum2, ← hpsum1]; omega, by rw [hsum, ← htsum2]; omega⟩
theorem evalTopSignMemo_iterGate_records_orbit (k : Nat) (θ : Dyad) (hθ : Dyad.Lt Dyad.zero θ) :
    ∀ (j : Nat), j ≤ k → ∀ (fuel : Nat) (ptc : PointCache) (m : Nat) (x : Dyad),
      iterGate k j < fuel → m + 2 ^ j ≤ 2 ^ k →
      Dyad.Eqv x (orbitPt m) → PtCacheSound (combShiftDAG k) ptc → PtCacheFreshFrom ptc k j m →
      let r := evalTopSignMemo (combShiftDAG k) fuel ⟨ptc, emptyTSCache⟩ (iterGate k j) x θ
      (r.ans = true ↔ Dyad.Le θ (orbitPt (m + 2 ^ j))) ∧
      (∀ i, m ≤ i → i + 1 < m + 2 ^ j →
        ∃ y, (Dyad.canonDyad (orbitPt i), y) ∈ r.state.ptCache (stepGate k)) ∧
      (∃ b, (Dyad.canonDyad (orbitPt (m + 2 ^ j - 1)), Dyad.canonDyad θ, b) ∈ r.state.tsCache (stepGate k)) ∧
      r.ptMisses + sumMapLens ptc (combShiftDAG k).length = sumMapLens r.state.ptCache (combShiftDAG k).length ∧
      r.tsMisses = sumMapLens r.state.tsCache (combShiftDAG k).length := by
  intro j
  induction j with
  | zero =>
    intro _ fuel ptc m x hfuel hm hxe hpc _
    have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
    have hv : stepGate k < (combShiftDAG k).length := by rw [hlen]; simp [stepGate]; omega
    have hxPos : Dyad.Lt Dyad.zero x :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxe)).mp (orbitPt_pos m)
    have hspec := evalTopSignMemo_spec hwf fuel ⟨ptc, emptyTSCache⟩ (stepGate k) x θ
      hv hfuel hxPos hθ hpc (tsCacheSound_empty _)
    dsimp only [iterGate, Nat.pow_zero] at hspec hm ⊢
    rcases hspec with ⟨hans, hts_mem, _, _, _, _, hpsum, htsum⟩
    have horb := Dyad.eqv_trans ((evalDAG (combShiftDAG k) (stepGate k)).congr hxe)
      ((evalDAG_stepGate_spec k).2.2.2 m (by omega))
    rw [Dyad.canonDyad_eq_of_eqv hxe] at hts_mem
    rw [sumMapLens_empty, Nat.add_zero] at htsum
    have hsub1 : m + 1 - 1 = m := by omega
    rw [hsub1]
    exact ⟨hans.trans (Dyad.le_congr (Dyad.eqv_refl θ) horb), fun _ _ _ => False.elim (by omega), ⟨_, hts_mem⟩, hpsum, htsum⟩
  | succ j' ih =>
    intro hj fuel ptc m x hfuel hm hxe hpc hfresh
    have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
    have hv : iterGate k (j' + 1) < (combShiftDAG k).length := by rw [hlen]; simp [iterGate, stepGate]; omega
    have hpow : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_two]
    have hxPos : Dyad.Lt Dyad.zero x :=
      (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxe)).mp (orbitPt_pos m)
    have hspec := evalTopSignMemo_spec hwf fuel ⟨ptc, emptyTSCache⟩ (iterGate k (j' + 1)) x θ
      hv hfuel hxPos hθ hpc (tsCacheSound_empty _)
    dsimp only at hspec; rcases hspec with ⟨hans, _, _, _, _, _, hpsum, htsum⟩
    rw [sumMapLens_empty, Nat.add_zero] at htsum
    have horb := Dyad.eqv_trans ((evalDAG (combShiftDAG k) (iterGate k (j' + 1))).congr hxe)
      ((evalDAG_iterGate_spec k (j' + 1) hj).2.2.2 m hm)
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f' =>
      have hget := combShiftDAG_getD_iter k j' (by omega)
      have hj_lt_f : iterGate k j' < f' := by cases j' <;> simp [iterGate, stepGate] at hfuel ⊢ <;> omega
      have h2j_pos : 1 ≤ 2 ^ j' := Nat.one_le_pow _ _ (by decide)
      have hm1 : m + 2 ^ j' ≤ 2 ^ k := by rw [hpow] at hm; omega
      have hm2 : m + 2 ^ j' + 2 ^ j' ≤ 2 ^ k := by rw [hpow] at hm; omega
      have hcx_orb : Dyad.Eqv (Dyad.canonDyad x) (orbitPt m) := Dyad.eqv_trans (Dyad.canonDyad_eqv x) hxe
      have hr1 := evalPointMemo_iterGate_records_orbit k j' (by omega) f' ptc m (Dyad.canonDyad x)
        hj_lt_f hm1 hcx_orb hpc (fun r hr => hfresh r (by omega))
      dsimp only at hr1; rcases hr1 with ⟨hout1, hpc1, _, hfresh1, hcov1, _, _⟩
      have hr2 := ih (by omega) f' (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).cache
        (m + 2 ^ j') (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).out
        hj_lt_f hm2 hout1 hpc1 hfresh1
      dsimp only at hr2; rcases hr2 with ⟨_, hcov2_pt, ⟨b2, hmem2_ts⟩, _, _⟩
      have hunf : evalTopSignMemo (combShiftDAG k) (f' + 1) ⟨ptc, emptyTSCache⟩ (iterGate k (j' + 1)) x θ =
        let r1 := evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)
        let r2 := evalTopSignMemo (combShiftDAG k) f' ⟨r1.cache, emptyTSCache⟩ (iterGate k j') r1.out (Dyad.canonDyad θ)
        ⟨r2.ans, ⟨r2.state.ptCache, insertMap r2.state.tsCache (iterGate k (j' + 1)) (Dyad.canonDyad x, Dyad.canonDyad θ, r2.ans)⟩,
          r1.misses + r2.ptMisses, r2.tsMisses + 1⟩ := by
        rw [evalTopSignMemo]; simp only [forceDyad_eq, emptyTSCache, emptyMap_apply, lookupTS]; rw [hget]; simp only [bindPT_eq, bindTS_eq]
      have hθ_idem : Dyad.canonDyad (Dyad.canonDyad θ) = Dyad.canonDyad θ :=
        Dyad.canonDyad_eq_of_eqv (Dyad.canonDyad_eqv θ)
      have h2_eq : evalTopSignMemo (combShiftDAG k) f'
            ⟨(evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).cache, emptyTSCache⟩
            (iterGate k j') (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).out (Dyad.canonDyad θ) =
          evalTopSignMemo (combShiftDAG k) f'
            ⟨(evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).cache, emptyTSCache⟩
            (iterGate k j') (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).out θ := by
        cases f' with
        | zero => exact False.elim (by omega)
        | succ f'' => unfold evalTopSignMemo; simp only [hθ_idem]
      have hpsub2 : MapSub (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).cache
          (evalTopSignMemo (combShiftDAG k) f'
            ⟨(evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).cache, emptyTSCache⟩
            (iterGate k j') (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).out θ).state.ptCache := by
        have hyPos : Dyad.Lt Dyad.zero (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).out :=
          (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hout1)).mp (orbitPt_pos (m + 2 ^ j'))
        have hj_lt_len : iterGate k j' < (combShiftDAG k).length := by
          rw [hlen]; cases j' <;> simp [iterGate, stepGate] <;> omega
        exact (evalTopSignMemo_spec hwf f'
          ⟨(evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).cache, emptyTSCache⟩
          (iterGate k j') (evalPointMemo (combShiftDAG k) f' ptc (iterGate k j') (Dyad.canonDyad x)).out θ
          hj_lt_len hj_lt_f hyPos hθ hpc1 (tsCacheSound_empty (combShiftDAG k))).2.2.2.2.1
      refine ⟨hans.trans (Dyad.le_congr (Dyad.eqv_refl θ) horb), ?_, ?_, hpsum, htsum⟩
      · intro i hi1 hi2; rw [hunf]; dsimp only; rw [h2_eq]
        by_cases hlow : i < m + 2 ^ j'
        · rcases (hcov1 i hi1 hlow).1 with ⟨y1, hm1⟩
          exact ⟨y1, hpsub2 (stepGate k) _ hm1⟩
        · exact hcov2_pt i (by omega) (by omega)
      · rw [hunf]; dsimp only; rw [h2_eq]
        have hidx : m + 2 ^ j' + 2 ^ j' - 1 = m + 2 ^ (j' + 1) - 1 := by omega
        rw [← hidx]
        exact ⟨b2, mapSub_insertMap _ _ _ (stepGate k) _ hmem2_ts⟩

/-- **THEOREM 3B (PARADIGM b — 1-Bit `TopSignMemo` Exponential Lower Bound)** -/
theorem combShiftDAG_topSignMemo_exp_lower_bound (k : Nat) (hk : 1 ≤ k) (θ : Dyad) (hθ : Dyad.Lt Dyad.zero θ) :
    let dag := combShiftDAG k
    let r := evalTopSignMemo dag dag.length emptyTopSignState (iterGate k k) Dyad.fiveHalves θ
    (r.ans = true ↔ Dyad.Le θ (orbitPt (2 ^ k))) ∧
    2 ^ k - 1 ≤ (r.state.ptCache (stepGate k)).length ∧
    1 ≤ (r.state.tsCache (stepGate k)).length ∧
    2 ^ k ≤ (r.state.ptCache (stepGate k)).length + (r.state.tsCache (stepGate k)).length ∧
    2 ^ k - 1 ≤ r.ptMisses ∧
    1 ≤ r.tsMisses ∧
    2 ^ k ≤ r.ptMisses + r.tsMisses := by
  have hlen := combShiftDAG_length k
  have hfuel : iterGate k k < (combShiftDAG k).length := by
    rw [hlen]; cases k <;> simp [iterGate, stepGate] <;> omega
  have hfresh0 : PtCacheFreshFrom emptyPointCache k k 0 := by intro _ _ _ _ _; rfl
  have hrun := evalTopSignMemo_iterGate_records_orbit k θ hθ k (Nat.le_refl k) (combShiftDAG k).length
    emptyPointCache 0 Dyad.fiveHalves hfuel (by omega) (Dyad.eqv_symm orbitPt_zero_eqv)
    (ptCacheSound_empty _) hfresh0
  dsimp only at hrun; rcases hrun with ⟨hans, hcov_pt, ⟨b_last, hmem_ts⟩, hpsum, htsum⟩
  simp only [Nat.zero_add] at hans hcov_pt hmem_ts
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hsub_pt : ∀ a ∈ canonOrbitList 0 (2 ^ k - 1),
      a ∈ ((evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
            (iterGate k k) Dyad.fiveHalves θ).state.ptCache (stepGate k)).map Prod.fst := by
    intro a ha; rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases (mem_orbitPtList_iff 0 (2 ^ k - 1) x).mp hx with ⟨i, _, hi, rfl⟩
    rcases hcov_pt i (Nat.zero_le i) (by omega) with ⟨y, hmem⟩
    exact List.mem_map.mpr ⟨(Dyad.canonDyad (orbitPt i), y), hmem, rfl⟩
  have hpt_ge : 2 ^ k - 1 ≤ ((evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).state.ptCache (stepGate k)).length := by
    have h := nodup_subset_length_le (canonOrbitList 0 (2 ^ k - 1)) _ (canonOrbitList_pairwise_ne 0 (2 ^ k - 1)) hsub_pt
    rwa [canonOrbitList_length, List.length_map] at h
  have hts_ge : 1 ≤ ((evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).state.tsCache (stepGate k)).length := by
    cases hts : (evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).state.tsCache (stepGate k) with
    | nil => unfold emptyTopSignState at hts; rw [hts] at hmem_ts; cases hmem_ts
    | cons _ _ => simp
  have hstep_lt : stepGate k < (combShiftDAG k).length := by rw [hlen]; simp [stepGate]; omega
  rw [sumMapLens_empty, Nat.add_zero] at hpsum
  have hptm_ge : 2 ^ k - 1 ≤ (evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).ptMisses := by
    have hw := mapLen_le_sumMapLens (evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).state.ptCache (combShiftDAG k).length (stepGate k) hstep_lt
    unfold emptyTopSignState at hw hpt_ge ⊢; omega
  have htsm_ge : 1 ≤ (evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).tsMisses := by
    have hw := mapLen_le_sumMapLens (evalTopSignMemo (combShiftDAG k) (combShiftDAG k).length emptyTopSignState
      (iterGate k k) Dyad.fiveHalves θ).state.tsCache (combShiftDAG k).length (stepGate k) hstep_lt
    unfold emptyTopSignState at hw hts_ge ⊢; omega
  exact ⟨hans, hpt_ge, hts_ge, by omega, hptm_ge, htsm_ge, by omega⟩

-- =============================================================================
-- SECTION 4: PARADIGM (c) — Explicit `PAHomeo` Breakpoints & Thompson-`F`
--            Tree-Pair Diagrams (`TPD`) (`≥ 2^k` on `B_k`, `F_0`, AND `F_k`!)
-- =============================================================================

/-- Explicit piecewise-affine homeomorphism on `(0, ∞)` with trailing slope `1` (`slope = 0`)
    on `(sum dx, ∞)`: `segs.length` is the exact breakpoint count `P(g)`! -/
structure PAHomeo where
  segs : List (Dyad × Int)
  deriving DecidableEq, Repr
def paToPiecesAux (x0 y0 : Dyad) : List (Dyad × Int) → List MergedBitPiece
  | [] => [⟨x0, none, 0, Dyad.subAlign y0 x0⟩]
  | (dx, sl) :: rest =>
    let x1 := Dyad.addAlign x0 dx
    let dy := Dyad.scale2Align dx sl
    let y1 := Dyad.addAlign y0 dy
    let off := Dyad.subAlign y0 (Dyad.scale2Align x0 sl)
    ⟨x0, some x1, sl, off⟩ :: paToPiecesAux x1 y1 rest
def PAHomeo.toPieces (p : PAHomeo) : List MergedBitPiece :=
  paToPiecesAux Dyad.zero Dyad.zero p.segs
theorem paToPiecesAux_length (x0 y0 : Dyad) :
    ∀ segs : List (Dyad × Int), (paToPiecesAux x0 y0 segs).length = segs.length + 1
  | [] => rfl
  | _ :: rest => by simp [paToPiecesAux, paToPiecesAux_length _ _ rest]
theorem PAHomeo.toPieces_length (p : PAHomeo) : p.toPieces.length = p.segs.length + 1 :=
  paToPiecesAux_length Dyad.zero Dyad.zero p.segs

/-- A `PAHomeo` `p` is sound for `h : DyadHomeo` when its `p.segs.length + 1` pieces
    are sound for `h` and cover every positive dyadic `x > 0`. -/
def PAHomeoSound (p : PAHomeo) (h : DyadHomeo) : Prop :=
  (∀ pc ∈ p.toPieces, pc.Sound h) ∧
  (∀ x : Dyad, Dyad.Lt Dyad.zero x → ∃ pc ∈ p.toPieces, pc.InDom x)

/-- Constructive full binary tree for Thompson-`F` Tree-Pair Diagrams (`TPD`). -/
inductive BinTree where
  | leaf
  | node (l r : BinTree)
  deriving DecidableEq, Repr
def BinTree.leaves : BinTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves
def BinTree.carets : BinTree → Nat
  | .leaf => 0
  | .node l r => 1 + l.carets + r.carets
theorem BinTree.leaves_eq_carets_add_one : ∀ t : BinTree, t.leaves = t.carets + 1
  | .leaf => rfl
  | .node l r => by
    simp only [BinTree.leaves, BinTree.carets, BinTree.leaves_eq_carets_add_one l, BinTree.leaves_eq_carets_add_one r]
    omega

/-- A Thompson-`F` Tree-Pair Diagram `(dom, rng)` consists of two full binary trees with
    equal leaf count whose `dom.leaves` leaves carry an exact affine partition of `(0, ∞)`
    representing `h : DyadHomeo`. -/
structure TPD where
  dom : BinTree
  rng : BinTree
  deriving DecidableEq, Repr
def TPDValid (t : TPD) (h : DyadHomeo) : Prop :=
  t.dom.leaves = t.rng.leaves ∧
  ∃ tbl : List MergedBitPiece,
    tbl.length = t.dom.leaves ∧
    (∀ pc ∈ tbl, pc.Sound h) ∧
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → ∃ pc ∈ tbl, pc.InDom x)
abbrev evenPtList (m n : Nat) : List Dyad := seqList (fun i => Dyad.ofNat (2 * i + 2)) m n

/-- **THEOREM 4 (PARADIGM c — Explicit `PAHomeo` & Thompson-`F` `TPD` Exponential Lower Bound)** -/
theorem combShiftDAG_paHomeo_and_tpd_exp_lower_bound (k : Nat) :
    let dag := combShiftDAG k
    let Bk := evalDAG dag (combGate k k)
    let F0 := evalDAG dag (stepGate k)
    let Fk := evalDAG dag (iterGate k k)
    (∀ p : PAHomeo, PAHomeoSound p Bk → 2 ^ k ≤ p.toPieces.length ∧ 2 ^ k - 1 ≤ p.segs.length) ∧
    (∀ p : PAHomeo, PAHomeoSound p F0 → 2 ^ k ≤ p.toPieces.length ∧ 2 ^ k - 1 ≤ p.segs.length) ∧
    (∀ p : PAHomeo, PAHomeoSound p Fk → 2 ^ k ≤ p.toPieces.length ∧ 2 ^ k - 1 ≤ p.segs.length) ∧
    (∀ t : TPD, TPDValid t Bk → 2 ^ k ≤ t.dom.leaves ∧ 2 ^ k ≤ t.rng.leaves) ∧
    (∀ t : TPD, TPDValid t F0 → 2 ^ k ≤ t.dom.leaves ∧ 2 ^ k ≤ t.rng.leaves) ∧
    (∀ t : TPD, TPDValid t Fk → 2 ^ k ≤ t.dom.leaves ∧ 2 ^ k ≤ t.rng.leaves) := by
  have hRT := combShiftDAG_rangeTable_exp_lower_bound k
  have hstep_lb := hRT.2.2.2.2.2.2.1; have hcomb_lb := hRT.2.2.2.2.2.2.2
  have hFk_lb : ∀ tbl : List MergedBitPiece,
      (∀ pc ∈ tbl, pc.Sound (evalDAG (combShiftDAG k) (iterGate k k))) →
      (∀ x : Dyad, Dyad.Lt Dyad.zero x → ∃ pc ∈ tbl, pc.InDom x) → 2 ^ k ≤ tbl.length := by
    intro tbl hTs hTc
    have aux : ∀ (m n : Nat), m + n ≤ 2 ^ k →
        (seqList (fun i => Dyad.ofNat (2 * i + 2)) m n).Pairwise
          (fun x y => ∀ pc : MergedBitPiece, pc.Sound (evalDAG (combShiftDAG k) (iterGate k k)) → pc.InDom x → ¬ pc.InDom y) := by
      intro m n; induction n generalizing m with
      | zero => intro _; exact List.Pairwise.nil
      | succ n' ih =>
        intro hmn; simp only [seqList]
        refine List.pairwise_cons.mpr ⟨?_, ih (m + 1) (by omega)⟩
        intro y hy pc hps h1 h2; rcases (mem_seqList_iff _ (m + 1) n' y).mp hy with ⟨i, hi1, hi2, rfl⟩
        exact iterGate_no_piece_covers_two_evenPts k (by omega) (by omega) hps h1 h2
    have hcovL : ∀ x ∈ evenPtList 0 (2 ^ k), ∃ pc ∈ tbl, pc.InDom x := by
      intro x hx; rcases (mem_seqList_iff _ 0 (2 ^ k) x).mp hx with ⟨i, _, _, rfl⟩
      exact hTc (Dyad.ofNat (2 * i + 2)) (by simp only [Dyad.Lt, Dyad.zero, Dyad.ofNat]; omega)
    have hle := sound_covering_length_ge _ (evenPtList 0 (2 ^ k)) tbl hTs hcovL (aux 0 (2 ^ k) (by omega))
    rwa [seqList_length] at hle
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ⟨hTs, hTc⟩; have h1 := hcomb_lb p.toPieces hTs (fun i _ => hTc (orbitPt i) (orbitPt_pos i)); have hlen := p.toPieces_length; exact ⟨h1, by omega⟩
  · intro p ⟨hTs, hTc⟩; have h1 := hstep_lb p.toPieces hTs (fun i _ => hTc (orbitPt i) (orbitPt_pos i)); have hlen := p.toPieces_length; exact ⟨h1, by omega⟩
  · intro p ⟨hTs, hTc⟩; have h1 := hFk_lb p.toPieces hTs hTc; have hlen := p.toPieces_length; exact ⟨h1, by omega⟩
  · intro t ⟨heq, tbl, hlen, hTs, hTc⟩; have h1 := hcomb_lb tbl hTs (fun i _ => hTc (orbitPt i) (orbitPt_pos i)); exact ⟨by omega, by omega⟩
  · intro t ⟨heq, tbl, hlen, hTs, hTc⟩; have h1 := hstep_lb tbl hTs (fun i _ => hTc (orbitPt i) (orbitPt_pos i)); exact ⟨by omega, by omega⟩
  · intro t ⟨heq, tbl, hlen, hTs, hTc⟩; have h1 := hFk_lb tbl hTs hTc; exact ⟨by omega, by omega⟩

-- Executable `PAHomeo` compiler for pure-kernel `by decide +kernel` witnesses (`k = 1..4`)!
def simpSegs : List (Dyad × Int) → List (Dyad × Int)
  | [] => []
  | (dx, sl) :: rest =>
    if Dyad.eqvb dx Dyad.zero then simpSegs rest
    else match simpSegs rest with
      | [] => if sl = 0 then [] else [(Dyad.canonDyad dx, sl)]
      | (dx2, sl2) :: r2 =>
        if sl = sl2 then (Dyad.canonDyad (Dyad.addAlign dx dx2), sl) :: r2
        else (Dyad.canonDyad dx, sl) :: (dx2, sl2) :: r2
def paCompFuel : Nat → List (Dyad × Int) → List (Dyad × Int) → List (Dyad × Int)
  | 0, hs, gs => hs ++ gs
  | _, [], gs => gs
  | _, hs, [] => hs
  | fuel + 1, (hdx, hsl) :: hrest, (gdx, gsl) :: grest =>
    forceDyad (Dyad.canonDyad (Dyad.scale2Align hdx hsl)) fun dyh =>
    if Dyad.ltb dyh gdx then
      (hdx, hsl + gsl) :: paCompFuel fuel hrest ((Dyad.canonDyad (Dyad.subAlign gdx dyh), gsl) :: grest)
    else if Dyad.eqvb dyh gdx then
      (hdx, hsl + gsl) :: paCompFuel fuel hrest grest
    else
      forceDyad (Dyad.canonDyad (Dyad.scale2Align gdx (-hsl))) fun dxu =>
      (dxu, hsl + gsl) :: paCompFuel fuel ((Dyad.canonDyad (Dyad.subAlign hdx dxu), hsl) :: hrest) grest
def paComp (hs gs : List (Dyad × Int)) : List (Dyad × Int) :=
  simpSegs (paCompFuel (hs.length + gs.length + 2) hs gs)
def evalPADAGList (dag : List DAGGate) : List (List (Dyad × Int)) :=
  dag.foldl (fun acc g =>
    let segs := match g with
      | .id => []
      | .genx => [(Dyad.one, 1)]
      | .genX => [(Dyad.two, -1)]
      | .lift u =>
        let su := acc.getD u []
        if su.isEmpty then [] else simpSegs ((Dyad.one, 0) :: su)
      | .bfBridge u =>
        let su := acc.getD u []
        let lu := if su.isEmpty then [] else simpSegs ((Dyad.one, 0) :: su)
        paComp lu [(Dyad.two, -1)]
      | .cat u w => paComp (acc.getD u []) (acc.getD w [])
    acc ++ [segs]) []
def paEvalSegs : List (Dyad × Int) → Dyad → Dyad → Dyad
  | [], yAcc, xRem => Dyad.canonDyad (Dyad.addAlign yAcc xRem)
  | (dx, sl) :: rest, yAcc, xRem =>
    if Dyad.leb xRem dx then
      Dyad.canonDyad (Dyad.addAlign yAcc (Dyad.scale2Align xRem sl))
    else
      paEvalSegs rest (Dyad.canonDyad (Dyad.addAlign yAcc (Dyad.scale2Align dx sl)))
        (Dyad.canonDyad (Dyad.subAlign xRem dx))

-- =============================================================================
-- SECTION 5: GRAND UNIFIED FLAT-MEMOIZER BARRIER
--            (`theorem_cascUTLC_defeats_all_flat_memoizers`)
--            & `∅`-Assumption `by decide +kernel` Witnesses (`k = 3, 4`)
-- =============================================================================

/-- **HEADLINE UNIFIED FLAT-MEMOIZER BARRIER (`theorem_cascUTLC_defeats_all_flat_memoizers`)**:
    For EVERY `k ≥ 1`, on `dag := combShiftDAG k` (`6 * k + 7` Thompson-`F` `BF`-mode gates,
    well-formed `DAGWF`, `Q = 1` single root query `(iterGate k k, 5/2)`), ALL THREE flat
    DAG evaluation paradigms simultaneously incur **`≥ 2^k` (`Ω(2^k)`)** space & time:
    - **(a) `FusedDetLCRangeTable` (Coalescing OFF AND Arbitrary Sound Coalescing ON)**:
      `|(cache (stepGate k))| ≥ 2^k`, `|(cache (combGate k k))| ≥ 2^k`, `maxWidth ≥ 2^k`,
      `misses ≥ 2^k`, AND every sound coalesced affine table covering the visited orbit points has `≥ 2^k` pieces!
    - **(b) `PointEvalMemo` & 1-Bit `TopSignMemo`**:
      `PointEvalMemo` incurs `≥ 2^k` distinct canonical `(stepGate k, [x]_Eqv)` misses AND
      `≥ 2^k` distinct `(combGate k k, [x]_Eqv)` misses; even 1-bit `TopSignMemo` (with `O(1)`
      `lift`-peeling & `genx`/`genX` threshold propagation, for EVERY threshold `θ > 0`) incurs
      `≥ 2^k - 1` `PointEvalMemo` misses + `≥ 1` `TopSignMemo` miss = `≥ 2^k` total misses!
    - **(c) Explicit `PAHomeo` & Thompson-`F` Tree-Pair Diagrams (`TPD`)**:
      For ALL THREE semantic elements `B_k`, `F_0`, AND `F_k`, EVERY sound `PAHomeo` has
      `≥ 2^k` affine pieces (`≥ 2^k - 1` breakpoints) and EVERY valid Thompson-`F` `TPD`
      has `≥ 2^k` leaves! -/
theorem theorem_cascUTLC_defeats_all_flat_memoizers (k : Nat) (hk : 1 ≤ k) :
    let dag := combShiftDAG k
    let rRT := evalRangeTable dag dag.length emptyCache (iterGate k k) Dyad.fiveHalves
    let rPT := evalPointMemo dag dag.length emptyPointCache (iterGate k k) Dyad.fiveHalves
    DAGWF dag ∧
    dag.length = 6 * k + 7 ∧
    -- Exact semantic parity between RangeTable and PointEvalMemo
    Dyad.Eqv rRT.out (orbitPt (2 ^ k)) ∧
    Dyad.Eqv rPT.out (orbitPt (2 ^ k)) ∧
    -- (a) FusedDetLCRangeTable (Coalesce OFF & Arbitrary Sound Coalesce ON)
    (2 ^ k ≤ (rRT.cache (stepGate k)).length ∧
     2 ^ k ≤ (rRT.cache (combGate k k)).length ∧
     2 ^ k ≤ maxWidth rRT.cache dag.length ∧
     2 ^ k ≤ rRT.misses ∧
     (∀ T : List MergedBitPiece,
       (∀ pc ∈ T, pc.Sound (evalDAG dag (stepGate k))) →
       (∀ i < 2 ^ k, ∃ pc ∈ T, pc.InDom (orbitPt i)) →
       2 ^ k ≤ T.length)) ∧
    -- (b) PointEvalMemo & 1-Bit TopSignMemo (for EVERY threshold θ > 0)
    (2 ^ k ≤ (rPT.cache (stepGate k)).length ∧
     2 ^ k ≤ (rPT.cache (combGate k k)).length ∧
     2 ^ k ≤ rPT.misses ∧
     (∀ θ : Dyad, Dyad.Lt Dyad.zero θ →
       let rTS := evalTopSignMemo dag dag.length emptyTopSignState (iterGate k k) Dyad.fiveHalves θ
       (rTS.ans = true ↔ Dyad.Le θ (orbitPt (2 ^ k))) ∧
       2 ^ k - 1 ≤ (rTS.state.ptCache (stepGate k)).length ∧
       1 ≤ (rTS.state.tsCache (stepGate k)).length ∧
       2 ^ k ≤ (rTS.state.ptCache (stepGate k)).length + (rTS.state.tsCache (stepGate k)).length ∧
       2 ^ k ≤ rTS.ptMisses + rTS.tsMisses)) ∧
    -- (c) Explicit PAHomeo & Thompson-F Tree-Pair Diagram (TPD) on B_k, F_0, AND F_k
    ((∀ p : PAHomeo, PAHomeoSound p (evalDAG dag (combGate k k)) → 2 ^ k ≤ p.toPieces.length ∧ 2 ^ k - 1 ≤ p.segs.length) ∧
     (∀ p : PAHomeo, PAHomeoSound p (evalDAG dag (stepGate k)) → 2 ^ k ≤ p.toPieces.length ∧ 2 ^ k - 1 ≤ p.segs.length) ∧
     (∀ p : PAHomeo, PAHomeoSound p (evalDAG dag (iterGate k k)) → 2 ^ k ≤ p.toPieces.length ∧ 2 ^ k - 1 ≤ p.segs.length) ∧
     (∀ t : TPD, TPDValid t (evalDAG dag (combGate k k)) → 2 ^ k ≤ t.dom.leaves) ∧
     (∀ t : TPD, TPDValid t (evalDAG dag (stepGate k)) → 2 ^ k ≤ t.dom.leaves) ∧
     (∀ t : TPD, TPDValid t (evalDAG dag (iterGate k k)) → 2 ^ k ≤ t.dom.leaves)) := by
  have hRT := combShiftDAG_rangeTable_exp_lower_bound k
  have hPT := combShiftDAG_pointEvalMemo_exp_lower_bound k
  have hPA := combShiftDAG_paHomeo_and_tpd_exp_lower_bound k
  refine ⟨combShiftDAG_wf k, combShiftDAG_length k, hRT.1, hPT.1,
    ⟨hRT.2.1, hRT.2.2.1, hRT.2.2.2.1, hRT.2.2.2.2.1, hRT.2.2.2.2.2.2.1⟩,
    ⟨hPT.2.1, hPT.2.2.1, hPT.2.2.2.1, ?_⟩,
    ⟨hPA.1, hPA.2.1, hPA.2.2.1, fun t ht => (hPA.2.2.2.1 t ht).1,
     fun t ht => (hPA.2.2.2.2.1 t ht).1, fun t ht => (hPA.2.2.2.2.2 t ht).1⟩⟩
  intro θ hθ
  have hTS := combShiftDAG_topSignMemo_exp_lower_bound k hk θ hθ
  exact ⟨hTS.1, hTS.2.1, hTS.2.2.1, hTS.2.2.2.1, hTS.2.2.2.2.2.2⟩

-- =============================================================================
-- Pure-Kernel `∅`-Assumption `by decide +kernel` Witnesses (`k = 3, 4` + Parity)
-- =============================================================================

def checkCombShiftWitness (k : Nat) (expW expBP_B expBP_F : Nat) : Bool :=
  let dag := combShiftDAG k
  let n := 6 * k + 7
  forceDyad (Dyad.canonDyad (orbitPt (2 ^ k))) fun yExp =>
  bindRT (evalRangeTable dag n emptyCache (iterGate k k) Dyad.fiveHalves) fun _ rtOut rtCache _ _ =>
  bindPT (evalPointMemo dag n emptyPointCache (iterGate k k) Dyad.fiveHalves) fun ptOut ptCache _ _ =>
  bindTS (evalTopSignMemo dag n emptyTopSignState (iterGate k k) Dyad.fiveHalves Dyad.one) fun tsAns tsPt tsTs _ _ =>
  match evalPADAGList dag with
  | [] => false
  | h :: t =>
    let paAll := h :: t
    match paAll.getD (iterGate k k) [] with
    | [] => false
    | fh :: ft =>
      let paFk := fh :: ft
      (dag.length == n) &&
      (Dyad.canonDyad rtOut == yExp) &&
      (Dyad.canonDyad ptOut == yExp) &&
      (paEvalSegs paFk Dyad.zero Dyad.fiveHalves == yExp) &&
      (tsAns == true) &&
      ((rtCache (stepGate k)).length == expW) &&
      ((rtCache (combGate k k)).length == expW) &&
      (expW <= maxWidth rtCache n) &&
      ((ptCache (stepGate k)).length == expW) &&
      ((ptCache (combGate k k)).length == expW) &&
      ((tsPt (stepGate k)).length == expW - 1) &&
      ((tsTs (stepGate k)).length == 1) &&
      ((paAll.getD (combGate k k) []).length == expBP_B) &&
      ((paAll.getD (stepGate k) []).length == expBP_B) &&
      (paFk.length == expBP_F)
def checkCombShiftWitnessRTPA (k : Nat) (expW expBP_B expBP_F : Nat) : Bool :=
  let dag := combShiftDAG k
  let n := 6 * k + 7
  forceDyad (Dyad.canonDyad (orbitPt (2 ^ k))) fun yExp =>
  bindRT (evalRangeTable dag n emptyCache (iterGate k k) Dyad.fiveHalves) fun _ rtOut rtCache _ _ =>
  match evalPADAGList dag with
  | [] => false
  | h :: t =>
    let paAll := h :: t
    match paAll.getD (iterGate k k) [] with
    | [] => false
    | fh :: ft =>
      let paFk := fh :: ft
      (dag.length == n) && (Dyad.canonDyad rtOut == yExp) &&
      (paEvalSegs paFk Dyad.zero Dyad.fiveHalves == yExp) &&
      ((rtCache (stepGate k)).length == expW) && ((rtCache (combGate k k)).length == expW) &&
      (expW <= maxWidth rtCache n) && ((paAll.getD (combGate k k) []).length == expBP_B) &&
      ((paAll.getD (stepGate k) []).length == expBP_B) && (paFk.length == expBP_F)

/-- **Pure-Kernel `∅`-Assumption Witness 1 (`k = 3`, `25` gates)**:
    Certifies `RT = 8`, `PT = 8`, `TS = 7 + 1 = 8`, `P(B_3) = P(F_0) = 25`,
    `P(F_3) = 95 = 4^3 + 4 * 2^3 - 1`, and exact 4-way output parity with `orbitPt 8`! -/
theorem witness_combShiftDAG_k3_all_flat_memoizers_defeated :
    checkCombShiftWitness 3 8 25 95 = true := by decide +kernel

/-- **Pure-Kernel `∅`-Assumption Witness 2 (`k = 4`, `31` gates)**:
    Certifies exact `RT(F_0) = RT(B_4) = 16`, `maxWidth ≥ 16`, `P(B_4) = P(F_0) = 49`,
    `P(F_4) = 319 = 4^4 + 4 * 2^4 - 1`, and exact output parity with `orbitPt 16`! -/
theorem witness_combShiftDAG_k4_all_flat_memoizers_defeated :
    checkCombShiftWitnessRTPA 4 16 49 319 = true := by decide +kernel

/-- **Pure-Kernel `∅`-Assumption Witness 3 (`k = 1, 2, 3, 4` Ladder & Exact Parity)** -/
theorem witness_combShiftDAG_ladder_k1_to_k4_exact_parity :
    checkCombShiftWitness 1 2 7 11 = true ∧
    checkCombShiftWitness 2 4 13 31 = true ∧
    checkCombShiftWitness 3 8 25 95 = true ∧
    checkCombShiftWitnessRTPA 4 16 49 319 = true :=
  ⟨by decide +kernel, by decide +kernel,
   witness_combShiftDAG_k3_all_flat_memoizers_defeated,
   witness_combShiftDAG_k4_all_flat_memoizers_defeated⟩

/-- **Track 68B4 Grand Master Capstone (`track68b4_unified_flat_memoizer_barrier_master`)** -/
theorem track68b4_unified_flat_memoizer_barrier_master :
    (∀ k : Nat, 1 ≤ k →
      let dag := combShiftDAG k
      let rRT := evalRangeTable dag dag.length emptyCache (iterGate k k) Dyad.fiveHalves
      let rPT := evalPointMemo dag dag.length emptyPointCache (iterGate k k) Dyad.fiveHalves
      let rTS := evalTopSignMemo dag dag.length emptyTopSignState (iterGate k k) Dyad.fiveHalves Dyad.one
      DAGWF dag ∧ dag.length = 6 * k + 7 ∧
      2 ^ k ≤ (rRT.cache (stepGate k)).length ∧
      2 ^ k ≤ (rPT.cache (stepGate k)).length ∧
      2 ^ k ≤ (rTS.state.ptCache (stepGate k)).length + (rTS.state.tsCache (stepGate k)).length ∧
      (∀ T : List MergedBitPiece,
        (∀ pc ∈ T, pc.Sound (evalDAG dag (stepGate k))) →
        (∀ i < 2 ^ k, ∃ pc ∈ T, pc.InDom (orbitPt i)) → 2 ^ k ≤ T.length) ∧
      (∀ p : PAHomeo, PAHomeoSound p (evalDAG dag (iterGate k k)) → 2 ^ k ≤ p.toPieces.length) ∧
      (∀ t : TPD, TPDValid t (evalDAG dag (iterGate k k)) → 2 ^ k ≤ t.dom.leaves)) ∧
    checkCombShiftWitness 3 8 25 95 = true ∧
    checkCombShiftWitnessRTPA 4 16 49 319 = true := by
  refine ⟨?_, witness_combShiftDAG_k3_all_flat_memoizers_defeated,
              witness_combShiftDAG_k4_all_flat_memoizers_defeated⟩
  intro k hk
  have h := theorem_cascUTLC_defeats_all_flat_memoizers k hk
  have hTS := h.2.2.2.2.2.1.2.2.2 Dyad.one (by decide)
  exact ⟨h.1, h.2.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1.1, hTS.2.2.2.1,
         h.2.2.2.2.1.2.2.2.2, fun p hp => (h.2.2.2.2.2.2.2.2.1 p hp).1, h.2.2.2.2.2.2.2.2.2.2.2⟩

end S8S10.PointEvalVsPieceTableCascUTLC
