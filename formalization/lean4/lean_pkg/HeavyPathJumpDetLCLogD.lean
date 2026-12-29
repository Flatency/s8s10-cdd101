/-
  Sprint 68 — Track 68C1 (`s8s10-cdd101`):
  Heavy-Path Binary-Lifting `JumpDetLC`:
  Breaking 67C3's `H_pow = Omega(log M)` Barrier to `O(log |D|)` / `O(log^2 |D|)` Hops
  on Boundary & Thompson-`F` Queries of Aperiodic DAGs (`Fibonacci` & `Thue-Morse`).

  Standalone `Init`-only Lean 4.24.0 formalization establishing:
    1. Constructive Left-Spine, Right-Spine, and Trailing-Ones Binary Lifting on ANY
       acyclic binary string DAG `d : StringDAG Bool` of size `|D|` and arbitrary height
       `H <= |D|`, proving exact soundness and `O(log |D|)` pointer-hop bounds for
       `leftmostBit`, `rightmostBit`, `compareToOne`, `stripTrailingOnes`, `popFront 1`,
       and `O(k * log |D|)` for `popFront k` (`leftSpineSplit`) — independent of `H` and
       expanded length `M`:
         - `theorem_leftSpine_and_popFront_ologD_on_any_DAG`
    2. Full Heavy-Path Binary Lifting (`HeavyJumpDAG`) for `heavyCharAt` and `heavySplit`:
         - Universal `O((lightSwitches + 1) * log |D|)` hop bound with `2^lightSwitches <= M`
           (`O(log M * log |D|)` on arbitrary interior queries);
         - Left-Heavy Boundary Tightening (`IsLeftHeavyDAG d`): `lightSwitches = 0` at `idx = 0`
           (`O(log |D|)` hops) and `lightSwitches <= natLog2 idx + 1` for `idx >= 1`
           (`O(log(idx + 2) * log |D|)` hops, yielding `O(log^2 |D|)` for `idx <= poly(|D|)`
           and `O(log |D|)` for `idx = O(1)`);
         - Exponential separation over 67C3's `H_pow = Theta(|D|)` barrier on both `fibDAG k`
           and `tmDAG k` (`k = 1000 -> <= 12` hops vs `1000` plain height hops!):
         - `theorem_heavyPath_binaryLifting_randomAccess_ologM_and_fib_ologD`
    3. Honest Interior Tightness on `ThueMorse(k)`:
         - Exact identity `lightSwitches(tmDAG k, 2*k, idx) = natPopcount idx` for every
           `idx < 2^k`, proving `0` switches at `idx = 0`, `1` switch at `idx = 2^r`, and
           `k / 2 = Theta(log M)` switches at interior alternating index `altBits (k / 2)`:
         - `theorem_tmDAG_lightSwitches_eq_popcount`
    4. Exact bottom-up `O(|D| log |D|)` memoized `JumpTables` bridge theorem (`buildJumpTables_sound`)
       and zero-dependency kernel witnesses certifying `Fibonacci(100)` (`> 10^20` bits) and
       `ThueMorse(60)` (`> 10^18` bits) left-spine queries and `popFront 20` in `<= 12` jump hops.
-/

namespace S8S10
namespace HeavyPathJumpDetLCLogD

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE ARITHMETIC, INTEGER LOGARITHMS, POPCOUNT & FIBONACCI
-- ============================================================================

/-- Floor base-2 logarithm on `Nat` (`natLog2 0 = 0`, `natLog2 1 = 0`, `natLog2 (2^k) = k`). -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n < 2 then 0
      else natLog2Aux fuel (n / 2) + 1

def natLog2 (n : Nat) : Nat := natLog2Aux n n

theorem pow2_pos : ∀ k : Nat, 1 ≤ 2 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      have ih := pow2_pos k
      have : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
      omega

theorem pow2_mono {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
      have : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
      omega

theorem pow2_strict_mono {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n := by
  have hm1 : m + 1 ≤ n := h
  have hp : 1 ≤ 2 ^ m := pow2_pos m
  have h1 : 2 ^ m < 2 ^ (m + 1) := by
    have : 2 ^ (m + 1) = 2 ^ m * 2 := rfl
    omega
  exact Nat.lt_of_lt_of_le h1 (pow2_mono hm1)

theorem pow2_le_cancel {m n : Nat} (h : 2 ^ m ≤ 2 ^ n) : m ≤ n := by
  match Nat.lt_or_ge n m with
  | Or.inl hgt =>
      have hlt := pow2_strict_mono hgt
      exact False.elim (Nat.not_le_of_gt hlt h)
  | Or.inr hle => exact hle

theorem natLog2Aux_indep : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 →
    natLog2Aux f1 n = natLog2Aux f2 n
  | 0, f2, n, h1, _ => by
      have hn : n = 0 := by omega
      subst hn
      cases f2 <;> simp [natLog2Aux]
  | f1 + 1, 0, n, _, h2 => by
      have hn : n = 0 := by omega
      subst hn
      simp [natLog2Aux]
  | f1 + 1, f2 + 1, n, h1, h2 => by
      simp only [natLog2Aux]
      split
      · rfl
      · have hdiv1 : n / 2 ≤ f1 := by omega
        have hdiv2 : n / 2 ≤ f2 := by omega
        rw [natLog2Aux_indep f1 f2 (n / 2) hdiv1 hdiv2]

theorem natLog2_zero : natLog2 0 = 0 := rfl
theorem natLog2_one : natLog2 1 = 0 := rfl

theorem natLog2_unfold {n : Nat} (h : 2 ≤ n) : natLog2 n = natLog2 (n / 2) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
      unfold natLog2
      simp only [natLog2Aux]
      have hnot : ¬ (m + 1 < 2) := by omega
      simp only [hnot, ↓reduceIte]
      have hle : (m + 1) / 2 ≤ m := by omega
      rw [natLog2Aux_indep m ((m + 1) / 2) ((m + 1) / 2) hle (Nat.le_refl _)]

theorem natLog2_spec_aux : ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n →
    2 ^ natLog2 n ≤ n ∧ n < 2 ^ (natLog2 n + 1)
  | 0, n, hf, hpos => False.elim (by omega)
  | fuel + 1, n, hf, hpos => by
      match Nat.lt_or_ge n 2 with
      | Or.inl hlt =>
          have hn : n = 1 := by omega
          subst hn
          simp [natLog2_one]
      | Or.inr hge =>
          rw [natLog2_unfold hge]
          have hdiv_le : n / 2 ≤ fuel := by omega
          have hdiv_pos : 1 ≤ n / 2 := by omega
          have ih := natLog2_spec_aux fuel (n / 2) hdiv_le hdiv_pos
          have h1 : 2 ^ (natLog2 (n / 2) + 1) = 2 ^ natLog2 (n / 2) * 2 := rfl
          have h2 : 2 ^ (natLog2 (n / 2) + 1 + 1) = 2 ^ (natLog2 (n / 2) + 1) * 2 := rfl
          exact ⟨by omega, by omega⟩

theorem natLog2_spec {n : Nat} (hpos : 1 ≤ n) :
    2 ^ natLog2 n ≤ n ∧ n < 2 ^ (natLog2 n + 1) :=
  natLog2_spec_aux n n (Nat.le_refl n) hpos

theorem lt_pow2_natLog2_succ (n : Nat) : n < 2 ^ (natLog2 n + 1) := by
  cases n with
  | zero => decide
  | succ m => exact (natLog2_spec (by omega)).2

theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b := by
  cases a with
  | zero => simp [natLog2_zero]
  | succ m =>
      have hb : 1 ≤ b := by omega
      have ha_sp := (natLog2_spec (by omega : 1 ≤ m + 1)).1
      have hb_sp := (natLog2_spec hb).2
      have hlt : 2 ^ natLog2 (m + 1) < 2 ^ (natLog2 b + 1) :=
        Nat.lt_of_le_of_lt (Nat.le_trans ha_sp h) hb_sp
      match Nat.lt_or_ge (natLog2 b) (natLog2 (m + 1)) with
      | Or.inl hbad =>
          have hge := pow2_mono (show natLog2 b + 1 ≤ natLog2 (m + 1) by omega)
          exact False.elim (Nat.not_le_of_gt hlt hge)
      | Or.inr hok => exact hok

theorem natLog2_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) : natLog2 n ≤ k := by
  cases n with
  | zero => simp [natLog2_zero]
  | succ m =>
      have hsp := (natLog2_spec (by omega : 1 ≤ m + 1)).1
      have hlt : 2 ^ natLog2 (m + 1) < 2 ^ k := Nat.lt_of_le_of_lt hsp h
      exact pow2_le_cancel (Nat.le_of_lt hlt)

theorem le_natLog2_of_pow2_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ natLog2 n := by
  have hpos : 1 ≤ n := Nat.le_trans (pow2_pos k) h
  have hlt : 2 ^ k < 2 ^ (natLog2 n + 1) := Nat.lt_of_le_of_lt h (natLog2_spec hpos).2
  match Nat.lt_or_ge (natLog2 n) k with
  | Or.inl hbad =>
      have hge := pow2_mono (show natLog2 n + 1 ≤ k by omega)
      exact False.elim (Nat.not_le_of_gt hlt hge)
  | Or.inr hok => exact hok

theorem natLog2_pow2 (k : Nat) : natLog2 (2 ^ k) = k := by
  have h1 : k ≤ natLog2 (2 ^ k) := le_natLog2_of_pow2_le (Nat.le_refl _)
  have h2 : natLog2 (2 ^ k) ≤ k := by
    have hsp := (natLog2_spec (pow2_pos k)).1
    exact pow2_le_cancel hsp
  omega

/-- Binary Hamming weight (popcount) on `Nat`, structurally recursive via fuel. -/
def natPopcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 0 then 0
      else (n % 2) + natPopcountAux fuel (n / 2)

def natPopcount (n : Nat) : Nat := natPopcountAux n n

theorem natPopcountAux_indep : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 →
    natPopcountAux f1 n = natPopcountAux f2 n
  | 0, f2, n, h1, _ => by
      have hn : n = 0 := by omega
      subst hn
      cases f2 <;> simp [natPopcountAux]
  | f1 + 1, 0, n, _, h2 => by
      have hn : n = 0 := by omega
      subst hn
      simp [natPopcountAux]
  | f1 + 1, f2 + 1, n, h1, h2 => by
      simp only [natPopcountAux]
      split
      · rfl
      · have hdiv1 : n / 2 ≤ f1 := by omega
        have hdiv2 : n / 2 ≤ f2 := by omega
        rw [natPopcountAux_indep f1 f2 (n / 2) hdiv1 hdiv2]

theorem natPopcount_zero : natPopcount 0 = 0 := rfl

theorem natPopcount_unfold {n : Nat} (h : 0 < n) :
    natPopcount n = (n % 2) + natPopcount (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
      unfold natPopcount
      simp only [natPopcountAux]
      have hne : ¬ (m + 1 = 0) := by omega
      simp only [hne, ↓reduceIte]
      have hle : (m + 1) / 2 ≤ m := by omega
      rw [natPopcountAux_indep m ((m + 1) / 2) ((m + 1) / 2) hle (Nat.le_refl _)]

theorem natPopcount_two_mul (n : Nat) : natPopcount (2 * n) = natPopcount n := by
  cases n with
  | zero => rfl
  | succ m =>
      rw [natPopcount_unfold (by omega)]
      have hmod : (2 * (m + 1)) % 2 = 0 := by omega
      have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
      rw [hmod, hdiv, Nat.zero_add]

theorem natPopcount_two_mul_add_one (n : Nat) :
    natPopcount (2 * n + 1) = natPopcount n + 1 := by
  rw [natPopcount_unfold (by omega)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, Nat.add_comm]

theorem natPopcount_pow2 (k : Nat) : natPopcount (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
      have h : 2 ^ (m + 1) = 2 * 2 ^ m := by
        show 2 ^ m * 2 = 2 * 2 ^ m
        exact Nat.mul_comm _ _
      rw [h, natPopcount_two_mul, ih]

theorem natPopcount_add_pow2 {b r : Nat} (hr : r < 2 ^ b) :
    natPopcount (2 ^ b + r) = 1 + natPopcount r := by
  induction b generalizing r with
  | zero =>
      have hr0 : r = 0 := by
        have : 2 ^ 0 = 1 := rfl
        omega
      subst hr0
      decide
  | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
        show 2 ^ m * 2 = 2 * 2 ^ m
        exact Nat.mul_comm _ _
      rw [hp] at hr ⊢
      have hpos : 0 < 2 * 2 ^ m + r := by
        have := pow2_pos m
        omega
      rw [natPopcount_unfold hpos]
      have hmod : (2 * 2 ^ m + r) % 2 = r % 2 := by omega
      have hdiv : (2 * 2 ^ m + r) / 2 = 2 ^ m + r / 2 := by omega
      rw [hmod, hdiv]
      have hr2 : r / 2 < 2 ^ m := by omega
      rw [ih hr2]
      cases r with
      | zero =>
          simp [natPopcount_zero]
      | succ r' =>
          rw [natPopcount_unfold (by omega : 0 < r' + 1)]
          omega

theorem natPopcount_sub_msb {n : Nat} (hpos : 1 ≤ n) :
    natPopcount n = 1 + natPopcount (n - 2 ^ natLog2 n) := by
  have hsp := natLog2_spec hpos
  have hr : n - 2 ^ natLog2 n < 2 ^ natLog2 n := by
    have : 2 ^ (natLog2 n + 1) = 2 ^ natLog2 n * 2 := rfl
    omega
  have heq : 2 ^ natLog2 n + (n - 2 ^ natLog2 n) = n := by omega
  have h := natPopcount_add_pow2 hr
  rw [heq] at h
  exact h

theorem natPopcount_le_natLog2_succ_aux : ∀ (fuel n : Nat), n ≤ fuel →
    natPopcount n ≤ natLog2 n + 1
  | 0, n, hf => by
      have hn : n = 0 := by omega
      subst hn
      decide
  | fuel + 1, n, hf => by
      match Nat.lt_or_ge n 2 with
      | Or.inl hlt =>
          cases n with
          | zero => decide
          | succ m =>
              have hm : m = 0 := by omega
              subst hm
              decide
      | Or.inr hge =>
          rw [natPopcount_unfold (by omega), natLog2_unfold hge]
          have ih := natPopcount_le_natLog2_succ_aux fuel (n / 2) (by omega)
          omega

theorem natPopcount_le_natLog2_succ (n : Nat) : natPopcount n ≤ natLog2 n + 1 :=
  natPopcount_le_natLog2_succ_aux n n (Nat.le_refl n)

theorem natPopcount_pow2_sub_one (k : Nat) : natPopcount (2 ^ k - 1) = k := by
  induction k with
  | zero => decide
  | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := pow2_pos m
      have heq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
        have : 2 ^ (m + 1) = 2 ^ m * 2 := rfl
        omega
      rw [heq, natPopcount_two_mul_add_one, ih]

/-- Alternating binary index `altBits m = sum_{j=0}^{m-1} 4^j` (`(010101...)_2`). -/
def altBits : Nat → Nat
  | 0 => 0
  | m + 1 => 4 * altBits m + 1

theorem altBits_lt_pow2 (m : Nat) : altBits m < 2 ^ (2 * m) := by
  induction m with
  | zero => decide
  | succ k ih =>
      simp only [altBits]
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h1]
        show 2 ^ (2 * k) * 2 * 2 = 4 * 2 ^ (2 * k)
        omega
      omega

theorem altBits_popcount (m : Nat) : natPopcount (altBits m) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [altBits]
      have heq : 4 * altBits k + 1 = 2 * (2 * altBits k) + 1 := by omega
      rw [heq, natPopcount_two_mul_add_one, natPopcount_two_mul, ih]

/-- Standard Fibonacci lengths: `fibNat 0 = 1`, `fibNat 1 = 1`, `fibNat (n+2) = fibNat (n+1) + fibNat n`. -/
def fibNat : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

theorem fibNat_pos : ∀ n : Nat, 1 ≤ fibNat n
  | 0 => Nat.le_refl 1
  | 1 => Nat.le_refl 1
  | n + 2 => by
      have h1 := fibNat_pos (n + 1)
      have h2 := fibNat_pos n
      simp only [fibNat]
      omega

theorem fibNat_mono_step : ∀ n : Nat, fibNat n ≤ fibNat (n + 1)
  | 0 => Nat.le_refl 1
  | n + 1 => by
      simp only [fibNat]
      have := fibNat_pos n
      omega

theorem fibNat_ge_pow2_half : ∀ n : Nat, 2 ^ (n / 2) ≤ fibNat n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      have ih1 := fibNat_ge_pow2_half n
      have hmono := fibNat_mono_step n
      simp only [fibNat]
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [hdiv]
      have hpow : 2 ^ (n / 2 + 1) = 2 ^ (n / 2) + 2 ^ (n / 2) := by
        show 2 ^ (n / 2) * 2 = 2 ^ (n / 2) + 2 ^ (n / 2)
        omega
      omega

theorem pow2_gt_square_linear (m : Nat) : 4 * m + 4 < 2 ^ (m + 3) := by
  induction m with
  | zero => decide
  | succ k ih =>
      have h : 2 ^ (k + 1 + 3) = 2 ^ (k + 3) * 2 := rfl
      have hp : 8 ≤ 2 ^ (k + 3) := by
        have : 2 ^ 3 ≤ 2 ^ (k + 3) := pow2_mono (by omega)
        exact this
      omega

theorem const_mul_log_lt_pow2 (C : Nat) : C * (2 * C + 8) < 2 ^ (2 * C + 5) := by
  induction C with
  | zero => decide
  | succ k ih =>
      have hstep : 2 ^ (2 * (k + 1) + 5) = 4 * 2 ^ (2 * k + 5) := by
        have h1 : 2 * (k + 1) + 5 = (2 * k + 5) + 2 := by omega
        rw [h1]
        show 2 ^ (2 * k + 5) * 2 * 2 = 4 * 2 ^ (2 * k + 5)
        omega
      have hlin : (k + 1) * (2 * (k + 1) + 8) = k * (2 * k + 8) + (4 * k + 10) := by
        have h0 : 2 * (k + 1) + 8 = 2 * k + 10 := by omega
        have h1 : (k + 1) * (2 * k + 10) = k * (2 * k + 10) + (2 * k + 10) := Nat.succ_mul _ _
        have h2 : k * (2 * k + 10) = k * (2 * k + 8) + k * 2 := Nat.mul_add k (2 * k + 8) 2
        rw [h0, h1, h2]
        omega
      have hdom : 4 * k + 10 < 2 ^ (2 * k + 5) := by
        have h1 := pow2_gt_square_linear k
        have h2 : 2 ^ (k + 3) * 2 ≤ 2 ^ (2 * k + 5) := by
          have : 2 ^ (k + 4) ≤ 2 ^ (2 * k + 5) := pow2_mono (by omega)
          exact this
        have h3 : 8 ≤ 2 ^ (k + 3) := by
          have : 2 ^ 3 ≤ 2 ^ (k + 3) := pow2_mono (by omega)
          exact this
        omega
      omega

-- ============================================================================
-- SECTION 2: WELL-FORMED TOPOLOGICAL `StringDAG`, `RopeTree` & EXACT SEMANTICS
-- ============================================================================

/-- Binary straight-line DAG gate (`sym a` leaf or `cat l r` internal node). -/
inductive DAGGate (α : Type) where
  | sym (a : α) : DAGGate α
  | cat (l r : Nat) : DAGGate α
  deriving Repr, DecidableEq

/-- A topological binary string DAG is a list of gates indexed `0, 1, ..., |D|-1`. -/
abbrev StringDAG (α : Type) := List (DAGGate α)

/-- Topological acyclicity of gate `u`: every `cat l r` strictly points backwards (`l < u ∧ r < u`). -/
def WFGate {α : Type} (u : Nat) : DAGGate α → Prop
  | .sym _ => True
  | .cat l r => l < u ∧ r < u

/-- A `StringDAG` is well-formed when every gate `u < d.length` satisfies `WFGate u`. -/
def WFDAG {α : Type} (d : StringDAG α) : Prop :=
  ∀ (u : Nat) (g : DAGGate α), d[u]? = some g → WFGate u g

/-- Repeat a single symbol `n` times. -/
def repeatSym {α : Type} (a : α) : Nat → List α
  | 0 => []
  | n + 1 => a :: repeatSym a n

theorem repeatSym_length {α : Type} (a : α) : ∀ n : Nat, (repeatSym a n).length = n
  | 0 => rfl
  | n + 1 => by simp [repeatSym, repeatSym_length a n]

theorem repeatSym_append {α : Type} (a : α) : ∀ m n : Nat,
    repeatSym a m ++ repeatSym a n = repeatSym a (m + n)
  | 0, n => by simp [repeatSym]
  | m + 1, n => by
      simp only [repeatSym, List.cons_append, Nat.succ_add]
      rw [repeatSym_append a m n]

/-- Structural fuel-bounded semantics of a `StringDAG` (fuel = `u` suffices for all `WFDAG`s). -/
def dagEvalAux {α : Type} (d : StringDAG α) (defSym : α) : Nat → Nat → List α
  | 0, u =>
      match d[u]? with
      | some (.sym a) => [a]
      | _ => [defSym]
  | fuel + 1, u =>
      match d[u]? with
      | some (.sym a) => [a]
      | some (.cat l r) => dagEvalAux d defSym fuel l ++ dagEvalAux d defSym fuel r
      | none => [defSym]

def dagEval {α : Type} (d : StringDAG α) (defSym : α) (u : Nat) : List α :=
  dagEvalAux d defSym u u

def dagLenAux {α : Type} (d : StringDAG α) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, u =>
      match d[u]? with
      | some (.cat l r) => dagLenAux d fuel l + dagLenAux d fuel r
      | _ => 1

def dagLen {α : Type} (d : StringDAG α) (u : Nat) : Nat :=
  dagLenAux d u u

def dagHeightAux {α : Type} (d : StringDAG α) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, u =>
      match d[u]? with
      | some (.cat l r) => max (dagHeightAux d fuel l) (dagHeightAux d fuel r) + 1
      | _ => 0

def dagHeight {α : Type} (d : StringDAG α) (u : Nat) : Nat :=
  dagHeightAux d u u

def dagAllOnesAux (d : StringDAG Bool) : Nat → Nat → Bool
  | 0, u =>
      match d[u]? with
      | some (.sym b) => b
      | _ => false
  | fuel + 1, u =>
      match d[u]? with
      | some (.sym b) => b
      | some (.cat l r) => dagAllOnesAux d fuel l && dagAllOnesAux d fuel r
      | none => false

def dagAllOnes (d : StringDAG Bool) (u : Nat) : Bool :=
  dagAllOnesAux d u u

def dagAllZerosAux (d : StringDAG Bool) : Nat → Nat → Bool
  | 0, u =>
      match d[u]? with
      | some (.sym b) => !b
      | _ => true
  | fuel + 1, u =>
      match d[u]? with
      | some (.sym b) => !b
      | some (.cat l r) => dagAllZerosAux d fuel l && dagAllZerosAux d fuel r
      | none => true

def dagAllZeros (d : StringDAG Bool) (u : Nat) : Bool :=
  dagAllZerosAux d u u

theorem dagEvalAux_indep {α : Type} {d : StringDAG α} (hwf : WFDAG d) (defSym : α) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 →
      dagEvalAux d defSym f1 u = dagEvalAux d defSym f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [dagEvalAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym a => rfl
              | cat l r =>
                  have hlt := hwf 0 (.cat l r) hg
                  simp only [WFGate] at hlt
                  exact False.elim (Nat.not_lt_zero l hlt.1)
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [dagEvalAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              have hlt := hwf 0 (.cat l r) hg
              simp only [WFGate] at hlt
              exact False.elim (Nat.not_lt_zero l hlt.1)
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [dagEvalAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              rw [dagEvalAux_indep hwf defSym f1 f2 l (by omega) (by omega),
                  dagEvalAux_indep hwf defSym f1 f2 r (by omega) (by omega)]

theorem dagLenAux_indep {α : Type} {d : StringDAG α} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 →
      dagLenAux d f1 u = dagLenAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [dagLenAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym a => rfl
              | cat l r =>
                  have hlt := hwf 0 (.cat l r) hg
                  simp only [WFGate] at hlt
                  omega
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [dagLenAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              have hlt := hwf 0 (.cat l r) hg
              simp only [WFGate] at hlt
              omega
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [dagLenAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              rw [dagLenAux_indep hwf f1 f2 l (by omega) (by omega),
                  dagLenAux_indep hwf f1 f2 r (by omega) (by omega)]

theorem dagHeightAux_indep {α : Type} {d : StringDAG α} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 →
      dagHeightAux d f1 u = dagHeightAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [dagHeightAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym a => rfl
              | cat l r =>
                  have hlt := hwf 0 (.cat l r) hg
                  simp only [WFGate] at hlt
                  omega
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [dagHeightAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              have hlt := hwf 0 (.cat l r) hg
              simp only [WFGate] at hlt
              omega
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [dagHeightAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              rw [dagHeightAux_indep hwf f1 f2 l (by omega) (by omega),
                  dagHeightAux_indep hwf f1 f2 r (by omega) (by omega)]

theorem dagAllOnesAux_indep {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 →
      dagAllOnesAux d f1 u = dagAllOnesAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [dagAllOnesAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym b => rfl
              | cat l r =>
                  have hlt := hwf 0 (.cat l r) hg
                  simp only [WFGate] at hlt
                  omega
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [dagAllOnesAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym b => rfl
          | cat l r =>
              have hlt := hwf 0 (.cat l r) hg
              simp only [WFGate] at hlt
              omega
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [dagAllOnesAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym b => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              rw [dagAllOnesAux_indep hwf f1 f2 l (by omega) (by omega),
                  dagAllOnesAux_indep hwf f1 f2 r (by omega) (by omega)]

theorem dagAllZerosAux_indep {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 →
      dagAllZerosAux d f1 u = dagAllZerosAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [dagAllZerosAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym b => rfl
              | cat l r =>
                  have hlt := hwf 0 (.cat l r) hg
                  simp only [WFGate] at hlt
                  omega
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [dagAllZerosAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym b => rfl
          | cat l r =>
              have hlt := hwf 0 (.cat l r) hg
              simp only [WFGate] at hlt
              omega
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [dagAllZerosAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym b => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              rw [dagAllZerosAux_indep hwf f1 f2 l (by omega) (by omega),
                  dagAllZerosAux_indep hwf f1 f2 r (by omega) (by omega)]

-- Exact unfolding equations for `WFDAG`:
theorem dagEval_sym {α : Type} {d : StringDAG α} (defSym : α) {u : Nat} {a : α}
    (hg : d[u]? = some (.sym a)) : dagEval d defSym u = [a] := by
  cases u with
  | zero => simp [dagEval, dagEvalAux, hg]
  | succ m => simp [dagEval, dagEvalAux, hg]

theorem dagEval_cat {α : Type} {d : StringDAG α} (hwf : WFDAG d) (defSym : α) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    dagEval d defSym u = dagEval d defSym l ++ dagEval d defSym r := by
  have hlt := hwf u (.cat l r) hg
  simp only [WFGate] at hlt
  cases u with
  | zero => exact False.elim (Nat.not_lt_zero l hlt.1)
  | succ m =>
      unfold dagEval
      simp only [dagEvalAux, hg]
      rw [dagEvalAux_indep hwf defSym m l l (by omega) (Nat.le_refl _),
          dagEvalAux_indep hwf defSym m r r (by omega) (Nat.le_refl _)]

theorem dagLen_sym {α : Type} {d : StringDAG α} {u : Nat} {a : α}
    (hg : d[u]? = some (.sym a)) : dagLen d u = 1 := by
  cases u with
  | zero => simp [dagLen, dagLenAux]
  | succ m => simp [dagLen, dagLenAux, hg]

theorem dagLen_cat {α : Type} {d : StringDAG α} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) : dagLen d u = dagLen d l + dagLen d r := by
  have hlt := hwf u (.cat l r) hg
  simp only [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold dagLen
      simp only [dagLenAux, hg]
      rw [dagLenAux_indep hwf m l l (by omega) (Nat.le_refl _),
          dagLenAux_indep hwf m r r (by omega) (Nat.le_refl _)]

theorem dagHeight_sym {α : Type} {d : StringDAG α} {u : Nat} {a : α}
    (hg : d[u]? = some (.sym a)) : dagHeight d u = 0 := by
  cases u with
  | zero => simp [dagHeight, dagHeightAux]
  | succ m => simp [dagHeight, dagHeightAux, hg]

theorem dagHeight_cat {α : Type} {d : StringDAG α} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    dagHeight d u = max (dagHeight d l) (dagHeight d r) + 1 := by
  have hlt := hwf u (.cat l r) hg
  simp only [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold dagHeight
      simp only [dagHeightAux, hg]
      rw [dagHeightAux_indep hwf m l l (by omega) (Nat.le_refl _),
          dagHeightAux_indep hwf m r r (by omega) (Nat.le_refl _)]

theorem dagAllOnes_sym {d : StringDAG Bool} {u : Nat} {b : Bool}
    (hg : d[u]? = some (.sym b)) : dagAllOnes d u = b := by
  cases u with
  | zero => simp [dagAllOnes, dagAllOnesAux, hg]
  | succ m => simp [dagAllOnes, dagAllOnesAux, hg]

theorem dagAllOnes_cat {d : StringDAG Bool} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    dagAllOnes d u = (dagAllOnes d l && dagAllOnes d r) := by
  have hlt := hwf u (.cat l r) hg
  simp only [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold dagAllOnes
      simp only [dagAllOnesAux, hg]
      rw [dagAllOnesAux_indep hwf m l l (by omega) (Nat.le_refl _),
          dagAllOnesAux_indep hwf m r r (by omega) (Nat.le_refl _)]

theorem dagAllZeros_sym {d : StringDAG Bool} {u : Nat} {b : Bool}
    (hg : d[u]? = some (.sym b)) : dagAllZeros d u = !b := by
  cases u with
  | zero => simp [dagAllZeros, dagAllZerosAux, hg]
  | succ m => simp [dagAllZeros, dagAllZerosAux, hg]

theorem dagAllZeros_cat {d : StringDAG Bool} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    dagAllZeros d u = (dagAllZeros d l && dagAllZeros d r) := by
  have hlt := hwf u (.cat l r) hg
  simp only [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold dagAllZeros
      simp only [dagAllZerosAux, hg]
      rw [dagAllZerosAux_indep hwf m l l (by omega) (Nat.le_refl _),
          dagAllZerosAux_indep hwf m r r (by omega) (Nat.le_refl _)]

-- Fundamental length, positivity, height, and allOnes/allZeros invariants:
theorem dagEvalAux_length {α : Type} (d : StringDAG α) (defSym : α) :
    ∀ (fuel u : Nat), (dagEvalAux d defSym fuel u).length = dagLenAux d fuel u
  | 0, u => by
      simp only [dagEvalAux, dagLenAux]
      cases d[u]? with
      | none => rfl
      | some g => cases g <;> rfl
  | fuel + 1, u => by
      simp only [dagEvalAux, dagLenAux]
      cases d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym a => rfl
          | cat l r =>
              simp [List.length_append, dagEvalAux_length d defSym fuel l,
                    dagEvalAux_length d defSym fuel r]

theorem dagEval_length {α : Type} (d : StringDAG α) (defSym : α) (u : Nat) :
    (dagEval d defSym u).length = dagLen d u :=
  dagEvalAux_length d defSym u u

theorem dagLenAux_pos {α : Type} (d : StringDAG α) :
    ∀ (fuel u : Nat), 1 ≤ dagLenAux d fuel u
  | 0, _ => Nat.le_refl 1
  | fuel + 1, u => by
      simp only [dagLenAux]
      cases d[u]? with
      | none => exact Nat.le_refl 1
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl 1
          | cat l r =>
              dsimp only
              have hl := dagLenAux_pos d fuel l
              have hr := dagLenAux_pos d fuel r
              omega

theorem dagLen_pos {α : Type} (d : StringDAG α) (u : Nat) : 1 ≤ dagLen d u :=
  dagLenAux_pos d u u

theorem dagHeightAux_le_fuel {α : Type} (d : StringDAG α) :
    ∀ (fuel u : Nat), dagHeightAux d fuel u ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, u => by
      simp only [dagHeightAux]
      cases d[u]? with
      | none => exact Nat.zero_le _
      | some g =>
          cases g with
          | sym _ => exact Nat.zero_le _
          | cat l r =>
              dsimp only
              have hl := dagHeightAux_le_fuel d fuel l
              have hr := dagHeightAux_le_fuel d fuel r
              omega

theorem dagHeight_le_id {α : Type} (d : StringDAG α) (u : Nat) : dagHeight d u ≤ u :=
  dagHeightAux_le_fuel d u u

theorem dagHeight_lt_size {α : Type} (d : StringDAG α) {u : Nat} (hu : u < d.length) :
    dagHeight d u < d.length :=
  Nat.lt_of_le_of_lt (dagHeight_le_id d u) hu

theorem dagHeight_eq_zero_iff_not_cat {α : Type} {d : StringDAG α} (hwf : WFDAG d) (u : Nat) :
    dagHeight d u = 0 ↔ ∀ l r, d[u]? ≠ some (.cat l r) := by
  constructor
  · intro hz l r hcat
    have h := dagHeight_cat hwf hcat
    omega
  · intro hnot
    cases u with
    | zero => rfl
    | succ m =>
        unfold dagHeight
        simp only [dagHeightAux]

theorem dagAllOnesAux_iff (d : StringDAG Bool) :
    ∀ (fuel u : Nat), dagAllOnesAux d fuel u = true ↔
      dagEvalAux d false fuel u = repeatSym true (dagLenAux d fuel u)
  | 0, u => by
      simp only [dagAllOnesAux, dagEvalAux, dagLenAux, repeatSym]
      cases d[u]? with
      | none => simp
      | some g =>
          cases g with
          | sym b => cases b <;> simp
          | cat _ _ => simp
  | fuel + 1, u => by
      simp only [dagAllOnesAux, dagEvalAux, dagLenAux]
      cases d[u]? with
      | none => simp [repeatSym]
      | some g =>
          cases g with
          | sym b => cases b <;> simp [repeatSym]
          | cat l r =>
              dsimp only
              have ihl := dagAllOnesAux_iff d fuel l
              have ihr := dagAllOnesAux_iff d fuel r
              rw [← repeatSym_append true (dagLenAux d fuel l) (dagLenAux d fuel r)]
              constructor
              · intro h
                simp only [Bool.and_eq_true] at h
                rw [ihl.mp h.1, ihr.mp h.2]
              · intro heq
                have hlen_l : (dagEvalAux d false fuel l).length = (repeatSym true (dagLenAux d fuel l)).length := by
                  rw [dagEvalAux_length, repeatSym_length]
                have hsplit := List.append_inj heq hlen_l
                simp only [Bool.and_eq_true]
                exact ⟨ihl.mpr hsplit.1, ihr.mpr hsplit.2⟩

theorem dagAllOnes_iff (d : StringDAG Bool) (u : Nat) :
    dagAllOnes d u = true ↔ dagEval d false u = repeatSym true (dagLen d u) :=
  dagAllOnesAux_iff d u u

theorem dagAllZerosAux_iff (d : StringDAG Bool) :
    ∀ (fuel u : Nat), dagAllZerosAux d fuel u = true ↔
      dagEvalAux d false fuel u = repeatSym false (dagLenAux d fuel u)
  | 0, u => by
      simp only [dagAllZerosAux, dagEvalAux, dagLenAux, repeatSym]
      cases d[u]? with
      | none => simp
      | some g =>
          cases g with
          | sym b => cases b <;> simp
          | cat _ _ => simp
  | fuel + 1, u => by
      simp only [dagAllZerosAux, dagEvalAux, dagLenAux]
      cases d[u]? with
      | none => simp [repeatSym]
      | some g =>
          cases g with
          | sym b => cases b <;> simp [repeatSym]
          | cat l r =>
              dsimp only
              have ihl := dagAllZerosAux_iff d fuel l
              have ihr := dagAllZerosAux_iff d fuel r
              rw [← repeatSym_append false (dagLenAux d fuel l) (dagLenAux d fuel r)]
              constructor
              · intro h
                simp only [Bool.and_eq_true] at h
                rw [ihl.mp h.1, ihr.mp h.2]
              · intro heq
                have hlen_l : (dagEvalAux d false fuel l).length = (repeatSym false (dagLenAux d fuel l)).length := by
                  rw [dagEvalAux_length, repeatSym_length]
                have hsplit := List.append_inj heq hlen_l
                simp only [Bool.and_eq_true]
                exact ⟨ihl.mpr hsplit.1, ihr.mpr hsplit.2⟩

theorem dagAllZeros_iff (d : StringDAG Bool) (u : Nat) :
    dagAllZeros d u = true ↔ dagEval d false u = repeatSym false (dagLen d u) :=
  dagAllZerosAux_iff d u u

/-- Compressed rope referencing DAG gates directly (output of `split` and `stripTrailingOnes`). -/
inductive RopeTree where
  | empty : RopeTree
  | gate (u : Nat) : RopeTree
  | cat (l r : RopeTree) : RopeTree
  deriving Repr, DecidableEq

def ropeCat (a b : RopeTree) : RopeTree :=
  match a, b with
  | .empty, y => y
  | x, .empty => x
  | x, y => .cat x y

def evalRope {α : Type} (d : StringDAG α) (defSym : α) : RopeTree → List α
  | .empty => []
  | .gate u => dagEval d defSym u
  | .cat l r => evalRope d defSym l ++ evalRope d defSym r

theorem evalRope_ropeCat {α : Type} (d : StringDAG α) (defSym : α) (a b : RopeTree) :
    evalRope d defSym (ropeCat a b) = evalRope d defSym a ++ evalRope d defSym b := by
  cases a <;> cases b <;> simp [ropeCat, evalRope]

/-- Boolean predicate: every element of a `List Bool` equals `b`. -/
def listAllEq (b : Bool) : List Bool → Bool
  | [] => true
  | x :: xs => (x == b) && listAllEq b xs

theorem listAllEq_append (b : Bool) (xs ys : List Bool) :
    listAllEq b (xs ++ ys) = (listAllEq b xs && listAllEq b ys) := by
  induction xs with
  | nil => simp [listAllEq]
  | cons x tl ih =>
      simp only [List.cons_append, listAllEq, ih, Bool.and_assoc]

theorem listAllEq_repeatSym (b : Bool) : ∀ n : Nat, listAllEq b (repeatSym b n) = true
  | 0 => rfl
  | n + 1 => by simp [repeatSym, listAllEq, listAllEq_repeatSym b n]

theorem listAllEq_true_iff_repeatSym (b : Bool) : ∀ xs : List Bool,
    listAllEq b xs = true ↔ xs = repeatSym b xs.length
  | [] => by simp [listAllEq, repeatSym]
  | x :: xs => by
      simp only [listAllEq, Bool.and_eq_true, beq_iff_eq, List.length_cons, repeatSym,
                 List.cons.injEq]
      constructor
      · intro ⟨hx, htl⟩
        exact ⟨hx, (listAllEq_true_iff_repeatSym b xs).mp htl⟩
      · intro ⟨hx, htl⟩
        exact ⟨hx, (listAllEq_true_iff_repeatSym b xs).mpr htl⟩

/-- Exact Thompson-`F` specification of `compareToOne` on a non-empty dyadic bitstring:
    compares `0.b_0 b_1 ...` against `1/2 = 0.1000...`:
      - `b_0 = false` -> `.lt`
      - `b_0 = true` and tail is all `false` -> `.eq`
      - `b_0 = true` and tail has some `true` -> `.gt`. -/
def specCompareToOne : List Bool → Ordering
  | [] => .lt
  | false :: _ => .lt
  | true :: tl => if listAllEq false tl then .eq else .gt

/-- Exact specification of trailing `true` (`1`) count on a `List Bool`. -/
def specTrailingOnes : List Bool → Nat
  | [] => 0
  | x :: xs =>
      if listAllEq true xs then
        if x then xs.length + 1 else xs.length
      else
        specTrailingOnes xs

theorem specTrailingOnes_repeatSym_true : ∀ n : Nat,
    specTrailingOnes (repeatSym true n) = n
  | 0 => rfl
  | n + 1 => by
      simp only [repeatSym, specTrailingOnes, listAllEq_repeatSym, ↓reduceIte, repeatSym_length]

theorem specTrailingOnes_of_last_false (pref : List Bool) (n : Nat) :
    specTrailingOnes ((pref ++ [false]) ++ repeatSym true n) = n := by
  induction pref with
  | nil =>
      simp only [List.nil_append, List.cons_append, specTrailingOnes,
                 listAllEq_repeatSym, ↓reduceIte, repeatSym_length]
      rfl
  | cons y ys ihy =>
      have hre : ((y :: ys) ++ [false]) ++ repeatSym true n = y :: ((ys ++ [false]) ++ repeatSym true n) := rfl
      rw [hre]
      simp only [specTrailingOnes]
      have hf : listAllEq true ((ys ++ [false]) ++ repeatSym true n) = false := by
        rw [listAllEq_append, listAllEq_append]
        simp [listAllEq]
      rw [hf]
      exact ihy

-- ============================================================================
-- SECTION 3: BINARY-LIFTING SPECS, `O(|D| log |D|)` PRECOMPUTED `JumpTables`,
--            AND EXACT BRIDGE THEOREM (`buildJumpTables_sound`)
-- ============================================================================

/-- Precomputed per-gate metadata (`O(1)` lookup in `JumpTables`). -/
structure DAGMeta where
  isCat : Bool
  symVal : Bool
  leftId : Nat
  rightId : Nat
  len : Nat
  height : Nat
  allOnes : Bool
  allZeros : Bool
  deriving Repr, DecidableEq

def defaultMeta : DAGMeta :=
  { isCat := false, symVal := false, leftId := 0, rightId := 0,
    len := 1, height := 0, allOnes := false, allZeros := true }

def specMeta (d : StringDAG Bool) (u : Nat) : DAGMeta :=
  match d[u]? with
  | some (.sym b) =>
      { isCat := false, symVal := b, leftId := 0, rightId := 0,
        len := 1, height := 0, allOnes := b, allZeros := !b }
  | some (.cat l r) =>
      { isCat := true, symVal := false, leftId := l, rightId := r,
        len := dagLen d u, height := dagHeight d u,
        allOnes := dagAllOnes d u, allZeros := dagAllZeros d u }
  | none => defaultMeta

/-- Left-spine `2^j`-step jump entry (`eval u = eval target ++ evalRope rightSuf`). -/
structure LeftJumpEntry where
  target : Nat
  rightSuf : RopeTree
  sufAllZeros : Bool
  steps : Nat
  deriving Repr, DecidableEq

def defaultLeftEntry : LeftJumpEntry :=
  { target := 0, rightSuf := .empty, sufAllZeros := true, steps := 0 }

def composeLeft (e1 e2 : LeftJumpEntry) : LeftJumpEntry :=
  { target := e2.target,
    rightSuf := ropeCat e2.rightSuf e1.rightSuf,
    sufAllZeros := e1.sufAllZeros && e2.sufAllZeros,
    steps := e1.steps + e2.steps }

/-- Right-spine `2^j`-step jump entry (`eval u = evalRope leftPref ++ eval target`). -/
structure RightJumpEntry where
  target : Nat
  leftPref : RopeTree
  steps : Nat
  deriving Repr, DecidableEq

def defaultRightEntry : RightJumpEntry :=
  { target := 0, leftPref := .empty, steps := 0 }

def composeRight (e1 e2 : RightJumpEntry) : RightJumpEntry :=
  { target := e2.target,
    leftPref := ropeCat e1.leftPref e2.leftPref,
    steps := e1.steps + e2.steps }

/-- Trailing-ones-aware `lastZero` `2^j`-step jump entry. -/
structure LastZeroJumpEntry where
  target : Nat
  prefRope : RopeTree
  droppedOnes : Nat
  steps : Nat
  deriving Repr, DecidableEq

def defaultLastZeroEntry : LastZeroJumpEntry :=
  { target := 0, prefRope := .empty, droppedOnes := 0, steps := 0 }

def composeLastZero (e1 e2 : LastZeroJumpEntry) : LastZeroJumpEntry :=
  { target := e2.target,
    prefRope := ropeCat e1.prefRope e2.prefRope,
    droppedOnes := e1.droppedOnes + e2.droppedOnes,
    steps := e1.steps + e2.steps }

/-- Heavy-path `2^j`-step jump entry (`eval u = pref ++ eval target ++ suff`, `|pref| = offset`). -/
structure HeavyJumpEntry where
  target : Nat
  offset : Nat
  prefRope : RopeTree
  suffRope : RopeTree
  steps : Nat
  deriving Repr, DecidableEq

def defaultHeavyEntry : HeavyJumpEntry :=
  { target := 0, offset := 0, prefRope := .empty, suffRope := .empty, steps := 0 }

def composeHeavy (e1 e2 : HeavyJumpEntry) : HeavyJumpEntry :=
  { target := e2.target,
    offset := e1.offset + e2.offset,
    prefRope := ropeCat e1.prefRope e2.prefRope,
    suffRope := ropeCat e2.suffRope e1.suffRope,
    steps := e1.steps + e2.steps }

-- Single-step (level 0) definitions from `DAGMeta`:
def leftStep0OfMeta (u : Nat) (m : DAGMeta) (mr : DAGMeta) : LeftJumpEntry :=
  if m.isCat then
    { target := m.leftId, rightSuf := .gate m.rightId, sufAllZeros := mr.allZeros, steps := 1 }
  else
    { target := u, rightSuf := .empty, sufAllZeros := true, steps := 0 }

def rightStep0OfMeta (u : Nat) (m : DAGMeta) : RightJumpEntry :=
  if m.isCat then
    { target := m.rightId, leftPref := .gate m.leftId, steps := 1 }
  else
    { target := u, leftPref := .empty, steps := 0 }

def lastZeroStep0OfMeta (u : Nat) (m : DAGMeta) (mr : DAGMeta) : LastZeroJumpEntry :=
  if m.isCat then
    if mr.allOnes then
      { target := m.leftId, prefRope := .empty, droppedOnes := mr.len, steps := 1 }
    else
      { target := m.rightId, prefRope := .gate m.leftId, droppedOnes := 0, steps := 1 }
  else
    { target := u, prefRope := .empty, droppedOnes := 0, steps := 0 }

def heavyStep0OfMeta (u : Nat) (m : DAGMeta) (ml mr : DAGMeta) : HeavyJumpEntry :=
  if m.isCat then
    if mr.len ≤ ml.len then
      { target := m.leftId, offset := 0, prefRope := .empty, suffRope := .gate m.rightId, steps := 1 }
    else
      { target := m.rightId, offset := ml.len, prefRope := .gate m.leftId, suffRope := .empty, steps := 1 }
  else
    { target := u, offset := 0, prefRope := .empty, suffRope := .empty, steps := 0 }

-- Specification binary-lifting recurrences by level `j : Nat`:
def leftJumpSpec (d : StringDAG Bool) (u : Nat) : Nat → LeftJumpEntry
  | 0 =>
      match d[u]? with
      | some (.cat l r) =>
          { target := l, rightSuf := .gate r, sufAllZeros := dagAllZeros d r, steps := 1 }
      | _ => { target := u, rightSuf := .empty, sufAllZeros := true, steps := 0 }
  | j + 1 =>
      let e1 := leftJumpSpec d u j
      let e2 := leftJumpSpec d e1.target j
      composeLeft e1 e2

def rightJumpSpec (d : StringDAG Bool) (u : Nat) : Nat → RightJumpEntry
  | 0 =>
      match d[u]? with
      | some (.cat l r) => { target := r, leftPref := .gate l, steps := 1 }
      | _ => { target := u, leftPref := .empty, steps := 0 }
  | j + 1 =>
      let e1 := rightJumpSpec d u j
      let e2 := rightJumpSpec d e1.target j
      composeRight e1 e2

def lastZeroJumpSpec (d : StringDAG Bool) (u : Nat) : Nat → LastZeroJumpEntry
  | 0 =>
      match d[u]? with
      | some (.cat l r) =>
          if dagAllOnes d r then
            { target := l, prefRope := .empty, droppedOnes := dagLen d r, steps := 1 }
          else
            { target := r, prefRope := .gate l, droppedOnes := 0, steps := 1 }
      | _ => { target := u, prefRope := .empty, droppedOnes := 0, steps := 0 }
  | j + 1 =>
      let e1 := lastZeroJumpSpec d u j
      let e2 := lastZeroJumpSpec d e1.target j
      composeLastZero e1 e2

def heavyJumpSpec (d : StringDAG Bool) (u : Nat) : Nat → HeavyJumpEntry
  | 0 =>
      match d[u]? with
      | some (.cat l r) =>
          if dagLen d r ≤ dagLen d l then
            { target := l, offset := 0, prefRope := .empty, suffRope := .gate r, steps := 1 }
          else
            { target := r, offset := dagLen d l, prefRope := .gate l, suffRope := .empty, steps := 1 }
      | _ => { target := u, offset := 0, prefRope := .empty, suffRope := .empty, steps := 0 }
  | j + 1 =>
      let e1 := heavyJumpSpec d u j
      let e2 := heavyJumpSpec d e1.target j
      composeHeavy e1 e2

/-- Unified oracle interface so ONE executable algorithm runs on BOTH `specOracle d`
    (universal proofs) AND `tableOracle (buildJumpTables d)` (`O(|D| log |D|)` fast kernel execution!). -/
structure JumpOracle where
  metaAt : Nat → DAGMeta
  leftAt : Nat → Nat → LeftJumpEntry
  rightAt : Nat → Nat → RightJumpEntry
  lastZeroAt : Nat → Nat → LastZeroJumpEntry
  heavyAt : Nat → Nat → HeavyJumpEntry

def specOracle (d : StringDAG Bool) : JumpOracle :=
  { metaAt := specMeta d,
    leftAt := leftJumpSpec d,
    rightAt := rightJumpSpec d,
    lastZeroAt := lastZeroJumpSpec d,
    heavyAt := heavyJumpSpec d }

theorem specOracle_metaAt (d : StringDAG Bool) : (specOracle d).metaAt = specMeta d := rfl
theorem specOracle_leftAt (d : StringDAG Bool) : (specOracle d).leftAt = leftJumpSpec d := rfl
theorem specOracle_rightAt (d : StringDAG Bool) : (specOracle d).rightAt = rightJumpSpec d := rfl
theorem specOracle_lastZeroAt (d : StringDAG Bool) : (specOracle d).lastZeroAt = lastZeroJumpSpec d := rfl
theorem specOracle_heavyAt (d : StringDAG Bool) : (specOracle d).heavyAt = heavyJumpSpec d := rfl

-- Precomputed bottom-up `O(|D| log |D|)` table builder:
def metaStep (acc : List DAGMeta) (g : DAGGate Bool) : DAGMeta :=
  match g with
  | .sym b =>
      { isCat := false, symVal := b, leftId := 0, rightId := 0,
        len := 1, height := 0, allOnes := b, allZeros := !b }
  | .cat l r =>
      let ml := acc.getD l defaultMeta
      let mr := acc.getD r defaultMeta
      { isCat := true, symVal := false, leftId := l, rightId := r,
        len := ml.len + mr.len,
        height := max ml.height mr.height + 1,
        allOnes := ml.allOnes && mr.allOnes,
        allZeros := ml.allZeros && mr.allZeros }

def buildMetaLoop : List (DAGGate Bool) → List DAGMeta → List DAGMeta
  | [], acc => acc
  | g :: gs, acc => buildMetaLoop gs (acc ++ [metaStep acc g])

def buildMetaTable (d : StringDAG Bool) : List DAGMeta :=
  buildMetaLoop d []

def buildLevels {E : Type} (step : List E → List E) : Nat → List E → List (List E)
  | 0, cur => [cur]
  | k + 1, cur => cur :: buildLevels step k (step cur)

def buildLevel0Left (metas : List DAGMeta) : List LeftJumpEntry :=
  (List.range metas.length).map fun u =>
    let m := metas.getD u defaultMeta
    let mr := metas.getD m.rightId defaultMeta
    leftStep0OfMeta u m mr

def buildLevel0Right (metas : List DAGMeta) : List RightJumpEntry :=
  (List.range metas.length).map fun u =>
    rightStep0OfMeta u (metas.getD u defaultMeta)

def buildLevel0LastZero (metas : List DAGMeta) : List LastZeroJumpEntry :=
  (List.range metas.length).map fun u =>
    let m := metas.getD u defaultMeta
    let mr := metas.getD m.rightId defaultMeta
    lastZeroStep0OfMeta u m mr

def buildLevel0Heavy (metas : List DAGMeta) : List HeavyJumpEntry :=
  (List.range metas.length).map fun u =>
    let m := metas.getD u defaultMeta
    let ml := metas.getD m.leftId defaultMeta
    let mr := metas.getD m.rightId defaultMeta
    heavyStep0OfMeta u m ml mr

def nextLeftLevel (prev : List LeftJumpEntry) : List LeftJumpEntry :=
  prev.map fun e1 => composeLeft e1 (prev.getD e1.target defaultLeftEntry)

def nextRightLevel (prev : List RightJumpEntry) : List RightJumpEntry :=
  prev.map fun e1 => composeRight e1 (prev.getD e1.target defaultRightEntry)

def nextLastZeroLevel (prev : List LastZeroJumpEntry) : List LastZeroJumpEntry :=
  prev.map fun e1 => composeLastZero e1 (prev.getD e1.target defaultLastZeroEntry)

def nextHeavyLevel (prev : List HeavyJumpEntry) : List HeavyJumpEntry :=
  prev.map fun e1 => composeHeavy e1 (prev.getD e1.target defaultHeavyEntry)

structure JumpTables where
  maxLvl : Nat
  metas : List DAGMeta
  leftLvls : List (List LeftJumpEntry)
  rightLvls : List (List RightJumpEntry)
  lastZeroLvls : List (List LastZeroJumpEntry)
  heavyLvls : List (List HeavyJumpEntry)
  deriving Repr

def buildJumpTables (d : StringDAG Bool) : JumpTables :=
  let maxLvl := natLog2 d.length + 1
  let metas := buildMetaTable d
  { maxLvl := maxLvl,
    metas := metas,
    leftLvls := buildLevels nextLeftLevel maxLvl (buildLevel0Left metas),
    rightLvls := buildLevels nextRightLevel maxLvl (buildLevel0Right metas),
    lastZeroLvls := buildLevels nextLastZeroLevel maxLvl (buildLevel0LastZero metas),
    heavyLvls := buildLevels nextHeavyLevel maxLvl (buildLevel0Heavy metas) }

def tableOracle (t : JumpTables) : JumpOracle :=
  { metaAt := fun u => t.metas.getD u defaultMeta,
    leftAt := fun u j => (t.leftLvls.getD j []).getD u defaultLeftEntry,
    rightAt := fun u j => (t.rightLvls.getD j []).getD u defaultRightEntry,
    lastZeroAt := fun u j => (t.lastZeroLvls.getD j []).getD u defaultLastZeroEntry,
    heavyAt := fun u j => (t.heavyLvls.getD j []).getD u defaultHeavyEntry }

-- Soundness of `buildMetaTable` and `buildJumpTables`:
theorem getD_eq_of_getElem? {α : Type} {xs : List α} {i : Nat} {a defA : α}
    (h : xs[i]? = some a) : xs.getD i defA = a := by
  simp [List.getD, h]

theorem buildMetaLoop_length : ∀ (gs : List (DAGGate Bool)) (acc : List DAGMeta),
    (buildMetaLoop gs acc).length = acc.length + gs.length
  | [], acc => by simp [buildMetaLoop]
  | g :: gs, acc => by
      simp only [buildMetaLoop]
      rw [buildMetaLoop_length]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem buildMetaTable_length (d : StringDAG Bool) : (buildMetaTable d).length = d.length := by
  unfold buildMetaTable
  rw [buildMetaLoop_length]
  simp

theorem specMeta_fields_eq {d : StringDAG Bool} {u : Nat} (hu : u < d.length) :
    (specMeta d u).len = dagLen d u ∧
    (specMeta d u).height = dagHeight d u ∧
    (specMeta d u).allOnes = dagAllOnes d u ∧
    (specMeta d u).allZeros = dagAllZeros d u := by
  unfold specMeta
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b =>
          exact ⟨(dagLen_sym hg).symm, (dagHeight_sym hg).symm,
                 (dagAllOnes_sym hg).symm, (dagAllZeros_sym hg).symm⟩
      | cat _ _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem buildMetaLoop_sound (d : StringDAG Bool) (hwf : WFDAG d) :
    ∀ (gs : List (DAGGate Bool)) (acc : List DAGMeta),
      (∀ k, k < gs.length → d[acc.length + k]? = gs[k]?) →
      (∀ u, u < acc.length → acc[u]? = some (specMeta d u)) →
      ∀ u, u < acc.length + gs.length →
        (buildMetaLoop gs acc)[u]? = some (specMeta d u)
  | [], acc, _, hacc, u, hu => by
      simp only [List.length_nil, Nat.add_zero] at hu
      exact hacc u hu
  | g :: gs, acc, hslice, hacc, u, hu => by
      simp only [buildMetaLoop]
      let m : DAGMeta := metaStep acc g
      have hm_eq : m = specMeta d acc.length := by
        have hg0 : d[acc.length]? = some g := by
          have := hslice 0 (by simp)
          simpa using this
        have hlt_d : acc.length < d.length := by
          match Nat.lt_or_ge acc.length d.length with
          | Or.inl h => exact h
          | Or.inr hge => rw [List.getElem?_eq_none hge] at hg0; cases hg0
        cases g with
        | sym b =>
            simp only [m, metaStep, specMeta, hg0]
        | cat l r =>
            have hlt := hwf acc.length (.cat l r) hg0
            simp only [WFGate] at hlt
            have hl_acc : acc.getD l defaultMeta = specMeta d l :=
              getD_eq_of_getElem? (hacc l hlt.1)
            have hr_acc : acc.getD r defaultMeta = specMeta d r :=
              getD_eq_of_getElem? (hacc r hlt.2)
            have hfl := specMeta_fields_eq (by omega : l < d.length)
            have hfr := specMeta_fields_eq (by omega : r < d.length)
            dsimp only [m, metaStep]
            rw [hl_acc, hr_acc, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2,
                hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2]
            simp only [specMeta, hg0]
            rw [dagLen_cat hwf hg0, dagHeight_cat hwf hg0, dagAllOnes_cat hwf hg0,
                dagAllZeros_cat hwf hg0]
      have hslice' : ∀ k, k < gs.length → d[(acc ++ [m]).length + k]? = gs[k]? := by
        intro k hk
        have h1 : (acc ++ [m]).length + k = acc.length + (k + 1) := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [h1]
        have := hslice (k + 1) (by simp; omega)
        simpa using this
      have hacc' : ∀ v, v < (acc ++ [m]).length → (acc ++ [m])[v]? = some (specMeta d v) := by
        intro v hv
        simp only [List.length_append, List.length_cons, List.length_nil] at hv
        match Nat.lt_or_ge v acc.length with
        | Or.inl hlt =>
            rw [List.getElem?_append_left hlt]
            exact hacc v hlt
        | Or.inr hge =>
            have hv_eq : v = acc.length := by omega
            subst hv_eq
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp [hm_eq]
      have hu' : u < (acc ++ [m]).length + gs.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hu ⊢
        omega
      exact buildMetaLoop_sound d hwf gs (acc ++ [m]) hslice' hacc' u hu'

theorem buildMetaTable_sound {d : StringDAG Bool} (hwf : WFDAG d) {u : Nat} (hu : u < d.length) :
    (buildMetaTable d)[u]? = some (specMeta d u) := by
  unfold buildMetaTable
  apply buildMetaLoop_sound d hwf d []
  · intro k _; simp
  · intro v hv; simp at hv
  · simpa using hu

-- Target bounds (`target ≤ u < |D|`) for all four binary-lifting specs:
theorem leftJumpSpec_target_le {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat), (leftJumpSpec d u j).target ≤ u
  | 0, u => by
      simp only [leftJumpSpec]
      cases hg : d[u]? with
      | none => exact Nat.le_refl u
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl u
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              exact Nat.le_of_lt hlt.1
  | j + 1, u => by
      simp only [leftJumpSpec, composeLeft]
      exact Nat.le_trans (leftJumpSpec_target_le hwf j _) (leftJumpSpec_target_le hwf j u)

theorem rightJumpSpec_target_le {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat), (rightJumpSpec d u j).target ≤ u
  | 0, u => by
      simp only [rightJumpSpec]
      cases hg : d[u]? with
      | none => exact Nat.le_refl u
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl u
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              exact Nat.le_of_lt hlt.2
  | j + 1, u => by
      simp only [rightJumpSpec, composeRight]
      exact Nat.le_trans (rightJumpSpec_target_le hwf j _) (rightJumpSpec_target_le hwf j u)

theorem lastZeroJumpSpec_target_le {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat), (lastZeroJumpSpec d u j).target ≤ u
  | 0, u => by
      simp only [lastZeroJumpSpec]
      cases hg : d[u]? with
      | none => exact Nat.le_refl u
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl u
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              split <;> dsimp only <;> exact Nat.le_of_lt (by omega)
  | j + 1, u => by
      simp only [lastZeroJumpSpec, composeLastZero]
      exact Nat.le_trans (lastZeroJumpSpec_target_le hwf j _) (lastZeroJumpSpec_target_le hwf j u)

theorem heavyJumpSpec_target_le {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat), (heavyJumpSpec d u j).target ≤ u
  | 0, u => by
      simp only [heavyJumpSpec]
      cases hg : d[u]? with
      | none => exact Nat.le_refl u
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl u
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              dsimp only
              split <;> dsimp only <;> exact Nat.le_of_lt (by omega)
  | j + 1, u => by
      simp only [heavyJumpSpec, composeHeavy]
      exact Nat.le_trans (heavyJumpSpec_target_le hwf j _) (heavyJumpSpec_target_le hwf j u)

-- Generic `buildLevels` induction lemma:
theorem buildLevels_sound {E : Type} (step : List E → List E) (spec : Nat → Nat → E)
    (n : Nat) (hstep : ∀ (j : Nat) (prev : List E),
      prev.length = n → (∀ u, u < n → prev[u]? = some (spec u j)) →
      (step prev).length = n ∧ ∀ u, u < n → (step prev)[u]? = some (spec u (j + 1))) :
    ∀ (k base : Nat) (cur : List E),
      cur.length = n → (∀ u, u < n → cur[u]? = some (spec u base)) →
      ∀ (j : Nat), j ≤ k →
        ((buildLevels step k cur)[j]?).isSome ∧
        ∀ (lvl : List E), (buildLevels step k cur)[j]? = some lvl →
          lvl.length = n ∧ ∀ u, u < n → lvl[u]? = some (spec u (base + j))
  | 0, base, cur, hlen, hcur, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [buildLevels, List.getElem?_cons_zero, Option.isSome_some, true_and]
      intro lvl hlvl
      cases hlvl
      simpa using ⟨hlen, hcur⟩
  | k + 1, base, cur, hlen, hcur, j, hj => by
      cases j with
      | zero =>
          simp only [buildLevels, List.getElem?_cons_zero, Option.isSome_some, true_and]
          intro lvl hlvl
          cases hlvl
          simpa using ⟨hlen, hcur⟩
      | succ j' =>
          have hnxt := hstep base cur hlen hcur
          have ih := buildLevels_sound step spec n hstep k (base + 1) (step cur) hnxt.1 hnxt.2 j' (by omega)
          simp only [buildLevels, List.getElem?_cons_succ]
          refine ⟨ih.1, ?_⟩
          intro lvl hlvl
          have h := ih.2 lvl hlvl
          have hadd : base + 1 + j' = base + (j' + 1) := by omega
          rw [hadd] at h
          exact h

/-- **TABLE-TO-SPEC BRIDGE THEOREM (`buildJumpTables_sound`)**:
    On EVERY well-formed `StringDAG Bool`, the precomputed `O(|D| log |D|)` `tableOracle (buildJumpTables d)`
    agrees ENTRY-FOR-ENTRY with `specOracle d` for every `u < d.length` and every `j ≤ maxLvl`! -/
theorem buildJumpTables_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    let tbl := buildJumpTables d
    (∀ u, u < d.length → (tableOracle tbl).metaAt u = (specOracle d).metaAt u) ∧
    (∀ u j, u < d.length → j ≤ tbl.maxLvl → (tableOracle tbl).leftAt u j = (specOracle d).leftAt u j) ∧
    (∀ u j, u < d.length → j ≤ tbl.maxLvl → (tableOracle tbl).rightAt u j = (specOracle d).rightAt u j) ∧
    (∀ u j, u < d.length → j ≤ tbl.maxLvl → (tableOracle tbl).lastZeroAt u j = (specOracle d).lastZeroAt u j) ∧
    (∀ u j, u < d.length → j ≤ tbl.maxLvl → (tableOracle tbl).heavyAt u j = (specOracle d).heavyAt u j) := by
  intro tbl
  have hmlen : tbl.metas.length = d.length := buildMetaTable_length d
  have hm_at : ∀ u, u < d.length → tbl.metas.getD u defaultMeta = specMeta d u := fun u hu =>
    getD_eq_of_getElem? (buildMetaTable_sound hwf hu)
  have hspec_fields : ∀ u, u < d.length →
      (specMeta d u).len = dagLen d u ∧
      (specMeta d u).height = dagHeight d u ∧
      (specMeta d u).allOnes = dagAllOnes d u ∧
      (specMeta d u).allZeros = dagAllZeros d u := by
    intro u hu
    unfold specMeta
    cases hg : d[u]? with
    | none =>
        rw [List.getElem?_eq_getElem hu] at hg
        cases hg
    | some g =>
        cases g with
        | sym b =>
            exact ⟨(dagLen_sym hg).symm, (dagHeight_sym hg).symm,
                   (dagAllOnes_sym hg).symm, (dagAllZeros_sym hg).symm⟩
        | cat _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨hm_at, ?_, ?_, ?_, ?_⟩
  · -- Left jump table
    have hl0_len : (buildLevel0Left tbl.metas).length = d.length := by
      simp [buildLevel0Left, hmlen]
    have hl0_at : ∀ u, u < d.length → (buildLevel0Left tbl.metas)[u]? = some (leftJumpSpec d u 0) := by
      intro u hu
      unfold buildLevel0Left
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [hm_at u hu]
      unfold specMeta leftStep0OfMeta leftJumpSpec
      cases hg : d[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
      | some g =>
          cases g with
          | sym b => simp
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              have hr_lt : r < d.length := by omega
              simp only [↓reduceIte, hm_at r hr_lt, (hspec_fields r hr_lt).2.2.2]
    have hstep : ∀ (j : Nat) (prev : List LeftJumpEntry),
        prev.length = d.length → (∀ u, u < d.length → prev[u]? = some (leftJumpSpec d u j)) →
        (nextLeftLevel prev).length = d.length ∧
        ∀ u, u < d.length → (nextLeftLevel prev)[u]? = some (leftJumpSpec d u (j + 1)) := by
      intro j prev hplen hp
      refine ⟨by simp [nextLeftLevel, hplen], ?_⟩
      intro u hu
      unfold nextLeftLevel
      rw [List.getElem?_map, hp u hu]
      simp only [Option.map_some, Option.some.injEq, leftJumpSpec]
      have ht : (leftJumpSpec d u j).target < d.length :=
        Nat.lt_of_le_of_lt (leftJumpSpec_target_le hwf j u) hu
      rw [getD_eq_of_getElem? (hp _ ht)]
    intro u j hu hj
    have hbl := buildLevels_sound nextLeftLevel (leftJumpSpec d) d.length hstep tbl.maxLvl 0
      (buildLevel0Left tbl.metas) hl0_len hl0_at j hj
    cases hlv : tbl.leftLvls[j]? with
    | none =>
        have : (buildLevels nextLeftLevel tbl.maxLvl (buildLevel0Left tbl.metas))[j]? = none := hlv
        rw [this] at hbl
        simp at hbl
    | some lvl =>
        have h := (hbl.2 lvl hlv).2 u hu
        simp only [Nat.zero_add] at h
        show (tbl.leftLvls.getD j []).getD u defaultLeftEntry = leftJumpSpec d u j
        rw [getD_eq_of_getElem? hlv, getD_eq_of_getElem? h]
  · -- Right jump table
    have hr0_len : (buildLevel0Right tbl.metas).length = d.length := by
      simp [buildLevel0Right, hmlen]
    have hr0_at : ∀ u, u < d.length → (buildLevel0Right tbl.metas)[u]? = some (rightJumpSpec d u 0) := by
      intro u hu
      unfold buildLevel0Right
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [hm_at u hu]
      unfold specMeta rightStep0OfMeta rightJumpSpec
      cases hg : d[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
      | some g => cases g <;> simp
    have hstep : ∀ (j : Nat) (prev : List RightJumpEntry),
        prev.length = d.length → (∀ u, u < d.length → prev[u]? = some (rightJumpSpec d u j)) →
        (nextRightLevel prev).length = d.length ∧
        ∀ u, u < d.length → (nextRightLevel prev)[u]? = some (rightJumpSpec d u (j + 1)) := by
      intro j prev hplen hp
      refine ⟨by simp [nextRightLevel, hplen], ?_⟩
      intro u hu
      unfold nextRightLevel
      rw [List.getElem?_map, hp u hu]
      simp only [Option.map_some, Option.some.injEq, rightJumpSpec]
      have ht : (rightJumpSpec d u j).target < d.length :=
        Nat.lt_of_le_of_lt (rightJumpSpec_target_le hwf j u) hu
      rw [getD_eq_of_getElem? (hp _ ht)]
    intro u j hu hj
    have hbl := buildLevels_sound nextRightLevel (rightJumpSpec d) d.length hstep tbl.maxLvl 0
      (buildLevel0Right tbl.metas) hr0_len hr0_at j hj
    cases hlv : tbl.rightLvls[j]? with
    | none =>
        have : (buildLevels nextRightLevel tbl.maxLvl (buildLevel0Right tbl.metas))[j]? = none := hlv
        rw [this] at hbl; simp at hbl
    | some lvl =>
        have h := (hbl.2 lvl hlv).2 u hu
        simp only [Nat.zero_add] at h
        show (tbl.rightLvls.getD j []).getD u defaultRightEntry = rightJumpSpec d u j
        rw [getD_eq_of_getElem? hlv, getD_eq_of_getElem? h]
  · -- LastZero jump table
    have hz0_len : (buildLevel0LastZero tbl.metas).length = d.length := by
      simp [buildLevel0LastZero, hmlen]
    have hz0_at : ∀ u, u < d.length → (buildLevel0LastZero tbl.metas)[u]? = some (lastZeroJumpSpec d u 0) := by
      intro u hu
      unfold buildLevel0LastZero
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [hm_at u hu]
      unfold specMeta lastZeroStep0OfMeta lastZeroJumpSpec
      cases hg : d[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
      | some g =>
          cases g with
          | sym b => simp
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              have hr_lt : r < d.length := by omega
              simp only [↓reduceIte, hm_at r hr_lt, (hspec_fields r hr_lt).1,
                         (hspec_fields r hr_lt).2.2.1]
    have hstep : ∀ (j : Nat) (prev : List LastZeroJumpEntry),
        prev.length = d.length → (∀ u, u < d.length → prev[u]? = some (lastZeroJumpSpec d u j)) →
        (nextLastZeroLevel prev).length = d.length ∧
        ∀ u, u < d.length → (nextLastZeroLevel prev)[u]? = some (lastZeroJumpSpec d u (j + 1)) := by
      intro j prev hplen hp
      refine ⟨by simp [nextLastZeroLevel, hplen], ?_⟩
      intro u hu
      unfold nextLastZeroLevel
      rw [List.getElem?_map, hp u hu]
      simp only [Option.map_some, Option.some.injEq, lastZeroJumpSpec]
      have ht : (lastZeroJumpSpec d u j).target < d.length :=
        Nat.lt_of_le_of_lt (lastZeroJumpSpec_target_le hwf j u) hu
      rw [getD_eq_of_getElem? (hp _ ht)]
    intro u j hu hj
    have hbl := buildLevels_sound nextLastZeroLevel (lastZeroJumpSpec d) d.length hstep tbl.maxLvl 0
      (buildLevel0LastZero tbl.metas) hz0_len hz0_at j hj
    cases hlv : tbl.lastZeroLvls[j]? with
    | none =>
        have : (buildLevels nextLastZeroLevel tbl.maxLvl (buildLevel0LastZero tbl.metas))[j]? = none := hlv
        rw [this] at hbl; simp at hbl
    | some lvl =>
        have h := (hbl.2 lvl hlv).2 u hu
        simp only [Nat.zero_add] at h
        show (tbl.lastZeroLvls.getD j []).getD u defaultLastZeroEntry = lastZeroJumpSpec d u j
        rw [getD_eq_of_getElem? hlv, getD_eq_of_getElem? h]
  · -- Heavy jump table
    have hh0_len : (buildLevel0Heavy tbl.metas).length = d.length := by
      simp [buildLevel0Heavy, hmlen]
    have hh0_at : ∀ u, u < d.length → (buildLevel0Heavy tbl.metas)[u]? = some (heavyJumpSpec d u 0) := by
      intro u hu
      unfold buildLevel0Heavy
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      rw [hm_at u hu]
      unfold specMeta heavyStep0OfMeta heavyJumpSpec
      cases hg : d[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
      | some g =>
          cases g with
          | sym b => simp
          | cat l r =>
              have hlt := hwf u (.cat l r) hg
              simp only [WFGate] at hlt
              have hl_lt : l < d.length := by omega
              have hr_lt : r < d.length := by omega
              simp only [↓reduceIte, hm_at l hl_lt, hm_at r hr_lt,
                         (hspec_fields l hl_lt).1, (hspec_fields r hr_lt).1]
    have hstep : ∀ (j : Nat) (prev : List HeavyJumpEntry),
        prev.length = d.length → (∀ u, u < d.length → prev[u]? = some (heavyJumpSpec d u j)) →
        (nextHeavyLevel prev).length = d.length ∧
        ∀ u, u < d.length → (nextHeavyLevel prev)[u]? = some (heavyJumpSpec d u (j + 1)) := by
      intro j prev hplen hp
      refine ⟨by simp [nextHeavyLevel, hplen], ?_⟩
      intro u hu
      unfold nextHeavyLevel
      rw [List.getElem?_map, hp u hu]
      simp only [Option.map_some, Option.some.injEq, heavyJumpSpec]
      have ht : (heavyJumpSpec d u j).target < d.length :=
        Nat.lt_of_le_of_lt (heavyJumpSpec_target_le hwf j u) hu
      rw [getD_eq_of_getElem? (hp _ ht)]
    intro u j hu hj
    have hbl := buildLevels_sound nextHeavyLevel (heavyJumpSpec d) d.length hstep tbl.maxLvl 0
      (buildLevel0Heavy tbl.metas) hh0_len hh0_at j hj
    cases hlv : tbl.heavyLvls[j]? with
    | none =>
        have : (buildLevels nextHeavyLevel tbl.maxLvl (buildLevel0Heavy tbl.metas))[j]? = none := hlv
        rw [this] at hbl; simp at hbl
    | some lvl =>
        have h := (hbl.2 lvl hlv).2 u hu
        simp only [Nat.zero_add] at h
        show (tbl.heavyLvls.getD j []).getD u defaultHeavyEntry = heavyJumpSpec d u j
        rw [getD_eq_of_getElem? hlv, getD_eq_of_getElem? h]

-- ============================================================================
-- SECTION 4: `O(log |D|)` SPINE OPERATIONS ON ANY `StringDAG`
--   (`leftmostBit`, `rightmostBit`, `compareToOne`, `stripTrailingOnes`,
--    `popFront 1`, `leftSpineSplit` / `popFront k`)
-- ============================================================================

/-- Iterated 1-step left-spine descent `leftIter d u t` (`t` edges down the left spine). -/
def leftStep1 (d : StringDAG Bool) (u : Nat) : Nat :=
  match d[u]? with
  | some (.cat l _) => l
  | _ => u

def leftIter (d : StringDAG Bool) : Nat → Nat → Nat
  | 0, u => u
  | t + 1, u => leftIter d t (leftStep1 d u)

theorem leftIter_add (d : StringDAG Bool) (t1 t2 u : Nat) :
    leftIter d (t1 + t2) u = leftIter d t2 (leftIter d t1 u) := by
  induction t1 generalizing u with
  | zero => simp [leftIter]
  | succ k ih =>
      simp only [Nat.succ_add, leftIter]
      exact ih (leftStep1 d u)

theorem leftJumpSpec_invariant {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat),
      let e := leftJumpSpec d u j
      e.target = leftIter d (2 ^ j) u ∧
      dagEval d false u = dagEval d false e.target ++ evalRope d false e.rightSuf ∧
      (e.sufAllZeros = true ↔ listAllEq false (evalRope d false e.rightSuf) = true)
  | 0, u => by
      simp only [leftJumpSpec, leftIter, leftStep1]
      cases hg : d[u]? with
      | none => simp [evalRope, listAllEq]
      | some g =>
          cases g with
          | sym b => simp [evalRope, listAllEq]
          | cat l r =>
              dsimp only
              have hev := dagEval_cat hwf false hg
              have hz : dagAllZeros d r = true ↔ listAllEq false (dagEval d false r) = true := by
                rw [dagAllZeros_iff, listAllEq_true_iff_repeatSym, dagEval_length]
              exact ⟨rfl, hev, by simpa [evalRope] using hz⟩
  | j + 1, u => by
      have ih1 := leftJumpSpec_invariant hwf j u
      have ih2 := leftJumpSpec_invariant hwf j (leftJumpSpec d u j).target
      simp only [leftJumpSpec, composeLeft]
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
        show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hpow, leftIter_add, ← ih1.1, ← ih2.1]
      · rw [evalRope_ropeCat, ← List.append_assoc, ← ih2.2.1, ← ih1.2.1]
      · rw [evalRope_ropeCat, listAllEq_append, Bool.and_eq_true, Bool.and_eq_true,
            ih1.2.2, ih2.2.2]
        exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

/-- Right-spine binary lifting invariant (symmetric to `leftJumpSpec_invariant`). -/
theorem rightJumpSpec_invariant {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat),
      let e := rightJumpSpec d u j
      dagEval d false u = evalRope d false e.leftPref ++ dagEval d false e.target
  | 0, u => by
      simp only [rightJumpSpec]
      cases hg : d[u]? with
      | none => simp [evalRope]
      | some g =>
          cases g with
          | sym b => simp [evalRope]
          | cat l r =>
              dsimp only
              exact dagEval_cat hwf false hg
  | j + 1, u => by
      have ih1 := rightJumpSpec_invariant hwf j u
      have ih2 := rightJumpSpec_invariant hwf j (rightJumpSpec d u j).target
      simp only [rightJumpSpec, composeRight]
      rw [evalRope_ropeCat, List.append_assoc, ← ih2, ← ih1]

/-- Trailing-ones-aware `lastZeroJumpSpec` invariant when `dagAllOnes d u = false`. -/
theorem lastZeroJumpSpec_invariant {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat), dagAllOnes d u = false →
      let e := lastZeroJumpSpec d u j
      dagAllOnes d e.target = false ∧
      dagEval d false u = evalRope d false e.prefRope ++ dagEval d false e.target ++ repeatSym true e.droppedOnes
  | 0, u, hnot1 => by
      simp only [lastZeroJumpSpec]
      cases hg : d[u]? with
      | none => simp [evalRope, repeatSym, hnot1]
      | some g =>
          cases g with
          | sym b => simp [evalRope, repeatSym, hnot1]
          | cat l r =>
              dsimp only
              have hev := dagEval_cat hwf false hg
              have ho := dagAllOnes_cat hwf hg
              rw [hnot1] at ho
              cases hr1 : dagAllOnes d r with
              | true =>
                  simp only [↓reduceIte, evalRope, List.nil_append]
                  have hl0 : dagAllOnes d l = false := by
                    rw [hr1, Bool.and_true] at ho; exact ho.symm
                  have hr_ev : dagEval d false r = repeatSym true (dagLen d r) :=
                    (dagAllOnes_iff d r).mp hr1
                  rw [hr_ev] at hev
                  exact ⟨hl0, hev⟩
              | false =>
                  simp only [hr1, Bool.false_eq_true, ↓reduceIte, evalRope, repeatSym, List.append_nil]
                  exact ⟨True.intro, hev⟩
  | j + 1, u, hnot1 => by
      have ih1 := lastZeroJumpSpec_invariant hwf j u hnot1
      have ih2 := lastZeroJumpSpec_invariant hwf j (lastZeroJumpSpec d u j).target ih1.1
      simp only [lastZeroJumpSpec, composeLastZero]
      refine ⟨ih2.1, ?_⟩
      calc
        dagEval d false u
            = evalRope d false (lastZeroJumpSpec d u j).prefRope ++
              dagEval d false (lastZeroJumpSpec d u j).target ++
              repeatSym true (lastZeroJumpSpec d u j).droppedOnes := ih1.2
        _ = evalRope d false (lastZeroJumpSpec d u j).prefRope ++
            (evalRope d false (lastZeroJumpSpec d (lastZeroJumpSpec d u j).target j).prefRope ++
             dagEval d false (lastZeroJumpSpec d (lastZeroJumpSpec d u j).target j).target ++
             repeatSym true (lastZeroJumpSpec d (lastZeroJumpSpec d u j).target j).droppedOnes) ++
            repeatSym true (lastZeroJumpSpec d u j).droppedOnes := by rw [ih2.2]
        _ = evalRope d false (ropeCat (lastZeroJumpSpec d u j).prefRope
              (lastZeroJumpSpec d (lastZeroJumpSpec d u j).target j).prefRope) ++
            dagEval d false (lastZeroJumpSpec d (lastZeroJumpSpec d u j).target j).target ++
            repeatSym true ((lastZeroJumpSpec d u j).droppedOnes +
              (lastZeroJumpSpec d (lastZeroJumpSpec d u j).target j).droppedOnes) := by
              rw [evalRope_ropeCat, Nat.add_comm (lastZeroJumpSpec d u j).droppedOnes, ← repeatSym_append]
              simp [List.append_assoc]

-- ============================================================================
-- EXECUTABLE `O(log |D|)` SPINE ALGORITHMS (PARAMETERIZED OVER `JumpOracle`)
-- ============================================================================

/-- Left-spine descent loop to the deepest `cat` gate (just above the leftmost leaf).
    Returns `(cur, tailSuf, tailAllZeros, takenHops, probes)`. -/
def leftSpineToPreLeafLoop (o : JumpOracle) :
    Nat → Nat → RopeTree → Bool → Nat → Nat → (Nat × RopeTree × Bool × Nat × Nat)
  | 0, cur, suf, az, tk, pr =>
      let e := o.leftAt cur 0
      let m := o.metaAt e.target
      if m.isCat && e.steps > 0 then
        (e.target, ropeCat e.rightSuf suf, az && e.sufAllZeros, tk + 1, pr + 1)
      else
        (cur, suf, az, tk, pr + 1)
  | j + 1, cur, suf, az, tk, pr =>
      let e := o.leftAt cur (j + 1)
      let m := o.metaAt e.target
      if m.isCat && e.steps > 0 then
        leftSpineToPreLeafLoop o j e.target (ropeCat e.rightSuf suf) (az && e.sufAllZeros) (tk + 1) (pr + 1)
      else
        leftSpineToPreLeafLoop o j cur suf az tk (pr + 1)

/-- Result of a left-spine boundary query (`leftmostBit`, `popFront 1`, `compareToOne`). -/
structure LeftBoundaryResult where
  firstBit : Bool
  tailRope : RopeTree
  tailAllZeros : Bool
  cmpToOne : Ordering
  takenHops : Nat
  probes : Nat
  deriving Repr, DecidableEq

/-- Unified `O(log |D|)` Left-Spine Boundary Executor computing `leftmostBit`, `popFront 1`,
    AND `compareToOne` in a SINGLE binary-lifting walk of `<= natLog2 (height u) + 2` hops! -/
def leftSpineBoundaryExec (o : JumpOracle) (u : Nat) : LeftBoundaryResult :=
  let mu := o.metaAt u
  if !mu.isCat then
    { firstBit := mu.symVal, tailRope := .empty, tailAllZeros := true,
      cmpToOne := if mu.symVal then .eq else .lt, takenHops := 0, probes := 0 }
  else
    let top := natLog2 mu.height
    let (pre, suf, az, tk, pr) := leftSpineToPreLeafLoop o top u .empty true 0 0
    let e0 := o.leftAt pre 0
    let mleaf := o.metaAt e0.target
    let b0 := mleaf.symVal
    let azFinal := az && e0.sufAllZeros
    let sufFinal := ropeCat e0.rightSuf suf
    let cmp := if !b0 then .lt else if azFinal then .eq else .gt
    { firstBit := b0, tailRope := sufFinal, tailAllZeros := azFinal,
      cmpToOne := cmp, takenHops := tk + 1, probes := pr + 1 }

/-- Right-spine descent loop to the deepest `cat` gate above the rightmost leaf. -/
def rightSpineToPreLeafLoop (o : JumpOracle) :
    Nat → Nat → RopeTree → Nat → Nat → (Nat × RopeTree × Nat × Nat)
  | 0, cur, pref, tk, pr =>
      let e := o.rightAt cur 0
      let m := o.metaAt e.target
      if m.isCat && e.steps > 0 then
        (e.target, ropeCat pref e.leftPref, tk + 1, pr + 1)
      else
        (cur, pref, tk, pr + 1)
  | j + 1, cur, pref, tk, pr =>
      let e := o.rightAt cur (j + 1)
      let m := o.metaAt e.target
      if m.isCat && e.steps > 0 then
        rightSpineToPreLeafLoop o j e.target (ropeCat pref e.leftPref) (tk + 1) (pr + 1)
      else
        rightSpineToPreLeafLoop o j cur pref tk (pr + 1)

structure RightBoundaryResult where
  lastBit : Bool
  initRope : RopeTree
  takenHops : Nat
  probes : Nat
  deriving Repr, DecidableEq

/-- `O(log |D|)` Right-Spine Boundary Executor (`rightmostBit` + `popBack 1`). -/
def rightSpineBoundaryExec (o : JumpOracle) (u : Nat) : RightBoundaryResult :=
  let mu := o.metaAt u
  if !mu.isCat then
    { lastBit := mu.symVal, initRope := .empty, takenHops := 0, probes := 0 }
  else
    let top := natLog2 mu.height
    let (pre, pref, tk, pr) := rightSpineToPreLeafLoop o top u .empty 0 0
    let e0 := o.rightAt pre 0
    let mleaf := o.metaAt e0.target
    { lastBit := mleaf.symVal, initRope := ropeCat pref e0.leftPref,
      takenHops := tk + 1, probes := pr + 1 }

/-- Trailing-ones-aware binary lifting loop to the deepest `cat` above the rightmost `false` leaf. -/
def lastZeroToPreLeafLoop (o : JumpOracle) :
    Nat → Nat → RopeTree → Nat → Nat → Nat → (Nat × RopeTree × Nat × Nat × Nat)
  | 0, cur, pref, drp, tk, pr =>
      let e := o.lastZeroAt cur 0
      let m := o.metaAt e.target
      if m.isCat && e.steps > 0 then
        (e.target, ropeCat pref e.prefRope, drp + e.droppedOnes, tk + 1, pr + 1)
      else
        (cur, pref, drp, tk, pr + 1)
  | j + 1, cur, pref, drp, tk, pr =>
      let e := o.lastZeroAt cur (j + 1)
      let m := o.metaAt e.target
      if m.isCat && e.steps > 0 then
        lastZeroToPreLeafLoop o j e.target (ropeCat pref e.prefRope) (drp + e.droppedOnes) (tk + 1) (pr + 1)
      else
        lastZeroToPreLeafLoop o j cur pref drp tk (pr + 1)

structure StripTrailingOnesResult where
  strippedRope : RopeTree
  droppedOnes : Nat
  takenHops : Nat
  probes : Nat
  deriving Repr, DecidableEq

/-- `O(log |D|)` `stripTrailingOnes` Executor on ANY `StringDAG Bool`. -/
def stripTrailingOnesExec (o : JumpOracle) (u : Nat) : StripTrailingOnesResult :=
  let mu := o.metaAt u
  if mu.allOnes then
    { strippedRope := .empty, droppedOnes := mu.len, takenHops := 0, probes := 0 }
  else if !mu.isCat then
    { strippedRope := .gate u, droppedOnes := 0, takenHops := 0, probes := 0 }
  else
    let top := natLog2 mu.height
    let (pre, pref, drp, tk, pr) := lastZeroToPreLeafLoop o top u .empty 0 0 0
    let e0 := o.lastZeroAt pre 0
    { strippedRope := ropeCat (ropeCat pref e0.prefRope) (.gate e0.target),
      droppedOnes := drp + e0.droppedOnes,
      takenHops := tk + 1, probes := pr + 1 }

/-- Helper: single-spine binary lift to deepest node `v` on the left spine with `len v > idx`. -/
def leftSpineDescendGtLoop (o : JumpOracle) (idx : Nat) :
    Nat → Nat → RopeTree → Nat → Nat → (Nat × RopeTree × Nat × Nat)
  | 0, cur, suf, tk, pr =>
      let e := o.leftAt cur 0
      let m := o.metaAt e.target
      if e.steps > 0 && idx < m.len then
        (e.target, ropeCat e.rightSuf suf, tk + 1, pr + 1)
      else
        (cur, suf, tk, pr + 1)
  | j + 1, cur, suf, tk, pr =>
      let e := o.leftAt cur (j + 1)
      let m := o.metaAt e.target
      if e.steps > 0 && idx < m.len then
        leftSpineDescendGtLoop o idx j e.target (ropeCat e.rightSuf suf) (tk + 1) (pr + 1)
      else
        leftSpineDescendGtLoop o idx j cur suf tk (pr + 1)

structure LeftSplitResult where
  leftRope : RopeTree
  rightRope : RopeTree
  takenHops : Nat
  probes : Nat
  rightSwitches : Nat
  deriving Repr, DecidableEq

/-- `leftSpineSplitExec` (and `popFront k`): splits `eval u` at `k ≤ len u` using left-spine
    binary lifting (`<= (k + 1) * (natLog2 |D| + 2)` hops on ANY DAG regardless of height `H` or `M`!). -/
def leftSpineSplitLoop (o : JumpOracle) :
    Nat → Nat → Nat → RopeTree → RopeTree → Nat → Nat → Nat → LeftSplitResult
  | 0, cur, _, accL, accR, tk, pr, sw =>
      { leftRope := accL, rightRope := ropeCat (.gate cur) accR,
        takenHops := tk, probes := pr, rightSwitches := sw }
  | fuel + 1, cur, rem, accL, accR, tk, pr, sw =>
      if rem = 0 then
        { leftRope := accL, rightRope := ropeCat (.gate cur) accR,
          takenHops := tk, probes := pr, rightSwitches := sw }
      else
        let mcur := o.metaAt cur
        if rem = mcur.len then
          { leftRope := ropeCat accL (.gate cur), rightRope := accR,
            takenHops := tk, probes := pr, rightSwitches := sw }
        else
          let (v, accR', tk', pr') :=
            if mcur.isCat then
              leftSpineDescendGtLoop o rem (natLog2 mcur.height) cur accR tk pr
            else
              (cur, accR, tk, pr)
          let mv := o.metaAt v
          let ml := o.metaAt mv.leftId
          leftSpineSplitLoop o fuel mv.rightId (rem - ml.len)
            (ropeCat accL (.gate mv.leftId)) accR' (tk' + 1) pr' (sw + 1)

def leftSpineSplitExec (o : JumpOracle) (u k : Nat) : LeftSplitResult :=
  leftSpineSplitLoop o k u k .empty .empty 0 0 0

/-- Extract the first `k` bits from a `RopeTree` (bounded by fuel = `k * (|D| + 1)` — fast for small `k`!). -/
def evalRopePrefixAux (d : StringDAG Bool) : Nat → Nat → List RopeTree → List Bool
  | 0, _, _ => []
  | _, 0, _ => []
  | fuel + 1, rem, stk =>
      match stk with
      | [] => []
      | .empty :: rest => evalRopePrefixAux d fuel rem rest
      | .cat l r :: rest => evalRopePrefixAux d fuel rem (l :: r :: rest)
      | .gate u :: rest =>
          match d[u]? with
          | some (.sym b) => b :: evalRopePrefixAux d fuel (rem - 1) rest
          | some (.cat l r) => evalRopePrefixAux d fuel rem (.gate l :: .gate r :: rest)
          | none => false :: evalRopePrefixAux d fuel (rem - 1) rest

-- ============================================================================
-- EXACT SOUNDNESS & `O(log |D|)` HOP-BOUND PROOFS FOR SECTION 4
-- ============================================================================

-- Helper: `specMeta` isCat equivalence
theorem specMeta_isCat_iff (d : StringDAG Bool) (u : Nat) :
    (specMeta d u).isCat = true ↔ ∃ l r, d[u]? = some (.cat l r) := by
  unfold specMeta
  cases hg : d[u]? with
  | none => simp [defaultMeta]
  | some g =>
      cases g with
      | sym _ => simp
      | cat l r => simp

theorem specMeta_len_eq {d : StringDAG Bool} {u : Nat} (hu : u < d.length) :
    (specMeta d u).len = dagLen d u := by
  unfold specMeta
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b => exact (dagLen_sym hg).symm
      | cat _ _ => rfl

theorem specMeta_height_eq {d : StringDAG Bool} {u : Nat} (hu : u < d.length) :
    (specMeta d u).height = dagHeight d u := by
  unfold specMeta
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b => exact (dagHeight_sym hg).symm
      | cat _ _ => rfl

theorem specMeta_allOnes_eq {d : StringDAG Bool} {u : Nat} (hu : u < d.length) :
    (specMeta d u).allOnes = dagAllOnes d u := by
  unfold specMeta
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b => exact (dagAllOnes_sym hg).symm
      | cat _ _ => rfl

-- Exact spine lengths (`leftSpineLen`, `rightSpineLen`, `lastZeroSpineLen`) and `leftGtDist`!
def leftSpineLenAux (d : StringDAG Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, u =>
      match d[u]? with
      | some (.cat l _) => leftSpineLenAux d fuel l + 1
      | _ => 0

def leftSpineLen (d : StringDAG Bool) (u : Nat) : Nat := leftSpineLenAux d u u

def rightSpineLenAux (d : StringDAG Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, u =>
      match d[u]? with
      | some (.cat _ r) => rightSpineLenAux d fuel r + 1
      | _ => 0

def rightSpineLen (d : StringDAG Bool) (u : Nat) : Nat := rightSpineLenAux d u u

def lastZeroSpineLenAux (d : StringDAG Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, u =>
      match d[u]? with
      | some (.cat l r) =>
          if dagAllOnes d r then lastZeroSpineLenAux d fuel l + 1
          else lastZeroSpineLenAux d fuel r + 1
      | _ => 0

def lastZeroSpineLen (d : StringDAG Bool) (u : Nat) : Nat := lastZeroSpineLenAux d u u

/-- Distance along the left spine from `u` to the deepest gate `v` with `idx < dagLen d v`. -/
def leftGtDistAux (d : StringDAG Bool) (idx : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, u =>
      match d[u]? with
      | some (.cat l _) =>
          if idx < dagLen d l then leftGtDistAux d idx fuel l + 1 else 0
      | _ => 0

def leftGtDist (d : StringDAG Bool) (idx u : Nat) : Nat := leftGtDistAux d idx u u

theorem leftSpineLenAux_indep {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 → leftSpineLenAux d f1 u = leftSpineLenAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [leftSpineLenAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym _ => rfl
              | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [leftSpineLenAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [leftSpineLenAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
              dsimp only
              rw [leftSpineLenAux_indep hwf f1 f2 l (by omega) (by omega)]

theorem rightSpineLenAux_indep {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 → rightSpineLenAux d f1 u = rightSpineLenAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [rightSpineLenAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym _ => rfl
              | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [rightSpineLenAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [rightSpineLenAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
              dsimp only
              rw [rightSpineLenAux_indep hwf f1 f2 r (by omega) (by omega)]

theorem lastZeroSpineLenAux_indep {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 → lastZeroSpineLenAux d f1 u = lastZeroSpineLenAux d f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [lastZeroSpineLenAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym _ => rfl
              | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [lastZeroSpineLenAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [lastZeroSpineLenAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
              dsimp only
              split
              · rw [lastZeroSpineLenAux_indep hwf f1 f2 l (by omega) (by omega)]
              · rw [lastZeroSpineLenAux_indep hwf f1 f2 r (by omega) (by omega)]

theorem leftGtDistAux_indep {d : StringDAG Bool} (hwf : WFDAG d) (idx : Nat) :
    ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 → leftGtDistAux d idx f1 u = leftGtDistAux d idx f2 u
  | 0, f2, u, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [leftGtDistAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym _ => rfl
              | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, 0, u, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [leftGtDistAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, f2 + 1, u, h1, h2 => by
      simp only [leftGtDistAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
              dsimp only
              split
              · rw [leftGtDistAux_indep hwf idx f1 f2 l (by omega) (by omega)]
              · rfl

theorem leftSpineLen_le_dagHeight (d : StringDAG Bool) :
    ∀ (fuel u : Nat), leftSpineLenAux d fuel u ≤ dagHeightAux d fuel u
  | 0, _ => Nat.le_refl 0
  | fuel + 1, u => by
      simp only [leftSpineLenAux, dagHeightAux]
      cases d[u]? with
      | none => exact Nat.le_refl 0
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl 0
          | cat l r =>
              dsimp only
              have ih := leftSpineLen_le_dagHeight d fuel l
              omega

theorem rightSpineLen_le_dagHeight (d : StringDAG Bool) :
    ∀ (fuel u : Nat), rightSpineLenAux d fuel u ≤ dagHeightAux d fuel u
  | 0, _ => Nat.le_refl 0
  | fuel + 1, u => by
      simp only [rightSpineLenAux, dagHeightAux]
      cases d[u]? with
      | none => exact Nat.le_refl 0
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl 0
          | cat l r =>
              dsimp only
              have ih := rightSpineLen_le_dagHeight d fuel r
              omega

theorem lastZeroSpineLen_le_dagHeight (d : StringDAG Bool) :
    ∀ (fuel u : Nat), lastZeroSpineLenAux d fuel u ≤ dagHeightAux d fuel u
  | 0, _ => Nat.le_refl 0
  | fuel + 1, u => by
      simp only [lastZeroSpineLenAux, dagHeightAux]
      cases d[u]? with
      | none => exact Nat.le_refl 0
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl 0
          | cat l r =>
              dsimp only
              split
              · have ih := lastZeroSpineLen_le_dagHeight d fuel l; omega
              · have ih := lastZeroSpineLen_le_dagHeight d fuel r; omega

theorem leftGtDist_le_dagHeight (d : StringDAG Bool) (idx : Nat) :
    ∀ (fuel u : Nat), leftGtDistAux d idx fuel u ≤ dagHeightAux d fuel u
  | 0, _ => Nat.le_refl 0
  | fuel + 1, u => by
      simp only [leftGtDistAux, dagHeightAux]
      cases d[u]? with
      | none => exact Nat.le_refl 0
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl 0
          | cat l r =>
              dsimp only
              split
              · have ih := leftGtDist_le_dagHeight d idx fuel l; omega
              · exact Nat.zero_le _

theorem leftSpineLen_cat {d : StringDAG Bool} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) : leftSpineLen d u = leftSpineLen d l + 1 := by
  have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold leftSpineLen; simp only [leftSpineLenAux, hg]
      rw [leftSpineLenAux_indep hwf m l l (by omega) (Nat.le_refl _)]

theorem leftSpineLen_eq_zero_iff {d : StringDAG Bool} (hwf : WFDAG d) (u : Nat) :
    leftSpineLen d u = 0 ↔ ∀ l r, d[u]? ≠ some (.cat l r) := by
  constructor
  · intro hz l r hg; have := leftSpineLen_cat hwf hg; omega
  · intro hnot
    cases u with
    | zero => rfl
    | succ m =>
        unfold leftSpineLen; simp only [leftSpineLenAux]

theorem rightSpineLen_cat {d : StringDAG Bool} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) : rightSpineLen d u = rightSpineLen d r + 1 := by
  have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold rightSpineLen; simp only [rightSpineLenAux, hg]
      rw [rightSpineLenAux_indep hwf m r r (by omega) (Nat.le_refl _)]

theorem rightSpineLen_eq_zero_iff {d : StringDAG Bool} (hwf : WFDAG d) (u : Nat) :
    rightSpineLen d u = 0 ↔ ∀ l r, d[u]? ≠ some (.cat l r) := by
  constructor
  · intro hz l r hg; have := rightSpineLen_cat hwf hg; omega
  · intro hnot
    cases u with
    | zero => rfl
    | succ m =>
        unfold rightSpineLen; simp only [rightSpineLenAux]

theorem lastZeroSpineLen_cat {d : StringDAG Bool} (hwf : WFDAG d) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    lastZeroSpineLen d u =
      (if dagAllOnes d r then lastZeroSpineLen d l else lastZeroSpineLen d r) + 1 := by
  have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold lastZeroSpineLen; simp only [lastZeroSpineLenAux, hg]
      split
      · rw [lastZeroSpineLenAux_indep hwf m l l (by omega) (Nat.le_refl _)]
      · rw [lastZeroSpineLenAux_indep hwf m r r (by omega) (Nat.le_refl _)]

theorem lastZeroSpineLen_eq_zero_iff {d : StringDAG Bool} (hwf : WFDAG d) (u : Nat) :
    lastZeroSpineLen d u = 0 ↔ ∀ l r, d[u]? ≠ some (.cat l r) := by
  constructor
  · intro hz l r hg; have := lastZeroSpineLen_cat hwf hg; split at this <;> omega
  · intro hnot
    cases u with
    | zero => rfl
    | succ m =>
        unfold lastZeroSpineLen; simp only [lastZeroSpineLenAux]

theorem leftGtDist_cat {d : StringDAG Bool} (hwf : WFDAG d) (idx : Nat) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    leftGtDist d idx u = if idx < dagLen d l then leftGtDist d idx l + 1 else 0 := by
  have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold leftGtDist; simp only [leftGtDistAux, hg]
      split
      · rw [leftGtDistAux_indep hwf idx m l l (by omega) (Nat.le_refl _)]
      · rfl

-- Exact spine-length reduction identities for `leftJumpSpec`, `rightJumpSpec`, `lastZeroJumpSpec`:
theorem leftJumpSpec_spineLen {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat),
      leftSpineLen d (leftJumpSpec d u j).target = leftSpineLen d u - 2 ^ j ∧
      (leftJumpSpec d u j).steps = min (leftSpineLen d u) (2 ^ j)
  | 0, u => by
      simp only [leftJumpSpec, Nat.pow_zero]
      cases hg : d[u]? with
      | none =>
          dsimp only
          have hz := (leftSpineLen_eq_zero_iff hwf u).mpr (by intro l r h; rw [hg] at h; cases h)
          exact ⟨by omega, by omega⟩
      | some g =>
          cases g with
          | sym _ =>
              dsimp only
              have hz := (leftSpineLen_eq_zero_iff hwf u).mpr (by intro l r h; rw [hg] at h; cases h)
              exact ⟨by omega, by omega⟩
          | cat l r =>
              dsimp only
              have hsp := leftSpineLen_cat hwf hg
              exact ⟨by omega, by omega⟩
  | j + 1, u => by
      have ih1 := leftJumpSpec_spineLen hwf j u
      have ih2 := leftJumpSpec_spineLen hwf j (leftJumpSpec d u j).target
      simp only [leftJumpSpec, composeLeft]
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
        show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      exact ⟨by omega, by omega⟩

theorem rightJumpSpec_spineLen {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat),
      rightSpineLen d (rightJumpSpec d u j).target = rightSpineLen d u - 2 ^ j ∧
      (rightJumpSpec d u j).steps = min (rightSpineLen d u) (2 ^ j)
  | 0, u => by
      simp only [rightJumpSpec, Nat.pow_zero]
      cases hg : d[u]? with
      | none =>
          dsimp only
          have hz := (rightSpineLen_eq_zero_iff hwf u).mpr (by intro l r h; rw [hg] at h; cases h)
          exact ⟨by omega, by omega⟩
      | some g =>
          cases g with
          | sym _ =>
              dsimp only
              have hz := (rightSpineLen_eq_zero_iff hwf u).mpr (by intro l r h; rw [hg] at h; cases h)
              exact ⟨by omega, by omega⟩
          | cat l r =>
              dsimp only
              have hsp := rightSpineLen_cat hwf hg
              exact ⟨by omega, by omega⟩
  | j + 1, u => by
      have ih1 := rightJumpSpec_spineLen hwf j u
      have ih2 := rightJumpSpec_spineLen hwf j (rightJumpSpec d u j).target
      simp only [rightJumpSpec, composeRight]
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
        show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      exact ⟨by omega, by omega⟩

theorem lastZeroJumpSpec_spineLen {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat),
      lastZeroSpineLen d (lastZeroJumpSpec d u j).target = lastZeroSpineLen d u - 2 ^ j ∧
      (lastZeroJumpSpec d u j).steps = min (lastZeroSpineLen d u) (2 ^ j)
  | 0, u => by
      simp only [lastZeroJumpSpec, Nat.pow_zero]
      cases hg : d[u]? with
      | none =>
          dsimp only
          have hz := (lastZeroSpineLen_eq_zero_iff hwf u).mpr (by intro l r h; rw [hg] at h; cases h)
          exact ⟨by omega, by omega⟩
      | some g =>
          cases g with
          | sym _ =>
              dsimp only
              have hz := (lastZeroSpineLen_eq_zero_iff hwf u).mpr (by intro l r h; rw [hg] at h; cases h)
              exact ⟨by omega, by omega⟩
          | cat l r =>
              dsimp only
              have hsp := lastZeroSpineLen_cat hwf hg
              cases ha : dagAllOnes d r <;>
                simp only [ha, Bool.false_eq_true, ↓reduceIte] at hsp ⊢ <;>
                exact ⟨by omega, by omega⟩
  | j + 1, u => by
      have ih1 := lastZeroJumpSpec_spineLen hwf j u
      have ih2 := lastZeroJumpSpec_spineLen hwf j (lastZeroJumpSpec d u j).target
      simp only [lastZeroJumpSpec, composeLastZero]
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
        show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      exact ⟨by omega, by omega⟩

/-- Monotonicity of `dagLen` along the left spine for `1 ≤ idx < dagLen d u`:
    `idx < dagLen d (leftJumpSpec d u j).target` holds iff `2 ^ j ≤ leftGtDist d idx u`,
    and when so `leftGtDist` drops by `2 ^ j` and `steps = 2 ^ j`! -/
theorem leftJumpSpec_gtDist {d : StringDAG Bool} (hwf : WFDAG d) {idx : Nat} (hidx : 1 ≤ idx) :
    ∀ (j u : Nat), idx < dagLen d u →
      (idx < dagLen d (leftJumpSpec d u j).target ↔ 2 ^ j ≤ leftGtDist d idx u) ∧
      (2 ^ j ≤ leftGtDist d idx u →
        leftGtDist d idx (leftJumpSpec d u j).target = leftGtDist d idx u - 2 ^ j ∧
        (leftJumpSpec d u j).steps = 2 ^ j)
  | 0, u, hlt => by
      simp only [leftJumpSpec, Nat.pow_zero]
      cases hg : d[u]? with
      | none =>
          have hl : dagLen d u = 1 := by
            cases u with
            | zero => rfl
            | succ m => unfold dagLen; simp [dagLenAux, hg]
          exact False.elim (by omega)
      | some g =>
          cases g with
          | sym _ =>
              have hl : dagLen d u = 1 := dagLen_sym hg
              exact False.elim (by omega)
          | cat l r =>
              dsimp only
              have hdist := leftGtDist_cat hwf idx hg
              split at hdist
              · rename_i hlt_l
                exact ⟨by constructor <;> intro _ <;> omega, fun _ => ⟨by omega, rfl⟩⟩
              · rename_i hge_l
                exact ⟨by constructor <;> intro h <;> omega, fun h => False.elim (by omega)⟩
  | j + 1, u, hlt => by
      have ih1 := leftJumpSpec_gtDist hwf hidx j u hlt
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
        show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      simp only [leftJumpSpec, composeLeft]
      have hlen_mono : ∀ (k v : Nat), dagLen d (leftJumpSpec d v k).target ≤ dagLen d v := by
        intro k v
        have inv := leftJumpSpec_invariant hwf k v
        have hl1 := dagEval_length d false v
        have hl2 := dagEval_length d false (leftJumpSpec d v k).target
        have happ := congrArg List.length inv.2.1
        rw [List.length_append, hl1, hl2] at happ
        omega
      constructor
      · constructor
        · intro hlt2
          have hlt1 : idx < dagLen d (leftJumpSpec d u j).target :=
            Nat.lt_of_lt_of_le hlt2 (hlen_mono j (leftJumpSpec d u j).target)
          have hd1 : 2 ^ j ≤ leftGtDist d idx u := ih1.1.mp hlt1
          have hrem1 := (ih1.2 hd1).1
          have hd2 : 2 ^ j ≤ leftGtDist d idx (leftJumpSpec d u j).target :=
            (leftJumpSpec_gtDist hwf hidx j (leftJumpSpec d u j).target hlt1).1.mp hlt2
          clear ih1
          omega
        · intro hge
          have hd1 : 2 ^ j ≤ leftGtDist d idx u := by clear ih1; omega
          have hlt1 : idx < dagLen d (leftJumpSpec d u j).target := ih1.1.mpr hd1
          have hrem1 := (ih1.2 hd1).1
          have hd2 : 2 ^ j ≤ leftGtDist d idx (leftJumpSpec d u j).target := by clear ih1; omega
          exact (leftJumpSpec_gtDist hwf hidx j (leftJumpSpec d u j).target hlt1).1.mpr hd2
      · intro hge
        have hd1 : 2 ^ j ≤ leftGtDist d idx u := by clear ih1; omega
        have hlt1 : idx < dagLen d (leftJumpSpec d u j).target := ih1.1.mpr hd1
        have h1 := ih1.2 hd1
        have hd2 : 2 ^ j ≤ leftGtDist d idx (leftJumpSpec d u j).target := by clear ih1; omega
        have h2 := (leftJumpSpec_gtDist hwf hidx j (leftJumpSpec d u j).target hlt1).2 hd2
        clear ih1
        exact ⟨by omega, by omega⟩

-- Loop soundness proofs (clean, short, zero case-explosion!):
theorem leftSpineToPreLeafLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j cur : Nat) (suf : RopeTree) (az : Bool) (tk pr : Nat),
      1 ≤ leftSpineLen d cur → leftSpineLen d cur ≤ 2 ^ (j + 1) →
      let (pre, suf', az', tk', pr') := leftSpineToPreLeafLoop (specOracle d) j cur suf az tk pr
      leftSpineLen d pre = 1 ∧
      dagEval d false cur ++ evalRope d false suf = dagEval d false pre ++ evalRope d false suf' ∧
      ((az = true ↔ listAllEq false (evalRope d false suf) = true) →
        (az' = true ↔ listAllEq false (evalRope d false suf') = true)) ∧
      tk' ≤ tk + j + 1 ∧
      pr' = pr + j + 1
  | 0, cur, suf, az, tk, pr, hpos, hle => by
      simp only [leftSpineToPreLeafLoop, specOracle_leftAt, specOracle_metaAt]
      have inv := leftJumpSpec_invariant hwf 0 cur
      have hsp := leftJumpSpec_spineLen hwf 0 cur
      cases hcond : ((specMeta d (leftJumpSpec d cur 0).target).isCat && decide ((leftJumpSpec d cur 0).steps > 0)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hcat' := (specMeta_isCat_iff d (leftJumpSpec d cur 0).target).mp hcond.1
          have hsp_pos : 1 ≤ leftSpineLen d (leftJumpSpec d cur 0).target := by
            rcases hcat' with ⟨l, r, hg⟩; have := leftSpineLen_cat hwf hg; omega
          have hsp1 : leftSpineLen d (leftJumpSpec d cur 0).target = leftSpineLen d cur - 1 := by
            simpa using hsp.1
          have hle2 : leftSpineLen d cur ≤ 2 := by simpa using hle
          refine ⟨by omega, ?_, ?_, by omega, by trivial⟩
          · rw [inv.2.1, List.append_assoc, ← evalRope_ropeCat]
          · intro haz
            rw [evalRope_ropeCat, listAllEq_append, Bool.and_eq_true, Bool.and_eq_true,
                haz, inv.2.2]
            exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp0 : leftSpineLen d (leftJumpSpec d cur 0).target = 0 := by
            cases hcat' : (specMeta d (leftJumpSpec d cur 0).target).isCat with
            | true =>
                have hst : (leftJumpSpec d cur 0).steps = 1 := by
                  have hsp2 := hsp.2; have hpow0 : 2 ^ 0 = 1 := rfl; omega
                have hd : decide ((leftJumpSpec d cur 0).steps > 0) = true := decide_eq_true (by omega)
                rw [hcat', hd] at hcond; cases hcond
            | false =>
                apply (leftSpineLen_eq_zero_iff hwf _).mpr
                intro l r hg
                have := (specMeta_isCat_iff d _).mpr ⟨l, r, hg⟩
                rw [hcat'] at this; cases this
          have hpow0 : 2 ^ 0 = 1 := rfl
          have hsp1 := hsp.1
          exact ⟨by omega, by trivial, fun h => h, by omega, by trivial⟩
  | j + 1, cur, suf, az, tk, pr, hpos, hle => by
      simp only [leftSpineToPreLeafLoop, specOracle_leftAt, specOracle_metaAt]
      have inv := leftJumpSpec_invariant hwf (j + 1) cur
      have hsp := leftJumpSpec_spineLen hwf (j + 1) cur
      have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        show 2 ^ (j + 1) * 2 = 2 ^ (j + 1) + 2 ^ (j + 1); omega
      cases hcond : ((specMeta d (leftJumpSpec d cur (j + 1)).target).isCat && decide ((leftJumpSpec d cur (j + 1)).steps > 0)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hcat' := (specMeta_isCat_iff d (leftJumpSpec d cur (j + 1)).target).mp hcond.1
          have hsp_pos : 1 ≤ leftSpineLen d (leftJumpSpec d cur (j + 1)).target := by
            rcases hcat' with ⟨l, r, hg⟩; have := leftSpineLen_cat hwf hg; omega
          have ih := leftSpineToPreLeafLoop_sound hwf j (leftJumpSpec d cur (j + 1)).target
            (ropeCat (leftJumpSpec d cur (j + 1)).rightSuf suf)
            (az && (leftJumpSpec d cur (j + 1)).sufAllZeros) (tk + 1) (pr + 1) hsp_pos (by omega)
          refine ⟨ih.1, ?_, ?_, by omega, by omega⟩
          · rw [inv.2.1, List.append_assoc, ← evalRope_ropeCat, ih.2.1]
          · intro haz
            apply ih.2.2.1
            rw [evalRope_ropeCat, listAllEq_append, Bool.and_eq_true, Bool.and_eq_true,
                haz, inv.2.2]
            exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp0 : leftSpineLen d (leftJumpSpec d cur (j + 1)).target = 0 := by
            cases hcat' : (specMeta d (leftJumpSpec d cur (j + 1)).target).isCat with
            | true =>
                have hst : 0 < (leftJumpSpec d cur (j + 1)).steps := by
                  have hsp2 := hsp.2; have := pow2_pos (j + 1); omega
                have hd : decide ((leftJumpSpec d cur (j + 1)).steps > 0) = true := decide_eq_true hst
                rw [hcat', hd] at hcond; cases hcond
            | false =>
                apply (leftSpineLen_eq_zero_iff hwf _).mpr
                intro l r hg
                have := (specMeta_isCat_iff d _).mpr ⟨l, r, hg⟩
                rw [hcat'] at this; cases this
          have ih := leftSpineToPreLeafLoop_sound hwf j cur suf az tk (pr + 1) hpos (by omega)
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, by omega⟩

theorem leftSpineBoundaryExec_sound {d : StringDAG Bool} (hwf : WFDAG d) {u : Nat} (hu : u < d.length) :
    let r := leftSpineBoundaryExec (specOracle d) u
    dagEval d false u = r.firstBit :: evalRope d false r.tailRope ∧
    (r.tailAllZeros = true ↔ listAllEq false (evalRope d false r.tailRope) = true) ∧
    r.cmpToOne = specCompareToOne (dagEval d false u) ∧
    r.takenHops ≤ natLog2 (dagHeight d u) + 2 ∧
    r.probes ≤ natLog2 (dagHeight d u) + 2 := by
  unfold leftSpineBoundaryExec
  simp only [specOracle_metaAt, specOracle_leftAt]
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b =>
          have hcat : (specMeta d u).isCat = false := by simp [specMeta, hg]
          have hsym : (specMeta d u).symVal = b := by simp [specMeta, hg]
          simp only [hcat, Bool.not_false, ↓reduceIte, hsym, dagEval_sym false hg, evalRope,
                     listAllEq, specCompareToOne]
          cases b <;> simp [listAllEq]
      | cat l r =>
          have hcat : (specMeta d u).isCat = true := by simp [specMeta, hg]
          have hht : (specMeta d u).height = dagHeight d u := specMeta_height_eq hu
          simp only [hcat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hht]
          have hsp_pos : 1 ≤ leftSpineLen d u := by
            have := leftSpineLen_cat hwf hg; omega
          have hsp_le : leftSpineLen d u ≤ 2 ^ (natLog2 (dagHeight d u) + 1) := by
            have h1 : leftSpineLen d u ≤ dagHeight d u := leftSpineLen_le_dagHeight d u u
            have h2 := lt_pow2_natLog2_succ (dagHeight d u)
            omega
          have hlp := leftSpineToPreLeafLoop_sound hwf (natLog2 (dagHeight d u)) u .empty true 0 0 hsp_pos hsp_le
          generalize hres : leftSpineToPreLeafLoop (specOracle d)
            (natLog2 (dagHeight d u)) u .empty true 0 0 = res at hlp ⊢
          rcases res with ⟨pre, suf, az, tk, pr⟩
          dsimp only at hlp ⊢
          have hpre_sp : leftSpineLen d pre = 1 := hlp.1
          have hev_pre : dagEval d false u = dagEval d false pre ++ evalRope d false suf := by
            simpa [evalRope] using hlp.2.1
          have haz_pre : az = true ↔ listAllEq false (evalRope d false suf) = true :=
            hlp.2.2.1 (by simp [evalRope, listAllEq])
          have hinv0 := leftJumpSpec_invariant hwf 0 pre
          have hsp0 := leftJumpSpec_spineLen hwf 0 pre
          have he0_not_cat : ∀ l' r', d[(leftJumpSpec d pre 0).target]? ≠ some (.cat l' r') :=
            (leftSpineLen_eq_zero_iff hwf _).mp (by omega)
          have hleaf_ev : dagEval d false (leftJumpSpec d pre 0).target =
              [(specMeta d (leftJumpSpec d pre 0).target).symVal] := by
            unfold specMeta
            cases hgl : d[(leftJumpSpec d pre 0).target]? with
            | none =>
                cases ht0 : (leftJumpSpec d pre 0).target with
                | zero =>
                    rw [ht0] at hgl
                    simp [dagEval, dagEvalAux, hgl, defaultMeta]
                | succ m =>
                    rw [ht0] at hgl
                    simp [dagEval, dagEvalAux, hgl, defaultMeta]
            | some gl =>
                cases gl with
                | sym b => simp [dagEval_sym false hgl]
                | cat l' r' => exact False.elim (he0_not_cat l' r' hgl)
          have hev_final : dagEval d false u =
              (specMeta d (leftJumpSpec d pre 0).target).symVal ::
              evalRope d false (ropeCat (leftJumpSpec d pre 0).rightSuf suf) := by
            rw [hev_pre, hinv0.2.1, hleaf_ev, List.append_assoc, ← evalRope_ropeCat]
            rfl
          have haz_final : (az && (leftJumpSpec d pre 0).sufAllZeros) = true ↔
              listAllEq false (evalRope d false (ropeCat (leftJumpSpec d pre 0).rightSuf suf)) = true := by
            rw [evalRope_ropeCat, listAllEq_append, Bool.and_eq_true, Bool.and_eq_true,
                haz_pre, hinv0.2.2]
            exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
          have hcmp : (if !(specMeta d (leftJumpSpec d pre 0).target).symVal then Ordering.lt
                       else if az && (leftJumpSpec d pre 0).sufAllZeros then Ordering.eq else Ordering.gt) =
              specCompareToOne (dagEval d false u) := by
            rw [hev_final]
            cases hb : (specMeta d (leftJumpSpec d pre 0).target).symVal with
            | false => simp [specCompareToOne]
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, specCompareToOne]
                cases ha : (az && (leftJumpSpec d pre 0).sufAllZeros) with
                | true =>
                    have ht := haz_final.mp ha
                    simp [ht]
                | false =>
                    cases hf : listAllEq false (evalRope d false (ropeCat (leftJumpSpec d pre 0).rightSuf suf)) with
                    | false => rfl
                    | true =>
                        have := haz_final.mpr hf
                        rw [ha] at this; cases this
          exact ⟨hev_final, haz_final, hcmp, by omega, by omega⟩

theorem rightSpineToPreLeafLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j cur : Nat) (pref : RopeTree) (tk pr : Nat),
      1 ≤ rightSpineLen d cur → rightSpineLen d cur ≤ 2 ^ (j + 1) →
      let (pre, pref', tk', pr') := rightSpineToPreLeafLoop (specOracle d) j cur pref tk pr
      rightSpineLen d pre = 1 ∧
      evalRope d false pref ++ dagEval d false cur = evalRope d false pref' ++ dagEval d false pre ∧
      tk' ≤ tk + j + 1 ∧
      pr' = pr + j + 1
  | 0, cur, pref, tk, pr, hpos, hle => by
      simp only [rightSpineToPreLeafLoop, specOracle_rightAt, specOracle_metaAt]
      have inv := rightJumpSpec_invariant hwf 0 cur
      have hsp := rightJumpSpec_spineLen hwf 0 cur
      cases hcond : ((specMeta d (rightJumpSpec d cur 0).target).isCat && decide ((rightJumpSpec d cur 0).steps > 0)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hcat' := (specMeta_isCat_iff d (rightJumpSpec d cur 0).target).mp hcond.1
          have hsp_pos : 1 ≤ rightSpineLen d (rightJumpSpec d cur 0).target := by
            rcases hcat' with ⟨l, r, hg⟩; have := rightSpineLen_cat hwf hg; omega
          have hsp1 : rightSpineLen d (rightJumpSpec d cur 0).target = rightSpineLen d cur - 1 := by
            simpa using hsp.1
          have hle2 : rightSpineLen d cur ≤ 2 := by simpa using hle
          refine ⟨by omega, ?_, by omega, by trivial⟩
          rw [inv, ← List.append_assoc, ← evalRope_ropeCat]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp0 : rightSpineLen d (rightJumpSpec d cur 0).target = 0 := by
            cases hcat' : (specMeta d (rightJumpSpec d cur 0).target).isCat with
            | true =>
                have hst : (rightJumpSpec d cur 0).steps = 1 := by
                  have hsp2 := hsp.2; have hpow0 : 2 ^ 0 = 1 := rfl; omega
                have hd : decide ((rightJumpSpec d cur 0).steps > 0) = true := decide_eq_true (by omega)
                rw [hcat', hd] at hcond; cases hcond
            | false =>
                apply (rightSpineLen_eq_zero_iff hwf _).mpr
                intro l r hg
                have := (specMeta_isCat_iff d _).mpr ⟨l, r, hg⟩
                rw [hcat'] at this; cases this
          have hpow0 : 2 ^ 0 = 1 := rfl
          have hsp1 := hsp.1
          exact ⟨by omega, by trivial, by omega, by trivial⟩
  | j + 1, cur, pref, tk, pr, hpos, hle => by
      simp only [rightSpineToPreLeafLoop, specOracle_rightAt, specOracle_metaAt]
      have inv := rightJumpSpec_invariant hwf (j + 1) cur
      have hsp := rightJumpSpec_spineLen hwf (j + 1) cur
      have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        show 2 ^ (j + 1) * 2 = 2 ^ (j + 1) + 2 ^ (j + 1); omega
      cases hcond : ((specMeta d (rightJumpSpec d cur (j + 1)).target).isCat && decide ((rightJumpSpec d cur (j + 1)).steps > 0)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hcat' := (specMeta_isCat_iff d (rightJumpSpec d cur (j + 1)).target).mp hcond.1
          have hsp_pos : 1 ≤ rightSpineLen d (rightJumpSpec d cur (j + 1)).target := by
            rcases hcat' with ⟨l, r, hg⟩; have := rightSpineLen_cat hwf hg; omega
          have ih := rightSpineToPreLeafLoop_sound hwf j (rightJumpSpec d cur (j + 1)).target
            (ropeCat pref (rightJumpSpec d cur (j + 1)).leftPref) (tk + 1) (pr + 1) hsp_pos (by omega)
          refine ⟨ih.1, ?_, by omega, by omega⟩
          rw [inv, ← List.append_assoc, ← evalRope_ropeCat, ih.2.1]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp0 : rightSpineLen d (rightJumpSpec d cur (j + 1)).target = 0 := by
            cases hcat' : (specMeta d (rightJumpSpec d cur (j + 1)).target).isCat with
            | true =>
                have hst : 0 < (rightJumpSpec d cur (j + 1)).steps := by
                  have hsp2 := hsp.2; have := pow2_pos (j + 1); omega
                have hd : decide ((rightJumpSpec d cur (j + 1)).steps > 0) = true := decide_eq_true hst
                rw [hcat', hd] at hcond; cases hcond
            | false =>
                apply (rightSpineLen_eq_zero_iff hwf _).mpr
                intro l r hg
                have := (specMeta_isCat_iff d _).mpr ⟨l, r, hg⟩
                rw [hcat'] at this; cases this
          have ih := rightSpineToPreLeafLoop_sound hwf j cur pref tk (pr + 1) hpos (by omega)
          exact ⟨ih.1, ih.2.1, by omega, by omega⟩

theorem rightSpineBoundaryExec_sound {d : StringDAG Bool} (hwf : WFDAG d) {u : Nat} (hu : u < d.length) :
    let r := rightSpineBoundaryExec (specOracle d) u
    dagEval d false u = evalRope d false r.initRope ++ [r.lastBit] ∧
    r.takenHops ≤ natLog2 (dagHeight d u) + 2 ∧
    r.probes ≤ natLog2 (dagHeight d u) + 2 := by
  unfold rightSpineBoundaryExec
  simp only [specOracle_metaAt, specOracle_rightAt]
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b =>
          have hcat : (specMeta d u).isCat = false := by simp [specMeta, hg]
          have hsym : (specMeta d u).symVal = b := by simp [specMeta, hg]
          simp [hcat, hsym, dagEval_sym false hg, evalRope]
      | cat l r =>
          have hcat : (specMeta d u).isCat = true := by simp [specMeta, hg]
          have hht : (specMeta d u).height = dagHeight d u := specMeta_height_eq hu
          simp only [hcat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hht]
          have hsp_pos : 1 ≤ rightSpineLen d u := by have := rightSpineLen_cat hwf hg; omega
          have hsp_le : rightSpineLen d u ≤ 2 ^ (natLog2 (dagHeight d u) + 1) := by
            have h1 : rightSpineLen d u ≤ dagHeight d u := rightSpineLen_le_dagHeight d u u
            have h2 := lt_pow2_natLog2_succ (dagHeight d u)
            omega
          have hlp := rightSpineToPreLeafLoop_sound hwf (natLog2 (dagHeight d u)) u .empty 0 0 hsp_pos hsp_le
          generalize hres : rightSpineToPreLeafLoop (specOracle d)
            (natLog2 (dagHeight d u)) u .empty 0 0 = res at hlp ⊢
          rcases res with ⟨pre, pref, tk, pr⟩
          dsimp only at hlp ⊢
          have hpre_sp : rightSpineLen d pre = 1 := hlp.1
          have hev_pre : dagEval d false u = evalRope d false pref ++ dagEval d false pre := by
            simpa [evalRope] using hlp.2.1
          have hinv0 := rightJumpSpec_invariant hwf 0 pre
          have hsp0 := rightJumpSpec_spineLen hwf 0 pre
          have he0_not_cat : ∀ l' r', d[(rightJumpSpec d pre 0).target]? ≠ some (.cat l' r') :=
            (rightSpineLen_eq_zero_iff hwf _).mp (by omega)
          have hleaf_ev : dagEval d false (rightJumpSpec d pre 0).target =
              [(specMeta d (rightJumpSpec d pre 0).target).symVal] := by
            unfold specMeta
            cases hgl : d[(rightJumpSpec d pre 0).target]? with
            | none =>
                cases ht0 : (rightJumpSpec d pre 0).target with
                | zero =>
                    rw [ht0] at hgl
                    simp [dagEval, dagEvalAux, hgl, defaultMeta]
                | succ m =>
                    rw [ht0] at hgl
                    simp [dagEval, dagEvalAux, hgl, defaultMeta]
            | some gl =>
                cases gl with
                | sym b => simp [dagEval_sym false hgl]
                | cat l' r' => exact False.elim (he0_not_cat l' r' hgl)
          refine ⟨?_, by omega, by omega⟩
          rw [hev_pre, hinv0, hleaf_ev, ← List.append_assoc, ← evalRope_ropeCat]

theorem lastZeroToPreLeafLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j cur : Nat) (pref : RopeTree) (drp tk pr : Nat),
      dagAllOnes d cur = false →
      1 ≤ lastZeroSpineLen d cur → lastZeroSpineLen d cur ≤ 2 ^ (j + 1) →
      let (pre, pref', drp', tk', pr') := lastZeroToPreLeafLoop (specOracle d) j cur pref drp tk pr
      dagAllOnes d pre = false ∧
      lastZeroSpineLen d pre = 1 ∧
      evalRope d false pref ++ dagEval d false cur ++ repeatSym true drp =
        evalRope d false pref' ++ dagEval d false pre ++ repeatSym true drp' ∧
      tk' ≤ tk + j + 1 ∧
      pr' = pr + j + 1
  | 0, cur, pref, drp, tk, pr, hnot1, hpos, hle => by
      simp only [lastZeroToPreLeafLoop, specOracle_lastZeroAt, specOracle_metaAt]
      have inv := lastZeroJumpSpec_invariant hwf 0 cur hnot1
      have hsp := lastZeroJumpSpec_spineLen hwf 0 cur
      cases hcond : ((specMeta d (lastZeroJumpSpec d cur 0).target).isCat && decide ((lastZeroJumpSpec d cur 0).steps > 0)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hcat' := (specMeta_isCat_iff d (lastZeroJumpSpec d cur 0).target).mp hcond.1
          have hsp_pos : 1 ≤ lastZeroSpineLen d (lastZeroJumpSpec d cur 0).target := by
            rcases hcat' with ⟨l, r, hg⟩; have := lastZeroSpineLen_cat hwf hg; split at this <;> omega
          have hsp1 : lastZeroSpineLen d (lastZeroJumpSpec d cur 0).target = lastZeroSpineLen d cur - 1 := by
            simpa using hsp.1
          have hle2 : lastZeroSpineLen d cur ≤ 2 := by simpa using hle
          refine ⟨inv.1, by omega, ?_, by omega, by trivial⟩
          rw [inv.2, evalRope_ropeCat, Nat.add_comm drp (lastZeroJumpSpec d cur 0).droppedOnes,
              ← repeatSym_append]
          simp [List.append_assoc]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp0 : lastZeroSpineLen d (lastZeroJumpSpec d cur 0).target = 0 := by
            cases hcat' : (specMeta d (lastZeroJumpSpec d cur 0).target).isCat with
            | true =>
                have hst : (lastZeroJumpSpec d cur 0).steps = 1 := by
                  have hsp2 := hsp.2; have hpow0 : 2 ^ 0 = 1 := rfl; omega
                have hd : decide ((lastZeroJumpSpec d cur 0).steps > 0) = true := decide_eq_true (by omega)
                rw [hcat', hd] at hcond; cases hcond
            | false =>
                apply (lastZeroSpineLen_eq_zero_iff hwf _).mpr
                intro l r hg
                have := (specMeta_isCat_iff d _).mpr ⟨l, r, hg⟩
                rw [hcat'] at this; cases this
          have hpow0 : 2 ^ 0 = 1 := rfl
          have hsp1 := hsp.1
          exact ⟨hnot1, by omega, by trivial, by omega, by trivial⟩
  | j + 1, cur, pref, drp, tk, pr, hnot1, hpos, hle => by
      simp only [lastZeroToPreLeafLoop, specOracle_lastZeroAt, specOracle_metaAt]
      have inv := lastZeroJumpSpec_invariant hwf (j + 1) cur hnot1
      have hsp := lastZeroJumpSpec_spineLen hwf (j + 1) cur
      have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        show 2 ^ (j + 1) * 2 = 2 ^ (j + 1) + 2 ^ (j + 1); omega
      cases hcond : ((specMeta d (lastZeroJumpSpec d cur (j + 1)).target).isCat && decide ((lastZeroJumpSpec d cur (j + 1)).steps > 0)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hcat' := (specMeta_isCat_iff d (lastZeroJumpSpec d cur (j + 1)).target).mp hcond.1
          have hsp_pos : 1 ≤ lastZeroSpineLen d (lastZeroJumpSpec d cur (j + 1)).target := by
            rcases hcat' with ⟨l, r, hg⟩; have := lastZeroSpineLen_cat hwf hg; split at this <;> omega
          have ih := lastZeroToPreLeafLoop_sound hwf j (lastZeroJumpSpec d cur (j + 1)).target
            (ropeCat pref (lastZeroJumpSpec d cur (j + 1)).prefRope)
            (drp + (lastZeroJumpSpec d cur (j + 1)).droppedOnes) (tk + 1) (pr + 1) inv.1 hsp_pos (by omega)
          refine ⟨ih.1, ih.2.1, ?_, by omega, by omega⟩
          rw [← ih.2.2.1, inv.2, evalRope_ropeCat, Nat.add_comm drp (lastZeroJumpSpec d cur (j + 1)).droppedOnes,
              ← repeatSym_append]
          simp [List.append_assoc]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsp0 : lastZeroSpineLen d (lastZeroJumpSpec d cur (j + 1)).target = 0 := by
            cases hcat' : (specMeta d (lastZeroJumpSpec d cur (j + 1)).target).isCat with
            | true =>
                have hst : 0 < (lastZeroJumpSpec d cur (j + 1)).steps := by
                  have hsp2 := hsp.2; have := pow2_pos (j + 1); omega
                have hd : decide ((lastZeroJumpSpec d cur (j + 1)).steps > 0) = true := decide_eq_true hst
                rw [hcat', hd] at hcond; cases hcond
            | false =>
                apply (lastZeroSpineLen_eq_zero_iff hwf _).mpr
                intro l r hg
                have := (specMeta_isCat_iff d _).mpr ⟨l, r, hg⟩
                rw [hcat'] at this; cases this
          have ih := lastZeroToPreLeafLoop_sound hwf j cur pref drp tk (pr + 1) hnot1 hpos (by omega)
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, by omega⟩

theorem stripTrailingOnesExec_sound {d : StringDAG Bool} (hwf : WFDAG d) {u : Nat} (hu : u < d.length) :
    let r := stripTrailingOnesExec (specOracle d) u
    dagEval d false u = evalRope d false r.strippedRope ++ repeatSym true r.droppedOnes ∧
    r.droppedOnes = specTrailingOnes (dagEval d false u) ∧
    (dagAllOnes d u = true → evalRope d false r.strippedRope = []) ∧
    (dagAllOnes d u = false → ∃ p, evalRope d false r.strippedRope = p ++ [false]) ∧
    r.takenHops ≤ natLog2 (dagHeight d u) + 2 ∧
    r.probes ≤ natLog2 (dagHeight d u) + 2 := by
  unfold stripTrailingOnesExec
  simp only [specOracle_metaAt, specOracle_lastZeroAt]
  have ho : (specMeta d u).allOnes = dagAllOnes d u := specMeta_allOnes_eq hu
  have hl : (specMeta d u).len = dagLen d u := specMeta_len_eq hu
  have hht : (specMeta d u).height = dagHeight d u := specMeta_height_eq hu
  cases ha1 : dagAllOnes d u with
  | true =>
      simp only [ho, ha1, ↓reduceIte, hl, evalRope, List.nil_append]
      have hev : dagEval d false u = repeatSym true (dagLen d u) := (dagAllOnes_iff d u).mp ha1
      have htr : specTrailingOnes (dagEval d false u) = dagLen d u := by
        rw [hev, specTrailingOnes_repeatSym_true]
      exact ⟨hev, htr.symm, fun _ => True.intro, (fun h => by cases h), Nat.zero_le _, Nat.zero_le _⟩
  | false =>
      simp only [ho, ha1, Bool.false_eq_true, ↓reduceIte, hht]
      cases hg : d[u]? with
      | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
      | some g =>
          cases g with
          | sym b =>
              have hcat : (specMeta d u).isCat = false := by simp [specMeta, hg]
              have hb : b = false := by
                have := dagAllOnes_sym hg; rw [ha1] at this; exact this.symm
              subst hb
              simp only [hcat, Bool.not_false, ↓reduceIte, evalRope, dagEval_sym false hg,
                         repeatSym, List.append_nil, specTrailingOnes, listAllEq]
              exact ⟨True.intro, rfl, (fun h => by cases h), fun _ => ⟨[], rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
          | cat l r =>
              have hcat : (specMeta d u).isCat = true := by simp [specMeta, hg]
              simp only [hcat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hsp_pos : 1 ≤ lastZeroSpineLen d u := by
                have := lastZeroSpineLen_cat hwf hg; split at this <;> omega
              have hsp_le : lastZeroSpineLen d u ≤ 2 ^ (natLog2 (dagHeight d u) + 1) := by
                have h1 : lastZeroSpineLen d u ≤ dagHeight d u := lastZeroSpineLen_le_dagHeight d u u
                have h2 := lt_pow2_natLog2_succ (dagHeight d u)
                omega
              have hlp := lastZeroToPreLeafLoop_sound hwf (natLog2 (dagHeight d u)) u .empty 0 0 0
                ha1 hsp_pos hsp_le
              generalize hres : lastZeroToPreLeafLoop (specOracle d)
                (natLog2 (dagHeight d u)) u .empty 0 0 0 = res at hlp ⊢
              rcases res with ⟨pre, pref, drp, tk, pr⟩
              dsimp only at hlp ⊢
              have hpre_not1 : dagAllOnes d pre = false := hlp.1
              have hpre_sp : lastZeroSpineLen d pre = 1 := hlp.2.1
              have hinv0 := lastZeroJumpSpec_invariant hwf 0 pre hpre_not1
              have hsp0 := lastZeroJumpSpec_spineLen hwf 0 pre
              have he0_not_cat : ∀ l' r', d[(lastZeroJumpSpec d pre 0).target]? ≠ some (.cat l' r') :=
                (lastZeroSpineLen_eq_zero_iff hwf _).mp (by omega)
              have he0_ev : dagEval d false (lastZeroJumpSpec d pre 0).target = [false] := by
                cases hgl : d[(lastZeroJumpSpec d pre 0).target]? with
                | none =>
                    cases ht0 : (lastZeroJumpSpec d pre 0).target with
                    | zero =>
                        rw [ht0] at hgl
                        simp [dagEval, dagEvalAux, hgl]
                    | succ m =>
                        rw [ht0] at hgl
                        simp [dagEval, dagEvalAux, hgl]
                | some gl =>
                    cases gl with
                    | sym b =>
                        have hb : b = false := by
                          have h1 := dagAllOnes_sym hgl
                          rw [hinv0.1] at h1; exact h1.symm
                        subst hb
                        exact dagEval_sym false hgl
                    | cat l' r' => exact False.elim (he0_not_cat l' r' hgl)
              have hev_final : dagEval d false u =
                  evalRope d false (ropeCat (ropeCat pref (lastZeroJumpSpec d pre 0).prefRope)
                    (.gate (lastZeroJumpSpec d pre 0).target)) ++
                  repeatSym true (drp + (lastZeroJumpSpec d pre 0).droppedOnes) := by
                have h1 : dagEval d false u =
                    evalRope d false pref ++ dagEval d false pre ++ repeatSym true drp := by
                  simpa [evalRope, repeatSym] using hlp.2.2.1
                rw [h1, hinv0.2, evalRope_ropeCat, evalRope_ropeCat, evalRope,
                    Nat.add_comm drp (lastZeroJumpSpec d pre 0).droppedOnes, ← repeatSym_append]
                simp [List.append_assoc]
              have hends_false : evalRope d false (ropeCat (ropeCat pref (lastZeroJumpSpec d pre 0).prefRope)
                    (.gate (lastZeroJumpSpec d pre 0).target)) =
                  evalRope d false (ropeCat pref (lastZeroJumpSpec d pre 0).prefRope) ++ [false] := by
                rw [evalRope_ropeCat, evalRope, he0_ev]
              have htr : drp + (lastZeroJumpSpec d pre 0).droppedOnes = specTrailingOnes (dagEval d false u) := by
                rw [hev_final, hends_false, specTrailingOnes_of_last_false]
              exact ⟨hev_final, htr, (fun h => by cases h),
                     fun _ => ⟨evalRope d false (ropeCat pref (lastZeroJumpSpec d pre 0).prefRope), hends_false⟩,
                     by omega, by omega⟩

-- Soundness of `leftSpineDescendGtLoop` and `leftSpineSplitExec` (`popFront k` on ANY DAG!):
theorem leftSpineDescendGtLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) {idx : Nat} (hidx : 1 ≤ idx) :
    ∀ (j cur : Nat) (suf : RopeTree) (tk pr : Nat),
      cur < d.length → idx < dagLen d cur → leftGtDist d idx cur < 2 ^ (j + 1) →
      let (v, suf', tk', pr') := leftSpineDescendGtLoop (specOracle d) idx j cur suf tk pr
      v < d.length ∧ idx < dagLen d v ∧ leftGtDist d idx v = 0 ∧
      dagEval d false cur ++ evalRope d false suf = dagEval d false v ++ evalRope d false suf' ∧
      tk' ≤ tk + j + 1 ∧ pr' = pr + j + 1
  | 0, cur, suf, tk, pr, hcur, hlt, hdist => by
      simp only [leftSpineDescendGtLoop, specOracle_leftAt, specOracle_metaAt]
      have hgt := leftJumpSpec_gtDist hwf hidx 0 cur hlt
      have inv := leftJumpSpec_invariant hwf 0 cur
      have ht_lt : (leftJumpSpec d cur 0).target < d.length :=
        Nat.lt_of_le_of_lt (leftJumpSpec_target_le hwf 0 cur) hcur
      have hmlen : (specMeta d (leftJumpSpec d cur 0).target).len = dagLen d (leftJumpSpec d cur 0).target :=
        specMeta_len_eq ht_lt
      cases hcond : (decide ((leftJumpSpec d cur 0).steps > 0) &&
                     decide (idx < (specMeta d (leftJumpSpec d cur 0).target).len)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hmlen] at hcond
          have hd1 : 1 ≤ leftGtDist d idx cur := by simpa using hgt.1.mp hcond.2
          have hrem : leftGtDist d idx (leftJumpSpec d cur 0).target = leftGtDist d idx cur - 1 := by
            simpa using (hgt.2 hd1).1
          have hdist2 : leftGtDist d idx cur < 2 := by simpa using hdist
          refine ⟨ht_lt, hcond.2, by omega, ?_, by omega, by trivial⟩
          rw [inv.2.1, List.append_assoc, ← evalRope_ropeCat]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hd0 : leftGtDist d idx cur = 0 := by
            match Nat.eq_zero_or_pos (leftGtDist d idx cur) with
            | Or.inl hz => exact hz
            | Or.inr hp =>
                have h1 : 2 ^ 0 ≤ leftGtDist d idx cur := hp
                have hlt' : idx < dagLen d (leftJumpSpec d cur 0).target := hgt.1.mpr h1
                have hst : (leftJumpSpec d cur 0).steps = 1 := by
                  have h2 := (hgt.2 h1).2; exact h2
                have ht1 : decide ((leftJumpSpec d cur 0).steps > 0) = true := decide_eq_true (by omega)
                have ht2 : decide (idx < (specMeta d (leftJumpSpec d cur 0).target).len) = true := by
                  rw [hmlen]; exact decide_eq_true hlt'
                rw [ht1, ht2] at hcond; cases hcond
          exact ⟨hcur, hlt, hd0, by trivial, by omega, by trivial⟩
  | j + 1, cur, suf, tk, pr, hcur, hlt, hdist => by
      simp only [leftSpineDescendGtLoop, specOracle_leftAt, specOracle_metaAt]
      have hgt := leftJumpSpec_gtDist hwf hidx (j + 1) cur hlt
      have inv := leftJumpSpec_invariant hwf (j + 1) cur
      have ht_lt : (leftJumpSpec d cur (j + 1)).target < d.length :=
        Nat.lt_of_le_of_lt (leftJumpSpec_target_le hwf (j + 1) cur) hcur
      have hmlen : (specMeta d (leftJumpSpec d cur (j + 1)).target).len =
          dagLen d (leftJumpSpec d cur (j + 1)).target := specMeta_len_eq ht_lt
      have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        show 2 ^ (j + 1) * 2 = 2 ^ (j + 1) + 2 ^ (j + 1); omega
      cases hcond : (decide ((leftJumpSpec d cur (j + 1)).steps > 0) &&
                     decide (idx < (specMeta d (leftJumpSpec d cur (j + 1)).target).len)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hmlen] at hcond
          have hd : 2 ^ (j + 1) ≤ leftGtDist d idx cur := hgt.1.mp hcond.2
          have hrem := (hgt.2 hd).1
          have ih := leftSpineDescendGtLoop_sound hwf hidx j (leftJumpSpec d cur (j + 1)).target
            (ropeCat (leftJumpSpec d cur (j + 1)).rightSuf suf) (tk + 1) (pr + 1) ht_lt hcond.2 (by omega)
          refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_, by omega, by omega⟩
          rw [inv.2.1, List.append_assoc, ← evalRope_ropeCat, ih.2.2.2.1]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hd_lt : leftGtDist d idx cur < 2 ^ (j + 1) := by
            match Nat.lt_or_ge (leftGtDist d idx cur) (2 ^ (j + 1)) with
            | Or.inl h => exact h
            | Or.inr hge =>
                have hlt' : idx < dagLen d (leftJumpSpec d cur (j + 1)).target := hgt.1.mpr hge
                have hst : (leftJumpSpec d cur (j + 1)).steps = 2 ^ (j + 1) := (hgt.2 hge).2
                have hp : 0 < (leftJumpSpec d cur (j + 1)).steps := by have := pow2_pos (j + 1); omega
                have ht1 : decide ((leftJumpSpec d cur (j + 1)).steps > 0) = true := decide_eq_true hp
                have ht2 : decide (idx < (specMeta d (leftJumpSpec d cur (j + 1)).target).len) = true := by
                  rw [hmlen]; exact decide_eq_true hlt'
                rw [ht1, ht2] at hcond; cases hcond
          have ih := leftSpineDescendGtLoop_sound hwf hidx j cur suf tk (pr + 1) hcur hlt hd_lt
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, by omega, by omega⟩

theorem leftSpineSplitLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (fuel cur rem : Nat) (accL accR : RopeTree) (tk pr sw : Nat),
      cur < d.length → rem ≤ fuel → rem ≤ dagLen d cur →
      let res := leftSpineSplitLoop (specOracle d) fuel cur rem accL accR tk pr sw
      evalRope d false res.leftRope ++ evalRope d false res.rightRope =
        evalRope d false accL ++ dagEval d false cur ++ evalRope d false accR ∧
      (evalRope d false res.leftRope).length = (evalRope d false accL).length + rem ∧
      res.rightSwitches ≤ sw + rem ∧
      res.takenHops ≤ tk + rem * (natLog2 d.length + 2) ∧
      res.probes ≤ pr + rem * (natLog2 d.length + 1)
  | 0, cur, rem, accL, accR, tk, pr, sw, _, hrf, _ => by
      have hr0 : rem = 0 := by omega
      subst hr0
      simp only [leftSpineSplitLoop, evalRope_ropeCat, evalRope]
      refine ⟨by simp [List.append_assoc], by omega, Nat.le_refl _, by omega, by omega⟩
  | fuel + 1, cur, rem, accL, accR, tk, pr, sw, hcur, hrf, hrle => by
      unfold leftSpineSplitLoop
      simp only [specOracle_metaAt]
      cases hrem0 : decide (rem = 0) with
      | true =>
          have hr0 : rem = 0 := of_decide_eq_true hrem0
          subst hr0
          simp only [↓reduceIte, evalRope_ropeCat, evalRope]
          exact ⟨by simp [List.append_assoc], by omega, Nat.le_refl _, by omega, by omega⟩
      | false =>
          have hrpos : 1 ≤ rem := by
            have hne : rem ≠ 0 := of_decide_eq_false hrem0; omega
          have hne0 : ¬ (rem = 0) := by omega
          simp only [hne0, ↓reduceIte]
          have hmlen : (specMeta d cur).len = dagLen d cur := specMeta_len_eq hcur
          rw [hmlen]
          cases hreq : decide (rem = dagLen d cur) with
          | true =>
              have heq : rem = dagLen d cur := of_decide_eq_true hreq
              simp only [heq, ↓reduceIte, evalRope_ropeCat, evalRope, List.length_append, dagEval_length]
              exact ⟨True.intro, True.intro, by omega, by omega, by omega⟩
          | false =>
              have hne_len : ¬ (rem = dagLen d cur) := of_decide_eq_false hreq
              simp only [hne_len, ↓reduceIte]
              have hrem_lt : rem < dagLen d cur := by omega
              have hcur_cat : (specMeta d cur).isCat = true := by
                cases hg : d[cur]? with
                | none => rw [List.getElem?_eq_getElem hcur] at hg; cases hg
                | some g =>
                    cases g with
                    | sym b => have := dagLen_sym hg; exact False.elim (by omega)
                    | cat l r => simp [specMeta, hg]
              have hht_cur : (specMeta d cur).height = dagHeight d cur := specMeta_height_eq hcur
              simp only [hcur_cat, ↓reduceIte, hht_cur]
              have hdist_lt : leftGtDist d rem cur < 2 ^ (natLog2 (dagHeight d cur) + 1) := by
                have h1 : leftGtDist d rem cur ≤ dagHeight d cur := leftGtDist_le_dagHeight d rem cur cur
                have h2 := lt_pow2_natLog2_succ (dagHeight d cur)
                omega
              have hdesc := leftSpineDescendGtLoop_sound hwf hrpos (natLog2 (dagHeight d cur)) cur accR tk pr
                hcur hrem_lt hdist_lt
              generalize hdr : leftSpineDescendGtLoop (specOracle d)
                rem (natLog2 (dagHeight d cur)) cur accR tk pr = dr at hdesc ⊢
              rcases dr with ⟨v, accR', tk', pr'⟩
              dsimp only at hdesc ⊢
              have hv_lt : v < d.length := hdesc.1
              have hrem_lt_v : rem < dagLen d v := hdesc.2.1
              have hdist0 : leftGtDist d rem v = 0 := hdesc.2.2.1
              cases hgv : d[v]? with
              | none => rw [List.getElem?_eq_getElem hv_lt] at hgv; cases hgv
              | some gv =>
                  cases gv with
                  | sym b => have := dagLen_sym hgv; exact False.elim (by omega)
                  | cat l r =>
                      have hwf_v := hwf v (.cat l r) hgv
                      simp only [WFGate] at hwf_v
                      have hl_lt : l < d.length := by omega
                      have hr_lt : r < d.length := by omega
                      have hml_id : (specMeta d v).leftId = l := by simp [specMeta, hgv]
                      have hmr_id : (specMeta d v).rightId = r := by simp [specMeta, hgv]
                      have hml_len : (specMeta d l).len = dagLen d l := specMeta_len_eq hl_lt
                      have hlen_v : dagLen d v = dagLen d l + dagLen d r := dagLen_cat hwf hgv
                      have hdist_v := leftGtDist_cat hwf rem hgv
                      rw [hdist0] at hdist_v
                      have hl_le_rem : dagLen d l ≤ rem := by
                        match Nat.lt_or_ge rem (dagLen d l) with
                        | Or.inl hbad => simp only [hbad, ↓reduceIte] at hdist_v; exact False.elim (by omega)
                        | Or.inr hok => exact hok
                      have hl_pos : 1 ≤ dagLen d l := dagLen_pos d l
                      have hrem'_le_f : rem - dagLen d l ≤ fuel := by omega
                      have hrem'_le_r : rem - dagLen d l ≤ dagLen d r := by omega
                      simp only [hml_id, hmr_id, hml_len]
                      have ih := leftSpineSplitLoop_sound hwf fuel r (rem - dagLen d l)
                        (ropeCat accL (.gate l)) accR' (tk' + 1) pr' (sw + 1)
                        hr_lt hrem'_le_f hrem'_le_r
                      have hlog_le : natLog2 (dagHeight d cur) ≤ natLog2 d.length :=
                        natLog2_mono (Nat.le_of_lt (dagHeight_lt_size d hcur))
                      have htk_step : tk' + 1 ≤ tk + (natLog2 d.length + 2) := by
                        have := hdesc.2.2.2.2.1; omega
                      have hpr_step : pr' ≤ pr + (natLog2 d.length + 1) := by
                        have := hdesc.2.2.2.2.2; omega
                      have hmul1 : (rem - dagLen d l) * (natLog2 d.length + 2) + (natLog2 d.length + 2) ≤
                          rem * (natLog2 d.length + 2) := by
                        have hsub : (rem - dagLen d l) + 1 ≤ rem := by omega
                        calc
                          (rem - dagLen d l) * (natLog2 d.length + 2) + (natLog2 d.length + 2)
                              = ((rem - dagLen d l) + 1) * (natLog2 d.length + 2) := (Nat.succ_mul _ _).symm
                          _ ≤ rem * (natLog2 d.length + 2) := Nat.mul_le_mul_right _ hsub
                      have hmul2 : (rem - dagLen d l) * (natLog2 d.length + 1) + (natLog2 d.length + 1) ≤
                          rem * (natLog2 d.length + 1) := by
                        have hsub : (rem - dagLen d l) + 1 ≤ rem := by omega
                        calc
                          (rem - dagLen d l) * (natLog2 d.length + 1) + (natLog2 d.length + 1)
                              = ((rem - dagLen d l) + 1) * (natLog2 d.length + 1) := (Nat.succ_mul _ _).symm
                          _ ≤ rem * (natLog2 d.length + 1) := Nat.mul_le_mul_right _ hsub
                      refine ⟨?_, ?_, by omega, by omega, by omega⟩
                      · rw [ih.1, evalRope_ropeCat, evalRope, List.append_assoc, List.append_assoc,
                            ← List.append_assoc (dagEval d false l), ← dagEval_cat hwf false hgv,
                            ← hdesc.2.2.2.1]
                        simp [List.append_assoc]
                      · rw [ih.2.1, evalRope_ropeCat, evalRope, List.length_append, dagEval_length]
                        omega

theorem list_take_drop_of_append {α : Type} {xs ys zs : List α} {k : Nat}
    (happ : xs ++ ys = zs) (hlen : xs.length = k) :
    xs = zs.take k ∧ ys = zs.drop k := by
  subst happ
  subst hlen
  exact ⟨by simp, by simp⟩

theorem leftSpineSplitExec_sound {d : StringDAG Bool} (hwf : WFDAG d) {u k : Nat}
    (hu : u < d.length) (hk : k ≤ dagLen d u) :
    let res := leftSpineSplitExec (specOracle d) u k
    evalRope d false res.leftRope = (dagEval d false u).take k ∧
    evalRope d false res.rightRope = (dagEval d false u).drop k ∧
    evalRope d false res.leftRope ++ evalRope d false res.rightRope = dagEval d false u ∧
    res.rightSwitches ≤ k ∧
    res.takenHops ≤ k * (natLog2 d.length + 2) ∧
    res.probes ≤ k * (natLog2 d.length + 1) := by
  unfold leftSpineSplitExec
  have h := leftSpineSplitLoop_sound hwf k u k .empty .empty 0 0 0 hu (Nat.le_refl k) hk
  simp only [evalRope, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at h
  have htd := list_take_drop_of_append h.1 h.2.1
  exact ⟨htd.1, htd.2, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **HEADLINE THEOREM 1 (`theorem_leftSpine_and_popFront_ologD_on_any_DAG`)**:
    On ANY well-formed binary string DAG `d` of size `|D|` and arbitrary height `H ≤ |D|`
    (even with exponential expanded length `M = 2^{Theta(|D|)}` and `H_pow = Theta(|D|)`!),
    binary lifting over the left, right, and trailing-ones spines executes ALL Thompson-`F`
    boundary operations with exact soundness and `O(log |D|)` pointer hops (`O(k * log |D|)`
    for `popFront k`), completely independent of height `H` and expanded length `M`:
      1. `leftmostBit`, `popFront 1`, and `compareToOne`: `<= natLog2 |D| + 2` hops;
      2. `rightmostBit` and `popBack 1`: `<= natLog2 |D| + 2` hops;
      3. `stripTrailingOnes` (exact stripped prefix ending in `0` + exact dropped count):
         `<= natLog2 |D| + 2` hops;
      4. `leftSpineSplit` / `popFront k` (`eval.take k` & `eval.drop k`):
         `<= k * (natLog2 |D| + 2)` hops (`<= k` right switches). -/
theorem theorem_leftSpine_and_popFront_ologD_on_any_DAG
    {d : StringDAG Bool} (hwf : WFDAG d) {u : Nat} (hu : u < d.length) :
    let lb := leftSpineBoundaryExec (specOracle d) u
    let rb := rightSpineBoundaryExec (specOracle d) u
    let st := stripTrailingOnesExec (specOracle d) u
    (dagEval d false u = lb.firstBit :: evalRope d false lb.tailRope ∧
     lb.cmpToOne = specCompareToOne (dagEval d false u) ∧
     lb.takenHops ≤ natLog2 d.length + 2 ∧ lb.probes ≤ natLog2 d.length + 2) ∧
    (dagEval d false u = evalRope d false rb.initRope ++ [rb.lastBit] ∧
     rb.takenHops ≤ natLog2 d.length + 2 ∧ rb.probes ≤ natLog2 d.length + 2) ∧
    (dagEval d false u = evalRope d false st.strippedRope ++ repeatSym true st.droppedOnes ∧
     st.droppedOnes = specTrailingOnes (dagEval d false u) ∧
     st.takenHops ≤ natLog2 d.length + 2 ∧ st.probes ≤ natLog2 d.length + 2) ∧
    (∀ k, k ≤ dagLen d u →
      let sp := leftSpineSplitExec (specOracle d) u k
      evalRope d false sp.leftRope = (dagEval d false u).take k ∧
      evalRope d false sp.rightRope = (dagEval d false u).drop k ∧
      sp.rightSwitches ≤ k ∧
      sp.takenHops ≤ k * (natLog2 d.length + 2) ∧
      sp.probes ≤ k * (natLog2 d.length + 1)) := by
  have hlog : natLog2 (dagHeight d u) ≤ natLog2 d.length :=
    natLog2_mono (Nat.le_of_lt (dagHeight_lt_size d hu))
  have hlb := leftSpineBoundaryExec_sound hwf hu
  have hrb := rightSpineBoundaryExec_sound hwf hu
  have hst := stripTrailingOnesExec_sound hwf hu
  refine ⟨⟨hlb.1, hlb.2.2.1, by omega, by omega⟩,
          ⟨hrb.1, by omega, by omega⟩,
          ⟨hst.1, hst.2.1, by omega, by omega⟩, ?_⟩
  intro k hk
  have hsp := leftSpineSplitExec_sound hwf hu hk
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩

-- ============================================================================
-- SECTION 5: FULL HEAVY-PATH BINARY LIFTING (`HeavyJumpDAG`)
--   (`heavyCharAt`, `heavySplit`, Halving Bound `2^lightSwitches <= M`,
--    and Left-Heavy Boundary Tightening `lightSwitches <= natLog2 idx + 1`)
-- ============================================================================

/-- Distance along the heavy path from `u` to the deepest gate `v*` containing index `idx`. -/
def heavyDistAux (d : StringDAG Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, u, idx =>
      match d[u]? with
      | some (.cat l r) =>
          if dagLen d r ≤ dagLen d l then
            if idx < dagLen d l then heavyDistAux d fuel l idx + 1 else 0
          else
            if dagLen d l ≤ idx then heavyDistAux d fuel r (idx - dagLen d l) + 1 else 0
      | _ => 0

def heavyDist (d : StringDAG Bool) (idx u : Nat) : Nat := heavyDistAux d u u idx

theorem heavyDistAux_indep {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (f1 f2 u idx : Nat), u ≤ f1 → u ≤ f2 →
      heavyDistAux d f1 u idx = heavyDistAux d f2 u idx
  | 0, f2, u, idx, h1, _ => by
      have hu : u = 0 := by omega
      subst hu
      cases f2 with
      | zero => rfl
      | succ f2' =>
          simp only [heavyDistAux]
          cases hg : d[0]? with
          | none => rfl
          | some g =>
              cases g with
              | sym _ => rfl
              | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, 0, u, idx, _, h2 => by
      have hu : u = 0 := by omega
      subst hu
      simp only [heavyDistAux]
      cases hg : d[0]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r => have := hwf 0 (.cat l r) hg; simp [WFGate] at this
  | f1 + 1, f2 + 1, u, idx, h1, h2 => by
      simp only [heavyDistAux]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r =>
              have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
              dsimp only
              split
              · split
                · rw [heavyDistAux_indep hwf f1 f2 l idx (by omega) (by omega)]
                · rfl
              · split
                · rw [heavyDistAux_indep hwf f1 f2 r (idx - dagLen d l) (by omega) (by omega)]
                · rfl

theorem heavyDist_le_dagHeight (d : StringDAG Bool) :
    ∀ (fuel u idx : Nat), heavyDistAux d fuel u idx ≤ dagHeightAux d fuel u
  | 0, _, _ => Nat.le_refl 0
  | fuel + 1, u, idx => by
      simp only [heavyDistAux, dagHeightAux]
      cases d[u]? with
      | none => exact Nat.le_refl 0
      | some g =>
          cases g with
          | sym _ => exact Nat.le_refl 0
          | cat l r =>
              dsimp only
              split
              · split
                · have ih := heavyDist_le_dagHeight d fuel l idx; omega
                · exact Nat.zero_le _
              · split
                · have ih := heavyDist_le_dagHeight d fuel r (idx - dagLen d l); omega
                · exact Nat.zero_le _

theorem heavyDist_cat {d : StringDAG Bool} (hwf : WFDAG d) (idx : Nat) {u l r : Nat}
    (hg : d[u]? = some (.cat l r)) :
    heavyDist d idx u =
      if dagLen d r ≤ dagLen d l then
        if idx < dagLen d l then heavyDist d idx l + 1 else 0
      else
        if dagLen d l ≤ idx then heavyDist d (idx - dagLen d l) r + 1 else 0 := by
  have hlt := hwf u (.cat l r) hg; simp [WFGate] at hlt
  cases u with
  | zero => omega
  | succ m =>
      unfold heavyDist; simp only [heavyDistAux, hg]
      split
      · split
        · rw [heavyDistAux_indep hwf m l l idx (by omega) (Nat.le_refl _)]
        · rfl
      · split
        · rw [heavyDistAux_indep hwf m r r (idx - dagLen d l) (by omega) (Nat.le_refl _)]
        · rfl

/-- Semantic slice invariant of `heavyJumpSpec d u j`:
    `eval u = pref ++ eval target ++ suff`, `|pref| = offset`, and `offset + len target ≤ len u`. -/
theorem heavyJumpSpec_invariant {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u : Nat),
      let e := heavyJumpSpec d u j
      dagEval d false u = evalRope d false e.prefRope ++ dagEval d false e.target ++ evalRope d false e.suffRope ∧
      (evalRope d false e.prefRope).length = e.offset ∧
      e.offset + dagLen d e.target ≤ dagLen d u
  | 0, u => by
      simp only [heavyJumpSpec]
      cases hg : d[u]? with
      | none =>
          dsimp only; simp [evalRope]
      | some g =>
          cases g with
          | sym b =>
              dsimp only; simp [evalRope]
          | cat l r =>
              dsimp only
              have hev := dagEval_cat hwf false hg
              have hlen := dagLen_cat hwf hg
              split
              · dsimp only
                simp only [evalRope, List.nil_append, List.length_nil]
                exact ⟨hev, True.intro, by omega⟩
              · dsimp only
                simp only [evalRope, List.append_nil, dagEval_length]
                exact ⟨hev, True.intro, by omega⟩
  | j + 1, u => by
      have ih1 := heavyJumpSpec_invariant hwf j u
      have ih2 := heavyJumpSpec_invariant hwf j (heavyJumpSpec d u j).target
      simp only [heavyJumpSpec, composeHeavy]
      refine ⟨?_, ?_, ?_⟩
      · calc
          dagEval d false u
              = evalRope d false (heavyJumpSpec d u j).prefRope ++
                dagEval d false (heavyJumpSpec d u j).target ++
                evalRope d false (heavyJumpSpec d u j).suffRope := ih1.1
          _ = evalRope d false (heavyJumpSpec d u j).prefRope ++
              (evalRope d false (heavyJumpSpec d (heavyJumpSpec d u j).target j).prefRope ++
               dagEval d false (heavyJumpSpec d (heavyJumpSpec d u j).target j).target ++
               evalRope d false (heavyJumpSpec d (heavyJumpSpec d u j).target j).suffRope) ++
              evalRope d false (heavyJumpSpec d u j).suffRope := by rw [ih2.1]
          _ = evalRope d false (ropeCat (heavyJumpSpec d u j).prefRope
                (heavyJumpSpec d (heavyJumpSpec d u j).target j).prefRope) ++
              dagEval d false (heavyJumpSpec d (heavyJumpSpec d u j).target j).target ++
              evalRope d false (ropeCat (heavyJumpSpec d (heavyJumpSpec d u j).target j).suffRope
                (heavyJumpSpec d u j).suffRope) := by
                rw [evalRope_ropeCat, evalRope_ropeCat]; simp [List.append_assoc]
      · rw [evalRope_ropeCat, List.length_append, ih1.2.1, ih2.2.1]
      · have h1 := ih1.2.2; have h2 := ih2.2.2; omega

/-- Nested-interval monotonicity of `heavyJumpSpec`:
    For `idx < dagLen d u`, `(steps = 2^j ∧ offset ≤ idx ∧ idx < offset + len target)`
    holds iff `2^j ≤ heavyDist d idx u`, and when so `heavyDist` drops by exactly `2^j`! -/
theorem heavyJumpSpec_steps_le (d : StringDAG Bool) :
    ∀ (j u : Nat), (heavyJumpSpec d u j).steps ≤ 2 ^ j
  | 0, u => by
      simp only [heavyJumpSpec, Nat.pow_zero]
      cases d[u]? with
      | none => exact Nat.zero_le 1
      | some g =>
          cases g with
          | sym _ => exact Nat.zero_le 1
          | cat l r => dsimp only; split <;> exact Nat.le_refl 1
  | j + 1, u => by
      have h1 := heavyJumpSpec_steps_le d j u
      have h2 := heavyJumpSpec_steps_le d j (heavyJumpSpec d u j).target
      simp only [heavyJumpSpec, composeHeavy]
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      omega

theorem heavyJumpSpec_dist {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j u idx : Nat), idx < dagLen d u →
      let e := heavyJumpSpec d u j
      ((e.offset ≤ idx ∧ idx < e.offset + dagLen d e.target) →
        heavyDist d (idx - e.offset) e.target = heavyDist d idx u - e.steps ∧
        (e.steps < 2 ^ j → heavyDist d (idx - e.offset) e.target = 0)) ∧
      (2 ^ j ≤ heavyDist d idx u →
        e.steps = 2 ^ j ∧ e.offset ≤ idx ∧ idx < e.offset + dagLen d e.target)
  | 0, u, idx, hlt => by
      simp only [heavyJumpSpec, Nat.pow_zero]
      cases hg : d[u]? with
      | none =>
          dsimp only
          simp only [Nat.sub_zero]
          have hd0 : heavyDist d idx u = 0 := by
            cases u with
            | zero => rfl
            | succ m => unfold heavyDist; simp [heavyDistAux, hg]
          exact ⟨fun _ => ⟨by trivial, fun _ => by omega⟩, fun h => False.elim (by omega)⟩
      | some g =>
          cases g with
          | sym _ =>
              dsimp only
              simp only [Nat.sub_zero]
              have hd0 : heavyDist d idx u = 0 := by
                cases u with
                | zero => rfl
                | succ m => unfold heavyDist; simp [heavyDistAux, hg]
              exact ⟨fun _ => ⟨by trivial, fun _ => by omega⟩, fun h => False.elim (by omega)⟩
          | cat l r =>
              dsimp only
              have hd := heavyDist_cat hwf idx hg
              have hlen := dagLen_cat hwf hg
              split
              · rename_i hlr
                simp only [hlr, ↓reduceIte] at hd
                dsimp only
                simp only [Nat.sub_zero]
                split at hd
                · rename_i hidx
                  exact ⟨fun _ => ⟨by omega, fun h => False.elim (by omega)⟩, fun _ => ⟨by trivial, by omega, by omega⟩⟩
                · rename_i hnot
                  exact ⟨fun ⟨_, h2⟩ => False.elim (by omega), fun h => False.elim (by omega)⟩
              · rename_i hlr
                simp only [hlr, ↓reduceIte] at hd
                dsimp only
                split at hd
                · rename_i hidx
                  exact ⟨fun _ => ⟨by omega, fun h => False.elim (by omega)⟩, fun _ => ⟨rfl, by omega, by omega⟩⟩
                · rename_i hnot
                  exact ⟨fun ⟨h1, _⟩ => False.elim (by omega), fun h => False.elim (by omega)⟩
  | j + 1, u, idx, hlt => by
      have ih1 := heavyJumpSpec_dist hwf j u idx hlt
      have inv1 := heavyJumpSpec_invariant hwf j u
      have inv2 := heavyJumpSpec_invariant hwf j (heavyJumpSpec d u j).target
      have hle1 := heavyJumpSpec_steps_le d j u
      have hle2 := heavyJumpSpec_steps_le d j (heavyJumpSpec d u j).target
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by show 2 ^ j * 2 = 2 ^ j + 2 ^ j; omega
      simp only [heavyJumpSpec, composeHeavy]
      have hsub : idx - ((heavyJumpSpec d u j).offset + (heavyJumpSpec d (heavyJumpSpec d u j).target j).offset) =
          (idx - (heavyJumpSpec d u j).offset) - (heavyJumpSpec d (heavyJumpSpec d u j).target j).offset := by omega
      constructor
      · intro ⟨hoff_le, hoff_lt⟩
        have h1_in : (heavyJumpSpec d u j).offset ≤ idx ∧
            idx < (heavyJumpSpec d u j).offset + dagLen d (heavyJumpSpec d u j).target := by
          have := inv2.2.2; clear ih1; exact ⟨by omega, by omega⟩
        have h1 := ih1.1 h1_in
        have h1_eq := h1.1
        have h1_lt := h1.2
        have hidx1_lt : idx - (heavyJumpSpec d u j).offset < dagLen d (heavyJumpSpec d u j).target := by
          clear ih1 h1 h1_lt; omega
        have h2_in : (heavyJumpSpec d (heavyJumpSpec d u j).target j).offset ≤ idx - (heavyJumpSpec d u j).offset ∧
            idx - (heavyJumpSpec d u j).offset <
              (heavyJumpSpec d (heavyJumpSpec d u j).target j).offset +
              dagLen d (heavyJumpSpec d (heavyJumpSpec d u j).target j).target := by
          clear ih1 h1 h1_lt; exact ⟨by omega, by omega⟩
        have h2 := (heavyJumpSpec_dist hwf j (heavyJumpSpec d u j).target
          (idx - (heavyJumpSpec d u j).offset) hidx1_lt).1 h2_in
        have h2_eq := h2.1
        have h2_lt := h2.2
        rw [hsub]
        refine ⟨by clear ih1 h1 h1_lt h2 h2_lt; omega, ?_⟩
        intro hlt_st
        match Nat.lt_or_ge (heavyJumpSpec d u j).steps (2 ^ j) with
        | Or.inl hlt1 =>
            have hz1 := h1_lt hlt1
            clear ih1 h1 h1_lt h2 h2_lt
            omega
        | Or.inr hge1 =>
            have hlt2 : (heavyJumpSpec d (heavyJumpSpec d u j).target j).steps < 2 ^ j := by
              clear ih1 h1 h1_lt h2 h2_lt; omega
            exact h2_lt hlt2
      · intro hge
        have hd1 : 2 ^ j ≤ heavyDist d idx u := by clear ih1; omega
        have h1b := ih1.2 hd1
        have h1a := (ih1.1 ⟨h1b.2.1, h1b.2.2⟩).1
        have hidx1_lt : idx - (heavyJumpSpec d u j).offset < dagLen d (heavyJumpSpec d u j).target := by
          clear ih1; omega
        have hd2 : 2 ^ j ≤ heavyDist d (idx - (heavyJumpSpec d u j).offset) (heavyJumpSpec d u j).target := by
          clear ih1; omega
        have h2b := (heavyJumpSpec_dist hwf j (heavyJumpSpec d u j).target
          (idx - (heavyJumpSpec d u j).offset) hidx1_lt).2 hd2
        clear ih1
        exact ⟨by omega, by omega, by omega⟩

-- Executable Heavy-Path Binary-Lifting `heavyDescend`, `heavyCharAt`, and `heavySplit`:

/-- Descend a single heavy path from `cur` to the deepest gate `v*` containing `cidx`. -/
def heavyDescendLoop (o : JumpOracle) :
    Nat → Nat → Nat → RopeTree → RopeTree → Nat → Nat → (Nat × Nat × RopeTree × RopeTree × Nat × Nat)
  | 0, cur, cidx, pref, suff, tk, pr =>
      let e := o.heavyAt cur 0
      let m := o.metaAt e.target
      if e.steps > 0 && e.offset ≤ cidx && cidx < e.offset + m.len then
        (e.target, cidx - e.offset, ropeCat pref e.prefRope, ropeCat e.suffRope suff, tk + 1, pr + 1)
      else
        (cur, cidx, pref, suff, tk, pr + 1)
  | j + 1, cur, cidx, pref, suff, tk, pr =>
      let e := o.heavyAt cur (j + 1)
      let m := o.metaAt e.target
      if e.steps > 0 && e.offset ≤ cidx && cidx < e.offset + m.len then
        heavyDescendLoop o j e.target (cidx - e.offset)
          (ropeCat pref e.prefRope) (ropeCat e.suffRope suff) (tk + 1) (pr + 1)
      else
        heavyDescendLoop o j cur cidx pref suff tk (pr + 1)

structure HeavyCharResult where
  bit : Bool
  takenHops : Nat
  probes : Nat
  lightSwitches : Nat
  deriving Repr, DecidableEq

def heavyCharAtLoop (o : JumpOracle) :
    Nat → Nat → Nat → Nat → Nat → Nat → HeavyCharResult
  | 0, cur, _, tk, pr, lt =>
      { bit := (o.metaAt cur).symVal, takenHops := tk, probes := pr, lightSwitches := lt }
  | fuel + 1, cur, cidx, tk, pr, lt =>
      let mcur := o.metaAt cur
      if !mcur.isCat then
        { bit := mcur.symVal, takenHops := tk, probes := pr, lightSwitches := lt }
      else
        let (v, lidx, _, _, tk', pr') := heavyDescendLoop o (natLog2 mcur.height) cur cidx .empty .empty tk pr
        let mv := o.metaAt v
        if !mv.isCat then
          { bit := mv.symVal, takenHops := tk', probes := pr', lightSwitches := lt }
        else
          let ml := o.metaAt mv.leftId
          let mr := o.metaAt mv.rightId
          if mr.len ≤ ml.len then
            heavyCharAtLoop o fuel mv.rightId (lidx - ml.len) (tk' + 1) pr' (lt + 1)
          else
            heavyCharAtLoop o fuel mv.leftId lidx (tk' + 1) pr' (lt + 1)

def heavyCharAtExec (o : JumpOracle) (u idx : Nat) : HeavyCharResult :=
  heavyCharAtLoop o (u + 1) u idx 0 0 0

structure HeavySplitResult where
  leftRope : RopeTree
  rightRope : RopeTree
  takenHops : Nat
  probes : Nat
  lightSwitches : Nat
  deriving Repr, DecidableEq

def heavySplitLoop (o : JumpOracle) :
    Nat → Nat → Nat → RopeTree → RopeTree → Nat → Nat → Nat → HeavySplitResult
  | 0, cur, _, accL, accR, tk, pr, lt =>
      { leftRope := accL, rightRope := ropeCat (.gate cur) accR,
        takenHops := tk, probes := pr, lightSwitches := lt }
  | fuel + 1, cur, cidx, accL, accR, tk, pr, lt =>
      if cidx = 0 then
        { leftRope := accL, rightRope := ropeCat (.gate cur) accR,
          takenHops := tk, probes := pr, lightSwitches := lt }
      else
        let mcur := o.metaAt cur
        if cidx = mcur.len then
          { leftRope := ropeCat accL (.gate cur), rightRope := accR,
            takenHops := tk, probes := pr, lightSwitches := lt }
        else if !mcur.isCat then
          { leftRope := accL, rightRope := ropeCat (.gate cur) accR,
            takenHops := tk, probes := pr, lightSwitches := lt }
        else
          let (v, lidx, accL', accR', tk', pr') :=
            heavyDescendLoop o (natLog2 mcur.height) cur cidx accL accR tk pr
          let mv := o.metaAt v
          if !mv.isCat then
            { leftRope := accL', rightRope := ropeCat (.gate v) accR',
              takenHops := tk', probes := pr', lightSwitches := lt }
          else
            let ml := o.metaAt mv.leftId
            let mr := o.metaAt mv.rightId
            if mr.len ≤ ml.len then
              heavySplitLoop o fuel mv.rightId (lidx - ml.len)
                (ropeCat accL' (.gate mv.leftId)) accR' (tk' + 1) pr' (lt + 1)
            else
              heavySplitLoop o fuel mv.leftId lidx
                accL' (ropeCat (.gate mv.rightId) accR') (tk' + 1) pr' (lt + 1)

def heavySplitExec (o : JumpOracle) (u idx : Nat) : HeavySplitResult :=
  heavySplitLoop o (u + 1) u idx .empty .empty 0 0 0

-- Exact soundness of `heavyDescendLoop`:
theorem heavyDescendLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (j cur cidx : Nat) (pref suff : RopeTree) (tk pr : Nat),
      cur < d.length → cidx < dagLen d cur → heavyDist d cidx cur < 2 ^ (j + 1) →
      let (v, lidx, pref', suff', tk', pr') :=
        heavyDescendLoop (specOracle d) j cur cidx pref suff tk pr
      v ≤ cur ∧ lidx < dagLen d v ∧ heavyDist d lidx v = 0 ∧
      evalRope d false pref ++ dagEval d false cur ++ evalRope d false suff =
        evalRope d false pref' ++ dagEval d false v ++ evalRope d false suff' ∧
      (evalRope d false pref).length + cidx = (evalRope d false pref').length + lidx ∧
      dagLen d v ≤ dagLen d cur ∧
      tk' ≤ tk + j + 1 ∧ pr' = pr + j + 1
  | 0, cur, cidx, pref, suff, tk, pr, hcur, hlt, hdist => by
      simp only [heavyDescendLoop, specOracle_heavyAt, specOracle_metaAt]
      have hd := heavyJumpSpec_dist hwf 0 cur cidx hlt
      have inv := heavyJumpSpec_invariant hwf 0 cur
      have ht_le : (heavyJumpSpec d cur 0).target ≤ cur := heavyJumpSpec_target_le hwf 0 cur
      have ht_lt : (heavyJumpSpec d cur 0).target < d.length := Nat.lt_of_le_of_lt ht_le hcur
      have hmlen : (specMeta d (heavyJumpSpec d cur 0).target).len =
          dagLen d (heavyJumpSpec d cur 0).target := specMeta_len_eq ht_lt
      cases hcond : ((decide ((heavyJumpSpec d cur 0).steps > 0) &&
                      decide ((heavyJumpSpec d cur 0).offset ≤ cidx)) &&
                     decide (cidx < (heavyJumpSpec d cur 0).offset + (specMeta d (heavyJumpSpec d cur 0).target).len)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hmlen] at hcond
          have h1 := hd.1 ⟨hcond.1.2, hcond.2⟩
          have hdist2 : heavyDist d cidx cur < 2 := by simpa using hdist
          have hinv2 := inv.2.2
          refine ⟨ht_le, by omega, by omega, ?_, ?_, by omega, by omega, by trivial⟩
          · rw [inv.1, evalRope_ropeCat, evalRope_ropeCat]
            simp [List.append_assoc]
          · rw [evalRope_ropeCat, List.length_append, inv.2.1]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hd0 : heavyDist d cidx cur = 0 := by
            match Nat.eq_zero_or_pos (heavyDist d cidx cur) with
            | Or.inl hz => exact hz
            | Or.inr hp =>
                have h2 := hd.2 hp
                have ht1 : decide ((heavyJumpSpec d cur 0).steps > 0) = true := decide_eq_true (by omega)
                have ht2 : decide ((heavyJumpSpec d cur 0).offset ≤ cidx) = true := decide_eq_true h2.2.1
                have ht3 : decide (cidx < (heavyJumpSpec d cur 0).offset +
                    (specMeta d (heavyJumpSpec d cur 0).target).len) = true := by
                  rw [hmlen]; exact decide_eq_true h2.2.2
                rw [ht1, ht2, ht3] at hcond; cases hcond
          exact ⟨Nat.le_refl _, hlt, hd0, by trivial, by trivial, Nat.le_refl _, by omega, by trivial⟩
  | j + 1, cur, cidx, pref, suff, tk, pr, hcur, hlt, hdist => by
      simp only [heavyDescendLoop, specOracle_heavyAt, specOracle_metaAt]
      have hd := heavyJumpSpec_dist hwf (j + 1) cur cidx hlt
      have inv := heavyJumpSpec_invariant hwf (j + 1) cur
      have ht_le : (heavyJumpSpec d cur (j + 1)).target ≤ cur := heavyJumpSpec_target_le hwf (j + 1) cur
      have ht_lt : (heavyJumpSpec d cur (j + 1)).target < d.length := Nat.lt_of_le_of_lt ht_le hcur
      have hmlen : (specMeta d (heavyJumpSpec d cur (j + 1)).target).len =
          dagLen d (heavyJumpSpec d cur (j + 1)).target := specMeta_len_eq ht_lt
      have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        show 2 ^ (j + 1) * 2 = 2 ^ (j + 1) + 2 ^ (j + 1); omega
      cases hcond : ((decide ((heavyJumpSpec d cur (j + 1)).steps > 0) &&
                      decide ((heavyJumpSpec d cur (j + 1)).offset ≤ cidx)) &&
                     decide (cidx < (heavyJumpSpec d cur (j + 1)).offset +
                       (specMeta d (heavyJumpSpec d cur (j + 1)).target).len)) with
      | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hmlen] at hcond
          have h1 := hd.1 ⟨hcond.1.2, hcond.2⟩
          have hdist_next : heavyDist d (cidx - (heavyJumpSpec d cur (j + 1)).offset)
              (heavyJumpSpec d cur (j + 1)).target < 2 ^ (j + 1) := by
            match Nat.lt_or_ge (heavyJumpSpec d cur (j + 1)).steps (2 ^ (j + 1)) with
            | Or.inl hlt_st =>
                have hz := h1.2 hlt_st
                have := pow2_pos (j + 1); omega
            | Or.inr hge_st => omega
          have ih := heavyDescendLoop_sound hwf j (heavyJumpSpec d cur (j + 1)).target
            (cidx - (heavyJumpSpec d cur (j + 1)).offset)
            (ropeCat pref (heavyJumpSpec d cur (j + 1)).prefRope)
            (ropeCat (heavyJumpSpec d cur (j + 1)).suffRope suff)
            (tk + 1) (pr + 1) ht_lt (by omega) hdist_next
          have hinv2 := inv.2.2
          refine ⟨Nat.le_trans ih.1 ht_le, ih.2.1, ih.2.2.1, ?_, ?_, by omega, by omega, by omega⟩
          · rw [← ih.2.2.2.1, inv.1, evalRope_ropeCat, evalRope_ropeCat]
            simp [List.append_assoc]
          · rw [← ih.2.2.2.2.1, evalRope_ropeCat, List.length_append, inv.2.1]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hd_lt : heavyDist d cidx cur < 2 ^ (j + 1) := by
            match Nat.lt_or_ge (heavyDist d cidx cur) (2 ^ (j + 1)) with
            | Or.inl h => exact h
            | Or.inr hge =>
                have h2 := hd.2 hge
                have hp : 0 < (heavyJumpSpec d cur (j + 1)).steps := by have := pow2_pos (j + 1); omega
                have ht1 : decide ((heavyJumpSpec d cur (j + 1)).steps > 0) = true := decide_eq_true hp
                have ht2 : decide ((heavyJumpSpec d cur (j + 1)).offset ≤ cidx) = true := decide_eq_true h2.2.1
                have ht3 : decide (cidx < (heavyJumpSpec d cur (j + 1)).offset +
                    (specMeta d (heavyJumpSpec d cur (j + 1)).target).len) = true := by
                  rw [hmlen]; exact decide_eq_true h2.2.2
                rw [ht1, ht2, ht3] at hcond; cases hcond
          have ih := heavyDescendLoop_sound hwf j cur cidx pref suff tk (pr + 1) hcur hlt hd_lt
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, by omega, by omega⟩

theorem list_getElem?_of_slice {α : Type} {p m s xs : List α} {idx lidx : Nat}
    (heq : xs = p ++ m ++ s) (hoff : idx = p.length + lidx) (hlt : lidx < m.length) :
    xs[idx]? = m[lidx]? := by
  rw [heq, hoff, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hsub : p.length + lidx - p.length = lidx := by omega
  rw [hsub, List.getElem?_append_left hlt]

/-- Universal Heavy-Path `heavyCharAtLoop` Soundness + Exact Halving Bound `2^lightSwitches <= len`
    + `O((lightSwitches + 1) * log |D|)` Hop & Probe Bounds! -/
theorem heavyCharAtLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (fuel cur cidx tk pr lt : Nat),
      cur < d.length → cur < fuel → cidx < dagLen d cur →
      let r := heavyCharAtLoop (specOracle d) fuel cur cidx tk pr lt
      r.bit = (dagEval d false cur)[cidx]?.getD false ∧
      lt ≤ r.lightSwitches ∧
      2 ^ (r.lightSwitches - lt) ≤ dagLen d cur ∧
      r.takenHops ≤ tk + (r.lightSwitches - lt + 1) * (natLog2 d.length + 2) ∧
      r.probes ≤ pr + (r.lightSwitches - lt + 1) * (natLog2 d.length + 1)
  | 0, cur, _, _, _, _, _, hcf, _ => False.elim (by omega)
  | fuel + 1, cur, cidx, tk, pr, lt, hcur, hcf, hlt => by
      unfold heavyCharAtLoop
      simp only [specOracle_metaAt]
      cases hg : d[cur]? with
      | none => rw [List.getElem?_eq_getElem hcur] at hg; cases hg
      | some g =>
          cases g with
          | sym b =>
              have hcat : (specMeta d cur).isCat = false := by simp [specMeta, hg]
              have hsym : (specMeta d cur).symVal = b := by simp [specMeta, hg]
              have hl : dagLen d cur = 1 := dagLen_sym hg
              have hc0 : cidx = 0 := by omega
              subst hc0
              simp only [hcat, Bool.not_false, ↓reduceIte, hsym, dagEval_sym false hg,
                         List.getElem?_cons_zero, Option.getD_some, Nat.sub_self, Nat.pow_zero]
              exact ⟨by trivial, Nat.le_refl _, by omega, by omega, by omega⟩
          | cat l0 r0 =>
              have hcat : (specMeta d cur).isCat = true := by simp [specMeta, hg]
              have hht : (specMeta d cur).height = dagHeight d cur := specMeta_height_eq hcur
              simp only [hcat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hht]
              have hdist_lt : heavyDist d cidx cur < 2 ^ (natLog2 (dagHeight d cur) + 1) := by
                have h1 : heavyDist d cidx cur ≤ dagHeight d cur := heavyDist_le_dagHeight d cur cur cidx
                have h2 := lt_pow2_natLog2_succ (dagHeight d cur)
                omega
              have hdesc := heavyDescendLoop_sound hwf (natLog2 (dagHeight d cur)) cur cidx .empty .empty tk pr
                hcur hlt hdist_lt
              generalize hdr : heavyDescendLoop (specOracle d) (natLog2 (dagHeight d cur)) cur cidx .empty .empty tk pr = dr at hdesc ⊢
              rcases dr with ⟨v, lidx, pref', suff', tk', pr'⟩
              dsimp only at hdesc ⊢
              have hv_lt : v < d.length := Nat.lt_of_le_of_lt hdesc.1 hcur
              have hlog_le : natLog2 (dagHeight d cur) ≤ natLog2 d.length :=
                natLog2_mono (Nat.le_of_lt (dagHeight_lt_size d hcur))
              have hslice : dagEval d false cur =
                  evalRope d false pref' ++ dagEval d false v ++ evalRope d false suff' := by
                simpa [evalRope] using hdesc.2.2.2.1
              have hoff : cidx = (evalRope d false pref').length + lidx := by
                simpa [evalRope] using hdesc.2.2.2.2.1
              have hget_v : (dagEval d false cur)[cidx]? = (dagEval d false v)[lidx]? :=
                list_getElem?_of_slice hslice hoff (by rw [dagEval_length]; exact hdesc.2.1)
              cases hgv : d[v]? with
              | none => rw [List.getElem?_eq_getElem hv_lt] at hgv; cases hgv
              | some gv =>
                  cases gv with
                  | sym bv =>
                      have hv_cat : (specMeta d v).isCat = false := by simp [specMeta, hgv]
                      have hv_sym : (specMeta d v).symVal = bv := by simp [specMeta, hgv]
                      have hlv : dagLen d v = 1 := dagLen_sym hgv
                      have hl0 : lidx = 0 := by have := hdesc.2.1; omega
                      simp only [hv_cat, Bool.not_false, ↓reduceIte, hv_sym, hget_v, hl0,
                                 dagEval_sym false hgv, List.getElem?_cons_zero, Option.getD_some,
                                 Nat.sub_self, Nat.pow_zero]
                      have hpos := dagLen_pos d cur
                      have htk' := hdesc.2.2.2.2.2.2.1
                      have hpr' := hdesc.2.2.2.2.2.2.2
                      exact ⟨by trivial, Nat.le_refl _, hpos, by omega, by omega⟩
                  | cat lv rv =>
                      have hv_cat : (specMeta d v).isCat = true := by simp [specMeta, hgv]
                      have hwf_v := hwf v (.cat lv rv) hgv
                      simp only [WFGate] at hwf_v
                      have hlv_lt : lv < d.length := by omega
                      have hrv_lt : rv < d.length := by omega
                      have hml_id : (specMeta d v).leftId = lv := by simp [specMeta, hgv]
                      have hmr_id : (specMeta d v).rightId = rv := by simp [specMeta, hgv]
                      have hml_len : (specMeta d lv).len = dagLen d lv := specMeta_len_eq hlv_lt
                      have hmr_len : (specMeta d rv).len = dagLen d rv := specMeta_len_eq hrv_lt
                      have hlen_v : dagLen d v = dagLen d lv + dagLen d rv := dagLen_cat hwf hgv
                      have hd0 : heavyDist d lidx v = 0 := hdesc.2.2.1
                      have hdv := heavyDist_cat hwf lidx hgv
                      rw [hd0] at hdv
                      simp only [hv_cat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                 hml_id, hmr_id, hml_len, hmr_len]
                      have htk_step : tk' + 1 ≤ tk + (natLog2 d.length + 2) := by
                        have := hdesc.2.2.2.2.2.2.1; omega
                      have hpr_step : pr' ≤ pr + (natLog2 d.length + 1) := by
                        have := hdesc.2.2.2.2.2.2.2; omega
                      split
                      · rename_i hlr
                        simp only [hlr, ↓reduceIte] at hdv
                        have hl_le : dagLen d lv ≤ lidx := by
                          match Nat.lt_or_ge lidx (dagLen d lv) with
                          | Or.inl hbad => simp only [hbad, ↓reduceIte] at hdv; exact False.elim (by omega)
                          | Or.inr hok => exact hok
                        have hih := heavyCharAtLoop_sound hwf fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)
                          hrv_lt (by omega) (by omega)
                        have hhalf : 2 * dagLen d rv ≤ dagLen d cur := by
                          have := hdesc.2.2.2.2.2.1; omega
                        have hsub_lt : (heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - lt =
                            ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1 := by
                          have := hih.2.1; omega
                        have hpow_step : 2 ^ ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - lt) ≤ dagLen d cur := by
                          rw [hsub_lt]
                          have h1 : 2 ^ (((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1) =
                              2 * 2 ^ ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) := by
                            show _ * 2 = 2 * _; exact Nat.mul_comm _ _
                          have h2 := hih.2.2.1
                          omega
                        have hbit_eq : (dagEval d false v)[lidx]? = (dagEval d false rv)[lidx - dagLen d lv]? := by
                          rw [dagEval_cat hwf false hgv,
                              List.getElem?_append_right (by rw [dagEval_length]; exact hl_le),
                              dagEval_length]
                        refine ⟨by rw [hget_v, hbit_eq]; exact hih.1, by omega, hpow_step, ?_, ?_⟩
                        · have h3 := hih.2.2.2.1
                          rw [hsub_lt]
                          have hm : ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 2) =
                              ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 2) + (natLog2 d.length + 2) :=
                            Nat.succ_mul _ _
                          omega
                        · have h3 := hih.2.2.2.2
                          rw [hsub_lt]
                          have hm : ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 1) =
                              ((heavyCharAtLoop (specOracle d) fuel rv (lidx - dagLen d lv) (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 1) + (natLog2 d.length + 1) :=
                            Nat.succ_mul _ _
                          omega
                      · rename_i hlr
                        simp only [hlr, ↓reduceIte] at hdv
                        have hl_gt : lidx < dagLen d lv := by
                          match Nat.lt_or_ge lidx (dagLen d lv) with
                          | Or.inl hok => exact hok
                          | Or.inr hbad => simp only [hbad, ↓reduceIte] at hdv; exact False.elim (by omega)
                        have hih := heavyCharAtLoop_sound hwf fuel lv lidx (tk' + 1) pr' (lt + 1)
                          hlv_lt (by omega) hl_gt
                        have hhalf : 2 * dagLen d lv ≤ dagLen d cur := by
                          have := hdesc.2.2.2.2.2.1; omega
                        have hsub_lt : (heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - lt =
                            ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1 := by
                          have := hih.2.1; omega
                        have hpow_step : 2 ^ ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - lt) ≤ dagLen d cur := by
                          rw [hsub_lt]
                          have h1 : 2 ^ (((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1) =
                              2 * 2 ^ ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) := by
                            show _ * 2 = 2 * _; exact Nat.mul_comm _ _
                          have h2 := hih.2.2.1
                          omega
                        have hbit_eq : (dagEval d false v)[lidx]? = (dagEval d false lv)[lidx]? := by
                          rw [dagEval_cat hwf false hgv,
                              List.getElem?_append_left (by rw [dagEval_length]; exact hl_gt)]
                        refine ⟨by rw [hget_v, hbit_eq]; exact hih.1, by omega, hpow_step, ?_, ?_⟩
                        · have h3 := hih.2.2.2.1
                          rw [hsub_lt]
                          have hm : ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 2) =
                              ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 2) + (natLog2 d.length + 2) :=
                            Nat.succ_mul _ _
                          omega
                        · have h3 := hih.2.2.2.2
                          rw [hsub_lt]
                          have hm : ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 1) =
                              ((heavyCharAtLoop (specOracle d) fuel lv lidx (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 1) + (natLog2 d.length + 1) :=
                            Nat.succ_mul _ _
                          omega

theorem heavyCharAtExec_sound {d : StringDAG Bool} (hwf : WFDAG d) {u idx : Nat}
    (hu : u < d.length) (hidx : idx < dagLen d u) :
    let r := heavyCharAtExec (specOracle d) u idx
    r.bit = (dagEval d false u)[idx]?.getD false ∧
    2 ^ r.lightSwitches ≤ dagLen d u ∧
    r.lightSwitches ≤ natLog2 (dagLen d u) ∧
    r.takenHops ≤ (r.lightSwitches + 1) * (natLog2 d.length + 2) ∧
    r.probes ≤ (r.lightSwitches + 1) * (natLog2 d.length + 1) := by
  unfold heavyCharAtExec
  have h := heavyCharAtLoop_sound hwf (u + 1) u idx 0 0 0 hu (by omega) hidx
  simp only [Nat.sub_zero, Nat.zero_add] at h
  exact ⟨h.1, h.2.2.1, le_natLog2_of_pow2_le h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Universal Heavy-Path `heavySplitLoop` Soundness + Exact Halving Bound `2^lightSwitches <= len`
    + `O((lightSwitches + 1) * log |D|)` Hop & Probe Bounds! -/
theorem heavySplitLoop_sound {d : StringDAG Bool} (hwf : WFDAG d) :
    ∀ (fuel cur cidx : Nat) (accL accR : RopeTree) (tk pr lt : Nat),
      cur < d.length → cur < fuel → cidx ≤ dagLen d cur →
      let r := heavySplitLoop (specOracle d) fuel cur cidx accL accR tk pr lt
      evalRope d false r.leftRope ++ evalRope d false r.rightRope =
        evalRope d false accL ++ dagEval d false cur ++ evalRope d false accR ∧
      (evalRope d false r.leftRope).length = (evalRope d false accL).length + cidx ∧
      lt ≤ r.lightSwitches ∧
      2 ^ (r.lightSwitches - lt) ≤ dagLen d cur ∧
      r.takenHops ≤ tk + (r.lightSwitches - lt + 1) * (natLog2 d.length + 2) ∧
      r.probes ≤ pr + (r.lightSwitches - lt + 1) * (natLog2 d.length + 1)
  | 0, cur, _, _, _, _, _, _, _, hcf, _ => False.elim (by omega)
  | fuel + 1, cur, cidx, accL, accR, tk, pr, lt, hcur, hcf, hle => by
      unfold heavySplitLoop
      simp only [specOracle_metaAt]
      cases hc0 : decide (cidx = 0) with
      | true =>
          have h0 : cidx = 0 := of_decide_eq_true hc0
          subst h0
          simp only [↓reduceIte, evalRope_ropeCat, evalRope, Nat.sub_self, Nat.pow_zero]
          have hpos := dagLen_pos d cur
          exact ⟨by simp [List.append_assoc], by omega, Nat.le_refl _, hpos, by omega, by omega⟩
      | false =>
          have hne0 : ¬ (cidx = 0) := of_decide_eq_false hc0
          simp only [hne0, ↓reduceIte]
          have hmlen : (specMeta d cur).len = dagLen d cur := specMeta_len_eq hcur
          rw [hmlen]
          cases hceq : decide (cidx = dagLen d cur) with
          | true =>
              have heq : cidx = dagLen d cur := of_decide_eq_true hceq
              simp only [heq, ↓reduceIte, evalRope_ropeCat, evalRope, List.length_append,
                         dagEval_length, Nat.sub_self, Nat.pow_zero]
              have hpos := dagLen_pos d cur
              exact ⟨True.intro, True.intro, Nat.le_refl _, hpos, by omega, by omega⟩
          | false =>
              have hne_len : ¬ (cidx = dagLen d cur) := of_decide_eq_false hceq
              simp only [hne_len, ↓reduceIte]
              have hlt : cidx < dagLen d cur := by omega
              have hcur_cat : (specMeta d cur).isCat = true := by
                cases hg : d[cur]? with
                | none => rw [List.getElem?_eq_getElem hcur] at hg; cases hg
                | some g =>
                    cases g with
                    | sym _ => have := dagLen_sym hg; exact False.elim (by omega)
                    | cat _ _ => simp [specMeta, hg]
              have hht : (specMeta d cur).height = dagHeight d cur := specMeta_height_eq hcur
              simp only [hcur_cat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hht]
              have hdist_lt : heavyDist d cidx cur < 2 ^ (natLog2 (dagHeight d cur) + 1) := by
                have h1 : heavyDist d cidx cur ≤ dagHeight d cur := heavyDist_le_dagHeight d cur cur cidx
                have h2 := lt_pow2_natLog2_succ (dagHeight d cur)
                omega
              have hdesc := heavyDescendLoop_sound hwf (natLog2 (dagHeight d cur)) cur cidx accL accR tk pr
                hcur hlt hdist_lt
              generalize hdr : heavyDescendLoop (specOracle d) (natLog2 (dagHeight d cur)) cur cidx accL accR tk pr = dr at hdesc ⊢
              rcases dr with ⟨v, lidx, accL', accR', tk', pr'⟩
              dsimp only at hdesc ⊢
              have hv_lt : v < d.length := Nat.lt_of_le_of_lt hdesc.1 hcur
              have hlog_le : natLog2 (dagHeight d cur) ≤ natLog2 d.length :=
                natLog2_mono (Nat.le_of_lt (dagHeight_lt_size d hcur))
              cases hgv : d[v]? with
              | none => rw [List.getElem?_eq_getElem hv_lt] at hgv; cases hgv
              | some gv =>
                  cases gv with
                  | sym bv =>
                      have hv_cat : (specMeta d v).isCat = false := by simp [specMeta, hgv]
                      have hlv : dagLen d v = 1 := dagLen_sym hgv
                      have hl0 : lidx = 0 := by have := hdesc.2.1; omega
                      simp only [hv_cat, Bool.not_false, ↓reduceIte, evalRope_ropeCat, evalRope,
                                 Nat.sub_self, Nat.pow_zero]
                      have hpos := dagLen_pos d cur
                      have htk' := hdesc.2.2.2.2.2.2.1
                      have hpr' := hdesc.2.2.2.2.2.2.2
                      have heq_ev := hdesc.2.2.2.1
                      have heq_len := hdesc.2.2.2.2.1
                      refine ⟨?_, by omega, Nat.le_refl _, hpos, by omega, by omega⟩
                      rw [← List.append_assoc, ← heq_ev]
                  | cat lv rv =>
                      have hv_cat : (specMeta d v).isCat = true := by simp [specMeta, hgv]
                      have hwf_v := hwf v (.cat lv rv) hgv
                      simp only [WFGate] at hwf_v
                      have hlv_lt : lv < d.length := by omega
                      have hrv_lt : rv < d.length := by omega
                      have hml_id : (specMeta d v).leftId = lv := by simp [specMeta, hgv]
                      have hmr_id : (specMeta d v).rightId = rv := by simp [specMeta, hgv]
                      have hml_len : (specMeta d lv).len = dagLen d lv := specMeta_len_eq hlv_lt
                      have hmr_len : (specMeta d rv).len = dagLen d rv := specMeta_len_eq hrv_lt
                      have hlen_v : dagLen d v = dagLen d lv + dagLen d rv := dagLen_cat hwf hgv
                      have hd0 : heavyDist d lidx v = 0 := hdesc.2.2.1
                      have hdv := heavyDist_cat hwf lidx hgv
                      rw [hd0] at hdv
                      simp only [hv_cat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                 hml_id, hmr_id, hml_len, hmr_len]
                      have htk_step : tk' + 1 ≤ tk + (natLog2 d.length + 2) := by
                        have := hdesc.2.2.2.2.2.2.1; omega
                      have hpr_step : pr' ≤ pr + (natLog2 d.length + 1) := by
                        have := hdesc.2.2.2.2.2.2.2; omega
                      split
                      · rename_i hlr
                        simp only [hlr, ↓reduceIte] at hdv
                        have hl_le : dagLen d lv ≤ lidx := by
                          match Nat.lt_or_ge lidx (dagLen d lv) with
                          | Or.inl hbad => simp only [hbad, ↓reduceIte] at hdv; exact False.elim (by omega)
                          | Or.inr hok => exact hok
                        have hih := heavySplitLoop_sound hwf fuel rv (lidx - dagLen d lv)
                          (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)
                          hrv_lt (by omega) (by omega)
                        have hhalf : 2 * dagLen d rv ≤ dagLen d cur := by
                          have := hdesc.2.2.2.2.2.1; omega
                        have hsub_lt : (heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                            (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - lt =
                            ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                            (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1 := by
                          have := hih.2.2.1; omega
                        have hpow_step : 2 ^ ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                            (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - lt) ≤ dagLen d cur := by
                          rw [hsub_lt]
                          have h1 : 2 ^ (((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                              (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1) =
                              2 * 2 ^ ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                              (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) := by
                            show _ * 2 = 2 * _; exact Nat.mul_comm _ _
                          have h2 := hih.2.2.2.1
                          omega
                        refine ⟨?_, ?_, by omega, hpow_step, ?_, ?_⟩
                        · rw [hih.1, evalRope_ropeCat, evalRope, List.append_assoc, List.append_assoc,
                              ← List.append_assoc (dagEval d false lv), ← dagEval_cat hwf false hgv,
                              ← List.append_assoc (evalRope d false accL'), ← hdesc.2.2.2.1]
                        · rw [hih.2.1, evalRope_ropeCat, evalRope, List.length_append, dagEval_length]
                          have := hdesc.2.2.2.2.1; omega
                        · have h3 := hih.2.2.2.2.1
                          rw [hsub_lt]
                          have hm : ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                              (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 2) =
                              ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                              (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 2) + (natLog2 d.length + 2) :=
                            Nat.succ_mul _ _
                          omega
                        · have h3 := hih.2.2.2.2.2
                          rw [hsub_lt]
                          have hm : ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                              (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 1) =
                              ((heavySplitLoop (specOracle d) fuel rv (lidx - dagLen d lv)
                              (ropeCat accL' (.gate lv)) accR' (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 1) + (natLog2 d.length + 1) :=
                            Nat.succ_mul _ _
                          omega
                      · rename_i hlr
                        simp only [hlr, ↓reduceIte] at hdv
                        have hl_gt : lidx < dagLen d lv := by
                          match Nat.lt_or_ge lidx (dagLen d lv) with
                          | Or.inl hok => exact hok
                          | Or.inr hbad => simp only [hbad, ↓reduceIte] at hdv; exact False.elim (by omega)
                        have hih := heavySplitLoop_sound hwf fuel lv lidx
                          accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)
                          hlv_lt (by omega) (Nat.le_of_lt hl_gt)
                        have hhalf : 2 * dagLen d lv ≤ dagLen d cur := by
                          have := hdesc.2.2.2.2.2.1; omega
                        have hsub_lt : (heavySplitLoop (specOracle d) fuel lv lidx
                            accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - lt =
                            ((heavySplitLoop (specOracle d) fuel lv lidx
                            accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1 := by
                          have := hih.2.2.1; omega
                        have hpow_step : 2 ^ ((heavySplitLoop (specOracle d) fuel lv lidx
                            accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - lt) ≤ dagLen d cur := by
                          rw [hsub_lt]
                          have h1 : 2 ^ (((heavySplitLoop (specOracle d) fuel lv lidx
                              accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) + 1) =
                              2 * 2 ^ ((heavySplitLoop (specOracle d) fuel lv lidx
                              accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1)) := by
                            show _ * 2 = 2 * _; exact Nat.mul_comm _ _
                          have h2 := hih.2.2.2.1
                          omega
                        refine ⟨?_, ?_, by omega, hpow_step, ?_, ?_⟩
                        · rw [hih.1, evalRope_ropeCat, evalRope, List.append_assoc,
                              ← List.append_assoc (dagEval d false lv), ← dagEval_cat hwf false hgv,
                              ← List.append_assoc (evalRope d false accL'), ← hdesc.2.2.2.1]
                        · rw [hih.2.1]
                          have := hdesc.2.2.2.2.1; omega
                        · have h3 := hih.2.2.2.2.1
                          rw [hsub_lt]
                          have hm : ((heavySplitLoop (specOracle d) fuel lv lidx
                              accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 2) =
                              ((heavySplitLoop (specOracle d) fuel lv lidx
                              accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 2) + (natLog2 d.length + 2) :=
                            Nat.succ_mul _ _
                          omega
                        · have h3 := hih.2.2.2.2.2
                          rw [hsub_lt]
                          have hm : ((heavySplitLoop (specOracle d) fuel lv lidx
                              accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1 + 1) * (natLog2 d.length + 1) =
                              ((heavySplitLoop (specOracle d) fuel lv lidx
                              accL' (ropeCat (.gate rv) accR') (tk' + 1) pr' (lt + 1)).lightSwitches - (lt + 1) + 1) * (natLog2 d.length + 1) + (natLog2 d.length + 1) :=
                            Nat.succ_mul _ _
                          omega

theorem heavySplitExec_sound {d : StringDAG Bool} (hwf : WFDAG d) {u idx : Nat}
    (hu : u < d.length) (hidx : idx ≤ dagLen d u) :
    let r := heavySplitExec (specOracle d) u idx
    evalRope d false r.leftRope = (dagEval d false u).take idx ∧
    evalRope d false r.rightRope = (dagEval d false u).drop idx ∧
    evalRope d false r.leftRope ++ evalRope d false r.rightRope = dagEval d false u ∧
    2 ^ r.lightSwitches ≤ dagLen d u ∧
    r.lightSwitches ≤ natLog2 (dagLen d u) ∧
    r.takenHops ≤ (r.lightSwitches + 1) * (natLog2 d.length + 2) ∧
    r.probes ≤ (r.lightSwitches + 1) * (natLog2 d.length + 1) := by
  unfold heavySplitExec
  have h := heavySplitLoop_sound hwf (u + 1) u idx .empty .empty 0 0 0 hu (by omega) hidx
  simp only [evalRope, List.nil_append, List.append_nil, List.length_nil, Nat.zero_add,
             Nat.sub_zero] at h
  have htd := list_take_drop_of_append h.1 h.2.1
  exact ⟨htd.1, htd.2, h.1, h.2.2.2.1, le_natLog2_of_pow2_le h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

-- ============================================================================
-- LEFT-HEAVY BOUNDARY TIGHTENING (`IsLeftHeavyDAG` -> `O(log(idx+2) * log |D|)`)
-- ============================================================================

/-- A `StringDAG` is left-heavy when every `cat l r` satisfies `dagLen d r ≤ dagLen d l`
    (true for BOTH `Fibonacci(k)` and `ThueMorse(k)` for every `k`!). -/
def IsLeftHeavyDAG (d : StringDAG Bool) : Prop :=
  ∀ (u l r : Nat), d[u]? = some (DAGGate.cat l r) → dagLen d r ≤ dagLen d l

theorem heavyJumpSpec_leftHeavy_offset_zero {d : StringDAG Bool} (hlh : IsLeftHeavyDAG d) :
    ∀ (j u : Nat), (heavyJumpSpec d u j).offset = 0
  | 0, u => by
      simp only [heavyJumpSpec]
      cases hg : d[u]? with
      | none => rfl
      | some g =>
          cases g with
          | sym _ => rfl
          | cat l r =>
              have hle := hlh u l r hg
              simp [hle]
  | j + 1, u => by
      simp only [heavyJumpSpec, composeHeavy,
                 heavyJumpSpec_leftHeavy_offset_zero hlh j u,
                 heavyJumpSpec_leftHeavy_offset_zero hlh j _]

theorem heavyDescendLoop_leftHeavy_idx_eq {d : StringDAG Bool} (hlh : IsLeftHeavyDAG d) :
    ∀ (j cur cidx : Nat) (pref suff : RopeTree) (tk pr : Nat),
      (heavyDescendLoop (specOracle d) j cur cidx pref suff tk pr).2.1 = cidx
  | 0, cur, cidx, pref, suff, tk, pr => by
      simp only [heavyDescendLoop, specOracle_heavyAt, specOracle_metaAt,
                 heavyJumpSpec_leftHeavy_offset_zero hlh 0 cur, Nat.sub_zero]
      split <;> rfl
  | j + 1, cur, cidx, pref, suff, tk, pr => by
      simp only [heavyDescendLoop, specOracle_heavyAt, specOracle_metaAt,
                 heavyJumpSpec_leftHeavy_offset_zero hlh (j + 1) cur, Nat.sub_zero]
      split
      · exact heavyDescendLoop_leftHeavy_idx_eq hlh j _ cidx _ _ _ _
      · exact heavyDescendLoop_leftHeavy_idx_eq hlh j cur cidx pref suff tk (pr + 1)

/-- On ANY left-heavy DAG (including `Fibonacci(k)` and `ThueMorse(k)`!), `heavyCharAtExec`
    achieves:
      - At `idx = 0`: `lightSwitches = 0`, `takenHops ≤ natLog2 (dagHeight d u) + 1 ≤ natLog2 |D| + 1`!
      - At `1 ≤ idx < len`: `lightSwitches ≤ natLog2 idx + 1` and
        `takenHops ≤ (natLog2 idx + 2) * (natLog2 |D| + 2)` (`O(log(idx+2) * log |D|)`!) -/
theorem heavyCharAtExec_leftHeavy_bound {d : StringDAG Bool} (hwf : WFDAG d) (hlh : IsLeftHeavyDAG d)
    {u idx : Nat} (hu : u < d.length) (hidx : idx < dagLen d u) :
    let r := heavyCharAtExec (specOracle d) u idx
    (idx = 0 → r.lightSwitches = 0 ∧ r.takenHops ≤ natLog2 (dagHeight d u) + 1) ∧
    (1 ≤ idx → r.lightSwitches ≤ natLog2 idx + 1 ∧
               r.takenHops ≤ (natLog2 idx + 2) * (natLog2 d.length + 2)) := by
  have hsound := heavyCharAtExec_sound hwf hu hidx
  unfold heavyCharAtExec heavyCharAtLoop
  simp only [specOracle_metaAt]
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
      cases g with
      | sym b =>
          have hcat : (specMeta d u).isCat = false := by simp [specMeta, hg]
          simp only [hcat, Bool.not_false, ↓reduceIte]
          exact ⟨fun _ => ⟨by trivial, Nat.zero_le _⟩, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
      | cat l0 r0 =>
          have hcat : (specMeta d u).isCat = true := by simp [specMeta, hg]
          have hht : (specMeta d u).height = dagHeight d u := specMeta_height_eq hu
          simp only [hcat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hht]
          have hdist_lt : heavyDist d idx u < 2 ^ (natLog2 (dagHeight d u) + 1) := by
            have h1 : heavyDist d idx u ≤ dagHeight d u := heavyDist_le_dagHeight d u u idx
            have h2 := lt_pow2_natLog2_succ (dagHeight d u)
            omega
          have hdesc := heavyDescendLoop_sound hwf (natLog2 (dagHeight d u)) u idx .empty .empty 0 0 hu hidx hdist_lt
          have hlidx_eq := heavyDescendLoop_leftHeavy_idx_eq hlh (natLog2 (dagHeight d u)) u idx .empty .empty 0 0
          generalize hdr : heavyDescendLoop (specOracle d) (natLog2 (dagHeight d u)) u idx .empty .empty 0 0 = dr at hdesc hlidx_eq ⊢
          rcases dr with ⟨v, lidx, pref', suff', tk', pr'⟩
          dsimp only at hdesc hlidx_eq ⊢
          rw [hlidx_eq] at hdesc ⊢
          have hv_lt : v < d.length := Nat.lt_of_le_of_lt hdesc.1 hu
          cases hgv : d[v]? with
          | none => rw [List.getElem?_eq_getElem hv_lt] at hgv; cases hgv
          | some gv =>
              cases gv with
              | sym bv =>
                  have hv_cat : (specMeta d v).isCat = false := by simp [specMeta, hgv]
                  simp only [hv_cat, Bool.not_false, ↓reduceIte]
                  have htk' : tk' ≤ natLog2 (dagHeight d u) + 1 := by
                    have := hdesc.2.2.2.2.2.2.1; omega
                  have hlog : natLog2 (dagHeight d u) ≤ natLog2 d.length :=
                    natLog2_mono (Nat.le_of_lt (dagHeight_lt_size d hu))
                  refine ⟨fun _ => ⟨by trivial, htk'⟩, fun _ => ⟨Nat.zero_le _, ?_⟩⟩
                  calc
                    tk' ≤ natLog2 d.length + 2 := by omega
                    _ = 1 * (natLog2 d.length + 2) := (Nat.one_mul _).symm
                    _ ≤ (natLog2 idx + 2) * (natLog2 d.length + 2) := Nat.mul_le_mul_right _ (by omega)
              | cat lv rv =>
                  have hv_cat : (specMeta d v).isCat = true := by simp [specMeta, hgv]
                  have hwf_v := hwf v (.cat lv rv) hgv
                  simp only [WFGate] at hwf_v
                  have hlv_lt : lv < d.length := by omega
                  have hrv_lt : rv < d.length := by omega
                  have hml_id : (specMeta d v).leftId = lv := by simp [specMeta, hgv]
                  have hmr_id : (specMeta d v).rightId = rv := by simp [specMeta, hgv]
                  have hml_len : (specMeta d lv).len = dagLen d lv := specMeta_len_eq hlv_lt
                  have hmr_len : (specMeta d rv).len = dagLen d rv := specMeta_len_eq hrv_lt
                  have hlr : dagLen d rv ≤ dagLen d lv := hlh v lv rv hgv
                  have hdv := heavyDist_cat hwf idx hgv
                  rw [hdesc.2.2.1] at hdv
                  simp only [hlr, ↓reduceIte] at hdv
                  have hl_le : dagLen d lv ≤ idx := by
                    match Nat.lt_or_ge idx (dagLen d lv) with
                    | Or.inl hbad => simp only [hbad, ↓reduceIte] at hdv; exact False.elim (by omega)
                    | Or.inr hok => exact hok
                  have hl_pos : 1 ≤ dagLen d lv := dagLen_pos d lv
                  simp only [hv_cat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                             hml_id, hmr_id, hml_len, hmr_len, hlr]
                  constructor
                  · intro hidx0; exact False.elim (by omega)
                  · intro _
                    have hlen_v : dagLen d v = dagLen d lv + dagLen d rv := dagLen_cat hwf hgv
                    have hih := heavyCharAtLoop_sound hwf u rv (idx - dagLen d lv) (tk' + 1) pr' 1
                      hrv_lt (by have := hdesc.1; omega) (by have := hdesc.2.1; omega)
                    have hrv_le_idx : dagLen d rv ≤ idx := by omega
                    have hpow_idx : 2 ^ ((heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).lightSwitches - 1) ≤ idx :=
                      Nat.le_trans hih.2.2.1 hrv_le_idx
                    have hlt_sub : (heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).lightSwitches - 1 ≤ natLog2 idx :=
                      le_natLog2_of_pow2_le hpow_idx
                    have hlt_le : (heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).lightSwitches ≤ natLog2 idx + 1 := by
                      have := hih.2.1; omega
                    have htk_le : (heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).takenHops ≤
                        (natLog2 idx + 2) * (natLog2 d.length + 2) := by
                      have htk_s : (heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).takenHops ≤
                          (tk' + 1) + ((heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).lightSwitches - 1 + 1) * (natLog2 d.length + 2) :=
                        hih.2.2.2.1
                      have hlog : natLog2 (dagHeight d u) ≤ natLog2 d.length :=
                        natLog2_mono (Nat.le_of_lt (dagHeight_lt_size d hu))
                      have htk'_le : tk' + 1 ≤ natLog2 d.length + 2 := by
                        have := hdesc.2.2.2.2.2.2.1; omega
                      have hm1 : ((heavyCharAtLoop (specOracle d) u rv (idx - dagLen d lv) (tk' + 1) pr' 1).lightSwitches - 1 + 1) * (natLog2 d.length + 2) ≤
                          (natLog2 idx + 1) * (natLog2 d.length + 2) :=
                        Nat.mul_le_mul_right _ (by omega)
                      have hm2 : (natLog2 idx + 2) * (natLog2 d.length + 2) =
                          (natLog2 idx + 1) * (natLog2 d.length + 2) + (natLog2 d.length + 2) :=
                        Nat.succ_mul _ _
                      omega
                    exact ⟨hlt_le, htk_le⟩

-- ============================================================================
-- SECTION 6: `Fibonacci(k)` & `ThueMorse(k)` APERIODIC DAG FAMILIES,
--            EXPONENTIAL SEPARATION OVER 67C3, & EXACT `popcount` TIGHTNESS
-- ============================================================================

/-- Standard Fibonacci words: `fibWord 0 = [0]`, `fibWord 1 = [0, 1]`,
    `fibWord (n + 2) = fibWord (n + 1) ++ fibWord n`. -/
def fibWord : Nat → List Bool
  | 0 => [false]
  | 1 => [false, true]
  | n + 2 => fibWord (n + 1) ++ fibWord n

/-- Linear-size Fibonacci DAG (`|D| = k + 2`, root `k + 1`, height `k`, `eval (k + 1) = fibWord k`). -/
def fibDAG : Nat → StringDAG Bool
  | 0 => [.sym true, .sym false]
  | k + 1 => fibDAG k ++ [.cat (k + 1) k]

theorem fibDAG_length : ∀ k : Nat, (fibDAG k).length = k + 2
  | 0 => rfl
  | k + 1 => by simp [fibDAG, fibDAG_length k]

theorem fibDAG_getElem?_zero (k : Nat) : (fibDAG k)[0]? = some (.sym true) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [fibDAG]
      rw [List.getElem?_append_left (by rw [fibDAG_length]; omega)]
      exact ih

theorem fibDAG_getElem?_one (k : Nat) : (fibDAG k)[1]? = some (.sym false) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [fibDAG]
      rw [List.getElem?_append_left (by rw [fibDAG_length]; omega)]
      exact ih

theorem fibDAG_getElem?_cat : ∀ (k i : Nat), i + 2 < (fibDAG k).length →
    (fibDAG k)[i + 2]? = some (.cat (i + 1) i)
  | 0, i, hi => by simp [fibDAG] at hi; omega
  | k + 1, i, hi => by
      simp only [fibDAG]
      rw [fibDAG_length] at hi
      match Nat.lt_or_ge (i + 2) (k + 2) with
      | Or.inl hlt =>
          rw [List.getElem?_append_left (by rw [fibDAG_length]; exact hlt)]
          exact fibDAG_getElem?_cat k i (by rw [fibDAG_length]; exact hlt)
      | Or.inr hge =>
          have hi_eq : i = k := by omega
          subst hi_eq
          rw [List.getElem?_append_right (by rw [fibDAG_length]; exact Nat.le_refl _)]
          simp [fibDAG_length]

theorem fibDAG_wf (k : Nat) : WFDAG (fibDAG k) := by
  intro u g hg
  have hu : u < (fibDAG k).length := by
    match Nat.lt_or_ge u (fibDAG k).length with
    | Or.inl h => exact h
    | Or.inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
  match u with
  | 0 => rw [fibDAG_getElem?_zero] at hg; cases hg; trivial
  | 1 => rw [fibDAG_getElem?_one] at hg; cases hg; trivial
  | i + 2 =>
      rw [fibDAG_getElem?_cat k i hu] at hg
      cases hg
      exact ⟨by omega, by omega⟩

theorem fibDAG_len (k : Nat) : ∀ u, u < (fibDAG k).length → dagLen (fibDAG k) u = fibNat u := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
      match u with
      | 0 => exact dagLen_sym (fibDAG_getElem?_zero k)
      | 1 => exact dagLen_sym (fibDAG_getElem?_one k)
      | i + 2 =>
          have hcat := fibDAG_getElem?_cat k i hu
          rw [dagLen_cat (fibDAG_wf k) hcat, ih (i + 1) (by omega) (by omega),
              ih i (by omega) (by omega)]
          rfl

theorem fibDAG_height (k : Nat) :
    ∀ u, u < (fibDAG k).length → dagHeight (fibDAG k) u = if u = 0 then 0 else u - 1 := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
      match u with
      | 0 => exact dagHeight_sym (fibDAG_getElem?_zero k)
      | 1 => exact dagHeight_sym (fibDAG_getElem?_one k)
      | i + 2 =>
          have hcat := fibDAG_getElem?_cat k i hu
          rw [dagHeight_cat (fibDAG_wf k) hcat, ih (i + 1) (by omega) (by omega),
              ih i (by omega) (by omega)]
          cases i with
          | zero => rfl
          | succ m =>
              have hne1 : ¬ (m + 1 + 1 = 0) := by omega
              have hne2 : ¬ (m + 1 = 0) := by omega
              have hne3 : ¬ (m + 1 + 2 = 0) := by omega
              simp only [hne1, hne2, hne3, ↓reduceIte]
              omega

theorem fibDAG_eval (k : Nat) :
    ∀ i, i + 1 < (fibDAG k).length → dagEval (fibDAG k) false (i + 1) = fibWord i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
      match i with
      | 0 => exact dagEval_sym false (fibDAG_getElem?_one k)
      | 1 =>
          have hcat := fibDAG_getElem?_cat k 0 hi
          rw [dagEval_cat (fibDAG_wf k) false hcat,
              dagEval_sym false (fibDAG_getElem?_one k),
              dagEval_sym false (fibDAG_getElem?_zero k)]
          rfl
      | m + 2 =>
          have hcat := fibDAG_getElem?_cat k (m + 1) hi
          rw [dagEval_cat (fibDAG_wf k) false hcat,
              ih (m + 1) (by omega) (by omega), ih m (by omega) (by omega)]
          rfl

theorem fibDAG_isLeftHeavy (k : Nat) : IsLeftHeavyDAG (fibDAG k) := by
  intro u l r hg
  have hu : u < (fibDAG k).length := by
    match Nat.lt_or_ge u (fibDAG k).length with
    | Or.inl h => exact h
    | Or.inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
  match u with
  | 0 => rw [fibDAG_getElem?_zero] at hg; cases hg
  | 1 => rw [fibDAG_getElem?_one] at hg; cases hg
  | i + 2 =>
      rw [fibDAG_getElem?_cat k i hu] at hg
      cases hg
      rw [fibDAG_len k r (by omega), fibDAG_len k (r + 1) (by omega)]
      exact fibNat_mono_step r

/-- Standard Thue-Morse words `tmWord k` and duals `tmDual k` (length `2^k`). -/
def tmWordPair : Nat → List Bool × List Bool
  | 0 => ([false], [true])
  | k + 1 =>
      let (a, b) := tmWordPair k
      (a ++ b, b ++ a)

def tmWord (k : Nat) : List Bool := (tmWordPair k).1
def tmDual (k : Nat) : List Bool := (tmWordPair k).2

/-- Linear-size Thue-Morse DAG (`|D| = 2*k + 2`, root `2*k`, height `k`, `eval (2*k) = tmWord k`). -/
def tmDAG : Nat → StringDAG Bool
  | 0 => [.sym false, .sym true]
  | k + 1 => tmDAG k ++ [.cat (2 * k) (2 * k + 1), .cat (2 * k + 1) (2 * k)]

theorem tmDAG_length : ∀ k : Nat, (tmDAG k).length = 2 * k + 2
  | 0 => rfl
  | k + 1 => by simp [tmDAG, tmDAG_length k]; omega

theorem tmDAG_getElem?_zero (k : Nat) : (tmDAG k)[0]? = some (.sym false) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [tmDAG]
      rw [List.getElem?_append_left (by rw [tmDAG_length]; omega)]
      exact ih

theorem tmDAG_getElem?_one (k : Nat) : (tmDAG k)[1]? = some (.sym true) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [tmDAG]
      rw [List.getElem?_append_left (by rw [tmDAG_length]; omega)]
      exact ih

theorem tmDAG_getElem?_cat : ∀ (k u : Nat), 2 ≤ u → u < (tmDAG k).length →
    (tmDAG k)[u]? =
      if u % 2 = 0 then some (.cat (u - 2) (u - 1)) else some (.cat (u - 2) (u - 3))
  | 0, u, hge, hlt => by simp [tmDAG] at hlt; omega
  | k + 1, u, hge, hlt => by
      simp only [tmDAG]
      rw [tmDAG_length] at hlt
      match Nat.lt_or_ge u (2 * k + 2) with
      | Or.inl hu_lt =>
          rw [List.getElem?_append_left (by rw [tmDAG_length]; exact hu_lt)]
          exact tmDAG_getElem?_cat k u hge (by rw [tmDAG_length]; exact hu_lt)
      | Or.inr hu_ge =>
          rw [List.getElem?_append_right (by rw [tmDAG_length]; exact hu_ge)]
          have hsub : u - (tmDAG k).length = 0 ∨ u - (tmDAG k).length = 1 := by
            rw [tmDAG_length]; omega
          cases hsub with
          | inl h0 =>
              have hu_eq : u = 2 * k + 2 := by rw [tmDAG_length] at h0; omega
              rw [h0]; subst hu_eq
              have hmod : (2 * k + 2) % 2 = 0 := by omega
              simp only [List.getElem?_cons_zero, hmod, ↓reduceIte]
              have h1 : 2 * k + 2 - 2 = 2 * k := by omega
              have h2 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
              rw [h1, h2]
          | inr h1 =>
              have hu_eq : u = 2 * k + 3 := by rw [tmDAG_length] at h1; omega
              rw [h1]; subst hu_eq
              have hmod : ¬ ((2 * k + 3) % 2 = 0) := by omega
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hmod, ↓reduceIte]
              have ha : 2 * k + 3 - 2 = 2 * k + 1 := by omega
              have hb : 2 * k + 3 - 3 = 2 * k := by omega
              rw [ha, hb]

theorem tmDAG_wf (k : Nat) : WFDAG (tmDAG k) := by
  intro u g hg
  have hu : u < (tmDAG k).length := by
    match Nat.lt_or_ge u (tmDAG k).length with
    | Or.inl h => exact h
    | Or.inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
  match Nat.lt_or_ge u 2 with
  | Or.inl hlt2 =>
      cases u with
      | zero => rw [tmDAG_getElem?_zero] at hg; cases hg; trivial
      | succ m =>
          have hm : m = 0 := by omega
          subst hm
          rw [tmDAG_getElem?_one] at hg; cases hg; trivial
  | Or.inr hge2 =>
      rw [tmDAG_getElem?_cat k u hge2 hu] at hg
      split at hg
      · cases hg; exact ⟨by omega, by omega⟩
      · cases hg; exact ⟨by omega, by omega⟩

theorem tmDAG_len (k : Nat) : ∀ u, u < (tmDAG k).length → dagLen (tmDAG k) u = 2 ^ (u / 2) := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
      match Nat.lt_or_ge u 2 with
      | Or.inl hlt2 =>
          cases u with
          | zero => exact dagLen_sym (tmDAG_getElem?_zero k)
          | succ m =>
              have hm : m = 0 := by omega
              subst hm
              exact dagLen_sym (tmDAG_getElem?_one k)
      | Or.inr hge2 =>
          have hcat := tmDAG_getElem?_cat k u hge2 hu
          split at hcat
          · rw [dagLen_cat (tmDAG_wf k) hcat, ih (u - 2) (by omega) (by omega),
                ih (u - 1) (by omega) (by omega)]
            have hd1 : (u - 2) / 2 = u / 2 - 1 := by omega
            have hd2 : (u - 1) / 2 = u / 2 - 1 := by omega
            have hup : u / 2 = (u / 2 - 1) + 1 := by omega
            rw [hd1, hd2]
            have hp : 2 ^ (u / 2) = 2 ^ (u / 2 - 1) * 2 := by
              conv => lhs; rw [hup]
              rfl
            omega
          · rw [dagLen_cat (tmDAG_wf k) hcat, ih (u - 2) (by omega) (by omega),
                ih (u - 3) (by omega) (by omega)]
            have hd1 : (u - 2) / 2 = u / 2 - 1 := by omega
            have hd2 : (u - 3) / 2 = u / 2 - 1 := by omega
            have hup : u / 2 = (u / 2 - 1) + 1 := by omega
            rw [hd1, hd2]
            have hp : 2 ^ (u / 2) = 2 ^ (u / 2 - 1) * 2 := by
              conv => lhs; rw [hup]
              rfl
            omega

theorem tmDAG_height (k : Nat) : ∀ u, u < (tmDAG k).length → dagHeight (tmDAG k) u = u / 2 := by
  intro u hu
  induction u using Nat.strongRecOn with
  | ind u ih =>
      match Nat.lt_or_ge u 2 with
      | Or.inl hlt2 =>
          cases u with
          | zero => exact dagHeight_sym (tmDAG_getElem?_zero k)
          | succ m =>
              have hm : m = 0 := by omega
              subst hm
              exact dagHeight_sym (tmDAG_getElem?_one k)
      | Or.inr hge2 =>
          have hcat := tmDAG_getElem?_cat k u hge2 hu
          split at hcat
          · rw [dagHeight_cat (tmDAG_wf k) hcat, ih (u - 2) (by omega) (by omega),
                ih (u - 1) (by omega) (by omega)]
            omega
          · rw [dagHeight_cat (tmDAG_wf k) hcat, ih (u - 2) (by omega) (by omega),
                ih (u - 3) (by omega) (by omega)]
            omega

theorem tmDAG_eval_pair (k : Nat) :
    ∀ i, i ≤ k →
      dagEval (tmDAG k) false (2 * i) = tmWord i ∧
      dagEval (tmDAG k) false (2 * i + 1) = tmDual i := by
  intro i hi
  induction i with
  | zero =>
      exact ⟨dagEval_sym false (tmDAG_getElem?_zero k), dagEval_sym false (tmDAG_getElem?_one k)⟩
  | succ m ih =>
      have ihm := ih (by omega)
      have hl : (tmDAG k).length = 2 * k + 2 := tmDAG_length k
      have heven : (tmDAG k)[2 * (m + 1)]? = some (.cat (2 * m) (2 * m + 1)) := by
        have h := tmDAG_getElem?_cat k (2 * (m + 1)) (by omega) (by omega)
        have hmod : (2 * (m + 1)) % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte] at h
        have h1 : 2 * (m + 1) - 2 = 2 * m := by omega
        have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h1, h2] at h; exact h
      have hodd : (tmDAG k)[2 * (m + 1) + 1]? = some (.cat (2 * m + 1) (2 * m)) := by
        have h := tmDAG_getElem?_cat k (2 * (m + 1) + 1) (by omega) (by omega)
        have hmod : ¬ ((2 * (m + 1) + 1) % 2 = 0) := by omega
        simp only [hmod, ↓reduceIte] at h
        have h1 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
        have h2 : 2 * (m + 1) + 1 - 3 = 2 * m := by omega
        rw [h1, h2] at h; exact h
      constructor
      · rw [dagEval_cat (tmDAG_wf k) false heven, ihm.1, ihm.2]; rfl
      · rw [dagEval_cat (tmDAG_wf k) false hodd, ihm.1, ihm.2]; rfl

theorem tmDAG_isLeftHeavy (k : Nat) : IsLeftHeavyDAG (tmDAG k) := by
  intro u l r hg
  have hu : u < (tmDAG k).length := by
    match Nat.lt_or_ge u (tmDAG k).length with
    | Or.inl h => exact h
    | Or.inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
  match Nat.lt_or_ge u 2 with
  | Or.inl hlt2 =>
      cases u with
      | zero => rw [tmDAG_getElem?_zero] at hg; cases hg
      | succ m =>
          have hm : m = 0 := by omega
          subst hm; rw [tmDAG_getElem?_one] at hg; cases hg
  | Or.inr hge2 =>
      rw [tmDAG_getElem?_cat k u hge2 hu] at hg
      split at hg
      · cases hg
        rw [tmDAG_len k (u - 1) (by omega), tmDAG_len k (u - 2) (by omega)]
        have : (u - 1) / 2 = (u - 2) / 2 := by omega
        rw [this]; exact Nat.le_refl _
      · cases hg
        rw [tmDAG_len k (u - 3) (by omega), tmDAG_len k (u - 2) (by omega)]
        have : (u - 3) / 2 = (u - 2) / 2 := by omega
        rw [this]; exact Nat.le_refl _

/-- **HONEST INTERIOR TIGHTNESS LEMMA (`tmDAG_heavyCharAtLoop_lightSwitches_eq_popcount`)**:
    On `tmDAG k`, for EVERY gate `u < 2*k + 2` and EVERY `idx < 2^(u/2)`, heavy-path binary
    lifting performs EXACLY `natPopcount idx` light switches! -/
theorem tmDAG_heavyCharAtLoop_lightSwitches_eq_popcount (k : Nat) :
    ∀ (fuel u idx tk pr lt : Nat),
      u < (tmDAG k).length → u < fuel → idx < 2 ^ (u / 2) →
      (heavyCharAtLoop (specOracle (tmDAG k)) fuel u idx tk pr lt).lightSwitches = lt + natPopcount idx
  | 0, u, _, _, _, _, _, huf, _ => False.elim (by omega)
  | fuel + 1, u, idx, tk, pr, lt, hu, huf, hidx => by
      have hwf := tmDAG_wf k
      have hlh := tmDAG_isLeftHeavy k
      have hlen_u : dagLen (tmDAG k) u = 2 ^ (u / 2) := tmDAG_len k u hu
      unfold heavyCharAtLoop
      simp only [specOracle_metaAt]
      match Nat.lt_or_ge u 2 with
      | Or.inl hlt2 =>
          have hcat : (specMeta (tmDAG k) u).isCat = false := by
            cases u with
            | zero => simp [specMeta, tmDAG_getElem?_zero]
            | succ m =>
                have hm : m = 0 := by omega
                subst hm; simp [specMeta, tmDAG_getElem?_one]
          have hidx0 : idx = 0 := by
            have hu2 : u / 2 = 0 := by omega
            rw [hu2] at hidx; omega
          subst hidx0
          simp [hcat, natPopcount_zero]
      | Or.inr hge2 =>
          have hgu := tmDAG_getElem?_cat k u hge2 hu
          have hcat : (specMeta (tmDAG k) u).isCat = true := by
            split at hgu <;> simp [specMeta, hgu]
          have hht : (specMeta (tmDAG k) u).height = dagHeight (tmDAG k) u := specMeta_height_eq hu
          simp only [hcat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hht]
          have hidx_len : idx < dagLen (tmDAG k) u := by rw [hlen_u]; exact hidx
          have hdist_lt : heavyDist (tmDAG k) idx u < 2 ^ (natLog2 (dagHeight (tmDAG k) u) + 1) := by
            have h1 : heavyDist (tmDAG k) idx u ≤ dagHeight (tmDAG k) u := heavyDist_le_dagHeight (tmDAG k) u u idx
            have h2 := lt_pow2_natLog2_succ (dagHeight (tmDAG k) u)
            omega
          have hdesc := heavyDescendLoop_sound hwf (natLog2 (dagHeight (tmDAG k) u)) u idx .empty .empty tk pr
            hu hidx_len hdist_lt
          have hlidx_eq := heavyDescendLoop_leftHeavy_idx_eq hlh (natLog2 (dagHeight (tmDAG k) u)) u idx .empty .empty tk pr
          generalize hdr : heavyDescendLoop (specOracle (tmDAG k)) (natLog2 (dagHeight (tmDAG k) u)) u idx .empty .empty tk pr = dr at hdesc hlidx_eq ⊢
          rcases dr with ⟨v, lidx, pref', suff', tk', pr'⟩
          dsimp only at hdesc hlidx_eq ⊢
          rw [hlidx_eq] at hdesc ⊢
          have hv_lt : v < (tmDAG k).length := Nat.lt_of_le_of_lt hdesc.1 hu
          have hlen_v : dagLen (tmDAG k) v = 2 ^ (v / 2) := tmDAG_len k v hv_lt
          cases hgv : (tmDAG k)[v]? with
          | none => rw [List.getElem?_eq_getElem hv_lt] at hgv; cases hgv
          | some gv =>
              cases gv with
              | sym bv =>
                  have hv_cat : (specMeta (tmDAG k) v).isCat = false := by simp [specMeta, hgv]
                  have hlv : dagLen (tmDAG k) v = 1 := dagLen_sym hgv
                  have hidx0 : idx = 0 := by have := hdesc.2.1; omega
                  subst hidx0
                  simp [hv_cat, natPopcount_zero]
              | cat lv rv =>
                  have hv_cat : (specMeta (tmDAG k) v).isCat = true := by simp [specMeta, hgv]
                  have hv_ge2 : 2 ≤ v := by
                    match Nat.lt_or_ge v 2 with
                    | Or.inr h => exact h
                    | Or.inl hltv =>
                        cases v with
                        | zero => rw [tmDAG_getElem?_zero] at hgv; cases hgv
                        | succ m =>
                            have hm : m = 0 := by omega
                            subst hm; rw [tmDAG_getElem?_one] at hgv; cases hgv
                  have hwf_v := hwf v (.cat lv rv) hgv
                  simp only [WFGate] at hwf_v
                  have hlv_lt : lv < (tmDAG k).length := by omega
                  have hrv_lt : rv < (tmDAG k).length := by omega
                  have hml_id : (specMeta (tmDAG k) v).leftId = lv := by simp [specMeta, hgv]
                  have hmr_id : (specMeta (tmDAG k) v).rightId = rv := by simp [specMeta, hgv]
                  have hml_len : (specMeta (tmDAG k) lv).len = dagLen (tmDAG k) lv := specMeta_len_eq hlv_lt
                  have hmr_len : (specMeta (tmDAG k) rv).len = dagLen (tmDAG k) rv := specMeta_len_eq hrv_lt
                  have hlr : dagLen (tmDAG k) rv ≤ dagLen (tmDAG k) lv := hlh v lv rv hgv
                  have hdv := heavyDist_cat hwf idx hgv
                  rw [hdesc.2.2.1] at hdv
                  simp only [hlr, ↓reduceIte] at hdv
                  have hl_le : dagLen (tmDAG k) lv ≤ idx := by
                    match Nat.lt_or_ge idx (dagLen (tmDAG k) lv) with
                    | Or.inl hbad => simp only [hbad, ↓reduceIte] at hdv; exact False.elim (by omega)
                    | Or.inr hok => exact hok
                  have hcat_v := tmDAG_getElem?_cat k v hv_ge2 hv_lt
                  rw [hgv] at hcat_v
                  have hdiv_lr : lv / 2 = v / 2 - 1 ∧ rv / 2 = v / 2 - 1 := by
                    split at hcat_v
                    · cases hcat_v; exact ⟨by omega, by omega⟩
                    · cases hcat_v; exact ⟨by omega, by omega⟩
                  have hlv_pow : dagLen (tmDAG k) lv = 2 ^ (v / 2 - 1) := by
                    rw [tmDAG_len k lv hlv_lt, hdiv_lr.1]
                  have hrv_pow : dagLen (tmDAG k) rv = 2 ^ (v / 2 - 1) := by
                    rw [tmDAG_len k rv hrv_lt, hdiv_lr.2]
                  have hidx_pos : 1 ≤ idx := by
                    have := pow2_pos (v / 2 - 1); omega
                  have hmsb : v / 2 - 1 = natLog2 idx := by
                    have h1 : 2 ^ (v / 2 - 1) ≤ idx := by omega
                    have h2 : idx < 2 ^ ((v / 2 - 1) + 1) := by
                      have hup : (v / 2 - 1) + 1 = v / 2 := by omega
                      rw [hup]; have := hdesc.2.1; omega
                    have hsp := natLog2_spec hidx_pos
                    have hle1 : v / 2 - 1 ≤ natLog2 idx := le_natLog2_of_pow2_le h1
                    have hle2 : natLog2 idx ≤ v / 2 - 1 := by
                      match Nat.lt_or_ge (v / 2 - 1) (natLog2 idx) with
                      | Or.inl hbad =>
                          have hp := pow2_mono (show (v / 2 - 1) + 1 ≤ natLog2 idx by omega)
                          omega
                      | Or.inr hok => exact hok
                    omega
                  have hrem_lt : idx - 2 ^ (v / 2 - 1) < 2 ^ (rv / 2) := by
                    rw [hdiv_lr.2]
                    have hu2 : v / 2 = (v / 2 - 1) + 1 := by omega
                    have hp : 2 ^ (v / 2) = 2 ^ (v / 2 - 1) * 2 := by
                      conv => lhs; rw [hu2]
                      rfl
                    have := hdesc.2.1; omega
                  simp only [hv_cat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                             hml_id, hmr_id, hml_len, hmr_len, hlv_pow, hrv_pow, Nat.le_refl]
                  rw [tmDAG_heavyCharAtLoop_lightSwitches_eq_popcount k fuel rv (idx - 2 ^ (v / 2 - 1))
                        (tk' + 1) pr' (lt + 1) hrv_lt (by have := hdesc.1; omega) hrem_lt]
                  rw [hmsb]
                  have hpop := natPopcount_sub_msb hidx_pos
                  omega

/-- **HONEST INTERIOR TIGHTNESS THEOREM (`theorem_tmDAG_lightSwitches_eq_popcount`)**:
    On `ThueMorse(k)` (`|D| = 2*k + 2`, `M = 2^k`, `H = k`), heavy-path binary lifting takes
    EXACTLY `natPopcount idx` light switches for EVERY `idx < 2^k`:
      - `idx = 0` -> `0` light switches (`O(log |D|)` hops);
      - `idx = 2^r` (`r < k`) -> `1` light switch (`O(log |D|)` hops);
      - `idx = 2^k - 1` -> `k = log_2 M` light switches;
      - Interior `idx = altBits m` (`2*m ≤ k`) -> `m` light switches (`k/2 = Theta(log M)` at `m = k/2`). -/
theorem theorem_tmDAG_lightSwitches_eq_popcount (k : Nat) :
    (∀ idx, idx < 2 ^ k →
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) idx).lightSwitches = natPopcount idx) ∧
    (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) 0).lightSwitches = 0 ∧
    (∀ r, r < k →
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) (2 ^ r)).lightSwitches = 1) ∧
    (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) (2 ^ k - 1)).lightSwitches = k ∧
    (∀ m, 2 * m ≤ k →
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) (altBits m)).lightSwitches = m) := by
  have hall : ∀ idx, idx < 2 ^ k →
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) idx).lightSwitches = natPopcount idx := by
    intro idx hidx
    unfold heavyCharAtExec
    have h := tmDAG_heavyCharAtLoop_lightSwitches_eq_popcount k (2 * k + 1) (2 * k) idx 0 0 0
      (by rw [tmDAG_length]; omega) (by omega) (by simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using hidx)
    simpa using h
  refine ⟨hall, ?_, ?_, ?_, ?_⟩
  · rw [hall 0 (pow2_pos k)]; rfl
  · intro r hr
    rw [hall (2 ^ r) (pow2_strict_mono hr), natPopcount_pow2]
  · rw [hall (2 ^ k - 1) (by have := pow2_pos k; omega), natPopcount_pow2_sub_one]
  · intro m hm
    have hlt : altBits m < 2 ^ k := Nat.lt_of_lt_of_le (altBits_lt_pow2 m) (pow2_mono hm)
    rw [hall (altBits m) hlt, altBits_popcount]

/-- **HEADLINE THEOREM 2 (`theorem_heavyPath_binaryLifting_randomAccess_ologM_and_fib_ologD`)**:
    Complete soundness, universal `O((lightSwitches + 1) * log |D|)` / `O(log M * log |D|)`
    bound, Left-Heavy `O(log(idx+2) * log |D|)` boundary tightening on `Fibonacci(k)` and
    `ThueMorse(k)`, AND constructive exponential separation over 67C3's `H_pow = Theta(|D|)` barrier! -/
theorem theorem_heavyPath_binaryLifting_randomAccess_ologM_and_fib_ologD :
    -- (1) Universal soundness + `O((lightSwitches + 1) * log |D|)` / `O(log M * log |D|)` on ANY DAG
    (∀ (d : StringDAG Bool), WFDAG d → ∀ u idx, u < d.length → idx < dagLen d u →
      let rc := heavyCharAtExec (specOracle d) u idx
      let rs := heavySplitExec (specOracle d) u idx
      rc.bit = (dagEval d false u)[idx]?.getD false ∧
      rc.lightSwitches ≤ natLog2 (dagLen d u) ∧
      rc.takenHops ≤ (rc.lightSwitches + 1) * (natLog2 d.length + 2) ∧
      evalRope d false rs.leftRope = (dagEval d false u).take idx ∧
      evalRope d false rs.rightRope = (dagEval d false u).drop idx ∧
      rs.lightSwitches ≤ natLog2 (dagLen d u) ∧
      rs.takenHops ≤ (rs.lightSwitches + 1) * (natLog2 d.length + 2)) ∧
    -- (2) Left-heavy boundary `O(log |D|)` at `idx = 0` & `O(log(idx+2) * log |D|)` for `idx >= 1`
    --     on BOTH `Fibonacci(k)` (`|D| = k+2`, `H = k`, `M >= 2^(k/2)`) & `ThueMorse(k)` (`|D| = 2k+2`, `H = k`, `M = 2^k`)
    (∀ k : Nat,
      (fibDAG k).length = k + 2 ∧
      dagHeight (fibDAG k) (k + 1) = k ∧
      2 ^ ((k + 1) / 2) ≤ dagLen (fibDAG k) (k + 1) ∧
      (heavyCharAtExec (specOracle (fibDAG k)) (k + 1) 0).lightSwitches = 0 ∧
      (heavyCharAtExec (specOracle (fibDAG k)) (k + 1) 0).takenHops ≤ natLog2 k + 1 ∧
      (∀ idx, 1 ≤ idx → idx < dagLen (fibDAG k) (k + 1) →
        (heavyCharAtExec (specOracle (fibDAG k)) (k + 1) idx).lightSwitches ≤ natLog2 idx + 1 ∧
        (heavyCharAtExec (specOracle (fibDAG k)) (k + 1) idx).takenHops ≤
          (natLog2 idx + 2) * (natLog2 (k + 2) + 2))) ∧
    (∀ k : Nat,
      (tmDAG k).length = 2 * k + 2 ∧
      dagHeight (tmDAG k) (2 * k) = k ∧
      dagLen (tmDAG k) (2 * k) = 2 ^ k ∧
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) 0).lightSwitches = 0 ∧
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) 0).takenHops ≤ natLog2 k + 1 ∧
      (∀ idx, 1 ≤ idx → idx < 2 ^ k →
        (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) idx).lightSwitches = natPopcount idx ∧
        (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) idx).takenHops ≤
          (natLog2 idx + 2) * (natLog2 (2 * k + 2) + 2))) ∧
    -- (3) Constructive Exponential Separation: for EVERY constant `C`, `∃ k` where jump hops
    --     are strictly smaller than `dagHeight / C` on BOTH `Fibonacci(k)` and `ThueMorse(k)`!
    (∀ C : Nat, ∃ k : Nat,
      C * (leftSpineBoundaryExec (specOracle (fibDAG k)) (k + 1)).takenHops < dagHeight (fibDAG k) (k + 1) ∧
      C * (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) 0).takenHops < dagHeight (tmDAG k) (2 * k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hwf u idx hu hidx
    have hc := heavyCharAtExec_sound hwf hu hidx
    have hs := heavySplitExec_sound hwf hu (Nat.le_of_lt hidx)
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  · intro k
    have hwf := fibDAG_wf k
    have hlh := fibDAG_isLeftHeavy k
    have hlen_d : (fibDAG k).length = k + 2 := fibDAG_length k
    have hroot : k + 1 < (fibDAG k).length := by omega
    have hht : dagHeight (fibDAG k) (k + 1) = k := by
      have h := fibDAG_height k (k + 1) hroot
      have hne : ¬ (k + 1 = 0) := Nat.succ_ne_zero k
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel] at h
      exact h
    have hlen_r : dagLen (fibDAG k) (k + 1) = fibNat (k + 1) := fibDAG_len k (k + 1) hroot
    have hpos : 0 < dagLen (fibDAG k) (k + 1) := dagLen_pos (fibDAG k) (k + 1)
    have h0 := (heavyCharAtExec_leftHeavy_bound hwf hlh hroot hpos).1 rfl
    rw [hht] at h0
    refine ⟨hlen_d, hht, by rw [hlen_r]; exact fibNat_ge_pow2_half (k + 1), h0.1, h0.2, ?_⟩
    intro idx h1 hlt
    have hpos_b := (heavyCharAtExec_leftHeavy_bound hwf hlh hroot hlt).2 h1
    rw [hlen_d] at hpos_b
    exact hpos_b
  · intro k
    have hwf := tmDAG_wf k
    have hlh := tmDAG_isLeftHeavy k
    have hlen_d : (tmDAG k).length = 2 * k + 2 := tmDAG_length k
    have hroot : 2 * k < (tmDAG k).length := by omega
    have hht : dagHeight (tmDAG k) (2 * k) = k := by
      have h := tmDAG_height k (2 * k) hroot
      have hd : 2 * k / 2 = k := by omega
      rw [hd] at h; exact h
    have hlen_r : dagLen (tmDAG k) (2 * k) = 2 ^ k := by
      have h := tmDAG_len k (2 * k) hroot
      have hd : 2 * k / 2 = k := by omega
      rw [hd] at h; exact h
    have hpos : 0 < dagLen (tmDAG k) (2 * k) := dagLen_pos (tmDAG k) (2 * k)
    have h0 := (heavyCharAtExec_leftHeavy_bound hwf hlh hroot hpos).1 rfl
    rw [hht] at h0
    refine ⟨hlen_d, hht, hlen_r, h0.1, h0.2, ?_⟩
    intro idx h1 hlt
    have hlt_len : idx < dagLen (tmDAG k) (2 * k) := by rw [hlen_r]; exact hlt
    have hpos_b := (heavyCharAtExec_leftHeavy_bound hwf hlh hroot hlt_len).2 h1
    rw [hlen_d] at hpos_b
    exact ⟨(theorem_tmDAG_lightSwitches_eq_popcount k).1 idx hlt, hpos_b.2⟩
  · intro C
    let k : Nat := 2 ^ (2 * C + 5)
    refine ⟨k, ?_, ?_⟩
    · have hwf := fibDAG_wf k
      have hroot : k + 1 < (fibDAG k).length := by rw [fibDAG_length]; omega
      have hht : dagHeight (fibDAG k) (k + 1) = k := by
        have h := fibDAG_height k (k + 1) hroot
        have hne : ¬ (k + 1 = 0) := Nat.succ_ne_zero k
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel] at h
        exact h
      have hlb := leftSpineBoundaryExec_sound hwf hroot
      rw [hht] at hlb ⊢
      have hlog : natLog2 k = 2 * C + 5 := natLog2_pow2 (2 * C + 5)
      have hle : (leftSpineBoundaryExec (specOracle (fibDAG k)) (k + 1)).takenHops ≤ 2 * C + 8 := by
        omega
      have hmul := Nat.mul_le_mul_left C hle
      exact Nat.lt_of_le_of_lt hmul (const_mul_log_lt_pow2 C)
    · have hwf := tmDAG_wf k
      have hlh := tmDAG_isLeftHeavy k
      have hroot : 2 * k < (tmDAG k).length := by rw [tmDAG_length]; omega
      have hht : dagHeight (tmDAG k) (2 * k) = k := by
        have h := tmDAG_height k (2 * k) hroot
        have hd : 2 * k / 2 = k := by omega
        rw [hd] at h; exact h
      have h0 := (heavyCharAtExec_leftHeavy_bound hwf hlh hroot (dagLen_pos _ _)).1 rfl
      rw [hht] at h0 ⊢
      have hlog : natLog2 k = 2 * C + 5 := natLog2_pow2 (2 * C + 5)
      have hle : (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) 0).takenHops ≤ 2 * C + 8 := by
        omega
      have hmul := Nat.mul_le_mul_left C hle
      exact Nat.lt_of_le_of_lt hmul (const_mul_log_lt_pow2 C)

/-- Quantitative `k = 1000` Corollary (`theorem_fib1000_and_tm1000_le_12_hops`):
    On BOTH `Fibonacci(1000)` (`H = 1000`, `M ≥ 2^500`) and `ThueMorse(1000)` (`H = 1000`, `M = 2^1000`),
    ALL of `leftmostBit`, `compareToOne`, `stripTrailingOnes`, and `heavyCharAt 0` take `≤ 12` hops
    (an `> 83x` reduction below 67C3's height `H = 1000`!). -/
def k1000 : Nat := 1000

theorem theorem_fib1000_and_tm1000_le_12_hops :
    dagHeight (fibDAG k1000) (k1000 + 1) = 1000 ∧
    2 ^ (k1000 / 2) ≤ dagLen (fibDAG k1000) (k1000 + 1) ∧
    (leftSpineBoundaryExec (specOracle (fibDAG k1000)) (k1000 + 1)).takenHops ≤ 12 ∧
    (stripTrailingOnesExec (specOracle (fibDAG k1000)) (k1000 + 1)).takenHops ≤ 12 ∧
    (heavyCharAtExec (specOracle (fibDAG k1000)) (k1000 + 1) 0).takenHops ≤ 12 ∧
    dagHeight (tmDAG k1000) (2 * k1000) = 1000 ∧
    dagLen (tmDAG k1000) (2 * k1000) = 2 ^ k1000 ∧
    (leftSpineBoundaryExec (specOracle (tmDAG k1000)) (2 * k1000)).takenHops ≤ 12 ∧
    (stripTrailingOnesExec (specOracle (tmDAG k1000)) (2 * k1000)).takenHops ≤ 12 ∧
    (heavyCharAtExec (specOracle (tmDAG k1000)) (2 * k1000) 0).takenHops ≤ 12 := by
  have hk : k1000 = 1000 := rfl
  have hlog1000 : natLog2 k1000 = 9 := by decide
  have hfib_root : k1000 + 1 < (fibDAG k1000).length := by rw [fibDAG_length]; omega
  have hfib_ht : dagHeight (fibDAG k1000) (k1000 + 1) = 1000 := by
    have h := fibDAG_height k1000 (k1000 + 1) hfib_root; simp [hk] at h; exact h
  have hfib_len : 2 ^ (k1000 / 2) ≤ dagLen (fibDAG k1000) (k1000 + 1) := by
    rw [fibDAG_len k1000 (k1000 + 1) hfib_root]
    have hdiv : k1000 / 2 = (k1000 + 1) / 2 := by omega
    rw [hdiv]; exact fibNat_ge_pow2_half (k1000 + 1)
  have hfib_lb := leftSpineBoundaryExec_sound (fibDAG_wf k1000) hfib_root
  have hfib_st := stripTrailingOnesExec_sound (fibDAG_wf k1000) hfib_root
  have hfib_h0 := (heavyCharAtExec_leftHeavy_bound (fibDAG_wf k1000) (fibDAG_isLeftHeavy k1000)
    hfib_root (dagLen_pos _ _)).1 rfl
  have htm_root : 2 * k1000 < (tmDAG k1000).length := by rw [tmDAG_length]; omega
  have htm_ht : dagHeight (tmDAG k1000) (2 * k1000) = 1000 := by
    have h := tmDAG_height k1000 (2 * k1000) htm_root; simp [hk] at h; exact h
  have htm_len : dagLen (tmDAG k1000) (2 * k1000) = 2 ^ k1000 := by
    have h := tmDAG_len k1000 (2 * k1000) htm_root
    simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using h
  have htm_lb := leftSpineBoundaryExec_sound (tmDAG_wf k1000) htm_root
  have htm_st := stripTrailingOnesExec_sound (tmDAG_wf k1000) htm_root
  have htm_h0 := (heavyCharAtExec_leftHeavy_bound (tmDAG_wf k1000) (tmDAG_isLeftHeavy k1000)
    htm_root (dagLen_pos _ _)).1 rfl
  have hlog_eq : natLog2 1000 = 9 := by decide
  rw [hfib_ht, hlog_eq] at hfib_lb hfib_st hfib_h0
  rw [htm_ht, hlog_eq] at htm_lb htm_st htm_h0
  exact ⟨hfib_ht, hfib_len, by omega, by omega, by omega,
         htm_ht, htm_len, by omega, by omega, by omega⟩

-- ============================================================================
-- SECTION 7: ZERO-DEPENDENCY KERNEL WITNESSES ON `Fibonacci(100)` (`> 10^20` BITS)
--            AND `ThueMorse(60)` (`> 10^18` BITS) IN `<= 12` JUMP HOPS
-- ============================================================================

/-- Precomputed `O(|D| log |D|)` jump tables for `Fibonacci(100)` (`|D| = 102`, `H = 100`)
    and `ThueMorse(60)` (`|D| = 122`, `H = 60`). -/
def fib100DAG : StringDAG Bool := fibDAG 100
def fib100Tables : JumpTables := buildJumpTables fib100DAG
def fib100Oracle : JumpOracle := tableOracle fib100Tables

def tm60DAG : StringDAG Bool := tmDAG 60
def tm60Tables : JumpTables := buildJumpTables tm60DAG
def tm60Oracle : JumpOracle := tableOracle tm60Tables

/-- Expected 20-bit prefix of `Fibonacci(100)`: `01001010010010100101`. -/
def expectedFibPrefix20 : List Bool :=
  [false, true, false, false, true, false, true, false, false, true,
   false, false, true, false, true, false, false, true, false, true]

/-- Expected 20-bit prefix of `ThueMorse(60)`: `01101001100101101001`. -/
def expectedTMPrefix20 : List Bool :=
  [false, true, true, false, true, false, false, true, true, false,
   false, true, false, true, true, false, true, false, false, true]

/-- Single-pass kernel witness certifying ALL `Fibonacci(100)` (`> 10^20` bits) properties:
    `|D| = 102`, `height = 100`, `len = 927,372,692,193,078,999,176 > 10^20`, left-spine
    `leftmostBit` / `compareToOne` / `stripTrailingOnes` in `5` & `4` hops (`<= 12`), and
    `popFront 20` via BOTH `leftSpineSplitExec` & `heavySplitExec` in `8 <= 12` hops (`12 <= 12` probes)! -/
theorem witness_fib100_kernel :
    let lb := leftSpineBoundaryExec fib100Oracle 101
    let st := stripTrailingOnesExec fib100Oracle 101
    let ls := leftSpineSplitExec fib100Oracle 101 20
    let hs := heavySplitExec fib100Oracle 101 20
    (fib100DAG.length = 102 ∧
     (fib100Oracle.metaAt 101).height = 100 ∧
     (fib100Oracle.metaAt 101).len = 927372692193078999176 ∧
     10 ^ 20 < (fib100Oracle.metaAt 101).len) ∧
    (lb.firstBit = false ∧ lb.cmpToOne = .lt ∧ lb.takenHops = 5 ∧ lb.takenHops ≤ 12 ∧
     lb.probes = 8 ∧ lb.probes ≤ 12 ∧ st.droppedOnes = 0 ∧ st.takenHops = 4 ∧ st.takenHops ≤ 12) ∧
    (ls.takenHops = 8 ∧ ls.takenHops ≤ 12 ∧ ls.probes = 12 ∧ ls.probes ≤ 12 ∧
     hs.takenHops = 8 ∧ hs.takenHops ≤ 12 ∧ hs.lightSwitches = 3 ∧
     evalRopePrefixAux fib100DAG 200 20 [ls.leftRope] = expectedFibPrefix20 ∧
     evalRopePrefixAux fib100DAG 200 20 [hs.leftRope] = expectedFibPrefix20) := by
  decide +kernel

/-- Single-pass kernel witness certifying ALL `ThueMorse(60)` (`> 10^18` bits) properties:
    `|D| = 122`, `height = 60`, `len = 2^60 > 10^18`, left-spine `leftmostBit` / `compareToOne` /
    `stripTrailingOnes` in `6 <= 12` hops (`7 <= 12` probes), and `popFront 20` via BOTH
    `leftSpineSplitExec` & `heavySplitExec` in `8 <= 12` hops (`9 <= 12` probes, `2` light switches)! -/
theorem witness_tm60_kernel :
    let lb := leftSpineBoundaryExec tm60Oracle 120
    let st := stripTrailingOnesExec tm60Oracle 120
    let ls := leftSpineSplitExec tm60Oracle 120 20
    let hs := heavySplitExec tm60Oracle 120 20
    (tm60DAG.length = 122 ∧
     (tm60Oracle.metaAt 120).height = 60 ∧
     (tm60Oracle.metaAt 120).len = 2 ^ 60 ∧
     10 ^ 18 < (tm60Oracle.metaAt 120).len) ∧
    (lb.firstBit = false ∧ lb.cmpToOne = .lt ∧ lb.takenHops = 6 ∧ lb.takenHops ≤ 12 ∧
     lb.probes = 7 ∧ lb.probes ≤ 12 ∧ st.droppedOnes = 0 ∧ st.takenHops = 6 ∧ st.takenHops ≤ 12) ∧
    (ls.takenHops = 8 ∧ ls.takenHops ≤ 12 ∧ ls.probes = 9 ∧ ls.probes ≤ 12 ∧
     hs.takenHops = 8 ∧ hs.takenHops ≤ 12 ∧ hs.lightSwitches = 2 ∧
     evalRopePrefixAux tm60DAG 200 20 [ls.leftRope] = expectedTMPrefix20 ∧
     evalRopePrefixAux tm60DAG 200 20 [hs.leftRope] = expectedTMPrefix20) := by
  decide +kernel

theorem witness_fib100_size_height_len :
    fib100DAG.length = 102 ∧
    (fib100Oracle.metaAt 101).height = 100 ∧
    (fib100Oracle.metaAt 101).len = 927372692193078999176 ∧
    10 ^ 20 < (fib100Oracle.metaAt 101).len :=
  witness_fib100_kernel.1

theorem witness_fib100_leftSpine_le_12_hops :
    let lb := leftSpineBoundaryExec fib100Oracle 101
    let st := stripTrailingOnesExec fib100Oracle 101
    lb.firstBit = false ∧ lb.cmpToOne = .lt ∧ lb.takenHops = 5 ∧ lb.takenHops ≤ 12 ∧
    lb.probes = 8 ∧ lb.probes ≤ 12 ∧ st.droppedOnes = 0 ∧ st.takenHops = 4 ∧ st.takenHops ≤ 12 :=
  witness_fib100_kernel.2.1

theorem witness_fib100_popFront20_le_12_hops :
    let ls := leftSpineSplitExec fib100Oracle 101 20
    let hs := heavySplitExec fib100Oracle 101 20
    ls.takenHops = 8 ∧ ls.takenHops ≤ 12 ∧ ls.probes = 12 ∧ ls.probes ≤ 12 ∧
    hs.takenHops = 8 ∧ hs.takenHops ≤ 12 ∧ hs.lightSwitches = 3 ∧
    evalRopePrefixAux fib100DAG 200 20 [ls.leftRope] = expectedFibPrefix20 ∧
    evalRopePrefixAux fib100DAG 200 20 [hs.leftRope] = expectedFibPrefix20 :=
  witness_fib100_kernel.2.2

theorem witness_tm60_size_height_len :
    tm60DAG.length = 122 ∧
    (tm60Oracle.metaAt 120).height = 60 ∧
    (tm60Oracle.metaAt 120).len = 2 ^ 60 ∧
    10 ^ 18 < (tm60Oracle.metaAt 120).len :=
  witness_tm60_kernel.1

theorem witness_tm60_leftSpine_le_12_hops :
    let lb := leftSpineBoundaryExec tm60Oracle 120
    let st := stripTrailingOnesExec tm60Oracle 120
    lb.firstBit = false ∧ lb.cmpToOne = .lt ∧ lb.takenHops = 6 ∧ lb.takenHops ≤ 12 ∧
    lb.probes = 7 ∧ lb.probes ≤ 12 ∧ st.droppedOnes = 0 ∧ st.takenHops = 6 ∧ st.takenHops ≤ 12 :=
  witness_tm60_kernel.2.1

theorem witness_tm60_popFront20_le_12_hops :
    let ls := leftSpineSplitExec tm60Oracle 120 20
    let hs := heavySplitExec tm60Oracle 120 20
    ls.takenHops = 8 ∧ ls.takenHops ≤ 12 ∧ ls.probes = 9 ∧ ls.probes ≤ 12 ∧
    hs.takenHops = 8 ∧ hs.takenHops ≤ 12 ∧ hs.lightSwitches = 2 ∧
    evalRopePrefixAux tm60DAG 200 20 [ls.leftRope] = expectedTMPrefix20 ∧
    evalRopePrefixAux tm60DAG 200 20 [hs.leftRope] = expectedTMPrefix20 :=
  witness_tm60_kernel.2.2

/-- Combined zero-dependency kernel witness uniting `Fibonacci(100)` (`> 10^20` bits) and
    `ThueMorse(60)` (`> 10^18` bits) left-spine queries and `popFront 20` in `<= 12` jump hops! -/
theorem witness_fib100_tm60_zero_dep_master :
    (fib100DAG.length = 102 ∧
     (fib100Oracle.metaAt 101).height = 100 ∧
     10 ^ 20 < (fib100Oracle.metaAt 101).len ∧
     (leftSpineBoundaryExec fib100Oracle 101).takenHops ≤ 12 ∧
     (leftSpineSplitExec fib100Oracle 101 20).takenHops ≤ 12 ∧
     (heavySplitExec fib100Oracle 101 20).takenHops ≤ 12 ∧
     evalRopePrefixAux fib100DAG 200 20 [(heavySplitExec fib100Oracle 101 20).leftRope] = expectedFibPrefix20) ∧
    (tm60DAG.length = 122 ∧
     (tm60Oracle.metaAt 120).height = 60 ∧
     10 ^ 18 < (tm60Oracle.metaAt 120).len ∧
     (leftSpineBoundaryExec tm60Oracle 120).takenHops ≤ 12 ∧
     (leftSpineSplitExec tm60Oracle 120 20).takenHops ≤ 12 ∧
     (heavySplitExec tm60Oracle 120 20).takenHops ≤ 12 ∧
     evalRopePrefixAux tm60DAG 200 20 [(heavySplitExec tm60Oracle 120 20).leftRope] = expectedTMPrefix20) :=
  ⟨⟨witness_fib100_size_height_len.1, witness_fib100_size_height_len.2.1,
    witness_fib100_size_height_len.2.2.2, witness_fib100_leftSpine_le_12_hops.2.2.2.1,
    witness_fib100_popFront20_le_12_hops.2.1, witness_fib100_popFront20_le_12_hops.2.2.2.2.2.1,
    witness_fib100_popFront20_le_12_hops.2.2.2.2.2.2.2.2⟩,
   ⟨witness_tm60_size_height_len.1, witness_tm60_size_height_len.2.1,
    witness_tm60_size_height_len.2.2.2, witness_tm60_leftSpine_le_12_hops.2.2.2.1,
    witness_tm60_popFront20_le_12_hops.2.1, witness_tm60_popFront20_le_12_hops.2.2.2.2.2.1,
    witness_tm60_popFront20_le_12_hops.2.2.2.2.2.2.2.2⟩⟩

-- ============================================================================
-- SECTION 8: TRACK 68C1 MASTER CAPSTONE
-- ============================================================================

/-- **TRACK 68C1 MASTER CAPSTONE (`track68c1_heavy_path_jump_detlc_master`)**:
    Unites all five constructive pillars shattering 67C3's `H_pow = Omega(log M)` height
    barrier on boundary & Thompson-`F` queries while establishing the exact interior frontier:
      1. Universal `O(log |D|)` spine lifting for `leftmostBit`, `rightmostBit`, `compareToOne`,
         `stripTrailingOnes`, `popFront 1`, and `O(k * log |D|)` `leftSpineSplit` on ANY DAG
         (`theorem_leftSpine_and_popFront_ologD_on_any_DAG`);
      2. Full Heavy-Path Binary Lifting (`heavyCharAt`, `heavySplit`) with universal
         `O((lightSwitches + 1) * log |D|)` / `O(log M * log |D|)` soundness, Left-Heavy
         boundary `O(log(idx+2) * log |D|)` tightening on `Fibonacci(k)` & `ThueMorse(k)`,
         and constructive exponential separation over `H = Theta(|D|)`
         (`theorem_heavyPath_binaryLifting_randomAccess_ologM_and_fib_ologD`);
      3. Honest interior tightness `lightSwitches(tmDAG k, 2*k, idx) = natPopcount idx`
         (`theorem_tmDAG_lightSwitches_eq_popcount`);
      4. Bottom-up `O(|D| log |D|)` memoized `JumpTables` soundness bridge (`buildJumpTables_sound`)
         and `k = 1000` (`<= 12` hops vs `H = 1000`) quantitative separation
         (`theorem_fib1000_and_tm1000_le_12_hops`);
      5. Zero-dependency concrete witnesses certifying `Fibonacci(100)` (`> 10^20` bits) and
         `ThueMorse(60)` (`> 10^18` bits) left-spine & `popFront 20` in `<= 12` jump hops
         (`witness_fib100_tm60_zero_dep_master`). -/
theorem track68c1_heavy_path_jump_detlc_master :
    (∀ (d : StringDAG Bool), WFDAG d → ∀ u, u < d.length →
      let lb := leftSpineBoundaryExec (specOracle d) u
      let st := stripTrailingOnesExec (specOracle d) u
      dagEval d false u = lb.firstBit :: evalRope d false lb.tailRope ∧
      lb.cmpToOne = specCompareToOne (dagEval d false u) ∧
      lb.takenHops ≤ natLog2 d.length + 2 ∧
      st.droppedOnes = specTrailingOnes (dagEval d false u) ∧
      st.takenHops ≤ natLog2 d.length + 2 ∧
      (∀ k, k ≤ dagLen d u →
        let sp := leftSpineSplitExec (specOracle d) u k
        evalRope d false sp.leftRope = (dagEval d false u).take k ∧
        evalRope d false sp.rightRope = (dagEval d false u).drop k ∧
        sp.takenHops ≤ k * (natLog2 d.length + 2))) ∧
    (∀ (d : StringDAG Bool), WFDAG d → ∀ u idx, u < d.length → idx < dagLen d u →
      let rc := heavyCharAtExec (specOracle d) u idx
      let rs := heavySplitExec (specOracle d) u idx
      rc.bit = (dagEval d false u)[idx]?.getD false ∧
      rc.lightSwitches ≤ natLog2 (dagLen d u) ∧
      rc.takenHops ≤ (rc.lightSwitches + 1) * (natLog2 d.length + 2) ∧
      evalRope d false rs.leftRope = (dagEval d false u).take idx ∧
      evalRope d false rs.rightRope = (dagEval d false u).drop idx ∧
      rs.lightSwitches ≤ natLog2 (dagLen d u) ∧
      rs.takenHops ≤ (rs.lightSwitches + 1) * (natLog2 d.length + 2)) ∧
    (∀ C : Nat, ∃ k : Nat,
      C * (leftSpineBoundaryExec (specOracle (fibDAG k)) (k + 1)).takenHops < dagHeight (fibDAG k) (k + 1) ∧
      C * (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) 0).takenHops < dagHeight (tmDAG k) (2 * k)) ∧
    (∀ k idx, idx < 2 ^ k →
      (heavyCharAtExec (specOracle (tmDAG k)) (2 * k) idx).lightSwitches = natPopcount idx) ∧
    (dagHeight (fibDAG k1000) (k1000 + 1) = 1000 ∧
     (leftSpineBoundaryExec (specOracle (fibDAG k1000)) (k1000 + 1)).takenHops ≤ 12 ∧
     dagHeight (tmDAG k1000) (2 * k1000) = 1000 ∧
     (heavyCharAtExec (specOracle (tmDAG k1000)) (2 * k1000) 0).takenHops ≤ 12) ∧
    (10 ^ 20 < (fib100Oracle.metaAt 101).len ∧
     (leftSpineBoundaryExec fib100Oracle 101).takenHops ≤ 12 ∧
     (heavySplitExec fib100Oracle 101 20).takenHops ≤ 12 ∧
     10 ^ 18 < (tm60Oracle.metaAt 120).len ∧
     (leftSpineBoundaryExec tm60Oracle 120).takenHops ≤ 12 ∧
     (heavySplitExec tm60Oracle 120 20).takenHops ≤ 12) := by
  have hm := theorem_heavyPath_binaryLifting_randomAccess_ologM_and_fib_ologD
  have h1k := theorem_fib1000_and_tm1000_le_12_hops
  have hw := witness_fib100_tm60_zero_dep_master
  refine ⟨?_, hm.1, hm.2.2.2, ?_,
          ⟨h1k.1, h1k.2.2.1, h1k.2.2.2.2.2.1, h1k.2.2.2.2.2.2.2.2.2⟩,
          ⟨hw.1.2.2.1, hw.1.2.2.2.1, hw.1.2.2.2.2.2.1,
           hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩⟩
  · intro d hwf u hu
    have h1 := theorem_leftSpine_and_popFront_ologD_on_any_DAG hwf hu
    refine ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.2.2.1.2.1, h1.2.2.1.2.2.1, ?_⟩
    intro k hk
    have hsp := h1.2.2.2 k hk
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.2.1⟩
  · intro k idx hidx
    exact (theorem_tmDAG_lightSwitches_eq_popcount k).1 idx hidx

end HeavyPathJumpDetLCLogD
end S8S10
