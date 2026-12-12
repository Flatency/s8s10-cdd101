/-!
# `t-safe` Scalar Shifts, 3-Cell Collapse (Branch A + BOHM Branch B) & Track A Net Interface

Self-contained, zero-`sorry` Lean 4.24.0 formalization module for Track A of the
S8S10 optimal-reduction bookkeeping project (`proto5_s8s10.py` & Sprint 10 Subagent 3).

## Main Formalized Results
1. **Generalized Unary Shift `ShiftOp` & Exact Invariants (`ShiftOp.Valid`)**:
   - Models `ShiftOp(m, delta, lo, safe, towardsB)` acting on integer levels `L : Nat`:
     * `L < lo` → `some L` (identity below support)
     * `L > m`  → `some (L + delta)` when `L + delta ≥ 0` (tail shift)
     * `lo ≤ L ≤ m` → `none` (forbidden / unreachable band)
   - Exact invariants: `delta ≠ 0`, `lo ≤ m`, `delta > 0 → lo = m`,
     `delta < 0 → lo + (-delta) ≥ m + 1`.
2. **Branch A (Positive Comonad 3-Cell Collapse — `branchA_level_sound`)**:
   - For `i > 0`, `m ≤ n ≤ m + i`, collapsing `T(n, j) ∘ T(m, i)` into:
     * `id` when `i + j = 0` (and `m ≤ lo_up`),
     * `T(m, i + j, m)` when `i + j > 0` (and `m ≤ lo_up`),
     * `T(m, i + j, min m lo_up)` when `i + j < 0`
     preserves the EXACT level map on EVERY legal level (and in fact on EVERY `L : Nat`
     including exact forbidden-band agreement whenever `i + j ≠ 0`!), with comonad counits
     and coassociativity as immediate corollaries.
3. **BOHM Branch B (Negative-Offset Dual Collapse — `branchB_level_sound`)**:
   - For `i < 0`, `m + i ≤ n ≤ m`, under the exact necessary-and-sufficient boundary guards
     `lo_lo ≤ n + 1` and `lo_up ≤ m + 1 + i`:
     * No level in `[min lo_lo lo_up, m]` is legal for `T(n, j) ∘ T(m, i)`.
     * On EVERY legal level `L`, collapsing `T(n, j) ∘ T(m, i)` into `T(m, i + j, min lo_lo lo_up)`
       (or `id` when `i + j = 0`) preserves the EXACT level map!
   - **Formalization Discovery (Machine-Checked Counterexamples):**
     * `branchB_threshold_n_fails_illegal`: explains & proves why `threshold = m` is strictly
       required and `threshold = n` fails on `cro_2 ; cro_1` at `L = 2`.
     * `branchB_unguarded_loUp_counterexample`: proves that omitting `lo_up ≤ m + 1 + i`
       causes a real level-map bug on `cro_5 ; cro_4 ; bra_5` at legal level `L = 6` (`4 ≠ 5`)!
     * `branchB_unguarded_loLo_counterexample`: proves that omitting `lo_lo ≤ n + 1`
       causes a real level-map bug on `cro_5 ; cro_5 ; bra_3` at legal level `L = 4` (`some 5 ≠ none`)!
4. **Compile-Time Variable Wire Collapse (`compile_var_collapse_sound`)**:
   - Proves that compile-time `B_d · B_{d+1} · ... · B_{u-1} · C_u` (`d ≤ u`) collapses to:
     * `id` on all legal levels `L ≠ d` when `u = d + 1`, and
     * single valid `ShiftOp(d, u - d - 1, d, safe := true)` on ALL `L : Nat` otherwise!
5. **Network-Level `t-safe` Interface (TOIOFPL Thm. 9.4.2, Ready for Track A)**:
   - Formalizes the 10-tag `clearsSafe := (· == .lam)` policy and clean inductive interface
     `TSafeNetInterface` proving `safe_never_hits_app`, `safe_never_cancels`, and
     `twin_cancel_exact` across arbitrary multi-step `Reach` traces.
-/

namespace S8S10.TSafeSoundness

/-! ## 1. `ShiftOp` Definition, Invariants & Level Semantics -/

/-- Generalized unary shift `T(m, delta, lo, safe, towardsB)` matching `proto5_s8s10.py`. -/
structure ShiftOp where
  m        : Nat
  delta    : Int
  lo       : Nat
  safe     : Bool
  towardsB : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Exact structural invariants of a `ShiftOp` from `proto5_s8s10.py`. -/
def ShiftOp.Valid (op : ShiftOp) : Prop :=
  op.delta ≠ 0 ∧
  op.lo ≤ op.m ∧
  (op.delta > 0 → op.lo = op.m) ∧
  (op.delta < 0 → (op.lo : Int) + (-op.delta) ≥ (op.m : Int) + 1)

/-- Flip wire orientation without altering threshold, delta, lower bound, or safety tag. -/
def ShiftOp.flipped (op : ShiftOp) : ShiftOp :=
  { op with towardsB := !op.towardsB }

theorem ShiftOp.flipped_valid {op : ShiftOp} (h : op.Valid) : op.flipped.Valid := h

/-- Action of a `ShiftOp` on an integer level `L : Nat` hitting its principal port:
    - `L < op.lo` → `some L` (unchanged)
    - `L > op.m`  → `some (L + op.delta)` if non-negative, else `none`
    - `op.lo ≤ L ≤ op.m` → `none` (forbidden / unreachable band) -/
def ShiftOp.eval (op : ShiftOp) (L : Nat) : Option Nat :=
  if L < op.lo then some L
  else if L > op.m then
    let r : Int := (L : Int) + op.delta
    if r ≥ 0 then some r.toNat else none
  else none

/-- Sequential level evaluation of a chain of same-direction `ShiftOp`s (lower first). -/
def evalChain : List ShiftOp → Nat → Option Nat
  | [], L => some L
  | op :: ops, L => (op.eval L).bind (evalChain ops)

theorem evalChain_append (xs ys : List ShiftOp) (L : Nat) :
    evalChain (xs ++ ys) L = (evalChain xs L).bind (evalChain ys) := by
  induction xs generalizing L with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, evalChain]
    cases op.eval L with
    | none => rfl
    | some mid => exact ih mid

/-- Elementary bracket `B_i = T(i, +1, i, safe := true)`. -/
def elemB (i : Nat) (towardsB : Bool := false) : ShiftOp :=
  ⟨i, 1, i, true, towardsB⟩

/-- Elementary croissant `C_i = T(i, -1, i, safe := true)`. -/
def elemC (i : Nat) (towardsB : Bool := false) : ShiftOp :=
  ⟨i, -1, i, true, towardsB⟩

theorem elemB_valid (i : Nat) (tb : Bool) : (elemB i tb).Valid := by
  dsimp [ShiftOp.Valid, elemB]
  exact ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩

theorem elemC_valid (i : Nat) (tb : Bool) : (elemC i tb).Valid := by
  dsimp [ShiftOp.Valid, elemC]
  exact ⟨by omega, by omega, fun h => by omega, fun _ => by omega⟩

/-! ## 2. Branch A: Positive Comonad 3-Cell Collapse (`i > 0, m ≤ n ≤ m + i`) -/

/-- Branch A (`i + j = 0`, counit collapse):
    When `T_lo = T(m, i, m)` (`i > 0`), `T_up = T(n, j, lo_up)`, `m ≤ n ≤ m + i`,
    `m ≤ lo_up`, and `i + j = 0`:
    - `L = m` is forbidden (`none`).
    - Every legal level (`L < m` or `L > m`) is mapped identically to `some L`! -/
theorem branchA_counit_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hi : loOp.delta > 0)
    (hwin : loOp.m ≤ upOp.m ∧ (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta)
    (hlo_up : loOp.m ≤ upOp.lo)
    (hsum : loOp.delta + upOp.delta = 0) :
    (loOp.eval loOp.m).bind upOp.eval = none ∧
    ∀ L : Nat, L ≠ loOp.m → (loOp.eval L).bind upOp.eval = some L := by
  have hlo_eq : loOp.lo = loOp.m := hlo.2.2.1 hi
  constructor
  · have h1 : ¬ (loOp.m < loOp.lo) := by omega
    have h2 : ¬ (loOp.m > loOp.m) := by omega
    simp [ShiftOp.eval, h1, h2]
  · intro L hne
    by_cases hlt : L < loOp.m
    · have h1 : L < loOp.lo := by omega
      have h2 : L < upOp.lo := by omega
      simp [ShiftOp.eval, h1, h2]
    · have hgt : L > loOp.m := by omega
      have h1 : ¬ (L < loOp.lo) := by omega
      have hr : (L : Int) + loOp.delta ≥ 0 := by omega
      let L1 : Nat := ((L : Int) + loOp.delta).toNat
      have hL1 : (L1 : Int) = (L : Int) + loOp.delta := by omega
      have h2 : ¬ (L1 < upOp.lo) := by
        have := hup.2.1; omega
      have h3 : L1 > upOp.m := by omega
      have hr2 : (L1 : Int) + upOp.delta ≥ 0 := by omega
      have hfin : ((L1 : Int) + upOp.delta).toNat = L := by omega
      simp only [ShiftOp.eval, h1, hgt, hr, ite_false, ite_true, Option.bind_some]
      change (if L1 < upOp.lo then some L1 else if L1 > upOp.m then
        if (L1 : Int) + upOp.delta ≥ 0 then some ((L1 : Int) + upOp.delta).toNat else none else none) = some L
      simp [h2, h3, hr2, hfin]

/-- Branch A (`i + j > 0`, positive collapse):
    Pointwise identical on EVERY `L : Nat` (including exact forbidden-band agreement!),
    and preserves `ShiftOp.Valid`. -/
theorem branchA_pos_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hi : loOp.delta > 0)
    (hwin : loOp.m ≤ upOp.m ∧ (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta)
    (hlo_up : loOp.m ≤ upOp.lo)
    (hsum : loOp.delta + upOp.delta > 0) :
    let merged : ShiftOp := ⟨loOp.m, loOp.delta + upOp.delta, loOp.m, true, loOp.towardsB⟩
    merged.Valid ∧ ∀ L : Nat, (loOp.eval L).bind upOp.eval = merged.eval L := by
  have hlo_eq : loOp.lo = loOp.m := hlo.2.2.1 hi
  refine ⟨by dsimp [ShiftOp.Valid]; exact ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩, ?_⟩
  intro L
  by_cases hlt : L < loOp.m
  · have h1 : L < loOp.lo := by omega
    have h2 : L < upOp.lo := by omega
    simp [ShiftOp.eval, hlt, h1, h2]
  · by_cases heq : L = loOp.m
    · rw [heq]
      have h1 : ¬ (loOp.m < loOp.lo) := by omega
      have h2 : ¬ (loOp.m > loOp.m) := by omega
      simp [ShiftOp.eval, h1, h2]
    · have hgt : L > loOp.m := by omega
      have h1 : ¬ (L < loOp.lo) := by omega
      have hr : (L : Int) + loOp.delta ≥ 0 := by omega
      let L1 : Nat := ((L : Int) + loOp.delta).toNat
      have hL1 : (L1 : Int) = (L : Int) + loOp.delta := by omega
      have h2 : ¬ (L1 < upOp.lo) := by
        have := hup.2.1; omega
      have h3 : L1 > upOp.m := by omega
      have hr2 : (L1 : Int) + upOp.delta ≥ 0 := by omega
      have hrM : (L : Int) + (loOp.delta + upOp.delta) ≥ 0 := by omega
      have hfin : ((L1 : Int) + upOp.delta).toNat =
          ((L : Int) + (loOp.delta + upOp.delta)).toNat := by omega
      simp only [ShiftOp.eval, hlt, h1, hgt, hr, hrM, ite_false, ite_true, Option.bind_some]
      change (if L1 < upOp.lo then some L1 else if L1 > upOp.m then
        if (L1 : Int) + upOp.delta ≥ 0 then some ((L1 : Int) + upOp.delta).toNat else none else none) =
        some ((L : Int) + (loOp.delta + upOp.delta)).toNat
      simp [h2, h3, hr2, hfin]

/-- Branch A (`i + j < 0`, net-negative collapse):
    Pointwise identical on EVERY `L : Nat` (including exact forbidden-band `[min m lo_up, m]`!).
    Also proves `merged.Valid` whenever Prototype 5's guard `min m lo_up + (-(i+j)) ≥ m + 1` holds. -/
theorem branchA_neg_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hi : loOp.delta > 0)
    (hwin : loOp.m ≤ upOp.m ∧ (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta)
    (hsum : loOp.delta + upOp.delta < 0) :
    let nlo := min loOp.m upOp.lo
    let merged : ShiftOp := ⟨loOp.m, loOp.delta + upOp.delta, nlo, true, loOp.towardsB⟩
    (((nlo : Int) + -(loOp.delta + upOp.delta) ≥ (loOp.m : Int) + 1) → merged.Valid) ∧
    ∀ L : Nat, (loOp.eval L).bind upOp.eval = merged.eval L := by
  have hlo_eq : loOp.lo = loOp.m := hlo.2.2.1 hi
  refine ⟨fun hguard => by dsimp [ShiftOp.Valid]; exact ⟨by omega, Nat.min_le_left _ _, fun h => by omega, fun _ => hguard⟩, ?_⟩
  intro L
  by_cases hlt_min : L < min loOp.m upOp.lo
  · have h1 : L < loOp.lo := by omega
    have h2 : L < upOp.lo := by omega
    simp [ShiftOp.eval, hlt_min, h1, h2]
  · by_cases hle_m : L ≤ loOp.m
    · have hgt_m : ¬ (L > loOp.m) := by omega
      by_cases hlt_m : L < loOp.m
      · have h1 : L < loOp.lo := by omega
        have h2 : ¬ (L < upOp.lo) := by omega
        have h3 : ¬ (L > upOp.m) := by omega
        simp [ShiftOp.eval, hlt_min, hgt_m, h1, h2, h3]
      · have h1 : ¬ (L < loOp.lo) := by omega
        simp [ShiftOp.eval, hlt_min, hgt_m, h1]
    · have hgt : L > loOp.m := by omega
      have h1 : ¬ (L < loOp.lo) := by omega
      have hr : (L : Int) + loOp.delta ≥ 0 := by omega
      let L1 : Nat := ((L : Int) + loOp.delta).toNat
      have hL1 : (L1 : Int) = (L : Int) + loOp.delta := by omega
      have h2 : ¬ (L1 < upOp.lo) := by
        have := hup.2.1; omega
      have h3 : L1 > upOp.m := by omega
      have hsumEq : (L1 : Int) + upOp.delta = (L : Int) + (loOp.delta + upOp.delta) := by omega
      simp only [ShiftOp.eval, hlt_min, h1, hgt, hr, ite_false, ite_true, Option.bind_some]
      change (if L1 < upOp.lo then some L1 else if L1 > upOp.m then
        if (L1 : Int) + upOp.delta ≥ 0 then some ((L1 : Int) + upOp.delta).toNat else none else none) = _
      simp only [h2, h3, ite_false, ite_true, hsumEq]

/-- Unified Branch A theorem combining counit (`i + j = 0`), positive (`i + j > 0`),
    and negative (`i + j < 0`) cases in a single statement. -/
theorem branchA_level_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hi : loOp.delta > 0)
    (hwin : loOp.m ≤ upOp.m ∧ (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta)
    (hlo_guard : loOp.delta + upOp.delta ≥ 0 → loOp.m ≤ upOp.lo) :
    (loOp.delta + upOp.delta = 0 →
      (loOp.eval loOp.m).bind upOp.eval = none ∧
      ∀ L : Nat, L ≠ loOp.m → (loOp.eval L).bind upOp.eval = some L) ∧
    (loOp.delta + upOp.delta ≠ 0 →
      let nlo := if loOp.delta + upOp.delta > 0 then loOp.m else min loOp.m upOp.lo
      ∀ L : Nat, (loOp.eval L).bind upOp.eval =
        (ShiftOp.mk loOp.m (loOp.delta + upOp.delta) nlo true loOp.towardsB).eval L) := by
  constructor
  · intro h0
    exact branchA_counit_sound loOp upOp hlo hup hi hwin (hlo_guard (by omega)) h0
  · intro hne
    by_cases hpos : loOp.delta + upOp.delta > 0
    · simpa [hpos] using (branchA_pos_sound loOp upOp hlo hup hi hwin (hlo_guard (by omega)) hpos).2
    · have hneg : loOp.delta + upOp.delta < 0 := by omega
      simpa [hpos] using (branchA_neg_sound loOp upOp hlo hup hi hwin hneg).2

/-- Corollary (Comonad Counit 1): `B_m ; C_m = id` on all legal levels `L ≠ m`. -/
theorem branchA_comonad_counit_1 (m : Nat) :
    ∀ L : Nat, L ≠ m → evalChain [elemB m, elemC m] L = some L := by
  have h := branchA_counit_sound (elemB m) (elemC m) (elemB_valid m false) (elemC_valid m false)
    (by simp [elemB]) (by simp [elemB, elemC]; omega) (by simp [elemB, elemC]) (by simp [elemB, elemC])
  intro L hne
  simpa [evalChain] using h.2 L hne

/-- Corollary (Comonad Counit 2): `B_m ; C_{m+1} = id` on all legal levels `L ≠ m`. -/
theorem branchA_comonad_counit_2 (m : Nat) :
    ∀ L : Nat, L ≠ m → evalChain [elemB m, elemC (m + 1)] L = some L := by
  have h := branchA_counit_sound (elemB m) (elemC (m + 1))
    (elemB_valid m false) (elemC_valid (m + 1) false)
    (by simp [elemB]) (by simp [elemB, elemC]) (by simp [elemB, elemC]) (by simp [elemB, elemC])
  intro L hne
  simpa [evalChain] using h.2 L hne

/-- Corollary (Comonad Coassociativity): `B_m ; B_{m+1}` and `B_m ; B_m` induce the
    exact same level map `T(m, +2, m)` on ALL `L : Nat`. -/
theorem branchA_comonad_coassoc (m : Nat) (L : Nat) :
    evalChain [elemB m, elemB (m + 1)] L = evalChain [elemB m, elemB m] L := by
  have h1 := (branchA_pos_sound (elemB m) (elemB (m + 1))
    (elemB_valid m false) (elemB_valid (m + 1) false)
    (by simp [elemB]) (by simp [elemB]) (by simp [elemB]) (by simp [elemB])).2 L
  have h2 := (branchA_pos_sound (elemB m) (elemB m)
    (elemB_valid m false) (elemB_valid m false)
    (by simp [elemB]) (by simp [elemB]; omega) (by simp [elemB]) (by simp [elemB])).2 L
  simpa [evalChain] using h1.trans h2.symm

/-! ## 3. BOHM Branch B: Negative-Offset Dual Collapse (`i < 0, m + i ≤ n ≤ m`) -/

/-- **BOHM Branch B Level Soundness (`branchB_level_sound`):**
    For `loOp = T(m, i, lo_lo)` (`i < 0`) followed by `upOp = T(n, j, lo_up)`
    satisfying:
    - Window: `m + i ≤ n ≤ m`
    - Exact Boundary Guard 1: `lo_lo ≤ n + 1` (excludes `n < L < lo_lo` sneak-through)
    - Exact Boundary Guard 2: `lo_up ≤ m + 1 + i` (excludes `L + i < lo_up` under-shoot)

    Then:
    1. **Forbidden band exclusion:** Every `L` with `min lo_lo lo_up ≤ L ≤ m` is illegal
       (`(loOp.eval L).bind upOp.eval = none`).
    2. **Exact level preservation on ALL legal levels `L`:** whenever
       `(loOp.eval L).bind upOp.eval = some L'`:
       - If `i + j = 0`, then `L' = L` (`id`).
       - If `i + j ≠ 0`, then `(ShiftOp.mk m (i + j) (min lo_lo lo_up) true loOp.towardsB).eval L = some L'`. -/
theorem branchB_level_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (_hup : upOp.Valid)
    (_hi : loOp.delta < 0)
    (_hwin : (loOp.m : Int) + loOp.delta ≤ (upOp.m : Int) ∧ upOp.m ≤ loOp.m)
    (hguard_lo : loOp.lo ≤ upOp.m + 1)
    (hguard_up : (upOp.lo : Int) ≤ (loOp.m : Int) + 1 + loOp.delta) :
    (∀ L : Nat, min loOp.lo upOp.lo ≤ L → L ≤ loOp.m → (loOp.eval L).bind upOp.eval = none) ∧
    (∀ L L' : Nat, (loOp.eval L).bind upOp.eval = some L' →
      (loOp.delta + upOp.delta = 0 → L' = L) ∧
      (loOp.delta + upOp.delta ≠ 0 →
        (ShiftOp.mk loOp.m (loOp.delta + upOp.delta) (min loOp.lo upOp.lo) true loOp.towardsB).eval L = some L')) := by
  constructor
  · -- Part 1: Every L ∈ [min lo_lo lo_up, m] is illegal
    intro L hge hle
    by_cases hlt_lo : L < loOp.lo
    · have h1 : ¬ (L < upOp.lo) := by omega
      have h2 : ¬ (L > upOp.m) := by omega
      simp [ShiftOp.eval, hlt_lo, h1, h2]
    · have hgt_m : ¬ (L > loOp.m) := by omega
      simp [ShiftOp.eval, hlt_lo, hgt_m]
  · -- Part 2: Exact level map on every legal level L
    intro L L' hleg
    by_cases hlt_min : L < min loOp.lo upOp.lo
    · have h1 : L < loOp.lo := by omega
      have h2 : L < upOp.lo := by omega
      simp [ShiftOp.eval, h1, h2] at hleg
      subst hleg
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      simp [ShiftOp.eval, hlt_min]
    · by_cases hle_m : L ≤ loOp.m
      · -- Contradiction: forbidden band is illegal
        exfalso
        by_cases hlt_lo : L < loOp.lo
        · have h1 : ¬ (L < upOp.lo) := by omega
          have h2 : ¬ (L > upOp.m) := by omega
          simp [ShiftOp.eval, hlt_lo, h1, h2] at hleg
        · have hgt_m : ¬ (L > loOp.m) := by omega
          simp [ShiftOp.eval, hlt_lo, hgt_m] at hleg
      · -- L > loOp.m
        have hgt_m : L > loOp.m := by omega
        have h1 : ¬ (L < loOp.lo) := by have := hlo.2.1; omega
        simp only [ShiftOp.eval, h1, hgt_m, ite_false, ite_true] at hleg
        by_cases hr1 : (L : Int) + loOp.delta ≥ 0
        · simp only [hr1, ite_true, Option.bind_some] at hleg
          let L1 : Nat := ((L : Int) + loOp.delta).toNat
          have hL1 : (L1 : Int) = (L : Int) + loOp.delta := by omega
          have h2 : ¬ (L1 < upOp.lo) := by omega
          change (if L1 < upOp.lo then some L1 else if L1 > upOp.m then
            if (L1 : Int) + upOp.delta ≥ 0 then some ((L1 : Int) + upOp.delta).toNat else none else none) = some L' at hleg
          simp only [h2, ite_false] at hleg
          by_cases hgt_n : L1 > upOp.m
          · simp only [hgt_n, ite_true] at hleg
            by_cases hr2 : (L1 : Int) + upOp.delta ≥ 0
            · simp only [hr2, ite_true, Option.some.injEq] at hleg
              have hsumEq : (L1 : Int) + upOp.delta = (L : Int) + (loOp.delta + upOp.delta) := by omega
              constructor
              · intro h0; omega
              · intro _
                have hrM : (L : Int) + (loOp.delta + upOp.delta) ≥ 0 := by omega
                have htoNat : ((L : Int) + (loOp.delta + upOp.delta)).toNat = L' := by omega
                simp [ShiftOp.eval, hlt_min, hgt_m, hrM, htoNat]
            · simp [hr2] at hleg
          · simp [hgt_n] at hleg
        · simp [hr1] at hleg

/-- Corollary (BOHM Contiguous Negative Chain):
    When `T_lo` is a tight negative shift (`lo_lo = m + 1 + i`, e.g., `cro_m ; ... ; cro_{m+i+1}`)
    and `T_up` sits at the adjacent lower boundary `n = m + i` with `j < 0`, BOTH boundary guards
    AND `ShiftOp.Valid` hold AUTOMATICALLY! -/
theorem branchB_contiguous_neg_valid (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hi : loOp.delta < 0) (hj : upOp.delta < 0)
    (htight : (loOp.lo : Int) = (loOp.m : Int) + 1 + loOp.delta)
    (hadj : (upOp.m : Int) = (loOp.m : Int) + loOp.delta) :
    let merged : ShiftOp := ⟨loOp.m, loOp.delta + upOp.delta, min loOp.lo upOp.lo, true, loOp.towardsB⟩
    merged.Valid ∧
    (∀ L L' : Nat, (loOp.eval L).bind upOp.eval = some L' → merged.eval L = some L') := by
  have hguard_lo : loOp.lo ≤ upOp.m + 1 := by omega
  have hguard_up : (upOp.lo : Int) ≤ (loOp.m : Int) + 1 + loOp.delta := by
    have := hup.2.1; omega
  have hup_inv : (upOp.lo : Int) + (-upOp.delta) ≥ (upOp.m : Int) + 1 := hup.2.2.2 hj
  have hlo_inv : (loOp.lo : Int) + (-loOp.delta) ≥ (loOp.m : Int) + 1 := hlo.2.2.2 hi
  have hvalid : (ShiftOp.mk loOp.m (loOp.delta + upOp.delta) (min loOp.lo upOp.lo) true loOp.towardsB).Valid := by
    dsimp [ShiftOp.Valid]
    refine ⟨by omega, Nat.le_trans (Nat.min_le_left _ _) hlo.2.1, fun h => by omega, fun _ => ?_⟩
    by_cases hmin : loOp.lo ≤ upOp.lo
    · have hm : min loOp.lo upOp.lo = loOp.lo := Nat.min_eq_left hmin
      rw [hm]; omega
    · have hm : min loOp.lo upOp.lo = upOp.lo := Nat.min_eq_right (Nat.le_of_not_le hmin)
      rw [hm]; omega
  refine ⟨hvalid, ?_⟩
  have hB := branchB_level_sound loOp upOp hlo hup hi (by omega) hguard_lo hguard_up
  intro L L' hleg
  exact (hB.2 L L' hleg).2 (by omega)

/-! ### Machine-Checked Counterexamples Showing Necessity of `threshold = m` & Exact Branch B Guards -/

/-- **Why `threshold = m` is required and `threshold = n` FAILS:**
    On `cro_2 ; cro_1` (`m = 2, i = -1, n = 1, j = -1`), level `L = 2` is ILLEGAL (`none`).
    Keeping `threshold = m = 2` gives `T(2, -2, 1).eval 2 = none` (exact), whereas wrongly
    using `threshold = n = 1` gives `T(1, -2, 1).eval 2 = some 0` (accepts an illegal level!). -/
theorem branchB_threshold_n_fails_illegal :
    evalChain [elemC 2, elemC 1] 2 = none ∧
    (ShiftOp.mk 2 (-2) 1 true false).eval 2 = none ∧
    (ShiftOp.mk 1 (-2) 1 true false).eval 2 = some 0 := by
  decide

/-- **Formalization Discovery #1 — Necessity of `lo_up ≤ m + 1 + i` in Branch B:**
    `T_lo = T(5, -2, 4)` (`cro_5 ; cro_4`) followed by `T_up = T(5, +1, 5)` (`bra_5`)
    satisfies `m + i = 3 ≤ n = 5 ≤ m = 5`, yet violates `lo_up ≤ m + 1 + i` (`5 ≰ 4`).
    On the **legal** level `L = 6`, exact composition yields `some 4`, whereas unguarded
    Branch B collapse `T(5, -1, 4)` yields `some 5 ≠ some 4`! -/
theorem branchB_unguarded_loUp_counterexample :
    let loOp : ShiftOp := ⟨5, -2, 4, true, false⟩
    let upOp : ShiftOp := ⟨5,  1, 5, true, false⟩
    let bad  : ShiftOp := ⟨5, -1, 4, true, false⟩
    loOp.Valid ∧ upOp.Valid ∧
    (loOp.m : Int) + loOp.delta ≤ (upOp.m : Int) ∧ upOp.m ≤ loOp.m ∧
    (loOp.eval 6).bind upOp.eval = some 4 ∧
    bad.eval 6 = some 5 := by
  dsimp [ShiftOp.Valid]
  refine ⟨⟨by omega, by omega, fun h => by omega, fun _ => by omega⟩,
          ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩,
          by omega, by omega, by decide, by decide⟩

/-- **Formalization Discovery #2 — Necessity of `lo_lo ≤ n + 1` in Branch B:**
    `T_lo = T(5, -2, 5)` (`cro_5 ; cro_5`) followed by `T_up = T(3, +1, 3)` (`bra_3`)
    satisfies `m + i = 3 ≤ n = 3 ≤ m = 5`, yet violates `lo_lo ≤ n + 1` (`5 ≰ 4`).
    On the **legal** level `L = 4`, exact composition yields `some 5`, whereas unguarded
    Branch B collapse `T(5, -1, 3)` yields `none ≠ some 5`! -/
theorem branchB_unguarded_loLo_counterexample :
    let loOp : ShiftOp := ⟨5, -2, 5, true, false⟩
    let upOp : ShiftOp := ⟨3,  1, 3, true, false⟩
    let bad  : ShiftOp := ⟨5, -1, 3, true, false⟩
    loOp.Valid ∧ upOp.Valid ∧
    (loOp.m : Int) + loOp.delta ≤ (upOp.m : Int) ∧ upOp.m ≤ loOp.m ∧
    (loOp.eval 4).bind upOp.eval = some 5 ∧
    bad.eval 4 = none := by
  dsimp [ShiftOp.Valid]
  refine ⟨⟨by omega, by omega, fun h => by omega, fun _ => by omega⟩,
          ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩,
          by omega, by omega, by decide, by decide⟩

/-! ## 4. Compile-Time Variable Wire Collapse (`compile_var_collapse_sound`) -/

/-- Raw AG98 bracket prefix `B_d, B_{d+1}, ..., B_{d+k-1}`. -/
def compileVarBrackets (d k : Nat) : List ShiftOp :=
  (List.range k).map (fun r => elemB (d + r))

/-- Raw AG98 variable wire `B_d, ..., B_{u-1}, C_u` from binder depth `d` to use depth `u`. -/
def compileVarRaw (d u : Nat) : List ShiftOp :=
  compileVarBrackets d (u - d) ++ [elemC u]

private theorem range_succ_eq (k : Nat) : List.range (k + 1) = List.range k ++ [k] :=
  List.range_succ

/-- Any non-empty ascending bracket chain `B_d · ... · B_{d+k}` (`k + 1` brackets)
    has the EXACT same level action as the single positive `ShiftOp(d, k + 1, d, true)`
    on EVERY `L : Nat`. -/
theorem compileVarBrackets_succ_sound (d k : Nat) (L : Nat) :
    evalChain (compileVarBrackets d (k + 1)) L =
      (ShiftOp.mk d ((k + 1 : Nat) : Int) d true false).eval L := by
  induction k generalizing L with
  | zero =>
    simp [compileVarBrackets, evalChain, elemB]
  | succ k ih =>
    unfold compileVarBrackets
    rw [range_succ_eq, List.map_append, evalChain_append]
    have hpre : evalChain (compileVarBrackets d (k + 1)) L =
        (ShiftOp.mk d ((k + 1 : Nat) : Int) d true false).eval L := ih L
    change (evalChain (compileVarBrackets d (k + 1)) L).bind (evalChain [elemB (d + (k + 1))]) = _
    rw [hpre]
    have hv1 : (ShiftOp.mk d ((k + 1 : Nat) : Int) d true false).Valid := by
      dsimp [ShiftOp.Valid]; exact ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩
    have hA := (branchA_pos_sound
      ⟨d, ((k + 1 : Nat) : Int), d, true, false⟩
      (elemB (d + (k + 1)))
      hv1
      (elemB_valid (d + (k + 1)) false)
      (by dsimp; omega)
      (by simp [elemB])
      (by simp [elemB])
      (by simp [elemB]; omega)).2 L
    have hdelta : (((k + 1 : Nat) : Int) + (elemB (d + (k + 1))).delta) = (((k + 2 : Nat) : Int)) := by
      simp [elemB]; omega
    simpa [evalChain, hdelta] using hA

/-- **Compile-Time Variable Wire Collapse Soundness (`compile_var_collapse_sound`):**
    For binder depth `d` and use depth `u` with `d ≤ u`, the raw AG98 variable wire
    `B_d · ... · B_{u-1} · C_u`:
    1. When `u = d + 1`: collapses to `id` on every legal level `L ≠ d` (and forbids `L = d`).
    2. When `u ≠ d + 1`: collapses to the single valid `ShiftOp(d, u - d - 1, d, safe := true)`
       with EXACT pointwise equality on EVERY `L : Nat`! -/
theorem compile_var_collapse_sound (d u : Nat) (hdu : d ≤ u) :
    (u = d + 1 →
      evalChain (compileVarRaw d u) d = none ∧
      ∀ L : Nat, L ≠ d → evalChain (compileVarRaw d u) L = some L) ∧
    (u ≠ d + 1 →
      let collapsed : ShiftOp := ⟨d, (u : Int) - (d : Int) - 1, d, true, false⟩
      collapsed.Valid ∧
      ∀ L : Nat, evalChain (compileVarRaw d u) L = collapsed.eval L) := by
  constructor
  · intro heq
    rw [heq]
    have hsub : d + 1 - d = 1 := by omega
    have hraw : compileVarRaw d (d + 1) = [elemB d, elemC (d + 1)] := by
      simp [compileVarRaw, compileVarBrackets, hsub, List.range_succ]
    rw [hraw]
    have hA := branchA_counit_sound (elemB d) (elemC (d + 1))
      (elemB_valid d false) (elemC_valid (d + 1) false)
      (by simp [elemB]) (by simp [elemB, elemC]) (by simp [elemB, elemC]) (by simp [elemB, elemC])
    constructor
    · simpa [evalChain] using hA.1
    · intro L hne; simpa [evalChain] using hA.2 L hne
  · intro hne
    by_cases heq0 : u = d
    · rw [heq0]
      have hsub : d - d = 0 := by omega
      refine ⟨by dsimp [ShiftOp.Valid]; exact ⟨by omega, by omega, fun h => by omega, fun _ => by omega⟩, ?_⟩
      intro L
      simp [compileVarRaw, compileVarBrackets, hsub, evalChain, elemC]
    · have hge2 : u ≥ d + 2 := by omega
      let k : Nat := u - d - 1
      have hk_pos : k ≥ 1 := by omega
      have hud : u - d = k + 1 := by omega
      have hvC : (ShiftOp.mk d ((u : Int) - (d : Int) - 1) d true false).Valid := by
        dsimp [ShiftOp.Valid]; exact ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩
      refine ⟨hvC, ?_⟩
      intro L
      unfold compileVarRaw
      rw [hud, evalChain_append, compileVarBrackets_succ_sound d k L]
      have hv1 : (ShiftOp.mk d ((k + 1 : Nat) : Int) d true false).Valid := by
        dsimp [ShiftOp.Valid]; exact ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩
      have hA := (branchA_pos_sound
        ⟨d, ((k + 1 : Nat) : Int), d, true, false⟩
        (elemC u)
        hv1
        (elemC_valid u false)
        (by dsimp; omega)
        (by simp [elemC]; omega)
        (by simp [elemC]; omega)
        (by simp [elemC]; omega)).2 L
      have hdEq : ((k + 1 : Nat) : Int) + (elemC u).delta = (u : Int) - (d : Int) - 1 := by
        simp [elemC]; omega
      rw [hdEq] at hA
      simpa [evalChain] using hA

/-! ## 5. Network-Level `t-safe` Invariant Interface (TOIOFPL Thm. 9.4.2, Track A Ready) -/

/-- The 10 polarized S8S10 native tags (mirroring `S8S10.Tag` in `S8S10/Interaction.lean`). -/
inductive Tag10
  | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg | dupPos
  deriving Repr, DecidableEq, Inhabited

/-- Optimal TOIOFPL §9.4 / BOHM safety-clearing policy:
    clear `t-safe` ONLY when a `ShiftOp` crosses `lam`; preserve `t-safe` across
    `app`, `lapp`, `dupPos`, `dupNeg`, `frc`, `nfrcPos`, `nfrcNeg`, `eraPos`, `eraNeg`. -/
def Tag10.clearsSafe (t : Tag10) : Bool :=
  t == .lam

/-- Update a `ShiftOp`'s safety tag after crossing a native node of tag `t`. -/
def safeUpdate (t : Tag10) (op : ShiftOp) : ShiftOp :=
  { op with safe := if t.clearsSafe then false else op.safe }

theorem safeUpdate_preserves_valid (t : Tag10) {op : ShiftOp} (h : op.Valid) :
    (safeUpdate t op).Valid := h

theorem safeUpdate_clears_iff_lam (t : Tag10) (op : ShiftOp) :
    (safeUpdate t op).safe = true ↔ op.safe = true ∧ t ≠ .lam := by
  cases t <;> simp [safeUpdate, Tag10.clearsSafe]

/-- Multi-step reachability closure for an arbitrary transition relation `Step`. -/
inductive Reach {State : Type} (Step : State → State → Prop) : State → State → Prop where
  | refl (s : State) : Reach Step s s
  | step {s1 s2 s3 : State} : Step s1 s2 → Reach Step s2 s3 → Reach Step s1 s3

/-- **Track A Network-Level `t-safe` Invariant Interface (TOIOFPL Def. 9.3.1 & Thm. 9.4.2):**
    Abstracts the global graph invariants required to lift local 3-Cell Collapse soundness
    (`branchA_level_sound`, `branchB_level_sound`) to an entire polarized S8S10 net reduction:
    - `InOriented s op`: `op` is oriented IN along every consistent path (TOIOFPL p. 300),
      so it can never meet an OUT-oriented `app.0` principal port and can never meet an
      opposite `ShiftOp` head-on.
    - `SafeOpsInOriented`: every live `t-safe` `ShiftOp` in `s` is `InOriented`.
    - `TwinAtomic`: any head-on cancellation between two `ShiftOp`s in `s` involves two
      unsafe twin residuals (`safe = false`) with identical `(m, delta, lo)`.

    Any concrete Track A `S8S10.Machine` discharging `init_ok`, `step_preserves`,
    `inOriented_no_app`, and `inOriented_no_cancel` immediately inherits
    `safe_never_hits_app`, `safe_never_cancels`, and `twin_cancel_exact` for all reachable nets. -/
structure TSafeNetInterface (State : Type) (Step : State → State → Prop) where
  Init            : State → Prop
  LiveOp          : State → ShiftOp → Prop
  InOriented      : State → ShiftOp → Prop
  HitsApp         : State → ShiftOp → Prop
  HeadOnCancel    : State → ShiftOp → ShiftOp → Prop
  /-- Geometric polarity exclusion (TOIOFPL p. 300): IN-oriented operators never hit OUT `app.0`. -/
  inOriented_no_app : ∀ s op, InOriented s op → ¬ HitsApp s op
  /-- Safe-path exclusion (TOIOFPL Def. 9.3.1): an IN-oriented safe operator never cancels head-on. -/
  inOriented_no_cancel : ∀ s op1 op2,
    (InOriented s op1 ∨ InOriented s op2) → ¬ HeadOnCancel s op1 op2
  /-- Base case: initial compiled net has all live `t-safe` ops IN-oriented and twin-atomic. -/
  init_ok : ∀ s, Init s →
    (∀ op, LiveOp s op → op.safe = true → InOriented s op) ∧
    (∀ op1 op2, HeadOnCancel s op1 op2 →
      op1.safe = false ∧ op2.safe = false ∧
      op1.m = op2.m ∧ op1.delta = op2.delta ∧ op1.lo = op2.lo)
  /-- Inductive step: every native + 3-cell collapse step with `clearsSafe := (· == .lam)`
      preserves the global `t-safe` invariant (TOIOFPL Thm. 9.4.2). -/
  step_preserves : ∀ {s1 s2},
    ((∀ op, LiveOp s1 op → op.safe = true → InOriented s1 op) ∧
     (∀ op1 op2, HeadOnCancel s1 op1 op2 →
       op1.safe = false ∧ op2.safe = false ∧
       op1.m = op2.m ∧ op1.delta = op2.delta ∧ op1.lo = op2.lo)) →
    Step s1 s2 →
    ((∀ op, LiveOp s2 op → op.safe = true → InOriented s2 op) ∧
     (∀ op1 op2, HeadOnCancel s2 op1 op2 →
       op1.safe = false ∧ op2.safe = false ∧
       op1.m = op2.m ∧ op1.delta = op2.delta ∧ op1.lo = op2.lo))

namespace TSafeNetInterface

variable {State : Type} {Step : State → State → Prop}

/-- The global `t-safe` invariant at state `s`. -/
def Inv (I : TSafeNetInterface State Step) (s : State) : Prop :=
  (∀ op, I.LiveOp s op → op.safe = true → I.InOriented s op) ∧
  (∀ op1 op2, I.HeadOnCancel s op1 op2 →
    op1.safe = false ∧ op2.safe = false ∧
    op1.m = op2.m ∧ op1.delta = op2.delta ∧ op1.lo = op2.lo)

private theorem reach_preserves_inv_aux (I : TSafeNetInterface State Step)
    {s1 s2 : State} (hreach : Reach Step s1 s2) (h1 : I.Inv s1) :
    I.Inv s2 := by
  induction hreach with
  | refl _ => exact h1
  | step hstep _ ih => exact ih (I.step_preserves h1 hstep)

/-- Multi-step reachability preserves the global `t-safe` invariant from any initial state. -/
theorem reach_preserves_inv (I : TSafeNetInterface State Step)
    {s0 s : State} (h0 : I.Init s0) (hreach : Reach Step s0 s) :
    I.Inv s :=
  I.reach_preserves_inv_aux hreach (I.init_ok s0 h0)

/-- **`safe_never_hits_app` (TOIOFPL p. 300):**
    In every reachable net (with `t-safe` cleared ONLY on `lam`), NO live `t-safe` `ShiftOp`
    ever hits an `app` principal port (`safe_hit_app = 0`). -/
theorem safe_never_hits_app (I : TSafeNetInterface State Step)
    {s0 s : State} (h0 : I.Init s0) (hreach : Reach Step s0 s)
    {op : ShiftOp} (hlive : I.LiveOp s op) (hsafe : op.safe = true) :
    ¬ I.HitsApp s op :=
  I.inOriented_no_app s op ((I.reach_preserves_inv h0 hreach).1 op hlive hsafe)

/-- **`safe_never_cancels` (TOIOFPL Thm. 9.4.2):**
    In every reachable net (with `t-safe` cleared ONLY on `lam`), NO live `t-safe` `ShiftOp`
    ever participates in a head-on cancellation (`safe_cancel_violations = 0`). -/
theorem safe_never_cancels (I : TSafeNetInterface State Step)
    {s0 s : State} (h0 : I.Init s0) (hreach : Reach Step s0 s)
    {op1 op2 : ShiftOp}
    (hlive : (I.LiveOp s op1 ∧ op1.safe = true) ∨ (I.LiveOp s op2 ∧ op2.safe = true)) :
    ¬ I.HeadOnCancel s op1 op2 := by
  have hInv := I.reach_preserves_inv h0 hreach
  rcases hlive with ⟨h1, hs1⟩ | ⟨h2, hs2⟩
  · exact I.inOriented_no_cancel s op1 op2 (Or.inl (hInv.1 op1 h1 hs1))
  · exact I.inOriented_no_cancel s op1 op2 (Or.inr (hInv.1 op2 h2 hs2))

/-- **Twin-Atomicity (`twin_cancel_exact`):**
    Every head-on cancellation in any reachable net occurs exclusively between two unsafe
    (`safe = false`) twin residuals carrying the exact same `(m, delta, lo)`. -/
theorem twin_cancel_exact (I : TSafeNetInterface State Step)
    {s0 s : State} (h0 : I.Init s0) (hreach : Reach Step s0 s)
    {op1 op2 : ShiftOp} (hc : I.HeadOnCancel s op1 op2) :
    op1.safe = false ∧ op2.safe = false ∧
    op1.m = op2.m ∧ op1.delta = op2.delta ∧ op1.lo = op2.lo :=
  (I.reach_preserves_inv h0 hreach).2 op1 op2 hc

end TSafeNetInterface

end S8S10.TSafeSoundness
