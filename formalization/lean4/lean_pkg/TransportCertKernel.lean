/-!
# Trusted Algebraic `Transport` Certificate Kernel (`TransportCertKernel.lean`)
# Sprint 21B Track 21F — Candidate 101 (`s8s10-cdd101`)

Standalone, `Init`-only, zero-`sorry`, zero-custom-axiom Lean 4.24.0 Trusted Computing Base (TCB)
formalizing the algebraic `Transport` proof system and deterministic DAG certificate kernel:

1. **Concrete Pure-$F^+$ / Thompson-$F$ Dyadic Stream Action Model (`CanonPoint`, `DyadicInterval`)**:
   - Canonical complemented dyadic points `CanonPoint` (`stripOnes stk = stk`), total bijective
     generators `evalStepFwd m` ($x_m$) and `evalStepBwd m` ($x_m^{-1}$), exact Thompson-$F$
     defining relations (`x_j * x_i = x_i * x_{j+1}` and `x_{j+1}^{-1} * x_i^{-1} = x_i^{-1} * x_j^{-1}`
     for `i < j`), and constant-time checkable dyadic intervals `DyadicInterval`.
2. **Compact Symbolic `Term` Algebra & Free-Monoid vs. Group Action Semantics**:
   - `Term` supports $O(1)$-size exponential powers `pow a m` (e.g. $m = 2^{60}$) and `lift d a`,
     with free-monoid word semantics `evalWord : Term → List Letter` and total Thompson-$F$
     action `act : Term → CanonPoint → CanonPoint`, proved coherent (`act_eq_actWord_evalWord`).
3. **Typed Algebraic Certificate Judgments (External Review §2.4) & Strict Hierarchy**:
   - `WordEq`, `GroupEq`, `PointEq`, `IntervalEq`, `Transport` (4-sided), `Transport3` (3-sided),
     `LocalTransport` (interval-guarded), and `MapsInto` (interval invariance).
   - Proves the full soundness downcast chain `WordEq → GroupEq → IntervalEq → PointEq` AND
     machine-checked strict non-reversibility counterexamples (`GroupEq ⇏ WordEq`,
     `IntervalEq ⇏ GroupEq`, `PointEq ⇏ IntervalEq`, `PointEq ⇏ GroupEq`,
     `LocalTransport ⇏ Transport3`).
4. **Core Algebraic, Thompson-$F$, `Omega` Staircase & Local-Transport Inference Rules**:
   - `REFL`, `SYM`, `TRANS`, `CONCAT`, `POWER`, `TRANSPORT_MUL`, `TRANSPORT_POW`,
     `TRANSPORT_COMPOSE`, `CONJUGATE_POW`, `THOMPSON_SHIFT`, `THOMPSON_SHIFT_POW`,
     `OMEGA_STAIRCASE_COLLAPSE` (`x_2^{-k} * x_0^{-1} = x_0^{-1} * x_1^{-k}` AND
     `Lift(1, w_k^{-1}) * x_0^{-1} * w_k = x_1^k * x_0^{-(k+1)}` for BOTH the inductive
     exponential-unfolding `omegaWord k` and the pure `x_0^{-k}` / staircase words),
     and `LOCAL_TRANSPORT_POW` (plus a concrete non-global commutativity witness on `slotEq 0`).
5. **Executable Deterministic `CertDAG` Checker, Soundness & Strict Linear RAM Complexity**:
   - Hash-consed / indexed `ExprPool` (`Array ExprNode`) + proof DAG (`Array CertStep`) supporting
     arbitrary subterm and proof-step sharing without tree blowup.
   - Executable `checkCertDAG : CertDAG → Bool` and explicit RAM step-cost `checkCost : CertDAG → Nat`.
   - Proves `checkCertDAG_sound` (every step in a verified DAG holds semantically) and
     `checkCertDAG_cost_linear` (`checkCost dag ≤ 8 * dag.length`, strictly linear and
     completely independent of $2^m$ unfolded bit lengths).
6. **Machine-Checked Concrete Witnesses**:
   - $O(1)$-step `CertDAG` witnesses verified by `decide` for:
     * `(x_0 * x_1)^(2^60) * x_0 = x_0 * (x_1 * x_0)^(2^60)` (`CONJUGATE_POW`),
     * `x_2^{-(2^60)} * x_0^{-1} = x_0^{-1} * x_1^{-(2^60)}` (`OMEGA_STAIRCASE`),
     * `x_1^(2^60) * x_0^{-1} =_{slotEq 0} x_0^{-1} * x_1^(2^60)` (`LOCAL_TRANSPORT_POW`).
   - **Iterated Squaring Family Theorem**: explicit $O(k)$-size `CertDAG` (`length = 7 + 3 * k`)
     proving `A_k * R = R * B_k` while `(evalWord A_k).length = 2 ^ k`.
   - **General Mid-Inserted Squaring Theorem**: explicit $O(k)$-size `CertDAG` (`length = 7 + 12 * k`)
     for `A_{i+1} = A_i * C_i * A_i`, `B_{i+1} = B_i * D_i * B_i` (`Comm4_Sq` / `SqAltF0F1`)
     while `(evalWord A_k).length = 2 ^ (k + 1) - 1 ≥ 2 ^ k`, plus the general abstract theorem.
-/

namespace S8S10.TransportCertKernel

/-! ============================================================================
    PART 1 — Standalone Pure-$F^+$ / Thompson-$F$ Dyadic Stream Action Model
    ============================================================================ -/

/-- Strip trailing `true` bits from a bitstring (`stk · 1^∞` canonicalization). -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

@[simp] theorem stripOnes_nil : stripOnes [] = [] := rfl

@[simp] theorem stripOnes_cons_false (rest : List Bool) :
    stripOnes (false :: rest) = false :: stripOnes rest := rfl

theorem canon_of_cons_false {rest : List Bool}
    (h : stripOnes (false :: rest) = false :: rest) :
    stripOnes rest = rest := by
  simp only [stripOnes] at h
  injection h

theorem canon_of_cons_true {rest : List Bool}
    (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    injection h with _ hrest
    refine ⟨?_, hrest⟩
    intro hc
    rw [hc] at hrest
    cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool}
    (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

/-- Canonical complemented dyadic point `Psi(slot, stk · 1^∞) ∈ (slot, slot + 1]`. -/
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPoint.ext {x y : CanonPoint} (hslot : x.slot = y.slot) (hstk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hslot hstk; subst hslot; subst hstk; rfl

instance : DecidableEq CanonPoint := fun x y =>
  if hs : x.slot = y.slot then
    if hk : x.stk = y.stk then
      isTrue (CanonPoint.ext hs hk)
    else
      isFalse (fun h => hk (congrArg CanonPoint.stk h))
  else
    isFalse (fun h => hs (congrArg CanonPoint.slot h))

/-- Standard integer dyadic point `⟨s, [], rfl⟩` ($\Psi = s + 1$). -/
def CanonPoint.ofSlot (s : Nat) : CanonPoint := ⟨s, [], rfl⟩

/-- Sub-unit dyadic midpoint `⟨0, [false], rfl⟩` ($\Psi = 1/2$). -/
def CanonPoint.half : CanonPoint := ⟨0, [false], rfl⟩

/-- Exact total action of Thompson-$F$ generator $x_m$ (`evalStepFwd m`) on `CanonPoint`. -/
def evalStepFwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else
      ⟨s + 1, stk, hcan⟩

/-- Exact total action of inverse Thompson-$F$ generator $x_m^{-1}$ (`evalStepBwd m`). -/
def evalStepBwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by intro hc; cases hc)⟩
    else
      ⟨s - 1, stk, hcan⟩

theorem evalStepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp [evalStepFwd, h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hcan : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hcan⟩ = ⟨m, rest, canon_of_cons_false hcan⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hcan : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hcan⟩ = ⟨m + 1, rest, (canon_of_cons_true hcan).2⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [evalStepFwd, h1, h2]

theorem evalStepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp [evalStepBwd, h]

theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hcan⟩ = ⟨m, false :: stk, canon_cons_false hcan⟩ := by
  simp [evalStepBwd]

theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hcan : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

/-- Exact right-inverse: `x_m^{-1} (x_m p) = p`. -/
theorem evalStepBwd_evalStepFwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt, evalStepBwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepBwd_eq]
        · have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt1 (by omega : m + 1 < s + 1)]
      exact CanonPoint.ext (by simp) rfl

/-- Exact left-inverse: `x_m (x_m^{-1} p) = p`. -/
theorem evalStepFwd_evalStepBwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepBwd_lt hlt, evalStepFwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [evalStepBwd_gt1 hgt, evalStepFwd_gt (by omega : m < s - 1)]
        exact CanonPoint.ext (by simp; omega) rfl

/-- Exact Thompson-$F$ defining relation on `CanonPoint` (in diagrammatic order:
    applying `x_j` then `x_i` equals applying `x_i` then `x_{j+1}` for `i < j`). -/
theorem thompson_step_fwd {i j : Nat} (hlt : i < j) (p : CanonPoint) :
    evalStepFwd i (evalStepFwd j p) = evalStepFwd (j + 1) (evalStepFwd i p) := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases h1 : s < i
  · rw [evalStepFwd_lt (by omega : s < j), evalStepFwd_lt h1,
        evalStepFwd_lt (by omega : s < j + 1)]
  · by_cases h2 : s = i
    · subst s
      rw [evalStepFwd_lt hlt]
      cases stk with
      | nil =>
        rw [evalStepFwd_eq_nil, evalStepFwd_lt (by omega : i + 1 < j + 1)]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepFwd_lt (by omega : i < j + 1)]
        · rw [evalStepFwd_eq_true, evalStepFwd_lt (by omega : i + 1 < j + 1)]
    · by_cases h3 : s < j
      · have hgt : i < s := by omega
        rw [evalStepFwd_lt h3, evalStepFwd_gt hgt,
            evalStepFwd_lt (by omega : s + 1 < j + 1)]
      · by_cases h4 : s = j
        · subst s
          cases stk with
          | nil =>
            rw [evalStepFwd_eq_nil, evalStepFwd_gt (by omega : i < j + 1),
                evalStepFwd_gt hlt, evalStepFwd_eq_nil]
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false, evalStepFwd_gt hlt, evalStepFwd_gt hlt, evalStepFwd_eq_false]
            · rw [evalStepFwd_eq_true, evalStepFwd_gt (by omega : i < j + 1),
                  evalStepFwd_gt hlt, evalStepFwd_eq_true]
        · have hgt2 : j < s := by omega
          rw [evalStepFwd_gt hgt2, evalStepFwd_gt (by omega : i < s + 1),
              evalStepFwd_gt (by omega : i < s), evalStepFwd_gt (by omega : j + 1 < s + 1)]

/-- Exact inverse Thompson-$F$ defining relation on `CanonPoint`:
    applying `x_{j+1}^{-1}` then `x_i^{-1}` equals applying `x_i^{-1}` then `x_j^{-1}` (`i < j`). -/
theorem thompson_step_bwd {i j : Nat} (hlt : i < j) (p : CanonPoint) :
    evalStepBwd i (evalStepBwd (j + 1) p) = evalStepBwd j (evalStepBwd i p) := by
  have h1 := thompson_step_fwd hlt (evalStepBwd j (evalStepBwd i p))
  rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at h1
  have h2 := congrArg (evalStepBwd (j + 1)) h1
  rw [evalStepBwd_evalStepFwd] at h2
  have h3 := congrArg (evalStepBwd i) h2
  rw [evalStepBwd_evalStepFwd] at h3
  exact h3

/-- Exact lift equivariance of `evalStepFwd`: shifting slots ≥ `d` by `evalStepFwd i`
    equals `evalStepFwd (i + d)` on ALL `CanonPoint`s. -/
theorem evalStepFwd_add_eq_lift (d i : Nat) (p : CanonPoint) :
    evalStepFwd (i + d) p =
      if p.slot < d then p
      else
        let y := evalStepFwd i ⟨p.slot - d, p.stk, p.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hd : s < d
  · simp only [hd, ↓reduceIte]
    exact evalStepFwd_lt (by omega : s < i + d) stk hcan
  · simp only [hd, ↓reduceIte]
    by_cases hlt : s - d < i
    · rw [evalStepFwd_lt (by omega : s < i + d), evalStepFwd_lt hlt]
      exact CanonPoint.ext (by simp; omega) rfl
    · by_cases heq : s - d = i
      · have hs : s = i + d := by omega
        subst hs
        have hsub : i + d - d = i := by omega
        cases stk with
        | nil =>
          rw [evalStepFwd_eq_nil]
          have hstep : evalStepFwd i ⟨i + d - d, [], rfl⟩ = ⟨i + 1, [], rfl⟩ := by
            simp only [hsub]; exact evalStepFwd_eq_nil i
          rw [hstep]
          exact CanonPoint.ext (by simp; omega) rfl
        | cons b rest =>
          cases b
          · rw [evalStepFwd_eq_false]
            have hstep : evalStepFwd i ⟨i + d - d, false :: rest, hcan⟩ =
                ⟨i, rest, canon_of_cons_false hcan⟩ := by
              simp only [hsub]; exact evalStepFwd_eq_false i rest hcan
            rw [hstep]
          · rw [evalStepFwd_eq_true]
            have hstep : evalStepFwd i ⟨i + d - d, true :: rest, hcan⟩ =
                ⟨i + 1, rest, (canon_of_cons_true hcan).2⟩ := by
              simp only [hsub]; exact evalStepFwd_eq_true i rest hcan
            rw [hstep]
            exact CanonPoint.ext (by simp; omega) rfl
      · have hgt : i < s - d := by omega
        rw [evalStepFwd_gt (by omega : i + d < s), evalStepFwd_gt hgt]
        exact CanonPoint.ext (by simp; omega) rfl

/-- Exact lift equivariance of `evalStepBwd`: shifting slots ≥ `d` by `evalStepBwd i`
    equals `evalStepBwd (i + d)` on ALL `CanonPoint`s. -/
theorem evalStepBwd_add_eq_lift (d i : Nat) (p : CanonPoint) :
    evalStepBwd (i + d) p =
      if p.slot < d then p
      else
        let y := evalStepBwd i ⟨p.slot - d, p.stk, p.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hd : s < d
  · simp only [hd, ↓reduceIte]
    exact evalStepBwd_lt (by omega : s < i + d) stk hcan
  · simp only [hd, ↓reduceIte]
    by_cases hlt : s - d < i
    · rw [evalStepBwd_lt (by omega : s < i + d), evalStepBwd_lt hlt]
      exact CanonPoint.ext (by simp; omega) rfl
    · by_cases heq : s - d = i
      · have hs : s = i + d := by omega
        subst hs
        have hsub : i + d - d = i := by omega
        rw [evalStepBwd_eq]
        have hstep : evalStepBwd i ⟨i + d - d, stk, hcan⟩ =
            ⟨i, false :: stk, canon_cons_false hcan⟩ := by
          simp only [hsub]; exact evalStepBwd_eq i stk hcan
        rw [hstep]
      · by_cases heq1 : s - d = i + 1
        · have hs : s = i + d + 1 := by omega
          subst hs
          have hsub : i + d + 1 - d = i + 1 := by omega
          cases stk with
          | nil =>
            rw [evalStepBwd_eq1_nil]
            have hstep : evalStepBwd i ⟨i + d + 1 - d, [], rfl⟩ = ⟨i, [], rfl⟩ := by
              simp only [hsub]; exact evalStepBwd_eq1_nil i
            rw [hstep]
          | cons b rest =>
            rw [evalStepBwd_eq1_cons]
            have hstep : evalStepBwd i ⟨i + d + 1 - d, b :: rest, hcan⟩ =
                ⟨i, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
              simp only [hsub]; exact evalStepBwd_eq1_cons i b rest hcan
            rw [hstep]
        · have hgt : i + 1 < s - d := by omega
          rw [evalStepBwd_gt1 (by omega : i + d + 1 < s), evalStepBwd_gt1 hgt]
          exact CanonPoint.ext (by simp; omega) rfl

/-! ### Constant-Time Checkable Dyadic Intervals -/

/-- Dyadic intervals over `CanonPoint` ($\Psi \in \mathbb{Q}_{>0}$), all with $O(1)$ membership test. -/
inductive DyadicInterval where
  | all                      -- (0, ∞)
  | slotGe (d : Nat)         -- (d, ∞)      : d ≤ p.slot
  | slotLt (d : Nat)         -- (0, d]      : p.slot < d
  | slotRange (lo hi : Nat)  -- (lo, hi]    : lo ≤ p.slot ∧ p.slot < hi
  | slotEq (s : Nat)         -- (s, s + 1]  : p.slot = s
  | halfLeft (s : Nat)       -- (s, s+1/2]  : p.slot = s ∧ headBit = false
  | halfRight (s : Nat)      -- (s+1/2,s+1] : p.slot = s ∧ headBit = true
  deriving Repr, DecidableEq

/-- Exact $O(1)$ dyadic interval membership predicate. -/
def inInterval (I : DyadicInterval) (p : CanonPoint) : Bool :=
  match I with
  | .all => true
  | .slotGe d => decide (d ≤ p.slot)
  | .slotLt d => decide (p.slot < d)
  | .slotRange lo hi => decide (lo ≤ p.slot) && decide (p.slot < hi)
  | .slotEq s => decide (p.slot = s)
  | .halfLeft s =>
    decide (p.slot = s) &&
    match p.stk with
    | false :: _ => true
    | _ => false
  | .halfRight s =>
    decide (p.slot = s) &&
    match p.stk with
    | false :: _ => false
    | _ => true

/-! ============================================================================
    PART 2 — Compact Symbolic `Term` Algebra, Free-Monoid Words & Group Action
    ============================================================================ -/

/-- Signed Thompson-$F$ generator letter in the free monoid. -/
inductive Letter where
  | pos (idx : Nat)    -- x_idx
  | neg (idx : Nat)    -- x_idx⁻¹
  deriving Repr, DecidableEq

/-- Invert a single signed letter. -/
def Letter.inv : Letter → Letter
  | .pos i => .neg i
  | .neg i => .pos i

@[simp] theorem Letter.inv_inv (l : Letter) : l.inv.inv = l := by
  cases l <;> rfl

/-- Lift a single letter's index by `+d`. -/
def Letter.lift (d : Nat) : Letter → Letter
  | .pos i => .pos (i + d)
  | .neg i => .neg (i + d)

/-- Invert a free-monoid word (`(w₁ · w₂)⁻¹ = w₂⁻¹ · w₁⁻¹`). -/
def invertWord : List Letter → List Letter
  | [] => []
  | l :: ls => invertWord ls ++ [l.inv]

theorem invertWord_append (u v : List Letter) :
    invertWord (u ++ v) = invertWord v ++ invertWord u := by
  induction u with
  | nil => simp [invertWord]
  | cons l ls ih => simp [invertWord, ih, List.append_assoc]

theorem invertWord_inv (w : List Letter) : invertWord (invertWord w) = w := by
  induction w with
  | nil => rfl
  | cons l ls ih => simp [invertWord, invertWord_append, ih]

/-- Repeat a free-monoid word `m` times (`w^m`). -/
def repeatWord (w : List Letter) : Nat → List Letter
  | 0 => []
  | m + 1 => w ++ repeatWord w m

theorem repeatWord_add (w : List Letter) (m n : Nat) :
    repeatWord w (m + n) = repeatWord w m ++ repeatWord w n := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [repeatWord, ih, List.append_assoc]

theorem repeatWord_succ_right (w : List Letter) (m : Nat) :
    repeatWord w (m + 1) = repeatWord w m ++ w := by
  have h := repeatWord_add w m 1
  simp only [repeatWord, List.append_nil] at h
  exact h

theorem repeatWord_length (w : List Letter) (m : Nat) :
    (repeatWord w m).length = m * w.length := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    simp only [repeatWord, List.length_append, ih, Nat.succ_mul]
    omega

theorem invertWord_repeatWord (w : List Letter) (m : Nat) :
    invertWord (repeatWord w m) = repeatWord (invertWord w) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeatWord, invertWord_append, ih, ← repeatWord_succ_right]

/-- Lift all generator indices in a word by `+d`. -/
def liftWord (d : Nat) (w : List Letter) : List Letter :=
  w.map (Letter.lift d)

theorem liftWord_append (d : Nat) (u v : List Letter) :
    liftWord d (u ++ v) = liftWord d u ++ liftWord d v := by
  simp [liftWord]

theorem liftWord_repeatWord (d : Nat) (w : List Letter) (m : Nat) :
    liftWord d (repeatWord w m) = repeatWord (liftWord d w) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [repeatWord, liftWord_append, ih]

theorem liftWord_invertWord (d : Nat) (w : List Letter) :
    liftWord d (invertWord w) = invertWord (liftWord d w) := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    cases l <;>
      simp only [invertWord, liftWord, List.map_cons, List.map_nil, List.map_append,
        Letter.inv, Letter.lift] at ih ⊢ <;>
      rw [ih]

/-- Free-monoid action of a single letter on `CanonPoint`. -/
def actLetter : Letter → CanonPoint → CanonPoint
  | .pos i, p => evalStepFwd i p
  | .neg i, p => evalStepBwd i p

/-- Diagrammatic action of a word on `CanonPoint`: apply letters left-to-right. -/
def actWord : List Letter → CanonPoint → CanonPoint
  | [], p => p
  | l :: ls, p => actWord ls (actLetter l p)

theorem actWord_append (u v : List Letter) (p : CanonPoint) :
    actWord (u ++ v) p = actWord v (actWord u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons l ls ih => exact ih (actLetter l p)

theorem actLetter_inv_right (l : Letter) (p : CanonPoint) :
    actLetter l.inv (actLetter l p) = p := by
  cases l with
  | pos i => exact evalStepBwd_evalStepFwd i p
  | neg i => exact evalStepFwd_evalStepBwd i p

theorem actWord_invertWord_right (w : List Letter) (p : CanonPoint) :
    actWord (invertWord w) (actWord w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons l ls ih =>
    simp only [invertWord, actWord, actWord_append]
    rw [ih (actLetter l p), actLetter_inv_right]

theorem actWord_invertWord_left (w : List Letter) (p : CanonPoint) :
    actWord w (actWord (invertWord w) p) = p := by
  have h := actWord_invertWord_right (invertWord w) p
  rw [invertWord_inv] at h
  exact h

theorem actWord_liftWord (d : Nat) (w : List Letter) (p : CanonPoint) :
    actWord (liftWord d w) p =
      if p.slot < d then p
      else
        let y := actWord w ⟨p.slot - d, p.stk, p.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  induction w generalizing p with
  | nil =>
    simp only [liftWord, List.map_nil, actWord]
    by_cases hd : p.slot < d
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      exact CanonPoint.ext (by simp; omega) rfl
  | cons l ls ih =>
    have hcons : actWord (liftWord d (l :: ls)) p = actWord (liftWord d ls) (actLetter (Letter.lift d l) p) := rfl
    rw [hcons]
    have hstep : actLetter (Letter.lift d l) p =
        if p.slot < d then p
        else
          let y := actLetter l ⟨p.slot - d, p.stk, p.canon⟩
          ⟨y.slot + d, y.stk, y.canon⟩ := by
      cases l with
      | pos i => exact evalStepFwd_add_eq_lift d i p
      | neg i => exact evalStepBwd_add_eq_lift d i p
    rw [hstep]
    by_cases hd : p.slot < d
    · simp only [hd, ↓reduceIte]
      rw [ih p]
      simp [hd]
    · simp only [hd, ↓reduceIte]
      let q := actLetter l ⟨p.slot - d, p.stk, p.canon⟩
      show actWord (liftWord d ls) ⟨q.slot + d, q.stk, q.canon⟩ =
        let y := actWord ls q
        ⟨y.slot + d, y.stk, y.canon⟩
      rw [ih ⟨q.slot + d, q.stk, q.canon⟩]
      have hnot : ¬ (q.slot + d < d) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : q.slot + d - d = q.slot := by omega
      have hq : (⟨q.slot + d - d, q.stk, q.canon⟩ : CanonPoint) = q :=
        CanonPoint.ext hsub rfl
      rw [hq]

/-- Compact symbolic algebraic term (supports $O(1)$-size `pow a m` and `lift d a`). -/
inductive Term where
  | id
  | gen (idx : Nat)
  | invGen (idx : Nat)
  | mul (a b : Term)
  | inv (a : Term)
  | pow (a : Term) (m : Nat)
  | lift (d : Nat) (a : Term)
  deriving Repr, DecidableEq

/-- Semantic unfolding to the free monoid (used in specifications/proofs, NEVER called by `checkCertDAG`). -/
def evalWord : Term → List Letter
  | .id => []
  | .gen i => [.pos i]
  | .invGen i => [.neg i]
  | .mul a b => evalWord a ++ evalWord b
  | .inv a => invertWord (evalWord a)
  | .pow a m => repeatWord (evalWord a) m
  | .lift d a => liftWord d (evalWord a)

/-- Helper: iterate a point transformation `m` times. -/
def iterFn (f : CanonPoint → CanonPoint) : Nat → CanonPoint → CanonPoint
  | 0, p => p
  | m + 1, p => iterFn f m (f p)

theorem iterFn_succ_outer (f : CanonPoint → CanonPoint) (m : Nat) (p : CanonPoint) :
    iterFn f (m + 1) p = f (iterFn f m p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => exact ih (f p)

theorem iterFn_add (f : CanonPoint → CanonPoint) (m n : Nat) (p : CanonPoint) :
    iterFn f (m + n) p = iterFn f n (iterFn f m p) := by
  induction m generalizing p with
  | zero => simp [iterFn]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (f p)

theorem iterFn_congr {f g : CanonPoint → CanonPoint} (h : ∀ p, f p = g p)
    (m : Nat) (p : CanonPoint) :
    iterFn f m p = iterFn g m p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp only [iterFn, h, ih]

/-- Direct directional Thompson-$F$ action of `Term` on `CanonPoint`. -/
def actDir : Term → Bool → CanonPoint → CanonPoint
  | .id, _, p => p
  | .gen i, false, p => evalStepFwd i p
  | .gen i, true, p => evalStepBwd i p
  | .invGen i, false, p => evalStepBwd i p
  | .invGen i, true, p => evalStepFwd i p
  | .mul a b, false, p => actDir b false (actDir a false p)
  | .mul a b, true, p => actDir a true (actDir b true p)
  | .inv a, rev, p => actDir a (!rev) p
  | .pow a m, rev, p => iterFn (actDir a rev) m p
  | .lift d a, rev, p =>
    if p.slot < d then p
    else
      let y := actDir a rev ⟨p.slot - d, p.stk, p.canon⟩
      ⟨y.slot + d, y.stk, y.canon⟩

/-- Total forward Thompson-$F$ group action `act t p`. -/
def act (t : Term) (p : CanonPoint) : CanonPoint :=
  actDir t false p

theorem actWord_repeatWord (w : List Letter) (m : Nat) (p : CanonPoint) :
    actWord (repeatWord w m) p = iterFn (actWord w) m p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [repeatWord, actWord_append, iterFn]
    exact ih (actWord w p)

/-- Coherence of `actDir` with free-monoid word action `actWord`. -/
theorem actDir_eq_actWord (t : Term) (rev : Bool) (p : CanonPoint) :
    actDir t rev p = actWord (if rev then invertWord (evalWord t) else evalWord t) p := by
  induction t generalizing rev p with
  | id => cases rev <;> rfl
  | gen i => cases rev <;> rfl
  | invGen i => cases rev <;> rfl
  | mul a b iha ihb =>
    cases rev
    · simp only [actDir, evalWord, Bool.false_eq_true, ↓reduceIte, actWord_append]
      rw [iha false p, ihb false]
      simp
    · simp only [actDir, evalWord, ↓reduceIte, invertWord_append, actWord_append]
      rw [ihb true p, iha true]
      simp
  | inv a iha =>
    cases rev
    · simp only [actDir, Bool.not_false, evalWord, Bool.false_eq_true, ↓reduceIte]
      rw [iha true p]
      simp
    · simp only [actDir, Bool.not_true, evalWord, ↓reduceIte, invertWord_inv]
      rw [iha false p]
      simp
  | pow a m iha =>
    cases rev
    · simp only [actDir, evalWord, Bool.false_eq_true, ↓reduceIte, actWord_repeatWord]
      apply iterFn_congr
      intro q
      simpa using iha false q
    · simp only [actDir, evalWord, ↓reduceIte, invertWord_repeatWord, actWord_repeatWord]
      apply iterFn_congr
      intro q
      simpa using iha true q
  | lift d a iha =>
    cases rev
    · simp only [actDir, evalWord, Bool.false_eq_true, ↓reduceIte, actWord_liftWord]
      by_cases hd : p.slot < d
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have hq := iha false ⟨p.slot - d, p.stk, p.canon⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        rw [hq]
    · simp only [actDir, evalWord, ↓reduceIte, ← liftWord_invertWord, actWord_liftWord]
      by_cases hd : p.slot < d
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have hq := iha true ⟨p.slot - d, p.stk, p.canon⟩
        simp only [↓reduceIte] at hq
        rw [hq]

/-- Exact coherence between Thompson-$F$ action `act` and free-monoid word action `actWord (evalWord t)`. -/
theorem act_eq_actWord_evalWord (t : Term) (p : CanonPoint) :
    act t p = actWord (evalWord t) p := by
  simpa [act] using actDir_eq_actWord t false p

@[simp] theorem act_id (p : CanonPoint) : act .id p = p := rfl
@[simp] theorem act_gen (i : Nat) (p : CanonPoint) : act (.gen i) p = evalStepFwd i p := rfl
@[simp] theorem act_invGen (i : Nat) (p : CanonPoint) : act (.invGen i) p = evalStepBwd i p := rfl
@[simp] theorem act_mul (a b : Term) (p : CanonPoint) : act (.mul a b) p = act b (act a p) := rfl
@[simp] theorem act_pow (a : Term) (m : Nat) (p : CanonPoint) :
    act (.pow a m) p = iterFn (act a) m p := rfl

theorem act_inv_right (a : Term) (p : CanonPoint) : act (.inv a) (act a p) = p := by
  rw [act_eq_actWord_evalWord, act_eq_actWord_evalWord]
  exact actWord_invertWord_right (evalWord a) p

theorem act_inv_left (a : Term) (p : CanonPoint) : act a (act (.inv a) p) = p := by
  rw [act_eq_actWord_evalWord, act_eq_actWord_evalWord]
  exact actWord_invertWord_left (evalWord a) p

/-! ============================================================================
    PART 3 — Typed Algebraic Certificate Judgments & Soundness Hierarchy
    ============================================================================ -/

/-- Free-monoid unfolded word equality (`WordEq(X, Y)`). -/
def WordEq (x y : Term) : Prop :=
  evalWord x = evalWord y

/-- Thompson-$F$ group-action equality (`GroupEq(X, Y)`). -/
def GroupEq (x y : Term) : Prop :=
  ∀ p : CanonPoint, act x p = act y p

/-- Single-point evaluation equality (`PointEq(X, Y, p)`). -/
def PointEq (x y : Term) (p : CanonPoint) : Prop :=
  act x p = act y p

/-- Dyadic-interval restricted equality (`IntervalEq(X, Y, I)`). -/
def IntervalEq (x y : Term) (I : DyadicInterval) : Prop :=
  ∀ p : CanonPoint, inInterval I p = true → act x p = act y p

/-- 4-sided boundary transport (`Transport(L, X, Y, R)`): `L * X = Y * R`. -/
def Transport (l x y r : Term) : Prop :=
  GroupEq (.mul l x) (.mul y r)

/-- 3-sided boundary transport (`Transport3(X, R, Y)`): `X * R = R * Y`. -/
def Transport3 (x r y : Term) : Prop :=
  GroupEq (.mul x r) (.mul r y)

/-- Interval-guarded boundary transport (`LocalTransport(X, R, Y, I)`): `X * R =_I R * Y`. -/
def LocalTransport (x r y : Term) (I : DyadicInterval) : Prop :=
  IntervalEq (.mul x r) (.mul r y) I

/-- Interval invariance judgment (`MapsInto(R, I)`): `∀ p ∈ I, act R p ∈ I`. -/
def MapsInto (r : Term) (I : DyadicInterval) : Prop :=
  ∀ p : CanonPoint, inInterval I p = true → inInterval I (act r p) = true

/-! ### 3.1 Soundness Hierarchy Downcast Theorems -/

/-- Downcast 1: `WordEq → GroupEq`. -/
theorem wordEq_to_groupEq {x y : Term} (h : WordEq x y) : GroupEq x y := by
  intro p
  rw [act_eq_actWord_evalWord, act_eq_actWord_evalWord, h]

/-- Downcast 2: `GroupEq → IntervalEq` (for every dyadic interval `I`). -/
theorem groupEq_to_intervalEq {x y : Term} (h : GroupEq x y) (I : DyadicInterval) :
    IntervalEq x y I := fun p _ => h p

/-- Downcast 3: `IntervalEq → PointEq` (at any `p ∈ I`). -/
theorem intervalEq_to_pointEq {x y : Term} {I : DyadicInterval} {p : CanonPoint}
    (h : IntervalEq x y I) (hp : inInterval I p = true) : PointEq x y p :=
  h p hp

/-- Composed downcast: `GroupEq → PointEq`. -/
theorem groupEq_to_pointEq {x y : Term} (h : GroupEq x y) (p : CanonPoint) :
    PointEq x y p := h p

/-- 3-sided to 4-sided transport downcast. -/
theorem transport3_to_transport {x r y : Term} (h : Transport3 x r y) :
    Transport x r r y := h

/-- Global 3-sided transport to local interval-guarded transport downcast. -/
theorem transport3_to_localTransport {x r y : Term} (h : Transport3 x r y) (I : DyadicInterval) :
    LocalTransport x r y I := groupEq_to_intervalEq h I

/-! ============================================================================
    PART 4 — Core Algebraic, Thompson-$F$, `Omega` & Local-Transport Rules
    ============================================================================ -/

/-! ### 4.1 Free-Monoid (`WordEq`) Inference Rules -/

theorem wordEq_refl (x : Term) : WordEq x x := rfl
theorem wordEq_sym {x y : Term} (h : WordEq x y) : WordEq y x := h.symm
theorem wordEq_trans {x y z : Term} (h1 : WordEq x y) (h2 : WordEq y z) : WordEq x z := h1.trans h2

theorem wordEq_mul {x1 y1 x2 y2 : Term} (h1 : WordEq x1 y1) (h2 : WordEq x2 y2) :
    WordEq (.mul x1 x2) (.mul y1 y2) := by
  unfold WordEq at *; simp [evalWord, h1, h2]

theorem wordEq_pow {x y : Term} (h : WordEq x y) (m : Nat) :
    WordEq (.pow x m) (.pow y m) := by
  unfold WordEq at *; simp [evalWord, h]

theorem wordEq_inv {x y : Term} (h : WordEq x y) :
    WordEq (.inv x) (.inv y) := by
  unfold WordEq at *; simp [evalWord, h]

theorem wordEq_lift {x y : Term} (h : WordEq x y) (d : Nat) :
    WordEq (.lift d x) (.lift d y) := by
  unfold WordEq at *; simp [evalWord, h]

theorem wordEq_assoc (a b c : Term) : WordEq (.mul (.mul a b) c) (.mul a (.mul b c)) := by
  unfold WordEq; simp [evalWord, List.append_assoc]

theorem wordEq_id_left (a : Term) : WordEq (.mul .id a) a := by
  unfold WordEq; simp [evalWord]

theorem wordEq_id_right (a : Term) : WordEq (.mul a .id) a := by
  unfold WordEq; simp [evalWord]

theorem wordEq_pow_zero (a : Term) : WordEq (.pow a 0) .id := rfl

theorem wordEq_pow_one (a : Term) : WordEq (.pow a 1) a := by
  unfold WordEq; simp [evalWord, repeatWord]

theorem wordEq_pow_succ (a : Term) (m : Nat) :
    WordEq (.pow a (m + 1)) (.mul a (.pow a m)) := rfl

theorem wordEq_pow_succ_right (a : Term) (m : Nat) :
    WordEq (.pow a (m + 1)) (.mul (.pow a m) a) := by
  unfold WordEq; simp [evalWord, repeatWord_succ_right]

theorem wordEq_pow_add (a : Term) (m n : Nat) :
    WordEq (.pow a (m + n)) (.mul (.pow a m) (.pow a n)) := by
  unfold WordEq; simp [evalWord, repeatWord_add]

theorem wordEq_pow_two (a : Term) : WordEq (.pow a 2) (.mul a a) := by
  unfold WordEq; simp [evalWord, repeatWord]

/-- **`CONJUGATE_POW` (Free-Monoid Level):** `(u * v)^m * u = u * (v * u)^m`. -/
theorem wordEq_conjugate_pow (u v : Term) (m : Nat) :
    WordEq (.mul (.pow (.mul u v) m) u) (.mul u (.pow (.mul v u) m)) := by
  unfold WordEq
  simp only [evalWord]
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    simp only [repeatWord, List.append_assoc] at ih ⊢
    rw [ih]

theorem wordEq_inv_id : WordEq (.inv .id) .id := rfl
theorem wordEq_inv_gen (i : Nat) : WordEq (.inv (.gen i)) (.invGen i) := rfl
theorem wordEq_inv_invGen (i : Nat) : WordEq (.inv (.invGen i)) (.gen i) := rfl

theorem wordEq_inv_mul (a b : Term) :
    WordEq (.inv (.mul a b)) (.mul (.inv b) (.inv a)) := by
  unfold WordEq; simp [evalWord, invertWord_append]

theorem wordEq_inv_pow (a : Term) (m : Nat) :
    WordEq (.inv (.pow a m)) (.pow (.inv a) m) := by
  unfold WordEq; simp [evalWord, invertWord_repeatWord]

theorem wordEq_lift_id (d : Nat) : WordEq (.lift d .id) .id := rfl
theorem wordEq_lift_gen (d i : Nat) : WordEq (.lift d (.gen i)) (.gen (i + d)) := rfl
theorem wordEq_lift_invGen (d i : Nat) : WordEq (.lift d (.invGen i)) (.invGen (i + d)) := rfl

theorem wordEq_lift_mul (d : Nat) (a b : Term) :
    WordEq (.lift d (.mul a b)) (.mul (.lift d a) (.lift d b)) := by
  unfold WordEq; simp [evalWord, liftWord_append]

theorem wordEq_lift_inv (d : Nat) (a : Term) :
    WordEq (.lift d (.inv a)) (.inv (.lift d a)) := by
  unfold WordEq; simp [evalWord, liftWord_invertWord]

theorem wordEq_lift_pow (d : Nat) (a : Term) (m : Nat) :
    WordEq (.lift d (.pow a m)) (.pow (.lift d a) m) := by
  unfold WordEq; simp [evalWord, liftWord_repeatWord]

/-! ### 4.2 Group (`GroupEq`) & `Transport` Inference Rules -/

theorem groupEq_refl (x : Term) : GroupEq x x := fun _ => rfl
theorem groupEq_sym {x y : Term} (h : GroupEq x y) : GroupEq y x := fun p => (h p).symm
theorem groupEq_trans {x y z : Term} (h1 : GroupEq x y) (h2 : GroupEq y z) : GroupEq x z :=
  fun p => (h1 p).trans (h2 p)

/-- **`CONCAT` (`GroupEq`):** `X1 = Y1 → X2 = Y2 → X1 * X2 = Y1 * Y2`. -/
theorem groupEq_mul {x1 y1 x2 y2 : Term} (h1 : GroupEq x1 y1) (h2 : GroupEq x2 y2) :
    GroupEq (.mul x1 x2) (.mul y1 y2) := by
  intro p; simp only [act_mul, h1 p]; exact h2 _

/-- **`POWER` (`GroupEq`):** `X = Y → X^m = Y^m`. -/
theorem groupEq_pow {x y : Term} (h : GroupEq x y) (m : Nat) :
    GroupEq (.pow x m) (.pow y m) := by
  intro p
  simp only [act_pow]
  exact iterFn_congr h m p

theorem groupEq_inv_left (a : Term) : GroupEq (.mul (.inv a) a) .id := fun p => act_inv_left a p
theorem groupEq_inv_right (a : Term) : GroupEq (.mul a (.inv a)) .id := fun p => act_inv_right a p

/-- **`CONJUGATE_POW` (`GroupEq`):** `(u * v)^m * u = u * (v * u)^m`. -/
theorem groupEq_conjugate_pow (u v : Term) (m : Nat) :
    GroupEq (.mul (.pow (.mul u v) m) u) (.mul u (.pow (.mul v u) m)) :=
  wordEq_to_groupEq (wordEq_conjugate_pow u v m)

/-- **`TRANSPORT_COMPOSE`:** `L * X1 = Y1 * M → M * X2 = Y2 * R → L * (X1 * X2) = (Y1 * Y2) * R`. -/
theorem transport_compose {L X1 Y1 M X2 Y2 R : Term}
    (h1 : Transport L X1 Y1 M) (h2 : Transport M X2 Y2 R) :
    Transport L (.mul X1 X2) (.mul Y1 Y2) R := by
  intro p
  calc act (.mul L (.mul X1 X2)) p
      = act X2 (act (.mul L X1) p) := rfl
    _ = act X2 (act (.mul Y1 M) p) := by rw [h1 p]
    _ = act (.mul M X2) (act Y1 p) := rfl
    _ = act (.mul Y2 R) (act Y1 p) := by rw [h2 (act Y1 p)]
    _ = act (.mul (.mul Y1 Y2) R) p := rfl

/-- **`TRANSPORT_MUL`:** `a * r = r * b → c * r = r * d → (a * c) * r = r * (b * d)`. -/
theorem transport3_mul {a r b c d : Term}
    (h1 : Transport3 a r b) (h2 : Transport3 c r d) :
    Transport3 (.mul a c) r (.mul b d) := by
  intro p
  calc act (.mul (.mul a c) r) p
      = act (.mul c r) (act a p) := rfl
    _ = act (.mul r d) (act a p) := by rw [h2 (act a p)]
    _ = act d (act (.mul a r) p) := rfl
    _ = act d (act (.mul r b) p) := by rw [h1 p]
    _ = act (.mul r (.mul b d)) p := rfl

/-- **`TRANSPORT_POW`:** `a * r = r * b → ∀ m, a^m * r = r * b^m`. -/
theorem transport3_pow {a r b : Term} (h : Transport3 a r b) (m : Nat) :
    Transport3 (.pow a m) r (.pow b m) := by
  induction m with
  | zero =>
    intro p; rfl
  | succ m ih =>
    intro p
    have hstep := transport3_mul h ih p
    exact hstep

theorem transport3_refl (r : Term) : Transport3 .id r .id := fun _ => rfl

theorem transport3_congr {x x' r r' y y' : Term}
    (h : Transport3 x r y) (hx : GroupEq x x') (hr : GroupEq r r') (hy : GroupEq y y') :
    Transport3 x' r' y' :=
  groupEq_trans (groupEq_mul (groupEq_sym hx) (groupEq_sym hr))
    (groupEq_trans h (groupEq_mul hr hy))

/-! ### 4.3 Thompson-$F$ Shift Rules & `Omega` Staircase Collapse Identities -/

/-- **`THOMPSON_SHIFT`:** `i < j → x_j * x_i = x_i * x_{j+1}`. -/
theorem thompson_shift {i j : Nat} (hlt : i < j) :
    GroupEq (.mul (.gen j) (.gen i)) (.mul (.gen i) (.gen (j + 1))) :=
  fun p => thompson_step_fwd hlt p

/-- **`THOMPSON_SHIFT_POW`:** `i < j → x_j^m * x_i = x_i * x_{j+1}^m`. -/
theorem thompson_shift_pow {i j : Nat} (hlt : i < j) (m : Nat) :
    GroupEq (.mul (.pow (.gen j) m) (.gen i)) (.mul (.gen i) (.pow (.gen (j + 1)) m)) :=
  transport3_pow (thompson_shift hlt) m

/-- Inverse Thompson-$F$ shift: `i < j → x_{j+1}^{-1} * x_i^{-1} = x_i^{-1} * x_j^{-1}`. -/
theorem thompson_shift_inv {i j : Nat} (hlt : i < j) :
    GroupEq (.mul (.invGen (j + 1)) (.invGen i)) (.mul (.invGen i) (.invGen j)) :=
  fun p => thompson_step_bwd hlt p

/-- Inverse Thompson-$F$ power shift: `i < j → (x_{j+1}^{-1})^m * x_i^{-1} = x_i^{-1} * (x_j^{-1})^m`. -/
theorem thompson_shift_inv_pow {i j : Nat} (hlt : i < j) (m : Nat) :
    GroupEq (.mul (.pow (.invGen (j + 1)) m) (.invGen i))
            (.mul (.invGen i) (.pow (.invGen j) m)) :=
  transport3_pow (thompson_shift_inv hlt) m

/-- **`OMEGA_STAIRCASE_COLLAPSE` (Core Shift Power Identity):**
    `x_2^{-k} * x_0^{-1} = x_0^{-1} * x_1^{-k}` for ALL `k : Nat`. -/
theorem omega_staircase_shift_collapse (k : Nat) :
    GroupEq (.mul (.pow (.invGen 2) k) (.invGen 0))
            (.mul (.invGen 0) (.pow (.invGen 1) k)) :=
  thompson_shift_inv_pow (by decide : 0 < 1) k

/-- Exponentially-unfolding recursive `Omega` self-application word:
    `omegaWord 0 = id`,
    `omegaWord (k + 1) = Lift(1, (omegaWord k)⁻¹) * x_0⁻¹ * omegaWord k`.
    Naively unfolding `omegaWord k` has length `2^k - 1`, yet it collapses in Thompson-$F$
    to `x_1^{k-1} * x_0^{-k}`! -/
def omegaWord : Nat → Term
  | 0 => .id
  | k + 1 => .mul (.mul (.lift 1 (.inv (omegaWord k))) (.invGen 0)) (omegaWord k)

/-- Exponential unfolded word length of `omegaWord k`: `(evalWord (omegaWord k)).length = 2^k - 1`. -/
theorem omegaWord_unfolded_length (k : Nat) :
    (evalWord (omegaWord k)).length = 2 ^ k - 1 := by
  have hinv : ∀ w : List Letter, (invertWord w).length = w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons l ls ih => simp [invertWord, ih]
  have hlift : ∀ d (w : List Letter), (liftWord d w).length = w.length := by
    intro d w; simp [liftWord]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    simp only [omegaWord, evalWord, List.length_append, List.length_singleton, hlift, hinv, ih]
    rw [Nat.pow_succ]
    omega

/-- Exact collapse of a staircase term `w = x_1^m * x_0^{-(m+1)}` under the Omega operator:
    `Lift(1, w⁻¹) * x_0⁻¹ * w = x_1^{m+1} * x_0^{-(m+2)}`. -/
theorem omega_staircase_step_collapse (m : Nat) :
    let w := Term.mul (.pow (.gen 1) m) (.pow (.invGen 0) (m + 1))
    GroupEq (.mul (.mul (.lift 1 (.inv w)) (.invGen 0)) w)
            (.mul (.pow (.gen 1) (m + 1)) (.pow (.invGen 0) (m + 2))) := by
  intro w p
  -- Evaluate `Lift(1, w⁻¹)` via free-monoid word equivalence to `x_1^{m+1} * x_2^{-m}`
  have hLiftW : WordEq (.lift 1 (.inv w))
      (.mul (.pow (.gen 1) (m + 1)) (.pow (.invGen 2) m)) := by
    unfold WordEq
    simp only [w, evalWord, invertWord_append, invertWord_repeatWord, liftWord_append,
      liftWord_repeatWord]
    rfl
  have hLiftAct : act (.lift 1 (.inv w)) p =
      act (.mul (.pow (.gen 1) (m + 1)) (.pow (.invGen 2) m)) p :=
    wordEq_to_groupEq hLiftW p
  -- Cancel `x_1^{-m} * x_1^m = id`
  have hCancel : ∀ q, act (.mul (.pow (.invGen 1) m) (.pow (.gen 1) m)) q = q := by
    intro q
    have hW : WordEq (.pow (.invGen 1) m) (.inv (.pow (.gen 1) m)) :=
      wordEq_sym (wordEq_inv_pow (.gen 1) m)
    have h1 := wordEq_to_groupEq (wordEq_mul hW (wordEq_refl (.pow (.gen 1) m))) q
    rw [h1]
    exact act_inv_left (.pow (.gen 1) m) q
  -- Combine `x_0^{-1} * x_0^{-(m+1)} = x_0^{-(m+2)}`
  have hPow0 : ∀ q, act (.mul (.invGen 0) (.pow (.invGen 0) (m + 1))) q =
      act (.pow (.invGen 0) (m + 2)) q := by
    intro q
    exact wordEq_to_groupEq (wordEq_sym (wordEq_pow_succ (.invGen 0) (m + 1))) q
  calc act (.mul (.mul (.lift 1 (.inv w)) (.invGen 0)) w) p
      = act w (act (.invGen 0) (act (.lift 1 (.inv w)) p)) := rfl
    _ = act w (act (.invGen 0) (act (.mul (.pow (.gen 1) (m + 1)) (.pow (.invGen 2) m)) p)) := by
        rw [hLiftAct]
    _ = act w (act (.mul (.pow (.invGen 2) m) (.invGen 0)) (act (.pow (.gen 1) (m + 1)) p)) := rfl
    _ = act w (act (.mul (.invGen 0) (.pow (.invGen 1) m)) (act (.pow (.gen 1) (m + 1)) p)) := by
        rw [omega_staircase_shift_collapse m]
    _ = act (.pow (.invGen 0) (m + 1))
          (act (.mul (.pow (.invGen 1) m) (.pow (.gen 1) m))
            (act (.invGen 0) (act (.pow (.gen 1) (m + 1)) p))) := rfl
    _ = act (.pow (.invGen 0) (m + 1))
          (act (.invGen 0) (act (.pow (.gen 1) (m + 1)) p)) := by
        rw [hCancel]
    _ = act (.mul (.invGen 0) (.pow (.invGen 0) (m + 1))) (act (.pow (.gen 1) (m + 1)) p) := rfl
    _ = act (.pow (.invGen 0) (m + 2)) (act (.pow (.gen 1) (m + 1)) p) := by
        rw [hPow0]
    _ = act (.mul (.pow (.gen 1) (m + 1)) (.pow (.invGen 0) (m + 2))) p := rfl

/-- **`OMEGA_STAIRCASE_COLLAPSE` (Full Inductive Collapse Theorem):**
    For EVERY `k : Nat`, the $2^{k+1}-1$-letter recursive `omegaWord (k + 1)` collapses in
    Thompson-$F$ to `x_1^k * x_0^{-(k+1)}`! -/
theorem omegaWord_collapse (k : Nat) :
    GroupEq (omegaWord (k + 1)) (.mul (.pow (.gen 1) k) (.pow (.invGen 0) (k + 1))) := by
  induction k with
  | zero =>
    intro p
    simp only [omegaWord, act, actDir, iterFn]
    split
    · rfl
    · congr 1
      exact CanonPoint.ext (by simp; omega) rfl
  | succ k ih =>
    -- Use `ih` to replace `omegaWord (k + 1)` with `w = x_1^k * x_0^{-(k+1)}` inside `omegaWord (k + 2)`
    let w := Term.mul (.pow (.gen 1) k) (.pow (.invGen 0) (k + 1))
    have hInvEq : GroupEq (.inv (omegaWord (k + 1))) (.inv w) := by
      intro q
      have h1 : act (omegaWord (k + 1)) (act (.inv (omegaWord (k + 1))) q) =
          act w (act (.inv w) q) := by
        rw [act_inv_left, act_inv_left]
      rw [ih (act (.inv (omegaWord (k + 1))) q)] at h1
      have h2 := congrArg (act (.inv w)) h1
      rw [act_inv_right, act_inv_right] at h2
      exact h2
    have hLiftEq : GroupEq (.lift 1 (.inv (omegaWord (k + 1)))) (.lift 1 (.inv w)) := by
      intro q
      simp only [act, actDir]
      split
      · rfl
      · have hq := hInvEq ⟨q.slot - 1, q.stk, q.canon⟩
        simp only [act, actDir] at hq
        exact congrArg (fun p : CanonPoint => (⟨p.slot + 1, p.stk, p.canon⟩ : CanonPoint)) hq
    have hRepl : GroupEq (omegaWord (k + 2)) (.mul (.mul (.lift 1 (.inv w)) (.invGen 0)) w) :=
      groupEq_mul (groupEq_mul hLiftEq (groupEq_refl (.invGen 0))) ih
    exact groupEq_trans hRepl (omega_staircase_step_collapse k)

/-- Direct corollary for pure `w_k = x_0^{-k}`:
    `Lift(1, (x_0^{-k})⁻¹) * x_0⁻¹ * x_0^{-k} = x_1^k * x_0^{-(k+1)}`. -/
theorem omega_lift_collapse_pure_x0 (k : Nat) :
    let w := Term.pow (.invGen 0) k
    GroupEq (.mul (.mul (.lift 1 (.inv w)) (.invGen 0)) w)
            (.mul (.pow (.gen 1) k) (.pow (.invGen 0) (k + 1))) := by
  intro w
  apply wordEq_to_groupEq
  unfold WordEq
  simp only [w, evalWord, invertWord_repeatWord, liftWord_repeatWord]
  have h1 : liftWord 1 (invertWord [.neg 0]) = [.pos 1] := rfl
  rw [h1]
  simp [repeatWord, List.append_assoc]

/-! ### 4.4 `LOCAL_TRANSPORT_POW` & Interval Invariance Rules -/

theorem intervalEq_refl (x : Term) (I : DyadicInterval) : IntervalEq x x I := fun _ _ => rfl
theorem intervalEq_sym {x y : Term} {I : DyadicInterval} (h : IntervalEq x y I) :
    IntervalEq y x I := fun p hp => (h p hp).symm
theorem intervalEq_trans {x y z : Term} {I : DyadicInterval}
    (h1 : IntervalEq x y I) (h2 : IntervalEq y z I) : IntervalEq x z I :=
  fun p hp => (h1 p hp).trans (h2 p hp)

theorem mapsInto_all (r : Term) : MapsInto r .all := fun _ _ => rfl
theorem mapsInto_id (I : DyadicInterval) : MapsInto .id I := fun _ hp => hp

theorem mapsInto_mul {a b : Term} {I : DyadicInterval}
    (ha : MapsInto a I) (hb : MapsInto b I) : MapsInto (.mul a b) I :=
  fun p hp => hb (act a p) (ha p hp)

theorem mapsInto_pow {a : Term} {I : DyadicInterval}
    (ha : MapsInto a I) (m : Nat) : MapsInto (.pow a m) I := by
  intro p hp
  simp only [act_pow]
  induction m generalizing p with
  | zero => exact hp
  | succ m ih => exact ih (act a p) (ha p hp)

/-- Every generator `x_j` never decreases `p.slot`, so `MapsInto (x_j) (slotGe d)` holds unconditionally. -/
theorem mapsInto_gen_slotGe (j d : Nat) : MapsInto (.gen j) (.slotGe d) := by
  intro p hp
  rcases p with ⟨s, stk, hcan⟩
  simp only [inInterval, decide_eq_true_eq] at hp ⊢
  by_cases hlt : s < j
  · rw [act_gen, evalStepFwd_lt hlt]; exact hp
  · by_cases heq : s = j
    · subst s
      cases stk with
      | nil => rw [act_gen, evalStepFwd_eq_nil]; simp; omega
      | cons b rest =>
        cases b
        · rw [act_gen, evalStepFwd_eq_false]; exact hp
        · rw [act_gen, evalStepFwd_eq_true]; simp; omega
    · rw [act_gen, evalStepFwd_gt (by omega : j < s)]; simp; omega

/-- If `s < j`, then `x_j` fixes every point in `slotEq s`. -/
theorem intervalEq_gen_id_slotEq {s j : Nat} (hlt : s < j) :
    IntervalEq (.gen j) .id (.slotEq s) := by
  intro p hp
  rcases p with ⟨ps, stk, hcan⟩
  simp only [inInterval, decide_eq_true_eq] at hp
  subst hp
  exact evalStepFwd_lt hlt stk hcan

theorem mapsInto_gen_slotEq_lt {s j : Nat} (hlt : s < j) :
    MapsInto (.gen j) (.slotEq s) := by
  intro p hp
  rw [intervalEq_gen_id_slotEq hlt p hp]
  exact hp

/-- If `s ≤ j`, then `x_j⁻¹` maps `slotEq s` into `slotEq s`. -/
theorem mapsInto_invGen_slotEq {s j : Nat} (hle : s ≤ j) :
    MapsInto (.invGen j) (.slotEq s) := by
  intro p hp
  rcases p with ⟨ps, stk, hcan⟩
  simp only [inInterval, decide_eq_true_eq] at hp ⊢
  subst hp
  by_cases hlt : ps < j
  · rw [act_invGen, evalStepBwd_lt hlt]
  · have heq : ps = j := by omega
    subst heq
    rw [act_invGen, evalStepBwd_eq]

/-- `Lift(d, a)` always maps `slotGe d` into `slotGe d` for EVERY `a` and `d`. -/
theorem mapsInto_lift_slotGe (d : Nat) (a : Term) : MapsInto (.lift d a) (.slotGe d) := by
  intro p hp
  simp only [inInterval, decide_eq_true_eq] at hp ⊢
  have hnot : ¬ p.slot < d := by omega
  simp only [act, actDir, hnot, ↓reduceIte]
  omega

/-- If `s < j` and `MapsInto R (slotEq s)`, then `x_j * R =_{slotEq s} R * x_j`
    (strictly local transport without global commutativity!). -/
theorem localTransport_gen_slotEq {s j : Nat} {R : Term}
    (hlt : s < j) (hR : MapsInto R (.slotEq s)) :
    LocalTransport (.gen j) R (.gen j) (.slotEq s) := by
  intro p hp
  have h1 := intervalEq_gen_id_slotEq hlt p hp
  have h2 := intervalEq_gen_id_slotEq hlt (act R p) (hR p hp)
  simp only [act_mul, h1, h2, act_id]

/-- **`LOCAL_TRANSPORT_POW`:** If `X` maps `I` into `I` and `X * R =_I R * Y`,
    then `X^m * R =_I R * Y^m` for ALL `m : Nat` (without global commutativity!). -/
theorem local_transport_pow {X R Y : Term} {I : DyadicInterval}
    (hX : MapsInto X I) (hBase : LocalTransport X R Y I) (m : Nat) :
    LocalTransport (.pow X m) R (.pow Y m) I := by
  induction m with
  | zero =>
    intro p _; rfl
  | succ m ih =>
    intro p hp
    have hXp : inInterval I (act X p) = true := hX p hp
    calc act (.mul (.pow X (m + 1)) R) p
        = act (.mul (.pow X m) R) (act X p) := rfl
      _ = act (.mul R (.pow Y m)) (act X p) := ih (act X p) hXp
      _ = act (.pow Y m) (act (.mul X R) p) := rfl
      _ = act (.pow Y m) (act (.mul R Y) p) := by rw [hBase p hp]
      _ = act (.mul R (.pow Y (m + 1))) p := rfl

/-- **`LOCAL_COMMUTE_RIGHT_POW`:** If `R` maps `I` into `I` and `X * R =_I R * X`,
    then `X * R^m =_I R^m * X` for ALL `m : Nat`. -/
theorem local_commute_right_pow {X R : Term} {I : DyadicInterval}
    (hR : MapsInto R I) (hBase : LocalTransport X R X I) (m : Nat) :
    LocalTransport X (.pow R m) X I := by
  induction m with
  | zero =>
    intro p _; rfl
  | succ m ih =>
    intro p hp
    have hRp : inInterval I (act R p) = true := hR p hp
    calc act (.mul X (.pow R (m + 1))) p
        = act (.pow R m) (act (.mul X R) p) := rfl
      _ = act (.pow R m) (act (.mul R X) p) := by rw [hBase p hp]
      _ = act (.mul X (.pow R m)) (act R p) := rfl
      _ = act (.mul (.pow R m) X) (act R p) := ih (act R p) hRp
      _ = act (.mul (.pow R (m + 1)) X) p := rfl

/-! ### 4.5 Strict Hierarchy Non-Reversibility Counterexamples -/

/-- Counterexample 1: `GroupEq ⇏ WordEq` (`x_1 * x_0 = x_0 * x_2` in $F$, not in free monoid). -/
theorem groupEq_not_wordEq :
    GroupEq (.mul (.gen 1) (.gen 0)) (.mul (.gen 0) (.gen 2)) ∧
    ¬ WordEq (.mul (.gen 1) (.gen 0)) (.mul (.gen 0) (.gen 2)) := by
  refine ⟨thompson_shift (by decide : 0 < 1), ?_⟩
  intro h
  have h1 : evalWord (.mul (.gen 1) (.gen 0)) = evalWord (.mul (.gen 0) (.gen 2)) := h
  simp [evalWord] at h1

/-- Counterexample 2: `IntervalEq ⇏ GroupEq` (`x_1 = id` on `slotEq 0`, fails at `⟨1, []⟩`). -/
theorem intervalEq_not_groupEq :
    IntervalEq (.gen 1) .id (.slotEq 0) ∧ ¬ GroupEq (.gen 1) .id := by
  refine ⟨intervalEq_gen_id_slotEq (by decide : 0 < 1), ?_⟩
  intro h
  have h1 := h (CanonPoint.ofSlot 1)
  simp [CanonPoint.ofSlot, act_gen, evalStepFwd_eq_nil] at h1

/-- Counterexample 3: `PointEq ⇏ IntervalEq` (`x_2 = id` at `⟨1, []⟩`, fails on `slotGe 1` at `⟨2, []⟩`). -/
theorem pointEq_not_intervalEq :
    PointEq (.gen 2) .id (CanonPoint.ofSlot 1) ∧ ¬ IntervalEq (.gen 2) .id (.slotGe 1) := by
  refine ⟨rfl, ?_⟩
  intro h
  have h1 := h (CanonPoint.ofSlot 2) (by decide)
  simp [CanonPoint.ofSlot, act_gen, evalStepFwd_eq_nil] at h1

/-- Counterexample 4: `PointEq ⇏ GroupEq` (`x_1 = id` at `⟨0, []⟩`, fails globally at `⟨1, []⟩`). -/
theorem pointEq_not_groupEq :
    PointEq (.gen 1) .id (CanonPoint.ofSlot 0) ∧ ¬ GroupEq (.gen 1) .id :=
  ⟨rfl, intervalEq_not_groupEq.2⟩

/-- Counterexample 5: `LocalTransport ⇏ Transport3` (strictly local `LOCAL_TRANSPORT_POW`
    without global commutativity: `x_1^m * x_0⁻¹ =_{slotEq 0} x_0⁻¹ * x_1^m`, yet globally
    `x_1 * x_0⁻¹ ≠ x_0⁻¹ * x_1` at `⟨1, []⟩`!). -/
theorem localTransport_pow_without_global_comm :
    (∀ m : Nat, LocalTransport (.pow (.gen 1) m) (.invGen 0) (.pow (.gen 1) m) (.slotEq 0)) ∧
    ¬ Transport3 (.gen 1) (.invGen 0) (.gen 1) := by
  refine ⟨fun m => local_transport_pow
      (mapsInto_gen_slotEq_lt (by decide : 0 < 1))
      (localTransport_gen_slotEq (by decide : 0 < 1) (mapsInto_invGen_slotEq (by decide : 0 ≤ 0)))
      m, ?_⟩
  intro h
  have h1 := h (CanonPoint.ofSlot 1)
  have hL : act (.mul (.gen 1) (.invGen 0)) (CanonPoint.ofSlot 1) = CanonPoint.ofSlot 1 := by decide
  have hR : act (.mul (.invGen 0) (.gen 1)) (CanonPoint.ofSlot 1) = CanonPoint.ofSlot 0 := by decide
  rw [hL, hR] at h1
  simp [CanonPoint.ofSlot] at h1

/-! ============================================================================
    PART 5 — Executable Deterministic `CertDAG` Checker, Soundness & Linear Cost
    ============================================================================ -/

/-- Index into the shared expression DAG pool (`Array ExprNode`). -/
abbrev ExprId := Nat

/-- Index into the verified proof-step DAG (`Array CertStep`). -/
abbrev StepId := Nat

/-- Hash-consed / DAG-shared expression node (arbitrary sharing, $O(1)$ ID equality). -/
inductive ExprNode where
  | id
  | gen (idx : Nat)
  | invGen (idx : Nat)
  | mul (a b : ExprId)
  | inv (a : ExprId)
  | pow (a : ExprId) (m : Nat)
  | lift (d : Nat) (a : ExprId)
  deriving Repr, DecidableEq

/-- Typed certificate judgment referencing shared `ExprId`s. -/
inductive Judgment where
  | wordEq (x y : ExprId)
  | groupEq (x y : ExprId)
  | pointEq (x y : ExprId) (p : CanonPoint)
  | intervalEq (x y : ExprId) (I : DyadicInterval)
  | transport (l x y r : ExprId)
  | transport3 (x r y : ExprId)
  | localTransport (x r y : ExprId) (I : DyadicInterval)
  | mapsInto (r : ExprId) (I : DyadicInterval)
  deriving Repr, DecidableEq

/-- Deterministic $O(1)$-checkable inference rules for `CertDAG`. -/
inductive CertRule where
  -- Free-monoid (`WordEq`) rules
  | wordRefl
  | wordSym (s : StepId)
  | wordTrans (s1 s2 : StepId)
  | wordMul (s1 s2 : StepId)
  | wordPow (s : StepId)
  | wordInv (s : StepId)
  | wordLift (s : StepId)
  | wordAssoc
  | wordIdLeft
  | wordIdRight
  | wordPowZero
  | wordPowOne
  | wordPowSucc
  | wordPowSuccRight
  | wordPowAdd
  | wordPowTwo
  | wordConjugatePow
  | wordInvId
  | wordInvGen
  | wordInvInvGen
  | wordInvMul
  | wordInvPow
  | wordLiftId
  | wordLiftGen
  | wordLiftInvGen
  | wordLiftMul
  | wordLiftInv
  | wordLiftPow
  -- Group (`GroupEq`) & Thompson-$F$ rules
  | wordToGroup (s : StepId)
  | groupRefl
  | groupSym (s : StepId)
  | groupTrans (s1 s2 : StepId)
  | groupMul (s1 s2 : StepId)
  | groupPow (s : StepId)
  | groupInvLeft
  | groupInvRight
  | thompsonShift
  | thompsonShiftPow
  | thompsonShiftInv
  | thompsonShiftInvPow
  | conjugatePow
  -- Transport (`Transport` & `Transport3`) rules
  | transportOfGroupEq (s : StepId)
  | transportToGroupEq (s : StepId)
  | transportCompose (s1 s2 : StepId)
  | transport3OfGroupEq (s : StepId)
  | transport3ToGroupEq (s : StepId)
  | transport3ToTransport (s : StepId)
  | transport3Mul (s1 s2 : StepId)
  | transport3Pow (s : StepId)
  | transport3Refl
  | transport3Congr (s sX sR sY : StepId)
  -- Interval, `MapsInto`, `LocalTransport`, and `PointEq` rules
  | groupToInterval (s : StepId)
  | intervalToPoint (s : StepId)
  | groupToPoint (s : StepId)
  | intervalRefl
  | intervalSym (s : StepId)
  | intervalTrans (s1 s2 : StepId)
  | transport3ToLocal (s : StepId)
  | localTransportOfInterval (s : StepId)
  | localTransportPow (sMaps sBase : StepId)
  | localCommuteRightPow (sMaps sBase : StepId)
  | localGenSlotEq
  | localTransportGenSlotEq (sMapsR : StepId)
  | mapsIntoAll
  | mapsIntoId
  | mapsIntoMul (s1 s2 : StepId)
  | mapsIntoPow (s : StepId)
  | mapsIntoGenSlotGe
  | mapsIntoGenSlotEqLt
  | mapsIntoInvGenSlotEq
  | mapsIntoLiftSlotGe
  deriving Repr, DecidableEq

/-- A single indexed step in a `CertDAG`. -/
structure CertStep where
  judgment : Judgment
  rule : CertRule
  deriving Repr, DecidableEq

/-- Complete deterministic certificate DAG: shared expression pool + indexed proof steps. -/
structure CertDAG where
  pool : Array ExprNode
  steps : Array CertStep
  deriving Repr, DecidableEq

/-- Total certificate DAG size (`pool.size + steps.size`). -/
def CertDAG.length (dag : CertDAG) : Nat :=
  dag.pool.size + dag.steps.size

/-! ### 5.1 Well-Formedness & Semantic Resolution of Shared Expression Pool -/

/-- Acyclicity check for node at index `i`: every child `ExprId` is strictly `< i`. -/
def checkNodeWf (i : Nat) : ExprNode → Bool
  | .id => true
  | .gen _ => true
  | .invGen _ => true
  | .mul a b => decide (a < i) && decide (b < i)
  | .inv a => decide (a < i)
  | .pow a _ => decide (a < i)
  | .lift _ a => decide (a < i)

/-- Prefix well-formedness check on `pool[0..n)`. -/
def checkPoolRange (pool : Array ExprNode) : Nat → Bool
  | 0 => true
  | n + 1 =>
    checkPoolRange pool n &&
    match pool[n]? with
    | some node => checkNodeWf n node
    | none => false

/-- Executable $O(\text{pool.size})$ well-formedness check for `pool`. -/
def checkPoolWf (pool : Array ExprNode) : Bool :=
  checkPoolRange pool pool.size

/-- Fuel-bounded semantic resolution of an `ExprId` into `Term` (for soundness proofs only). -/
def resolveExprFuel (pool : Array ExprNode) : Nat → ExprId → Term
  | 0, _ => .id
  | fuel + 1, id =>
    match pool[id]? with
    | none => .id
    | some .id => .id
    | some (.gen k) => .gen k
    | some (.invGen k) => .invGen k
    | some (.mul a b) => .mul (resolveExprFuel pool fuel a) (resolveExprFuel pool fuel b)
    | some (.inv a) => .inv (resolveExprFuel pool fuel a)
    | some (.pow a m) => .pow (resolveExprFuel pool fuel a) m
    | some (.lift d a) => .lift d (resolveExprFuel pool fuel a)

/-- Canonical semantic resolution of `id` in a well-formed `pool`. -/
def resolveExpr (pool : Array ExprNode) (id : ExprId) : Term :=
  resolveExprFuel pool (id + 1) id

theorem checkPoolRange_elem {pool : Array ExprNode} {n i : Nat}
    (hwf : checkPoolRange pool n = true) (hi : i < n) :
    ∃ node, pool[i]? = some node ∧ checkNodeWf i node = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkPoolRange, Bool.and_eq_true] at hwf
    by_cases heq : i = n
    · subst heq
      cases hget : pool[i]? with
      | none => rw [hget] at hwf; simp at hwf
      | some node => rw [hget] at hwf; exact ⟨node, rfl, hwf.2⟩
    · exact ih hwf.1 (by omega)

theorem resolveExprFuel_eq_of_ge {pool : Array ExprNode} (hwf : checkPoolWf pool = true) :
    ∀ (id : Nat) (fuel : Nat), id < pool.size → id + 1 ≤ fuel →
      resolveExprFuel pool fuel id = resolveExpr pool id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
    intro fuel hid hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      unfold resolveExpr
      rcases checkPoolRange_elem hwf hid with ⟨node, hget, hnode⟩
      simp only [resolveExprFuel, hget]
      cases node with
      | id => rfl
      | gen k => rfl
      | invGen k => rfl
      | mul a b =>
        dsimp only
        simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq] at hnode
        rcases hnode with ⟨ha, hb⟩
        have hle : id ≤ f := Nat.le_of_succ_le_succ hfuel
        rw [ih a ha f (Nat.lt_trans ha hid) (Nat.le_trans ha hle),
            ih b hb f (Nat.lt_trans hb hid) (Nat.le_trans hb hle),
            ih a ha id (Nat.lt_trans ha hid) ha,
            ih b hb id (Nat.lt_trans hb hid) hb]
      | inv a =>
        dsimp only
        simp only [checkNodeWf, decide_eq_true_eq] at hnode
        have hle : id ≤ f := Nat.le_of_succ_le_succ hfuel
        rw [ih a hnode f (Nat.lt_trans hnode hid) (Nat.le_trans hnode hle),
            ih a hnode id (Nat.lt_trans hnode hid) hnode]
      | pow a m =>
        dsimp only
        simp only [checkNodeWf, decide_eq_true_eq] at hnode
        have hle : id ≤ f := Nat.le_of_succ_le_succ hfuel
        rw [ih a hnode f (Nat.lt_trans hnode hid) (Nat.le_trans hnode hle),
            ih a hnode id (Nat.lt_trans hnode hid) hnode]
      | lift d a =>
        dsimp only
        simp only [checkNodeWf, decide_eq_true_eq] at hnode
        have hle : id ≤ f := Nat.le_of_succ_le_succ hfuel
        rw [ih a hnode f (Nat.lt_trans hnode hid) (Nat.le_trans hnode hle),
            ih a hnode id (Nat.lt_trans hnode hid) hnode]

theorem resolveExpr_eq_id {pool : Array ExprNode} {id : ExprId}
    (h : pool[id]? = some .id) : resolveExpr pool id = .id := by
  simp [resolveExpr, resolveExprFuel, h]

theorem resolveExpr_eq_gen {pool : Array ExprNode} {id k : Nat}
    (h : pool[id]? = some (.gen k)) : resolveExpr pool id = .gen k := by
  simp [resolveExpr, resolveExprFuel, h]

theorem resolveExpr_eq_invGen {pool : Array ExprNode} {id k : Nat}
    (h : pool[id]? = some (.invGen k)) : resolveExpr pool id = .invGen k := by
  simp [resolveExpr, resolveExprFuel, h]

private theorem lt_size_of_getElem?_some {α : Type} {arr : Array α} {i : Nat} {a : α}
    (h : arr[i]? = some a) : i < arr.size :=
  Nat.lt_of_not_ge fun hge => by
    have hnone : arr[i]? = none := Array.getElem?_eq_none hge
    rw [hnone] at h; cases h

theorem resolveExpr_eq_mul {pool : Array ExprNode} (hwf : checkPoolWf pool = true)
    {id a b : ExprId} (h : pool[id]? = some (.mul a b)) :
    resolveExpr pool id = .mul (resolveExpr pool a) (resolveExpr pool b) := by
  have hid : id < pool.size := lt_size_of_getElem?_some h
  rcases checkPoolRange_elem hwf hid with ⟨node, hget, hnode⟩
  rw [h] at hget; injection hget with hnodeEq; subst hnodeEq
  simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq] at hnode
  rcases hnode with ⟨ha, hb⟩
  conv => lhs; unfold resolveExpr; simp only [resolveExprFuel, h]
  rw [resolveExprFuel_eq_of_ge hwf a id (Nat.lt_trans ha hid) ha,
      resolveExprFuel_eq_of_ge hwf b id (Nat.lt_trans hb hid) hb]

theorem resolveExpr_eq_inv {pool : Array ExprNode} (hwf : checkPoolWf pool = true)
    {id a : ExprId} (h : pool[id]? = some (.inv a)) :
    resolveExpr pool id = .inv (resolveExpr pool a) := by
  have hid : id < pool.size := lt_size_of_getElem?_some h
  rcases checkPoolRange_elem hwf hid with ⟨node, hget, hnode⟩
  rw [h] at hget; injection hget with hnodeEq; subst hnodeEq
  simp only [checkNodeWf, decide_eq_true_eq] at hnode
  conv => lhs; unfold resolveExpr; simp only [resolveExprFuel, h]
  rw [resolveExprFuel_eq_of_ge hwf a id (Nat.lt_trans hnode hid) hnode]

theorem resolveExpr_eq_pow {pool : Array ExprNode} (hwf : checkPoolWf pool = true)
    {id a m : Nat} (h : pool[id]? = some (.pow a m)) :
    resolveExpr pool id = .pow (resolveExpr pool a) m := by
  have hid : id < pool.size := lt_size_of_getElem?_some h
  rcases checkPoolRange_elem hwf hid with ⟨node, hget, hnode⟩
  rw [h] at hget; injection hget with hnodeEq; subst hnodeEq
  simp only [checkNodeWf, decide_eq_true_eq] at hnode
  conv => lhs; unfold resolveExpr; simp only [resolveExprFuel, h]
  rw [resolveExprFuel_eq_of_ge hwf a id (Nat.lt_trans hnode hid) hnode]

theorem resolveExpr_eq_lift {pool : Array ExprNode} (hwf : checkPoolWf pool = true)
    {id d a : Nat} (h : pool[id]? = some (.lift d a)) :
    resolveExpr pool id = .lift d (resolveExpr pool a) := by
  have hid : id < pool.size := lt_size_of_getElem?_some h
  rcases checkPoolRange_elem hwf hid with ⟨node, hget, hnode⟩
  rw [h] at hget; injection hget with hnodeEq; subst hnodeEq
  simp only [checkNodeWf, decide_eq_true_eq] at hnode
  conv => lhs; unfold resolveExpr; simp only [resolveExprFuel, h]
  rw [resolveExprFuel_eq_of_ge hwf a id (Nat.lt_trans hnode hid) hnode]

/-- Semantic meaning of a `Judgment` relative to `pool`. -/
def holdsJudgment (pool : Array ExprNode) : Judgment → Prop
  | .wordEq x y => WordEq (resolveExpr pool x) (resolveExpr pool y)
  | .groupEq x y => GroupEq (resolveExpr pool x) (resolveExpr pool y)
  | .pointEq x y p => PointEq (resolveExpr pool x) (resolveExpr pool y) p
  | .intervalEq x y I => IntervalEq (resolveExpr pool x) (resolveExpr pool y) I
  | .transport l x y r =>
      Transport (resolveExpr pool l) (resolveExpr pool x) (resolveExpr pool y) (resolveExpr pool r)
  | .transport3 x r y =>
      Transport3 (resolveExpr pool x) (resolveExpr pool r) (resolveExpr pool y)
  | .localTransport x r y I =>
      LocalTransport (resolveExpr pool x) (resolveExpr pool r) (resolveExpr pool y) I
  | .mapsInto r I => MapsInto (resolveExpr pool r) I

/-! ### 5.2 Executable $O(1)$-Per-Step `checkStep` & `checkCertDAG` -/

/-- Helper: look up a prior verified step's judgment, enforcing DAG acyclicity `s < idx`. -/
def getPrior (steps : Array CertStep) (idx s : Nat) : Option Judgment :=
  if s < idx then
    match steps[s]? with
    | some st => some st.judgment
    | none => none
  else none

/-- Helper: check that an `ExprId` is in-bounds in `pool`. -/
def validExpr (pool : Array ExprNode) (id : ExprId) : Bool :=
  decide (id < pool.size)

/-- Helper: check `pool[id]? = some node`. -/
def isNode (pool : Array ExprNode) (id : ExprId) (expected : ExprNode) : Bool :=
  match pool[id]? with
  | some n => decide (n = expected)
  | none => false

/-- Deterministic $O(1)$ verifier for a single proof step at index `idx`. -/
def checkStep (pool : Array ExprNode) (steps : Array CertStep) (idx : Nat) (st : CertStep) : Bool :=
  match st.rule with
  -- Free-monoid (`WordEq`) rules
  | .wordRefl =>
    match st.judgment with
    | .wordEq x y => validExpr pool x && decide (x = y)
    | _ => false
  | .wordSym s =>
    match st.judgment, getPrior steps idx s with
    | .wordEq x y, some (.wordEq x' y') => decide (x = y') && decide (y = x')
    | _, _ => false
  | .wordTrans s1 s2 =>
    match st.judgment, getPrior steps idx s1, getPrior steps idx s2 with
    | .wordEq x z, some (.wordEq x1 y1), some (.wordEq y2 z2) =>
      decide (x = x1) && decide (y1 = y2) && decide (z = z2)
    | _, _, _ => false
  | .wordMul s1 s2 =>
    match st.judgment with
    | .wordEq x y =>
      match getPrior steps idx s1, getPrior steps idx s2, pool[x]?, pool[y]? with
      | some (.wordEq x1 y1), some (.wordEq x2 y2), some (.mul a1 a2), some (.mul b1 b2) =>
        decide (a1 = x1) && decide (a2 = x2) && decide (b1 = y1) && decide (b2 = y2)
      | _, _, _, _ => false
    | _ => false
  | .wordPow s =>
    match st.judgment with
    | .wordEq x y =>
      match getPrior steps idx s, pool[x]?, pool[y]? with
      | some (.wordEq x1 y1), some (.pow a m1), some (.pow b m2) =>
        decide (a = x1) && decide (b = y1) && decide (m1 = m2)
      | _, _, _ => false
    | _ => false
  | .wordInv s =>
    match st.judgment with
    | .wordEq x y =>
      match getPrior steps idx s, pool[x]?, pool[y]? with
      | some (.wordEq x1 y1), some (.inv a), some (.inv b) =>
        decide (a = x1) && decide (b = y1)
      | _, _, _ => false
    | _ => false
  | .wordLift s =>
    match st.judgment with
    | .wordEq x y =>
      match getPrior steps idx s, pool[x]?, pool[y]? with
      | some (.wordEq x1 y1), some (.lift d1 a), some (.lift d2 b) =>
        decide (d1 = d2) && decide (a = x1) && decide (b = y1)
      | _, _, _ => false
    | _ => false
  | .wordAssoc =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul ab c), some (.mul a bc) =>
        match pool[ab]?, pool[bc]? with
        | some (.mul a' b), some (.mul b' c') =>
          decide (a = a') && decide (b = b') && decide (c = c')
        | _, _ => false
      | _, _ => false
    | _ => false
  | .wordIdLeft =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.mul e a) => isNode pool e .id && decide (a = y) && validExpr pool y
      | _ => false
    | _ => false
  | .wordIdRight =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.mul a e) => isNode pool e .id && decide (a = y) && validExpr pool y
      | _ => false
    | _ => false
  | .wordPowZero =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.pow _ 0) => isNode pool y .id
      | _ => false
    | _ => false
  | .wordPowOne =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.pow a 1) => decide (a = y) && validExpr pool y
      | _ => false
    | _ => false
  | .wordPowSucc =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.pow a (m + 1)), some (.mul a' am) =>
        decide (a = a') && isNode pool am (.pow a m)
      | _, _ => false
    | _ => false
  | .wordPowSuccRight =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.pow a (m + 1)), some (.mul am a') =>
        decide (a = a') && isNode pool am (.pow a m)
      | _, _ => false
    | _ => false
  | .wordPowAdd =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.pow a mn), some (.mul am an) =>
        match pool[am]?, pool[an]? with
        | some (.pow a1 m), some (.pow a2 n) =>
          decide (a = a1) && decide (a = a2) && decide (mn = m + n)
        | _, _ => false
      | _, _ => false
    | _ => false
  | .wordPowTwo =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.pow a 2), some (.mul a1 a2) => decide (a = a1) && decide (a = a2)
      | _, _ => false
    | _ => false
  | .wordConjugatePow =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul puv u1), some (.mul u2 pvu) =>
        match pool[puv]?, pool[pvu]? with
        | some (.pow uv m1), some (.pow vu m2) =>
          match pool[uv]?, pool[vu]? with
          | some (.mul u3 v1), some (.mul v2 u4) =>
            decide (u1 = u2) && decide (u1 = u3) && decide (u1 = u4) &&
            decide (v1 = v2) && decide (m1 = m2)
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | _ => false
  | .wordInvId =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.inv e) => isNode pool e .id && isNode pool y .id
      | _ => false
    | _ => false
  | .wordInvGen =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.inv g) =>
        match pool[g]? with
        | some (.gen i) => isNode pool y (.invGen i)
        | _ => false
      | _ => false
    | _ => false
  | .wordInvInvGen =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.inv g) =>
        match pool[g]? with
        | some (.invGen i) => isNode pool y (.gen i)
        | _ => false
      | _ => false
    | _ => false
  | .wordInvMul =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.inv ab), some (.mul ib ia) =>
        match pool[ab]? with
        | some (.mul a b) => isNode pool ib (.inv b) && isNode pool ia (.inv a)
        | _ => false
      | _, _ => false
    | _ => false
  | .wordInvPow =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.inv am), some (.pow ia m2) =>
        match pool[am]? with
        | some (.pow a m1) => decide (m1 = m2) && isNode pool ia (.inv a)
        | _ => false
      | _, _ => false
    | _ => false
  | .wordLiftId =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.lift _ e) => isNode pool e .id && isNode pool y .id
      | _ => false
    | _ => false
  | .wordLiftGen =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.lift d g) =>
        match pool[g]? with
        | some (.gen i) => isNode pool y (.gen (i + d))
        | _ => false
      | _ => false
    | _ => false
  | .wordLiftInvGen =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]? with
      | some (.lift d g) =>
        match pool[g]? with
        | some (.invGen i) => isNode pool y (.invGen (i + d))
        | _ => false
      | _ => false
    | _ => false
  | .wordLiftMul =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.lift d ab), some (.mul la lb) =>
        match pool[ab]? with
        | some (.mul a b) => isNode pool la (.lift d a) && isNode pool lb (.lift d b)
        | _ => false
      | _, _ => false
    | _ => false
  | .wordLiftInv =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.lift d ia), some (.inv la) =>
        match pool[ia]? with
        | some (.inv a) => isNode pool la (.lift d a)
        | _ => false
      | _, _ => false
    | _ => false
  | .wordLiftPow =>
    match st.judgment with
    | .wordEq x y =>
      match pool[x]?, pool[y]? with
      | some (.lift d am), some (.pow la m2) =>
        match pool[am]? with
        | some (.pow a m1) => decide (m1 = m2) && isNode pool la (.lift d a)
        | _ => false
      | _, _ => false
    | _ => false

  -- Group (`GroupEq`) & Thompson-$F$ rules
  | .wordToGroup s =>
    match st.judgment, getPrior steps idx s with
    | .groupEq x y, some (.wordEq x' y') => decide (x = x') && decide (y = y')
    | _, _ => false
  | .groupRefl =>
    match st.judgment with
    | .groupEq x y => validExpr pool x && decide (x = y)
    | _ => false
  | .groupSym s =>
    match st.judgment, getPrior steps idx s with
    | .groupEq x y, some (.groupEq x' y') => decide (x = y') && decide (y = x')
    | _, _ => false
  | .groupTrans s1 s2 =>
    match st.judgment, getPrior steps idx s1, getPrior steps idx s2 with
    | .groupEq x z, some (.groupEq x1 y1), some (.groupEq y2 z2) =>
      decide (x = x1) && decide (y1 = y2) && decide (z = z2)
    | _, _, _ => false
  | .groupMul s1 s2 =>
    match st.judgment with
    | .groupEq x y =>
      match getPrior steps idx s1, getPrior steps idx s2, pool[x]?, pool[y]? with
      | some (.groupEq x1 y1), some (.groupEq x2 y2), some (.mul a1 a2), some (.mul b1 b2) =>
        decide (a1 = x1) && decide (a2 = x2) && decide (b1 = y1) && decide (b2 = y2)
      | _, _, _, _ => false
    | _ => false
  | .groupPow s =>
    match st.judgment with
    | .groupEq x y =>
      match getPrior steps idx s, pool[x]?, pool[y]? with
      | some (.groupEq x1 y1), some (.pow a m1), some (.pow b m2) =>
        decide (a = x1) && decide (b = y1) && decide (m1 = m2)
      | _, _, _ => false
    | _ => false
  | .groupInvLeft =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]? with
      | some (.mul ia a) => isNode pool ia (.inv a) && isNode pool y .id
      | _ => false
    | _ => false
  | .groupInvRight =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]? with
      | some (.mul a ia) => isNode pool ia (.inv a) && isNode pool y .id
      | _ => false
    | _ => false
  | .thompsonShift =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul gj gi1), some (.mul gi2 gj1) =>
        match pool[gj]?, pool[gi1]?, pool[gi2]?, pool[gj1]? with
        | some (.gen j), some (.gen i1), some (.gen i2), some (.gen j1) =>
          decide (i1 = i2) && decide (i1 < j) && decide (j1 = j + 1)
        | _, _, _, _ => false
      | _, _ => false
    | _ => false
  | .thompsonShiftPow =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul pjm gi1), some (.mul gi2 pj1m) =>
        match pool[pjm]?, pool[gi1]?, pool[gi2]?, pool[pj1m]? with
        | some (.pow gj m1), some (.gen i1), some (.gen i2), some (.pow gj1 m2) =>
          match pool[gj]?, pool[gj1]? with
          | some (.gen j), some (.gen j1) =>
            decide (i1 = i2) && decide (i1 < j) && decide (j1 = j + 1) && decide (m1 = m2)
          | _, _ => false
        | _, _, _, _ => false
      | _, _ => false
    | _ => false
  | .thompsonShiftInv =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul gj1 gi1), some (.mul gi2 gj) =>
        match pool[gj1]?, pool[gi1]?, pool[gi2]?, pool[gj]? with
        | some (.invGen j1), some (.invGen i1), some (.invGen i2), some (.invGen j) =>
          decide (i1 = i2) && decide (i1 < j) && decide (j1 = j + 1)
        | _, _, _, _ => false
      | _, _ => false
    | _ => false
  | .thompsonShiftInvPow =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul pj1m gi1), some (.mul gi2 pjm) =>
        match pool[pj1m]?, pool[gi1]?, pool[gi2]?, pool[pjm]? with
        | some (.pow gj1 m1), some (.invGen i1), some (.invGen i2), some (.pow gj m2) =>
          match pool[gj1]?, pool[gj]? with
          | some (.invGen j1), some (.invGen j) =>
            decide (i1 = i2) && decide (i1 < j) && decide (j1 = j + 1) && decide (m1 = m2)
          | _, _ => false
        | _, _, _, _ => false
      | _, _ => false
    | _ => false
  | .conjugatePow =>
    match st.judgment with
    | .groupEq x y =>
      match pool[x]?, pool[y]? with
      | some (.mul puv u1), some (.mul u2 pvu) =>
        match pool[puv]?, pool[pvu]? with
        | some (.pow uv m1), some (.pow vu m2) =>
          match pool[uv]?, pool[vu]? with
          | some (.mul u3 v1), some (.mul v2 u4) =>
            decide (u1 = u2) && decide (u1 = u3) && decide (u1 = u4) &&
            decide (v1 = v2) && decide (m1 = m2)
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | _ => false

  -- Transport (`Transport` & `Transport3`) rules
  | .transportOfGroupEq s =>
    match st.judgment, getPrior steps idx s with
    | .transport l x y r, some (.groupEq lx yr) =>
      isNode pool lx (.mul l x) && isNode pool yr (.mul y r)
    | _, _ => false
  | .transportToGroupEq s =>
    match st.judgment, getPrior steps idx s with
    | .groupEq lx yr, some (.transport l x y r) =>
      isNode pool lx (.mul l x) && isNode pool yr (.mul y r)
    | _, _ => false
  | .transportCompose s1 s2 =>
    match st.judgment, getPrior steps idx s1, getPrior steps idx s2 with
    | .transport l x12 y12 r, some (.transport l1 x1 y1 m1), some (.transport m2 x2 y2 r2) =>
      decide (l = l1) && decide (m1 = m2) && decide (r = r2) &&
      isNode pool x12 (.mul x1 x2) && isNode pool y12 (.mul y1 y2)
    | _, _, _ => false
  | .transport3OfGroupEq s =>
    match st.judgment, getPrior steps idx s with
    | .transport3 x r y, some (.groupEq xr ry) =>
      isNode pool xr (.mul x r) && isNode pool ry (.mul r y)
    | _, _ => false
  | .transport3ToGroupEq s =>
    match st.judgment, getPrior steps idx s with
    | .groupEq xr ry, some (.transport3 x r y) =>
      isNode pool xr (.mul x r) && isNode pool ry (.mul r y)
    | _, _ => false
  | .transport3ToTransport s =>
    match st.judgment, getPrior steps idx s with
    | .transport l x y r, some (.transport3 x' r' y') =>
      decide (l = x') && decide (x = r') && decide (y = r') && decide (r = y')
    | _, _ => false
  | .transport3Mul s1 s2 =>
    match st.judgment, getPrior steps idx s1, getPrior steps idx s2 with
    | .transport3 ac r bd, some (.transport3 a r1 b), some (.transport3 c r2 d) =>
      decide (r = r1) && decide (r = r2) &&
      isNode pool ac (.mul a c) && isNode pool bd (.mul b d)
    | _, _, _ => false
  | .transport3Pow s =>
    match st.judgment with
    | .transport3 am r bm =>
      match getPrior steps idx s, pool[am]?, pool[bm]? with
      | some (.transport3 a r' b), some (.pow a' m1), some (.pow b' m2) =>
        decide (r = r') && decide (a = a') && decide (b = b') && decide (m1 = m2)
      | _, _, _ => false
    | _ => false
  | .transport3Refl =>
    match st.judgment with
    | .transport3 x r y => isNode pool x .id && isNode pool y .id && validExpr pool r
    | _ => false
  | .transport3Congr s sX sR sY =>
    match st.judgment, getPrior steps idx s, getPrior steps idx sX,
          getPrior steps idx sR, getPrior steps idx sY with
    | .transport3 x' r' y', some (.transport3 x r y), some (.groupEq x1 x2),
      some (.groupEq r1 r2), some (.groupEq y1 y2) =>
      decide (x = x1) && decide (x' = x2) &&
      decide (r = r1) && decide (r' = r2) &&
      decide (y = y1) && decide (y' = y2)
    | _, _, _, _, _ => false

  -- Interval, `MapsInto`, `LocalTransport`, and `PointEq` rules
  | .groupToInterval s =>
    match st.judgment, getPrior steps idx s with
    | .intervalEq x y _, some (.groupEq x' y') => decide (x = x') && decide (y = y')
    | _, _ => false
  | .intervalToPoint s =>
    match st.judgment, getPrior steps idx s with
    | .pointEq x y p, some (.intervalEq x' y' I) =>
      decide (x = x') && decide (y = y') && inInterval I p
    | _, _ => false
  | .groupToPoint s =>
    match st.judgment, getPrior steps idx s with
    | .pointEq x y _, some (.groupEq x' y') => decide (x = x') && decide (y = y')
    | _, _ => false
  | .intervalRefl =>
    match st.judgment with
    | .intervalEq x y _ => validExpr pool x && decide (x = y)
    | _ => false
  | .intervalSym s =>
    match st.judgment, getPrior steps idx s with
    | .intervalEq x y I, some (.intervalEq x' y' I') =>
      decide (x = y') && decide (y = x') && decide (I = I')
    | _, _ => false
  | .intervalTrans s1 s2 =>
    match st.judgment, getPrior steps idx s1, getPrior steps idx s2 with
    | .intervalEq x z I, some (.intervalEq x1 y1 I1), some (.intervalEq y2 z2 I2) =>
      decide (x = x1) && decide (y1 = y2) && decide (z = z2) &&
      decide (I = I1) && decide (I = I2)
    | _, _, _ => false
  | .transport3ToLocal s =>
    match st.judgment, getPrior steps idx s with
    | .localTransport x r y _, some (.transport3 x' r' y') =>
      decide (x = x') && decide (r = r') && decide (y = y')
    | _, _ => false
  | .localTransportOfInterval s =>
    match st.judgment, getPrior steps idx s with
    | .localTransport x r y I, some (.intervalEq xr ry I') =>
      decide (I = I') && isNode pool xr (.mul x r) && isNode pool ry (.mul r y)
    | _, _ => false
  | .localTransportPow sMaps sBase =>
    match st.judgment with
    | .localTransport xm r ym I =>
      match getPrior steps idx sMaps, getPrior steps idx sBase, pool[xm]?, pool[ym]? with
      | some (.mapsInto x1 I1), some (.localTransport x2 r2 y2 I2),
        some (.pow x3 m1), some (.pow y3 m2) =>
        decide (x1 = x2) && decide (x1 = x3) && decide (r = r2) &&
        decide (y2 = y3) && decide (I = I1) && decide (I = I2) && decide (m1 = m2)
      | _, _, _, _ => false
    | _ => false
  | .localCommuteRightPow sMaps sBase =>
    match st.judgment with
    | .localTransport x rm y I =>
      match getPrior steps idx sMaps, getPrior steps idx sBase, pool[rm]? with
      | some (.mapsInto r1 I1), some (.localTransport x2 r2 y2 I2), some (.pow r3 _) =>
        decide (x = x2) && decide (x = y) && decide (x2 = y2) &&
        decide (r1 = r2) && decide (r1 = r3) && decide (I = I1) && decide (I = I2)
      | _, _, _ => false
    | _ => false
  | .localGenSlotEq =>
    match st.judgment with
    | .intervalEq x y (.slotEq s) =>
      match pool[x]? with
      | some (.gen j) => decide (s < j) && isNode pool y .id
      | _ => false
    | _ => false
  | .localTransportGenSlotEq sMapsR =>
    match st.judgment with
    | .localTransport x r y (.slotEq s) =>
      match getPrior steps idx sMapsR, pool[x]? with
      | some (.mapsInto r' (.slotEq s')), some (.gen j) =>
        decide (x = y) && decide (r = r') && decide (s = s') && decide (s < j)
      | _, _ => false
    | _ => false
  | .mapsIntoAll =>
    match st.judgment with
    | .mapsInto r .all => validExpr pool r
    | _ => false
  | .mapsIntoId =>
    match st.judgment with
    | .mapsInto r _ => isNode pool r .id
    | _ => false
  | .mapsIntoMul s1 s2 =>
    match st.judgment with
    | .mapsInto ab I =>
      match getPrior steps idx s1, getPrior steps idx s2, pool[ab]? with
      | some (.mapsInto a I1), some (.mapsInto b I2), some (.mul a' b') =>
        decide (a = a') && decide (b = b') && decide (I = I1) && decide (I = I2)
      | _, _, _ => false
    | _ => false
  | .mapsIntoPow s =>
    match st.judgment with
    | .mapsInto am I =>
      match getPrior steps idx s, pool[am]? with
      | some (.mapsInto a I1), some (.pow a' _) =>
        decide (a = a') && decide (I = I1)
      | _, _ => false
    | _ => false
  | .mapsIntoGenSlotGe =>
    match st.judgment with
    | .mapsInto r (.slotGe _) =>
      match pool[r]? with
      | some (.gen _) => true
      | _ => false
    | _ => false
  | .mapsIntoGenSlotEqLt =>
    match st.judgment with
    | .mapsInto r (.slotEq s) =>
      match pool[r]? with
      | some (.gen j) => decide (s < j)
      | _ => false
    | _ => false
  | .mapsIntoInvGenSlotEq =>
    match st.judgment with
    | .mapsInto r (.slotEq s) =>
      match pool[r]? with
      | some (.invGen j) => decide (s ≤ j)
      | _ => false
    | _ => false
  | .mapsIntoLiftSlotGe =>
    match st.judgment with
    | .mapsInto r (.slotGe d) =>
      match pool[r]? with
      | some (.lift d' _) => decide (d = d')
      | _ => false
    | _ => false

/-- Prefix verification of steps `0..n-1`. -/
def checkStepsRange (pool : Array ExprNode) (steps : Array CertStep) : Nat → Bool
  | 0 => true
  | n + 1 =>
    checkStepsRange pool steps n &&
    match steps[n]? with
    | some st => checkStep pool steps n st
    | none => false

/-- Verify all steps in `steps`. -/
def checkSteps (pool : Array ExprNode) (steps : Array CertStep) : Bool :=
  checkStepsRange pool steps steps.size

/-- Top-level executable deterministic certificate DAG checker. -/
def checkCertDAG (dag : CertDAG) : Bool :=
  checkPoolWf dag.pool && checkSteps dag.pool dag.steps

/-! ### 5.3 Explicit RAM Step-Cost Model & Strict Linear Complexity Theorem -/

/-- Exact RAM operation count to validate one `ExprNode`. -/
def nodeCheckCost : ExprNode → Nat
  | .id => 1
  | .gen _ => 1
  | .invGen _ => 1
  | .mul _ _ => 2
  | .inv _ => 1
  | .pow _ _ => 1
  | .lift _ _ => 1

/-- Exact RAM operation count to check one `CertStep` (bounded by constant `8`). -/
def stepCheckCost (st : CertStep) : Nat :=
  match st.rule with
  | .wordRefl | .groupRefl | .intervalRefl | .mapsIntoAll | .mapsIntoId => 2
  | .wordSym _ | .wordToGroup _ | .groupSym _ | .groupToInterval _
  | .groupToPoint _ | .intervalSym _ | .transport3ToLocal _
  | .transport3ToTransport _ | .mapsIntoGenSlotGe | .mapsIntoGenSlotEqLt
  | .mapsIntoInvGenSlotEq | .mapsIntoLiftSlotGe | .localGenSlotEq => 3
  | .wordIdLeft | .wordIdRight | .wordPowZero | .wordPowOne | .wordPowTwo
  | .wordInvId | .wordInvGen | .wordInvInvGen | .wordLiftId | .wordLiftGen
  | .wordLiftInvGen | .groupInvLeft | .groupInvRight | .transport3Refl
  | .intervalToPoint _ | .mapsIntoPow _ => 4
  | .wordTrans _ _ | .wordPow _ | .wordInv _ | .wordLift _
  | .wordPowSucc | .wordPowSuccRight | .wordInvMul | .wordInvPow
  | .wordLiftMul | .wordLiftInv | .wordLiftPow | .groupTrans _ _
  | .groupPow _ | .transportOfGroupEq _ | .transportToGroupEq _
  | .transport3OfGroupEq _ | .transport3ToGroupEq _ | .transport3Pow _
  | .intervalTrans _ _ | .localTransportOfInterval _ | .mapsIntoMul _ _
  | .localTransportGenSlotEq _ => 5
  | .wordMul _ _ | .wordAssoc | .wordPowAdd | .groupMul _ _
  | .thompsonShift | .thompsonShiftInv | .transportCompose _ _
  | .transport3Mul _ _ => 6
  | .thompsonShiftPow | .thompsonShiftInvPow | .wordConjugatePow
  | .conjugatePow | .localTransportPow _ _ | .localCommuteRightPow _ _ => 7
  | .transport3Congr _ _ _ _ => 8

theorem nodeCheckCost_le (n : ExprNode) : nodeCheckCost n ≤ 8 := by
  cases n <;> simp [nodeCheckCost]

theorem stepCheckCost_le (st : CertStep) : stepCheckCost st ≤ 8 := by
  cases st with | mk j r => cases r <;> simp [stepCheckCost]

/-- RAM cost of validating `pool[0..n)`. -/
def poolCheckCostRange (pool : Array ExprNode) : Nat → Nat
  | 0 => 0
  | n + 1 => poolCheckCostRange pool n + nodeCheckCost (pool.getD n .id)

/-- RAM cost of validating `steps[0..n)`. -/
def stepsCheckCostRange (steps : Array CertStep) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    stepsCheckCostRange steps n +
    match steps[n]? with
    | some st => stepCheckCost st
    | none => 1

/-- Explicit total RAM verification cost `checkCost : CertDAG → Nat`. -/
def checkCost (dag : CertDAG) : Nat :=
  poolCheckCostRange dag.pool dag.pool.size + stepsCheckCostRange dag.steps dag.steps.size

theorem poolCheckCostRange_le (pool : Array ExprNode) (n : Nat) :
    poolCheckCostRange pool n ≤ 8 * n := by
  induction n with
  | zero => simp [poolCheckCostRange]
  | succ n ih =>
    simp only [poolCheckCostRange]
    have h1 := nodeCheckCost_le (pool.getD n .id)
    omega

theorem stepsCheckCostRange_le (steps : Array CertStep) (n : Nat) :
    stepsCheckCostRange steps n ≤ 8 * n := by
  induction n with
  | zero => simp [stepsCheckCostRange]
  | succ n ih =>
    simp only [stepsCheckCostRange]
    cases hget : steps[n]? with
    | none => dsimp only; omega
    | some st =>
      dsimp only
      have h1 := stepCheckCost_le st
      omega

/-- **`theorem checkCertDAG_cost_linear`:**
    Total verification cost is strictly linear (`≤ 8 * dag.length`) in the certificate DAG size,
    **completely independent of $2^m$ unfolded bit/letter lengths**! -/
theorem checkCertDAG_cost_linear (dag : CertDAG) :
    checkCost dag ≤ 8 * dag.length := by
  unfold checkCost CertDAG.length
  have h1 := poolCheckCostRange_le dag.pool dag.pool.size
  have h2 := stepsCheckCostRange_le dag.steps dag.steps.size
  omega

/-! ### 5.4 Main Soundness Theorem (`checkCertDAG_sound`) -/

private theorem getPrior_sound {pool : Array ExprNode} {steps : Array CertStep} {idx s : Nat}
    {J : Judgment}
    (hPrior : ∀ j, j < idx → ∀ st, steps[j]? = some st → holdsJudgment pool st.judgment)
    (hget : getPrior steps idx s = some J) :
    holdsJudgment pool J := by
  unfold getPrior at hget
  by_cases hlt : s < idx
  · simp only [hlt, ↓reduceIte] at hget
    cases hst : steps[s]? with
    | none => rw [hst] at hget; cases hget
    | some st =>
      rw [hst] at hget
      injection hget with hJ
      subst hJ
      exact hPrior s hlt st hst
  · simp only [hlt, ↓reduceIte] at hget
    cases hget

private theorem isNode_sound {pool : Array ExprNode} {id : ExprId} {expected : ExprNode}
    (h : isNode pool id expected = true) :
    pool[id]? = some expected := by
  unfold isNode at h
  cases hget : pool[id]? with
  | none => rw [hget] at h; cases h
  | some n =>
    rw [hget] at h
    simp only [decide_eq_true_eq] at h
    subst h; rfl

/-- Single-step soundness: if `pool` is well-formed, all steps `< idx` hold semantically,
    and `checkStep pool steps idx st = true`, then `holdsJudgment pool st.judgment`. -/
theorem checkStep_sound {pool : Array ExprNode} {steps : Array CertStep} {idx : Nat}
    {st : CertStep}
    (hwf : checkPoolWf pool = true)
    (hPrior : ∀ j, j < idx → ∀ st', steps[j]? = some st' → holdsJudgment pool st'.judgment)
    (hchk : checkStep pool steps idx st = true) :
    holdsJudgment pool st.judgment := by
  rcases st with ⟨J, R⟩
  cases R <;> simp only [checkStep] at hchk
  -- wordRefl
  · split at hchk <;> try cases hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨_, rfl⟩
    exact wordEq_refl _
  -- wordSym
  · split at hchk <;> try cases hchk
    rename_i _ x y x' y' hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact wordEq_sym (getPrior_sound hPrior hp)
  -- wordTrans
  · split at hchk <;> try cases hchk
    rename_i _ x z x1 y1 y2 z2 hp1 hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    exact wordEq_trans (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- wordMul
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ hp1 hp2 hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy]
    exact wordEq_mul (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- wordPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_pow hwf hy]
    exact wordEq_pow (getPrior_sound hPrior hp) _
  -- wordInv
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hp hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_inv hwf hx, resolveExpr_eq_inv hwf hy]
    exact wordEq_inv (getPrior_sound hPrior hp)
  -- wordLift
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx, resolveExpr_eq_lift hwf hy]
    exact wordEq_lift (getPrior_sound hPrior hp) _
  -- wordAssoc
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hab hbc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_mul hwf hab, resolveExpr_eq_mul hwf hbc]
    exact wordEq_assoc _ _ _
  -- wordIdLeft
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨he, rfl⟩, _⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_id (isNode_sound he)]
    exact wordEq_id_left _
  -- wordIdRight
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨he, rfl⟩, _⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_id (isNode_sound he)]
    exact wordEq_id_right _
  -- wordPowZero
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hx
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_id (isNode_sound hchk)]
    exact wordEq_pow_zero _
  -- wordPowOne
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, _⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx]
    exact wordEq_pow_one _
  -- wordPowSucc
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, ham⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf (isNode_sound ham)]
    exact wordEq_pow_succ _ _
  -- wordPowSuccRight
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, ham⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf (isNode_sound ham)]
    exact wordEq_pow_succ_right _ _
  -- wordPowAdd
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ ham han
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf ham, resolveExpr_eq_pow hwf han]
    exact wordEq_pow_add _ _ _
  -- wordPowTwo
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_mul hwf hy]
    exact wordEq_pow_two _
  -- wordConjugatePow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hpuv hpvu
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ huv hvu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf hpuv, resolveExpr_eq_pow hwf hpvu,
      resolveExpr_eq_mul hwf huv, resolveExpr_eq_mul hwf hvu]
    exact wordEq_conjugate_pow _ _ _
  -- wordInvId
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hx
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_inv hwf hx,
      resolveExpr_eq_id (isNode_sound hchk.1), resolveExpr_eq_id (isNode_sound hchk.2)]
    exact wordEq_inv_id
  -- wordInvGen
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hx
    split at hchk <;> try cases hchk
    rename_i _ hg
    simp only [holdsJudgment, resolveExpr_eq_inv hwf hx, resolveExpr_eq_gen hg,
      resolveExpr_eq_invGen (isNode_sound hchk)]
    exact wordEq_inv_gen _
  -- wordInvInvGen
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hx
    split at hchk <;> try cases hchk
    rename_i _ hg
    simp only [holdsJudgment, resolveExpr_eq_inv hwf hx, resolveExpr_eq_invGen hg,
      resolveExpr_eq_gen (isNode_sound hchk)]
    exact wordEq_inv_invGen _
  -- wordInvMul
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ hab
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_inv hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_mul hwf hab,
      resolveExpr_eq_inv hwf (isNode_sound hchk.1),
      resolveExpr_eq_inv hwf (isNode_sound hchk.2)]
    exact wordEq_inv_mul _ _
  -- wordInvPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ ham
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, hia⟩
    simp only [holdsJudgment, resolveExpr_eq_inv hwf hx, resolveExpr_eq_pow hwf hy,
      resolveExpr_eq_pow hwf ham, resolveExpr_eq_inv hwf (isNode_sound hia)]
    exact wordEq_inv_pow _ _
  -- wordLiftId
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx,
      resolveExpr_eq_id (isNode_sound hchk.1), resolveExpr_eq_id (isNode_sound hchk.2)]
    exact wordEq_lift_id _
  -- wordLiftGen
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    split at hchk <;> try cases hchk
    rename_i _ hg
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx, resolveExpr_eq_gen hg,
      resolveExpr_eq_gen (isNode_sound hchk)]
    exact wordEq_lift_gen _ _
  -- wordLiftInvGen
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    split at hchk <;> try cases hchk
    rename_i _ hg
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx, resolveExpr_eq_invGen hg,
      resolveExpr_eq_invGen (isNode_sound hchk)]
    exact wordEq_lift_invGen _ _
  -- wordLiftMul
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ hab
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_mul hwf hab,
      resolveExpr_eq_lift hwf (isNode_sound hchk.1),
      resolveExpr_eq_lift hwf (isNode_sound hchk.2)]
    exact wordEq_lift_mul _ _ _
  -- wordLiftInv
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ hia
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx, resolveExpr_eq_inv hwf hy,
      resolveExpr_eq_inv hwf hia, resolveExpr_eq_lift hwf (isNode_sound hchk)]
    exact wordEq_lift_inv _ _
  -- wordLiftPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ ham
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, hla⟩
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hx, resolveExpr_eq_pow hwf hy,
      resolveExpr_eq_pow hwf ham, resolveExpr_eq_lift hwf (isNode_sound hla)]
    exact wordEq_lift_pow _ _ _
  -- wordToGroup
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact wordEq_to_groupEq (getPrior_sound hPrior hp)
  -- groupRefl
  · split at hchk <;> try cases hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨_, rfl⟩
    exact groupEq_refl _
  -- groupSym
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact groupEq_sym (getPrior_sound hPrior hp)
  -- groupTrans
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp1 hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    exact groupEq_trans (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- groupMul
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ hp1 hp2 hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy]
    exact groupEq_mul (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- groupPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hx, resolveExpr_eq_pow hwf hy]
    exact groupEq_pow (getPrior_sound hPrior hp) _
  -- groupInvLeft
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx,
      resolveExpr_eq_inv hwf (isNode_sound hchk.1), resolveExpr_eq_id (isNode_sound hchk.2)]
    exact groupEq_inv_left _
  -- groupInvRight
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hx
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx,
      resolveExpr_eq_inv hwf (isNode_sound hchk.1), resolveExpr_eq_id (isNode_sound hchk.2)]
    exact groupEq_inv_right _
  -- thompsonShift
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hgj hgi1 hgi2 hgj1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, hlt⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_gen hgj, resolveExpr_eq_gen hgi1, resolveExpr_eq_gen hgi2,
      resolveExpr_eq_gen hgj1]
    exact thompson_shift hlt
  -- thompsonShiftPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ hpjm hgi1 hgi2 hpj1m
    split at hchk <;> try cases hchk
    rename_i _ _ hgj hgj1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, hlt⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf hpjm, resolveExpr_eq_pow hwf hpj1m,
      resolveExpr_eq_gen hgi1, resolveExpr_eq_gen hgi2,
      resolveExpr_eq_gen hgj, resolveExpr_eq_gen hgj1]
    exact thompson_shift_pow hlt _
  -- thompsonShiftInv
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hgj1 hgi1 hgi2 hgj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, hlt⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_invGen hgj1, resolveExpr_eq_invGen hgi1,
      resolveExpr_eq_invGen hgi2, resolveExpr_eq_invGen hgj]
    exact thompson_shift_inv hlt
  -- thompsonShiftInvPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ hpj1m hgi1 hgi2 hpjm
    split at hchk <;> try cases hchk
    rename_i _ _ hgj1 hgj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, hlt⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf hpj1m, resolveExpr_eq_pow hwf hpjm,
      resolveExpr_eq_invGen hgi1, resolveExpr_eq_invGen hgi2,
      resolveExpr_eq_invGen hgj1, resolveExpr_eq_invGen hgj]
    exact thompson_shift_inv_pow hlt _
  -- conjugatePow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hx hy
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hpuv hpvu
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ huv hvu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hx, resolveExpr_eq_mul hwf hy,
      resolveExpr_eq_pow hwf hpuv, resolveExpr_eq_pow hwf hpvu,
      resolveExpr_eq_mul hwf huv, resolveExpr_eq_mul hwf hvu]
    exact groupEq_conjugate_pow _ _ _
  -- transportOfGroupEq
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true] at hchk
    have hs := getPrior_sound hPrior hp
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hchk.1),
      resolveExpr_eq_mul hwf (isNode_sound hchk.2)] at hs
    exact hs
  -- transportToGroupEq
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true] at hchk
    have hs := getPrior_sound hPrior hp
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hchk.1),
      resolveExpr_eq_mul hwf (isNode_sound hchk.2)]
    exact hs
  -- transportCompose
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx12⟩, hy12⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hx12),
      resolveExpr_eq_mul hwf (isNode_sound hy12)]
    exact transport_compose (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- transport3OfGroupEq
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true] at hchk
    have hs := getPrior_sound hPrior hp
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hchk.1),
      resolveExpr_eq_mul hwf (isNode_sound hchk.2)] at hs
    exact hs
  -- transport3ToGroupEq
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true] at hchk
    have hs := getPrior_sound hPrior hp
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hchk.1),
      resolveExpr_eq_mul hwf (isNode_sound hchk.2)]
    exact hs
  -- transport3ToTransport
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact transport3_to_transport (getPrior_sound hPrior hp)
  -- transport3Mul
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ _ hp1 hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, hac⟩, hbd⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hac),
      resolveExpr_eq_mul hwf (isNode_sound hbd)]
    exact transport3_mul (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- transport3Pow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ hp ham hbm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf ham, resolveExpr_eq_pow hwf hbm]
    exact transport3_pow (getPrior_sound hPrior hp) _
  -- transport3Refl
  · split at hchk <;> try cases hchk
    simp only [Bool.and_eq_true] at hchk
    simp only [holdsJudgment, resolveExpr_eq_id (isNode_sound hchk.1.1),
      resolveExpr_eq_id (isNode_sound hchk.1.2)]
    exact transport3_refl _
  -- transport3Congr
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ hp hpX hpR hpY
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact transport3_congr (getPrior_sound hPrior hp) (getPrior_sound hPrior hpX)
      (getPrior_sound hPrior hpR) (getPrior_sound hPrior hpY)
  -- groupToInterval
  · split at hchk <;> try cases hchk
    rename_i _ _ _ I _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact groupEq_to_intervalEq (getPrior_sound hPrior hp) I
  -- intervalToPoint
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, hin⟩
    exact intervalEq_to_pointEq (getPrior_sound hPrior hp) hin
  -- groupToPoint
  · split at hchk <;> try cases hchk
    rename_i _ _ _ p _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact groupEq_to_pointEq (getPrior_sound hPrior hp) p
  -- intervalRefl
  · split at hchk <;> try cases hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨_, rfl⟩
    exact intervalEq_refl _ _
  -- intervalSym
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    exact intervalEq_sym (getPrior_sound hPrior hp)
  -- intervalTrans
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ _ hp1 hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact intervalEq_trans (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- transport3ToLocal
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ I _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, rfl⟩
    exact transport3_to_localTransport (getPrior_sound hPrior hp) I
  -- localTransportOfInterval
  · split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, hxr⟩, hry⟩
    have hs := getPrior_sound hPrior hp
    simp only [holdsJudgment, resolveExpr_eq_mul hwf (isNode_sound hxr),
      resolveExpr_eq_mul hwf (isNode_sound hry)] at hs
    exact hs
  -- localTransportPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ _ _ hp1 hp2 hxm hym
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hxm, resolveExpr_eq_pow hwf hym]
    exact local_transport_pow (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2) _
  -- localCommuteRightPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ _ _ hp1 hp2 hrm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf hrm]
    exact local_commute_right_pow (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2) _
  -- localGenSlotEq
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [holdsJudgment, resolveExpr_eq_gen hx, resolveExpr_eq_id (isNode_sound hchk.2)]
    exact intervalEq_gen_id_slotEq hchk.1
  -- localTransportGenSlotEq
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ hp hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlt⟩
    simp only [holdsJudgment, resolveExpr_eq_gen hx]
    exact localTransport_gen_slotEq hlt (getPrior_sound hPrior hp)
  -- mapsIntoAll
  · split at hchk <;> try cases hchk
    exact mapsInto_all _
  -- mapsIntoId
  · split at hchk <;> try cases hchk
    simp only [holdsJudgment, resolveExpr_eq_id (isNode_sound hchk)]
    exact mapsInto_id _
  -- mapsIntoMul
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ _ _ hp1 hp2 hab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_mul hwf hab]
    exact mapsInto_mul (getPrior_sound hPrior hp1) (getPrior_sound hPrior hp2)
  -- mapsIntoPow
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ _ _ hp ham
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    simp only [holdsJudgment, resolveExpr_eq_pow hwf ham]
    exact mapsInto_pow (getPrior_sound hPrior hp) _
  -- mapsIntoGenSlotGe
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hr
    simp only [holdsJudgment, resolveExpr_eq_gen hr]
    exact mapsInto_gen_slotGe _ _
  -- mapsIntoGenSlotEqLt
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hr
    simp only [decide_eq_true_eq] at hchk
    simp only [holdsJudgment, resolveExpr_eq_gen hr]
    exact mapsInto_gen_slotEq_lt hchk
  -- mapsIntoInvGenSlotEq
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ hr
    simp only [decide_eq_true_eq] at hchk
    simp only [holdsJudgment, resolveExpr_eq_invGen hr]
    exact mapsInto_invGen_slotEq hchk
  -- mapsIntoLiftSlotGe
  · split at hchk <;> try cases hchk
    split at hchk <;> try cases hchk
    rename_i _ _ _ hr
    simp only [decide_eq_true_eq] at hchk
    subst hchk
    simp only [holdsJudgment, resolveExpr_eq_lift hwf hr]
    exact mapsInto_lift_slotGe _ _

theorem checkStepsRange_sound {pool : Array ExprNode} {steps : Array CertStep}
    (hwf : checkPoolWf pool = true) :
    ∀ n, checkStepsRange pool steps n = true →
      ∀ j, j < n → ∀ st, steps[j]? = some st → holdsJudgment pool st.judgment := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro hchk j hj st hget
    simp only [checkStepsRange, Bool.and_eq_true] at hchk
    have hprev := ih hchk.1
    by_cases heq : j = n
    · subst heq
      rw [hget] at hchk
      exact checkStep_sound hwf hprev hchk.2
    · exact hprev j (by omega) st hget

/-- **`theorem checkCertDAG_sound`:**
    If `checkCertDAG dag = true`, then EVERY step in `dag` holds semantically! -/
theorem checkCertDAG_sound {dag : CertDAG} (h : checkCertDAG dag = true) :
    ∀ j, j < dag.steps.size → ∀ st, dag.steps[j]? = some st →
      holdsJudgment dag.pool st.judgment := by
  unfold checkCertDAG checkSteps at h
  simp only [Bool.and_eq_true] at h
  exact checkStepsRange_sound h.1 dag.steps.size h.2

/-! ============================================================================
    PART 6 — Incremental DAG Builder Monotonicity & Machine-Checked Witnesses
    ============================================================================ -/

/-! ### 6.1 Concrete $O(1)$-Step `CertDAG` Witnesses (Verified by `decide`) -/

/-- Concrete $O(1)$-step `CertDAG` witnessing
    `(x_0 * x_1)^(2^60) * x_0 = x_0 * (x_1 * x_0)^(2^60)` at BOTH `WordEq` and `GroupEq`! -/
def witnessConjPow2_60 : CertDAG :=
  let m : Nat := 2 ^ 60
  { pool := #[
      .gen 0,          -- 0: u = x_0
      .gen 1,          -- 1: v = x_1
      .mul 0 1,        -- 2: u * v
      .mul 1 0,        -- 3: v * u
      .pow 2 m,        -- 4: (u * v)^(2^60)
      .pow 3 m,        -- 5: (v * u)^(2^60)
      .mul 4 0,        -- 6: (u * v)^(2^60) * u
      .mul 0 5         -- 7: u * (v * u)^(2^60)
    ]
    steps := #[
      ⟨.wordEq 6 7, .wordConjugatePow⟩,
      ⟨.groupEq 6 7, .wordToGroup 0⟩,
      ⟨.transport3 4 0 5, .transport3OfGroupEq 1⟩
    ] }

theorem witnessConjPow2_60_valid : checkCertDAG witnessConjPow2_60 = true := by decide
theorem witnessConjPow2_60_size : witnessConjPow2_60.length = 11 := by decide
theorem witnessConjPow2_60_cost : checkCost witnessConjPow2_60 ≤ 88 := by decide

/-- Semantic theorem extracted directly via `checkCertDAG_sound` (no re-proof!). -/
theorem witnessConjPow2_60_semantics :
    GroupEq (.mul (.pow (.mul (.gen 0) (.gen 1)) (2 ^ 60)) (.gen 0))
            (.mul (.gen 0) (.pow (.mul (.gen 1) (.gen 0)) (2 ^ 60))) := by
  have h := checkCertDAG_sound witnessConjPow2_60_valid 1 (by decide)
    ⟨.groupEq 6 7, .wordToGroup 0⟩ rfl
  exact h

/-- Concrete $O(1)$-step `CertDAG` witnessing the `Omega` staircase shift at exponent $2^{60}$:
    `x_2^{-(2^60)} * x_0^{-1} = x_0^{-1} * x_1^{-(2^60)}`. -/
def witnessOmegaShift2_60 : CertDAG :=
  let k : Nat := 2 ^ 60
  { pool := #[
      .invGen 0,       -- 0: x_0⁻¹
      .invGen 1,       -- 1: x_1⁻¹
      .invGen 2,       -- 2: x_2⁻¹
      .pow 2 k,        -- 3: x_2^{-(2^60)}
      .pow 1 k,        -- 4: x_1^{-(2^60)}
      .mul 3 0,        -- 5: x_2^{-(2^60)} * x_0⁻¹
      .mul 0 4         -- 6: x_0⁻¹ * x_1^{-(2^60)}
    ]
    steps := #[
      ⟨.groupEq 5 6, .thompsonShiftInvPow⟩,
      ⟨.transport3 3 0 4, .transport3OfGroupEq 0⟩
    ] }

theorem witnessOmegaShift2_60_valid : checkCertDAG witnessOmegaShift2_60 = true := by decide
theorem witnessOmegaShift2_60_size : witnessOmegaShift2_60.length = 9 := by decide

/-- Concrete $O(1)$-step `CertDAG` witnessing strictly-local `LOCAL_TRANSPORT_POW` at $2^{60}$:
    `x_1^(2^60) * x_0^{-1} =_{slotEq 0} x_0^{-1} * x_1^(2^60)` (without global commutativity!). -/
def witnessLocalTransport2_60 : CertDAG :=
  let m : Nat := 2 ^ 60
  { pool := #[
      .gen 1,          -- 0: x_1
      .invGen 0,       -- 1: x_0⁻¹
      .pow 0 m         -- 2: x_1^(2^60)
    ]
    steps := #[
      ⟨.mapsInto 0 (.slotEq 0), .mapsIntoGenSlotEqLt⟩,
      ⟨.mapsInto 1 (.slotEq 0), .mapsIntoInvGenSlotEq⟩,
      ⟨.localTransport 0 1 0 (.slotEq 0), .localTransportGenSlotEq 1⟩,
      ⟨.localTransport 2 1 2 (.slotEq 0), .localTransportPow 0 2⟩
    ] }

theorem witnessLocalTransport2_60_valid : checkCertDAG witnessLocalTransport2_60 = true := by decide
theorem witnessLocalTransport2_60_size : witnessLocalTransport2_60.length = 7 := by decide

/-! ### 6.2 Monotonicity Lemmas for Incremental `CertDAG` Construction -/

private theorem array_getElem?_push_lt {α : Type} (arr : Array α) (x : α) {i : Nat}
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

private theorem checkPoolRange_push {pool : Array ExprNode} {x : ExprNode} {n : Nat}
    (hn : n ≤ pool.size) :
    checkPoolRange (pool.push x) n = checkPoolRange pool n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [checkPoolRange, ih (Nat.le_of_succ_le hn), array_getElem?_push_lt pool x hn]

theorem checkPoolWf_push {pool : Array ExprNode} {x : ExprNode}
    (hwf : checkPoolWf pool = true) (hx : checkNodeWf pool.size x = true) :
    checkPoolWf (pool.push x) = true := by
  unfold checkPoolWf at *
  rw [Array.size_push]
  simp only [checkPoolRange, checkPoolRange_push (Nat.le_refl pool.size), hwf,
    Array.getElem?_push_eq, hx, Bool.and_self]

private theorem getPrior_push {steps : Array CertStep} {st' : CertStep} {idx s : Nat}
    (hidx : idx ≤ steps.size) :
    getPrior (steps.push st') idx s = getPrior steps idx s := by
  unfold getPrior
  by_cases hlt : s < idx
  · simp only [hlt, ↓reduceIte, array_getElem?_push_lt steps st' (Nat.lt_of_lt_of_le hlt hidx)]
  · simp [hlt]

private theorem resolveExprFuel_push {pool : Array ExprNode} {x : ExprNode}
    (hwf : checkPoolWf pool = true) :
    ∀ (id fuel : Nat), id < pool.size → id + 1 ≤ fuel →
      resolveExprFuel (pool.push x) fuel id = resolveExprFuel pool fuel id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
    intro fuel hid hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      rcases checkPoolRange_elem hwf hid with ⟨node, hget, hnode⟩
      simp only [resolveExprFuel, array_getElem?_push_lt pool x hid, hget]
      have hle : id ≤ f := Nat.le_of_succ_le_succ hfuel
      cases node with
      | id => rfl
      | gen _ => rfl
      | invGen _ => rfl
      | mul a b =>
        dsimp only
        simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq] at hnode
        rcases hnode with ⟨ha, hb⟩
        rw [ih a ha f (Nat.lt_trans ha hid) (Nat.le_trans ha hle),
            ih b hb f (Nat.lt_trans hb hid) (Nat.le_trans hb hle)]
      | inv a =>
        dsimp only
        simp only [checkNodeWf, decide_eq_true_eq] at hnode
        rw [ih a hnode f (Nat.lt_trans hnode hid) (Nat.le_trans hnode hle)]
      | pow a _ =>
        dsimp only
        simp only [checkNodeWf, decide_eq_true_eq] at hnode
        rw [ih a hnode f (Nat.lt_trans hnode hid) (Nat.le_trans hnode hle)]
      | lift _ a =>
        dsimp only
        simp only [checkNodeWf, decide_eq_true_eq] at hnode
        rw [ih a hnode f (Nat.lt_trans hnode hid) (Nat.le_trans hnode hle)]

theorem resolveExpr_push_lt {pool : Array ExprNode} {x : ExprNode}
    (hwf : checkPoolWf pool = true) {id : ExprId} (hid : id < pool.size) :
    resolveExpr (pool.push x) id = resolveExpr pool id :=
  resolveExprFuel_push hwf id (id + 1) hid (Nat.le_refl _)

/-- Preservation of `pool[id]? = some n` under `pool.push x`. -/
private theorem getElem?_some_push {α : Type} {arr : Array α} {i : Nat} {a : α}
    (h : arr[i]? = some a) (x : α) : (arr.push x)[i]? = some a := by
  have hi : i < arr.size := lt_size_of_getElem?_some h
  rw [array_getElem?_push_lt arr x hi, h]

private theorem validExpr_push {pool : Array ExprNode} {id : ExprId}
    (h : validExpr pool id = true) (x : ExprNode) :
    validExpr (pool.push x) id = true := by
  simp only [validExpr, decide_eq_true_eq] at h ⊢
  rw [Array.size_push]
  exact Nat.lt_succ_of_lt h

private theorem isNode_push {pool : Array ExprNode} {id : ExprId} {e : ExprNode}
    (h : isNode pool id e = true) (x : ExprNode) :
    isNode (pool.push x) id e = true := by
  have hget := isNode_sound h
  simp [isNode, getElem?_some_push hget x]

/-- Step verification depends only on `steps[0..idx)`, so pushing a new step at `steps.size ≥ idx`
    preserves `checkStep` identically. -/
private theorem checkStep_pushStep {pool : Array ExprNode} {steps : Array CertStep}
    {st st' : CertStep} {idx : Nat} (hidx : idx ≤ steps.size) :
    checkStep pool (steps.push st') idx st = checkStep pool steps idx st := by
  rcases st with ⟨J, R⟩
  cases R <;> cases J <;> simp only [checkStep, getPrior_push hidx]

private theorem checkStepsRange_pushStep {pool : Array ExprNode} {steps : Array CertStep}
    {st' : CertStep} {n : Nat} (hn : n ≤ steps.size) :
    checkStepsRange pool (steps.push st') n = checkStepsRange pool steps n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [checkStepsRange, ih (Nat.le_of_succ_le hn), array_getElem?_push_lt steps st' hn]
    cases hget : steps[n]? with
    | none => simp
    | some st => simp [checkStep_pushStep (Nat.le_of_succ_le hn)]

theorem checkSteps_pushStep {pool : Array ExprNode} {steps : Array CertStep} {st : CertStep}
    (hsteps : checkSteps pool steps = true)
    (hst : checkStep pool steps steps.size st = true) :
    checkSteps pool (steps.push st) = true := by
  unfold checkSteps at *
  rw [Array.size_push]
  simp only [checkStepsRange, checkStepsRange_pushStep (Nat.le_refl steps.size), hsteps,
    Array.getElem?_push_eq, checkStep_pushStep (Nat.le_refl steps.size), hst, Bool.and_self]

/-- Helper: every step checked ONLY by `thompsonShift`, `transport3OfGroupEq`, `transport3Mul`
    is trivially preserved when pushing new nodes to `pool`! -/
private def IsCoreTransportRule : CertRule → Prop
  | .thompsonShift => True
  | .transport3OfGroupEq _ => True
  | .transport3Mul _ _ => True
  | _ => False

private theorem checkStep_pushNode_core {pool : Array ExprNode} {steps : Array CertStep}
    {idx : Nat} {st : CertStep} {x : ExprNode}
    (hcore : IsCoreTransportRule st.rule)
    (hchk : checkStep pool steps idx st = true) :
    checkStep (pool.push x) steps idx st = true := by
  rcases st with ⟨J, R⟩
  cases R <;> try exact False.elim hcore
  · cases J <;> try cases hchk
    simp only [checkStep] at hchk ⊢
    rename_i a b
    cases ha : pool[a]? with
    | none => simp only [ha] at hchk; cases hchk
    | some na =>
      cases hb : pool[b]? with
      | none => simp only [ha, hb] at hchk; cases hchk
      | some nb =>
        simp only [ha, hb] at hchk
        simp only [getElem?_some_push ha x, getElem?_some_push hb x]
        cases na <;> cases nb <;> try cases hchk
        rename_i gj gi1 gi2 gj1
        cases hgj : pool[gj]? with
        | none => simp only [hgj] at hchk; cases hchk
        | some ngj =>
          cases hgi1 : pool[gi1]? with
          | none => simp only [hgj, hgi1] at hchk; cases hchk
          | some ngi1 =>
            cases hgi2 : pool[gi2]? with
            | none => simp only [hgj, hgi1, hgi2] at hchk; cases hchk
            | some ngi2 =>
              cases hgj1 : pool[gj1]? with
              | none => simp only [hgj, hgi1, hgi2, hgj1] at hchk; cases hchk
              | some ngj1 =>
                simp only [hgj, hgi1, hgi2, hgj1] at hchk
                simp only [getElem?_some_push hgj x, getElem?_some_push hgi1 x,
                    getElem?_some_push hgi2 x, getElem?_some_push hgj1 x]
                exact hchk
  · cases J <;> try cases hchk
    simp only [checkStep] at hchk ⊢
    cases hp : getPrior steps idx _ with
    | none => simp only [hp] at hchk; cases hchk
    | some j1 =>
      simp only [hp] at hchk
      cases j1 <;> try cases hchk
      simp only [Bool.and_eq_true] at hchk ⊢
      exact ⟨isNode_push hchk.1 x, isNode_push hchk.2 x⟩
  · cases J <;> try cases hchk
    simp only [checkStep] at hchk ⊢
    cases hp1 : getPrior steps idx _ with
    | none => simp only [hp1] at hchk; cases hchk
    | some j1 =>
      cases hp2 : getPrior steps idx _ with
      | none => simp only [hp1, hp2] at hchk; cases hchk
      | some j2 =>
        simp only [hp1, hp2] at hchk
        cases j1 <;> cases j2 <;> try cases hchk
        simp only [Bool.and_eq_true] at hchk ⊢
        exact ⟨⟨⟨hchk.1.1.1, hchk.1.1.2⟩, isNode_push hchk.1.2 x⟩, isNode_push hchk.2 x⟩

private theorem checkStepsRange_pushNode_core {pool : Array ExprNode} {steps : Array CertStep}
    {n : Nat} {x : ExprNode}
    (hcore : ∀ j, j < n → ∀ st, steps[j]? = some st → IsCoreTransportRule st.rule)
    (hchk : checkStepsRange pool steps n = true) :
    checkStepsRange (pool.push x) steps n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [checkStepsRange, Bool.and_eq_true] at hchk ⊢
    refine ⟨ih (fun j hj => hcore j (by omega)) hchk.1, ?_⟩
    cases hget : steps[n]? with
    | none => rw [hget] at hchk; cases hchk.2
    | some st =>
      rw [hget] at hchk
      exact checkStep_pushNode_core (hcore n (by omega) st hget) hchk.2

/-! ### 6.3 Iterated Squaring Family Theorem (`A_{i+1} = A_i^2`, `B_{i+1} = B_i^2`) -/

/-- Exact recursive target terms `iterSqA k` ($x_1^{2^k}$) and `iterSqB k` ($x_2^{2^k}$)
    built by repeated squaring `A_{i+1} = A_i * A_i`. -/
def iterSqA : Nat → Term
  | 0 => .gen 1
  | k + 1 => .mul (iterSqA k) (iterSqA k)

def iterSqB : Nat → Term
  | 0 => .gen 2
  | k + 1 => .mul (iterSqB k) (iterSqB k)

/-- Unfolded word length of `iterSqA k` is EXACTLY `2 ^ k`! -/
theorem iterSqA_unfolded_len (k : Nat) :
    (evalWord (iterSqA k)).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterSqA, evalWord, List.length_append, ih, Nat.pow_succ]
    omega

/-- State of the $O(k)$-size `CertDAG` builder for the Iterated Squaring family:
    tracks `(dag, idA, idB, stepId)` with `R = x_0` fixed at `ExprId = 1`. -/
structure SqBuilderState where
  dag : CertDAG
  idA : ExprId
  idB : ExprId
  stepId : StepId

/-- Base `CertDAG` for `k = 0`: `x_1 * x_0 = x_0 * x_2` (`5` pool nodes, `2` steps). -/
def iterSqBase : SqBuilderState :=
  { dag := {
      pool := #[
        .gen 1,    -- 0: A_0 = x_1
        .gen 0,    -- 1: R   = x_0
        .gen 2,    -- 2: B_0 = x_2
        .mul 0 1,  -- 3: A_0 * R
        .mul 1 2   -- 4: R * B_0
      ]
      steps := #[
        ⟨.groupEq 3 4, .thompsonShift⟩,
        ⟨.transport3 0 1 2, .transport3OfGroupEq 0⟩
      ]
    }
    idA := 0
    idB := 2
    stepId := 1 }

/-- One squaring iteration: appends ONLY 2 pool nodes (`A*A`, `B*B`) and 1 proof step (`transport3Mul`)! -/
def iterSqStep (st : SqBuilderState) : SqBuilderState :=
  let newA := st.dag.pool.size
  let newB := st.dag.pool.size + 1
  let p1 := st.dag.pool.push (.mul st.idA st.idA)
  let p2 := p1.push (.mul st.idB st.idB)
  let newStep := st.dag.steps.size
  let s1 := st.dag.steps.push ⟨.transport3 newA 1 newB, .transport3Mul st.stepId st.stepId⟩
  { dag := ⟨p2, s1⟩, idA := newA, idB := newB, stepId := newStep }

/-- Construct the $O(k)$-size `CertDAG` state for Iterated Squaring depth `k`. -/
def iterSqBuild : Nat → SqBuilderState
  | 0 => iterSqBase
  | k + 1 => iterSqStep (iterSqBuild k)

/-- The explicit $O(k)$-size `CertDAG` witnessing `A_k * x_0 = x_0 * B_k`. -/
def iterSqDAG (k : Nat) : CertDAG :=
  (iterSqBuild k).dag

/-- Inductive invariant for `iterSqBuild k`. -/
private theorem iterSqBuild_inv (k : Nat) :
    let st := iterSqBuild k
    checkCertDAG st.dag = true ∧
    (∀ j, j < st.dag.steps.size → ∀ cs, st.dag.steps[j]? = some cs → IsCoreTransportRule cs.rule) ∧
    st.dag.pool.size = 5 + 2 * k ∧
    st.dag.steps.size = 2 + k ∧
    st.idA < st.dag.pool.size ∧
    st.idB < st.dag.pool.size ∧
    st.stepId < st.dag.steps.size ∧
    resolveExpr st.dag.pool 1 = .gen 0 ∧
    resolveExpr st.dag.pool st.idA = iterSqA k ∧
    resolveExpr st.dag.pool st.idB = iterSqB k ∧
    ∃ r, st.dag.steps[st.stepId]? = some ⟨.transport3 st.idA 1 st.idB, r⟩ := by
  induction k with
  | zero =>
    refine ⟨by decide, ?_, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl,
      ⟨.transport3OfGroupEq 0, rfl⟩⟩
    intro j hj cs hget
    have hj2 : j = 0 ∨ j = 1 := by simp [iterSqBuild, iterSqBase] at hj; omega
    rcases hj2 with rfl | rfl <;> simp [iterSqBuild, iterSqBase] at hget <;>
      subst hget <;> trivial
  | succ k ih =>
    rcases ih with ⟨hvalid, hcore, hpsize, hssize, hidA, hidB, hsid, hR, hresA, hresB, ⟨rLast, hlast⟩⟩
    simp only [checkCertDAG, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hwf, hsteps⟩
    generalize hstEq : iterSqBuild k = st at hwf hsteps hcore hpsize hssize hidA hidB hsid hR hresA hresB hlast
    let newA := st.dag.pool.size
    let newB := st.dag.pool.size + 1
    let p1 := st.dag.pool.push (.mul st.idA st.idA)
    let p2 := p1.push (.mul st.idB st.idB)
    have hnewA_eq : newA = st.dag.pool.size := rfl
    have hnewB_eq : newB = st.dag.pool.size + 1 := rfl
    have hp1size : p1.size = newA + 1 := Array.size_push ..
    have hp2size : p2.size = newA + 2 := by rw [Array.size_push, hp1size]
    have hwf1 : checkPoolWf p1 = true :=
      checkPoolWf_push hwf (by simp [checkNodeWf, hidA])
    have hwf2 : checkPoolWf p2 = true :=
      checkPoolWf_push hwf1 (by
        simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp1size, hnewA_eq]
        exact ⟨Nat.lt_succ_of_lt hidB, Nat.lt_succ_of_lt hidB⟩)
    have hsteps1 : checkSteps p1 st.dag.steps = true :=
      checkStepsRange_pushNode_core hcore hsteps
    have hsteps2 : checkSteps p2 st.dag.steps = true :=
      checkStepsRange_pushNode_core hcore hsteps1
    have hgetNewA : p2[newA]? = some (.mul st.idA st.idA) := by
      have h1 : p1[newA]? = some (.mul st.idA st.idA) := by
        rw [hnewA_eq]; exact Array.getElem?_push_eq
      exact getElem?_some_push h1 (.mul st.idB st.idB)
    have hgetNewB : p2[newB]? = some (.mul st.idB st.idB) := by
      have h1 : p1.size = newB := by omega
      rw [← h1]
      exact Array.getElem?_push_eq
    have hprior : getPrior st.dag.steps st.dag.steps.size st.stepId =
        some (.transport3 st.idA 1 st.idB) := by
      unfold getPrior
      rw [if_pos hsid, hlast]
    have hnewStepOk : checkStep p2 st.dag.steps st.dag.steps.size
        ⟨.transport3 newA 1 newB, .transport3Mul st.stepId st.stepId⟩ = true := by
      simp [checkStep, hprior, isNode, hgetNewA, hgetNewB]
    have hstepsFinal : checkSteps p2
        (st.dag.steps.push ⟨.transport3 newA 1 newB, .transport3Mul st.stepId st.stepId⟩) = true :=
      checkSteps_pushStep hsteps2 hnewStepOk
    have hresA_p2 : resolveExpr p2 st.idA = iterSqA k := by
      rw [resolveExpr_push_lt hwf1 (by rw [hp1size, hnewA_eq]; exact Nat.lt_succ_of_lt hidA),
          resolveExpr_push_lt hwf hidA, hresA]
    have hresB_p2 : resolveExpr p2 st.idB = iterSqB k := by
      rw [resolveExpr_push_lt hwf1 (by rw [hp1size, hnewA_eq]; exact Nat.lt_succ_of_lt hidB),
          resolveExpr_push_lt hwf hidB, hresB]
    have hresR_p2 : resolveExpr p2 1 = .gen 0 := by
      have h1lt : (1 : Nat) < st.dag.pool.size := by omega
      rw [resolveExpr_push_lt hwf1 (by rw [hp1size, hnewA_eq]; exact Nat.lt_succ_of_lt h1lt),
          resolveExpr_push_lt hwf h1lt, hR]
    have hresNewA : resolveExpr p2 newA = iterSqA (k + 1) := by
      rw [resolveExpr_eq_mul hwf2 hgetNewA, hresA_p2]; rfl
    have hresNewB : resolveExpr p2 newB = iterSqB (k + 1) := by
      rw [resolveExpr_eq_mul hwf2 hgetNewB, hresB_p2]; rfl
    simp only [iterSqBuild, hstEq, iterSqStep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hresR_p2, hresNewA, hresNewB, ?_⟩
    · simp only [checkCertDAG, Bool.and_eq_true]
      exact ⟨hwf2, hstepsFinal⟩
    · intro j hj cs hget
      change j < (st.dag.steps.push _).size at hj
      rw [Array.size_push] at hj
      change (st.dag.steps.push _)[j]? = some cs at hget
      by_cases hlt : j < st.dag.steps.size
      · rw [array_getElem?_push_lt _ _ hlt] at hget
        exact hcore j hlt cs hget
      · have heq : j = st.dag.steps.size := by omega
        subst heq
        rw [Array.getElem?_push_eq] at hget
        injection hget with hcs; subst hcs; trivial
    · change p2.size = 5 + 2 * (k + 1); omega
    · change (st.dag.steps.push _).size = 2 + (k + 1); rw [Array.size_push]; omega
    · change newA < p2.size; omega
    · change newB < p2.size; omega
    · change st.dag.steps.size < (st.dag.steps.push _).size; rw [Array.size_push]; omega
    · exact ⟨.transport3Mul st.stepId st.stepId, Array.getElem?_push_eq⟩

/-- **Iterated Squaring Family Theorem (`iterated_squaring_family_theorem`):**
    For EVERY `k : Nat`, `iterSqDAG k`:
    1. Passes `checkCertDAG` (`= true`),
    2. Has exact linear DAG size `7 + 3 * k ≤ 7 * (k + 1)` and RAM cost `≤ 56 * (k + 1)`,
    3. Semantically proves `Transport3 (iterSqA k) x_0 (iterSqB k)` via `checkCertDAG_sound`,
    4. While the unfolded word `evalWord (iterSqA k)` has exponential length `2 ^ k`! -/
theorem iterated_squaring_family_theorem (k : Nat) :
    checkCertDAG (iterSqDAG k) = true ∧
    (iterSqDAG k).length = 7 + 3 * k ∧
    checkCost (iterSqDAG k) ≤ 56 * (k + 1) ∧
    Transport3 (iterSqA k) (.gen 0) (iterSqB k) ∧
    (evalWord (iterSqA k)).length = 2 ^ k := by
  have h := iterSqBuild_inv k
  rcases h with ⟨hvalid, _, hpsize, hssize, _, _, hsid, hR, hresA, hresB, ⟨rLast, hlast⟩⟩
  have hlen : (iterSqDAG k).length = 7 + 3 * k := by
    unfold iterSqDAG CertDAG.length; omega
  have hcost : checkCost (iterSqDAG k) ≤ 56 * (k + 1) := by
    have hc := checkCertDAG_cost_linear (iterSqDAG k)
    omega
  have hsem : Transport3 (iterSqA k) (.gen 0) (iterSqB k) := by
    have hs := checkCertDAG_sound hvalid (iterSqBuild k).stepId hsid _ hlast
    simp only [holdsJudgment, hR, hresA, hresB] at hs
    exact hs
  exact ⟨hvalid, hlen, hcost, hsem, iterSqA_unfolded_len k⟩

/-! ### 6.4 General Mid-Inserted Squaring Theorem (`A_{i+1} = A_i * C_i * A_i`) -/

/-- Abstract mid-inserted squaring recurrence (`Comm4_Sq` / `SqAltF0F1` pattern):
    `A_{i+1} = (A_i * C_i) * A_i`, `B_{i+1} = (B_i * D_i) * B_i`. -/
def midSqRec (base : Term) (mids : Nat → Term) : Nat → Term
  | 0 => base
  | k + 1 => .mul (.mul (midSqRec base mids k) (mids k)) (midSqRec base mids k)

/-- **General Abstract Mid-Inserted Squaring Theorem:**
    For ANY `A0 B0 R : Term` and ANY mid-insertion sequences `C D : Nat → Term`,
    if `A0 * R = R * B0` and `∀ i, C i * R = R * D i`, then `∀ k, A_k * R = R * B_k`. -/
theorem general_mid_inserted_squaring {A0 B0 R : Term} {C D : Nat → Term}
    (hBase : Transport3 A0 R B0)
    (hMid : ∀ i, Transport3 (C i) R (D i)) (k : Nat) :
    Transport3 (midSqRec A0 C k) R (midSqRec B0 D k) := by
  induction k with
  | zero => exact hBase
  | succ k ih =>
    exact transport3_mul (transport3_mul ih (hMid k)) ih

/-- Concrete mid-inserted squaring terms parameterized by an arbitrary list of shift offsets
    `mids : List Nat` (inserting `C_i = x_{m+1}`, `D_i = x_{m+2}` at each step). -/
def midSqA : List Nat → Term
  | [] => .gen 1
  | m :: rest => .mul (.mul (midSqA rest) (.gen (m + 1))) (midSqA rest)

def midSqB : List Nat → Term
  | [] => .gen 2
  | m :: rest => .mul (.mul (midSqB rest) (.gen (m + 2))) (midSqB rest)

/-- Unfolded word length of `midSqA mids` is EXACTLY `2 ^ (mids.length + 1) - 1 ≥ 2 ^ mids.length`! -/
theorem midSqA_unfolded_len (mids : List Nat) :
    (evalWord (midSqA mids)).length = 2 ^ (mids.length + 1) - 1 := by
  induction mids with
  | nil => rfl
  | cons m rest ih =>
    have hpos : 1 ≤ 2 ^ (rest.length + 1) := Nat.pow_pos (by decide : 0 < 2)
    simp only [midSqA, evalWord, List.length_append, List.length_cons, List.length_nil, ih]
    rw [Nat.pow_succ]
    omega

/-- One mid-inserted squaring step in `CertDAG`:
    appends 8 shared `ExprNode`s and 4 proof steps (`thompsonShift`, `transport3OfGroupEq`,
    `transport3Mul`, `transport3Mul`). -/
def midSqStep (m : Nat) (st : SqBuilderState) : SqBuilderState :=
  let base := st.dag.pool.size
  let idC    := base       -- C = x_{m+1}
  let idD    := base + 1   -- D = x_{m+2}
  let idCR   := base + 2   -- C * R
  let idRD   := base + 3   -- R * D
  let idAC   := base + 4   -- A * C
  let idACA  := base + 5   -- (A * C) * A
  let idBD   := base + 6   -- B * D
  let idBDB  := base + 7   -- (B * D) * B
  let p1 := st.dag.pool.push (.gen (m + 1))
  let p2 := p1.push (.gen (m + 2))
  let p3 := p2.push (.mul idC 1)
  let p4 := p3.push (.mul 1 idD)
  let p5 := p4.push (.mul st.idA idC)
  let p6 := p5.push (.mul idAC st.idA)
  let p7 := p6.push (.mul st.idB idD)
  let p8 := p7.push (.mul idBD st.idB)
  let sbase := st.dag.steps.size
  let s1 := st.dag.steps.push ⟨.groupEq idCR idRD, .thompsonShift⟩
  let s2 := s1.push ⟨.transport3 idC 1 idD, .transport3OfGroupEq sbase⟩
  let s3 := s2.push ⟨.transport3 idAC 1 idBD, .transport3Mul st.stepId (sbase + 1)⟩
  let s4 := s3.push ⟨.transport3 idACA 1 idBDB, .transport3Mul (sbase + 2) st.stepId⟩
  { dag := ⟨p8, s4⟩, idA := idACA, idB := idBDB, stepId := sbase + 3 }

/-- Construct the $O(k)$-size `CertDAG` state for mid-inserted squaring along `mids`. -/
def midSqBuild : List Nat → SqBuilderState
  | [] => iterSqBase
  | m :: rest => midSqStep m (midSqBuild rest)

/-- The explicit $O(k)$-size `CertDAG` witnessing `midSqA mids * x_0 = x_0 * midSqB mids`. -/
def midSqDAG (mids : List Nat) : CertDAG :=
  (midSqBuild mids).dag

private theorem midSqBuild_inv (mids : List Nat) :
    let st := midSqBuild mids
    checkCertDAG st.dag = true ∧
    (∀ j, j < st.dag.steps.size → ∀ cs, st.dag.steps[j]? = some cs → IsCoreTransportRule cs.rule) ∧
    st.dag.pool.size = 5 + 8 * mids.length ∧
    st.dag.steps.size = 2 + 4 * mids.length ∧
    st.idA < st.dag.pool.size ∧
    st.idB < st.dag.pool.size ∧
    st.stepId < st.dag.steps.size ∧
    resolveExpr st.dag.pool 1 = .gen 0 ∧
    resolveExpr st.dag.pool st.idA = midSqA mids ∧
    resolveExpr st.dag.pool st.idB = midSqB mids ∧
    ∃ r, st.dag.steps[st.stepId]? = some ⟨.transport3 st.idA 1 st.idB, r⟩ := by
  induction mids with
  | nil =>
    refine ⟨by decide, ?_, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl,
      ⟨.transport3OfGroupEq 0, rfl⟩⟩
    intro j hj cs hget
    have hj2 : j = 0 ∨ j = 1 := by simp [midSqBuild, iterSqBase] at hj; omega
    rcases hj2 with rfl | rfl <;> simp [midSqBuild, iterSqBase] at hget <;>
      subst hget <;> trivial
  | cons m rest ih =>
    rcases ih with ⟨hvalid, hcore, hpsize, hssize, hidA, hidB, hsid, hR, hresA, hresB, ⟨rLast, hlast⟩⟩
    simp only [checkCertDAG, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hwf0, hsteps0⟩
    generalize hstEq : midSqBuild rest = st at hwf0 hsteps0 hcore hpsize hssize hidA hidB hsid hR hresA hresB hlast
    let base := st.dag.pool.size
    let p1 := st.dag.pool.push (.gen (m + 1))
    let p2 := p1.push (.gen (m + 2))
    let p3 := p2.push (.mul base 1)
    let p4 := p3.push (.mul 1 (base + 1))
    let p5 := p4.push (.mul st.idA base)
    let p6 := p5.push (.mul (base + 4) st.idA)
    let p7 := p6.push (.mul st.idB (base + 1))
    let p8 := p7.push (.mul (base + 6) st.idB)
    have hbase_eq : base = st.dag.pool.size := rfl
    have hp1sz : p1.size = base + 1 := Array.size_push ..
    have hp2sz : p2.size = base + 2 := by rw [Array.size_push, hp1sz]
    have hp3sz : p3.size = base + 3 := by rw [Array.size_push, hp2sz]
    have hp4sz : p4.size = base + 4 := by rw [Array.size_push, hp3sz]
    have hp5sz : p5.size = base + 5 := by rw [Array.size_push, hp4sz]
    have hp6sz : p6.size = base + 6 := by rw [Array.size_push, hp5sz]
    have hp7sz : p7.size = base + 7 := by rw [Array.size_push, hp6sz]
    have hp8sz : p8.size = base + 8 := by rw [Array.size_push, hp7sz]
    have hwf1 : checkPoolWf p1 = true := checkPoolWf_push hwf0 rfl
    have hwf2 : checkPoolWf p2 = true := checkPoolWf_push hwf1 rfl
    have hwf3 : checkPoolWf p3 = true := checkPoolWf_push hwf2 (by
      simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp2sz]
      exact ⟨by change (_ : Nat) < _; omega, by change (_ : Nat) < _; omega⟩)
    have hwf4 : checkPoolWf p4 = true := checkPoolWf_push hwf3 (by
      simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp3sz]
      exact ⟨by change (_ : Nat) < _; omega, by change (_ : Nat) < _; omega⟩)
    have hwf5 : checkPoolWf p5 = true := checkPoolWf_push hwf4 (by
      simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp4sz]
      exact ⟨Nat.lt_of_lt_of_le hidA (by omega), by change (_ : Nat) < _; omega⟩)
    have hwf6 : checkPoolWf p6 = true := checkPoolWf_push hwf5 (by
      simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp5sz]
      exact ⟨by change (_ : Nat) < _; omega, Nat.lt_of_lt_of_le hidA (by omega)⟩)
    have hwf7 : checkPoolWf p7 = true := checkPoolWf_push hwf6 (by
      simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp6sz]
      exact ⟨Nat.lt_of_lt_of_le hidB (by omega), by change (_ : Nat) < _; omega⟩)
    have hwf8 : checkPoolWf p8 = true := checkPoolWf_push hwf7 (by
      simp only [checkNodeWf, Bool.and_eq_true, decide_eq_true_eq, hp7sz]
      exact ⟨by change (_ : Nat) < _; omega, Nat.lt_of_lt_of_le hidB (by omega)⟩)
    have hst8 : checkSteps p8 st.dag.steps = true := by
      have h1 : checkSteps p1 st.dag.steps = true := checkStepsRange_pushNode_core hcore hsteps0
      have h2 : checkSteps p2 st.dag.steps = true := checkStepsRange_pushNode_core hcore h1
      have h3 : checkSteps p3 st.dag.steps = true := checkStepsRange_pushNode_core hcore h2
      have h4 : checkSteps p4 st.dag.steps = true := checkStepsRange_pushNode_core hcore h3
      have h5 : checkSteps p5 st.dag.steps = true := checkStepsRange_pushNode_core hcore h4
      have h6 : checkSteps p6 st.dag.steps = true := checkStepsRange_pushNode_core hcore h5
      have h7 : checkSteps p7 st.dag.steps = true := checkStepsRange_pushNode_core hcore h6
      exact checkStepsRange_pushNode_core hcore h7
    -- Node lookups in `p8`
    have hget1_base : st.dag.pool[1]? = some (.gen 0) := by
      have h1lt : 1 < st.dag.pool.size := by omega
      rcases checkPoolRange_elem hwf0 h1lt with ⟨n1, hg1, _⟩
      cases n1 with
      | gen k =>
        have hk := resolveExpr_eq_gen hg1
        rw [hR] at hk; injection hk with hk0; subst hk0; exact hg1
      | id => rw [resolveExpr_eq_id hg1] at hR; cases hR
      | invGen _ => rw [resolveExpr_eq_invGen hg1] at hR; cases hR
      | mul _ _ => rw [resolveExpr_eq_mul hwf0 hg1] at hR; cases hR
      | inv _ => rw [resolveExpr_eq_inv hwf0 hg1] at hR; cases hR
      | pow _ _ => rw [resolveExpr_eq_pow hwf0 hg1] at hR; cases hR
      | lift _ _ => rw [resolveExpr_eq_lift hwf0 hg1] at hR; cases hR
    have hget1 : p8[1]? = some (.gen 0) := by
      exact getElem?_some_push (getElem?_some_push (getElem?_some_push (getElem?_some_push
        (getElem?_some_push (getElem?_some_push (getElem?_some_push
          (getElem?_some_push hget1_base _) _) _) _) _) _) _) _
    have hgetC : p8[base]? = some (.gen (m + 1)) := by
      have h0 : p1[base]? = some (.gen (m + 1)) := by rw [hbase_eq]; exact Array.getElem?_push_eq
      exact getElem?_some_push (getElem?_some_push (getElem?_some_push (getElem?_some_push
        (getElem?_some_push (getElem?_some_push (getElem?_some_push h0 _) _) _) _) _) _) _
    have hgetD : p8[base + 1]? = some (.gen (m + 2)) := by
      have h0 : p2[base + 1]? = some (.gen (m + 2)) := by rw [← hp1sz]; exact Array.getElem?_push_eq
      exact getElem?_some_push (getElem?_some_push (getElem?_some_push (getElem?_some_push
        (getElem?_some_push (getElem?_some_push h0 _) _) _) _) _) _
    have hgetCR : p8[base + 2]? = some (.mul base 1) := by
      have h0 : p3[base + 2]? = some (.mul base 1) := by rw [← hp2sz]; exact Array.getElem?_push_eq
      exact getElem?_some_push (getElem?_some_push (getElem?_some_push (getElem?_some_push
        (getElem?_some_push h0 _) _) _) _) _
    have hgetRD : p8[base + 3]? = some (.mul 1 (base + 1)) := by
      have h0 : p4[base + 3]? = some (.mul 1 (base + 1)) := by rw [← hp3sz]; exact Array.getElem?_push_eq
      exact getElem?_some_push (getElem?_some_push (getElem?_some_push (getElem?_some_push h0 _) _) _) _
    have hgetAC : p8[base + 4]? = some (.mul st.idA base) := by
      have h0 : p5[base + 4]? = some (.mul st.idA base) := by rw [← hp4sz]; exact Array.getElem?_push_eq
      exact getElem?_some_push (getElem?_some_push (getElem?_some_push h0 _) _) _
    have hgetACA : p8[base + 5]? = some (.mul (base + 4) st.idA) := by
      have h0 : p6[base + 5]? = some (.mul (base + 4) st.idA) := by rw [← hp5sz]; exact Array.getElem?_push_eq
      exact getElem?_some_push (getElem?_some_push h0 _) _
    have hgetBD : p8[base + 6]? = some (.mul st.idB (base + 1)) := by
      have h0 : p7[base + 6]? = some (.mul st.idB (base + 1)) := by rw [← hp6sz]; exact Array.getElem?_push_eq
      exact getElem?_some_push h0 _
    have hgetBDB : p8[base + 7]? = some (.mul (base + 6) st.idB) := by
      rw [← hp7sz]; exact Array.getElem?_push_eq
    -- Step verification chain
    let sbase := st.dag.steps.size
    let s1 := st.dag.steps.push ⟨.groupEq (base + 2) (base + 3), .thompsonShift⟩
    let s2 := s1.push ⟨.transport3 base 1 (base + 1), .transport3OfGroupEq sbase⟩
    let s3 := s2.push ⟨.transport3 (base + 4) 1 (base + 6), .transport3Mul st.stepId (sbase + 1)⟩
    let s4 := s3.push ⟨.transport3 (base + 5) 1 (base + 7), .transport3Mul (sbase + 2) st.stepId⟩
    have hsbase_eq : sbase = st.dag.steps.size := rfl
    have hs1sz : s1.size = sbase + 1 := Array.size_push ..
    have hs2sz : s2.size = sbase + 2 := by rw [Array.size_push, hs1sz]
    have hs3sz : s3.size = sbase + 3 := by rw [Array.size_push, hs2sz]
    have hs4sz : s4.size = sbase + 4 := by rw [Array.size_push, hs3sz]
    have hchk1 : checkStep p8 st.dag.steps sbase ⟨.groupEq (base + 2) (base + 3), .thompsonShift⟩ = true := by
      simp [checkStep, hgetCR, hgetRD, hgetC, hgetD, hget1]
    have hsteps_s1 : checkSteps p8 s1 = true := checkSteps_pushStep hst8 hchk1
    have hchk2 : checkStep p8 s1 s1.size ⟨.transport3 base 1 (base + 1), .transport3OfGroupEq sbase⟩ = true := by
      have hgs1 : s1[sbase]? = some ⟨.groupEq (base + 2) (base + 3), .thompsonShift⟩ := by
        rw [hsbase_eq]; exact Array.getElem?_push_eq
      have hgp : getPrior s1 s1.size sbase = some (.groupEq (base + 2) (base + 3)) := by
        unfold getPrior; rw [if_pos (by omega), hgs1]
      simp [checkStep, hgp, isNode, hgetCR, hgetRD]
    have hsteps_s2 : checkSteps p8 s2 = true := checkSteps_pushStep hsteps_s1 hchk2
    have hchk3 : checkStep p8 s2 s2.size ⟨.transport3 (base + 4) 1 (base + 6), .transport3Mul st.stepId (sbase + 1)⟩ = true := by
      have hgA : s2[st.stepId]? = some ⟨.transport3 st.idA 1 st.idB, rLast⟩ := by
        have h1 := getElem?_some_push hlast ⟨.groupEq (base + 2) (base + 3), .thompsonShift⟩
        exact getElem?_some_push h1 _
      have hgC : s2[sbase + 1]? = some ⟨.transport3 base 1 (base + 1), .transport3OfGroupEq sbase⟩ := by
        rw [← hs1sz]; exact Array.getElem?_push_eq
      have hgpA : getPrior s2 s2.size st.stepId = some (.transport3 st.idA 1 st.idB) := by
        unfold getPrior; rw [if_pos (by rw [hs2sz]; exact Nat.lt_of_lt_of_le hsid (by omega)), hgA]
      have hgpC : getPrior s2 s2.size (sbase + 1) = some (.transport3 base 1 (base + 1)) := by
        unfold getPrior; rw [if_pos (by rw [hs2sz]; omega), hgC]
      simp [checkStep, hgpA, hgpC, isNode, hgetAC, hgetBD]
    have hsteps_s3 : checkSteps p8 s3 = true := checkSteps_pushStep hsteps_s2 hchk3
    have hchk4 : checkStep p8 s3 s3.size ⟨.transport3 (base + 5) 1 (base + 7), .transport3Mul (sbase + 2) st.stepId⟩ = true := by
      have hgA : s3[st.stepId]? = some ⟨.transport3 st.idA 1 st.idB, rLast⟩ := by
        exact getElem?_some_push (getElem?_some_push (getElem?_some_push hlast _) _) _
      have hgAC : s3[sbase + 2]? = some ⟨.transport3 (base + 4) 1 (base + 6), .transport3Mul st.stepId (sbase + 1)⟩ := by
        rw [← hs2sz]; exact Array.getElem?_push_eq
      have hgpA : getPrior s3 s3.size st.stepId = some (.transport3 st.idA 1 st.idB) := by
        unfold getPrior; rw [if_pos (by rw [hs3sz]; exact Nat.lt_of_lt_of_le hsid (by omega)), hgA]
      have hgpAC : getPrior s3 s3.size (sbase + 2) = some (.transport3 (base + 4) 1 (base + 6)) := by
        unfold getPrior; rw [if_pos (by rw [hs3sz]; omega), hgAC]
      simp [checkStep, hgpA, hgpAC, isNode, hgetACA, hgetBDB]
    have hsteps_s4 : checkSteps p8 s4 = true := checkSteps_pushStep hsteps_s3 hchk4
    -- Resolve expressions in `p8`
    have hres_pres : ∀ id, id < base → resolveExpr p8 id = resolveExpr st.dag.pool id := by
      intro id hid
      rw [resolveExpr_push_lt hwf7 (by rw [hp7sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf6 (by rw [hp6sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf5 (by rw [hp5sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf4 (by rw [hp4sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf3 (by rw [hp3sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf2 (by rw [hp2sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf1 (by rw [hp1sz]; change (_ : Nat) < _; omega),
          resolveExpr_push_lt hwf0 hid]
    have hresR8 : resolveExpr p8 1 = .gen 0 := by rw [hres_pres 1 (by omega), hR]
    have hresA8 : resolveExpr p8 st.idA = midSqA rest := by rw [hres_pres st.idA hidA, hresA]
    have hresB8 : resolveExpr p8 st.idB = midSqB rest := by rw [hres_pres st.idB hidB, hresB]
    have hresACA : resolveExpr p8 (base + 5) = midSqA (m :: rest) := by
      rw [resolveExpr_eq_mul hwf8 hgetACA, resolveExpr_eq_mul hwf8 hgetAC,
          resolveExpr_eq_gen hgetC, hresA8]; rfl
    have hresBDB : resolveExpr p8 (base + 7) = midSqB (m :: rest) := by
      rw [resolveExpr_eq_mul hwf8 hgetBDB, resolveExpr_eq_mul hwf8 hgetBD,
          resolveExpr_eq_gen hgetD, hresB8]; rfl
    simp only [midSqBuild, hstEq, midSqStep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hresR8, hresACA, hresBDB, ?_⟩
    · simp only [checkCertDAG, Bool.and_eq_true]
      exact ⟨hwf8, hsteps_s4⟩
    · intro j hj cs hget
      change j < s4.size at hj
      change s4[j]? = some cs at hget
      by_cases h0 : j < sbase
      · have h1 : s4[j]? = st.dag.steps[j]? := by
          rw [array_getElem?_push_lt s3 _ (by omega),
              array_getElem?_push_lt s2 _ (by omega),
              array_getElem?_push_lt s1 _ (by omega),
              array_getElem?_push_lt st.dag.steps _ h0]
        rw [h1] at hget
        exact hcore j h0 cs hget
      · have hcases : j = sbase ∨ j = sbase + 1 ∨ j = sbase + 2 ∨ j = sbase + 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · have heq : s4[sbase]? = some ⟨.groupEq (base + 2) (base + 3), .thompsonShift⟩ := by
            have h1 : s1[sbase]? = some ⟨.groupEq (base + 2) (base + 3), .thompsonShift⟩ := by
              rw [hsbase_eq]; exact Array.getElem?_push_eq
            exact getElem?_some_push (getElem?_some_push (getElem?_some_push h1 _) _) _
          rw [heq] at hget; injection hget with hcs; subst hcs; trivial
        · have heq : s4[sbase + 1]? = some ⟨.transport3 base 1 (base + 1), .transport3OfGroupEq sbase⟩ := by
            have h1 : s2[sbase + 1]? = some ⟨.transport3 base 1 (base + 1), .transport3OfGroupEq sbase⟩ := by
              rw [← hs1sz]; exact Array.getElem?_push_eq
            exact getElem?_some_push (getElem?_some_push h1 _) _
          rw [heq] at hget; injection hget with hcs; subst hcs; trivial
        · have heq : s4[sbase + 2]? = some ⟨.transport3 (base + 4) 1 (base + 6), .transport3Mul st.stepId (sbase + 1)⟩ := by
            have h1 : s3[sbase + 2]? = some ⟨.transport3 (base + 4) 1 (base + 6), .transport3Mul st.stepId (sbase + 1)⟩ := by
              rw [← hs2sz]; exact Array.getElem?_push_eq
            exact getElem?_some_push h1 _
          rw [heq] at hget; injection hget with hcs; subst hcs; trivial
        · have heq : s4[sbase + 3]? = some ⟨.transport3 (base + 5) 1 (base + 7), .transport3Mul (sbase + 2) st.stepId⟩ := by
            rw [← hs3sz]; exact Array.getElem?_push_eq
          rw [heq] at hget; injection hget with hcs; subst hcs; trivial
    · change p8.size = 5 + 8 * (m :: rest).length; simp only [List.length_cons]; omega
    · change s4.size = 2 + 4 * (m :: rest).length; simp only [List.length_cons]; omega
    · change base + 5 < p8.size; omega
    · change base + 7 < p8.size; omega
    · change sbase + 3 < s4.size; omega
    · exact ⟨.transport3Mul (sbase + 2) st.stepId, by rw [← hs3sz]; exact Array.getElem?_push_eq⟩

/-- **Mid-Inserted Squaring Family Theorem (`mid_inserted_squaring_family_theorem`):**
    For EVERY list of mid-insertions `mids : List Nat` (matching `Comm4_Sq` / `SqAltF0F1`),
    `midSqDAG mids`:
    1. Passes `checkCertDAG` (`= true`),
    2. Has exact linear DAG size `7 + 12 * mids.length ≤ 12 * (mids.length + 1)` and RAM cost `≤ 96 * (mids.length + 1)`,
    3. Semantically proves `Transport3 (midSqA mids) x_0 (midSqB mids)` via `checkCertDAG_sound`,
    4. While the unfolded word `evalWord (midSqA mids)` has exponential length `2 ^ (mids.length + 1) - 1 ≥ 2 ^ mids.length`! -/
theorem mid_inserted_squaring_family_theorem (mids : List Nat) :
    checkCertDAG (midSqDAG mids) = true ∧
    (midSqDAG mids).length = 7 + 12 * mids.length ∧
    checkCost (midSqDAG mids) ≤ 96 * (mids.length + 1) ∧
    Transport3 (midSqA mids) (.gen 0) (midSqB mids) ∧
    (evalWord (midSqA mids)).length = 2 ^ (mids.length + 1) - 1 ∧
    2 ^ mids.length ≤ (evalWord (midSqA mids)).length := by
  have h := midSqBuild_inv mids
  rcases h with ⟨hvalid, _, hpsize, hssize, _, _, hsid, hR, hresA, hresB, ⟨rLast, hlast⟩⟩
  have hlen : (midSqDAG mids).length = 7 + 12 * mids.length := by
    unfold midSqDAG CertDAG.length; omega
  have hcost : checkCost (midSqDAG mids) ≤ 96 * (mids.length + 1) := by
    have hc := checkCertDAG_cost_linear (midSqDAG mids)
    omega
  have hsem : Transport3 (midSqA mids) (.gen 0) (midSqB mids) := by
    have hs := checkCertDAG_sound hvalid (midSqBuild mids).stepId hsid _ hlast
    simp only [holdsJudgment, hR, hresA, hresB] at hs
    exact hs
  have hunf := midSqA_unfolded_len mids
  have hge : 2 ^ mids.length ≤ (evalWord (midSqA mids)).length := by
    have hpos : 1 ≤ 2 ^ mids.length := Nat.pow_pos (by decide : 0 < 2)
    rw [hunf, Nat.pow_succ]
    omega
  exact ⟨hvalid, hlen, hcost, hsem, hunf, hge⟩

end S8S10.TransportCertKernel
