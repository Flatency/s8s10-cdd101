/-!
# Pure-$F^+$ Reachable Bit-SLP Subclass (`S3`), Zero-Blowup `S0 ↪ S1` Realizability,
# Bounded-Residual `Transport` Near-Linear Bounds, and `S1` vs `S4` Separation
# Sprint 25 Track 25C (Upper Bound U3) — Candidate 101 (`s8s10-cdd101`)

Standalone `Init`-only Lean 4.24.0 formalization (0 `sorry`, 0 custom axioms, 0 `native_decide`).

## Contents
1. **Part 1 — Thompson-$F$ / `Pure-F+` Dyadic Action & `S3` Prefix-Code Residual Algebra**:
   - Concrete complemented dyadic stream points `CanonPoint`, exact bijective generators
     `evalStepFwd` ($x_m$) and `evalStepBwd` ($x_m^{-1}$), inverse laws, and `Lift` equivariance.
   - Formalizes `Pure-F+` affine prefix-code trajectories `FPlusTraj` (`S3`):
     * `traj_prefix_invariance`: dyadic prefix-code homomorphism preserving arbitrary suffixes.
     * `traj_compose_push_dominated` & `traj_compose_pop_dominated`: **Affine Residual Closure
       under `Compose`** (front-only prefix/pop algebra, zero interior slicing).
     * `traj_lift_closed`: **Slot-Equivariant Residual Closure under `Lift`** (zero new bit residuals).
     * `traj_pow_periodic_closed` & `periodic_transport_o1`: **Exact Periodic Residual Closure
       under `Pow`** and $O(1)$ periodic `Transport` collapse for arbitrary exponents $m$.

2. **Part 2 — Exact `S0 ↪ S1` (`BinarySLP → Pure-F+ DAG`) Zero-Blowup Realizability Theorem**:
   - Formalizes `BinarySLP` and unrestricted `Pure-F+` expression DAGs `FPlusDAG`
     (`id | gen | invGen | cat | inv | lift | pow`), proving full bijectivity (`evalDAG_inv_pair`).
   - Constructs `compileSLPToFPlus : BinarySLP → FPlusDAG` via the slot-1 faithful monoid
     homomorphism `0 ↦ x_1^{-1}`, `1 ↦ x_0 · x_1^{-1}`, `A · B ↦ R_B · R_A`.
   - Proves exact size `g.size + 2`, well-formedness, bit-exact semantic fidelity
     (`compileSLPToFPlus_sound`), and exact fixed-point equality reduction in `g.size + 4`
     nodes (`compileSLPEqToFPlus_fixed_point_iff`) — establishing that unrestricted `Pure-F+`
     (`S1`) realizes EVERY `S0` binary SLP (including Sprint 24A's `PhaseShiftedCrossCut(m)`).

3. **Part 3 — Bounded-Residual `Transport` Soundness & Near-Linear Bounds**:
   - Formalizes memoized zero-slicing `Transport` traces (`MemoTrace`) over deduplicated state
     sets `S : List TransportState` with exact per-node residual degree `degOf S anchor u`.
   - Proves full semantic soundness (`memo_trace_sound`, `memo_trace_root_eq`).
   - Proves `bounded_degree_state_count` (`|S| ≤ N * D_res`), `spine_plus_wrapper_state_count`
     (`|S| ≤ L_s * D_s + N * D_w`), `bounded_residual_transport_near_linear`
     (`totalWork ≤ (N * D_res) * (3 + C_leaf * (Nat.log2 N + 1))` = `O((N · D_res) log N)`),
     `bounded_total_residual_transport_polylog`, and `mechanism_b_spine_wrapper_near_linear`
     (`O(N log N)` whenever `(log2 N + 1)^2 ≤ N`, matching UTLC Mechanism B).

4. **Part 4 — Constructive `S1` $\Omega(g^2)$ Separation Witness & `S1 → S4` UTLC Dichotomy**:
   - Constructs the explicit `O(k)`-size binary SLP `phaseGridSLP k` (size `7 * k - 1`,
     compiled via `compileSLPToFPlus` into a `Pure-F+` DAG of exact size `7 * k + 1` with
     semantic equality fixed-point in `7 * k + 3` nodes) that visits a `Nodup` list of
     **exact `k * k = Ω(g^2)`** pairwise-distinct reachable `(u, v, Δ)` zero-slicing `Transport`
     states (`pure_fplus_s1_omega_g2_witness`), formally separating unrestricted `S1` from
     bounded-residual `S3`.
   - Formalizes the three-branch `S1 → S4` closed-UTLC dichotomy (`s4_utlc_dichotomy_bypasses_g2`):
     (i) observable unfolding tax (`2^m ≤ u ⟹ m^2 ≤ (log2 u)^2`),
     (ii) `dc = 0` pure-gauge collapse (`0` non-trivial residuals via `ptrHit`), and
     (iii) Mechanism B Rank-2 squaring (`(log2 N + 1)^2 ≤ N ⟹ O(N log N)` total work).
-/

namespace S8S10.FPlusReachableSLPBounds

-- ============================================================================
-- Helper arithmetic & list lemmas (Init-only, zero external dependencies)
-- ============================================================================

def repeatBits (w : List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => w ++ repeatBits w n

theorem repeatBits_length (w : List Bool) :
    ∀ n : Nat, (repeatBits w n).length = n * w.length
  | 0 => by simp [repeatBits]
  | n + 1 => by
    simp [repeatBits, repeatBits_length w n, Nat.succ_mul, Nat.add_comm]

theorem repeatBits_add (w : List Bool) :
    ∀ a b : Nat, repeatBits w (a + b) = repeatBits w a ++ repeatBits w b
  | 0, b => by simp [repeatBits]
  | a + 1, b => by
    rw [Nat.succ_add]
    simp [repeatBits, repeatBits_add w a b, List.append_assoc]

theorem repeatBits_succ_right (w : List Bool) (n : Nat) :
    repeatBits w (n + 1) = repeatBits w n ++ w := by
  have h := repeatBits_add w n 1
  simp only [repeatBits, List.append_nil] at h
  exact h

theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  intro n
  suffices ∀ k m, m < k → P m from this (n + 1) n (Nat.lt_succ_self n)
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    exact h m (fun j hj => ih j (by omega))

theorem nat_pow_le_pow_right {b : Nat} (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) :
    b ^ m ≤ b ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hb))

theorem nat_log2_zero : Nat.log2 0 = 0 := by decide

theorem log2_ge_of_pow2_le {n k : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  by_cases hle : k ≤ Nat.log2 n
  · exact hle
  · exfalso
    have hgt : Nat.log2 n < k := Nat.lt_of_not_ge hle
    have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := nat_pow_le_pow_right (by decide) hgt
    omega

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    rw [nat_log2_zero]
    exact Nat.zero_le _
  · by_cases hle : Nat.log2 a ≤ Nat.log2 b
    · exact hle
    · exfalso
      have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_ge hle
      have h1 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have h2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        nat_pow_le_pow_right (by decide) hgt
      have h3 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      omega

-- ============================================================================
-- Part 1: Thompson-F / Pure-F+ Dyadic Action & S3 Prefix-Code Residual Algebra
-- ============================================================================

/-- Strip trailing `true` bits (`stk · 1^∞` canonical complemented dyadic stream). -/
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

theorem canon_append_of_ne_nil (u : List Bool) {v : List Bool}
    (hv : stripOnes v = v) (hne : v ≠ []) :
    stripOnes (u ++ v) = u ++ v := by
  induction u with
  | nil => exact hv
  | cons b bs ih =>
    cases b
    · exact canon_cons_false ih
    · apply canon_cons_true_of_ne_nil ih
      intro hnil
      have hlen : (bs ++ v).length = 0 := by rw [hnil]; rfl
      rw [List.length_append] at hlen
      cases v with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen

/-- Canonical complemented dyadic point `Ψ(slot, stk · 1^∞) ∈ (slot, slot + 1]`. -/
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPoint.ext {x y : CanonPoint} (hslot : x.slot = y.slot) (hstk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hslot hstk; subst hslot; subst hstk; rfl

/-- Standard sentinel point `(1, "0")` (`slot = 1`, `stk = [false]`). -/
def sentinelPt : CanonPoint := ⟨1, [false], rfl⟩

/-- Exact total action of Thompson-$F$ generator $x_m$ on `CanonPoint`. -/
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

/-- Exact total action of inverse Thompson-$F$ generator $x_m^{-1}$ on `CanonPoint`. -/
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
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepFwd, h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by simp [evalStepFwd]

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
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepBwd, h]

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

/-- Slot-shift (`Lift(d, f)`) operator on `CanonPoint → CanonPoint`. -/
def liftAct (d : Nat) (f : CanonPoint → CanonPoint) (p : CanonPoint) : CanonPoint :=
  if p.slot < d then p
  else
    let y := f ⟨p.slot - d, p.stk, p.canon⟩
    ⟨y.slot + d, y.stk, y.canon⟩

theorem liftAct_congr (d : Nat) {f g : CanonPoint → CanonPoint}
    (h : ∀ q, f q = g q) (p : CanonPoint) :
    liftAct d f p = liftAct d g p := by
  unfold liftAct
  by_cases hd : p.slot < d
  · simp [hd]
  · simp only [hd, ↓reduceIte, h]

theorem liftAct_inv (d : Nat) {f g : CanonPoint → CanonPoint}
    (hfg : ∀ q, g (f q) = q) (p : CanonPoint) :
    liftAct d g (liftAct d f p) = p := by
  unfold liftAct
  by_cases hd : p.slot < d
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hnot : ¬ ((f ⟨p.slot - d, p.stk, p.canon⟩).slot + d < d) := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : (f ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d =
        (f ⟨p.slot - d, p.stk, p.canon⟩).slot := by omega
    have hq : (⟨(f ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d,
        (f ⟨p.slot - d, p.stk, p.canon⟩).stk,
        (f ⟨p.slot - d, p.stk, p.canon⟩).canon⟩ : CanonPoint) =
        f ⟨p.slot - d, p.stk, p.canon⟩ :=
      CanonPoint.ext hsub rfl
    have hgf : g ⟨(f ⟨p.slot - d, p.stk, p.canon⟩).slot + d - d,
        (f ⟨p.slot - d, p.stk, p.canon⟩).stk,
        (f ⟨p.slot - d, p.stk, p.canon⟩).canon⟩ = ⟨p.slot - d, p.stk, p.canon⟩ := by
      rw [hq, hfg]
    apply CanonPoint.ext
    · simp only [hgf]; omega
    · simp only [hgf]

/-- Iterate a point map `m` times. -/
def iterFn (f : CanonPoint → CanonPoint) : Nat → CanonPoint → CanonPoint
  | 0, p => p
  | m + 1, p => iterFn f m (f p)

theorem iterFn_succ_outer (f : CanonPoint → CanonPoint) (m : Nat) (p : CanonPoint) :
    iterFn f (m + 1) p = f (iterFn f m p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => exact ih (f p)

theorem iterFn_congr {f g : CanonPoint → CanonPoint} (h : ∀ p, f p = g p)
    (m : Nat) (p : CanonPoint) :
    iterFn f m p = iterFn g m p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp only [iterFn, h, ih]

theorem iterFn_inv {f g : CanonPoint → CanonPoint}
    (hfg : ∀ q, g (f q) = q) :
    ∀ k p, iterFn g k (iterFn f k p) = p
  | 0, _ => rfl
  | k + 1, p => by
    rw [iterFn_succ_outer f k p, iterFn, hfg, iterFn_inv hfg k p]

/--
### `S3` Pure-$F^+$ Affine Prefix-Code Trajectory (`FPlusTraj`)
A dyadic cone map `(sIn, pop · tail) ↦ (sOut, push · tail)` valid for ALL canonical suffixes
`tail ≠ []` (so arbitrary prefixes `pop`, `push` remain canonical under `stripOnes`).
-/
structure FPlusTraj where
  sIn : Nat
  pop : List Bool
  sOut : Nat
  push : List Bool
  deriving DecidableEq, Repr

/-- Semantic specification: `f` implements `tr` on the dyadic cone `(tr.sIn, tr.pop · *)`. -/
def FPlusTraj.Implements (tr : FPlusTraj) (f : CanonPoint → CanonPoint) : Prop :=
  ∀ (tail : List Bool) (ht : stripOnes tail = tail) (hne : tail ≠ []),
    f ⟨tr.sIn, tr.pop ++ tail, canon_append_of_ne_nil tr.pop ht hne⟩ =
      ⟨tr.sOut, tr.push ++ tail, canon_append_of_ne_nil tr.push ht hne⟩

/--
**Theorem 1.1 (`traj_prefix_invariance`)**:
Every `Pure-F+` trajectory acts as a dyadic prefix-code homomorphism: changing the suffix `tail`
changes the output strictly by replacing the suffix while keeping `(pop, push)` invariant.
-/
theorem traj_prefix_invariance {tr : FPlusTraj} {f : CanonPoint → CanonPoint}
    (hf : tr.Implements f)
    (tail : List Bool) (ht : stripOnes tail = tail) (hne : tail ≠ []) :
    (f ⟨tr.sIn, tr.pop ++ tail, canon_append_of_ne_nil tr.pop ht hne⟩).slot = tr.sOut ∧
    (f ⟨tr.sIn, tr.pop ++ tail, canon_append_of_ne_nil tr.pop ht hne⟩).stk = tr.push ++ tail := by
  rw [hf tail ht hne]
  exact ⟨rfl, rfl⟩

/--
**Theorem 1.2A (`traj_compose_push_dominated`) — Affine Residual Closure under `Compose` (Push Case)**:
If `tr1 = (s0, p1 → s1, q1)` and `tr2 = (s1, p2 → s2, q2)` with `q1 = p2 ++ r`, then
`g ∘ f` implements `(s0, p1 → s2, q2 ++ r)` — front-only prefix update, zero interior slicing.
-/
theorem traj_compose_push_dominated {tr1 tr2 : FPlusTraj} {f g : CanonPoint → CanonPoint}
    {r : List Bool}
    (hf : tr1.Implements f) (hg : tr2.Implements g)
    (hs : tr1.sOut = tr2.sIn)
    (hpref : tr1.push = tr2.pop ++ r) :
    FPlusTraj.Implements ⟨tr1.sIn, tr1.pop, tr2.sOut, tr2.push ++ r⟩ (fun p => g (f p)) := by
  intro tail ht hne
  dsimp only
  have h1 := hf tail ht hne
  rw [h1]
  have hr_ne : r ++ tail ≠ [] := by
    intro hnil
    have hlen : (r ++ tail).length = 0 := by rw [hnil]; rfl
    rw [List.length_append] at hlen
    cases tail with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  have hr_can : stripOnes (r ++ tail) = r ++ tail := canon_append_of_ne_nil r ht hne
  have h2 := hg (r ++ tail) hr_can hr_ne
  have hpt : (⟨tr1.sOut, tr1.push ++ tail, canon_append_of_ne_nil tr1.push ht hne⟩ : CanonPoint) =
      ⟨tr2.sIn, tr2.pop ++ (r ++ tail), canon_append_of_ne_nil tr2.pop hr_can hr_ne⟩ := by
    apply CanonPoint.ext hs
    simp [hpref, List.append_assoc]
  rw [hpt, h2]
  exact CanonPoint.ext rfl (by simp [List.append_assoc])

/--
**Theorem 1.2B (`traj_compose_pop_dominated`) — Affine Residual Closure under `Compose` (Pop Case)**:
If `tr1 = (s0, p1 → s1, q1)` and `tr2 = (s1, p2 → s2, q2)` with `p2 = q1 ++ r`, then
`g ∘ f` implements `(s0, p1 ++ r → s2, q2)`.
-/
theorem traj_compose_pop_dominated {tr1 tr2 : FPlusTraj} {f g : CanonPoint → CanonPoint}
    {r : List Bool}
    (hf : tr1.Implements f) (hg : tr2.Implements g)
    (hs : tr1.sOut = tr2.sIn)
    (hpref : tr2.pop = tr1.push ++ r) :
    FPlusTraj.Implements ⟨tr1.sIn, tr1.pop ++ r, tr2.sOut, tr2.push⟩ (fun p => g (f p)) := by
  intro tail ht hne
  dsimp only
  have hr_ne : r ++ tail ≠ [] := by
    intro hnil
    have hlen : (r ++ tail).length = 0 := by rw [hnil]; rfl
    rw [List.length_append] at hlen
    cases tail with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  have hr_can : stripOnes (r ++ tail) = r ++ tail := canon_append_of_ne_nil r ht hne
  have h1 := hf (r ++ tail) hr_can hr_ne
  have hpt1 : (⟨tr1.sIn, (tr1.pop ++ r) ++ tail, canon_append_of_ne_nil (tr1.pop ++ r) ht hne⟩ : CanonPoint) =
      ⟨tr1.sIn, tr1.pop ++ (r ++ tail), canon_append_of_ne_nil tr1.pop hr_can hr_ne⟩ :=
    CanonPoint.ext rfl (by simp [List.append_assoc])
  rw [hpt1, h1]
  have hpt2 : (⟨tr1.sOut, tr1.push ++ (r ++ tail), canon_append_of_ne_nil tr1.push hr_can hr_ne⟩ : CanonPoint) =
      ⟨tr2.sIn, tr2.pop ++ tail, canon_append_of_ne_nil tr2.pop ht hne⟩ := by
    apply CanonPoint.ext hs
    simp [hpref, List.append_assoc]
  rw [hpt2]
  exact hg tail ht hne

/--
**Theorem 1.3 (`traj_lift_closed`) — Slot-Equivariant Residual Closure under `Lift`**:
Lifting `f` by `+d` preserves the exact `(pop, push)` bit-strings with ZERO new bit residuals.
-/
theorem traj_lift_closed (d : Nat) {tr : FPlusTraj} {f : CanonPoint → CanonPoint}
    (hf : tr.Implements f) :
    FPlusTraj.Implements ⟨tr.sIn + d, tr.pop, tr.sOut + d, tr.push⟩ (liftAct d f) := by
  intro tail ht hne
  unfold liftAct
  have hnot : ¬ (tr.sIn + d < d) := by omega
  simp only [hnot, ↓reduceIte]
  have hsub : tr.sIn + d - d = tr.sIn := by omega
  have hpt : (⟨tr.sIn + d - d, tr.pop ++ tail, canon_append_of_ne_nil tr.pop ht hne⟩ : CanonPoint) =
      ⟨tr.sIn, tr.pop ++ tail, canon_append_of_ne_nil tr.pop ht hne⟩ :=
    CanonPoint.ext hsub rfl
  rw [hpt, hf tail ht hne]

/--
**Theorem 1.4 (`traj_pow_periodic_closed`) — Exact Periodic Residual Closure under `Pow`**:
Iterating any expanding self-slot trajectory `(s, p → s, p ++ u)` `m` times yields the exact
periodic trajectory `(s, p → s, p ++ repeatBits u m)` for ALL `m : Nat`.
-/
theorem traj_pow_periodic_closed {s : Nat} {p u : List Bool} {f : CanonPoint → CanonPoint}
    (hf : FPlusTraj.Implements ⟨s, p, s, p ++ u⟩ f) :
    ∀ m : Nat,
      FPlusTraj.Implements ⟨s, p, s, p ++ repeatBits u m⟩ (iterFn f m)
  | 0 => by
    intro tail ht hne
    simp [iterFn, repeatBits]
  | m + 1 => by
    intro tail ht hne
    dsimp only
    rw [iterFn_succ_outer]
    have ih := traj_pow_periodic_closed hf m tail ht hne
    dsimp only at ih
    rw [ih]
    have hu_ne : repeatBits u m ++ tail ≠ [] := by
      intro hnil
      have hlen : (repeatBits u m ++ tail).length = 0 := by rw [hnil]; rfl
      rw [List.length_append] at hlen
      cases tail with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    have hu_can : stripOnes (repeatBits u m ++ tail) = repeatBits u m ++ tail :=
      canon_append_of_ne_nil (repeatBits u m) ht hne
    have hstep := hf (repeatBits u m ++ tail) hu_can hu_ne
    dsimp only at hstep
    have hpt : (⟨s, (p ++ repeatBits u m) ++ tail,
        canon_append_of_ne_nil (p ++ repeatBits u m) ht hne⟩ : CanonPoint) =
        ⟨s, p ++ (repeatBits u m ++ tail), canon_append_of_ne_nil p hu_can hu_ne⟩ :=
      CanonPoint.ext rfl (by simp [List.append_assoc])
    rw [hpt, hstep]
    exact CanonPoint.ext rfl (by simp [repeatBits, List.append_assoc])

/--
**Theorem 1.5 (`periodic_transport_o1`) — O(1) Periodic `Transport` Collapse (Mechanism A)**:
Whenever `u ++ r = r ++ v`, `repeatBits u m ++ r = r ++ repeatBits v m` holds for ALL `m : Nat`,
collapsing Mechanism A `Pow` orbits (`RC2^k`) to `|T| = 0` regardless of `m = 2^{\Theta(u)}`.
-/
theorem periodic_transport_o1 {u v r : List Bool} (h : u ++ r = r ++ v) :
    ∀ m : Nat, repeatBits u m ++ r = r ++ repeatBits v m
  | 0 => by simp [repeatBits]
  | m + 1 => by
    simp only [repeatBits, List.append_assoc]
    rw [periodic_transport_o1 h m, ← List.append_assoc, h, List.append_assoc]

/-- Concrete slot-1 bit-0 generator `x_1^{-1}` implements `(1, [] → 1, [false])`. -/
theorem traj_bit0_generator :
    FPlusTraj.Implements ⟨1, [], 1, [false]⟩ (evalStepBwd 1) := by
  intro tail ht _
  simpa using evalStepBwd_eq 1 tail ht

/-- Concrete slot-1 bit-1 generator `x_0 · x_1^{-1}` implements `(1, [] → 1, [true])`. -/
theorem traj_bit1_generator :
    FPlusTraj.Implements ⟨1, [], 1, [true]⟩ (fun p => evalStepBwd 1 (evalStepFwd 0 p)) := by
  intro tail ht hne
  simp only [List.nil_append]
  rw [evalStepFwd_gt (by decide : 0 < 1) tail ht]
  cases tail with
  | nil => exact absurd rfl hne
  | cons b rest =>
    rw [evalStepBwd_eq1_cons 1 b rest ht]
    rfl

-- ============================================================================
-- Part 2: Exact S0 ↪ S1 (BinarySLP → Pure-F+ DAG) Zero-Blowup Realizability
-- ============================================================================

/-- Binary Straight-Line Program rule over `{0, 1}`. -/
inductive SLPRule where
  | term (b : Bool)
  | cat (l r : Nat)
  deriving DecidableEq, Repr

structure BinarySLP where
  rules : List SLPRule
  deriving DecidableEq, Repr

def BinarySLP.size (g : BinarySLP) : Nat := g.rules.length

def BinarySLP.WellFormed (g : BinarySLP) : Prop :=
  ∀ i l r, g.rules[i]? = some (SLPRule.cat l r) → l < i ∧ r < i

def evalSLPFuel (g : BinarySLP) : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, i =>
    match g.rules[i]? with
    | none => []
    | some (.term b) => [b]
    | some (.cat l r) => evalSLPFuel g fuel l ++ evalSLPFuel g fuel r

def lenSLPFuel (g : BinarySLP) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match g.rules[i]? with
    | none => 0
    | some (.term _) => 1
    | some (.cat l r) => lenSLPFuel g fuel l + lenSLPFuel g fuel r

theorem evalSLPFuel_eq_of_gt (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ i f1 f2, i < f1 → i < f2 → evalSLPFuel g f1 i = evalSLPFuel g f2 i := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [evalSLPFuel]
        cases hr : g.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | cat l r =>
            dsimp only
            have hlr := hWF i l r hr
            rw [ih l hlr.1 f1' f2' (by omega) (by omega),
                ih r hlr.2 f1' f2' (by omega) (by omega)]

theorem lenSLPFuel_eq_of_gt (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ i f1 f2, i < f1 → i < f2 → lenSLPFuel g f1 i = lenSLPFuel g f2 i := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [lenSLPFuel]
        cases hr : g.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | cat l r =>
            dsimp only
            have hlr := hWF i l r hr
            rw [ih l hlr.1 f1' f2' (by omega) (by omega),
                ih r hlr.2 f1' f2' (by omega) (by omega)]

def evalSLP (g : BinarySLP) (_hWF : g.WellFormed) (i : Nat) : List Bool :=
  evalSLPFuel g (i + 1) i

def lenSLP (g : BinarySLP) (_hWF : g.WellFormed) (i : Nat) : Nat :=
  lenSLPFuel g (i + 1) i

theorem evalSLP_term (g : BinarySLP) (hWF : g.WellFormed) {i : Nat} {b : Bool}
    (h : g.rules[i]? = some (.term b)) : evalSLP g hWF i = [b] := by
  simp [evalSLP, evalSLPFuel, h]

theorem evalSLP_cat (g : BinarySLP) (hWF : g.WellFormed) {i l r : Nat}
    (h : g.rules[i]? = some (.cat l r)) :
    evalSLP g hWF i = evalSLP g hWF l ++ evalSLP g hWF r := by
  have hlr := hWF i l r h
  change evalSLPFuel g (i + 1) i = evalSLPFuel g (l + 1) l ++ evalSLPFuel g (r + 1) r
  conv => lhs; unfold evalSLPFuel; rw [h]
  dsimp only
  rw [evalSLPFuel_eq_of_gt g hWF l i (l + 1) hlr.1 (Nat.lt_succ_self l),
      evalSLPFuel_eq_of_gt g hWF r i (r + 1) hlr.2 (Nat.lt_succ_self r)]

theorem lenSLP_term (g : BinarySLP) (hWF : g.WellFormed) {i : Nat} {b : Bool}
    (h : g.rules[i]? = some (.term b)) : lenSLP g hWF i = 1 := by
  simp [lenSLP, lenSLPFuel, h]

theorem lenSLP_cat (g : BinarySLP) (hWF : g.WellFormed) {i l r : Nat}
    (h : g.rules[i]? = some (.cat l r)) :
    lenSLP g hWF i = lenSLP g hWF l + lenSLP g hWF r := by
  have hlr := hWF i l r h
  change lenSLPFuel g (i + 1) i = lenSLPFuel g (l + 1) l + lenSLPFuel g (r + 1) r
  conv => lhs; unfold lenSLPFuel; rw [h]
  dsimp only
  rw [lenSLPFuel_eq_of_gt g hWF l i (l + 1) hlr.1 (Nat.lt_succ_self l),
      lenSLPFuel_eq_of_gt g hWF r i (r + 1) hlr.2 (Nat.lt_succ_self r)]

theorem lenSLP_eq_length (g : BinarySLP) (hWF : g.WellFormed) (i : Nat) :
    (evalSLP g hWF i).length = lenSLP g hWF i := by
  induction i using nat_strong_ind with
  | h i ih =>
    cases h : g.rules[i]? with
    | none => simp [evalSLP, lenSLP, evalSLPFuel, lenSLPFuel, h]
    | some rule =>
      cases rule with
      | term b => rw [evalSLP_term g hWF h, lenSLP_term g hWF h]; rfl
      | cat l r =>
        have hlr := hWF i l r h
        rw [evalSLP_cat g hWF h, lenSLP_cat g hWF h, List.length_append,
            ih l hlr.1, ih r hlr.2]

/-- Unrestricted `Pure-F+` Group-Expression DAG (`S1`: `x_m`, `x_m^{-1}`, `cat`, `inv`, `lift`, `pow`). -/
inductive FPlusNode where
  | id
  | gen (m : Nat)
  | invGen (m : Nat)
  | cat (a b : Nat)     -- diagrammatic composition: apply `a` first, then `b`
  | inv (a : Nat)
  | lift (d a : Nat)
  | pow (a k : Nat)
  deriving DecidableEq, Repr

structure FPlusDAG where
  nodes : List FPlusNode
  deriving DecidableEq, Repr

def FPlusDAG.size (D : FPlusDAG) : Nat := D.nodes.length

def FPlusDAG.WellFormed (D : FPlusDAG) : Prop :=
  (∀ i a b, D.nodes[i]? = some (FPlusNode.cat a b) → a < i ∧ b < i) ∧
  (∀ i a, D.nodes[i]? = some (FPlusNode.inv a) → a < i) ∧
  (∀ i d a, D.nodes[i]? = some (FPlusNode.lift d a) → a < i) ∧
  (∀ i a k, D.nodes[i]? = some (FPlusNode.pow a k) → a < i)

/-- Fuel-based directional Thompson-$F$ evaluation of node `i`. -/
def evalDAGFuel (D : FPlusDAG) : Nat → Bool → Nat → CanonPoint → CanonPoint
  | 0, _, _, p => p
  | fuel + 1, rev, i, p =>
    match D.nodes[i]? with
    | none => p
    | some .id => p
    | some (.gen m) => if rev then evalStepBwd m p else evalStepFwd m p
    | some (.invGen m) => if rev then evalStepFwd m p else evalStepBwd m p
    | some (.cat a b) =>
      if rev then
        evalDAGFuel D fuel true a (evalDAGFuel D fuel true b p)
      else
        evalDAGFuel D fuel false b (evalDAGFuel D fuel false a p)
    | some (.inv a) => evalDAGFuel D fuel (!rev) a p
    | some (.lift d a) => liftAct d (evalDAGFuel D fuel rev a) p
    | some (.pow a k) => iterFn (evalDAGFuel D fuel rev a) k p

theorem evalDAGFuel_eq_of_gt (D : FPlusDAG) (hWF : D.WellFormed) :
    ∀ i f1 f2 rev p, i < f1 → i < f2 →
      evalDAGFuel D f1 rev i p = evalDAGFuel D f2 rev i p := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro f1 f2 rev p hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [evalDAGFuel]
        cases hn : D.nodes[i]? with
        | none => rfl
        | some nd =>
          cases nd with
          | id => rfl
          | gen m => rfl
          | invGen m => rfl
          | cat a b =>
            have hab := hWF.1 i a b hn
            cases rev
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ih a hab.1 f1' f2' false p (by omega) (by omega),
                  ih b hab.2 f1' f2' false _ (by omega) (by omega)]
            · simp only [↓reduceIte]
              rw [ih b hab.2 f1' f2' true p (by omega) (by omega),
                  ih a hab.1 f1' f2' true _ (by omega) (by omega)]
          | inv a =>
            have ha := hWF.2.1 i a hn
            exact ih a ha f1' f2' (!rev) p (by omega) (by omega)
          | lift d a =>
            have ha := hWF.2.2.1 i d a hn
            exact liftAct_congr d (fun q => ih a ha f1' f2' rev q (by omega) (by omega)) p
          | pow a k =>
            have ha := hWF.2.2.2 i a k hn
            exact iterFn_congr (fun q => ih a ha f1' f2' rev q (by omega) (by omega)) k p

def evalDAG (D : FPlusDAG) (_hWF : D.WellFormed) (i : Nat) (p : CanonPoint) : CanonPoint :=
  evalDAGFuel D (i + 1) false i p

def evalDAGInv (D : FPlusDAG) (_hWF : D.WellFormed) (i : Nat) (p : CanonPoint) : CanonPoint :=
  evalDAGFuel D (i + 1) true i p

theorem evalDAG_gen (D : FPlusDAG) (hWF : D.WellFormed) {i m : Nat}
    (h : D.nodes[i]? = some (.gen m)) (p : CanonPoint) :
    evalDAG D hWF i p = evalStepFwd m p := by
  simp [evalDAG, evalDAGFuel, h]

theorem evalDAG_invGen (D : FPlusDAG) (hWF : D.WellFormed) {i m : Nat}
    (h : D.nodes[i]? = some (.invGen m)) (p : CanonPoint) :
    evalDAG D hWF i p = evalStepBwd m p := by
  simp [evalDAG, evalDAGFuel, h]

theorem evalDAG_cat (D : FPlusDAG) (hWF : D.WellFormed) {i a b : Nat}
    (h : D.nodes[i]? = some (.cat a b)) (p : CanonPoint) :
    evalDAG D hWF i p = evalDAG D hWF b (evalDAG D hWF a p) := by
  have hab := hWF.1 i a b h
  change evalDAGFuel D (i + 1) false i p =
    evalDAGFuel D (b + 1) false b (evalDAGFuel D (a + 1) false a p)
  conv => lhs; unfold evalDAGFuel; rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalDAGFuel_eq_of_gt D hWF a i (a + 1) false p hab.1 (Nat.lt_succ_self a),
      evalDAGFuel_eq_of_gt D hWF b i (b + 1) false _ hab.2 (Nat.lt_succ_self b)]

theorem evalDAGInv_cat (D : FPlusDAG) (hWF : D.WellFormed) {i a b : Nat}
    (h : D.nodes[i]? = some (.cat a b)) (p : CanonPoint) :
    evalDAGInv D hWF i p = evalDAGInv D hWF a (evalDAGInv D hWF b p) := by
  have hab := hWF.1 i a b h
  change evalDAGFuel D (i + 1) true i p =
    evalDAGFuel D (a + 1) true a (evalDAGFuel D (b + 1) true b p)
  conv => lhs; unfold evalDAGFuel; rw [h]
  simp only [↓reduceIte]
  rw [evalDAGFuel_eq_of_gt D hWF b i (b + 1) true p hab.2 (Nat.lt_succ_self b),
      evalDAGFuel_eq_of_gt D hWF a i (a + 1) true _ hab.1 (Nat.lt_succ_self a)]

theorem evalDAG_inv (D : FPlusDAG) (hWF : D.WellFormed) {i a : Nat}
    (h : D.nodes[i]? = some (.inv a)) (p : CanonPoint) :
    evalDAG D hWF i p = evalDAGInv D hWF a p := by
  have ha := hWF.2.1 i a h
  change evalDAGFuel D (i + 1) false i p = evalDAGFuel D (a + 1) true a p
  conv => lhs; unfold evalDAGFuel; rw [h]
  simp only [Bool.not_false]
  exact evalDAGFuel_eq_of_gt D hWF a i (a + 1) true p ha (Nat.lt_succ_self a)

theorem evalDAGInv_inv (D : FPlusDAG) (hWF : D.WellFormed) {i a : Nat}
    (h : D.nodes[i]? = some (.inv a)) (p : CanonPoint) :
    evalDAGInv D hWF i p = evalDAG D hWF a p := by
  have ha := hWF.2.1 i a h
  change evalDAGFuel D (i + 1) true i p = evalDAGFuel D (a + 1) false a p
  conv => lhs; unfold evalDAGFuel; rw [h]
  simp only [Bool.not_true]
  exact evalDAGFuel_eq_of_gt D hWF a i (a + 1) false p ha (Nat.lt_succ_self a)

theorem evalDAG_lift (D : FPlusDAG) (hWF : D.WellFormed) {i d a : Nat}
    (h : D.nodes[i]? = some (.lift d a)) (p : CanonPoint) :
    evalDAG D hWF i p = liftAct d (evalDAG D hWF a) p := by
  have ha := hWF.2.2.1 i d a h
  change evalDAGFuel D (i + 1) false i p = liftAct d (evalDAGFuel D (a + 1) false a) p
  conv => lhs; unfold evalDAGFuel; rw [h]
  exact liftAct_congr d (fun q => evalDAGFuel_eq_of_gt D hWF a i (a + 1) false q ha (Nat.lt_succ_self a)) p

theorem evalDAGInv_lift (D : FPlusDAG) (hWF : D.WellFormed) {i d a : Nat}
    (h : D.nodes[i]? = some (.lift d a)) (p : CanonPoint) :
    evalDAGInv D hWF i p = liftAct d (evalDAGInv D hWF a) p := by
  have ha := hWF.2.2.1 i d a h
  change evalDAGFuel D (i + 1) true i p = liftAct d (evalDAGFuel D (a + 1) true a) p
  conv => lhs; unfold evalDAGFuel; rw [h]
  exact liftAct_congr d (fun q => evalDAGFuel_eq_of_gt D hWF a i (a + 1) true q ha (Nat.lt_succ_self a)) p

theorem evalDAG_pow (D : FPlusDAG) (hWF : D.WellFormed) {i a k : Nat}
    (h : D.nodes[i]? = some (.pow a k)) (p : CanonPoint) :
    evalDAG D hWF i p = iterFn (evalDAG D hWF a) k p := by
  have ha := hWF.2.2.2 i a k h
  change evalDAGFuel D (i + 1) false i p = iterFn (evalDAGFuel D (a + 1) false a) k p
  conv => lhs; unfold evalDAGFuel; rw [h]
  exact iterFn_congr (fun q => evalDAGFuel_eq_of_gt D hWF a i (a + 1) false q ha (Nat.lt_succ_self a)) k p

theorem evalDAGInv_pow (D : FPlusDAG) (hWF : D.WellFormed) {i a k : Nat}
    (h : D.nodes[i]? = some (.pow a k)) (p : CanonPoint) :
    evalDAGInv D hWF i p = iterFn (evalDAGInv D hWF a) k p := by
  have ha := hWF.2.2.2 i a k h
  change evalDAGFuel D (i + 1) true i p = iterFn (evalDAGFuel D (a + 1) true a) k p
  conv => lhs; unfold evalDAGFuel; rw [h]
  exact iterFn_congr (fun q => evalDAGFuel_eq_of_gt D hWF a i (a + 1) true q ha (Nat.lt_succ_self a)) k p

/-- Full bijectivity of every node in any well-formed `FPlusDAG`. -/
theorem evalDAG_inv_pair (D : FPlusDAG) (hWF : D.WellFormed) :
    ∀ i, (∀ p, evalDAGInv D hWF i (evalDAG D hWF i p) = p) ∧
         (∀ p, evalDAG D hWF i (evalDAGInv D hWF i p) = p) := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    cases hn : D.nodes[i]? with
    | none =>
      exact ⟨fun _ => by simp [evalDAG, evalDAGInv, evalDAGFuel, hn],
             fun _ => by simp [evalDAG, evalDAGInv, evalDAGFuel, hn]⟩
    | some nd =>
      cases nd with
      | id =>
        exact ⟨fun _ => by simp [evalDAG, evalDAGInv, evalDAGFuel, hn],
               fun _ => by simp [evalDAG, evalDAGInv, evalDAGFuel, hn]⟩
      | gen m =>
        refine ⟨fun p => ?_, fun p => ?_⟩
        · simp only [evalDAG, evalDAGInv, evalDAGFuel, hn, Bool.false_eq_true, ↓reduceIte]
          exact evalStepBwd_evalStepFwd m p
        · simp only [evalDAG, evalDAGInv, evalDAGFuel, hn, Bool.false_eq_true, ↓reduceIte]
          exact evalStepFwd_evalStepBwd m p
      | invGen m =>
        refine ⟨fun p => ?_, fun p => ?_⟩
        · simp only [evalDAG, evalDAGInv, evalDAGFuel, hn, Bool.false_eq_true, ↓reduceIte]
          exact evalStepFwd_evalStepBwd m p
        · simp only [evalDAG, evalDAGInv, evalDAGFuel, hn, Bool.false_eq_true, ↓reduceIte]
          exact evalStepBwd_evalStepFwd m p
      | cat a b =>
        have hab := hWF.1 i a b hn
        have iha := ih a hab.1
        have ihb := ih b hab.2
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [evalDAG_cat D hWF hn, evalDAGInv_cat D hWF hn, ihb.1, iha.1]
        · rw [evalDAGInv_cat D hWF hn, evalDAG_cat D hWF hn, iha.2, ihb.2]
      | inv a =>
        have ha := hWF.2.1 i a hn
        have iha := ih a ha
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [evalDAG_inv D hWF hn, evalDAGInv_inv D hWF hn, iha.2]
        · rw [evalDAGInv_inv D hWF hn, evalDAG_inv D hWF hn, iha.1]
      | lift d a =>
        have ha := hWF.2.2.1 i d a hn
        have iha := ih a ha
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [evalDAG_lift D hWF hn, evalDAGInv_lift D hWF hn]
          exact liftAct_inv d iha.1 p
        · rw [evalDAGInv_lift D hWF hn, evalDAG_lift D hWF hn]
          exact liftAct_inv d iha.2 p
      | pow a k =>
        have ha := hWF.2.2.2 i a k hn
        have iha := ih a ha
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [evalDAG_pow D hWF hn, evalDAGInv_pow D hWF hn]
          exact iterFn_inv iha.1 k p
        · rw [evalDAGInv_pow D hWF hn, evalDAG_pow D hWF hn]
          exact iterFn_inv iha.2 k p

/-- Zero-blowup `S0 → S1` compiler: every `SLPRule` maps to 1 `FPlusNode` after 2 base generators:
    - node 0: `gen 0` ($x_0$)
    - node 1: `invGen 1` ($x_1^{-1}$)
    - node `i + 2`: `term false ↦ invGen 1`, `term true ↦ cat 0 1`, `cat l r ↦ cat (r + 2) (l + 2)`. -/
def compileSLPRuleToFPlus : SLPRule → FPlusNode
  | .term false => .invGen 1
  | .term true => .cat 0 1
  | .cat l r => .cat (r + 2) (l + 2)

def compileSLPToFPlus (g : BinarySLP) : FPlusDAG :=
  ⟨[.gen 0, .invGen 1] ++ g.rules.map compileSLPRuleToFPlus⟩

theorem compileSLPToFPlus_size (g : BinarySLP) :
    (compileSLPToFPlus g).size = g.size + 2 := by
  simp [compileSLPToFPlus, FPlusDAG.size, BinarySLP.size]

theorem compileSLPToFPlus_node0 (g : BinarySLP) :
    (compileSLPToFPlus g).nodes[0]? = some (.gen 0) := rfl

theorem compileSLPToFPlus_node1 (g : BinarySLP) :
    (compileSLPToFPlus g).nodes[1]? = some (.invGen 1) := rfl

theorem compileSLPToFPlus_node_shift (g : BinarySLP) (i : Nat) :
    (compileSLPToFPlus g).nodes[i + 2]? = (g.rules[i]?).map compileSLPRuleToFPlus := by
  simp only [compileSLPToFPlus]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem compileSLPToFPlus_wf (g : BinarySLP) (hWF : g.WellFormed) :
    (compileSLPToFPlus g).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b h
    cases i with
    | zero => simp [compileSLPToFPlus] at h
    | succ i1 =>
      cases i1 with
      | zero => simp [compileSLPToFPlus] at h
      | succ j =>
        rw [compileSLPToFPlus_node_shift] at h
        cases hr : g.rules[j]? with
        | none => simp [hr] at h
        | some rule =>
          rw [hr] at h
          cases rule with
          | term bit =>
            cases bit
            · simp [compileSLPRuleToFPlus] at h
            · simp [compileSLPRuleToFPlus] at h
              rcases h with ⟨rfl, rfl⟩
              omega
          | cat l r =>
            simp [compileSLPRuleToFPlus] at h
            rcases h with ⟨rfl, rfl⟩
            have hlr := hWF j l r hr
            omega
  · intro i a h
    cases i with
    | zero => simp [compileSLPToFPlus] at h
    | succ i1 =>
      cases i1 with
      | zero => simp [compileSLPToFPlus] at h
      | succ j =>
        rw [compileSLPToFPlus_node_shift] at h
        cases hr : g.rules[j]? with
        | none => simp [hr] at h
        | some rule =>
          rw [hr] at h
          cases rule with
          | term bit => cases bit <;> simp [compileSLPRuleToFPlus] at h
          | cat l r => simp [compileSLPRuleToFPlus] at h
  · intro i d a h
    cases i with
    | zero => simp [compileSLPToFPlus] at h
    | succ i1 =>
      cases i1 with
      | zero => simp [compileSLPToFPlus] at h
      | succ j =>
        rw [compileSLPToFPlus_node_shift] at h
        cases hr : g.rules[j]? with
        | none => simp [hr] at h
        | some rule =>
          rw [hr] at h
          cases rule with
          | term bit => cases bit <;> simp [compileSLPRuleToFPlus] at h
          | cat l r => simp [compileSLPRuleToFPlus] at h
  · intro i a k h
    cases i with
    | zero => simp [compileSLPToFPlus] at h
    | succ i1 =>
      cases i1 with
      | zero => simp [compileSLPToFPlus] at h
      | succ j =>
        rw [compileSLPToFPlus_node_shift] at h
        cases hr : g.rules[j]? with
        | none => simp [hr] at h
        | some rule =>
          rw [hr] at h
          cases rule with
          | term bit => cases bit <;> simp [compileSLPRuleToFPlus] at h
          | cat l r => simp [compileSLPRuleToFPlus] at h

/--
**Theorem 2.1 (`compileSLPToFPlus_sound`) — Exact Zero-Blowup `S0 ↪ S1` Realizability**:
For EVERY well-formed binary SLP `g` (including `PhaseShiftedCrossCut(m)`), EVERY node `i < g.size`,
and EVERY non-empty canonical stack `stk` on slot 1:
  `evalDAG (compileSLPToFPlus g) _ (i + 2) ⟨1, stk, h⟩ = ⟨1, evalSLP g hWF i ++ stk, _⟩`,
i.e., node `i + 2` implements the exact `S3` trajectory `(1, [] → 1, evalSLP g hWF i)`.
-/
theorem compileSLPToFPlus_sound (g : BinarySLP) (hWF : g.WellFormed) :
    ∀ i, i < g.size →
      FPlusTraj.Implements ⟨1, [], 1, evalSLP g hWF i⟩
        (evalDAG (compileSLPToFPlus g) (compileSLPToFPlus_wf g hWF) (i + 2)) := by
  intro i
  induction i using nat_strong_ind with
  | h i ih =>
    intro hi
    have hDWF := compileSLPToFPlus_wf g hWF
    have hsome : ∃ rule, g.rules[i]? = some rule :=
      ⟨g.rules[i], List.getElem?_eq_getElem hi⟩
    rcases hsome with ⟨rule, hrule⟩
    have hnode : (compileSLPToFPlus g).nodes[i + 2]? = some (compileSLPRuleToFPlus rule) := by
      rw [compileSLPToFPlus_node_shift, hrule]; rfl
    cases rule with
    | term b =>
      rw [evalSLP_term g hWF hrule]
      cases b
      · intro tail ht hne
        simp only [List.nil_append]
        rw [evalDAG_invGen (compileSLPToFPlus g) hDWF hnode]
        simpa using traj_bit0_generator tail ht hne
      · intro tail ht hne
        simp only [List.nil_append]
        rw [evalDAG_cat (compileSLPToFPlus g) hDWF hnode,
            evalDAG_gen (compileSLPToFPlus g) hDWF (compileSLPToFPlus_node0 g),
            evalDAG_invGen (compileSLPToFPlus g) hDWF (compileSLPToFPlus_node1 g)]
        simpa using traj_bit1_generator tail ht hne
    | cat l r =>
      have hlr := hWF i l r hrule
      have ihl := ih l hlr.1 (Nat.lt_trans hlr.1 hi)
      have ihr := ih r hlr.2 (Nat.lt_trans hlr.2 hi)
      rw [evalSLP_cat g hWF hrule]
      intro tail ht hne
      rw [evalDAG_cat (compileSLPToFPlus g) hDWF hnode]
      have hcomp := traj_compose_push_dominated ihr ihl rfl (by simp : evalSLP g hWF r = [] ++ evalSLP g hWF r)
      simpa using hcomp tail ht hne

/-- Equality-checking `Pure-F+` DAG (`size = g.size + 4`) appending `inv (r2 + 2)` and `cat (r1 + 2) (g.size + 2)`. -/
def compileSLPEqToFPlus (g : BinarySLP) (r1 r2 : Nat) : FPlusDAG :=
  ⟨(compileSLPToFPlus g).nodes ++ [.inv (r2 + 2), .cat (r1 + 2) (g.size + 2)]⟩

theorem compileSLPEqToFPlus_size (g : BinarySLP) (r1 r2 : Nat) :
    (compileSLPEqToFPlus g r1 r2).size = g.size + 4 := by
  simp [compileSLPEqToFPlus, FPlusDAG.size, compileSLPToFPlus, BinarySLP.size]

theorem compileSLPEqToFPlus_wf (g : BinarySLP) (hWF : g.WellFormed)
    {r1 r2 : Nat} (hr1 : r1 < g.size) (hr2 : r2 < g.size) :
    (compileSLPEqToFPlus g r1 r2).WellFormed := by
  have hbase := compileSLPToFPlus_wf g hWF
  have hlen : (compileSLPToFPlus g).nodes.length = g.size + 2 := compileSLPToFPlus_size g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b h
    by_cases hilt : i < g.size + 2
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_left (by omega)] at h
      exact hbase.1 i a b h
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_right (by omega), hlen] at h
      by_cases h0 : i - (g.size + 2) = 0
      · rw [h0] at h; simp at h
      · by_cases h1 : i - (g.size + 2) = 1
        · rw [h1] at h; simp at h
          rcases h with ⟨rfl, rfl⟩
          omega
        · have : ([FPlusNode.inv (r2 + 2), FPlusNode.cat (r1 + 2) (g.size + 2)])[i - (g.size + 2)]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [this] at h; cases h
  · intro i a h
    by_cases hilt : i < g.size + 2
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_left (by omega)] at h
      exact hbase.2.1 i a h
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_right (by omega), hlen] at h
      by_cases h0 : i - (g.size + 2) = 0
      · rw [h0] at h; simp at h; subst h; omega
      · by_cases h1 : i - (g.size + 2) = 1
        · rw [h1] at h; simp at h
        · have : ([FPlusNode.inv (r2 + 2), FPlusNode.cat (r1 + 2) (g.size + 2)])[i - (g.size + 2)]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [this] at h; cases h
  · intro i d a h
    by_cases hilt : i < g.size + 2
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_left (by omega)] at h
      exact hbase.2.2.1 i d a h
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_right (by omega), hlen] at h
      by_cases h0 : i - (g.size + 2) = 0
      · rw [h0] at h; simp at h
      · by_cases h1 : i - (g.size + 2) = 1
        · rw [h1] at h; simp at h
        · have : ([FPlusNode.inv (r2 + 2), FPlusNode.cat (r1 + 2) (g.size + 2)])[i - (g.size + 2)]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [this] at h; cases h
  · intro i a k h
    by_cases hilt : i < g.size + 2
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_left (by omega)] at h
      exact hbase.2.2.2 i a k h
    · simp only [compileSLPEqToFPlus] at h
      rw [List.getElem?_append_right (by omega), hlen] at h
      by_cases h0 : i - (g.size + 2) = 0
      · rw [h0] at h; simp at h
      · by_cases h1 : i - (g.size + 2) = 1
        · rw [h1] at h; simp at h
        · have : ([FPlusNode.inv (r2 + 2), FPlusNode.cat (r1 + 2) (g.size + 2)])[i - (g.size + 2)]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [this] at h; cases h

theorem evalDAGFuel_append_prefix (D1 : FPlusDAG) (extra : List FPlusNode) (hWF1 : D1.WellFormed) :
    ∀ i f rev p, i < D1.nodes.length →
      evalDAGFuel ⟨D1.nodes ++ extra⟩ f rev i p = evalDAGFuel D1 f rev i p := by
  intro i f
  induction f generalizing i with
  | zero => intro _ _ _; rfl
  | succ f' ih =>
    intro rev p hi
    simp only [evalDAGFuel]
    rw [List.getElem?_append_left hi]
    cases hn : D1.nodes[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | id => rfl
      | gen m => rfl
      | invGen m => rfl
      | cat a b =>
        have hab := hWF1.1 i a b hn
        cases rev
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih a false p (Nat.lt_trans hab.1 hi), ih b false _ (Nat.lt_trans hab.2 hi)]
        · simp only [↓reduceIte]
          rw [ih b true p (Nat.lt_trans hab.2 hi), ih a true _ (Nat.lt_trans hab.1 hi)]
      | inv a =>
        have ha := hWF1.2.1 i a hn
        exact ih a (!rev) p (Nat.lt_trans ha hi)
      | lift d a =>
        have ha := hWF1.2.2.1 i d a hn
        exact liftAct_congr d (fun q => ih a rev q (Nat.lt_trans ha hi)) p
      | pow a k =>
        have ha := hWF1.2.2.2 i a k hn
        exact iterFn_congr (fun q => ih a rev q (Nat.lt_trans ha hi)) k p

/--
**Theorem 2.2 (`compileSLPEqToFPlus_fixed_point_iff`) — Exact `S0-EQ ↪ S1` Fixed-Point Reduction**:
Evaluating `cat(R_{r1}, inv(R_{r2}))` (size `g.size + 4`) on sentinel `(1, "0")` returns `(1, "0")`
**IF AND ONLY IF** `evalSLP g hWF r1 = evalSLP g hWF r2`.
-/
theorem compileSLPEqToFPlus_fixed_point_iff (g : BinarySLP) (hWF : g.WellFormed)
    {r1 r2 : Nat} (hr1 : r1 < g.size) (hr2 : r2 < g.size) :
    evalDAG (compileSLPEqToFPlus g r1 r2) (compileSLPEqToFPlus_wf g hWF hr1 hr2)
      (g.size + 3) sentinelPt = sentinelPt ↔
    evalSLP g hWF r1 = evalSLP g hWF r2 := by
  let D := compileSLPEqToFPlus g r1 r2
  have hDWF := compileSLPEqToFPlus_wf g hWF hr1 hr2
  have hbaseWF := compileSLPToFPlus_wf g hWF
  have hlen : (compileSLPToFPlus g).nodes.length = g.size + 2 := compileSLPToFPlus_size g
  have hnode_inv : D.nodes[g.size + 2]? = some (.inv (r2 + 2)) := by
    simp only [D, compileSLPEqToFPlus]
    rw [List.getElem?_append_right (by omega), hlen]
    simp
  have hnode_cat : D.nodes[g.size + 3]? = some (.cat (r1 + 2) (g.size + 2)) := by
    simp only [D, compileSLPEqToFPlus]
    rw [List.getElem?_append_right (by omega), hlen]
    have hsub : g.size + 3 - (g.size + 2) = 1 := by omega
    rw [hsub]; rfl
  have hr1_eval : evalDAG D hDWF (r1 + 2) sentinelPt =
      ⟨1, evalSLP g hWF r1 ++ [false], canon_append_of_ne_nil _ rfl (by decide)⟩ := by
    change evalDAGFuel D (r1 + 2 + 1) false (r1 + 2) sentinelPt = _
    rw [show D = ⟨(compileSLPToFPlus g).nodes ++ [.inv (r2 + 2), .cat (r1 + 2) (g.size + 2)]⟩ from rfl]
    rw [evalDAGFuel_append_prefix (compileSLPToFPlus g) _ hbaseWF (r1 + 2) (r1 + 2 + 1) false sentinelPt (by omega)]
    exact compileSLPToFPlus_sound g hWF r1 hr1 [false] rfl (by decide)
  have hr2_eval : evalDAG D hDWF (r2 + 2) sentinelPt =
      ⟨1, evalSLP g hWF r2 ++ [false], canon_append_of_ne_nil _ rfl (by decide)⟩ := by
    change evalDAGFuel D (r2 + 2 + 1) false (r2 + 2) sentinelPt = _
    rw [show D = ⟨(compileSLPToFPlus g).nodes ++ [.inv (r2 + 2), .cat (r1 + 2) (g.size + 2)]⟩ from rfl]
    rw [evalDAGFuel_append_prefix (compileSLPToFPlus g) _ hbaseWF (r2 + 2) (r2 + 2 + 1) false sentinelPt (by omega)]
    exact compileSLPToFPlus_sound g hWF r2 hr2 [false] rfl (by decide)
  have hbij := evalDAG_inv_pair D hDWF (r2 + 2)
  change evalDAG D hDWF (g.size + 3) sentinelPt = sentinelPt ↔ _
  rw [evalDAG_cat D hDWF hnode_cat, evalDAG_inv D hDWF hnode_inv]
  constructor
  · intro hfix
    have happ := congrArg (evalDAG D hDWF (r2 + 2)) hfix
    rw [hbij.2] at happ
    rw [hr1_eval, hr2_eval] at happ
    have hstk : evalSLP g hWF r1 ++ [false] = evalSLP g hWF r2 ++ [false] :=
      congrArg CanonPoint.stk happ
    exact List.append_cancel_right hstk
  · intro heq
    have hpt : evalDAG D hDWF (r1 + 2) sentinelPt = evalDAG D hDWF (r2 + 2) sentinelPt := by
      rw [hr1_eval, hr2_eval]
      exact CanonPoint.ext rfl (by rw [heq])
    rw [hpt, hbij.1]

-- ============================================================================
-- Part 3: Bounded-Residual `Transport` Soundness & Near-Linear Bounds
-- ============================================================================

/-- Exact contiguous slice of a bitstring: `sliceBits w off len`. -/
def sliceBits (w : List Bool) (off len : Nat) : List Bool :=
  (w.drop off).take len

theorem sliceBits_split {w : List Bool} {off l1 l2 : Nat} :
    sliceBits w off (l1 + l2) = sliceBits w off l1 ++ sliceBits w (off + l1) l2 := by
  simp only [sliceBits]
  have htake : ∀ (xs : List Bool) (m n : Nat),
      xs.take (m + n) = xs.take m ++ (xs.drop m).take n := by
    intro xs
    induction xs with
    | nil => intro m n; simp
    | cons x xs ih =>
      intro m n
      cases m with
      | zero => simp
      | succ m' => rw [Nat.succ_add]; simp [ih m' n]
  rw [htake (w.drop off) l1 l2, List.drop_drop]

theorem sliceBits_append_left {a b : List Bool} {off len : Nat}
    (h : off + len ≤ a.length) :
    sliceBits (a ++ b) off len = sliceBits a off len := by
  simp only [sliceBits]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem sliceBits_append_right {a b : List Bool} {off len : Nat}
    (h : a.length ≤ off) :
    sliceBits (a ++ b) off len = sliceBits b (off - a.length) len := by
  simp only [sliceBits]
  rw [List.drop_append, List.drop_eq_nil_iff.mpr h, List.nil_append]

theorem sliceBits_full (w : List Bool) : sliceBits w 0 w.length = w := by
  simp [sliceBits]

/-- A canonicalized zero-slicing `Transport` / `Overlap` state `(u, v, offU, offV, len)`. -/
structure TransportState where
  u : Nat
  v : Nat
  offU : Nat
  offV : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Exact semantic meaning of a `TransportState` in a well-formed `BinarySLP`. -/
def TransportState.Holds (g : BinarySLP) (hWF : g.WellFormed) (st : TransportState) : Prop :=
  sliceBits (evalSLP g hWF st.u) st.offU st.len =
  sliceBits (evalSLP g hWF st.v) st.offV st.len

/-- Exact per-node residual degree of anchor `u` inside a deduplicated state list `S`. -/
def degOf {α : Type} (S : List α) (anchor : α → Nat) (u : Nat) : Nat :=
  (S.filter (fun s => decide (anchor s = u))).length

/-- Sum of per-node residual degrees over anchors `0 .. k - 1`. -/
def sumDeg {α : Type} (S : List α) (anchor : α → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumDeg S anchor k + degOf S anchor k

theorem degOf_nil {α : Type} (anchor : α → Nat) (u : Nat) : degOf ([] : List α) anchor u = 0 := rfl

theorem degOf_cons {α : Type} (x : α) (xs : List α) (anchor : α → Nat) (u : Nat) :
    degOf (x :: xs) anchor u = degOf xs anchor u + (if anchor x = u then 1 else 0) := by
  unfold degOf
  simp only [List.filter]
  by_cases h : anchor x = u
  · simp [h, Nat.add_comm]
  · simp [h]

theorem sumDeg_nil {α : Type} (anchor : α → Nat) :
    ∀ k, sumDeg ([] : List α) anchor k = 0
  | 0 => rfl
  | k + 1 => by simp [sumDeg, degOf_nil, sumDeg_nil anchor k]

theorem sumDeg_cons_lt {α : Type} (x : α) (xs : List α) (anchor : α → Nat) :
    ∀ k, anchor x < k → sumDeg (x :: xs) anchor k = sumDeg xs anchor k + 1
  | 0, hk => by omega
  | k + 1, hk => by
    simp only [sumDeg, degOf_cons]
    by_cases hlt : anchor x < k
    · have hne : anchor x ≠ k := by omega
      rw [sumDeg_cons_lt x xs anchor k hlt]
      simp [hne]
      omega
    · have heq : anchor x = k := by omega
      have hge : ∀ m, m ≤ anchor x → sumDeg (x :: xs) anchor m = sumDeg xs anchor m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m' ih =>
          have hne' : anchor x ≠ m' := by omega
          simp only [sumDeg, degOf_cons, ih (by omega), hne', ↓reduceIte, Nat.add_zero]
      rw [hge k (by omega)]
      simp [heq]
      omega

theorem length_eq_sumDeg {α : Type} (S : List α) (anchor : α → Nat) (N : Nat)
    (hbound : ∀ s ∈ S, anchor s < N) :
    S.length = sumDeg S anchor N := by
  induction S with
  | nil => simp [sumDeg_nil]
  | cons x xs ih =>
    have hx : anchor x < N := hbound x List.mem_cons_self
    have hxs : ∀ s ∈ xs, anchor s < N := fun s hs => hbound s (List.mem_cons_of_mem x hs)
    rw [List.length_cons, ih hxs, sumDeg_cons_lt x xs anchor N hx]

theorem sumDeg_le_of_bound {α : Type} (S : List α) (anchor : α → Nat) (D : Nat) :
    ∀ k, (∀ u < k, degOf S anchor u ≤ D) → sumDeg S anchor k ≤ k * D
  | 0, _ => by simp [sumDeg]
  | k + 1, hD => by
    simp only [sumDeg, Nat.succ_mul]
    have h1 := sumDeg_le_of_bound S anchor D k (fun u hu => hD u (Nat.lt_trans hu (Nat.lt_succ_self k)))
    have h2 := hD k (Nat.lt_succ_self k)
    exact Nat.add_le_add h1 h2

/--
**Theorem 3.1 (`bounded_degree_state_count`)**:
If every state in `S` has anchor `< N` and every node `u < N` has residual degree `≤ D_res`,
then `S.length ≤ N * D_res`.
-/
theorem bounded_degree_state_count {α : Type} (S : List α) (anchor : α → Nat) (N D_res : Nat)
    (hbound : ∀ s ∈ S, anchor s < N)
    (hdeg : ∀ u < N, degOf S anchor u ≤ D_res) :
    S.length ≤ N * D_res := by
  rw [length_eq_sumDeg S anchor N hbound]
  exact sumDeg_le_of_bound S anchor D_res N hdeg

theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hx : p x <;> simp [List.filter, hx] <;> omega

theorem degOf_filter_le {α : Type} (p : α → Bool) (anchor : α → Nat) (u : Nat) :
    ∀ L : List α, degOf (L.filter p) anchor u ≤ degOf L anchor u
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := degOf_filter_le p anchor u xs
    cases hx : p x
    · simp only [List.filter, hx]
      rw [degOf_cons]
      omega
    · simp only [List.filter, hx]
      rw [degOf_cons, degOf_cons]
      omega

def sumDegList {α : Type} (S : List α) (anchor : α → Nat) : List Nat → Nat
  | [] => 0
  | u :: us => degOf S anchor u + sumDegList S anchor us

theorem sumDegList_le_of_bound {α : Type} (S : List α) (anchor : α → Nat) (D : Nat) :
    ∀ us : List Nat, (∀ u ∈ us, degOf S anchor u ≤ D) → sumDegList S anchor us ≤ us.length * D
  | [], _ => by simp [sumDegList]
  | u :: us, hD => by
    simp only [sumDegList, List.length_cons, Nat.succ_mul]
    have h1 := hD u List.mem_cons_self
    have h2 := sumDegList_le_of_bound S anchor D us (fun v hv => hD v (List.mem_cons_of_mem u hv))
    omega

theorem length_le_sumDegList {α : Type} (anchor : α → Nat) :
    ∀ (S : List α) (us : List Nat),
      (∀ s ∈ S, anchor s ∈ us) → S.length ≤ sumDegList S anchor us
  | [], _, _ => Nat.zero_le _
  | x :: xs, us, hmem => by
    have hx : anchor x ∈ us := hmem x List.mem_cons_self
    have hxs : ∀ s ∈ xs, anchor s ∈ us := fun s hs => hmem s (List.mem_cons_of_mem x hs)
    have ih := length_le_sumDegList anchor xs us hxs
    have hinc : ∀ (vs : List Nat), anchor x ∈ vs →
        sumDegList xs anchor vs + 1 ≤ sumDegList (x :: xs) anchor vs := by
      intro vs hxv
      induction vs with
      | nil => cases hxv
      | cons v vr ihv =>
        simp only [sumDegList, degOf_cons]
        cases hxv with
        | head =>
          simp only [↓reduceIte]
          have hmono : ∀ (ws : List Nat), sumDegList xs anchor ws ≤ sumDegList (x :: xs) anchor ws := by
            intro ws
            induction ws with
            | nil => exact Nat.le_refl 0
            | cons w wr ihw =>
              simp only [sumDegList, degOf_cons]
              omega
          have hm := hmono vr
          omega
        | tail _ hvr =>
          have hsub := ihv hvr
          omega
    rw [List.length_cons]
    exact Nat.le_trans (Nat.succ_le_succ ih) (hinc us hx)

/--
**Theorem 3.2 (`spine_plus_wrapper_state_count`) — Spine + Wrapper Decomposition (Mechanism B)**:
If `S` partitions by `isSpine : Nat → Bool` into:
  - Spine-anchored states whose anchors belong to `spineNodes` (`spineNodes.length ≤ L_s`, degree `≤ D_s`),
  - Non-spine ("wrapper") states with anchors `< N` and degree `≤ D_w`,
then `S.length ≤ L_s * D_s + N * D_w`.
-/
theorem spine_plus_wrapper_state_count {α : Type} (S : List α) (anchor : α → Nat)
    (isSpine : Nat → Bool) (spineNodes : List Nat) (N L_s D_s D_w : Nat)
    (hbound : ∀ s ∈ S, anchor s < N)
    (hsp_cover : ∀ s ∈ S, isSpine (anchor s) = true → anchor s ∈ spineNodes)
    (hsp_len : spineNodes.length ≤ L_s)
    (hsp_deg : ∀ u ∈ spineNodes, degOf S anchor u ≤ D_s)
    (hwr_deg : ∀ u < N, isSpine u = false → degOf S anchor u ≤ D_w) :
    S.length ≤ L_s * D_s + N * D_w := by
  let S_sp := S.filter (fun s => isSpine (anchor s))
  let S_wr := S.filter (fun s => !isSpine (anchor s))
  have hsplit : S_sp.length + S_wr.length = S.length := length_filter_add_not (fun s => isSpine (anchor s)) S
  have h1 : S_sp.length ≤ L_s * D_s := by
    have hcov : ∀ s ∈ S_sp, anchor s ∈ spineNodes := by
      intro s hs
      have hmem := List.mem_filter.mp hs
      exact hsp_cover s hmem.1 hmem.2
    have hle1 := length_le_sumDegList anchor S_sp spineNodes hcov
    have hdeg1 : ∀ u ∈ spineNodes, degOf S_sp anchor u ≤ D_s := fun u hu =>
      Nat.le_trans (degOf_filter_le (fun s => isSpine (anchor s)) anchor u S) (hsp_deg u hu)
    have hle2 := sumDegList_le_of_bound S_sp anchor D_s spineNodes hdeg1
    exact Nat.le_trans (Nat.le_trans hle1 hle2) (Nat.mul_le_mul_right D_s hsp_len)
  have h2 : S_wr.length ≤ N * D_w := by
    apply bounded_degree_state_count S_wr anchor N D_w
    · intro s hs
      exact hbound s (List.mem_filter.mp hs).1
    · intro u hu
      by_cases hsp : isSpine u = true
      · have hzero : degOf S_wr anchor u = 0 := by
          unfold degOf
          suffices S_wr.filter (fun s => decide (anchor s = u)) = [] by rw [this]; rfl
          rw [List.filter_eq_nil_iff]
          intro s hs
          have hm := List.mem_filter.mp hs
          intro heq
          have ha : anchor s = u := of_decide_eq_true heq
          rw [ha, hsp] at hm
          simp at hm
        rw [hzero]
        exact Nat.zero_le D_w
      · have hfalse : isSpine u = false := Bool.eq_false_iff.mpr hsp
        exact Nat.le_trans (degOf_filter_le (fun s => !isSpine (anchor s)) anchor u S)
          (hwr_deg u hu hfalse)
  rw [← hsplit]
  exact Nat.add_le_add h1 h2

/-- A locally justified memoized `Transport` step for state `st` referencing earlier states in `S`. -/
inductive MemoStep where
  | ptrHit                         -- `u = v ∧ offU = offV`
  | emptyOverlap                   -- `len = 0`
  | leafExact                      -- direct leaf slice check
  | splitU (l r : Nat) (idx1 idx2 : Nat)
  | splitV (l r : Nat) (idx1 idx2 : Nat)
  deriving DecidableEq, Repr

/-- Local semantic validity of one `MemoStep` at index `k` of a topologically ordered memo table `S`. -/
def MemoStepValid (g : BinarySLP) (hWF : g.WellFormed) (S : List TransportState)
    (k : Nat) (st : TransportState) : MemoStep → Prop
  | .ptrHit => st.u = st.v ∧ st.offU = st.offV
  | .emptyOverlap => st.len = 0
  | .leafExact => st.Holds g hWF
  | .splitU l r i1 i2 =>
    g.rules[st.u]? = some (.cat l r) ∧ i1 < k ∧ i2 < k ∧
    let ll := (evalSLP g hWF l).length
    (st.offU + st.len ≤ ll ∧ S[i1]? = some ⟨l, st.v, st.offU, st.offV, st.len⟩) ∨
    (ll ≤ st.offU ∧ S[i1]? = some ⟨r, st.v, st.offU - ll, st.offV, st.len⟩) ∨
    (st.offU < ll ∧ ll < st.offU + st.len ∧
      S[i1]? = some ⟨l, st.v, st.offU, st.offV, ll - st.offU⟩ ∧
      S[i2]? = some ⟨r, st.v, 0, st.offV + (ll - st.offU), st.offU + st.len - ll⟩)
  | .splitV l r i1 i2 =>
    g.rules[st.v]? = some (.cat l r) ∧ i1 < k ∧ i2 < k ∧
    let ll := (evalSLP g hWF l).length
    (st.offV + st.len ≤ ll ∧ S[i1]? = some ⟨st.u, l, st.offU, st.offV, st.len⟩) ∨
    (ll ≤ st.offV ∧ S[i1]? = some ⟨st.u, r, st.offU, st.offV - ll, st.len⟩) ∨
    (st.offV < ll ∧ ll < st.offV + st.len ∧
      S[i1]? = some ⟨st.u, l, st.offU, st.offV, ll - st.offV⟩ ∧
      S[i2]? = some ⟨st.u, r, st.offU + (ll - st.offV), 0, st.offV + st.len - ll⟩)

/-- A closed memoized zero-slicing `Transport` trace over deduplicated states `states`. -/
structure MemoTrace (g : BinarySLP) (hWF : g.WellFormed) where
  states : List TransportState
  steps : List MemoStep
  stepCosts : List Nat
  len_steps : steps.length = states.length
  len_costs : stepCosts.length = states.length
  nodup : states.Nodup
  valid : ∀ k st step,
    states[k]? = some st → steps[k]? = some step → MemoStepValid g hWF states k st step

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def MemoTrace.totalWork {g : BinarySLP} {hWF : g.WellFormed} (tr : MemoTrace g hWF) : Nat :=
  sumNat tr.stepCosts

theorem sumNat_le_of_all_le (B : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ B) → sumNat xs ≤ xs.length * B
  | [], _ => by simp [sumNat]
  | x :: xs, h => by
    simp only [sumNat, List.length_cons, Nat.succ_mul]
    have h1 := h x List.mem_cons_self
    have h2 := sumNat_le_of_all_le B xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/--
**Theorem 3.3 (`memo_trace_sound`)**:
Every state in a valid `MemoTrace` holds semantically (`TransportState.Holds`).
-/
theorem memo_trace_sound {g : BinarySLP} {hWF : g.WellFormed} (tr : MemoTrace g hWF) :
    ∀ (k : Nat) (st : TransportState), tr.states[k]? = some st → st.Holds g hWF := by
  intro k
  induction k using nat_strong_ind with
  | h k ih =>
    intro st hst
    have hk_lt : k < tr.states.length := by
      by_cases h : k < tr.states.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hst; cases hst
    have hk_st : k < tr.steps.length := by rw [tr.len_steps]; exact hk_lt
    have hstep_some : ∃ step, tr.steps[k]? = some step :=
      ⟨tr.steps[k], List.getElem?_eq_getElem hk_st⟩
    rcases hstep_some with ⟨step, hstep⟩
    have hv := tr.valid k st step hst hstep
    cases step with
    | ptrHit =>
      rcases hv with ⟨hu, hoff⟩
      simp only [TransportState.Holds, hu, hoff]
    | emptyOverlap =>
      have hlen0 : st.len = 0 := hv
      simp only [TransportState.Holds, hlen0, sliceBits, List.take_zero]
    | leafExact =>
      exact hv
    | splitU l r i1 i2 =>
      rcases hv with ⟨hrule, hi1, hi2, hcases⟩
      simp only [TransportState.Holds]
      rw [evalSLP_cat g hWF hrule]
      rcases hcases with ⟨hle, hs1⟩ | ⟨hge, hs1⟩ | ⟨hlt1, hlt2, hs1, hs2⟩
      · rw [sliceBits_append_left hle]
        exact ih i1 hi1 _ hs1
      · rw [sliceBits_append_right hge]
        exact ih i1 hi1 _ hs1
      · have hsum : (evalSLP g hWF l).length - st.offU + (st.offU + st.len - (evalSLP g hWF l).length) = st.len := by omega
        conv => lhs; rw [← hsum, sliceBits_split]
        conv => rhs; rw [← hsum, sliceBits_split]
        have hL : sliceBits (evalSLP g hWF l ++ evalSLP g hWF r) st.offU ((evalSLP g hWF l).length - st.offU) =
            sliceBits (evalSLP g hWF l) st.offU ((evalSLP g hWF l).length - st.offU) :=
          sliceBits_append_left (by omega)
        have hR : sliceBits (evalSLP g hWF l ++ evalSLP g hWF r)
            (st.offU + ((evalSLP g hWF l).length - st.offU)) (st.offU + st.len - (evalSLP g hWF l).length) =
            sliceBits (evalSLP g hWF r) 0 (st.offU + st.len - (evalSLP g hWF l).length) := by
          have ha : st.offU + ((evalSLP g hWF l).length - st.offU) = (evalSLP g hWF l).length := by omega
          rw [ha, sliceBits_append_right (Nat.le_refl _), Nat.sub_self]
        rw [hL, hR, ih i1 hi1 _ hs1, ih i2 hi2 _ hs2]
    | splitV l r i1 i2 =>
      rcases hv with ⟨hrule, hi1, hi2, hcases⟩
      simp only [TransportState.Holds]
      rw [evalSLP_cat g hWF hrule]
      rcases hcases with ⟨hle, hs1⟩ | ⟨hge, hs1⟩ | ⟨hlt1, hlt2, hs1, hs2⟩
      · rw [sliceBits_append_left hle]
        exact ih i1 hi1 _ hs1
      · rw [sliceBits_append_right hge]
        exact ih i1 hi1 _ hs1
      · have hsum : (evalSLP g hWF l).length - st.offV + (st.offV + st.len - (evalSLP g hWF l).length) = st.len := by omega
        conv => lhs; rw [← hsum, sliceBits_split]
        conv => rhs; rw [← hsum, sliceBits_split]
        have hL : sliceBits (evalSLP g hWF l ++ evalSLP g hWF r) st.offV ((evalSLP g hWF l).length - st.offV) =
            sliceBits (evalSLP g hWF l) st.offV ((evalSLP g hWF l).length - st.offV) :=
          sliceBits_append_left (by omega)
        have hR : sliceBits (evalSLP g hWF l ++ evalSLP g hWF r)
            (st.offV + ((evalSLP g hWF l).length - st.offV)) (st.offV + st.len - (evalSLP g hWF l).length) =
            sliceBits (evalSLP g hWF r) 0 (st.offV + st.len - (evalSLP g hWF l).length) := by
          have ha : st.offV + ((evalSLP g hWF l).length - st.offV) = (evalSLP g hWF l).length := by omega
          rw [ha, sliceBits_append_right (Nat.le_refl _), Nat.sub_self]
        rw [hL, hR, ih i1 hi1 _ hs1, ih i2 hi2 _ hs2]

/-- Root equality corollary of `memo_trace_sound`. -/
theorem memo_trace_root_eq {g : BinarySLP} {hWF : g.WellFormed} (tr : MemoTrace g hWF)
    {k r1 r2 : Nat}
    (hlen : (evalSLP g hWF r1).length = (evalSLP g hWF r2).length)
    (hroot : tr.states[k]? = some ⟨r1, r2, 0, 0, (evalSLP g hWF r1).length⟩) :
    evalSLP g hWF r1 = evalSLP g hWF r2 := by
  have h := memo_trace_sound tr k _ hroot
  simp only [TransportState.Holds] at h
  rw [sliceBits_full, hlen, sliceBits_full] at h
  exact h

/--
**Theorem 3.4 (`bounded_residual_transport_near_linear`)**:
Whenever every reachable `Transport` state in `tr` is anchored in `0 .. N - 1` with per-node
residual degree `≤ D_res` and per-state expansion/leaf cost `≤ 3 + C_leaf * (Nat.log2 N + 1)`,
deterministic memoized `Transport` runs in:
  `tr.totalWork ≤ (N * D_res) * (3 + C_leaf * (Nat.log2 N + 1))` = `O((N · D_res) log N)`!
-/
theorem bounded_residual_transport_near_linear {g : BinarySLP} {hWF : g.WellFormed}
    (tr : MemoTrace g hWF) (N D_res C_leaf : Nat)
    (hbound : ∀ s ∈ tr.states, s.u < N)
    (hdeg : ∀ u < N, degOf tr.states TransportState.u u ≤ D_res)
    (hstep : ∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 N + 1)) :
    tr.totalWork ≤ (N * D_res) * (3 + C_leaf * (Nat.log2 N + 1)) := by
  have hwork : tr.totalWork ≤ tr.states.length * (3 + C_leaf * (Nat.log2 N + 1)) := by
    unfold MemoTrace.totalWork
    rw [← tr.len_costs]
    exact sumNat_le_of_all_le _ tr.stepCosts hstep
  have hcnt := bounded_degree_state_count tr.states TransportState.u N D_res hbound hdeg
  exact Nat.le_trans hwork (Nat.mul_le_mul_right _ hcnt)

/--
**Theorem 3.5 (`bounded_total_residual_transport_polylog`)**:
Whenever the total reachable residual set satisfies `tr.states.length ≤ R_res`, deterministic
memoized `Transport` runs in `≤ R_res * (3 + C_leaf * (Nat.log2 N + 1))`.
-/
theorem bounded_total_residual_transport_polylog {g : BinarySLP} {hWF : g.WellFormed}
    (tr : MemoTrace g hWF) (N R_res C_leaf : Nat)
    (hR : tr.states.length ≤ R_res)
    (hstep : ∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 N + 1)) :
    tr.totalWork ≤ R_res * (3 + C_leaf * (Nat.log2 N + 1)) := by
  have hwork : tr.totalWork ≤ tr.states.length * (3 + C_leaf * (Nat.log2 N + 1)) := by
    unfold MemoTrace.totalWork
    rw [← tr.len_costs]
    exact sumNat_le_of_all_le _ tr.stepCosts hstep
  exact Nat.le_trans hwork (Nat.mul_le_mul_right _ hR)

/--
**Theorem 3.6 (`mechanism_b_spine_wrapper_near_linear`) — Exact UTLC Mechanism B Theorem**:
In the Mechanism B Spine+Wrapper regime (matching `SqAltF0F1(1..6)` and `Comm4_Sq(1..4)` where
a `≤ C · (log2 N + 1)`-node squaring spine has degree `≤ C · (log2 N + 1)`, remaining `N`
wrapper nodes have bounded degree `≤ D_w`, and `(log2 N + 1)^2 ≤ N`):
  `tr.states.length ≤ (C * C + D_w) * N`  AND
  `tr.totalWork ≤ ((C * C + D_w) * N) * (3 + C_leaf * (Nat.log2 N + 1))` = `O(N log N)`.
-/
theorem mechanism_b_spine_wrapper_near_linear {g : BinarySLP} {hWF : g.WellFormed}
    (tr : MemoTrace g hWF) (isSpine : Nat → Bool) (spineNodes : List Nat)
    (N C D_w C_leaf : Nat)
    (hbound : ∀ s ∈ tr.states, s.u < N)
    (hsp_cover : ∀ s ∈ tr.states, isSpine s.u = true → s.u ∈ spineNodes)
    (hsp_len : spineNodes.length ≤ C * (Nat.log2 N + 1))
    (hsp_deg : ∀ u ∈ spineNodes, degOf tr.states TransportState.u u ≤ C * (Nat.log2 N + 1))
    (hwr_deg : ∀ u < N, isSpine u = false → degOf tr.states TransportState.u u ≤ D_w)
    (hsqrt : (Nat.log2 N + 1) * (Nat.log2 N + 1) ≤ N)
    (hstep : ∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 N + 1)) :
    tr.states.length ≤ (C * C + D_w) * N ∧
    tr.totalWork ≤ ((C * C + D_w) * N) * (3 + C_leaf * (Nat.log2 N + 1)) := by
  have hcnt0 := spine_plus_wrapper_state_count tr.states TransportState.u isSpine spineNodes
    N (C * (Nat.log2 N + 1)) (C * (Nat.log2 N + 1)) D_w hbound hsp_cover hsp_len hsp_deg hwr_deg
  have hmul : (C * (Nat.log2 N + 1)) * (C * (Nat.log2 N + 1)) =
      (C * C) * ((Nat.log2 N + 1) * (Nat.log2 N + 1)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.log2 N + 1) C (Nat.log2 N + 1), ← Nat.mul_assoc]
  have hsp_le : (C * (Nat.log2 N + 1)) * (C * (Nat.log2 N + 1)) ≤ (C * C) * N := by
    rw [hmul]
    exact Nat.mul_le_mul_left (C * C) hsqrt
  have hcnt : tr.states.length ≤ (C * C + D_w) * N := by
    rw [Nat.add_mul, Nat.mul_comm D_w N]
    exact Nat.le_trans hcnt0 (Nat.add_le_add_right hsp_le (N * D_w))
  refine ⟨hcnt, ?_⟩
  have hwork : tr.totalWork ≤ tr.states.length * (3 + C_leaf * (Nat.log2 N + 1)) := by
    unfold MemoTrace.totalWork
    rw [← tr.len_costs]
    exact sumNat_le_of_all_le _ tr.stepCosts hstep
  exact Nat.le_trans hwork (Nat.mul_le_mul_right _ hcnt)

-- ============================================================================
-- Part 4: Constructive S1 (Pure-F+) Ω(g^2) Separation & S1 → S4 UTLC Dichotomy
-- ============================================================================

def pow2ZeroRules : Nat → List SLPRule
  | 0 => [.term false]
  | k + 1 => pow2ZeroRules k ++ [.cat k k]

theorem pow2ZeroRules_length : ∀ k, (pow2ZeroRules k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [pow2ZeroRules, pow2ZeroRules_length k]

theorem pow2ZeroRules_getElem (k i : Nat) (hi : i ≤ k) :
    (pow2ZeroRules k)[i]? = if i = 0 then some (.term false) else some (.cat (i - 1) (i - 1)) := by
  induction k with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    simp only [pow2ZeroRules]
    by_cases hlt : i ≤ k
    · rw [List.getElem?_append_left (by rw [pow2ZeroRules_length]; omega)]
      exact ih hlt
    · have heq : i = k + 1 := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
      simp

def mkListFrom (f : Nat → SLPRule) : Nat → List SLPRule
  | 0 => []
  | n + 1 => mkListFrom f n ++ [f n]

theorem mkListFrom_length (f : Nat → SLPRule) : ∀ n, (mkListFrom f n).length = n
  | 0 => rfl
  | n + 1 => by simp [mkListFrom, mkListFrom_length f n]

theorem mkListFrom_getElem (f : Nat → SLPRule) :
    ∀ n i, i < n → (mkListFrom f n)[i]? = some (f i)
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    simp only [mkListFrom]
    by_cases hlt : i < n
    · rw [List.getElem?_append_left (by rw [mkListFrom_length]; exact hlt)]
      exact mkListFrom_getElem f n i hlt
    · have heq : i = n := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
      simp

/-- Node indices for `phaseGridSLP k` (`k ≥ 2`, total size `7 * k - 1`):
    - `0 .. k`          : `Z_0..Z_k`, `|Z_t| = 2^t`
    - `psL k i`         : `L_0..L_{k-1}`, `|L_i| = (i + 1) * 2^k`
    - `psP k j`         : `P_0..P_{k-1}`, `|P_j| = j + 1` (distinct phase shifts `1..k`!)
    - `psQ k j`         : `Q_j = P_j · L_{k-1}`
    - `psS k j`         : `S_j = L_{k-1} · P_j`
    - `psU k j`, `psV k j`: left-spines concatenating `Q_0..Q_{k-1}` and `S_0..S_{k-1}`. -/
def psL (k i : Nat) : Nat := k + 1 + i
def psP (k j : Nat) : Nat := 2 * k + 1 + j
def psQ (k j : Nat) : Nat := 3 * k + 1 + j
def psS (k j : Nat) : Nat := 4 * k + 1 + j
def psU (k j : Nat) : Nat := match j with | 0 => psQ k 0 | j' + 1 => 5 * k + 1 + j'
def psV (k j : Nat) : Nat := match j with | 0 => psS k 0 | j' + 1 => 6 * k + j'

def psLRule (k : Nat) : Nat → SLPRule
  | 0 => .cat (k - 1) (k - 1)
  | i' + 1 => .cat (psL k i') k

def psPRule (k : Nat) : Nat → SLPRule
  | 0 => .term false
  | j' + 1 => .cat (psP k j') 0

def phaseGridRules (k : Nat) : List SLPRule :=
  pow2ZeroRules k ++
  mkListFrom (psLRule k) k ++
  mkListFrom (psPRule k) k ++
  mkListFrom (fun j => .cat (psP k j) (psL k (k - 1))) k ++
  mkListFrom (fun j => .cat (psL k (k - 1)) (psP k j)) k ++
  mkListFrom (fun j => .cat (psU k j) (psQ k (j + 1))) (k - 1) ++
  mkListFrom (fun j => .cat (psV k j) (psS k (j + 1))) (k - 1)

def phaseGridSLP (k : Nat) : BinarySLP := ⟨phaseGridRules k⟩

theorem phaseGridSLP_size (k : Nat) (hk : 2 ≤ k) :
    (phaseGridSLP k).size = 7 * k - 1 := by
  simp only [phaseGridSLP, phaseGridRules, BinarySLP.size, List.length_append,
    pow2ZeroRules_length, mkListFrom_length]
  omega

theorem phaseGrid_rule_Z (k t : Nat) (ht : t ≤ k) :
    (phaseGridSLP k).rules[t]? = if t = 0 then some (.term false) else some (.cat (t - 1) (t - 1)) := by
  simp only [phaseGridSLP, phaseGridRules, List.append_assoc]
  rw [List.getElem?_append_left (by rw [pow2ZeroRules_length]; omega)]
  exact pow2ZeroRules_getElem k t ht

theorem phaseGrid_rule_L (k i : Nat) (hi : i < k) :
    (phaseGridSLP k).rules[psL k i]? = some (psLRule k i) := by
  simp only [phaseGridSLP, phaseGridRules, psL, List.append_assoc]
  rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
  have hsub : k + 1 + i - (k + 1) = i := by omega
  rw [hsub, List.getElem?_append_left (by rw [mkListFrom_length]; exact hi)]
  exact mkListFrom_getElem (psLRule k) k i hi

theorem phaseGrid_rule_P (k j : Nat) (hj : j < k) :
    (phaseGridSLP k).rules[psP k j]? = some (psPRule k j) := by
  simp only [phaseGridSLP, phaseGridRules, psP, List.append_assoc]
  rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  have hsub : 2 * k + 1 + j - (k + 1) - k = j := by omega
  rw [hsub, List.getElem?_append_left (by rw [mkListFrom_length]; exact hj)]
  exact mkListFrom_getElem (psPRule k) k j hj

theorem phaseGrid_rule_Q (k j : Nat) (hj : j < k) :
    (phaseGridSLP k).rules[psQ k j]? = some (.cat (psP k j) (psL k (k - 1))) := by
  simp only [phaseGridSLP, phaseGridRules, psQ, List.append_assoc]
  rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  have hsub : 3 * k + 1 + j - (k + 1) - k - k = j := by omega
  rw [hsub, List.getElem?_append_left (by rw [mkListFrom_length]; exact hj)]
  exact mkListFrom_getElem _ k j hj

theorem phaseGrid_rule_S (k j : Nat) (hj : j < k) :
    (phaseGridSLP k).rules[psS k j]? = some (.cat (psL k (k - 1)) (psP k j)) := by
  simp only [phaseGridSLP, phaseGridRules, psS, List.append_assoc]
  rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  have hsub : 4 * k + 1 + j - (k + 1) - k - k - k = j := by omega
  rw [hsub, List.getElem?_append_left (by rw [mkListFrom_length]; exact hj)]
  exact mkListFrom_getElem _ k j hj

theorem phaseGrid_rule_U (k j : Nat) (hj : j < k - 1) :
    (phaseGridSLP k).rules[psU k (j + 1)]? = some (.cat (psU k j) (psQ k (j + 1))) := by
  simp only [phaseGridSLP, phaseGridRules, psU, List.append_assoc]
  rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  have hsub : 5 * k + 1 + j - (k + 1) - k - k - k - k = j := by omega
  rw [hsub, List.getElem?_append_left (by rw [mkListFrom_length]; exact hj)]
  exact mkListFrom_getElem _ (k - 1) j hj

theorem phaseGrid_rule_V (k j : Nat) (hj : j < k - 1) :
    (phaseGridSLP k).rules[psV k (j + 1)]? = some (.cat (psV k j) (psS k (j + 1))) := by
  simp only [phaseGridSLP, phaseGridRules, psV, List.append_assoc]
  rw [List.getElem?_append_right (by rw [pow2ZeroRules_length]; omega), pow2ZeroRules_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  rw [List.getElem?_append_right (by rw [mkListFrom_length]; omega), mkListFrom_length]
  have hsub : 6 * k + j - (k + 1) - k - k - k - k - (k - 1) = j := by omega
  rw [hsub]
  exact mkListFrom_getElem _ (k - 1) j hj

theorem phaseGridSLP_wf (k : Nat) (hk : 2 ≤ k) : (phaseGridSLP k).WellFormed := by
  intro i l r h
  by_cases h1 : i ≤ k
  · rw [phaseGrid_rule_Z k i h1] at h
    split at h
    · simp at h
    · simp at h; rcases h with ⟨rfl, rfl⟩; omega
  · by_cases h2 : i < 2 * k + 1
    · have hi : i = psL k (i - (k + 1)) := by simp [psL]; omega
      rw [hi, phaseGrid_rule_L k (i - (k + 1)) (by omega)] at h
      cases hsub : i - (k + 1) with
      | zero => simp [hsub, psLRule] at h; rcases h with ⟨rfl, rfl⟩; omega
      | succ i' => simp [hsub, psLRule] at h; rcases h with ⟨rfl, rfl⟩; simp only [psL]; omega
    · by_cases h3 : i < 3 * k + 1
      · have hi : i = psP k (i - (2 * k + 1)) := by simp [psP]; omega
        rw [hi, phaseGrid_rule_P k (i - (2 * k + 1)) (by omega)] at h
        cases hsub : i - (2 * k + 1) with
        | zero => simp [hsub, psPRule] at h
        | succ j' => simp [hsub, psPRule] at h; rcases h with ⟨rfl, rfl⟩; simp only [psP]; omega
      · by_cases h4 : i < 4 * k + 1
        · have hi : i = psQ k (i - (3 * k + 1)) := by simp [psQ]; omega
          rw [hi, phaseGrid_rule_Q k (i - (3 * k + 1)) (by omega)] at h
          simp [psP, psL] at h; rcases h with ⟨rfl, rfl⟩; omega
        · by_cases h5 : i < 5 * k + 1
          · have hi : i = psS k (i - (4 * k + 1)) := by simp [psS]; omega
            rw [hi, phaseGrid_rule_S k (i - (4 * k + 1)) (by omega)] at h
            simp [psP, psL] at h; rcases h with ⟨rfl, rfl⟩; omega
          · by_cases h6 : i < 6 * k
            · have hi : i = psU k ((i - (5 * k + 1)) + 1) := by simp [psU]; omega
              rw [hi, phaseGrid_rule_U k (i - (5 * k + 1)) (by omega)] at h
              simp at h; rcases h with ⟨rfl, rfl⟩
              cases hsub : i - (5 * k + 1) <;> simp [psU, psQ] <;> omega
            · by_cases h7 : i < 7 * k - 1
              · have hi : i = psV k ((i - 6 * k) + 1) := by simp [psV]; omega
                rw [hi, phaseGrid_rule_V k (i - 6 * k) (by omega)] at h
                simp at h; rcases h with ⟨rfl, rfl⟩
                cases hsub : i - 6 * k <;> simp [psV, psS] <;> omega
              · rw [List.getElem?_eq_none (by
                  have hsz : (phaseGridSLP k).rules.length = 7 * k - 1 := phaseGridSLP_size k hk
                  omega)] at h
                cases h

theorem phaseGrid_eval_Z (k : Nat) (hk : 2 ≤ k) :
    ∀ t, t ≤ k → evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) t = repeatBits [false] (2 ^ t)
  | 0, _ => by
    rw [evalSLP_term _ _ (by simpa using phaseGrid_rule_Z k 0 (Nat.zero_le k))]; rfl
  | t + 1, ht => by
    have hr : (phaseGridSLP k).rules[t + 1]? = some (.cat t t) := by
      simpa using phaseGrid_rule_Z k (t + 1) ht
    rw [evalSLP_cat _ _ hr, phaseGrid_eval_Z k hk t (Nat.le_of_succ_le ht), ← repeatBits_add]
    congr 1; rw [Nat.pow_succ]; omega

theorem phaseGrid_eval_L (k : Nat) (hk : 2 ≤ k) :
    ∀ i, i < k → evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k i) =
      repeatBits [false] ((i + 1) * 2 ^ k)
  | 0, hi => by
    have hr := phaseGrid_rule_L k 0 hi
    rw [evalSLP_cat _ _ hr, phaseGrid_eval_Z k hk (k - 1) (by omega), ← repeatBits_add]
    congr 1
    cases k with
    | zero => omega
    | succ k' => simp [Nat.pow_succ]; omega
  | i + 1, hi => by
    have hr : (phaseGridSLP k).rules[psL k (i + 1)]? = some (.cat (psL k i) k) :=
      phaseGrid_rule_L k (i + 1) hi
    rw [evalSLP_cat _ _ hr, phaseGrid_eval_L k hk i (by omega),
        phaseGrid_eval_Z k hk k (Nat.le_refl k), ← repeatBits_add]
    congr 1; simp [Nat.succ_mul]

theorem phaseGrid_eval_P (k : Nat) (hk : 2 ≤ k) :
    ∀ j, j < k → evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psP k j) =
      repeatBits [false] (j + 1)
  | 0, hj => by
    rw [evalSLP_term _ _ (phaseGrid_rule_P k 0 hj)]; rfl
  | j + 1, hj => by
    have hr : (phaseGridSLP k).rules[psP k (j + 1)]? = some (.cat (psP k j) 0) :=
      phaseGrid_rule_P k (j + 1) hj
    rw [evalSLP_cat _ _ hr,
        phaseGrid_eval_P k hk j (by omega),
        phaseGrid_eval_Z k hk 0 (Nat.zero_le k), ← repeatBits_add]

theorem phaseGrid_eval_Q_eq_S (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psQ k j) =
    evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psS k j) := by
  rw [evalSLP_cat _ _ (phaseGrid_rule_Q k j hj),
      evalSLP_cat _ _ (phaseGrid_rule_S k j hj),
      phaseGrid_eval_P k hk j hj,
      phaseGrid_eval_L k hk (k - 1) (by omega),
      ← repeatBits_add, ← repeatBits_add, Nat.add_comm]

theorem phaseGrid_roots_equal (k : Nat) (hk : 2 ≤ k) :
    ∀ j, j < k →
      evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k j) =
      evalSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k j)
  | 0, hj => phaseGrid_eval_Q_eq_S k hk hj
  | j + 1, hj => by
    rw [evalSLP_cat _ _ (phaseGrid_rule_U k j (by omega)),
        evalSLP_cat _ _ (phaseGrid_rule_V k j (by omega)),
        phaseGrid_roots_equal k hk j (by omega),
        phaseGrid_eval_Q_eq_S k hk hj]

theorem phaseGrid_len_L (k : Nat) (hk : 2 ≤ k) {i : Nat} (hi : i < k) :
    lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k i) = (i + 1) * 2 ^ k := by
  rw [← lenSLP_eq_length, phaseGrid_eval_L k hk i hi, repeatBits_length]; simp

theorem phaseGrid_len_P (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psP k j) = j + 1 := by
  rw [← lenSLP_eq_length, phaseGrid_eval_P k hk j hj, repeatBits_length]; simp

theorem phaseGrid_len_Q (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psQ k j) = (j + 1) + k * 2 ^ k := by
  rw [lenSLP_cat _ _ (phaseGrid_rule_Q k j hj),
      phaseGrid_len_P k hk hj, phaseGrid_len_L k hk (by omega)]
  have h1 : k - 1 + 1 = k := by omega
  rw [h1]

theorem phaseGrid_len_S (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psS k j) = k * 2 ^ k + (j + 1) := by
  rw [lenSLP_cat _ _ (phaseGrid_rule_S k j hj),
      phaseGrid_len_L k hk (by omega), phaseGrid_len_P k hk hj]
  have h1 : k - 1 + 1 = k := by omega
  rw [h1]

theorem phaseGrid_len_U_eq_V (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k j) =
    lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k j) := by
  rw [← lenSLP_eq_length, ← lenSLP_eq_length, phaseGrid_roots_equal k hk j hj]

/-- Zero-slicing `Overlap(u, v, delta)` reachability with exact signed relative offset `delta : Int`
    (`pos_V - pos_U`, matching `TransportProver` and `ls10_bk_rs_v36` `verify_overlap`). -/
inductive SignedOverlapReach (g : BinarySLP) (hWF : g.WellFormed) (root1 root2 : Nat) :
    Nat → Nat → Int → Prop
  | init : SignedOverlapReach g hWF root1 root2 root1 root2 0
  | expU_left {u v l r : Nat} {Δ : Int} :
      SignedOverlapReach g hWF root1 root2 u v Δ →
      g.rules[u]? = some (.cat l r) →
      lenSLP g hWF v ≤ lenSLP g hWF u →
      SignedOverlapReach g hWF root1 root2 l v Δ
  | expU_right {u v l r : Nat} {Δ : Int} :
      SignedOverlapReach g hWF root1 root2 u v Δ →
      g.rules[u]? = some (.cat l r) →
      lenSLP g hWF v ≤ lenSLP g hWF u →
      SignedOverlapReach g hWF root1 root2 r v (Δ - (lenSLP g hWF l : Int))
  | expV_left {u v l r : Nat} {Δ : Int} :
      SignedOverlapReach g hWF root1 root2 u v Δ →
      g.rules[v]? = some (.cat l r) →
      lenSLP g hWF u < lenSLP g hWF v →
      SignedOverlapReach g hWF root1 root2 u l Δ
  | expV_right {u v l r : Nat} {Δ : Int} :
      SignedOverlapReach g hWF root1 root2 u v Δ →
      g.rules[v]? = some (.cat l r) →
      lenSLP g hWF u < lenSLP g hWF v →
      SignedOverlapReach g hWF root1 root2 u r (Δ + (lenSLP g hWF l : Int))

theorem phaseGrid_reaches_UV (k : Nat) (hk : 2 ≤ k) :
    ∀ d, d < k →
      SignedOverlapReach (phaseGridSLP k) (phaseGridSLP_wf k hk)
        (psU k (k - 1)) (psV k (k - 1))
        (psU k (k - 1 - d)) (psV k (k - 1 - d)) 0
  | 0, _ => by
    simp only [Nat.sub_zero]
    exact SignedOverlapReach.init
  | d + 1, hd => by
    have ih := phaseGrid_reaches_UV k hk d (by omega)
    let j := k - 1 - d
    have hj_lt : j < k := by omega
    have hUrule : (phaseGridSLP k).rules[psU k j]? = some (.cat (psU k (j - 1)) (psQ k j)) := by
      have h := phaseGrid_rule_U k (j - 1) (by omega)
      have hsub : j - 1 + 1 = j := by omega
      rwa [hsub] at h
    have hVrule : (phaseGridSLP k).rules[psV k j]? = some (.cat (psV k (j - 1)) (psS k j)) := by
      have h := phaseGrid_rule_V k (j - 1) (by omega)
      have hsub : j - 1 + 1 = j := by omega
      rwa [hsub] at h
    have hle : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k j) ≤
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k j) :=
      Nat.le_of_eq (phaseGrid_len_U_eq_V k hk hj_lt).symm
    have h1 := SignedOverlapReach.expU_left ih hUrule hle
    have hlt : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k (j - 1)) <
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k j) := by
      rw [phaseGrid_len_U_eq_V k hk (by omega), lenSLP_cat _ _ hVrule, phaseGrid_len_S k hk hj_lt]
      omega
    have h2 := SignedOverlapReach.expV_left h1 hVrule hlt
    have hsub2 : j - 1 = k - 1 - (d + 1) := by omega
    rwa [hsub2] at h2

theorem phaseGrid_reaches_QS (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    SignedOverlapReach (phaseGridSLP k) (phaseGridSLP_wf k hk)
      (psU k (k - 1)) (psV k (k - 1)) (psQ k j) (psS k j) 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    have h := phaseGrid_reaches_UV k hk (k - 1) (by omega)
    have hsub : k - 1 - (k - 1) = 0 := by omega
    rw [hsub] at h
    exact h
  · have hUV := phaseGrid_reaches_UV k hk (k - 1 - j) (by omega)
    have hsub : k - 1 - (k - 1 - j) = j := by omega
    rw [hsub] at hUV
    have hUrule : (phaseGridSLP k).rules[psU k j]? = some (.cat (psU k (j - 1)) (psQ k j)) := by
      have h := phaseGrid_rule_U k (j - 1) (by omega)
      have h1 : j - 1 + 1 = j := by omega
      rwa [h1] at h
    have hVrule : (phaseGridSLP k).rules[psV k j]? = some (.cat (psV k (j - 1)) (psS k j)) := by
      have h := phaseGrid_rule_V k (j - 1) (by omega)
      have h1 : j - 1 + 1 = j := by omega
      rwa [h1] at h
    have hle : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k j) ≤
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k j) :=
      Nat.le_of_eq (phaseGrid_len_U_eq_V k hk hj).symm
    have h1 := SignedOverlapReach.expU_right hUV hUrule hle
    have hlt : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psQ k j) <
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k j) := by
      rw [lenSLP_cat _ _ hVrule, phaseGrid_len_Q k hk hj, phaseGrid_len_S k hk hj]
      have hpos : 0 < lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k (j - 1)) := by
        rw [← lenSLP_eq_length]
        cases hj1 : j - 1 with
        | zero =>
          simp only [psV]
          rw [evalSLP_cat _ _ (phaseGrid_rule_S k 0 (by omega)), List.length_append,
              phaseGrid_eval_P k hk 0 (by omega), repeatBits_length]
          simp
        | succ m' =>
          rw [evalSLP_cat _ _ (phaseGrid_rule_V k m' (by omega)), List.length_append,
              evalSLP_cat _ _ (phaseGrid_rule_S k (m' + 1) (by omega)), List.length_append,
              phaseGrid_eval_P k hk (m' + 1) (by omega), repeatBits_length]
          simp; omega
      omega
    have h2 := SignedOverlapReach.expV_right h1 hVrule hlt
    have heqLen : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k (j - 1)) =
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k (j - 1)) :=
      phaseGrid_len_U_eq_V k hk (by omega)
    have hzero : (0 : Int) - (lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psU k (j - 1)) : Int) +
        (lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psV k (j - 1)) : Int) = 0 := by
      rw [heqLen]; omega
    rwa [hzero] at h2

theorem phaseGrid_reaches_LL_top (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    SignedOverlapReach (phaseGridSLP k) (phaseGridSLP_wf k hk)
      (psU k (k - 1)) (psV k (k - 1))
      (psL k (k - 1)) (psL k (k - 1)) (-((j + 1 : Nat) : Int)) := by
  have hQS := phaseGrid_reaches_QS k hk hj
  have hQrule := phaseGrid_rule_Q k j hj
  have hSrule := phaseGrid_rule_S k j hj
  have hle : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psS k j) ≤
      lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psQ k j) := by
    rw [phaseGrid_len_S k hk hj, phaseGrid_len_Q k hk hj]; omega
  have h1 := SignedOverlapReach.expU_right hQS hQrule hle
  rw [phaseGrid_len_P k hk hj] at h1
  have hlt : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k (k - 1)) <
      lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psS k j) := by
    rw [phaseGrid_len_L k hk (by omega), phaseGrid_len_S k hk hj]
    have h1' : k - 1 + 1 = k := by omega
    rw [h1']; omega
  have h2 := SignedOverlapReach.expV_left h1 hSrule hlt
  have hneg : (0 : Int) - ((j + 1 : Nat) : Int) = -((j + 1 : Nat) : Int) := by omega
  rwa [hneg] at h2

theorem phaseGrid_reaches_grid (k : Nat) (hk : 2 ≤ k) {j : Nat} (hj : j < k) :
    ∀ d, d < k →
      SignedOverlapReach (phaseGridSLP k) (phaseGridSLP_wf k hk)
        (psU k (k - 1)) (psV k (k - 1))
        (psL k (k - 1 - d)) (psL k (k - 1 - d)) (-((j + 1 : Nat) : Int))
  | 0, _ => by
    simp only [Nat.sub_zero]
    exact phaseGrid_reaches_LL_top k hk hj
  | d + 1, hd => by
    have ih := phaseGrid_reaches_grid k hk hj d (by omega)
    let i := k - 1 - d
    have hi_lt : i < k := by omega
    have hLrule : (phaseGridSLP k).rules[psL k i]? = some (.cat (psL k (i - 1)) k) := by
      have h := phaseGrid_rule_L k i hi_lt
      cases hi0 : i with
      | zero => omega
      | succ i' =>
        rw [hi0] at h
        simpa [psLRule] using h
    have hle : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k i) ≤
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k i) := Nat.le_refl _
    have h1 := SignedOverlapReach.expU_left ih hLrule hle
    have hlt : lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k (i - 1)) <
        lenSLP (phaseGridSLP k) (phaseGridSLP_wf k hk) (psL k i) := by
      rw [phaseGrid_len_L k hk (by omega), phaseGrid_len_L k hk hi_lt]
      have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have h1' : i - 1 + 1 = i := by omega
      rw [h1']
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    have h2 := SignedOverlapReach.expV_left h1 hLrule hlt
    have hsub : i - 1 = k - 1 - (d + 1) := by omega
    rwa [hsub] at h2

/-- Explicit list of `k * k` grid states `(psL k i, psL k i, -((j + 1 : Nat) : Int))`. -/
def gridRow (k j : Nat) : Nat → List (Nat × Nat × Int)
  | 0 => []
  | n + 1 => (psL k n, psL k n, -((j + 1 : Nat) : Int)) :: gridRow k j n

def gridAll (k : Nat) : Nat → List (Nat × Nat × Int)
  | 0 => []
  | m + 1 => gridRow k m k ++ gridAll k m

theorem gridRow_length (k j : Nat) : ∀ n, (gridRow k j n).length = n
  | 0 => rfl
  | n + 1 => by simp [gridRow, gridRow_length k j n]

theorem gridAll_length (k : Nat) : ∀ m, (gridAll k m).length = m * k
  | 0 => by simp [gridAll]
  | m + 1 => by
    simp only [gridAll, List.length_append, gridRow_length, gridAll_length k m, Nat.succ_mul]
    omega

theorem mem_gridRow_iff (k j : Nat) :
    ∀ n x, x ∈ gridRow k j n ↔ ∃ i < n, x = (psL k i, psL k i, -((j + 1 : Nat) : Int))
  | 0, x => by simp [gridRow]
  | n + 1, x => by
    simp only [gridRow, List.mem_cons, mem_gridRow_iff k j n x]
    constructor
    · intro h
      cases h with
      | inl hx => exact ⟨n, Nat.lt_succ_self n, hx⟩
      | inr hrest => rcases hrest with ⟨i, hi, hx⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
    · intro ⟨i, hi, hx⟩
      by_cases heq : i = n
      · left; subst heq; exact hx
      · right; exact ⟨i, by omega, hx⟩

theorem mem_gridAll_iff (k : Nat) :
    ∀ m x, x ∈ gridAll k m ↔ ∃ j < m, ∃ i < k, x = (psL k i, psL k i, -((j + 1 : Nat) : Int))
  | 0, x => by simp [gridAll]
  | m + 1, x => by
    simp only [gridAll, List.mem_append, mem_gridRow_iff, mem_gridAll_iff k m x]
    constructor
    · intro h
      cases h with
      | inl hr => rcases hr with ⟨i, hi, hx⟩; exact ⟨m, Nat.lt_succ_self m, i, hi, hx⟩
      | inr ha => rcases ha with ⟨j, hj, i, hi, hx⟩; exact ⟨j, Nat.lt_succ_of_lt hj, i, hi, hx⟩
    · intro ⟨j, hj, i, hi, hx⟩
      by_cases heq : j = m
      · left; subst heq; exact ⟨i, hi, hx⟩
      · right; exact ⟨j, by omega, i, hi, hx⟩

theorem gridRow_nodup (k j : Nat) : ∀ n, (gridRow k j n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [gridRow, List.nodup_cons]
    refine ⟨?_, gridRow_nodup k j n⟩
    intro hmem
    rw [mem_gridRow_iff] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    have h1 : psL k n = psL k i := congrArg Prod.fst heq
    simp only [psL] at h1
    omega

theorem gridAll_nodup (k : Nat) : ∀ m, (gridAll k m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [gridAll, List.nodup_append]
    refine ⟨gridRow_nodup k m k, gridAll_nodup k m, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [mem_gridRow_iff] at ha
    rw [mem_gridAll_iff] at hb
    rcases ha with ⟨i1, _, h1⟩
    rcases hb with ⟨j2, hj2, i2, _, h2⟩
    rw [h1] at h2
    have hΔ : (-((m + 1 : Nat) : Int)) = (-((j2 + 1 : Nat) : Int)) :=
      congrArg (fun p => p.2.2) h2
    omega

/--
**Theorem 4.1 (`pure_fplus_s1_omega_g2_witness`) — Constructive `S1` (`Pure-F+`) $\Omega(g^2)$ Separation**:
For EVERY `k ≥ 2`, `phaseGridSLP k` has size `7 * k - 1`, equal roots (`psU k (k-1)` and `psV k (k-1)`),
compiles via `compileSLPEqToFPlus` into a well-formed `Pure-F+` (`S1`) DAG of exact size **`7 * k + 3 = O(k)`**
fixing sentinel `(1, "0")`, AND zero-slicing `Overlap` reaches a **`Nodup` list of exact `k * k = Ω(g^2)`**
pairwise-distinct `(u, v, Δ)` states — unconditionally separating unrestricted `S1` (`Pure-F+`) from
bounded-residual `S3`!
-/
theorem pure_fplus_s1_omega_g2_witness (k : Nat) (hk : 2 ≤ k) :
    let g := phaseGridSLP k
    let hWF := phaseGridSLP_wf k hk
    let r1 := psU k (k - 1)
    let r2 := psV k (k - 1)
    have hr1 : r1 < g.size := by
      have hsz : g.size = 7 * k - 1 := phaseGridSLP_size k hk
      cases hkm : k - 1 with
      | zero => omega
      | succ m' => simp only [r1, psU, hkm]; omega
    have hr2 : r2 < g.size := by
      have hsz : g.size = 7 * k - 1 := phaseGridSLP_size k hk
      cases hkm : k - 1 with
      | zero => omega
      | succ m' => simp only [r2, psV, hkm]; omega
    g.size = 7 * k - 1 ∧
    (compileSLPEqToFPlus g r1 r2).size = 7 * k + 3 ∧
    evalDAG (compileSLPEqToFPlus g r1 r2) (compileSLPEqToFPlus_wf g hWF hr1 hr2)
      (g.size + 3) sentinelPt = sentinelPt ∧
    ∃ S : List (Nat × Nat × Int),
      S.Nodup ∧
      S.length = k * k ∧
      ∀ s ∈ S, SignedOverlapReach g hWF r1 r2 s.1 s.2.1 s.2.2 := by
  intro g hWF r1 r2 hr1 hr2
  have hsz := phaseGridSLP_size k hk
  have heq : evalSLP g hWF r1 = evalSLP g hWF r2 := phaseGrid_roots_equal k hk (k - 1) (by omega)
  refine ⟨hsz, ?_, ?_, gridAll k k, gridAll_nodup k k, gridAll_length k k, ?_⟩
  · rw [compileSLPEqToFPlus_size, hsz]; omega
  · exact (compileSLPEqToFPlus_fixed_point_iff g hWF hr1 hr2).mpr heq
  · intro s hs
    rw [mem_gridAll_iff] at hs
    rcases hs with ⟨j, hj, i, hi, rfl⟩
    have hreach := phaseGrid_reaches_grid k hk hj (k - 1 - i) (by omega)
    have hsub : k - 1 - (k - 1 - i) = i := by omega
    rwa [hsub] at hreach

/--
**Theorem 4.2 (`s4_utlc_dichotomy_bypasses_g2`) — Exact `S1 → S4` Closed-UTLC 3-Branch Dichotomy**:
Formalizes the three regimes explaining why closed UTLC traces on S8S10 bypass `PhaseShiftedCrossCut`'s
`Θ(g^2)` wall:
  1. **Observable Unfolding Tax (`Way-1`)**: whenever materializing an `m`-depth SLP requires
     `u ≥ 2 ^ m` native steps, even `m * m` `Transport` work is strictly `≤ (Nat.log2 u)^2`.
  2. **`dc = 0` Pure-Gauge Identity Collapse (`Same-NF Gauge Invariance`)**: any collision comparing
     identical wires `(r, r, 0)` resolves in a valid 1-step `MemoTrace` (`ptrHit`) of exact cost `1`,
     independent of unfolded bit-length `2^m`.
  3. **Mechanism B Rank-2 Squaring Regime (`Comm4_Sq`, `SqAltF0F1`)**: whenever the trace satisfies
     `(Nat.log2 N + 1)^2 ≤ N` with spine length/degree `≤ C * (Nat.log2 N + 1)` and wrapper
     degree `≤ D_w`, deterministic memoized `Transport` runs in `≤ ((C^2 + D_w) * N) * (3 + C_leaf * (log2 N + 1))`
     = `O(N log N)`.
-/
theorem s4_utlc_dichotomy_bypasses_g2 :
    (∀ m u : Nat, 2 ^ m ≤ u → m * m ≤ (Nat.log2 u) * (Nat.log2 u)) ∧
    (∀ (g : BinarySLP) (hWF : g.WellFormed) (r : Nat),
      ∃ tr : MemoTrace g hWF,
        tr.states = [⟨r, r, 0, 0, (evalSLP g hWF r).length⟩] ∧
        tr.totalWork = 1) ∧
    (∀ (g : BinarySLP) (hWF : g.WellFormed) (tr : MemoTrace g hWF)
        (isSpine : Nat → Bool) (spineNodes : List Nat) (N C D_w C_leaf : Nat),
      (∀ s ∈ tr.states, s.u < N) →
      (∀ s ∈ tr.states, isSpine s.u = true → s.u ∈ spineNodes) →
      spineNodes.length ≤ C * (Nat.log2 N + 1) →
      (∀ u ∈ spineNodes, degOf tr.states TransportState.u u ≤ C * (Nat.log2 N + 1)) →
      (∀ u < N, isSpine u = false → degOf tr.states TransportState.u u ≤ D_w) →
      (Nat.log2 N + 1) * (Nat.log2 N + 1) ≤ N →
      (∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 N + 1)) →
      tr.totalWork ≤ ((C * C + D_w) * N) * (3 + C_leaf * (Nat.log2 N + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m u hu
    have hlog : m ≤ Nat.log2 u := log2_ge_of_pow2_le hu
    exact Nat.mul_le_mul hlog hlog
  · intro g hWF r
    refine ⟨{
      states := [⟨r, r, 0, 0, (evalSLP g hWF r).length⟩]
      steps := [.ptrHit]
      stepCosts := [1]
      len_steps := rfl
      len_costs := rfl
      nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      valid := by
        intro k st step hst hstep
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hst hstep
          subst hst; subst hstep
          exact ⟨rfl, rfl⟩
        | succ k' =>
          simp at hst
    }, rfl, rfl⟩
  · intro g hWF tr isSpine spineNodes N C D_w C_leaf hb hcov hlen hsp hwr hsq hst
    exact (mechanism_b_spine_wrapper_near_linear tr isSpine spineNodes N C D_w C_leaf
      hb hcov hlen hsp hwr hsq hst).2

end S8S10.FPlusReachableSLPBounds
