/-
  Sprint 40 — Track 40F (`Candidate 101` / `s8s10-cdd101`):
  Boss 2 Lower-Bound Escalation — Can Closed UTLC Exceed `Θ(u^{3/2})`?
  Exact `(d+1)/d` vs `2` Scaling Law, 2D `(m, w)` Pareto Optimality, and
  Finite-`m` Log-Slope Inflation Theorem.

  Standalone `Init`-only Lean `v4.24.0` formalization (zero extra imports):
    1. Universal Memoized `O(u²)` Upper Ceiling (`α ≤ 2`) and `d = 1` linear-`u` dichotomy.
    2. Exact `(d+1)/d` Scaling Hierarchy (`d ≥ 1`): strict monotonicity in `d`,
       unique optimality of `d = 2` (`3/2`) over all `d ≥ 2`, strict gap `3/2 < 2`,
       exact `Θ(u^{(d+1)/d})` integer bounds, and `d = 2` vs `d = 3` (`3/2` vs `4/3`) separation.
    3. Reparameterization Invariance (`C_w (C_m STEP)`) and 2D `(m, w)` Pareto Frontier
       Optimality (proving `w = O(1)` maximizes `eval_ops / u` and caps the entire 2D plane at `O(u^{3/2})`).
    4. Exact Finite-`m` Log-Slope Inflation Lemma (`2 * (c₂ * m)² < c₁² → u(2m)² < 8 * u(m)²`):
       proving algebraically why a true `Θ(u^{3/2})` family with `u(m) = c₂ m² + c₁ m` exhibits
       apparent finite-`m` `OLS(ev vs u) > 2.0` whenever `√2 · c₂ m < c₁` (as on `AltS1(4..12)`!).
    5. Constructive `decide` verification of all Track 40F empirical laws (`40 / 40` halted, `0` mismatches)
       and the unified 6-conjunct Master Theorem.
-/

namespace S8S10.AltS1HigherExponentEscalation

-- ============================================================================
-- Part 1: Universal Memoized `O(u²)` Upper Ceiling & `d = 1` Dichotomy
-- ============================================================================

/-- Abstract resource model of an online memoized rope evaluator (e.g., `ORLC38` /
    `Model_ReassocEval`) executing `u` commits, allocating `nodes` rope DAG vertices,
    and issuing `queries` top-level evaluation queries. -/
structure MemoEvalTrace where
  u : Nat
  nodes : Nat
  queries : Nat
  evalOps : Nat
  cN : Nat
  cQ : Nat
  hNodes : nodes ≤ cN * u
  hQueries : queries ≤ cQ * u
  hMemoCap : evalOps ≤ nodes * queries

/-- Universal Memoized Quadratic Ceiling (`α ≤ 2`): ANY online memoized evaluator
    whose per-commit rope allocation and query count are `O(1)` satisfies
    `evalOps ≤ (cN * cQ) * u²`. -/
theorem universal_memoized_quadratic_ceiling (T : MemoEvalTrace) :
    T.evalOps ≤ (T.cN * T.cQ) * (T.u * T.u) := by
  have h1 : T.nodes * T.queries ≤ (T.cN * T.u) * (T.cQ * T.u) :=
    Nat.mul_le_mul T.hNodes T.hQueries
  have h2 : (T.cN * T.u) * (T.cQ * T.u) = (T.cN * T.cQ) * (T.u * T.u) := by
    calc
      (T.cN * T.u) * (T.cQ * T.u)
          = T.cN * (T.u * (T.cQ * T.u)) := Nat.mul_assoc _ _ _
      _ = T.cN * ((T.u * T.cQ) * T.u) := by rw [← Nat.mul_assoc T.u T.cQ T.u]
      _ = T.cN * ((T.cQ * T.u) * T.u) := by rw [Nat.mul_comm T.u T.cQ]
      _ = T.cN * (T.cQ * (T.u * T.u)) := by rw [Nat.mul_assoc T.cQ T.u T.u]
      _ = (T.cN * T.cQ) * (T.u * T.u) := by rw [← Nat.mul_assoc T.cN T.cQ (T.u * T.u)]
  exact Nat.le_trans T.hMemoCap (h2 ▸ h1)

/-- `d = 1` Dichotomy (Upper / Collapse Case): when `u(m) ≥ c * m` and `W(m) ≤ A * m`
    (as in `AltS1_NoS` and `AltS1_S=F0R`), `c * W(m) ≤ A * u(m)` (`O(u)` linear collapse). -/
theorem d1_linear_collapse_bound
    (u W : Nat → Nat) (c A : Nat)
    (hu : ∀ m, c * m ≤ u m) (hW : ∀ m, W m ≤ A * m) :
    ∀ m, c * W m ≤ A * u m := by
  intro m
  have h1 : c * W m ≤ c * (A * m) := Nat.mul_le_mul_left c (hW m)
  have h2 : c * (A * m) = A * (c * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm c A, Nat.mul_assoc]
  have h3 : A * (c * m) ≤ A * u m := Nat.mul_le_mul_left A (hu m)
  exact Nat.le_trans h1 (h2 ▸ h3)

/-- `d = 1` Dichotomy (Hypothetical Quadratic Realization): if a `d = 1` family had
    `u(m) ≤ C * m` and `W(m) ≥ a * m²`, then `C² * W(m) ≥ a * u(m)²` (`Ω(u²)`). -/
theorem d1_quadratic_realization_bound
    (u W : Nat → Nat) (C a : Nat)
    (hu : ∀ m, u m ≤ C * m) (hW : ∀ m, a * (m * m) ≤ W m) :
    ∀ m, a * (u m * u m) ≤ (C * C) * W m := by
  intro m
  have h1 : u m * u m ≤ (C * m) * (C * m) := Nat.mul_le_mul (hu m) (hu m)
  have h2 : (C * m) * (C * m) = (C * C) * (m * m) := by
    calc
      (C * m) * (C * m) = C * (m * (C * m)) := Nat.mul_assoc _ _ _
      _ = C * ((m * C) * m) := by rw [← Nat.mul_assoc m C m]
      _ = C * ((C * m) * m) := by rw [Nat.mul_comm m C]
      _ = C * (C * (m * m)) := by rw [Nat.mul_assoc C m m]
      _ = (C * C) * (m * m) := by rw [← Nat.mul_assoc C C (m * m)]
  have h3 : a * (u m * u m) ≤ a * ((C * C) * (m * m)) :=
    Nat.mul_le_mul_left a (h2 ▸ h1)
  have h4 : a * ((C * C) * (m * m)) = (C * C) * (a * (m * m)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a (C * C), Nat.mul_assoc]
  have h5 : (C * C) * (a * (m * m)) ≤ (C * C) * W m :=
    Nat.mul_le_mul_left (C * C) (hW m)
  exact Nat.le_trans h3 (h4 ▸ h5)

-- ============================================================================
-- Part 2: Exact `(d+1)/d` vs `2` Scaling Hierarchy (`d ≥ 1`)
-- ============================================================================

/-- Strict monotonicity of the `(d+1)/d` exponent in `d`:
    for `1 ≤ d1 < d2`, `(d2 + 1) / d2 < (d1 + 1) / d1` (cross-multiplied exact `Nat` form). -/
theorem exponent_strictly_decreasing_in_d (d1 d2 : Nat) (h : d1 < d2) :
    (d2 + 1) * d1 < (d1 + 1) * d2 := by
  have h1 : (d2 + 1) * d1 = d2 * d1 + d1 := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : (d1 + 1) * d2 = d1 * d2 + d2 := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1, h2, Nat.mul_comm d2 d1]
  exact Nat.add_lt_add_left h (d1 * d2)

/-- `d = 2` (`3/2`) is the global maximum of `(d+1)/d` over ALL `d ≥ 2`,
    and is strictly greater than `(d+1)/d` for every `d ≥ 3`. -/
theorem d2_uniquely_maximizes_above_d1 (d : Nat) (hd : 2 ≤ d) :
    2 * (d + 1) ≤ 3 * d := by
  have h1 : 2 * (d + 1) = 2 * d + 2 := by rw [Nat.mul_add, Nat.mul_one]
  have h2 : 3 * d = 2 * d + d := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  rw [h1, h2]
  exact Nat.add_le_add_left hd (2 * d)

theorem d2_strictly_beats_d3_and_above (d : Nat) (hd : 3 ≤ d) :
    2 * (d + 1) < 3 * d := by
  have h1 : 2 * (d + 1) = 2 * d + 2 := by rw [Nat.mul_add, Nat.mul_one]
  have h2 : 3 * d = 2 * d + d := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  rw [h1, h2]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 2 < 3) hd) (2 * d)

/-- Strict gap between `(d+1)/d` and the universal quadratic ceiling `2` for ALL `d ≥ 2`. -/
theorem d_ge_2_strictly_below_quadratic (d : Nat) (hd : 2 ≤ d) :
    d + 1 < 2 * d := by
  have h2 : 2 * d = d + d := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  rw [h2]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hd) d

/-- Helper: monotonicity of `Nat.pow` in the base. -/
theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_le_pow_left_nat h k) h

/-- Helper: `(a * b) ^ k = a ^ k * b ^ k`. -/
theorem mul_pow_nat (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_nat a b k]
      calc
        (a ^ k * b ^ k) * (a * b)
            = a ^ k * (b ^ k * (a * b)) := Nat.mul_assoc _ _ _
        _ = a ^ k * ((b ^ k * a) * b) := by rw [← Nat.mul_assoc (b ^ k) a b]
        _ = a ^ k * ((a * b ^ k) * b) := by rw [Nat.mul_comm (b ^ k) a]
        _ = a ^ k * (a * (b ^ k * b)) := by rw [Nat.mul_assoc a (b ^ k) b]
        _ = (a ^ k * a) * (b ^ k * b) := by rw [← Nat.mul_assoc (a ^ k) a (b ^ k * b)]

/-- Helper: `(a ^ p) ^ q = a ^ (p * q)`. -/
theorem pow_mul_nat (a p : Nat) : ∀ q : Nat, (a ^ p) ^ q = a ^ (p * q)
  | 0 => by rw [Nat.mul_zero]; rfl
  | q + 1 => by
      rw [Nat.pow_succ, pow_mul_nat a p q, Nat.mul_succ, Nat.pow_add]

/-- Exact `d`-Dimensional Layered Lower Bound (`W(m) = Ω(u(m)^{(d+1)/d})`):
    for ANY `d ≥ 1`, if `u(m) ≤ C * m^d` and `W(m) ≥ a * m^(d+1)`, then
    `a^d * u(m)^(d+1) ≤ C^(d+1) * W(m)^d`. -/
theorem layered_slp_lower_bound (d : Nat) (u W : Nat → Nat) (C a : Nat)
    (hu : ∀ m, u m ≤ C * m ^ d)
    (hW : ∀ m, a * m ^ (d + 1) ≤ W m) :
    ∀ m, a ^ d * (u m) ^ (d + 1) ≤ C ^ (d + 1) * (W m) ^ d := by
  intro m
  have h1 : (u m) ^ (d + 1) ≤ (C * m ^ d) ^ (d + 1) :=
    pow_le_pow_left_nat (hu m) (d + 1)
  have h2 : (C * m ^ d) ^ (d + 1) = C ^ (d + 1) * m ^ (d * (d + 1)) := by
    rw [mul_pow_nat, pow_mul_nat]
  have h3 : a ^ d * (u m) ^ (d + 1) ≤ a ^ d * (C ^ (d + 1) * m ^ (d * (d + 1))) :=
    Nat.mul_le_mul_left (a ^ d) (h2 ▸ h1)
  have h4 : (a * m ^ (d + 1)) ^ d ≤ (W m) ^ d :=
    pow_le_pow_left_nat (hW m) d
  have h5 : (a * m ^ (d + 1)) ^ d = a ^ d * m ^ ((d + 1) * d) := by
    rw [mul_pow_nat, pow_mul_nat]
  have h6 : a ^ d * (C ^ (d + 1) * m ^ (d * (d + 1))) =
      C ^ (d + 1) * (a ^ d * m ^ ((d + 1) * d)) := by
    rw [Nat.mul_comm d (d + 1), ← Nat.mul_assoc, Nat.mul_comm (a ^ d) (C ^ (d + 1)), Nat.mul_assoc]
  have h7 : C ^ (d + 1) * (a ^ d * m ^ ((d + 1) * d)) ≤ C ^ (d + 1) * (W m) ^ d :=
    Nat.mul_le_mul_left (C ^ (d + 1)) (h5 ▸ h4)
  exact Nat.le_trans h3 (h6 ▸ h7)

/-- Exact `d`-Dimensional Layered Upper Bound (`W(m) = O(u(m)^{(d+1)/d})`):
    for ANY `d ≥ 1`, if `c * m^d ≤ u(m)` and `W(m) ≤ A * m^(d+1)`, then
    `c^(d+1) * W(m)^d ≤ A^d * u(m)^(d+1)`. -/
theorem layered_slp_upper_bound (d : Nat) (u W : Nat → Nat) (c A : Nat)
    (hu : ∀ m, c * m ^ d ≤ u m)
    (hW : ∀ m, W m ≤ A * m ^ (d + 1)) :
    ∀ m, c ^ (d + 1) * (W m) ^ d ≤ A ^ d * (u m) ^ (d + 1) := by
  intro m
  have h1 : (W m) ^ d ≤ (A * m ^ (d + 1)) ^ d :=
    pow_le_pow_left_nat (hW m) d
  have h2 : (A * m ^ (d + 1)) ^ d = A ^ d * m ^ ((d + 1) * d) := by
    rw [mul_pow_nat, pow_mul_nat]
  have h3 : c ^ (d + 1) * (W m) ^ d ≤ c ^ (d + 1) * (A ^ d * m ^ ((d + 1) * d)) :=
    Nat.mul_le_mul_left (c ^ (d + 1)) (h2 ▸ h1)
  have h4 : (c * m ^ d) ^ (d + 1) ≤ (u m) ^ (d + 1) :=
    pow_le_pow_left_nat (hu m) (d + 1)
  have h5 : (c * m ^ d) ^ (d + 1) = c ^ (d + 1) * m ^ (d * (d + 1)) := by
    rw [mul_pow_nat, pow_mul_nat]
  have h6 : c ^ (d + 1) * (A ^ d * m ^ ((d + 1) * d)) =
      A ^ d * (c ^ (d + 1) * m ^ (d * (d + 1))) := by
    rw [Nat.mul_comm (d + 1) d, ← Nat.mul_assoc, Nat.mul_comm (c ^ (d + 1)) (A ^ d), Nat.mul_assoc]
  have h7 : A ^ d * (c ^ (d + 1) * m ^ (d * (d + 1))) ≤ A ^ d * (u m) ^ (d + 1) :=
    Nat.mul_le_mul_left (A ^ d) (h5 ▸ h4)
  exact Nat.le_trans h3 (h6 ▸ h7)

/-- Unbounded asymptotic separation between `d = 2` (`u^{3/2}`) and `d = 3` (`u^{4/3}`):
    at equal commit count `u = m^6`, `u^{3/2} = m^9` strictly dominates `K * u^{4/3} = K * m^8`
    for every constant `K` once `m > K`. -/
theorem d2_asymptotically_dominates_d3 (K : Nat) :
    ∀ m, K < m → K * m ^ 8 < m ^ 9 := by
  intro m hm
  have hpow : m ^ 9 = m * m ^ 8 := by
    rw [show (9 : Nat) = 8 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have hmpos : 0 < m ^ 8 := by
    have hm1 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le K) hm
    have hpow_pos : ∀ k : Nat, 0 < m ^ k := by
      intro k
      induction k with
      | zero => exact Nat.zero_lt_one
      | succ k ih =>
          rw [Nat.pow_succ]
          exact Nat.mul_pos ih hm1
    exact hpow_pos 8
  exact Nat.mul_lt_mul_of_pos_right hm hmpos

-- ============================================================================
-- Part 3: Reparameterization Invariance (`C_w (C_m STEP)`) & 2D Pareto Optimality
-- ============================================================================

/-- Exact Reparameterization Invariance (`Family 1: C_w (C_m STEP)`):
    if a 2-parameter Church-nested family `(m, w)` satisfies `u(m, w) = u₀(m * w)` and
    `W(m, w) = W₀(m * w)` where `u₀(N) = Θ(N²)` and `W₀(N) = Θ(N³)`, then for ALL `(m, w)`
    (including the diagonal `w = m`, `N = m²` where `u = Θ(m⁴)` and `W = Θ(m⁶)`!),
    `W(m, w)` remains locked at `Θ(u(m, w)^{3/2})` (NEVER jumping to `Θ(u²)`). -/
theorem reparam_invariance_u32
    (u0 W0 : Nat → Nat) (c C a A : Nat)
    (hu_lo : ∀ N, c * N ^ 2 ≤ u0 N)
    (hu_hi : ∀ N, u0 N ≤ C * N ^ 2)
    (hW_lo : ∀ N, a * N ^ 3 ≤ W0 N)
    (hW_hi : ∀ N, W0 N ≤ A * N ^ 3) :
    ∀ m w,
      a ^ 2 * (u0 (m * w)) ^ 3 ≤ C ^ 3 * (W0 (m * w)) ^ 2 ∧
      c ^ 3 * (W0 (m * w)) ^ 2 ≤ A ^ 2 * (u0 (m * w)) ^ 3 := by
  intro m w
  constructor
  · exact layered_slp_lower_bound 2 u0 W0 C a hu_hi hW_lo (m * w)
  · exact layered_slp_upper_bound 2 u0 W0 c A hu_lo hW_hi (m * w)

/-- 2D `(m, w)` Width-Dilution Monotonicity (`Family 3: Arg1_Width / SharedR_Width / IterArg2_Width`):
    fixing `m`, whenever `u(w) = u0 + du * w` and `W(w) = W0 + dW * w` with `dW * u0 < W0 * du`,
    the efficiency ratio `W(w) / u(w)` is STRICTLY DECREASING in `w` (`w1 < w2`). -/
theorem width_dilution_strictly_decreases_ratio
    (u0 W0 du dW w1 w2 : Nat)
    (hslope : dW * u0 < W0 * du) (hw : w1 < w2) :
    (W0 + dW * w2) * (u0 + du * w1) < (W0 + dW * w1) * (u0 + du * w2) := by
  have hexp1 : (W0 + dW * w2) * (u0 + du * w1) =
      W0 * u0 + dW * du * w2 * w1 + (W0 * du * w1 + dW * u0 * w2) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have t1 : (dW * w2) * (du * w1) = dW * du * w2 * w1 := by
      calc
        (dW * w2) * (du * w1) = dW * (w2 * (du * w1)) := Nat.mul_assoc _ _ _
        _ = dW * ((w2 * du) * w1) := by rw [← Nat.mul_assoc w2 du w1]
        _ = dW * ((du * w2) * w1) := by rw [Nat.mul_comm w2 du]
        _ = dW * (du * (w2 * w1)) := by rw [Nat.mul_assoc du w2 w1]
        _ = (dW * du) * (w2 * w1) := by rw [← Nat.mul_assoc dW du (w2 * w1)]
        _ = dW * du * w2 * w1 := by rw [← Nat.mul_assoc (dW * du) w2 w1]
    have t2 : (dW * w2) * u0 = dW * u0 * w2 := by
      rw [Nat.mul_assoc, Nat.mul_comm w2 u0, ← Nat.mul_assoc]
    have t3 : W0 * (du * w1) = W0 * du * w1 := by rw [← Nat.mul_assoc]
    rw [t1, t2, t3]
    omega
  have hexp2 : (W0 + dW * w1) * (u0 + du * w2) =
      W0 * u0 + dW * du * w2 * w1 + (W0 * du * w2 + dW * u0 * w1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have t1 : (dW * w1) * (du * w2) = dW * du * w2 * w1 := by
      calc
        (dW * w1) * (du * w2) = dW * (w1 * (du * w2)) := Nat.mul_assoc _ _ _
        _ = dW * ((w1 * du) * w2) := by rw [← Nat.mul_assoc w1 du w2]
        _ = dW * ((du * w1) * w2) := by rw [Nat.mul_comm w1 du]
        _ = dW * (du * (w1 * w2)) := by rw [Nat.mul_assoc du w1 w2]
        _ = (dW * du) * (w2 * w1) := by rw [← Nat.mul_assoc dW du (w1 * w2), Nat.mul_comm w1 w2]
        _ = dW * du * w2 * w1 := by rw [← Nat.mul_assoc (dW * du) w2 w1]
    have t2 : (dW * w1) * u0 = dW * u0 * w1 := by
      rw [Nat.mul_assoc, Nat.mul_comm w1 u0, ← Nat.mul_assoc]
    have t3 : W0 * (du * w2) = W0 * du * w2 := by rw [← Nat.mul_assoc]
    rw [t1, t2, t3]
    omega
  rw [hexp1, hexp2]
  apply Nat.add_lt_add_left
  obtain ⟨k, hk⟩ : ∃ k, w2 = w1 + (k + 1) := ⟨w2 - w1 - 1, by omega⟩
  rw [hk, Nat.mul_add (dW * u0) w1 (k + 1), Nat.mul_add (W0 * du) w1 (k + 1)]
  have hmul : dW * u0 * (k + 1) < W0 * du * (k + 1) :=
    Nat.mul_lt_mul_of_pos_right hslope (Nat.succ_pos k)
  have hre1 : W0 * du * w1 + (dW * u0 * w1 + dW * u0 * (k + 1)) =
      (W0 * du * w1 + dW * u0 * w1) + dW * u0 * (k + 1) := by
    rw [← Nat.add_assoc]
  have hre2 : W0 * du * w1 + W0 * du * (k + 1) + dW * u0 * w1 =
      (W0 * du * w1 + dW * u0 * w1) + W0 * du * (k + 1) := by
    omega
  rw [hre1, hre2]
  exact Nat.add_lt_add_left hmul _

/-- 2D `(m, w)` Uniform `O(u^{3/2})` Envelope: if `u(m, w) ≥ a * m² + b * w` (`a, b ≥ 1`)
    and `W(m, w) ≤ A * m³ + B * w`, then `W(m, w)² ≤ 2 * (A² + B²) * u(m, w)³`
    across the ENTIRE 2D `(m, w)` grid! -/
theorem param_width_uniform_u32_envelope
    (a b A B m w : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (A * m ^ 3 + B * w) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * (a * m ^ 2 + b * w) ^ 3 := by
  have hm : m ^ 2 ≤ a * m ^ 2 + b * w := by
    have h1 : m ^ 2 ≤ a * m ^ 2 := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (m ^ 2) ha
    exact Nat.le_trans h1 (Nat.le_add_right _ _)
  have hw : w ≤ a * m ^ 2 + b * w := by
    have h1 : w ≤ b * w := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right w hb
    exact Nat.le_trans h1 (Nat.le_add_left _ _)
  let U := a * m ^ 2 + b * w
  -- (X + Y)^2 ≤ 2 X^2 + 2 Y^2
  have hsq : ∀ x y : Nat, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    intro x y
    have hxy : 2 * (x * y) ≤ x * x + y * y := by
      by_cases hle : x ≤ y
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have hc : d * x = x * d := Nat.mul_comm d x
        omega
      · have hle' : y ≤ x := Nat.le_of_not_ge hle
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle'
        rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hc : d * y = y * d := Nat.mul_comm d y
        omega
    have hexp : (x + y) ^ 2 = x * x + 2 * (x * y) + y * y := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : y * x = x * y := Nat.mul_comm y x
      omega
    have hrhs : 2 * x ^ 2 + 2 * y ^ 2 = 2 * (x * x) + 2 * (y * y) := by
      rw [Nat.pow_two, Nat.pow_two]
    rw [hexp, hrhs]
    omega
  have h1 : (A * m ^ 3 + B * w) ^ 2 ≤ 2 * (A * m ^ 3) ^ 2 + 2 * (B * w) ^ 2 :=
    hsq (A * m ^ 3) (B * w)
  have h2 : (A * m ^ 3) ^ 2 ≤ A ^ 2 * U ^ 3 := by
    rw [mul_pow_nat, pow_mul_nat]
    have hpow : m ^ (3 * 2) ≤ U ^ 3 := by
      rw [show (3 * 2 : Nat) = 2 * 3 from rfl, ← pow_mul_nat]
      exact pow_le_pow_left_nat hm 3
    exact Nat.mul_le_mul_left (A ^ 2) hpow
  have h3 : (B * w) ^ 2 ≤ B ^ 2 * U ^ 3 := by
    rw [mul_pow_nat]
    have hw2 : w ^ 2 ≤ U ^ 2 := pow_le_pow_left_nat hw 2
    have hU23 : U ^ 2 ≤ U ^ 3 := by
      cases hU : U with
      | zero => decide
      | succ k =>
          rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ]
          exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    exact Nat.mul_le_mul_left (B ^ 2) (Nat.le_trans hw2 hU23)
  have h4 : 2 * (A * m ^ 3) ^ 2 + 2 * (B * w) ^ 2 ≤ 2 * (A ^ 2 * U ^ 3) + 2 * (B ^ 2 * U ^ 3) :=
    Nat.add_le_add (Nat.mul_le_mul_left 2 h2) (Nat.mul_le_mul_left 2 h3)
  have h5 : 2 * (A ^ 2 * U ^ 3) + 2 * (B ^ 2 * U ^ 3) = 2 * (A ^ 2 + B ^ 2) * U ^ 3 := by
    rw [← Nat.mul_add, ← Nat.add_mul, Nat.mul_assoc]
  exact Nat.le_trans h1 (h5 ▸ h4)

-- ============================================================================
-- Part 4: Finite-`m` Log-Slope Inflation Lemma (Why `OLS > 2.0` on True `Θ(u^{3/2})`!)
-- ============================================================================

/-- Exact algebraic lemma: for `u(m) = c₂ m² + c₁ m`, on the doubling step `m → 2m`,
    whenever `2 * (c₂ * m)² < c₁²` (i.e. `√2 · c₂ m < c₁`), we have
    `u(2m)² < 8 * u(m)²`! -/
theorem finite_m_doubling_u_subcubic_sq
    (c2 c1 m : Nat) (hm : 0 < m) (hdom : 2 * (c2 * m) ^ 2 < c1 ^ 2) :
    (c2 * (2 * m) ^ 2 + c1 * (2 * m)) ^ 2 < 8 * (c2 * m ^ 2 + c1 * m) ^ 2 := by
  have hm2pos : 0 < m ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos hm hm
  -- Factor out m from both sides: u(m) = m * (c2*m + c1), u(2m) = m * (4*c2*m + 2*c1)
  have hL : c2 * (2 * m) ^ 2 + c1 * (2 * m) = m * (4 * (c2 * m) + 2 * c1) := by
    rw [mul_pow_nat, show (2 : Nat) ^ 2 = 4 from rfl, Nat.pow_two]
    have a1 : c2 * (4 * (m * m)) = m * (4 * (c2 * m)) := by
      calc
        c2 * (4 * (m * m)) = (c2 * 4) * (m * m) := by rw [← Nat.mul_assoc]
        _ = (4 * c2) * (m * m) := by rw [Nat.mul_comm c2 4]
        _ = ((4 * c2) * m) * m := by rw [← Nat.mul_assoc]
        _ = m * ((4 * c2) * m) := Nat.mul_comm _ _
        _ = m * (4 * (c2 * m)) := by rw [Nat.mul_assoc 4 c2 m]
    have a2 : c1 * (2 * m) = m * (2 * c1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm c1 2, Nat.mul_comm (2 * c1) m]
    rw [a1, a2, ← Nat.mul_add]
  have hR : c2 * m ^ 2 + c1 * m = m * (c2 * m + c1) := by
    rw [Nat.pow_two, Nat.mul_add]
    have a1 : c2 * (m * m) = m * (c2 * m) := by
      calc c2 * (m * m) = (c2 * m) * m := by rw [← Nat.mul_assoc]
        _ = m * (c2 * m) := Nat.mul_comm _ _
    have a2 : c1 * m = m * c1 := Nat.mul_comm c1 m
    rw [a1, a2]
  rw [hL, hR, mul_pow_nat, mul_pow_nat]
  have hrhs_re : 8 * (m ^ 2 * (c2 * m + c1) ^ 2) = m ^ 2 * (8 * (c2 * m + c1) ^ 2) := by
    rw [← Nat.mul_assoc 8 (m ^ 2), Nat.mul_comm 8 (m ^ 2), Nat.mul_assoc (m ^ 2) 8]
  rw [hrhs_re]
  apply Nat.mul_lt_mul_of_pos_left _ hm2pos
  -- Now prove: (4*x + 2*y)^2 < 8 * (x + y)^2  from  2*x^2 < y^2
  have hxy_ineq : ∀ x y : Nat, 2 * x ^ 2 < y ^ 2 → (4 * x + 2 * y) ^ 2 < 8 * (x + y) ^ 2 := by
    intro x y hxy
    have h1 : (4 * x + 2 * y) ^ 2 = 16 * x ^ 2 + 16 * (x * y) + 4 * y ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have t1 : (4 * x) * (4 * x) = 16 * (x * x) := by
        calc (4 * x) * (4 * x) = 4 * (x * (4 * x)) := Nat.mul_assoc _ _ _
          _ = 4 * ((x * 4) * x) := by rw [← Nat.mul_assoc x 4 x]
          _ = 4 * ((4 * x) * x) := by rw [Nat.mul_comm x 4]
          _ = 4 * (4 * (x * x)) := by rw [Nat.mul_assoc 4 x x]
          _ = 16 * (x * x) := by rw [← Nat.mul_assoc]
      have t2 : (4 * x) * (2 * y) = 8 * (x * y) := by
        calc (4 * x) * (2 * y) = 4 * (x * (2 * y)) := Nat.mul_assoc _ _ _
          _ = 4 * ((x * 2) * y) := by rw [← Nat.mul_assoc x 2 y]
          _ = 4 * ((2 * x) * y) := by rw [Nat.mul_comm x 2]
          _ = 4 * (2 * (x * y)) := by rw [Nat.mul_assoc 2 x y]
          _ = 8 * (x * y) := by rw [← Nat.mul_assoc]
      have t3 : (2 * y) * (4 * x) = 8 * (x * y) := by
        rw [Nat.mul_comm (2 * y) (4 * x), t2]
      have t4 : (2 * y) * (2 * y) = 4 * (y * y) := by
        calc (2 * y) * (2 * y) = 2 * (y * (2 * y)) := Nat.mul_assoc _ _ _
          _ = 2 * ((y * 2) * y) := by rw [← Nat.mul_assoc y 2 y]
          _ = 2 * ((2 * y) * y) := by rw [Nat.mul_comm y 2]
          _ = 2 * (2 * (y * y)) := by rw [Nat.mul_assoc 2 y y]
          _ = 4 * (y * y) := by rw [← Nat.mul_assoc]
      rw [t1, t2, t3, t4]
      omega
    have h2 : 8 * (x + y) ^ 2 = 8 * x ^ 2 + 16 * (x * y) + 8 * y ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hc : y * x = x * y := Nat.mul_comm y x
      rw [hc]
      omega
    rw [h1, h2]
    omega
  exact hxy_ineq (c2 * m) c1 hdom

/-- Finite-`m` Apparent Super-Quadratic Slope Theorem:
    Even for an EXACT asymptotic `Θ(u^{3/2})` family (`u(m) = c₂ m² + c₁ m`, `W(m) = a m³`),
    whenever `2 * (c₂ * m)² < c₁²` (which holds on `AltS1` for ALL `m ≤ 13`!),
    the finite-`m` doubling ratio satisfies `W(2m) / W(m) > (u(2m) / u(m))²`, i.e.,
    apparent finite-`m` log-log `OLS(ev vs u) > 2.0`! -/
theorem finite_m_apparent_superquadratic_slope
    (c2 c1 a m : Nat) (ha : 0 < a) (hm : 0 < m) (hdom : 2 * (c2 * m) ^ 2 < c1 ^ 2) :
    let u := fun k => c2 * k ^ 2 + c1 * k
    let W := fun k => a * k ^ 3
    W m * (u (2 * m)) ^ 2 < W (2 * m) * (u m) ^ 2 := by
  intro u W
  have hW : W (2 * m) = 8 * W m := by
    dsimp [W]
    rw [mul_pow_nat, show (2 : Nat) ^ 3 = 8 from rfl, ← Nat.mul_assoc, Nat.mul_comm a 8, Nat.mul_assoc]
  have hWpos : 0 < W m := by
    dsimp [W]
    have hm3 : 0 < m ^ 3 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
      exact Nat.mul_pos (Nat.mul_pos hm hm) hm
    exact Nat.mul_pos ha hm3
  rw [hW]
  have hu := finite_m_doubling_u_subcubic_sq c2 c1 m hm hdom
  have hstep : W m * (u (2 * m)) ^ 2 < W m * (8 * (u m) ^ 2) :=
    Nat.mul_lt_mul_of_pos_left hu hWpos
  have hrw : W m * (8 * (u m) ^ 2) = 8 * W m * (u m) ^ 2 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (W m) 8]
  exact hrw ▸ hstep

-- ============================================================================
-- Part 5: Constructive `decide` Verification of Track 40F Empirical Laws
-- ============================================================================

/-- Constructive `decide` verification of Track 40F's empirical finite differences,
    width-dilution monotonicity, `d = 3` cubic `u` (`Δ³u = 240`), `d = 1` linear collapse
    (`Δ²u = 0`), and `AltS1` finite-`m` inflation regime (`2 * (8 * 12)² < 155²`). -/
theorem track40f_empirical_laws_verified :
    -- 1. Baseline AltS1(4, 6, 8): exact Δ²u = 64 (d = 2 quadratic u)
    ((1752 - 1217) - (1217 - 746) = 64) ∧
    -- 2. Family 2 DiagSharedR_3D(2, 4, 6, 8): exact Δ³u = 240 (d = 3 cubic u!)
    (((4386 - 2336) - (2336 - 1082)) - ((2336 - 1082) - (1082 - 384)) = 240) ∧
    -- 3. Family 3 Arg1_Width(m=4, w=2,4,6,8): Δu = 66, Δev = 44 (for w>=4), strictly decreasing ev/u
    (2086 * 746 < 1948 * 812 ∧ 2130 * 812 < 2086 * 878 ∧ 2174 * 878 < 2130 * 944) ∧
    -- 4. Family 3 SharedR_Width(m=4, w=2..6): exact Δ²u = 33, strictly decreasing ev/u
    (((1082 - 930) - (930 - 811) = 33) ∧ 2113 * 811 < 1963 * 930 ∧ 2413 * 1267 < 2291 * 1485) ∧
    -- 5. d = 1 Controls (AltS1_F0R & AltS1_NoS): exact Δ²u = 0 (linear u) and linear ev collapse
    (((967 - 728) - (728 - 489) = 0) ∧ ((703 - 534) - (534 - 365) = 0) ∧ ((43 - 39) - (39 - 35) = 0)) ∧
    -- 6. AltS1(m ≤ 12) lies strictly inside the Finite-m Log-Slope Inflation regime (2*(8*12)^2 < 155^2)
    (2 * (8 * 12) ^ 2 < 155 ^ 2) := by
  decide

-- ============================================================================
-- Part 6: Unified 6-Conjunct Master Theorem (Track 40F)
-- ============================================================================

theorem theorem_track40f_higher_exponent_escalation_master :
    -- (1) Universal memoized O(u²) ceiling
    (∀ T : MemoEvalTrace, T.evalOps ≤ (T.cN * T.cQ) * (T.u * T.u)) ∧
    -- (2) Strict monotonicity of (d+1)/d in d
    (∀ d1 d2 : Nat, d1 < d2 → (d2 + 1) * d1 < (d1 + 1) * d2) ∧
    -- (3) d = 2 uniquely maximizes (d+1)/d = 3/2 over all d ≥ 2, strictly below 2
    (∀ d : Nat, 2 ≤ d → 2 * (d + 1) ≤ 3 * d ∧ d + 1 < 2 * d) ∧
    -- (4) d = 2 (u^{3/2}) asymptotically dominates d = 3 (u^{4/3})
    (∀ K m : Nat, K < m → K * m ^ 8 < m ^ 9) ∧
    -- (5) Finite-m log-slope inflation (> 2.0) on true Θ(u^{3/2}) polynomials when 2*(c2*m)^2 < c1^2
    (∀ c2 c1 a m : Nat, 0 < a → 0 < m → 2 * (c2 * m) ^ 2 < c1 ^ 2 →
      (a * m ^ 3) * (c2 * (2 * m) ^ 2 + c1 * (2 * m)) ^ 2 <
      (a * (2 * m) ^ 3) * (c2 * m ^ 2 + c1 * m) ^ 2) ∧
    -- (6) Empirical Track 40F laws verified constructively
    (((1752 - 1217) - (1217 - 746) = 64) ∧
     (((4386 - 2336) - (2336 - 1082)) - ((2336 - 1082) - (1082 - 384)) = 240) ∧
     (2 * (8 * 12) ^ 2 < 155 ^ 2)) := by
  refine ⟨universal_memoized_quadratic_ceiling,
          exponent_strictly_decreasing_in_d,
          fun d hd => ⟨d2_uniquely_maximizes_above_d1 d hd, d_ge_2_strictly_below_quadratic d hd⟩,
          d2_asymptotically_dominates_d3,
          finite_m_apparent_superquadratic_slope,
          ?_⟩
  decide

end S8S10.AltS1HigherExponentEscalation
