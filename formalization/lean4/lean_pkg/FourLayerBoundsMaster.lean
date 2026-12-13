/-!
# Track 25J — Master Four-Layer Formalized Complexity Architecture & Model Separation Hierarchy
# (`FourLayerBoundsMaster.lean`)

100% standalone (`Init`-only, zero Mathlib, zero external imports), zero-`sorry`, zero-warning,
zero-custom-axiom, zero-`native_decide` Lean 4.24.0 mechanization for Candidate 101 (`s8s10-cdd101`).
Drops directly into `s8s10-cdd101/formalization/lean4/lean_pkg/` and aligns interface-for-interface
with upstream `s8s10-bookkeeping` (`S8S10/PrefixCostCertificate.lean`,
`S8S10/HardwareCostCertificate.lean`, `S8S10/RAMPotentialCertificate.lean`).

## Architecture Overview

1. **PART 0 — Canonical Cost-Bound Primitives & Asymptotic Arithmetic**:
   - `CostBound`, `linearBound`, `nearLinearBound`, `polyBound`, `polylog`.
   - Complexity hierarchy inclusions (`linearBound_le_nearLinearBound`, `nearLinearBound_le_polyBound`).
   - Constructive growth lemmas (`pow2_eventually_beats_linear`, `poly_lt_two_pow`, `log2_mono`).

2. **PART 1 — Layer 1 → Layer 2: Asperti–Mairson Non-Elementary Gap (`(n, f) ↛ u`)**:
   - Defines `expTower k m` (`2^{2^{...^m}}` of height `k`) and proves monotonicity and strict growth.
   - Formalizes `AspertiMairsonWitness` (`n d + f d ≤ c₁ * d + c₂` while `expTower d 2 ≤ u d`)
     and constructs `canonicalAMWitness`.
   - Proves `theorem_layer1_to_layer2_non_elementary_gap` and `theorem_no_fixed_poly_tower_bounds_u`:
     no fixed-height exponential tower (even raised to any polynomial power) in `n + f` can bound `u`,
     formally establishing `N = 1 + n + u` as the canonical complexity baseline.

3. **PART 2 — Layer 2 → Layer 3: Physical Prefix Certificate (`u → u + b`) & BipolarAF `(4, 6, 21) ⇒ 14u`**:
   - Formalizes `PrefixCertificate` matching `S8S10.PrefixCost.Certificate` (`1 + born + Φ(s') ≤ Φ(s) + credit`).
   - Proves `theorem_layer2_to_layer3_prefix_bound` and `theorem_layer2_to_layer3_no_infinite_silent`.
   - Instantiates the BipolarAF `(w_pure = 4, w_two = 6, rate = 21)` absorbing-fusion certificate:
     * `theorem_bipolarAF_4_6_21_prefix_bound`: `initMgrs + traceWork + Φ(sEnd) ≤ 5 * n + 21 * u ≤ 21 * (1 + n + u)`
     * `theorem_bipolarAF_silent_14u`: arbitrary placement `A` ⇒ `numSilent ≤ 14 * u` (`totalSteps ≤ 15 * u`)
     * `theorem_bipolarAF_silent_8u_allLAPP`: pre-absorbed `allLAPP` ⇒ `numSilent ≤ 8 * u` (`totalSteps ≤ 9 * u`).

4. **PART 3 — Layer 3 → Layer 4: RAM Potential `Ψ`, `checkCost ≤ 8 |dag|`, `allLAPP`/`PolySatBK` `PolyRAM`,
   Zero-Leak Memory, and Master Unification Theorem**:
   - 4-component RAM potential `Ψ(s) = Φ_net + Φ_rope + Φ_query + Φ_memory` (`theorem_ram_potential4_prefix_bound`).
   - Physical-to-RAM factorization (`theorem_physical_to_ram_factorization`).
   - Deterministic proof-DAG certificate verification (`checkCost ≤ 8 * |dag|`, `theorem_cert_verification_linear_8x`).
   - `allLAPP` VBF-SLP `PolyRAM` criterion (`theorem_allLAPP_slpeq_polyram`).
   - `PolySatBK` finite-event witness (`sigs.length ≤ L * u^k`) & monotone Horn saturation `Det-PolyRAM`
     (`theorem_finite_event_witness_poly_width`, `theorem_horn_saturation_det_polyram`).
   - Zero-leak memory & fixed `K`-slot inline cache conservation (`theorem_zero_leak_memory_bound`).
   - **Master Composable Theorem (`theorem_four_layer_master_unification`)**:
     `FourLayerCertifiedMachine → PhysicalBound ∧ RAMBound ∧ ZeroLeakMemoryBound`, plus concrete
     instantiations for BipolarAF + Polylog `Ψ`, BipolarAF + `allLAPP` VBF-SLP, and BipolarAF + `PolySatBK`.

5. **PART 4 — Formal Model Separation Hierarchy Theorem**:
   - Machine-checked inclusions and strict witness-family separations:
     `Eager Explicit ⊊ Model W3 (Strict LCOIN) ⊊ Memo-Free Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2) ⊆ Word-RAM (Model W1)`
     (`theorem_model_separation_hierarchy`).
-/

namespace S8S10.FourLayerBoundsMaster

/-! ============================================================================
    PART 0 — Canonical Cost-Bound Primitives & Asymptotic Arithmetic
    ============================================================================ -/

/-- Cost bound function over `(n, u)` where `n` is initial compiled net size
    and `u` is reference structural commit count (matches `S8S10.Cost.Bound`). -/
abbrev CostBound := Nat → Nat → Nat

/-- Polylogarithmic factor `(Nat.log2 (2 + N) + 1) ^ c`. -/
def polylog (N c : Nat) : Nat :=
  (Nat.log2 (2 + N) + 1) ^ c

/-- Strict linear bound `c * (1 + n + u)`. -/
def linearBound (c : Nat) : CostBound :=
  fun n u => c * (1 + n + u)

/-- Quasilinear bound `c * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) ^ k`. -/
def nearLinearBound (c k : Nat) : CostBound :=
  fun n u => c * (1 + n + u) * polylog (n + u) k

/-- Polynomial bound `c * (1 + n + u) ^ k`. -/
def polyBound (c k : Nat) : CostBound :=
  fun n u => c * (1 + n + u) ^ k

theorem polylog_pos (N c : Nat) : 1 ≤ polylog N c := by
  unfold polylog
  exact Nat.one_le_pow c (Nat.log2 (2 + N) + 1) (Nat.succ_pos _)

theorem polylog_mul (N k c : Nat) :
    polylog N k * polylog N c = polylog N (k + c) := by
  unfold polylog
  exact (Nat.pow_add (Nat.log2 (2 + N) + 1) k c).symm

/-- Monotonicity of `Nat.log2` (`Init`-only). -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    have h0 : Nat.log2 0 = 0 := by decide
    rw [h0]
    exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    rw [Nat.le_log2 hb]
    have hpow : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp (Nat.le_refl _)
    exact Nat.le_trans hpow h

theorem polylog_mono {N₁ N₂ : Nat} (h : N₁ ≤ N₂) (c : Nat) :
    polylog N₁ c ≤ polylog N₂ c := by
  unfold polylog
  apply Nat.pow_le_pow_left
  have hl := log2_mono (show 2 + N₁ ≤ 2 + N₂ by omega)
  omega

/-- Complexity hierarchy: `LinearBound ≤ NearLinearBound` (`k = 0`). -/
theorem linearBound_le_nearLinearBound (c n u : Nat) :
    linearBound c n u ≤ nearLinearBound c 0 n u := by
  simp [linearBound, nearLinearBound, polylog]

/-- Complexity hierarchy: `NearLinearBound ≤ PolyBound`. -/
theorem nearLinearBound_le_polyBound (c k n u : Nat) :
    nearLinearBound c k n u ≤ polyBound (c * 2 ^ k) (k + 1) n u := by
  unfold nearLinearBound polyBound polylog
  have hlog : Nat.log2 (2 + (n + u)) + 1 ≤ 2 * (1 + n + u) := by
    by_cases h0 : n + u = 0
    · have hn : n = 0 := by omega
      have hu : u = 0 := by omega
      subst hn; subst hu; decide
    · have hle : Nat.log2 (2 + (n + u)) ≤ 2 + (n + u) := Nat.log2_le_self _
      omega
  have hpow : (Nat.log2 (2 + (n + u)) + 1) ^ k ≤ (2 * (1 + n + u)) ^ k :=
    Nat.pow_le_pow_left hlog k
  calc
    c * (1 + n + u) * (Nat.log2 (2 + (n + u)) + 1) ^ k
        ≤ c * (1 + n + u) * (2 * (1 + n + u)) ^ k := Nat.mul_le_mul_left _ hpow
    _ = c * (1 + n + u) * (2 ^ k * (1 + n + u) ^ k) := by rw [Nat.mul_pow]
    _ = (c * 2 ^ k) * (1 + n + u) ^ (k + 1) := by
          rw [Nat.pow_succ]; ac_rfl

/-- Elementary bound `q + 1 ≤ 2 ^ q`. -/
theorem succ_le_two_pow : ∀ q : Nat, q + 1 ≤ 2 ^ q
  | 0 => by decide
  | q + 1 => by
    have ih := succ_le_two_pow q
    rw [Nat.pow_succ']
    omega

/-- Elementary polynomial-vs-exponential domination:
    `P * n ^ k < 2 ^ n` for all `n ≥ (k + 1) * (P * (k + 1) ^ k)`. -/
theorem poly_lt_two_pow (P k : Nat) :
    ∀ n : Nat, (k + 1) * (P * (k + 1) ^ k) ≤ n → P * n ^ k < 2 ^ n := by
  intro n hn
  let s := k + 1
  have hs_pos : 0 < s := Nat.zero_lt_succ k
  let q := n / s
  have hq_ge : P * s ^ k ≤ q := by
    have hmul : s * (P * s ^ k) ≤ n := hn
    exact (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hsq_le : s * q ≤ n := Nat.mul_div_le n s
  have hn_lt : n < s * (q + 1) := by
    have hmod : n % s < s := Nat.mod_lt n hs_pos
    have hdiv : s * q + n % s = n := Nat.div_add_mod n s
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hn_pow : n ^ k ≤ (s * (q + 1)) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) k
  rw [Nat.mul_pow] at hn_pow
  have hP_lt_2q : P * s ^ k < 2 ^ q := by
    have h1 := succ_le_two_pow q
    omega
  have hq1_pow : (q + 1) ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left (succ_le_two_pow q) k
  have hq1_pos : 0 < (q + 1) ^ k := Nat.pow_pos (Nat.zero_lt_succ q)
  have hstep1 : P * n ^ k ≤ (P * s ^ k) * (q + 1) ^ k := by
    calc P * n ^ k ≤ P * (s ^ k * (q + 1) ^ k) := Nat.mul_le_mul_left P hn_pow
      _ = (P * s ^ k) * (q + 1) ^ k := by rw [Nat.mul_assoc]
  have hstep2 : (P * s ^ k) * (q + 1) ^ k < 2 ^ q * (q + 1) ^ k :=
    Nat.mul_lt_mul_of_pos_right hP_lt_2q hq1_pos
  have hstep3 : 2 ^ q * (q + 1) ^ k ≤ 2 ^ q * (2 ^ q) ^ k :=
    Nat.mul_le_mul_left (2 ^ q) hq1_pow
  have hstep4 : 2 ^ q * (2 ^ q) ^ k = 2 ^ (s * q) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    show q + q * k = (k + 1) * q
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k q, Nat.add_comm]
  have hstep5 : 2 ^ (s * q) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hsq_le
  omega

/-- Elementary growth lemma: `2 ^ d` eventually beats any linear `a * d + b`. -/
theorem pow2_eventually_beats_linear (a b : Nat) :
    ∃ D : Nat, ∀ d : Nat, D ≤ d → a * d + b < 2 ^ d := by
  let P := a + b
  let D := max 1 (2 * (P * 2))
  refine ⟨D, fun d hd => ?_⟩
  have h1 : 1 ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
  have h2 : (1 + 1) * (P * (1 + 1) ^ 1) ≤ d := by
    have hd2 := Nat.le_trans (Nat.le_max_right _ _) hd
    simpa [Nat.pow_one] using hd2
  have hlt := poly_lt_two_pow P 1 d h2
  simp only [Nat.pow_one] at hlt
  have hb_le : b ≤ b * d := Nat.le_mul_of_pos_right b (by omega)
  have hlin : a * d + b ≤ P * d := by
    simp only [P]
    rw [Nat.add_mul]
    omega
  omega

private theorem pow2_le_implies_le_log2 {k y : Nat} (hk : 2 ^ k ≤ y) :
    k ≤ Nat.log2 y := by
  have hy_pos : y ≠ 0 := by
    have hp := Nat.two_pow_pos k
    omega
  exact (Nat.le_log2 hy_pos).mpr hk

private theorem pow2_log2_le {k : Nat} (hk : 0 < k) :
    2 ^ Nat.log2 k ≤ k :=
  (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

private theorem lt_pow2_log2_succ (k : Nat) :
    k < 2 ^ (Nat.log2 k + 1) := by
  by_cases hk : k = 0
  · subst hk; decide
  · exact (Nat.log2_lt hk).mp (Nat.lt_succ_self _)

/-! ============================================================================
    PART 1 — Layer 1 → Layer 2: Asperti–Mairson Non-Elementary Gap (`(n, f) ↛ u`)
    ============================================================================ -/

/-- Iterated base-2 exponential tower `expTower k m = 2^{2^{...^m}}` of height `k`. -/
def expTower : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => 2 ^ (expTower k m)

theorem expTower_zero (m : Nat) : expTower 0 m = m := rfl

theorem expTower_succ (k m : Nat) : expTower (k + 1) m = 2 ^ (expTower k m) := rfl

theorem expTower_mono_arg (k : Nat) {a b : Nat} (h : a ≤ b) :
    expTower k a ≤ expTower k b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [expTower]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ih

theorem expTower_lt_succ_height (k m : Nat) :
    expTower k m < expTower (k + 1) m := by
  simp only [expTower]
  exact Nat.lt_pow_self (by decide : 1 < 2)

theorem expTower_mono_height {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (m : Nat) :
    expTower k₁ m ≤ expTower k₂ m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (expTower_lt_succ_height _ m))

theorem expTower_strict_mono_arg (k : Nat) {a b : Nat} (h : a < b) :
    expTower k a < expTower k b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [expTower]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) ih

theorem expTower_add_height (k₁ k₂ m : Nat) :
    expTower k₁ (expTower k₂ m) = expTower (k₁ + k₂) m := by
  induction k₁ with
  | zero => simp [expTower]
  | succ k₁ ih =>
    simp only [expTower, ih]
    have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
    rw [hadd, expTower]

/-- An Asperti–Mairson non-elementary witness family:
    terms indexed by tower depth `d` with linear initial size + optimal β-family count
    `n d + f d ≤ c₁ * d + c₂`, yet non-elementary structural interaction count
    `expTower d 2 ≤ u d`. -/
structure AspertiMairsonWitness where
  n : Nat → Nat
  f : Nat → Nat
  u : Nat → Nat
  c₁ : Nat
  c₂ : Nat
  nf_linear : ∀ d, n d + f d ≤ c₁ * d + c₂
  u_non_elementary : ∀ d, expTower d 2 ≤ u d

/-- Canonical constructive Asperti–Mairson witness family realizing `expTower d 2 ≤ u d`
    with linear `n d + f d = 2 * d + 2`. -/
def canonicalAMWitness : AspertiMairsonWitness where
  n d := d + 1
  f d := d + 1
  u d := expTower d 2
  c₁ := 2
  c₂ := 2
  nf_linear d := by omega
  u_non_elementary d := Nat.le_refl _

/-- Elementary bound `2 * t ≤ 2 ^ t` for all `t : Nat`. -/
private theorem two_mul_le_two_pow : ∀ t : Nat, 2 * t ≤ 2 ^ t
  | 0 => by decide
  | 1 => by decide
  | t + 2 => by
    have ih := two_mul_le_two_pow (t + 1)
    have hge2 : 2 ≤ 2 ^ (t + 1) := by
      have := Nat.two_pow_pos t
      rw [Nat.pow_succ]
      omega
    rw [Nat.pow_succ]
    omega

/-- **Layer 1 → Layer 2 Theorem (`theorem_layer1_to_layer2_non_elementary_gap`):**
    For ANY Asperti–Mairson witness family `W`, ANY fixed elementary tower height `H`,
    and ANY linear scaling `A * (n d + f d) + B`, there exists an explicit threshold `d₀`
    such that for ALL `d ≥ d₀`:
      `expTower H (A * (W.n d + W.f d) + B) < W.u d`.
    Hence `u` cannot be bounded by any fixed exponential tower in `n + f`! -/
theorem theorem_layer1_to_layer2_non_elementary_gap
    (W : AspertiMairsonWitness) (H A B : Nat) :
    ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d →
      expTower H (A * (W.n d + W.f d) + B) < W.u d := by
  let linA := A * W.c₁
  let linB := A * W.c₂ + B
  rcases pow2_eventually_beats_linear linA (linA * (H + 1) + linB) with ⟨K, hK⟩
  refine ⟨K + H + 1, fun d hd => ?_⟩
  let k := d - (H + 1)
  have hk_ge : K ≤ k := by omega
  have hd_eq : d = k + (H + 1) := by omega
  have hlin_nf : A * (W.n d + W.f d) + B ≤ linA * k + (linA * (H + 1) + linB) := by
    have hnf := W.nf_linear d
    have h1 : A * (W.n d + W.f d) ≤ A * (W.c₁ * d + W.c₂) := Nat.mul_le_mul_left A hnf
    have h2 : A * (W.c₁ * d + W.c₂) = linA * d + A * W.c₂ := by
      simp only [linA]
      rw [Nat.mul_add, Nat.mul_assoc]
    have h3 : linA * d = linA * k + linA * (H + 1) := by
      rw [hd_eq, Nat.mul_add]
    simp only [linB]
    omega
  have hlt_pow : A * (W.n d + W.f d) + B < 2 ^ k := by
    have hbeat := hK k hk_ge
    omega
  have hpow_le_tower : ∀ m : Nat, 2 ^ m ≤ expTower (m + 1) 2 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 * 2 ^ m ≤ 2 ^ (2 ^ m) := two_mul_le_two_pow (2 ^ m)
      have h3 : 2 ^ (2 ^ m) ≤ 2 ^ (expTower (m + 1) 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) ih
      change 2 ^ (m + 1) ≤ 2 ^ (expTower (m + 1) 2)
      omega
  have hinner : A * (W.n d + W.f d) + B < expTower (k + 1) 2 :=
    Nat.lt_of_lt_of_le hlt_pow (hpow_le_tower k)
  have htower_lt : expTower H (A * (W.n d + W.f d) + B) < expTower H (expTower (k + 1) 2) :=
    expTower_strict_mono_arg H hinner
  rw [expTower_add_height] at htower_lt
  have hsum_eq : H + (k + 1) = d := by omega
  rw [hsum_eq] at htower_lt
  exact Nat.lt_of_lt_of_le htower_lt (W.u_non_elementary d)

/-- **Stronger Polynomial-Tower Non-Elementary Gap (`theorem_no_fixed_poly_tower_bounds_u`):**
    Even multiplying a height-`H` exponential tower in `n + f + 2` by an arbitrary polynomial
    `C * (...)^p` still fails to bound `W.u d` for all sufficiently large `d`. -/
theorem theorem_no_fixed_poly_tower_bounds_u
    (W : AspertiMairsonWitness) (H C p : Nat) :
    ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d →
      C * (expTower H (W.n d + W.f d + 2)) ^ p < W.u d := by
  -- Use `C * X ^ p < 2 ^ X` for large `X`, so `C * (expTower H M)^p < expTower (H + 1) M`
  -- whenever `expTower H M ≥ threshold`.
  let thresh := (p + 1) * (C * (p + 1) ^ p)
  rcases theorem_layer1_to_layer2_non_elementary_gap W (H + 1) 1 (thresh + 2) with ⟨d₁, hd₁⟩
  refine ⟨d₁, fun d hd => ?_⟩
  let M := W.n d + W.f d + 2
  have hM_le : M ≤ 1 * (W.n d + W.f d) + (thresh + 2) := by
    simp only [M, Nat.one_mul]; omega
  have hX_ge : thresh ≤ expTower H (1 * (W.n d + W.f d) + (thresh + 2)) := by
    have h0 : thresh ≤ 1 * (W.n d + W.f d) + (thresh + 2) := by omega
    exact Nat.le_trans h0 (expTower_mono_height (Nat.zero_le H) _)
  let X := expTower H (1 * (W.n d + W.f d) + (thresh + 2))
  have hpoly : C * X ^ p < 2 ^ X := poly_lt_two_pow C p X hX_ge
  have hmono : expTower H M ≤ X := expTower_mono_arg H hM_le
  have hpow : C * (expTower H M) ^ p ≤ C * X ^ p :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hmono p)
  have hgap : 2 ^ X < W.u d := by
    have h := hd₁ d hd
    simpa [X, expTower] using h
  dsimp only [M] at hpow
  omega

/-- Canonical baseline sanity: `N = 1 + n + u` dominates both `n` and `u` and is always `≥ 1`. -/
theorem canonical_baseline_dominates (n u : Nat) :
    1 ≤ 1 + n + u ∧ n ≤ 1 + n + u ∧ u ≤ 1 + n + u := by
  omega

/-! ============================================================================
    PART 2 — Layer 2 → Layer 3: Physical Prefix Certificate (`u → u + b`)
    & BipolarAF `(4, 6, 21) ⇒ 14u` / `8u` Instantiation
    ============================================================================ -/

/-- Physical firing event mirroring `S8S10.Charge` (`isCommit = c.commit.isSome`). -/
structure PhysEvent where
  isCommit : Bool
  bornManagers : Nat
  deriving Repr, DecidableEq

/-- Total physical work of a trace (`initMgrs + steps + bornManagers`, matching `S8S10.Cost.work`). -/
def physWork (initMgrs : Nat) (evs : List PhysEvent) : Nat :=
  initMgrs + evs.length + (evs.map PhysEvent.bornManagers).sum

def numCommits (evs : List PhysEvent) : Nat :=
  (evs.filter PhysEvent.isCommit).length

def numSilent (evs : List PhysEvent) : Nat :=
  (evs.filter (fun e => !e.isCommit)).length

theorem physWork_cons (m : Nat) (e : PhysEvent) (es : List PhysEvent) :
    physWork m (e :: es) = (1 + e.bornManagers) + physWork m es := by
  simp only [physWork, List.length_cons, List.map_cons, List.sum_cons]
  omega

theorem numCommits_cons (e : PhysEvent) (es : List PhysEvent) :
    numCommits (e :: es) = (if e.isCommit then 1 else 0) + numCommits es := by
  unfold numCommits
  cases hc : e.isCommit <;> simp [hc, Nat.add_comm]

theorem numSilent_cons (e : PhysEvent) (es : List PhysEvent) :
    numSilent (e :: es) = (if !e.isCommit then 1 else 0) + numSilent es := by
  unfold numSilent
  cases hc : e.isCommit <;> simp [hc, Nat.add_comm]

theorem numCommits_add_numSilent (evs : List PhysEvent) :
    numCommits evs + numSilent evs = evs.length := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    rw [numCommits_cons, numSilent_cons, List.length_cons]
    cases e.isCommit <;> simp <;> omega

/-- Abstract multi-step physical trace over `State`. -/
inductive PhysTrace {State : Type} (Step : State → PhysEvent → State → Prop) :
    List PhysEvent → State → State → Prop where
  | nil (s : State) : PhysTrace Step [] s s
  | cons {s₁ s₂ s₃ : State} {e : PhysEvent} {es : List PhysEvent}
      (head : Step s₁ e s₂) (tail : PhysTrace Step es s₂ s₃) :
      PhysTrace Step (e :: es) s₁ s₃

/-- Abstract physical prefix certificate matching `S8S10.PrefixCost.Certificate`. -/
structure PrefixCertificate {State : Type} (Step : State → PhysEvent → State → Prop)
    (initBudget : Nat → Nat) (rate : Nat) where
  potential : State → Nat
  step_pay : ∀ {s₁ s₂ : State} {e : PhysEvent},
    Step s₁ e s₂ →
    1 + e.bornManagers + potential s₂ ≤
      potential s₁ + (if e.isCommit then rate else 0)

/-- **Layer 2 → Layer 3 Segment Bound (`theorem_layer2_to_layer3_segment`):**
    Every finite physical segment obeys `physWork 0 evs + Φ(sEnd) ≤ Φ(sStart) + rate * u`
    with NO termination assumption! -/
theorem theorem_layer2_to_layer3_segment {State : Type}
    {Step : State → PhysEvent → State → Prop} {initBudget : Nat → Nat} {rate : Nat}
    (cert : PrefixCertificate Step initBudget rate)
    {evs : List PhysEvent} {s₁ s₂ : State} (tr : PhysTrace Step evs s₁ s₂) :
    physWork 0 evs + cert.potential s₂ ≤
      cert.potential s₁ + rate * numCommits evs := by
  induction tr with
  | nil _ => simp [physWork, numCommits]
  | @cons a b c e es head _ ih =>
    have hloc := cert.step_pay head
    rw [physWork_cons, numCommits_cons]
    cases hc : e.isCommit
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hloc ⊢
      omega
    · simp only [hc, ↓reduceIte] at hloc ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- **Layer 2 → Layer 3 Prefix Bound (`theorem_layer2_to_layer3_prefix_bound`):**
    Adding initial manager count + initial potential `≤ initBudget n` gives:
      `physWork initMgrs evs + Φ(sEnd) ≤ initBudget n + rate * u`
    and in particular total physical steps `evs.length ≤ initBudget n + rate * u`. -/
theorem theorem_layer2_to_layer3_prefix_bound {State : Type}
    {Step : State → PhysEvent → State → Prop} {initBudget : Nat → Nat} {rate : Nat}
    (cert : PrefixCertificate Step initBudget rate)
    (n initMgrs : Nat) {s₀ sEnd : State} {evs : List PhysEvent}
    (hInit : initMgrs + cert.potential s₀ ≤ initBudget n)
    (tr : PhysTrace Step evs s₀ sEnd) :
    physWork initMgrs evs + cert.potential sEnd ≤ initBudget n + rate * numCommits evs ∧
    evs.length ≤ initBudget n + rate * numCommits evs := by
  have hseg := theorem_layer2_to_layer3_segment cert tr
  unfold physWork at hseg ⊢
  constructor <;> omega

/-- **No Administrative Livelock (`theorem_layer2_to_layer3_no_infinite_silent`):**
    Any commit-free segment (`numCommits evs = 0`) has strictly bounded length `≤ Φ(s₁)`. -/
theorem theorem_layer2_to_layer3_no_infinite_silent {State : Type}
    {Step : State → PhysEvent → State → Prop} {initBudget : Nat → Nat} {rate : Nat}
    (cert : PrefixCertificate Step initBudget rate)
    {evs : List PhysEvent} {s₁ s₂ : State}
    (tr : PhysTrace Step evs s₁ s₂) (hsilent : numCommits evs = 0) :
    evs.length ≤ cert.potential s₁ ∧ physWork 0 evs + cert.potential s₂ ≤ cert.potential s₁ := by
  have hseg := theorem_layer2_to_layer3_segment cert tr
  rw [hsilent, Nat.mul_zero, Nat.add_zero] at hseg
  unfold physWork at hseg ⊢
  exact ⟨by omega, hseg⟩

/-! ### Concrete BipolarAF `(4, 6, 21) ⇒ 14u / 8u` Instantiation -/

/-- BipolarAF manager-count state mirroring `S8S10.BipolarAF10Tag.NetState`. -/
structure BipolarAFState where
  pureDormant : Nat
  pureReleased : Nat
  twoReleased : Nat
  deriving Repr, DecidableEq

/-- Full `(w_pure = 4, w_two = 6)` potential `Φ`. -/
def BipolarAFState.phi (s : BipolarAFState) : Nat :=
  4 * (s.pureDormant + s.pureReleased) + 6 * s.twoReleased

/-- Dormant-aware released potential `Φ_rel`. -/
def BipolarAFState.phiRel (s : BipolarAFState) : Nat :=
  4 * s.pureReleased + 6 * s.twoReleased

def BipolarAFState.totalMgrs (s : BipolarAFState) : Nat :=
  s.pureDormant + s.pureReleased + s.twoReleased

/-- Exact BipolarAF `(4, 6, 21)` transition law (proved for all S1–S6 and C1–C26
    in `BipolarAF10TagCertificate.lean`). -/
def BipolarAFStep (s₁ : BipolarAFState) (ev : PhysEvent) (s₂ : BipolarAFState) : Prop :=
  (ev.isCommit = false ∧
    1 + ev.bornManagers + s₂.phi ≤ s₁.phi ∧
    s₂.phiRel + 2 ≤ s₁.phiRel ∧
    s₂.pureDormant = s₁.pureDormant) ∨
  (ev.isCommit = true ∧
    1 + ev.bornManagers + s₂.phi ≤ s₁.phi + 21 ∧
    s₂.phiRel ≤ s₁.phiRel + 28 ∧
    (s₁.pureDormant = 0 → s₂.phiRel ≤ s₁.phiRel + 16 ∧ s₂.pureDormant = 0))

/-- Instantiated `PrefixCertificate` for BipolarAF `(4, 6, 21)` with `initBudget n = 5 * n`, `rate = 21`. -/
def bipolarAFCertificate : PrefixCertificate BipolarAFStep (fun n => 5 * n) 21 where
  potential := BipolarAFState.phi
  step_pay := by
    intro s₁ s₂ e h
    rcases h with ⟨hfalse, hpay, _, _⟩ | ⟨htrue, hpay, _, _⟩
    · simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [htrue, ↓reduceIte]; omega

/-- **BipolarAF `(4, 6, 21)` Linear Prefix Theorem (`theorem_bipolarAF_4_6_21_prefix_bound`):**
    From any initial state with `pureDormant + pureReleased ≤ n` and `twoReleased = 0`,
    total physical work obeys `≤ 5 * n + 21 * u ≤ 21 * (1 + n + u)`. -/
theorem theorem_bipolarAF_4_6_21_prefix_bound (n : Nat)
    {s₀ sEnd : BipolarAFState} {evs : List PhysEvent}
    (hInitPure : s₀.pureDormant + s₀.pureReleased ≤ n)
    (hInitTwo : s₀.twoReleased = 0)
    (tr : PhysTrace BipolarAFStep evs s₀ sEnd) :
    physWork s₀.totalMgrs evs + sEnd.phi ≤ 5 * n + 21 * numCommits evs ∧
    physWork s₀.totalMgrs evs ≤ linearBound 21 n (numCommits evs) := by
  have hInit : s₀.totalMgrs + bipolarAFCertificate.potential s₀ ≤ 5 * n := by
    dsimp [BipolarAFState.totalMgrs, bipolarAFCertificate, BipolarAFState.phi]
    omega
  have hpre := (theorem_layer2_to_layer3_prefix_bound bipolarAFCertificate n s₀.totalMgrs hInit tr).1
  dsimp [bipolarAFCertificate] at hpre
  refine ⟨hpre, ?_⟩
  unfold linearBound
  omega

/-- Dormant-aware silent-step potential telescoping for BipolarAF. -/
theorem bipolarAF_phiRel_telescope {s₀ sEnd : BipolarAFState} {evs : List PhysEvent}
    (tr : PhysTrace BipolarAFStep evs s₀ sEnd) :
    2 * numSilent evs + sEnd.phiRel ≤ s₀.phiRel + 28 * numCommits evs := by
  induction tr with
  | nil _ => simp [numSilent, numCommits]
  | @cons a b c e es head _ ih =>
    rw [numSilent_cons, numCommits_cons]
    rcases head with ⟨hfalse, _, hdrop, _⟩ | ⟨htrue, _, hinc, _⟩
    · simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      omega
    · simp only [htrue, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      omega

/-- **BipolarAF `14u` Silent-Step Bound (`theorem_bipolarAF_silent_14u`):**
    Under ANY placement `A` (with initially dormant managers `s₀.phiRel = 0`),
    silent steps satisfy `numSilent evs ≤ 14 * u` and total physical steps `evs.length ≤ 15 * u`. -/
theorem theorem_bipolarAF_silent_14u {s₀ sEnd : BipolarAFState} {evs : List PhysEvent}
    (hDormant : s₀.phiRel = 0)
    (tr : PhysTrace BipolarAFStep evs s₀ sEnd) :
    numSilent evs ≤ 14 * numCommits evs ∧ evs.length ≤ 15 * numCommits evs := by
  have htel := bipolarAF_phiRel_telescope tr
  have hsum := numCommits_add_numSilent evs
  omega

/-- Zero-dormant `allLAPP` telescoping invariant (`8u` silent steps). -/
theorem bipolarAF_allLAPP_phiRel_telescope {s₀ sEnd : BipolarAFState} {evs : List PhysEvent}
    (hNoDorm : s₀.pureDormant = 0)
    (tr : PhysTrace BipolarAFStep evs s₀ sEnd) :
    2 * numSilent evs + sEnd.phiRel ≤ s₀.phiRel + 16 * numCommits evs ∧
    sEnd.pureDormant = 0 := by
  induction tr with
  | nil _ => exact ⟨by simp [numSilent, numCommits], hNoDorm⟩
  | @cons a b c e es head _ ih =>
    rw [numSilent_cons, numCommits_cons]
    rcases head with ⟨hfalse, _, hdrop, hkeep⟩ | ⟨htrue, _, _, hzero⟩
    · have ⟨htail, hEndD⟩ := ih (hkeep.trans hNoDorm)
      refine ⟨?_, hEndD⟩
      simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      omega
    · have ⟨hinc, hD2⟩ := hzero hNoDorm
      have ⟨htail, hEndD⟩ := ih hD2
      refine ⟨?_, hEndD⟩
      simp only [htrue, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      omega

/-- **BipolarAF Pre-Absorbed `allLAPP` `8u` Silent-Step Bound (`theorem_bipolarAF_silent_8u_allLAPP`):**
    From `s₀ = ⟨0, 0, 0⟩`, `numSilent evs ≤ 8 * u` and `evs.length ≤ 9 * u`. -/
theorem theorem_bipolarAF_silent_8u_allLAPP {sEnd : BipolarAFState} {evs : List PhysEvent}
    (tr : PhysTrace BipolarAFStep evs ⟨0, 0, 0⟩ sEnd) :
    numSilent evs ≤ 8 * numCommits evs ∧ evs.length ≤ 9 * numCommits evs := by
  have htel := (bipolarAF_allLAPP_phiRel_telescope rfl tr).1
  dsimp [BipolarAFState.phiRel] at htel
  have hsum := numCommits_add_numSilent evs
  omega

/-! ============================================================================
    PART 3 — Layer 3 → Layer 4: RAM Potential `Ψ`, Cert Verification `≤ 8 |dag|`,
    `allLAPP`/`PolySatBK` `PolyRAM`, Zero-Leak Memory, and Master Unification
    ============================================================================ -/

/-- Four-component RAM-aware potential `Ψ = Φ_net + Φ_rope + Φ_query + Φ_memory`
    (matching both `S8S10.RAMPotential.PotentialComponents` and `RAMPotentialAndEffectiveBranch`). -/
structure RAMPotential4 (State : Type) where
  phiNet : State → Nat
  phiRope : State → Nat
  phiQuery : State → Nat
  phiMemory : State → Nat

def RAMPotential4.psi {State : Type} (P : RAMPotential4 State) (s : State) : Nat :=
  P.phiNet s + P.phiRope s + P.phiQuery s + P.phiMemory s

/-- Combined physical + RAM + memory event for a single execution step. -/
structure FullStepEvent where
  phys : PhysEvent
  ramTime : Nat
  newEffBranches : Nat
  bornNodes : Nat
  freedNodes : Nat
  deriving Repr, DecidableEq

def totalRAMTime (evs : List FullStepEvent) : Nat :=
  (evs.map FullStepEvent.ramTime).sum

def totalEffBranches (evs : List FullStepEvent) : Nat :=
  (evs.map FullStepEvent.newEffBranches).sum

def totalFullCommits (evs : List FullStepEvent) : Nat :=
  numCommits (evs.map FullStepEvent.phys)

theorem totalRAMTime_cons (e : FullStepEvent) (es : List FullStepEvent) :
    totalRAMTime (e :: es) = e.ramTime + totalRAMTime es := rfl

theorem totalEffBranches_cons (e : FullStepEvent) (es : List FullStepEvent) :
    totalEffBranches (e :: es) = e.newEffBranches + totalEffBranches es := rfl

theorem totalFullCommits_cons (e : FullStepEvent) (es : List FullStepEvent) :
    totalFullCommits (e :: es) = (if e.phys.isCommit then 1 else 0) + totalFullCommits es := by
  unfold totalFullCommits numCommits
  cases hc : e.phys.isCommit <;> simp [hc, Nat.add_comm]

/-- Multi-step execution trace with full physical, RAM, branch, and memory charges. -/
inductive FullTrace {State : Type} (Step : State → FullStepEvent → State → Prop) :
    List FullStepEvent → State → State → Prop where
  | nil (s : State) : FullTrace Step [] s s
  | cons {s₁ s₂ s₃ : State} {e : FullStepEvent} {es : List FullStepEvent}
      (head : Step s₁ e s₂) (tail : FullTrace Step es s₂ s₃) :
      FullTrace Step (e :: es) s₁ s₃

/-- Project a `FullTrace` onto its underlying `PhysTrace`. -/
def FullTrace.toPhys {State : Type}
    {Step : State → FullStepEvent → State → Prop}
    {PStep : State → PhysEvent → State → Prop}
    {evs : List FullStepEvent} {s₁ s₂ : State}
    (tr : FullTrace Step evs s₁ s₂)
    (hproj : ∀ {a b e}, Step a e b → PStep a e.phys b) :
    PhysTrace PStep (evs.map FullStepEvent.phys) s₁ s₂ := by
  induction tr with
  | nil s => exact .nil s
  | cons head _ ih => exact .cons (hproj head) ih

/-- Concatenate two `FullTrace` segments. -/
def FullTrace.append {State : Type} {Step : State → FullStepEvent → State → Prop}
    {xs ys : List FullStepEvent} {a b c : State} :
    FullTrace Step xs a b → FullTrace Step ys b c → FullTrace Step (xs ++ ys) a c
  | .nil _, q => q
  | .cons head tail, q => .cons head (tail.append q)

theorem totalFullCommits_append (xs ys : List FullStepEvent) :
    totalFullCommits (xs ++ ys) = totalFullCommits xs + totalFullCommits ys := by
  unfold totalFullCommits numCommits
  simp [List.map_append, List.filter_append, List.length_append]

/-- Prefix-monotone 4-component RAM potential certificate along `FullTrace`,
    matching `S8S10.RAMPotential.Certificate`: at step `s₁ → s₂` following prefix `pre`,
    credit is evaluated at the ACTUAL prefix commit count `totalFullCommits pre`. -/
structure RAMPotentialCert {State : Type} (Step : State → FullStepEvent → State → Prop)
    (s₀ : State) (n : Nat) (initBudget : Nat → Nat) (commitRate branchRate : Nat → Nat → Nat) where
  pot : RAMPotential4 State
  commitRate_mono : ∀ u₁ u₂, u₁ ≤ u₂ → commitRate n u₁ ≤ commitRate n u₂
  branchRate_mono : ∀ u₁ u₂, u₁ ≤ u₂ → branchRate n u₁ ≤ branchRate n u₂
  step_valid : ∀ {ps : List FullStepEvent} {s₁ s₂ : State} {e : FullStepEvent},
    FullTrace Step ps s₀ s₁ →
    Step s₁ e s₂ →
    e.ramTime + pot.psi s₂ ≤
      pot.psi s₁ +
        (if e.phys.isCommit then commitRate n (totalFullCommits ps) else 0) +
        e.newEffBranches * branchRate n (totalFullCommits ps)

/-- **Layer 3 → Layer 4 Telescoping RAM Potential Bound (`theorem_ram_potential4_prefix_bound`):**
    Across ANY finite trace with `u` commits and `B` newly observed effective branches:
      `initBits + totalRAMTime evs + Ψ(sEnd) ≤ initBudget n + u * commitRate n u + B * branchRate n u`. -/
theorem theorem_ram_potential4_prefix_bound {State : Type}
    {Step : State → FullStepEvent → State → Prop}
    {s₀ : State} {n initBits : Nat} {initBudget : Nat → Nat} {commitRate branchRate : Nat → Nat → Nat}
    (cert : RAMPotentialCert Step s₀ n initBudget commitRate branchRate)
    {sEnd : State} {evs : List FullStepEvent}
    (hInit : initBits + cert.pot.psi s₀ ≤ initBudget n)
    (tr : FullTrace Step evs s₀ sEnd) :
    initBits + totalRAMTime evs + cert.pot.psi sEnd ≤
      initBudget n +
        totalFullCommits evs * commitRate n (totalFullCommits evs) +
        totalEffBranches evs * branchRate n (totalFullCommits evs) := by
  have hseg : ∀ {s₁ s₂ : State} {ps xs : List FullStepEvent},
      FullTrace Step ps s₀ s₁ →
      FullTrace Step xs s₁ s₂ →
      totalRAMTime xs + cert.pot.psi s₂ ≤
        cert.pot.psi s₁ +
          totalFullCommits xs * commitRate n (totalFullCommits (ps ++ xs)) +
          totalEffBranches xs * branchRate n (totalFullCommits (ps ++ xs)) := by
    intro s₁ s₂ ps xs pre seg
    induction seg generalizing ps with
    | nil _ => simp [totalRAMTime, totalFullCommits, numCommits, totalEffBranches]
    | @cons a b c e rest head _ ih =>
      have hloc := cert.step_valid pre head
      have htail := ih (pre.append (.cons head (.nil b)))
      have hassoc : (ps ++ [e]) ++ rest = ps ++ (e :: rest) := by simp
      rw [hassoc] at htail
      have hle : totalFullCommits ps ≤ totalFullCommits (ps ++ e :: rest) := by
        rw [totalFullCommits_append]; omega
      have hCmono := cert.commitRate_mono _ _ hle
      have hBmono := cert.branchRate_mono _ _ hle
      have hBmul : e.newEffBranches * branchRate n (totalFullCommits ps) ≤
          e.newEffBranches * branchRate n (totalFullCommits (ps ++ e :: rest)) :=
        Nat.mul_le_mul_left e.newEffBranches hBmono
      rw [totalRAMTime_cons, totalFullCommits_cons, totalEffBranches_cons]
      have hmulB : (e.newEffBranches + totalEffBranches rest) *
            branchRate n (totalFullCommits (ps ++ e :: rest)) =
          e.newEffBranches * branchRate n (totalFullCommits (ps ++ e :: rest)) +
          totalEffBranches rest * branchRate n (totalFullCommits (ps ++ e :: rest)) :=
        Nat.add_mul _ _ _
      rw [hmulB]
      cases hc : e.phys.isCommit
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hloc ⊢
        omega
      · simp only [hc, ↓reduceIte] at hloc ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have htop := hseg (.nil s₀) tr
  simp only [List.nil_append] at htop
  omega

/-- **Physical-to-RAM Factorization Theorem (`theorem_physical_to_ram_factorization`):**
    If physical steps satisfy a `PrefixCertificate` (`initBudgetPhys n + ratePhys * u`)
    and every fired step satisfies `e.ramTime ≤ Tstep n u`, then:
      `initBits + totalRAMTime evs ≤ initBits + (initBudgetPhys n + ratePhys * u) * Tstep n u`. -/
theorem theorem_physical_to_ram_factorization {State : Type}
    {Step : State → FullStepEvent → State → Prop}
    {PStep : State → PhysEvent → State → Prop}
    (hproj : ∀ {s₁ s₂ e}, Step s₁ e s₂ → PStep s₁ e.phys s₂)
    {initBudgetPhys : Nat → Nat} {ratePhys : Nat}
    (physCert : PrefixCertificate PStep initBudgetPhys ratePhys)
    (n initMgrs initBits : Nat) (Tstep : Nat → Nat → Nat)
    {s₀ sEnd : State} {evs : List FullStepEvent}
    (hInitPhys : initMgrs + physCert.potential s₀ ≤ initBudgetPhys n)
    (hStepRAM : ∀ e ∈ evs, e.ramTime ≤ Tstep n (totalFullCommits evs))
    (tr : FullTrace Step evs s₀ sEnd) :
    initBits + totalRAMTime evs ≤
      initBits + (initBudgetPhys n + ratePhys * totalFullCommits evs) *
        Tstep n (totalFullCommits evs) := by
  have hPhysLen : evs.length ≤ initBudgetPhys n + ratePhys * totalFullCommits evs := by
    have h := (theorem_layer2_to_layer3_prefix_bound physCert n initMgrs hInitPhys
      (FullTrace.toPhys tr hproj)).2
    simpa [List.length_map, totalFullCommits] using h
  have hSum : totalRAMTime evs ≤ evs.length * Tstep n (totalFullCommits evs) := by
    clear tr hPhysLen hInitPhys physCert hproj
    generalize Tstep n (totalFullCommits evs) = T at hStepRAM ⊢
    induction evs with
    | nil => simp [totalRAMTime]
    | cons e tl ih =>
      have he : e.ramTime ≤ T := hStepRAM e (List.mem_cons_self ..)
      have htl : totalRAMTime tl ≤ tl.length * T :=
        ih (fun x hx => hStepRAM x (List.mem_cons_of_mem _ hx))
      rw [totalRAMTime_cons, List.length_cons, Nat.succ_mul]
      omega
  exact Nat.add_le_add_left (Nat.le_trans hSum (Nat.mul_le_mul_right _ hPhysLen)) initBits

/-! ### Certificate Verification Cost (`checkCost ≤ 8 * |dag|`) -/

/-- Deterministic proof-DAG verification profile matching `TransportCertKernel.checkCertDAG_cost_linear`. -/
structure CertDAGProfile where
  dagSize : Nat
  checkCost : Nat
  cost_linear_8 : checkCost ≤ 8 * dagSize

/-- **Linear Certificate Verification Overhead (`theorem_cert_verification_linear_8x`):**
    If `|dag| ≤ C_cert * (1 + n + u)`, then `checkCost ≤ 8 * C_cert * (1 + n + u)`,
    adding strictly `O(n + u)` deterministic RAM work to any certified run. -/
theorem theorem_cert_verification_linear_8x (cert : CertDAGProfile) (C_cert n u : Nat)
    (hdag : cert.dagSize ≤ C_cert * (1 + n + u)) :
    cert.checkCost ≤ linearBound (8 * C_cert) n u := by
  unfold linearBound
  have hc := cert.cost_linear_8
  have h1 : 8 * cert.dagSize ≤ 8 * (C_cert * (1 + n + u)) := Nat.mul_le_mul_left 8 hdag
  have h2 : 8 * (C_cert * (1 + n + u)) = 8 * C_cert * (1 + n + u) := (Nat.mul_assoc 8 C_cert _).symm
  omega

/-! ### `allLAPP` VBF-SLP `PolyRAM` Criterion (Wave 4 Track T1) -/

/-- Deterministic `SLP-EQ` complexity budget (e.g., Plandowski/Lifshits/Jeż: `polyExp ≤ 3`). -/
structure SLPEqBudget where
  polyC : Nat
  polyExp : Nat

/-- **`allLAPP` VBF-SLP `PolyRAM` Bridge (`theorem_allLAPP_slpeq_polyram`):**
    When each of `u` `allLAPP` events appends `≤ 6` VBF-SLP nodes (`|G| ≤ n + 6 * u`) and
    pays `≤ 16 + polyC * (|G| + 1)^polyExp`, total Word-RAM work plus `8 |dag|` certificate
    verification is bounded by an explicit polynomial `polyBound C_tot (polyExp + 1) n u`! -/
theorem theorem_allLAPP_slpeq_polyram
    (eqB : SLPEqBudget) (cert : CertDAGProfile) (C_cert n u totalWork : Nat)
    (hWork : totalWork ≤ u * (16 + eqB.polyC * (n + 6 * u + 1) ^ eqB.polyExp))
    (hDag : cert.dagSize ≤ C_cert * (1 + n + u)) :
    totalWork + cert.checkCost ≤
      polyBound (16 + eqB.polyC * 6 ^ eqB.polyExp + 8 * C_cert) (eqB.polyExp + 1) n u := by
  have hcert := theorem_cert_verification_linear_8x cert C_cert n u hDag
  have hbase : n + 6 * u + 1 ≤ 6 * (1 + n + u) := by omega
  have hpow : (n + 6 * u + 1) ^ eqB.polyExp ≤ (6 * (1 + n + u)) ^ eqB.polyExp :=
    Nat.pow_le_pow_left hbase eqB.polyExp
  rw [Nat.mul_pow] at hpow
  have h1pos : 1 ≤ (1 + n + u) ^ eqB.polyExp :=
    Nat.one_le_pow eqB.polyExp (1 + n + u) (by omega)
  have h16 : 16 ≤ 16 * (1 + n + u) ^ eqB.polyExp := by
    calc 16 = 16 * 1 := (Nat.mul_one 16).symm
      _ ≤ 16 * (1 + n + u) ^ eqB.polyExp := Nat.mul_le_mul_left 16 h1pos
  have hmulC : eqB.polyC * (n + 6 * u + 1) ^ eqB.polyExp ≤
      (eqB.polyC * 6 ^ eqB.polyExp) * (1 + n + u) ^ eqB.polyExp := by
    calc eqB.polyC * (n + 6 * u + 1) ^ eqB.polyExp
        ≤ eqB.polyC * (6 ^ eqB.polyExp * (1 + n + u) ^ eqB.polyExp) :=
          Nat.mul_le_mul_left eqB.polyC hpow
      _ = (eqB.polyC * 6 ^ eqB.polyExp) * (1 + n + u) ^ eqB.polyExp := by rw [Nat.mul_assoc]
  have hstep : 16 + eqB.polyC * (n + 6 * u + 1) ^ eqB.polyExp ≤
      (16 + eqB.polyC * 6 ^ eqB.polyExp) * (1 + n + u) ^ eqB.polyExp := by
    rw [Nat.add_mul]
    omega
  have hu_le : u ≤ 1 + n + u := by omega
  have hwork_poly : totalWork ≤
      (16 + eqB.polyC * 6 ^ eqB.polyExp) * (1 + n + u) ^ (eqB.polyExp + 1) := by
    calc totalWork
        ≤ u * (16 + eqB.polyC * (n + 6 * u + 1) ^ eqB.polyExp) := hWork
      _ ≤ (1 + n + u) * ((16 + eqB.polyC * 6 ^ eqB.polyExp) * (1 + n + u) ^ eqB.polyExp) :=
          Nat.mul_le_mul hu_le hstep
      _ = (16 + eqB.polyC * 6 ^ eqB.polyExp) * (1 + n + u) ^ (eqB.polyExp + 1) := by
          rw [Nat.pow_succ]; ac_rfl
  have hcert_poly : cert.checkCost ≤
      (8 * C_cert) * (1 + n + u) ^ (eqB.polyExp + 1) := by
    have hpow1 : 1 + n + u ≤ (1 + n + u) ^ (eqB.polyExp + 1) := by
      rw [Nat.pow_succ]
      have hge1 : 1 ≤ (1 + n + u) ^ eqB.polyExp := h1pos
      calc 1 + n + u = 1 * (1 + n + u) := (Nat.one_mul _).symm
        _ ≤ (1 + n + u) ^ eqB.polyExp * (1 + n + u) := Nat.mul_le_mul_right _ hge1
    unfold linearBound at hcert
    exact Nat.le_trans hcert (Nat.mul_le_mul_left (8 * C_cert) hpow1)
  unfold polyBound
  rw [Nat.add_mul]
  omega

/-! ### `PolySatBK` Finite-Event Witness & Monotone Horn Saturation `Det-PolyRAM` Criterion -/

private theorem length_erase_lt [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.erase]
    by_cases h : hd == x
    · simp [h]
    · simp only [h, List.length_cons]
      have hne : x ≠ hd := by intro heq; subst heq; simp at h
      have hx' : x ∈ tl := by
        cases hx with
        | head => exact absurd rfl hne
        | tail _ htl => exact htl
      have := ih hx'
      omega

private theorem mem_erase_of_ne [DecidableEq α] {x y : α} {l : List α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ l.erase x := by
  induction l with
  | nil => cases hy
  | cons hd tl ih =>
    simp only [List.erase]
    by_cases h : hd == x
    · have heq : hd = x := eq_of_beq h
      subst heq
      cases hy with
      | head => exact absurd rfl hne
      | tail _ htl => simp only [h]; exact htl
    · simp only [h]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih htl)

private theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | hd :: tl, l₂, hnd, hsub => by
    have hnd_pair := List.nodup_cons.mp hnd
    have hhd_mem : hd ∈ l₂ := hsub hd (List.Mem.head _)
    have hsub_tl : ∀ x, x ∈ tl → x ∈ l₂.erase hd := fun x hx =>
      mem_erase_of_ne (hsub x (List.Mem.tail _ hx)) (fun heq => hnd_pair.1 (heq ▸ hx))
    have ih := nodup_length_le_of_subset tl (l₂.erase hd) hnd_pair.2 hsub_tl
    have herase := length_erase_lt hhd_mem
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_injOn {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | hd :: tl, hnd, hinj => by
    have hnd_pair := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_injOn f tl hnd_pair.2 (fun a ha b hb hfab =>
      hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) hfab)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy_tl, hfy⟩
    have heq := hinj y (List.Mem.tail _ hy_tl) hd (List.Mem.head _) hfy
    exact hnd_pair.1 (heq ▸ hy_tl)

theorem nodup_length_le_of_inj_fin {α : Type} {M : Nat} (l : List α) (f : α → Fin M)
    (hnd : l.Nodup) (hinj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) :
    l.length ≤ M := by
  have hmap_nd := nodup_map_of_injOn f l hnd hinj
  have hsub : ∀ x, x ∈ l.map f → x ∈ List.finRange M := fun x _ =>
    List.mem_iff_getElem.mpr ⟨x.val, by rw [List.length_finRange]; exact x.isLt, by simp⟩
  have hle := nodup_length_le_of_subset (l.map f) (List.finRange M) hmap_nd hsub
  rwa [List.length_map, List.length_finRange] at hle

/-- Base-`u` positional encoding of a `k`-tuple of events into `Nat`. -/
def encodeEvents : (k u : Nat) → (Fin k → Fin u) → Nat
  | 0, _, _ => 0
  | k + 1, u, e => (e ⟨0, Nat.zero_lt_succ k⟩).val * u ^ k + encodeEvents k u (fun i => e i.succ)

theorem encodeEvents_lt : ∀ (k u : Nat) (e : Fin k → Fin u), encodeEvents k u e < u ^ k
  | 0, _, _ => by simp [encodeEvents]
  | k + 1, u, e => by
    simp only [encodeEvents, Nat.pow_succ']
    have h0 : (e ⟨0, Nat.zero_lt_succ k⟩).val + 1 ≤ u := (e ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hrest := encodeEvents_lt k u (fun i => e i.succ)
    have hmul : ((e ⟨0, Nat.zero_lt_succ k⟩).val + 1) * u ^ k ≤ u * u ^ k :=
      Nat.mul_le_mul_right (u ^ k) h0
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem mul_add_eq_inj {a a' r r' B : Nat}
    (hr : r < B) (hr' : r' < B) (heq : a * B + r = a' * B + r') :
    a = a' ∧ r = r' := by
  have ha : a = a' := by
    by_cases hlt : a < a'
    · have h1 : (a + 1) * B ≤ a' * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · by_cases hgt : a' < a
      · have h1 : (a' + 1) * B ≤ a * B := Nat.mul_le_mul_right B hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · omega
  subst ha; exact ⟨rfl, by omega⟩

theorem encodeEvents_inj :
    ∀ (k u : Nat) (e₁ e₂ : Fin k → Fin u),
      encodeEvents k u e₁ = encodeEvents k u e₂ → ∀ i : Fin k, e₁ i = e₂ i
  | 0, _, _, _, _, i => Fin.elim0 i
  | k + 1, u, e₁, e₂, heq, i => by
    simp only [encodeEvents] at heq
    have hpair := mul_add_eq_inj (encodeEvents_lt k u _) (encodeEvents_lt k u _) heq
    cases i using Fin.cases with
    | zero => exact Fin.ext hpair.1
    | succ j => exact encodeEvents_inj k u _ _ hpair.2 j

/-- `(k, u, L)` finite-event witness for a `Nodup` list of reachable `Piece` signatures. -/
structure FiniteEventWitness (Sig : Type) (k u L : Nat) (sigs : List Sig) where
  nodup : sigs.Nodup
  witness : Sig → (Fin k → Fin u) × Fin L
  inj_on : ∀ a ∈ sigs, ∀ b ∈ sigs,
    (∀ i : Fin k, (witness a).1 i = (witness b).1 i) → (witness a).2 = (witness b).2 → a = b

/-- **Finite-Event Witness Polynomial Width (`theorem_finite_event_witness_poly_width`):**
    Any `Nodup` list of signatures admitting a `(k, u, L)` witness has `sigs.length ≤ L * u ^ k`. -/
theorem theorem_finite_event_witness_poly_width {Sig : Type} {k u L : Nat} {sigs : List Sig}
    (W : FiniteEventWitness Sig k u L sigs) :
    sigs.length ≤ L * u ^ k := by
  let enc : Sig → Fin (L * u ^ k) := fun s =>
    ⟨(W.witness s).2.val * u ^ k + encodeEvents k u (W.witness s).1, by
      have hL : (W.witness s).2.val + 1 ≤ L := (W.witness s).2.isLt
      have he := encodeEvents_lt k u (W.witness s).1
      have hmul : ((W.witness s).2.val + 1) * u ^ k ≤ L * u ^ k := Nat.mul_le_mul_right _ hL
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  apply nodup_length_le_of_inj_fin sigs enc W.nodup
  intro a ha b hb heq
  have hval : (W.witness a).2.val * u ^ k + encodeEvents k u (W.witness a).1 =
              (W.witness b).2.val * u ^ k + encodeEvents k u (W.witness b).1 := congrArg Fin.val heq
  have hpair := mul_add_eq_inj (encodeEvents_lt k u _) (encodeEvents_lt k u _) hval
  exact W.inj_on a ha b hb (encodeEvents_inj k u _ _ hpair.2) (Fin.ext hpair.1)

/-- Monotone finite-universe Horn/Datalog saturation system (`PolySatBK`). -/
structure MonotoneHornSystem (U : Nat) where
  step : List (Fin U) → List (Fin U)
  preserves_nodup : ∀ S, S.Nodup → (step S).Nodup
  progress_or_fix : ∀ S, S.Nodup → step S = S ∨ S.length + 1 ≤ (step S).length

def iterateHorn {U : Nat} (H : MonotoneHornSystem U) : Nat → List (Fin U) → List (Fin U)
  | 0, S => S
  | t + 1, S => iterateHorn H t (H.step S)

private theorem horn_fixpoint_aux {U : Nat} (H : MonotoneHornSystem U) :
    ∀ (m : Nat) (S : List (Fin U)), S.Nodup → U ≤ S.length + m →
      ∃ t ≤ m, H.step (iterateHorn H t S) = iterateHorn H t S
  | 0, S, hnd, hlen => by
    have hle := nodup_length_le_of_inj_fin S id hnd (fun _ _ _ _ h => h)
    have hnext := nodup_length_le_of_inj_fin (H.step S) id (H.preserves_nodup S hnd) (fun _ _ _ _ h => h)
    rcases H.progress_or_fix S hnd with hfix | hgrow
    · exact ⟨0, Nat.le_refl 0, hfix⟩
    · omega
  | m + 1, S, hnd, hlen => by
    rcases H.progress_or_fix S hnd with hfix | hgrow
    · exact ⟨0, Nat.zero_le _, hfix⟩
    · rcases horn_fixpoint_aux H m (H.step S) (H.preserves_nodup S hnd) (by omega) with ⟨t, ht, hfix'⟩
      exact ⟨t + 1, Nat.succ_le_succ ht, hfix'⟩

def polySatUniverse (N W_piece W_pt : Nat) : Nat :=
  2 * N + N * N + 2 * N * W_piece + W_pt

def polySatRoundWork (N W_piece C_pure C_piece : Nat) : Nat :=
  C_pure + N * W_piece * W_piece * C_piece

/-- **`PolySatBK` Deterministic `PolyRAM` Criterion (`theorem_horn_saturation_det_polyram`):**
    If every node's signatures admit a `(k, u, L)` finite-event witness (`W_piece ≤ L * u^k`),
    monotone Horn saturation reaches a fixpoint in `t ≤ polySatUniverse N (L*u^k) W_pt` rounds
    with deterministic RAM work `≤ polySatUniverse N (L*u^k) W_pt * polySatRoundWork N (L*u^k) C_pure C_piece`. -/
theorem theorem_horn_saturation_det_polyram
    {Sig : Type} {N k u L W_piece W_pt C_pure C_piece : Nat}
    {sigs : List Sig} (_W : FiniteEventWitness Sig k u L sigs)
    (hW : W_piece ≤ L * u ^ k)
    (H : MonotoneHornSystem (polySatUniverse N W_piece W_pt))
    (S₀ : List (Fin (polySatUniverse N W_piece W_pt))) (hnd : S₀.Nodup) :
    sigs.length ≤ L * u ^ k ∧
    ∃ t, t ≤ polySatUniverse N (L * u ^ k) W_pt ∧
      H.step (iterateHorn H t S₀) = iterateHorn H t S₀ ∧
      t * polySatRoundWork N W_piece C_pure C_piece ≤
        polySatUniverse N (L * u ^ k) W_pt *
        polySatRoundWork N (L * u ^ k) C_pure C_piece := by
  have hsig := theorem_finite_event_witness_poly_width _W
  let U := polySatUniverse N W_piece W_pt
  rcases horn_fixpoint_aux H (U - S₀.length) S₀ hnd (by omega) with ⟨t, ht, hfix⟩
  have htU : t ≤ U := Nat.le_trans ht (Nat.sub_le U S₀.length)
  have hU_mono : U ≤ polySatUniverse N (L * u ^ k) W_pt := by
    unfold U polySatUniverse
    have h1 := Nat.mul_le_mul_left (2 * N) hW
    omega
  have hR_mono : polySatRoundWork N W_piece C_pure C_piece ≤
      polySatRoundWork N (L * u ^ k) C_pure C_piece := by
    unfold polySatRoundWork
    have hsq := Nat.mul_le_mul hW hW
    have h1 : N * W_piece * W_piece ≤ N * (L * u ^ k) * (L * u ^ k) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left N hsq
    have h2 := Nat.mul_le_mul_right C_piece h1
    omega
  refine ⟨hsig, t, Nat.le_trans htU hU_mono, hfix, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ htU) (Nat.mul_le_mul hU_mono hR_mono)

/-! ### Zero-Leak Memory & Fixed `K`-Slot Inline Cache Conservation -/

/-- Exact live-node & fixed-`K`-slot cache memory model (zero unbounded leaks). -/
structure MemoryProfile (State : Type) where
  liveNodes : State → Nat
  deadLeaked : State → Nat
  cacheSlotsPerNode : Nat
  slotWords : Nat
  nodeBaseWords : Nat
  zero_dead_leak : ∀ s, deadLeaked s = 0
  step_conservation : ∀ {s₁ s₂ : State} {born freed : Nat},
    liveNodes s₂ + freed = liveNodes s₁ + born →
    liveNodes s₂ ≤ liveNodes s₁ + born

def MemoryProfile.liveMemoryWords {State : Type} (M : MemoryProfile State) (s : State) : Nat :=
  M.liveNodes s * (M.nodeBaseWords + M.cacheSlotsPerNode * M.slotWords) + M.deadLeaked s

/-- **Zero-Leak Memory Bound (`theorem_zero_leak_memory_bound`):**
    If every step conserves nodes (`live s₂ + freed = live s₁ + born`) with `born ≤ maxBorn`,
    and `deadLeaked = 0` everywhere, then after `steps` physical steps:
      1. Zero dead-memory leak (`deadLeaked sEnd = 0`),
      2. Live node count `≤ liveNodes s₀ + maxBorn * evs.length`,
      3. Total live memory (including fixed-width `K`-slot inline cache) is strictly bounded by
         `(liveNodes s₀ + maxBorn * evs.length) * (nodeBaseWords + K * slotWords)`. -/
theorem theorem_zero_leak_memory_bound {State : Type}
    {Step : State → FullStepEvent → State → Prop}
    (M : MemoryProfile State) (maxBorn : Nat)
    (hStepCons : ∀ {s₁ s₂ e}, Step s₁ e s₂ →
      M.liveNodes s₂ + e.freedNodes = M.liveNodes s₁ + e.bornNodes ∧ e.bornNodes ≤ maxBorn)
    {s₀ sEnd : State} {evs : List FullStepEvent}
    (tr : FullTrace Step evs s₀ sEnd) :
    M.deadLeaked sEnd = 0 ∧
    M.liveNodes sEnd ≤ M.liveNodes s₀ + maxBorn * evs.length ∧
    M.liveMemoryWords sEnd ≤
      (M.liveNodes s₀ + maxBorn * evs.length) *
        (M.nodeBaseWords + M.cacheSlotsPerNode * M.slotWords) := by
  have hlive : M.liveNodes sEnd ≤ M.liveNodes s₀ + maxBorn * evs.length := by
    induction tr with
    | nil _ => simp
    | cons head _ ih =>
      obtain ⟨hcons, hborn⟩ := hStepCons head
      have h1 := M.step_conservation hcons
      simp only [List.length_cons, Nat.mul_succ]
      omega
  have hdead := M.zero_dead_leak sEnd
  refine ⟨hdead, hlive, ?_⟩
  unfold MemoryProfile.liveMemoryWords
  rw [hdead, Nat.add_zero]
  exact Nat.mul_le_mul_right _ hlive

/-! ### MASTER UNIFIED COMPOSABLE THEOREM (`FourLayerCertifiedMachine`) -/

/-- A complete **Four-Layer Certified Machine** bundling:
    - Layer 1→2: canonical baseline `(n, u)` (`N = 1 + n + u`),
    - Layer 2→3: physical `PrefixCertificate` (`initBudgetPhys`, `ratePhys`),
    - Layer 3→4: 4-component RAM potential `Ψ` (`RAMPotentialCert`) +
      proof-DAG certificate verification (`CertDAGProfile`, `checkCost ≤ 8 * |dag|`),
    - Memory: zero-leak `MemoryProfile` with fixed `K`-slot inline cache and per-step conservation. -/
structure FourLayerCertifiedMachine (State : Type) where
  Step : State → FullStepEvent → State → Prop
  PStep : State → PhysEvent → State → Prop
  step_projects_phys : ∀ {s₁ s₂ e}, Step s₁ e s₂ → PStep s₁ e.phys s₂
  n : Nat
  initMgrs : Nat
  initBits : Nat
  s₀ : State
  -- Layer 2→3 Physical Prefix Certificate
  initBudgetPhys : Nat → Nat
  ratePhys : Nat
  physCert : PrefixCertificate PStep initBudgetPhys ratePhys
  hInitPhys : initMgrs + physCert.potential s₀ ≤ initBudgetPhys n
  -- Layer 3→4 RAM Potential `Ψ` + Certificate Verification
  initBudgetRAM : Nat → Nat
  commitRate : Nat → Nat → Nat
  branchRate : Nat → Nat → Nat
  ramCert : RAMPotentialCert Step s₀ n initBudgetRAM commitRate branchRate
  hInitRAM : initBits + ramCert.pot.psi s₀ ≤ initBudgetRAM n
  certDag : CertDAGProfile
  certFactor : Nat
  hCertDagSize : ∀ u, certDag.dagSize ≤ certFactor * (1 + n + u)
  -- Zero-Leak Memory Profile
  mem : MemoryProfile State
  maxBornPerStep : Nat
  hMemStep : ∀ {s₁ s₂ e}, Step s₁ e s₂ →
    mem.liveNodes s₂ + e.freedNodes = mem.liveNodes s₁ + e.bornNodes ∧
    e.bornNodes ≤ maxBornPerStep

/-- Layer 2→3 conclusion: physical work, step count, and livelock exclusion. -/
def PhysicalBound {State : Type} (M : FourLayerCertifiedMachine State)
    (evs : List FullStepEvent) (sEnd : State) : Prop :=
  physWork M.initMgrs (evs.map FullStepEvent.phys) + M.physCert.potential sEnd ≤
    M.initBudgetPhys M.n + M.ratePhys * totalFullCommits evs ∧
  evs.length ≤ M.initBudgetPhys M.n + M.ratePhys * totalFullCommits evs

/-- Layer 3→4 conclusion: combined execution RAM + deterministic `8|dag|` certificate verification. -/
def RAMBound {State : Type} (M : FourLayerCertifiedMachine State)
    (evs : List FullStepEvent) (sEnd : State) : Prop :=
  M.initBits + totalRAMTime evs + M.certDag.checkCost + M.ramCert.pot.psi sEnd ≤
    M.initBudgetRAM M.n +
      totalFullCommits evs * M.commitRate M.n (totalFullCommits evs) +
      totalEffBranches evs * M.branchRate M.n (totalFullCommits evs) +
      linearBound (8 * M.certFactor) M.n (totalFullCommits evs)

/-- Zero-leak memory conclusion: zero dead-node leakage and linear live-space ceiling in `n + u`. -/
def ZeroLeakMemoryBound {State : Type} (M : FourLayerCertifiedMachine State)
    (evs : List FullStepEvent) (sEnd : State) : Prop :=
  M.mem.deadLeaked sEnd = 0 ∧
  M.mem.liveMemoryWords sEnd ≤
    (M.mem.liveNodes M.s₀ +
      M.maxBornPerStep * (M.initBudgetPhys M.n + M.ratePhys * totalFullCommits evs)) *
      (M.mem.nodeBaseWords + M.mem.cacheSlotsPerNode * M.mem.slotWords)

/-- **MASTER FOUR-LAYER UNIFIED COMPOSABLE THEOREM (`theorem_four_layer_master_unification`):**
    For ANY `FourLayerCertifiedMachine M` and ANY finite execution trace `s₀ →* sEnd`
    (with NO termination or scheduling assumption!), `M` simultaneously satisfies:
      `PhysicalBound M evs sEnd ∧ RAMBound M evs sEnd ∧ ZeroLeakMemoryBound M evs sEnd`! -/
theorem theorem_four_layer_master_unification {State : Type}
    (M : FourLayerCertifiedMachine State)
    {evs : List FullStepEvent} {sEnd : State}
    (tr : FullTrace M.Step evs M.s₀ sEnd) :
    PhysicalBound M evs sEnd ∧
    RAMBound M evs sEnd ∧
    ZeroLeakMemoryBound M evs sEnd := by
  -- 1. Layer 2→3 Physical Prefix Bound
  have hPhys := theorem_layer2_to_layer3_prefix_bound M.physCert M.n M.initMgrs
    M.hInitPhys (FullTrace.toPhys tr M.step_projects_phys)
  have hPhysLen : evs.length ≤ M.initBudgetPhys M.n + M.ratePhys * totalFullCommits evs := by
    simpa [List.length_map, totalFullCommits] using hPhys.2
  have hPhysBound : PhysicalBound M evs sEnd := ⟨hPhys.1, hPhysLen⟩
  -- 2. Layer 3→4 RAM Potential + `8 |dag|` Certificate Verification Bound
  have hRAMCore := theorem_ram_potential4_prefix_bound M.ramCert M.hInitRAM tr
  have hCertCost := theorem_cert_verification_linear_8x M.certDag M.certFactor M.n
    (totalFullCommits evs) (M.hCertDagSize (totalFullCommits evs))
  have hRAMBound : RAMBound M evs sEnd := by
    unfold RAMBound
    omega
  -- 3. Zero-Leak Memory Bound composed with Layer 2→3 Physical Step Bound
  have hMemRaw := theorem_zero_leak_memory_bound M.mem M.maxBornPerStep M.hMemStep tr
  have hLiveStep : M.mem.liveNodes M.s₀ + M.maxBornPerStep * evs.length ≤
      M.mem.liveNodes M.s₀ +
        M.maxBornPerStep * (M.initBudgetPhys M.n + M.ratePhys * totalFullCommits evs) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left M.maxBornPerStep hPhysLen) _
  have hMemBound : ZeroLeakMemoryBound M evs sEnd :=
    ⟨hMemRaw.1, Nat.le_trans hMemRaw.2.2 (Nat.mul_le_mul_right _ hLiveStep)⟩
  exact ⟨hPhysBound, hRAMBound, hMemBound⟩

/-- **Instantiation Corollary 1 (BipolarAF `(4, 6, 21)` + Polylog `Ψ` ⇒ `NearLinearRAM`):**
    If a `FourLayerCertifiedMachine` uses BipolarAF (`initBudgetPhys = 5n, ratePhys = 21`),
    polylog commit/branch rates (`C_r * polylog (n+u) c`), initial RAM budget
    `≤ C_r * (1 + n) * polylog (n + 0) c`, and bounded effective branches
    `totalEffBranches evs ≤ c_B * (1 + n + u) * polylog (n + u) k`, then combined
    RAM + `8|dag|` cert verification satisfies `nearLinearBound` (`O((n+u) * log^{k+c}(n+u))`)! -/
theorem theorem_master_bipolarAF_nearLinear {State : Type}
    (M : FourLayerCertifiedMachine State)
    (C_r c_B c k : Nat)
    {evs : List FullStepEvent} {sEnd : State}
    (tr : FullTrace M.Step evs M.s₀ sEnd)
    (hInitR : M.initBudgetRAM M.n ≤ C_r * (1 + M.n) * polylog (M.n + 0) c)
    (hCommitR : M.commitRate M.n (totalFullCommits evs) ≤ C_r * polylog (M.n + totalFullCommits evs) c)
    (hBranchR : M.branchRate M.n (totalFullCommits evs) ≤ C_r * polylog (M.n + totalFullCommits evs) c)
    (hEffB : totalEffBranches evs ≤
      c_B * (1 + M.n + totalFullCommits evs) * polylog (M.n + totalFullCommits evs) k) :
    let u := totalFullCommits evs
    PhysicalBound M evs sEnd ∧
    ZeroLeakMemoryBound M evs sEnd ∧
    M.initBits + totalRAMTime evs + M.certDag.checkCost ≤
      nearLinearBound (C_r * (1 + c_B) + 8 * M.certFactor) (k + c) M.n u := by
  have ⟨hPhys, hRAM, hMem⟩ := theorem_four_layer_master_unification M tr
  refine ⟨hPhys, hMem, ?_⟩
  let u := totalFullCommits evs
  let N := 1 + M.n + u
  have hInitMono : M.initBudgetRAM M.n ≤ C_r * (1 + M.n) * polylog (M.n + u) c :=
    Nat.le_trans hInitR (Nat.mul_le_mul_left _ (polylog_mono (by omega) c))
  have hCommitTerm : u * M.commitRate M.n u ≤ C_r * u * polylog (M.n + u) c := by
    have h1 : u * M.commitRate M.n u ≤ u * (C_r * polylog (M.n + u) c) :=
      Nat.mul_le_mul_left u hCommitR
    have heq : u * (C_r * polylog (M.n + u) c) = C_r * u * polylog (M.n + u) c := by ac_rfl
    omega
  have hInitCommit : M.initBudgetRAM M.n + u * M.commitRate M.n u ≤
      C_r * N * polylog (M.n + u) (k + c) := by
    have hsum : M.initBudgetRAM M.n + u * M.commitRate M.n u ≤
        C_r * N * polylog (M.n + u) c := by
      have hfac : C_r * (1 + M.n) * polylog (M.n + u) c + C_r * u * polylog (M.n + u) c =
          C_r * N * polylog (M.n + u) c := by
        simp only [N]
        rw [← Nat.add_mul, ← Nat.mul_add]
      omega
    have hpl : polylog (M.n + u) c ≤ polylog (M.n + u) (k + c) := by
      rw [← polylog_mul (M.n + u) k c]
      have hp := polylog_pos (M.n + u) k
      calc polylog (M.n + u) c = 1 * polylog (M.n + u) c := (Nat.one_mul _).symm
        _ ≤ polylog (M.n + u) k * polylog (M.n + u) c := Nat.mul_le_mul_right _ hp
    exact Nat.le_trans hsum (Nat.mul_le_mul_left _ hpl)
  have hBranchTerm : totalEffBranches evs * M.branchRate M.n u ≤
      (C_r * c_B) * N * polylog (M.n + u) (k + c) := by
    have h1 : totalEffBranches evs * M.branchRate M.n u ≤
        c_B * N * polylog (M.n + u) k * (C_r * polylog (M.n + u) c) :=
      Nat.mul_le_mul hEffB hBranchR
    have heq :
        c_B * N * polylog (M.n + u) k * (C_r * polylog (M.n + u) c) =
        (C_r * c_B) * N * polylog (M.n + u) (k + c) := by
      rw [← polylog_mul (M.n + u) k c]
      ac_rfl
    omega
  have hCertPoly : linearBound (8 * M.certFactor) M.n u ≤
      (8 * M.certFactor) * N * polylog (M.n + u) (k + c) := by
    unfold linearBound
    have hp := polylog_pos (M.n + u) (k + c)
    calc 8 * M.certFactor * N = 8 * M.certFactor * N * 1 := (Nat.mul_one _).symm
      _ ≤ 8 * M.certFactor * N * polylog (M.n + u) (k + c) := Nat.mul_le_mul_left _ hp
  have hTotal :
      M.initBudgetRAM M.n + u * M.commitRate M.n u +
        totalEffBranches evs * M.branchRate M.n u + linearBound (8 * M.certFactor) M.n u ≤
      nearLinearBound (C_r * (1 + c_B) + 8 * M.certFactor) (k + c) M.n u := by
    unfold nearLinearBound
    have hfac :
        C_r * N * polylog (M.n + u) (k + c) +
        (C_r * c_B) * N * polylog (M.n + u) (k + c) +
        (8 * M.certFactor) * N * polylog (M.n + u) (k + c) =
        (C_r * (1 + c_B) + 8 * M.certFactor) * N * polylog (M.n + u) (k + c) := by
      have hcoeff : C_r * N + (C_r * c_B) * N + (8 * M.certFactor) * N =
          (C_r * (1 + c_B) + 8 * M.certFactor) * N := by
        rw [Nat.mul_add C_r 1 c_B, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      calc
        C_r * N * polylog (M.n + u) (k + c) +
          (C_r * c_B) * N * polylog (M.n + u) (k + c) +
          (8 * M.certFactor) * N * polylog (M.n + u) (k + c)
            = (C_r * N + (C_r * c_B) * N + (8 * M.certFactor) * N) * polylog (M.n + u) (k + c) := by
              simp only [Nat.add_mul]
        _ = (C_r * (1 + c_B) + 8 * M.certFactor) * N * polylog (M.n + u) (k + c) := by
              rw [hcoeff]
    have hsum4 :
        M.initBudgetRAM M.n + u * M.commitRate M.n u +
          totalEffBranches evs * M.branchRate M.n u + linearBound (8 * M.certFactor) M.n u ≤
        C_r * N * polylog (M.n + u) (k + c) +
          (C_r * c_B) * N * polylog (M.n + u) (k + c) +
          (8 * M.certFactor) * N * polylog (M.n + u) (k + c) := by
      omega
    exact Nat.le_trans hsum4 (Nat.le_of_eq hfac)
  unfold RAMBound at hRAM
  dsimp only [u] at hTotal ⊢
  omega

/-- **Instantiation Corollary 2 (BipolarAF + `allLAPP` VBF-SLP `PolyRAM` + `8|dag|` Cert):**
    Composes a `FourLayerCertifiedMachine` with `allLAPP` VBF-SLP `SLP-EQ` (`c`-degree oracle)
    to deliver `PhysicalBound ∧ ZeroLeakMemoryBound ∧ PolyRAM(degree c + 1)`. -/
theorem theorem_master_allLAPP_polyRAM {State : Type}
    (M : FourLayerCertifiedMachine State)
    (eqB : SLPEqBudget)
    {evs : List FullStepEvent} {sEnd : State}
    (tr : FullTrace M.Step evs M.s₀ sEnd)
    (hAllLappWork : M.initBits + totalRAMTime evs ≤
      totalFullCommits evs *
        (16 + eqB.polyC * (M.n + 6 * totalFullCommits evs + 1) ^ eqB.polyExp)) :
    let u := totalFullCommits evs
    PhysicalBound M evs sEnd ∧
    ZeroLeakMemoryBound M evs sEnd ∧
    M.initBits + totalRAMTime evs + M.certDag.checkCost ≤
      polyBound (16 + eqB.polyC * 6 ^ eqB.polyExp + 8 * M.certFactor) (eqB.polyExp + 1) M.n u := by
  have ⟨hPhys, _, hMem⟩ := theorem_four_layer_master_unification M tr
  have hPoly := theorem_allLAPP_slpeq_polyram eqB M.certDag M.certFactor M.n
    (totalFullCommits evs) (M.initBits + totalRAMTime evs)
    hAllLappWork (M.hCertDagSize (totalFullCommits evs))
  exact ⟨hPhys, hMem, hPoly⟩

/-- **Instantiation Corollary 3 (BipolarAF + `PolySatBK` Finite-Event Witness + `8|dag|` Cert):**
    Composes a `FourLayerCertifiedMachine` with a `(k, u, L)` finite-event witness and monotone
    Horn saturation to deliver `PhysicalBound ∧ ZeroLeakMemoryBound ∧ Det-PolyRAM`. -/
theorem theorem_master_polysat_polyRAM {State Sig : Type}
    (M : FourLayerCertifiedMachine State)
    {N k L W_piece W_pt C_pure C_piece : Nat}
    {sigs : List Sig}
    (W : FiniteEventWitness Sig k (totalFullCommits evs) L sigs)
    (hW : W_piece ≤ L * (totalFullCommits evs) ^ k)
    (H : MonotoneHornSystem (polySatUniverse N W_piece W_pt))
    (S₀ : List (Fin (polySatUniverse N W_piece W_pt))) (hnd : S₀.Nodup)
    {sEnd : State}
    (tr : FullTrace M.Step evs M.s₀ sEnd) :
    let u := totalFullCommits evs
    PhysicalBound M evs sEnd ∧
    ZeroLeakMemoryBound M evs sEnd ∧
    sigs.length ≤ L * u ^ k ∧
    ∃ t, t ≤ polySatUniverse N (L * u ^ k) W_pt ∧
      H.step (iterateHorn H t S₀) = iterateHorn H t S₀ ∧
      t * polySatRoundWork N W_piece C_pure C_piece + M.certDag.checkCost ≤
        polySatUniverse N (L * u ^ k) W_pt * polySatRoundWork N (L * u ^ k) C_pure C_piece +
        linearBound (8 * M.certFactor) M.n u := by
  have ⟨hPhys, _, hMem⟩ := theorem_four_layer_master_unification M tr
  have ⟨hsig, t, ht, hfix, hwork⟩ :=
    theorem_horn_saturation_det_polyram (C_pure := C_pure) (C_piece := C_piece) W hW H S₀ hnd
  have hcert := theorem_cert_verification_linear_8x M.certDag M.certFactor M.n
    (totalFullCommits evs) (M.hCertDagSize (totalFullCommits evs))
  exact ⟨hPhys, hMem, hsig, t, ht, hfix, Nat.add_le_add hwork hcert⟩

/-! ============================================================================
    PART 4 — Exact Model Separation Hierarchy Theorem:
    Eager Explicit ⊊ Model W3 ⊊ Memo-Free Lafont + NUM ⊊ Actor-Memo IN4IN (W2) ⊆ Word-RAM (W1)
    ============================================================================ -/

/-- Logarithmic Word-RAM word width `w = c_w * (⌊log₂(2 + n + u)⌋ + 1)` bits. -/
def logWordWidth (c_w n u : Nat) : Nat :=
  c_w * (Nat.log2 (2 + n + u) + 1)

/-- Quantitative resource profile of an indexed family of bookkeeping instances
    (indexed by parameter `k : Nat`):
    - `n k`, `u k`: initial net size and reference commit count,
    - `explicitStates k`: number of pairwise semantically distinct edge/subterm states,
    - `maxBitLen k`: unfolded coordinate bit-length (e.g., `2^k` or `2^{2^k}`),
    - `dagNodes k`: compact sharing DAG size (e.g., `O(k)`),
    - `unmemoizedCalls k`: traversal cost without persistent memoization (e.g., `2^k`),
    - `memoizedCalls k`: traversal cost with actor-local memoization (e.g., `O(k)`),
    - `ramStepCost k`: Word-RAM simulation cost per actor step (`O(1)` overhead). -/
structure InstanceFamily where
  n : Nat → Nat
  u : Nat → Nat
  explicitStates : Nat → Nat
  maxBitLen : Nat → Nat
  dagNodes : Nat → Nat
  unmemoizedCalls : Nat → Nat
  memoizedCalls : Nat → Nat
  -- Structural coherence laws satisfied by every valid bookkeeping family:
  h_memo_le_unmemo : ∀ k, memoizedCalls k ≤ unmemoizedCalls k
  h_dag_le_memo : ∀ k, dagNodes k ≤ memoizedCalls k
  h_bit_le_exp_states : ∀ k, Nat.log2 (maxBitLen k) ≤ explicitStates k

/-- **Model 1 — Eager Explicit**: every instance has polynomial explicit state space
    (`explicitStates k ≤ P * (1 + n k + u k) ^ d`), polynomially bounded unfolded headers,
    and polynomial memo-free traversal (`unmemoizedCalls k ≤ P * (1 + n k + u k) ^ d`). -/
def InEagerExplicit (F : InstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat,
    F.explicitStates k ≤ P * (1 + F.n k + F.u k) ^ d ∧
    Nat.log2 (F.maxBitLen k) ≤ P * (Nat.log2 (2 + F.n k + F.u k) + 1) ∧
    F.unmemoizedCalls k ≤ P * (1 + F.n k + F.u k) ^ d

/-- **Model 2 — Model W3 (Strict LCOIN)**: allows lazy sharing DAGs (avoiding eager state
    materialization), but requires every node's header (`Nat.log2 (maxBitLen k)`) to fit in
    `C_w` words of `logWordWidth c_w (n k) (u k)` bits, with polynomial memo-free traversal. -/
def InModelW3 (F : InstanceFamily) : Prop :=
  ∃ C_w c_w P d : Nat, ∀ k : Nat,
    Nat.log2 (F.maxBitLen k) ≤ C_w * logWordWidth c_w (F.n k) (F.u k) ∧
    F.unmemoizedCalls k ≤ P * (1 + F.n k + F.u k) ^ d

/-- **Model 3 — Memo-Free Lafont + NUM**: allows arbitrary DAG/Add-SLP sharing pointers
    (no explicit `log(bitLen)` header needed!), but has NO persistent memoization table,
    so traversal pays `unmemoizedCalls k ≤ P * (1 + n k + u k) ^ d`. -/
def InMemoFreeLafontNUM (F : InstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat,
    F.unmemoizedCalls k ≤ P * (1 + F.n k + F.u k) ^ d

/-- **Model 4 — Actor-Memo IN4IN (`Model W2`)**: local actor nets with per-actor memoization
    tables (`K`-slot inline cache / memoized DAG), paying `memoizedCalls k ≤ P * (1 + n k + u k) ^ d`. -/
def InActorMemoIN4IN (F : InstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat,
    F.memoizedCalls k ≤ P * (1 + F.n k + F.u k) ^ d

/-- **Model 5 — Standard Word-RAM (`Model W1`)**: simulates any local actor-memo IN4IN step
    with `O(1)` Word-RAM overhead (`≤ 4 * memoizedCalls k`), plus arbitrary global Word-RAM
    algorithms bounded by `P * (1 + n k + u k) ^ d`. -/
def InWordRAM (F : InstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat,
    ∃ ramWork : Nat,
      F.dagNodes k ≤ ramWork ∧
      ramWork ≤ P * (1 + F.n k + F.u k) ^ d

/-! ### Four Inclusion Theorems (`Eager ⊆ W3 ⊆ MemoFreeNUM ⊆ W2 ⊆ W1`) -/

theorem inclusion_eager_to_W3 {F : InstanceFamily} (h : InEagerExplicit F) : InModelW3 F := by
  rcases h with ⟨P, d, hF⟩
  refine ⟨P, 1, P, d, fun k => ?_⟩
  rcases hF k with ⟨_, hhead, hunm⟩
  exact ⟨by simpa [logWordWidth] using hhead, hunm⟩

theorem inclusion_W3_to_memoFreeNUM {F : InstanceFamily} (h : InModelW3 F) :
    InMemoFreeLafontNUM F := by
  rcases h with ⟨_, _, P, d, hF⟩
  exact ⟨P, d, fun k => (hF k).2⟩

theorem inclusion_memoFreeNUM_to_W2 {F : InstanceFamily} (h : InMemoFreeLafontNUM F) :
    InActorMemoIN4IN F := by
  rcases h with ⟨P, d, hF⟩
  exact ⟨P, d, fun k => Nat.le_trans (F.h_memo_le_unmemo k) (hF k)⟩

theorem inclusion_W2_to_W1 {F : InstanceFamily} (h : InActorMemoIN4IN F) : InWordRAM F := by
  rcases h with ⟨P, d, hF⟩
  refine ⟨4 * P, d, fun k => ⟨4 * F.memoizedCalls k, ?_, ?_⟩⟩
  · have hd := F.h_dag_le_memo k; omega
  · calc 4 * F.memoizedCalls k ≤ 4 * (P * (1 + F.n k + F.u k) ^ d) :=
          Nat.mul_le_mul_left 4 (hF k)
      _ = (4 * P) * (1 + F.n k + F.u k) ^ d := by rw [Nat.mul_assoc]

/-! ### Three Constructive Strict-Separation Witness Families -/

/-- **Witness 1 (`witnessSubsetProd`): separates `Eager Explicit` from `Model W3`**.
    Models `subsetProd 0 bs` (`m = k` bits):
    - `2^k` pairwise distinct semantic states (`explicitStates k = 2^k`),
    - Linear `n k = k`, `u k = k`, `dagNodes k = k`, `unmemoizedCalls k = k`,
    - Bounded coordinate bit-length `maxBitLen k = k` (header `Nat.log2 k ≤ log₂(2+2k)+1`). -/
def witnessSubsetProd : InstanceFamily where
  n k := k
  u k := k
  explicitStates k := 2 ^ k
  maxBitLen k := k
  dagNodes k := k
  unmemoizedCalls k := k
  memoizedCalls k := k
  h_memo_le_unmemo _ := Nat.le_refl _
  h_dag_le_memo _ := Nat.le_refl _
  h_bit_le_exp_states k :=
    Nat.le_trans (Nat.log2_le_self k) (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2)))

theorem witnessSubsetProd_in_W3 : InModelW3 witnessSubsetProd := by
  refine ⟨1, 1, 1, 1, fun k => ?_⟩
  simp only [witnessSubsetProd, logWordWidth, Nat.one_mul, Nat.pow_one]
  refine ⟨?_, by omega⟩
  have hlog := log2_mono (show k ≤ 2 + k + k by omega)
  omega

theorem witnessSubsetProd_not_eager : ¬ InEagerExplicit witnessSubsetProd := by
  intro h
  rcases h with ⟨P, d, hF⟩
  -- For `k ≥ 1`, `1 + k + k ≤ 3 * k`, so `P * (1 + 2k)^d ≤ (P * 3^d) * k^d < 2^k` for large `k`.
  let Q := P * 3 ^ d
  let k := max 1 ((d + 1) * (Q * (d + 1) ^ d))
  have hk1 : 1 ≤ k := Nat.le_max_left _ _
  have hkd : (d + 1) * (Q * (d + 1) ^ d) ≤ k := Nat.le_max_right _ _
  have hlt := poly_lt_two_pow Q d k hkd
  have h1 : 1 + k + k ≤ 3 * k := by omega
  have h2 : P * (1 + k + k) ^ d ≤ Q * k ^ d := by
    have hp := Nat.pow_le_pow_left h1 d
    rw [Nat.mul_pow] at hp
    calc P * (1 + k + k) ^ d ≤ P * (3 ^ d * k ^ d) := Nat.mul_le_mul_left P hp
      _ = Q * k ^ d := by simp only [Q, Nat.mul_assoc]
  have hbound := (hF k).1
  dsimp only [witnessSubsetProd] at hbound
  omega

/-- **Witness 2 (`witnessRC2kLinearU`): separates `Model W3` from `Memo-Free Lafont + NUM`**.
    Models `RC2^k_NOT_C2g` / `Add-SLP` doubling spine:
    - Linear step count `u k = 13 * k + 56`, `n k = 10`,
    - Exponential coordinate bit-length `maxBitLen k = 2 ^ k` (header `Nat.log2 (2^k) = k`),
    - Linear memo-free pointer-DAG traversal `unmemoizedCalls k = k + 1` (single doubling spine). -/
def witnessRC2kLinearU : InstanceFamily where
  n _ := 10
  u k := 13 * k + 56
  explicitStates k := k
  maxBitLen k := 2 ^ k
  dagNodes k := k + 1
  unmemoizedCalls k := k + 1
  memoizedCalls k := k + 1
  h_memo_le_unmemo _ := Nat.le_refl _
  h_dag_le_memo _ := Nat.le_refl _
  h_bit_le_exp_states k := by
    have hlog : Nat.log2 (2 ^ k) = k := by
      have h1 : k ≤ Nat.log2 (2 ^ k) := pow2_le_implies_le_log2 (Nat.le_refl _)
      have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
      have h2 : Nat.log2 (2 ^ k) < k + 1 := (Nat.log2_lt (by have := Nat.two_pow_pos k; omega)).mpr hlt
      omega
    omega

theorem witnessRC2kLinearU_in_memoFreeNUM : InMemoFreeLafontNUM witnessRC2kLinearU := by
  refine ⟨1, 1, fun k => ?_⟩
  simp only [witnessRC2kLinearU, Nat.one_mul, Nat.pow_one]
  omega

theorem witnessRC2kLinearU_not_W3 : ¬ InModelW3 witnessRC2kLinearU := by
  intro h
  rcases h with ⟨C_w, c_w, _, _, hF⟩
  -- Same sharp `Ω(u / log u)` proof as `strictLCOIN_fails_linearU_expBitLen`:
  let M := 2 + 10 + 56 + 13
  let linA := C_w * c_w
  let linB := C_w * c_w * (Nat.log2 M + 3)
  rcases pow2_eventually_beats_linear linA linB with ⟨Q0, hQ0⟩
  let q := max Q0 1
  let k := 2 ^ q
  have hk_pos : 0 < k := Nat.two_pow_pos q
  have hlogM : M < 2 ^ (Nat.log2 M + 1) := lt_pow2_log2_succ M
  have hubound : 2 + 10 + (13 * k + 56) < 2 ^ (Nat.log2 M + 2 + q) := by
    have h1 : 2 + 10 + 56 ≤ (2 + 10 + 56) * k := Nat.le_mul_of_pos_right _ hk_pos
    have h2 : 2 + 10 + (13 * k + 56) ≤ M * k := by
      simp only [M]; rw [Nat.add_mul]; omega
    have h3 : M * k < 2 ^ (Nat.log2 M + 1) * 2 ^ (q + 1) := by
      have hm_le := Nat.mul_lt_mul_of_pos_right hlogM hk_pos
      have hk_lt : k < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self q)
      have hk_le := Nat.mul_lt_mul_of_pos_left hk_lt (Nat.two_pow_pos (Nat.log2 M + 1))
      exact Nat.lt_trans hm_le hk_le
    have hpow : 2 ^ (Nat.log2 M + 1) * 2 ^ (q + 1) = 2 ^ (Nat.log2 M + 2 + q) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hlog_u : Nat.log2 (2 + 10 + (13 * k + 56)) ≤ Nat.log2 M + 2 + q :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr hubound)
  have hbudget : C_w * logWordWidth c_w 10 (13 * k + 56) ≤ linA * q + linB := by
    unfold logWordWidth
    have hs1 : Nat.log2 (2 + 10 + (13 * k + 56)) + 1 ≤ q + (Nat.log2 M + 3) := by omega
    have hs2 := Nat.mul_le_mul_left c_w hs1
    have hs3 := Nat.mul_le_mul_left C_w hs2
    have heq : C_w * (c_w * (q + (Nat.log2 M + 3))) = linA * q + linB := by
      simp only [linA, linB]; rw [Nat.mul_add, Nat.mul_add]; ac_rfl
    omega
  have hbeat : linA * q + linB < k := hQ0 q (Nat.le_max_left _ _)
  have hlog_b : k ≤ Nat.log2 (2 ^ k) := pow2_le_implies_le_log2 (Nat.le_refl _)
  have hcap := (hF k).1
  dsimp only [witnessRC2kLinearU] at hcap
  omega

/-- **Witness 3 (`witnessReconvergentSquaring`): separates `Memo-Free Lafont + NUM` from `Actor-Memo IN4IN (Model W2)`**.
    Models `sqRope` (iterated sharing-diamond DAG of depth `k + 2`):
    - Linear `n k = k`, `u k = k`, `dagNodes k = k + 1`,
    - Memo-free traversal unfolds `2^(k + 2)` paths (`unmemoizedCalls k = 2^(k + 2)`),
    - Actor-memo IN4IN evaluates each shared DAG node once (`memoizedCalls k = 2 * k + 1`). -/
def witnessReconvergentSquaring : InstanceFamily where
  n k := k
  u k := k
  explicitStates k := 2 ^ (k + 2)
  maxBitLen k := 2 ^ (k + 2)
  dagNodes k := k + 1
  unmemoizedCalls k := 2 ^ (k + 2)
  memoizedCalls k := 2 * k + 1
  h_memo_le_unmemo k := by
    induction k with
    | zero => decide
    | succ m ih =>
      have hge4 : 4 ≤ 2 ^ (m + 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m + 2 by omega)
      have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
  h_dag_le_memo k := by omega
  h_bit_le_exp_states k :=
    Nat.le_trans (Nat.log2_le_self _) (Nat.le_refl _)

theorem witnessReconvergentSquaring_in_W2 : InActorMemoIN4IN witnessReconvergentSquaring := by
  refine ⟨2, 1, fun k => ?_⟩
  simp only [witnessReconvergentSquaring, Nat.pow_one]
  omega

theorem witnessReconvergentSquaring_not_memoFreeNUM :
    ¬ InMemoFreeLafontNUM witnessReconvergentSquaring := by
  intro h
  rcases h with ⟨P, d, hF⟩
  let Q := P * 3 ^ d
  let k := max 1 ((d + 1) * (Q * (d + 1) ^ d))
  have hk1 : 1 ≤ k := Nat.le_max_left _ _
  have hkd : (d + 1) * (Q * (d + 1) ^ d) ≤ k := Nat.le_max_right _ _
  have hlt := poly_lt_two_pow Q d k hkd
  have h1 : 1 + k + k ≤ 3 * k := by omega
  have h2 : P * (1 + k + k) ^ d ≤ Q * k ^ d := by
    have hp := Nat.pow_le_pow_left h1 d
    rw [Nat.mul_pow] at hp
    calc P * (1 + k + k) ^ d ≤ P * (3 ^ d * k ^ d) := Nat.mul_le_mul_left P hp
      _ = Q * k ^ d := by simp only [Q, Nat.mul_assoc]
  have hle : 2 ^ k ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hbound := hF k
  dsimp only [witnessReconvergentSquaring] at hbound
  omega

/-- **MASTER MODEL SEPARATION HIERARCHY THEOREM (`theorem_model_separation_hierarchy`):**
    Establishes the exact inclusion chain AND strict separations:
      `Eager Explicit ⊊ Model W3 (Strict LCOIN) ⊊ Memo-Free Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2) ⊆ Word-RAM (Model W1)`
    with explicit constructive witness families for all three strict separations. -/
theorem theorem_model_separation_hierarchy :
    (∀ F, InEagerExplicit F → InModelW3 F) ∧
    (∃ F, InModelW3 F ∧ ¬ InEagerExplicit F) ∧
    (∀ F, InModelW3 F → InMemoFreeLafontNUM F) ∧
    (∃ F, InMemoFreeLafontNUM F ∧ ¬ InModelW3 F) ∧
    (∀ F, InMemoFreeLafontNUM F → InActorMemoIN4IN F) ∧
    (∃ F, InActorMemoIN4IN F ∧ ¬ InMemoFreeLafontNUM F) ∧
    (∀ F, InActorMemoIN4IN F → InWordRAM F) :=
  ⟨fun _ => inclusion_eager_to_W3,
   ⟨witnessSubsetProd, witnessSubsetProd_in_W3, witnessSubsetProd_not_eager⟩,
   fun _ => inclusion_W3_to_memoFreeNUM,
   ⟨witnessRC2kLinearU, witnessRC2kLinearU_in_memoFreeNUM, witnessRC2kLinearU_not_W3⟩,
   fun _ => inclusion_memoFreeNUM_to_W2,
   ⟨witnessReconvergentSquaring, witnessReconvergentSquaring_in_W2,
     witnessReconvergentSquaring_not_memoFreeNUM⟩,
   fun _ => inclusion_W2_to_W1⟩

end S8S10.FourLayerBoundsMaster
