/-!
# Sprint 45 — Track 45F (`Candidate 101` / `s8s10-cdd101`):
# Concrete Operational `ProjectedMachine` Instantiation (Beta-Free `[w]X` 25-Rule S8S10 Reducer),
# `44F` Audit Repair, and Unified `HalfOverlap` + `DiamondDepth` + `Run-Bounded Cut` Master Bridge

Standalone `Init`-only Lean `4.24.0` formalization (zero third-party libraries,
zero imports, standard Lean 4 kernel foundations only).

## Architecture
- **Part 0:** Constructive `log2Nat`, exponential dominance (`pow2_beats_poly`,
  `exp_beats_quasipoly`), `NodupNat` / `unionNodup` / `interNonempty`, and injective
  Cantor-pairing Gödel encoders (`pairNat`, `encodeInt`, `encodeListNat`).
- **Part 1 — Core 25-Rule Semantic Types & Explicit `44F` Audit Regression (`Raw44FRegression`):**
  - Exact 10-tag, 25-rule partition (`9 ERA + 11 DEMAND + 5 splicing`), `SemanticRopeDAG`,
    and `S8S10Net` matching `43F`/`44F`.
  - Honest audit of `44F`'s `S8S10Step` free-metadata loophole (`Raw44FRegression`):
    explicit proofs that on raw `44F` traces, `ii = (λx. x)(λx. x)` reaches arbitrary
    `N.maxPSlp = k + 1` in 1 step while keeping `conjShCount = sqFFCount = maxDiamondDepth = 0`,
    refuting `Raw44F_FullUTLC_DetQuasiPolyRAM` and `LeafPieceBound` for every fixed `B0`.
- **Part 2 — REAL, EXECUTABLE, DETERMINISTIC Beta-Free (`[w]X`) 25-Rule S8S10 Reducer
  (`ConcreteS8S10Reducer`, `[机证]`):**
  - Exact canonical positive dyadic rationals `DyadPos` and canonical Thompson-`F`
    piecewise-affine homeomorphisms `PAHomeo` (`id`, `X`, `X⁻¹`, `X²`, `inv`, `lift`,
    beta-free `xBridge e w = [w]X`, `comp`, `evalPt`), with machine-checked proofs of
    unconditional `R_cm = 0`, PR #3 turns/oscillation bound `pieces ≤ (osc + 1) * (maxSlopeLog + 2)`,
    and injective canonical `semId` encoding (`quot_congruent`).
  - Exact reflection-key free-product algebra in `* C₂` (`reduceRefl`, `conjRefl`,
    `conjRefl_invol`, `conjRefl_length_le`).
  - Concrete append-only `WordDAG` of timestamped `TSWord` expressions (ZERO free metadata!).
  - Concrete port-wired `OpNode` (`id, tag, port0, port1, port2, fanId, fanWord, reflKey`)
    and `OpNet`, genuine port-wired `translateOp : ClosedTerm → OpNet`, principal-to-principal
    `activePairs : OpNet → List ActivePair`, and deterministic local rewiring
    `fireActivePair : OpNet → ActivePair → OpNet` for ALL 25 polarized rules.
- **Part 3 — Concrete Instantiation of `ProjectedMachine` & Defeat of `OneStep.lean` (`[机证]`):**
  - `def concreteProjectedMachine : ProjectedMachine` projecting `OpNet` into `S8S10Net`
    across ALL schedules (`next s = (activePairs s).map (fireActivePair s)`), with
    proven linear DAG growth (`≤ n + 8 * u + 4 ≤ 9 * (n + u + 1)`), unconditional
    `LeafPieceBound N.dag 3`, finite per-input bound (`fixed_input_finite`), and
    `theorem_proxy_dominates_step_work` linking `N.maxPSlp` to actual `PAHomeo` step work.
  - `theorem_concrete_reducer_defeats_onestep_exploit`: kernel-verified proof that on
    `ii = (λx. x)(λx. x)`, EVERY 1-step reachable state `N` of `concreteProjectedMachine`
    satisfies `N.maxPSlp ≤ 4` (uniquely reducing to `λy. y` with `N.maxPSlp = 1`),
    permanently defeating `OneStep.lean`'s `maxPSlp = k + 1` exploit.
- **Part 4 — Unified 3-Pathway Boss-1 Master Bridge on `concreteProjectedMachine` (`[机证]`):**
  1. **Pathway A (PR #1 `HalfOverlap`)**: `HalfOverlap` on reachable quotient trees ⇒
     Quadratic `P_max` ⇒ `FullUTLC_DetPolyRAM concreteProjectedMachine` (plus `NoAmpSharing`
     ⇒ Linear `P_max` ⇒ Cubic `Deg 3 DetPolyRAM`).
  2. **Pathway B (`44D` `DiamondDepth`)**: `DiamondDepth = O(log(n+u))` (WITHOUT needing
     `LeafPieceBound` assumption!) ⇒ Polynomial `P_max` ⇒ `FullUTLC_DetPolyRAM concreteProjectedMachine`.
  3. **Pathway C (`cdd102` + `45B/C` Run-Bounded Cut Automaton)**: Concrete `RLEStack`
     Cut Automaton (`cutStepX`, `cutStepXInv`, `cutStepLift`), proven state-space bound
     `≤ 2 * (b + 1) * (L + 1)^b`, and reflection-key `ANN` separation ⇒
     `OnlineBK_DetPolyRAM concreteProjectedMachine`.
  - Grand Master Capstone `track45f_concrete_projected_machine_master`.
-/

namespace S8S10.ConcreteProjectedS8S10Machine

/-! ============================================================================
    PART 0: Constructive `log2Nat`, Exponential Dominance, `NodupNat`, &
            Injective Cantor-Pairing Encoders
    ============================================================================ -/

def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one : log2Nat 1 = 0 := by simp [log2Nat]

theorem log2Nat_step {n : Nat} (h : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k => simp [log2Nat]; congr 1; omega

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a < 2
    · cases a with
      | zero => simp [log2Nat_zero]
      | succ m =>
        cases m with
        | zero => simp [log2Nat_one]
        | succ _ => omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_step ha2, log2Nat_step hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right h
      have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (a / 2) hlt hdiv
      omega

theorem pow2_le_of_log2Nat (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ log2Nat n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : 2 ≤ n := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    rw [log2Nat_step h2]
    have hdiv : 2 ^ k ≤ n / 2 := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    have hrec := ih (n / 2) hdiv
    omega

theorem pow2_log2Nat_le {q : Nat} (hq : 1 ≤ q) : 2 ^ log2Nat q ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq2 : q < 2
    · have : q = 1 := by omega
      subst this; simp [log2Nat_one]
    · have h2 : 2 ≤ q := by omega
      rw [log2Nat_step h2]
      have hlt : q / 2 < q := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (q / 2) hlt (by omega)
      have hp : 2 ^ (1 + log2Nat (q / 2)) = 2 * 2 ^ log2Nat (q / 2) := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      rw [hp]; omega

theorem lt_pow2_log2Nat_succ (q : Nat) : q < 2 ^ (log2Nat q + 1) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq2 : q < 2
    · cases q with
      | zero => simp [log2Nat_zero]
      | succ m =>
        cases m with
        | zero => simp [log2Nat_one]
        | succ _ => omega
    · have h2 : 2 ≤ q := by omega
      rw [log2Nat_step h2]
      have hlt : q / 2 < q := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (q / 2) hlt
      have hp : 2 ^ (1 + log2Nat (q / 2) + 1) = 2 * 2 ^ (log2Nat (q / 2) + 1) := by
        have : 1 + log2Nat (q / 2) + 1 = (log2Nat (q / 2) + 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      rw [hp]; omega

theorem log2Nat_mul_two_le (n : Nat) : log2Nat (2 * n) ≤ log2Nat n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [log2Nat_zero]
  · have h2 : 2 ≤ 2 * n := by omega
    rw [log2Nat_step h2]
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
    omega

theorem log2Nat_mul_pow2_le (k n : Nat) : log2Nat (2 ^ k * n) ≤ log2Nat n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmul]
    have hstep := log2Nat_mul_two_le (2 ^ k * n)
    omega

theorem pow2_beats_poly (c d : Nat) :
    ∃ m0 : Nat, ∀ m : Nat, m0 ≤ m → c * (m + 1) ^ d < 2 ^ m := by
  have hlin : ∀ B : Nat, ∃ N : Nat, ∀ q : Nat, N ≤ q → B * (q + 1) < 2 ^ q := by
    intro B
    refine ⟨B + 3, ?_⟩
    intro q hq
    induction q with
    | zero => omega
    | succ q ihq =>
      by_cases hbase_q : q < B + 3
      · have hqeq : q = B + 2 := by omega
        subst hqeq
        have hsq : ∀ t : Nat, t * (t + 4) < 2 ^ (t + 3) := by
          intro t
          induction t with
          | zero => decide
          | succ t iht =>
            have hp : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by
              have : t + 1 + 3 = (t + 3) + 1 := by omega
              rw [this, Nat.pow_succ]; omega
            rw [hp]
            by_cases ht : t = 0
            · subst ht; decide
            · by_cases ht1 : t = 1
              · subst ht1; decide
              · have hquad : (t + 1) * (t + 1 + 4) ≤ 2 * (t * (t + 4)) := by
                  have hadd4 : t + 1 + 4 = t + 5 := by omega
                  rw [hadd4]
                  have : (t + 1) * (t + 5) = t * t + 6 * t + 5 := by
                    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
                  have : 2 * (t * (t + 4)) = 2 * (t * t) + 8 * t := by
                    rw [Nat.mul_add]; omega
                  have hge : 4 ≤ t * t :=
                    Nat.mul_le_mul (by omega : 2 ≤ t) (by omega : 2 ≤ t)
                  omega
                omega
        exact hsq B
      · have hqge : B + 3 ≤ q := by omega
        have hrec := ihq hqge
        have hp : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
        rw [hp]
        have hstep : B * (q + 1 + 1) ≤ 2 * (B * (q + 1)) := by
          have hq2 : q + 1 + 1 = q + 2 := by omega
          rw [hq2, Nat.mul_add, Nat.mul_add]
          omega
        omega
  have hbase : ∀ k : Nat, ∃ m0 : Nat, ∀ m : Nat, m0 ≤ m → (m + 1) ^ k < 2 ^ m := by
    intro k
    cases k with
    | zero =>
      refine ⟨1, ?_⟩
      intro m hm
      have h1 : 2 ≤ 2 ^ m := by
        have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hm
        simpa using hpow
      simp; omega
    | succ k' =>
      let K := k' + 1
      rcases hlin (2 * K) with ⟨N, hN⟩
      refine ⟨N * K, ?_⟩
      intro m hm
      let q := m / K
      have hKpos : 0 < K := by omega
      have hqN : N ≤ q := (Nat.le_div_iff_mul_le hKpos).mpr hm
      have hm_le : m + 1 ≤ 2 * K * (q + 1) := by
        have hdiv : K * q + m % K = m := Nat.div_add_mod m K
        have hmod : m % K < K := Nat.mod_lt m hKpos
        have h1 : K * (q + 1) = K * q + K := Nat.mul_succ K q
        have h2 : 2 * K * (q + 1) = K * (q + 1) + K * (q + 1) := by
          rw [Nat.mul_assoc]; omega
        omega
      have hstep : 2 * K * (q + 1) < 2 ^ q := hN q hqN
      have hlt1 : m + 1 < 2 ^ q := Nat.lt_of_le_of_lt hm_le hstep
      have hpow_lt : (m + 1) ^ K < (2 ^ q) ^ K := by
        have : ∀ e : Nat, 1 ≤ e → ∀ x y : Nat, x < y → x ^ e < y ^ e := by
          intro e he x y hxy
          induction e with
          | zero => omega
          | succ e' ihe =>
            cases e' with
            | zero => simpa using hxy
            | succ e'' =>
              have hrec := ihe (by omega)
              rw [Nat.pow_succ x (e'' + 1), Nat.pow_succ y (e'' + 1)]
              have hypos : 0 < y := by omega
              have h1 : x ^ (e'' + 1) * x ≤ x ^ (e'' + 1) * y := Nat.mul_le_mul_left _ (by omega)
              have h2 : x ^ (e'' + 1) * y < y ^ (e'' + 1) * y := Nat.mul_lt_mul_of_pos_right hrec hypos
              exact Nat.lt_of_le_of_lt h1 h2
        exact this K (by omega) (m + 1) (2 ^ q) hlt1
      have hpow_eq : (2 ^ q) ^ K = 2 ^ (q * K) := (Nat.pow_mul 2 q K).symm
      have hqK_le : q * K ≤ m := Nat.div_mul_le_self m K
      have hpow_mono : 2 ^ (q * K) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hqK_le
      exact Nat.lt_of_lt_of_le (hpow_eq ▸ hpow_lt) hpow_mono
  rcases hbase (d + 1) with ⟨m0, hm0⟩
  refine ⟨max m0 c, ?_⟩
  intro m hm
  have hm1 : m0 ≤ m := Nat.le_trans (Nat.le_max_left ..) hm
  have hm2 : c ≤ m := Nat.le_trans (Nat.le_max_right ..) hm
  have h1 : (m + 1) ^ (d + 1) < 2 ^ m := hm0 m hm1
  have h2 : c * (m + 1) ^ d ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
  have h3 : (m + 1) * (m + 1) ^ d = (m + 1) ^ (d + 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
  omega

theorem exp_beats_quasipoly (A r c b : Nat) :
    ∃ s0 : Nat, ∀ s : Nat, s0 ≤ s →
      (A * (s + 1) ^ r + 2) ^ (c * log2Nat (A * (s + 1) ^ r + 2) + b) < 2 ^ s := by
  let K := log2Nat (A + 2) + r + 2
  have hlog_bound : ∀ s : Nat,
      log2Nat (A * (s + 1) ^ r + 2) + 1 ≤ K * (log2Nat (s + 1) + 1) := by
    intro s
    have hA : A + 2 ≤ 2 ^ (log2Nat (A + 2) + 1) := Nat.le_of_lt (lt_pow2_log2Nat_succ (A + 2))
    have hs1 : s + 1 ≤ 2 ^ (log2Nat (s + 1) + 1) := Nat.le_of_lt (lt_pow2_log2Nat_succ (s + 1))
    have hsr : (s + 1) ^ r ≤ (2 ^ (log2Nat (s + 1) + 1)) ^ r := Nat.pow_le_pow_left hs1 r
    rw [← Nat.pow_mul] at hsr
    have hprod : A * (s + 1) ^ r + 2 ≤ (A + 2) * (s + 1) ^ r := by
      have h1 : 1 ≤ (s + 1) ^ r := Nat.one_le_pow r (s + 1) (by omega)
      rw [Nat.add_mul]
      omega
    have hle_pow : A * (s + 1) ^ r + 2 ≤
        2 ^ (log2Nat (A + 2) + 1) * 2 ^ ((log2Nat (s + 1) + 1) * r) :=
      Nat.le_trans hprod (Nat.mul_le_mul hA hsr)
    rw [← Nat.pow_add] at hle_pow
    have hlog_pow : ∀ e : Nat, log2Nat (2 ^ e) ≤ e := by
      intro e
      induction e with
      | zero => simp [log2Nat_one]
      | succ e' ih =>
        have hp : 2 ^ (e' + 1) = 2 * 2 ^ e' := by rw [Nat.pow_succ]; omega
        rw [hp]
        have hstep := log2Nat_mul_two_le (2 ^ e')
        omega
    have hm := Nat.le_trans (log2Nat_mono hle_pow) (hlog_pow _)
    have hKmul : K * (log2Nat (s + 1) + 1) =
        log2Nat (A + 2) * (log2Nat (s + 1) + 1) + r * (log2Nat (s + 1) + 1) + 2 * (log2Nat (s + 1) + 1) := by
      change (log2Nat (A + 2) + r + 2) * (log2Nat (s + 1) + 1) = _
      rw [Nat.add_mul, Nat.add_mul]
    have hA_le : log2Nat (A + 2) ≤ log2Nat (A + 2) * (log2Nat (s + 1) + 1) := by
      have h1 : 1 ≤ log2Nat (s + 1) + 1 := by omega
      calc log2Nat (A + 2) = log2Nat (A + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ log2Nat (A + 2) * (log2Nat (s + 1) + 1) := Nat.mul_le_mul_left _ h1
    have hr_eq : (log2Nat (s + 1) + 1) * r = r * (log2Nat (s + 1) + 1) := Nat.mul_comm _ _
    omega
  let Ctot := K * (c * K + b) + 1
  rcases pow2_beats_poly (2 * Ctot) 2 with ⟨m0, hm0⟩
  refine ⟨2 ^ m0, ?_⟩
  intro s hs
  let m := log2Nat (s + 1)
  have hm0_le : m0 ≤ m := pow2_le_of_log2Nat m0 (s + 1) (by omega)
  have hbeat : (2 * Ctot) * (m + 1) ^ 2 < 2 ^ m := hm0 m hm0_le
  have hpow2_le : 2 ^ m ≤ s + 1 := pow2_log2Nat_le (by omega)
  have hL : log2Nat (A * (s + 1) ^ r + 2) + 1 ≤ K * (m + 1) := hlog_bound s
  have hbase_lt : A * (s + 1) ^ r + 2 < 2 ^ (log2Nat (A * (s + 1) ^ r + 2) + 1) :=
    lt_pow2_log2Nat_succ (A * (s + 1) ^ r + 2)
  have hbase_le : A * (s + 1) ^ r + 2 ≤ 2 ^ (K * (m + 1)) :=
    Nat.le_trans (Nat.le_of_lt hbase_lt) (Nat.pow_le_pow_right (by omega) hL)
  let E := c * log2Nat (A * (s + 1) ^ r + 2) + b
  have hE_le : E ≤ (c * K + b) * (m + 1) := by
    have h1 : c * log2Nat (A * (s + 1) ^ r + 2) ≤ c * (K * (m + 1)) :=
      Nat.mul_le_mul_left c (by omega)
    have h2 : b ≤ b * (m + 1) := by
      calc b = b * 1 := (Nat.mul_one _).symm
        _ ≤ b * (m + 1) := Nat.mul_le_mul_left b (by omega)
    have h3 : (c * K + b) * (m + 1) = c * (K * (m + 1)) + b * (m + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hpow_le : (A * (s + 1) ^ r + 2) ^ E ≤ (2 ^ (K * (m + 1))) ^ E :=
    Nat.pow_le_pow_left hbase_le E
  rw [← Nat.pow_mul] at hpow_le
  have hexp_le : K * (m + 1) * E ≤ K * (m + 1) * ((c * K + b) * (m + 1)) :=
    Nat.mul_le_mul_left _ hE_le
  have hexp_eq : K * (m + 1) * ((c * K + b) * (m + 1)) =
      (K * (c * K + b)) * (m + 1) ^ 2 := by
    have hsq : (m + 1) ^ 2 = (m + 1) * (m + 1) := by
      rw [Nat.pow_succ, Nat.pow_one]
    rw [hsq]
    calc K * (m + 1) * ((c * K + b) * (m + 1))
        = (K * (m + 1) * (c * K + b)) * (m + 1) := (Nat.mul_assoc ..).symm
      _ = (K * ((m + 1) * (c * K + b))) * (m + 1) := by rw [Nat.mul_assoc K (m + 1) (c * K + b)]
      _ = (K * ((c * K + b) * (m + 1))) * (m + 1) := by rw [Nat.mul_comm (m + 1) (c * K + b)]
      _ = ((K * (c * K + b)) * (m + 1)) * (m + 1) := by rw [← Nat.mul_assoc K (c * K + b) (m + 1)]
      _ = (K * (c * K + b)) * ((m + 1) * (m + 1)) := Nat.mul_assoc ..
  have hexp_lt_s : K * (m + 1) * E < s := by
    have h1 : K * (m + 1) * E ≤ (K * (c * K + b)) * (m + 1) ^ 2 := hexp_eq ▸ hexp_le
    have h2 : (K * (c * K + b)) * (m + 1) ^ 2 + 1 ≤ Ctot * (m + 1) ^ 2 := by
      have hpos : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
      have hsucc : Ctot * (m + 1) ^ 2 = (K * (c * K + b)) * (m + 1) ^ 2 + (m + 1) ^ 2 :=
        Nat.succ_mul (K * (c * K + b)) ((m + 1) ^ 2)
      omega
    have h3 : 2 * (Ctot * (m + 1) ^ 2) = (2 * Ctot) * (m + 1) ^ 2 := (Nat.mul_assoc 2 Ctot _).symm
    omega
  have hpow_lt : 2 ^ (K * (m + 1) * E) < 2 ^ s := by
    have hle1 : K * (m + 1) * E + 1 ≤ s := by omega
    have hmono := Nat.pow_le_pow_right (by omega : 0 < 2) hle1
    have hsucc : 2 ^ (K * (m + 1) * E + 1) = 2 ^ (K * (m + 1) * E) * 2 := Nat.pow_succ 2 _
    have hpos : 1 ≤ 2 ^ (K * (m + 1) * E) := Nat.one_le_pow _ 2 (by omega)
    omega
  exact Nat.lt_of_le_of_lt hpow_le hpow_lt

-- NodupNat & List set helpers
def memBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memBool x ys

theorem memBool_eq_true_iff (x : Nat) (l : List Nat) : memBool x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memBool]
  | cons y ys ih =>
    unfold memBool
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (x == y) = false := beq_false_of_ne hxy
      simp [hne, ih, hxy]

def interNonempty : List Nat → List Nat → Bool
  | [], _ => false
  | x :: xs, l2 => if memBool x l2 then true else interNonempty xs l2

theorem interNonempty_eq_true_iff (l1 l2 : List Nat) :
    interNonempty l1 l2 = true ↔ ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  induction l1 with
  | nil => simp [interNonempty]
  | cons a xs ih =>
    unfold interNonempty
    by_cases hm : memBool a l2 = true
    · simp only [hm, ite_true, true_iff]
      exact ⟨a, List.Mem.head xs, (memBool_eq_true_iff a l2).mp hm⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨x, hx1, hx2⟩
        exact ⟨x, List.Mem.tail a hx1, hx2⟩
      · rintro ⟨x, hx1, hx2⟩
        cases hx1 with
        | head => exact absurd ((memBool_eq_true_iff a l2).mpr hx2) hm
        | tail _ hxs => exact ⟨x, hxs, hx2⟩

inductive NodupNat : List Nat → Prop where
  | nil : NodupNat []
  | cons {x : Nat} {xs : List Nat} (hnot : x ∉ xs) (hnd : NodupNat xs) : NodupNat (x :: xs)

def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseNat x ys

theorem length_eraseNat_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) :
    (eraseNat x l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold eraseNat
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ite_false, List.length_cons]
      have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      have := ih hmem
      omega

theorem mem_eraseNat_of_mem_ne {x a : Nat} {l : List Nat} (h : a ∈ l) (hne : a ≠ x) :
    a ∈ eraseNat x l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold eraseNat
    by_cases hxy : x = y
    · simp only [hxy, ite_true]
      cases h with
      | head => exact absurd hxy.symm hne
      | tail _ hm => exact hm
    · simp only [hxy, ite_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (ih hm)

theorem length_le_of_nodup_subset (l1 l2 : List Nat) (hnd : NodupNat l1)
    (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction hnd generalizing l2 with
  | nil => simp
  | cons hnot hnd ih =>
    rename_i a xs
    have ha : a ∈ l2 := hsub a (List.Mem.head xs)
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseNat a l2 := by
      intro y hy
      have hne : y ≠ a := fun h => hnot (h ▸ hy)
      exact mem_eraseNat_of_mem_ne (hsub y (List.Mem.tail a hy)) hne
    have hle := ih (eraseNat a l2) hsub'
    have her := length_eraseNat_of_mem ha
    simp only [List.length_cons]
    omega

def unionNodup : List Nat → List Nat → List Nat
  | [], l2 => l2
  | x :: xs, l2 =>
    let rest := unionNodup xs l2
    if memBool x rest then rest else x :: rest

theorem mem_unionNodup (a : Nat) (l1 l2 : List Nat) :
    a ∈ unionNodup l1 l2 ↔ a ∈ l1 ∨ a ∈ l2 := by
  induction l1 with
  | nil => simp [unionNodup]
  | cons x xs ih =>
    unfold unionNodup
    dsimp only
    by_cases hm : memBool x (unionNodup xs l2) = true
    · simp only [hm, ite_true]
      rw [ih]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Or.inl (List.Mem.tail x h1)
        · exact Or.inr h2
      · intro h
        rcases h with h1 | h2
        · cases h1 with
          | head => exact ih.mp ((memBool_eq_true_iff a _).mp hm)
          | tail _ hxs => exact Or.inl hxs
        · exact Or.inr h2
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        cases h with
        | head => exact Or.inl (List.Mem.head xs)
        | tail _ hrest =>
          rcases ih.mp hrest with h1 | h2
          · exact Or.inl (List.Mem.tail _ h1)
          · exact Or.inr h2
      · intro h
        rcases h with h1 | h2
        · cases h1 with
          | head => exact List.Mem.head _
          | tail _ hxs => exact List.Mem.tail _ (ih.mpr (Or.inl hxs))
        · exact List.Mem.tail _ (ih.mpr (Or.inr h2))

theorem nodup_unionNodup (l1 l2 : List Nat) (h1 : NodupNat l1) (h2 : NodupNat l2) :
    NodupNat (unionNodup l1 l2) := by
  induction h1 with
  | nil => exact h2
  | @cons x xs _ _ ih =>
    unfold unionNodup
    dsimp only
    by_cases hm : memBool x (unionNodup xs l2) = true
    · simp only [hm, ite_true]; exact ih
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      apply NodupNat.cons _ ih
      intro hmem
      exact hm ((memBool_eq_true_iff x _).mpr hmem)

theorem length_unionNodup_ge_left (l1 l2 : List Nat) (h1 : NodupNat l1) :
    l1.length ≤ (unionNodup l1 l2).length :=
  length_le_of_nodup_subset l1 (unionNodup l1 l2) h1
    (fun x hx => (mem_unionNodup x l1 l2).mpr (Or.inl hx))

theorem length_unionNodup_ge_right (l1 l2 : List Nat) :
    l2.length ≤ (unionNodup l1 l2).length := by
  induction l1 with
  | nil => simp [unionNodup]
  | cons x xs ih =>
    unfold unionNodup
    dsimp only
    by_cases hm : memBool x (unionNodup xs l2) = true
    · simp only [hm, ite_true]; exact ih
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

theorem length_unionNodup_disjoint (l1 l2 : List Nat) (h1 : NodupNat l1)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    (unionNodup l1 l2).length = l1.length + l2.length := by
  induction h1 with
  | nil => simp [unionNodup]
  | @cons x xs hnot _ ih =>
    unfold unionNodup
    dsimp only
    have hx_not_u : x ∉ unionNodup xs l2 := by
      intro hm
      rcases (mem_unionNodup x xs l2).mp hm with hxs | hl2
      · exact hnot hxs
      · exact hdisj x (List.Mem.head xs) hl2
    have hmb : memBool x (unionNodup xs l2) = false := by
      cases hc : memBool x (unionNodup xs l2)
      · rfl
      · exfalso; exact hx_not_u ((memBool_eq_true_iff x _).mp hc)
    simp only [hmb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    have hdisj' : ∀ y, y ∈ xs → y ∉ l2 := fun y hy => hdisj y (List.Mem.tail x hy)
    have hrec := ih hdisj'
    omega

theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_cases hlt : i < l.length
  · exact hlt
  · exfalso
    have hnone : l[i]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at h; cases h

theorem getElem?_append_lt {α : Type} (l1 l2 : List α) {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact ih (by simp at hi; omega)

theorem getElem?_append_singleton_eq {α : Type} (l : List α) (a : α) :
    (l ++ [a])[l.length]? = some a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
    exact ih

theorem getElem?_append_singleton_gt {α : Type} (l : List α) (a : α) {i : Nat}
    (hi : l.length < i) : (l ++ [a])[i]? = none := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ m => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact ih (by simp at hi; omega)

-- Triangular numbers & injective Cantor pairing (for canonical injective `semId`)
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n + 1

theorem tri_strict_step {a b : Nat} (h : a < b) : tri a + a < tri b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : tri (b + 1) = tri b + b + 1 := rfl
    rw [hstep]
    by_cases hab : a = b
    · subst hab; omega
    · have := ih (by omega)
      omega

def pairNat (a b : Nat) : Nat := tri (a + b) + b

theorem pairNat_inj {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold pairNat at h
  by_cases hlt : a1 + b1 < a2 + b2
  · have := tri_strict_step hlt; omega
  · by_cases hgt : a2 + b2 < a1 + b1
    · have := tri_strict_step hgt; omega
    · have hsum : a1 + b1 = a2 + b2 := by omega
      rw [hsum] at h
      omega

def encodeInt (z : Int) : Nat :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem encodeInt_inj {z1 z2 : Int} (h : encodeInt z1 = encodeInt z2) : z1 = z2 := by
  unfold encodeInt at h
  by_cases h1 : 0 ≤ z1 <;> by_cases h2 : 0 ≤ z2 <;> simp only [h1, h2, ↓reduceIte] at h <;> omega

def encodeListNat : List Nat → Nat
  | [] => 0
  | x :: xs => pairNat x (encodeListNat xs) + 1

theorem encodeListNat_inj {l1 l2 : List Nat} (h : encodeListNat l1 = encodeListNat l2) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [encodeListNat] at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp [encodeListNat] at h
    | cons y ys =>
      simp only [encodeListNat] at h
      have hp : pairNat x (encodeListNat xs) = pairNat y (encodeListNat ys) := by omega
      rcases pairNat_inj hp with ⟨rfl, htail⟩
      rw [ih htail]

/-! ============================================================================
    PART 1: Core Polarized 25-Rule S8S10 Structures & Explicit `44F` Audit
            Regression (`Raw44FRegression`)
    ============================================================================ -/

abbrev ABDrift := Int × Int
def abZero : ABDrift := (0, 0)

structure SemMeta where
  semId       : Nat
  pieces      : Nat
  ab          : ABDrift
  osc         : Nat
  maxSlopeLog : Nat
  pSlp        : Nat
  cBBLad      : Nat
  deriving DecidableEq, Repr

inductive SemNode where
  | leaf (info : SemMeta)
  | cat  (l r : Nat) (info : SemMeta)
  deriving DecidableEq, Repr

def SemNode.info : SemNode → SemMeta
  | .leaf m => m
  | .cat _ _ m => m

structure SemanticRopeDAG where
  nodes : List SemNode
  well_formed : ∀ (i l r : Nat) (m : SemMeta),
    nodes[i]? = some (SemNode.cat l r m) → l < i ∧ r < i
  pos_pieces : ∀ (i : Nat) (nd : SemNode), nodes[i]? = some nd → 1 ≤ nd.info.pieces
  rcm_zero : ∀ (i l r : Nat) (m : SemMeta),
    nodes[i]? = some (SemNode.cat l r m) →
    m.pieces + 1 ≤
      (match nodes[l]? with | some nl => nl.info.pieces | none => 1) +
      (match nodes[r]? with | some nr => nr.info.pieces | none => 1)
  quot_congruent : ∀ (i j : Nat) (ni nj : SemNode),
    nodes[i]? = some ni → nodes[j]? = some nj →
    ni.info.semId = nj.info.semId → ni.info = nj.info
  osc_slope_slp : ∀ (i : Nat) (nd : SemNode), nodes[i]? = some nd →
    nd.info.pSlp ≤ (nd.info.osc + 1) * (nd.info.maxSlopeLog + 2)
  slp_le_pieces : ∀ (i : Nat) (nd : SemNode), nodes[i]? = some nd → nd.info.pSlp ≤ nd.info.pieces
  slp_le_bb_lad : ∀ (i : Nat) (nd : SemNode), nodes[i]? = some nd → nd.info.pSlp ≤ 2 * nd.info.cBBLad + 1

theorem SemanticRopeDAG.ext {D1 D2 : SemanticRopeDAG} (h : D1.nodes = D2.nodes) : D1 = D2 := by
  cases D1; cases D2; simp only at h; subst h; rfl

def SemanticRopeDAG.size (D : SemanticRopeDAG) : Nat := D.nodes.length

def SemanticRopeDAG.infoOf (D : SemanticRopeDAG) (i : Nat) : SemMeta :=
  match D.nodes[i]? with
  | some nd => nd.info
  | none    => ⟨0, 1, abZero, 0, 0, 1, 0⟩

def SemanticRopeDAG.semIdOf (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).semId
def SemanticRopeDAG.pieceCount (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).pieces
def SemanticRopeDAG.abOf (D : SemanticRopeDAG) (i : Nat) : ABDrift := (D.infoOf i).ab
def SemanticRopeDAG.oscOf (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).osc
def SemanticRopeDAG.maxSlopeLogOf (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).maxSlopeLog
def SemanticRopeDAG.pSlpOf (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).pSlp
def SemanticRopeDAG.cBBLadOf (D : SemanticRopeDAG) (i : Nat) : Nat := (D.infoOf i).cBBLad

def SemanticRopeDAG.allSemIds (D : SemanticRopeDAG) : List Nat :=
  D.nodes.map (fun nd => nd.info.semId)

theorem SemanticRopeDAG.allSemIds_length (D : SemanticRopeDAG) :
    D.allSemIds.length = D.size := by
  simp [SemanticRopeDAG.allSemIds, SemanticRopeDAG.size]

theorem SemanticRopeDAG.semId_mem_allSemIds (D : SemanticRopeDAG) {i : Nat} (hi : i < D.size) :
    D.semIdOf i ∈ D.allSemIds := by
  unfold SemanticRopeDAG.semIdOf SemanticRopeDAG.infoOf SemanticRopeDAG.allSemIds
  have hget : ∃ nd, D.nodes[i]? = some nd := ⟨D.nodes[i], List.getElem?_eq_getElem hi⟩
  rcases hget with ⟨nd, hnd⟩
  rw [hnd]
  exact List.mem_map_of_mem (f := fun x : SemNode => x.info.semId) (List.mem_of_getElem? hnd)

theorem SemanticRopeDAG.quot_pieceCount_eq (D : SemanticRopeDAG) {i j : Nat}
    (hi : i < D.size) (hj : j < D.size) (hsem : D.semIdOf i = D.semIdOf j) :
    D.pieceCount i = D.pieceCount j := by
  have hgi : ∃ ni, D.nodes[i]? = some ni := ⟨D.nodes[i], List.getElem?_eq_getElem hi⟩
  have hgj : ∃ nj, D.nodes[j]? = some nj := ⟨D.nodes[j], List.getElem?_eq_getElem hj⟩
  rcases hgi with ⟨ni, hni⟩
  rcases hgj with ⟨nj, hnj⟩
  unfold SemanticRopeDAG.semIdOf SemanticRopeDAG.infoOf at hsem
  rw [hni, hnj] at hsem
  have hm := D.quot_congruent i j ni nj hni hnj hsem
  simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, hni, hnj, hm]

def SemanticRopeDAG.isSemAmp (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r m) =>
    (m.ab == abZero) && decide (max (D.pieceCount l) (D.pieceCount r) < m.pieces)
  | _ => false

def SemanticRopeDAG.isDoubling (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r m) => decide (max (D.pieceCount l) (D.pieceCount r) < m.pieces)
  | _ => false

def SemanticRopeDAG.provOf (D : SemanticRopeDAG) (i : Nat) : List Nat :=
  match D.nodes[i]? with
  | some (.cat l r m) =>
    if _ : l < i ∧ r < i then
      let u := unionNodup (D.provOf l) (D.provOf r)
      if D.isSemAmp i then
        if memBool m.semId u then u else m.semId :: u
      else u
    else []
  | _ => []
termination_by i
decreasing_by
  · exact ‹l < i ∧ r < i›.1
  · exact ‹l < i ∧ r < i›.2

def SemanticRopeDAG.isDirectSqFF (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r _) => D.isSemAmp i && (D.semIdOf l == D.semIdOf r)
  | _ => false

def SemanticRopeDAG.isConjSh (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r _) =>
    D.isSemAmp i && (D.semIdOf l != D.semIdOf r) && interNonempty (D.provOf l) (D.provOf r)
  | _ => false

def SemanticRopeDAG.diamondDepth (D : SemanticRopeDAG) (i : Nat) : Nat :=
  match h : D.nodes[i]? with
  | some (.cat l r m) =>
    (if D.isDoubling i then 1 else 0) + max (D.diamondDepth l) (D.diamondDepth r)
  | _ => 0
termination_by i
decreasing_by
  · exact (D.well_formed i l r m h).1
  · exact (D.well_formed i l r m h).2

def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow p k + (if p k then 1 else 0)

def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (maxBelow f k) (f k)

theorem countBelow_congr {p q : Nat → Bool} {k : Nat}
    (h : ∀ i, i < k → p i = q i) : countBelow p k = countBelow q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countBelow]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem maxBelow_congr {f g : Nat → Nat} {k : Nat}
    (h : ∀ i, i < k → f i = g i) : maxBelow f k = maxBelow g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maxBelow]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem countBelow_eq_zero_iff {p : Nat → Bool} {k : Nat} :
    countBelow p k = 0 ↔ ∀ i, i < k → p i = false := by
  induction k with
  | zero => simp [countBelow]
  | succ k ih =>
    simp only [countBelow]
    constructor
    · intro h i hi
      have h1 : countBelow p k = 0 := by
        cases hpk : p k <;> simp [hpk] at h <;> omega
      have h2 : p k = false := by
        cases hpk : p k
        · rfl
        · simp [hpk] at h
      by_cases hik : i < k
      · exact ih.mp h1 i hik
      · have : i = k := by omega
        subst this; exact h2
    · intro hall
      have h1 : countBelow p k = 0 := ih.mpr (fun i hi => hall i (by omega))
      have h2 : p k = false := hall k (by omega)
      simp [h1, h2]

theorem maxBelow_eq_zero_of_all_zero {f : Nat → Nat} {k : Nat}
    (hall : ∀ i, i < k → f i = 0) : maxBelow f k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maxBelow]
    rw [ih (fun i hi => hall i (by omega)), hall k (by omega)]
    rfl

def SemanticRopeDAG.sqFFCount (D : SemanticRopeDAG) : Nat :=
  countBelow (fun i => D.isDirectSqFF i) D.size

def SemanticRopeDAG.conjShCount (D : SemanticRopeDAG) : Nat :=
  countBelow (fun i => D.isConjSh i) D.size

def SemanticRopeDAG.maxDiamondDepth (D : SemanticRopeDAG) : Nat :=
  maxBelow (fun i => D.diamondDepth i) D.size

def SemanticRopeDAG.empty : SemanticRopeDAG where
  nodes := []
  well_formed := fun _ _ _ _ h => by simp at h
  pos_pieces := fun _ _ h => by simp at h
  rcm_zero := fun _ _ _ _ h => by simp at h
  quot_congruent := fun _ _ _ _ h => by simp at h
  osc_slope_slp := fun _ _ h => by simp at h
  slp_le_pieces := fun _ _ h => by simp at h
  slp_le_bb_lad := fun _ _ h => by simp at h

def SemanticRopeDAG.appendLeaf (D : SemanticRopeDAG) (m : SemMeta)
    (hp : 1 ≤ m.pieces)
    (hosc : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2))
    (hslp : m.pSlp ≤ m.pieces)
    (hbb : m.pSlp ≤ 2 * m.cBBLad + 1)
    (hcong : ∀ (j : Nat) (nj : SemNode), D.nodes[j]? = some nj → nj.info.semId = m.semId → nj.info = m) :
    SemanticRopeDAG where
  nodes := D.nodes ++ [SemNode.leaf m]
  well_formed := by
    intro i l r m' h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.well_formed i l r m' h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  pos_pieces := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.pos_pieces i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hp
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  rcm_zero := by
    intro i l r m' h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h
      have hwf := D.well_formed i l r m' h
      rw [getElem?_append_lt D.nodes _ (by omega), getElem?_append_lt D.nodes _ (by omega)]
      exact D.rcm_zero i l r m' h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  quot_congruent := by
    intro i j ni nj hi hj hsid
    by_cases hilt : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hilt] at hi
      by_cases hjlt : j < D.nodes.length
      · rw [getElem?_append_lt D.nodes _ hjlt] at hj
        exact D.quot_congruent i j ni nj hi hj hsid
      · by_cases hjeq : j = D.nodes.length
        · subst hjeq; rw [getElem?_append_singleton_eq] at hj; cases hj
          exact hcong i ni hi hsid
        · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at hj; cases hj
    · by_cases hieq : i = D.nodes.length
      · subst hieq; rw [getElem?_append_singleton_eq] at hi; cases hi
        by_cases hjlt : j < D.nodes.length
        · rw [getElem?_append_lt D.nodes _ hjlt] at hj
          exact (hcong j nj hj hsid.symm).symm
        · by_cases hjeq : j = D.nodes.length
          · subst hjeq; rw [getElem?_append_singleton_eq] at hj; cases hj; rfl
          · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at hj; cases hj
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at hi; cases hi
  osc_slope_slp := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.osc_slope_slp i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hosc
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  slp_le_pieces := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.slp_le_pieces i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hslp
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  slp_le_bb_lad := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.slp_le_bb_lad i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hbb
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h

theorem SemanticRopeDAG.appendLeaf_size (D : SemanticRopeDAG) (m : SemMeta)
    (hp hosc hslp hbb hcong) :
    (D.appendLeaf m hp hosc hslp hbb hcong).size = D.size + 1 := by
  simp [SemanticRopeDAG.appendLeaf, SemanticRopeDAG.size]

def SemanticRopeDAG.appendCat (D : SemanticRopeDAG) (l r : Nat) (m : SemMeta)
    (hl : l < D.size) (hr : r < D.size)
    (hp : 1 ≤ m.pieces)
    (hrcm : m.pieces + 1 ≤ D.pieceCount l + D.pieceCount r)
    (hosc : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2))
    (hslp : m.pSlp ≤ m.pieces)
    (hbb : m.pSlp ≤ 2 * m.cBBLad + 1)
    (hcong : ∀ (j : Nat) (nj : SemNode), D.nodes[j]? = some nj → nj.info.semId = m.semId → nj.info = m) :
    SemanticRopeDAG where
  nodes := D.nodes ++ [SemNode.cat l r m]
  well_formed := by
    intro i l' r' m' h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.well_formed i l' r' m' h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact ⟨hl, hr⟩
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  pos_pieces := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.pos_pieces i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hp
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  rcm_zero := by
    intro i l' r' m' h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h
      have hwf := D.well_formed i l' r' m' h
      rw [getElem?_append_lt D.nodes _ (by omega), getElem?_append_lt D.nodes _ (by omega)]
      exact D.rcm_zero i l' r' m' h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h
        rw [getElem?_append_lt D.nodes _ hl, getElem?_append_lt D.nodes _ hr]
        unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf at hrcm
        cases hl' : D.nodes[l]? <;> cases hr' : D.nodes[r]? <;> simp_all
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  quot_congruent := by
    intro i j ni nj hi hj hsid
    by_cases hilt : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hilt] at hi
      by_cases hjlt : j < D.nodes.length
      · rw [getElem?_append_lt D.nodes _ hjlt] at hj
        exact D.quot_congruent i j ni nj hi hj hsid
      · by_cases hjeq : j = D.nodes.length
        · subst hjeq; rw [getElem?_append_singleton_eq] at hj; cases hj
          exact hcong i ni hi hsid
        · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at hj; cases hj
    · by_cases hieq : i = D.nodes.length
      · subst hieq; rw [getElem?_append_singleton_eq] at hi; cases hi
        by_cases hjlt : j < D.nodes.length
        · rw [getElem?_append_lt D.nodes _ hjlt] at hj
          exact (hcong j nj hj hsid.symm).symm
        · by_cases hjeq : j = D.nodes.length
          · subst hjeq; rw [getElem?_append_singleton_eq] at hj; cases hj; rfl
          · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at hj; cases hj
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at hi; cases hi
  osc_slope_slp := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.osc_slope_slp i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hosc
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  slp_le_pieces := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.slp_le_pieces i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hslp
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h
  slp_le_bb_lad := by
    intro i nd h
    by_cases hi : i < D.nodes.length
    · rw [getElem?_append_lt D.nodes _ hi] at h; exact D.slp_le_bb_lad i nd h
    · by_cases heq : i = D.nodes.length
      · subst heq; rw [getElem?_append_singleton_eq] at h; cases h; exact hbb
      · rw [getElem?_append_singleton_gt D.nodes _ (by omega)] at h; cases h

theorem SemanticRopeDAG.appendCat_size (D : SemanticRopeDAG) (l r : Nat) (m : SemMeta)
    (hl hr hp hrcm hosc hslp hbb hcong) :
    (D.appendCat l r m hl hr hp hrcm hosc hslp hbb hcong).size = D.size + 1 := by
  simp [SemanticRopeDAG.appendCat, SemanticRopeDAG.size]

-- Closed UTLC AST & Polarized 10-Tag / 25-Rule S8S10 Net
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.size : UTLC → Nat
  | .var _ => 1
  | .lam b => 1 + b.size
  | .app f a => 1 + f.size + a.size

def UTLC.IsClosedAt (depth : Nat) : UTLC → Prop
  | .var k => k < depth
  | .lam b => b.IsClosedAt (depth + 1)
  | .app f a => f.IsClosedAt depth ∧ a.IsClosedAt depth

def UTLC.IsClosed (t : UTLC) : Prop := t.IsClosedAt 0

structure ClosedTerm where
  term   : UTLC
  closed : term.IsClosed

/-- Canonical witness term `I I = (λx. x)(λy. y)` (size `5`). -/
def ii : ClosedTerm :=
  ⟨.app (.lam (.var 0)) (.lam (.var 0)), by simp [UTLC.IsClosed, UTLC.IsClosedAt]⟩

/-- Canonical duplication test term `(λx. x x)(λy. y)` (size `7`). -/
def dupIdTerm : ClosedTerm :=
  ⟨.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0)), by simp [UTLC.IsClosed, UTLC.IsClosedAt]⟩

inductive Pol where
  | pos
  | neg
  deriving DecidableEq, Repr

inductive Chirality where
  | left
  | right
  | neutral
  deriving DecidableEq, Repr

inductive PosTag where
  | lam | lapp | nfrcPos | eraPos | dupPos
  deriving DecidableEq, Repr

inductive NegTag where
  | app | frc | nfrcNeg | eraNeg | dupNeg
  deriving DecidableEq, Repr

inductive NodeTag where
  | posTag (t : PosTag)
  | negTag (t : NegTag)
  deriving DecidableEq, Repr

abbrev PortId := Nat × Nat

structure S8S10Node where
  id       : Nat
  tag      : NodeTag
  boxLvl   : Nat
  dupSlot  : Nat
  isClosed : Bool
  deriving DecidableEq, Repr

structure Wire where
  srcPort   : PortId
  dstPort   : PortId
  srcPol    : Pol
  dstPol    : Pol
  chirality : Chirality
  srcBox    : Nat
  dstBox    : Nat
  ropeId    : Nat
  deriving DecidableEq, Repr

def Wire.isPolarized (w : Wire) : Bool :=
  (w.srcPol == .pos) && (w.dstPol == .neg)

structure S8S10Net where
  nodes        : List S8S10Node
  wires        : List Wire
  dag          : SemanticRopeDAG
  nextNodeId   : Nat
  wires_in_dag : ∀ w ∈ wires, w.ropeId < dag.size
  wires_pol    : ∀ w ∈ wires, w.isPolarized = true

def maxOverWires (f : Wire → Nat) (ws : List Wire) : Nat :=
  ws.foldl (fun acc w => max acc (f w)) 0

theorem maxOverWires_le (f : Wire → Nat) (ws : List Wire) (M : Nat)
    (hall : ∀ w ∈ ws, f w ≤ M) : maxOverWires f ws ≤ M := by
  have hgen : ∀ (init : Nat), init ≤ M →
      ws.foldl (fun acc w => max acc (f w)) init ≤ M := by
    induction ws with
    | nil => intro init hi; exact hi
    | cons w rest ih =>
      intro init hi
      apply ih (fun x hx => hall x (List.Mem.tail w hx))
      exact Nat.max_le.mpr ⟨hi, hall w (List.Mem.head rest)⟩
  exact hgen 0 (Nat.zero_le M)

theorem le_maxOverWires_of_mem (f : Wire → Nat) (ws : List Wire) {w : Wire} (hw : w ∈ ws) :
    f w ≤ maxOverWires f ws := by
  have hgen : ∀ (xs : List Wire) (init : Nat), (f w ≤ init ∨ w ∈ xs) →
      f w ≤ xs.foldl (fun acc x => max acc (f x)) init := by
    intro xs
    induction xs with
    | nil =>
      intro init h
      rcases h with hle | hm
      · exact hle
      · cases hm
    | cons x rest ih =>
      intro init h
      apply ih
      rcases h with hle | hm
      · left; exact Nat.le_trans hle (Nat.le_max_left _ _)
      · cases hm with
        | head => left; exact Nat.le_max_right _ _
        | tail _ hrest => right; exact hrest
  exact hgen ws 0 (Or.inr hw)

def S8S10Net.maxOsc (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.oscOf w.ropeId) N.wires
def S8S10Net.maxSlopeLog (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.maxSlopeLogOf w.ropeId) N.wires
def S8S10Net.maxPSlp (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.pSlpOf w.ropeId) N.wires
def S8S10Net.maxCBBLad (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.cBBLadOf w.ropeId) N.wires
def S8S10Net.maxPieces (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.pieceCount w.ropeId) N.wires

inductive Rule25 where
  | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
  | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
  | lam_app | dupPos_dupNeg | dupPos_app | lam_dupNeg | lapp_dupNeg
  deriving DecidableEq, Repr

inductive RuleClass where
  | era
  | demand
  | splice
  deriving DecidableEq, Repr

def ruleOfPair : PosTag → NegTag → Rule25
  | .eraPos,  .app     => .eraPos_app
  | .eraPos,  .frc     => .eraPos_frc
  | .eraPos,  .nfrcNeg => .eraPos_nfrcNeg
  | .eraPos,  .eraNeg  => .eraPos_eraNeg
  | .eraPos,  .dupNeg  => .eraPos_dupNeg
  | .lam,     .eraNeg  => .lam_eraNeg
  | .lapp,    .eraNeg  => .lapp_eraNeg
  | .nfrcPos, .eraNeg  => .nfrcPos_eraNeg
  | .dupPos,  .eraNeg  => .dupPos_eraNeg
  | .lapp,    .app     => .lapp_app
  | .lapp,    .frc     => .lapp_frc
  | .lapp,    .nfrcNeg => .lapp_nfrcNeg
  | .lam,     .frc     => .lam_frc
  | .nfrcPos, .nfrcNeg => .nfrcPos_nfrcNeg
  | .lam,     .nfrcNeg => .lam_nfrcNeg
  | .nfrcPos, .app     => .nfrcPos_app
  | .nfrcPos, .frc     => .nfrcPos_frc
  | .nfrcPos, .dupNeg  => .nfrcPos_dupNeg
  | .dupPos,  .frc     => .dupPos_frc
  | .dupPos,  .nfrcNeg => .dupPos_nfrcNeg
  | .lam,     .app     => .lam_app
  | .dupPos,  .dupNeg  => .dupPos_dupNeg
  | .dupPos,  .app     => .dupPos_app
  | .lam,     .dupNeg  => .lam_dupNeg
  | .lapp,    .dupNeg  => .lapp_dupNeg

def pairOfRule : Rule25 → PosTag × NegTag
  | .eraPos_app      => (.eraPos,  .app)
  | .eraPos_frc      => (.eraPos,  .frc)
  | .eraPos_nfrcNeg  => (.eraPos,  .nfrcNeg)
  | .eraPos_eraNeg   => (.eraPos,  .eraNeg)
  | .eraPos_dupNeg   => (.eraPos,  .dupNeg)
  | .lam_eraNeg      => (.lam,     .eraNeg)
  | .lapp_eraNeg     => (.lapp,    .eraNeg)
  | .nfrcPos_eraNeg  => (.nfrcPos, .eraNeg)
  | .dupPos_eraNeg   => (.dupPos,  .eraNeg)
  | .lapp_app        => (.lapp,    .app)
  | .lapp_frc        => (.lapp,    .frc)
  | .lapp_nfrcNeg    => (.lapp,    .nfrcNeg)
  | .lam_frc         => (.lam,     .frc)
  | .nfrcPos_nfrcNeg => (.nfrcPos, .nfrcNeg)
  | .lam_nfrcNeg     => (.lam,     .nfrcNeg)
  | .nfrcPos_app     => (.nfrcPos, .app)
  | .nfrcPos_frc     => (.nfrcPos, .frc)
  | .nfrcPos_dupNeg  => (.nfrcPos, .dupNeg)
  | .dupPos_frc      => (.dupPos,  .frc)
  | .dupPos_nfrcNeg  => (.dupPos,  .nfrcNeg)
  | .lam_app         => (.lam,     .app)
  | .dupPos_dupNeg   => (.dupPos,  .dupNeg)
  | .dupPos_app      => (.dupPos,  .app)
  | .lam_dupNeg      => (.lam,     .dupNeg)
  | .lapp_dupNeg     => (.lapp,    .dupNeg)

def ruleClass : Rule25 → RuleClass
  | .eraPos_app | .eraPos_frc | .eraPos_nfrcNeg | .eraPos_eraNeg | .eraPos_dupNeg
  | .lam_eraNeg | .lapp_eraNeg | .nfrcPos_eraNeg | .dupPos_eraNeg => .era
  | .lapp_app | .lapp_frc | .lapp_nfrcNeg | .lam_frc | .nfrcPos_nfrcNeg
  | .lam_nfrcNeg | .nfrcPos_app | .nfrcPos_frc | .nfrcPos_dupNeg
  | .dupPos_frc | .dupPos_nfrcNeg => .demand
  | .lam_app | .dupPos_dupNeg | .dupPos_app | .lam_dupNeg | .lapp_dupNeg => .splice

/-- Operational `WordDAG` allocation budget per rule (all `≤ 8`). -/
def maxDagAlloc : Rule25 → Nat
  | .eraPos_app      => 0
  | .eraPos_frc      => 0
  | .eraPos_nfrcNeg  => 0
  | .eraPos_eraNeg   => 0
  | .eraPos_dupNeg   => 0
  | .lam_eraNeg      => 0
  | .lapp_eraNeg     => 0
  | .nfrcPos_eraNeg  => 0
  | .dupPos_eraNeg   => 0
  | .lapp_app        => 0
  | .lapp_frc        => 0
  | .lapp_nfrcNeg    => 0
  | .lam_frc         => 1
  | .nfrcPos_nfrcNeg => 2
  | .lam_nfrcNeg     => 1
  | .nfrcPos_app     => 1
  | .nfrcPos_frc     => 1
  | .nfrcPos_dupNeg  => 1
  | .dupPos_frc      => 1
  | .dupPos_nfrcNeg  => 1
  | .lam_app         => 7
  | .dupPos_dupNeg   => 5
  | .dupPos_app      => 3
  | .lam_dupNeg      => 6
  | .lapp_dupNeg     => 6

def allRules25 : List Rule25 :=
  [ .eraPos_app, .eraPos_frc, .eraPos_nfrcNeg, .eraPos_eraNeg, .eraPos_dupNeg,
    .lam_eraNeg, .lapp_eraNeg, .nfrcPos_eraNeg, .dupPos_eraNeg,
    .lapp_app, .lapp_frc, .lapp_nfrcNeg, .lam_frc, .nfrcPos_nfrcNeg,
    .lam_nfrcNeg, .nfrcPos_app, .nfrcPos_frc, .nfrcPos_dupNeg, .dupPos_frc, .dupPos_nfrcNeg,
    .lam_app, .dupPos_dupNeg, .dupPos_app, .lam_dupNeg, .lapp_dupNeg ]

theorem theorem_25rule_partition_audit :
    (∀ p q, pairOfRule (ruleOfPair p q) = (p, q)) ∧
    (∀ r, ruleOfPair (pairOfRule r).1 (pairOfRule r).2 = r) ∧
    (∀ r, r ∈ allRules25) ∧
    (allRules25.length = 25) ∧
    ((allRules25.filter (fun r => ruleClass r == .era)).length = 9) ∧
    ((allRules25.filter (fun r => ruleClass r == .demand)).length = 11) ∧
    ((allRules25.filter (fun r => ruleClass r == .splice)).length = 5) ∧
    (∀ r, maxDagAlloc r ≤ 8) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · intro p q; cases p <;> cases q <;> rfl
  · intro r; cases r <;> rfl
  · intro r; cases r <;> decide
  · intro r; cases r <;> decide

inductive DAGExtension : Nat → SemanticRopeDAG → SemanticRopeDAG → Prop where
  | nil (D : SemanticRopeDAG) : DAGExtension 0 D D
  | consLeaf {k : Nat} {D1 D2 : SemanticRopeDAG} (m : SemMeta)
      (hp : 1 ≤ m.pieces)
      (hosc : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2))
      (hslp : m.pSlp ≤ m.pieces)
      (hbb : m.pSlp ≤ 2 * m.cBBLad + 1)
      (hcong : ∀ (j : Nat) (nj : SemNode), D1.nodes[j]? = some nj → nj.info.semId = m.semId → nj.info = m)
      (hrest : DAGExtension k (D1.appendLeaf m hp hosc hslp hbb hcong) D2) :
      DAGExtension (k + 1) D1 D2
  | consCat {k : Nat} {D1 D2 : SemanticRopeDAG} (l r : Nat) (m : SemMeta)
      (hl : l < D1.size) (hr : r < D1.size)
      (hp : 1 ≤ m.pieces)
      (hrcm : m.pieces + 1 ≤ D1.pieceCount l + D1.pieceCount r)
      (hosc : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2))
      (hslp : m.pSlp ≤ m.pieces)
      (hbb : m.pSlp ≤ 2 * m.cBBLad + 1)
      (hcong : ∀ (j : Nat) (nj : SemNode), D1.nodes[j]? = some nj → nj.info.semId = m.semId → nj.info = m)
      (hrest : DAGExtension k (D1.appendCat l r m hl hr hp hrcm hosc hslp hbb hcong) D2) :
      DAGExtension (k + 1) D1 D2

theorem dagExtension_size {k : Nat} {D1 D2 : SemanticRopeDAG}
    (hext : DAGExtension k D1 D2) : D2.size = D1.size + k := by
  induction hext with
  | nil _ => simp
  | consLeaf _ _ _ _ _ _ _ ih => rw [ih, SemanticRopeDAG.appendLeaf_size]; omega
  | consCat _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [ih, SemanticRopeDAG.appendCat_size]; omega

theorem dagExtension_trans {k1 k2 : Nat} {D1 D2 D3 : SemanticRopeDAG}
    (h1 : DAGExtension k1 D1 D2) (h2 : DAGExtension k2 D2 D3) :
    DAGExtension (k1 + k2) D1 D3 := by
  induction h1 with
  | nil _ => simpa using h2
  | consLeaf m hp hosc hslp hbb hcong _ ih =>
    have hstep := DAGExtension.consLeaf m hp hosc hslp hbb hcong (ih h2)
    have heq : (k1_1 : Nat) → k1_1 + 1 + k2 = k1_1 + k2 + 1 := fun _ => by omega
    simpa [Nat.succ_add] using hstep
  | consCat l r m hl hr hp hrcm hosc hslp hbb hcong _ ih =>
    have hstep := DAGExtension.consCat l r m hl hr hp hrcm hosc hslp hbb hcong (ih h2)
    simpa [Nat.succ_add] using hstep

/-- Leaf piece bound `LeafPieceBound D B0`: every leaf node in `D` has `pieces ≤ B0`. -/
def LeafPieceBound (D : SemanticRopeDAG) (B0 : Nat) : Prop :=
  1 ≤ B0 ∧
  ∀ (i : Nat) (m : SemMeta), D.nodes[i]? = some (.leaf m) → m.pieces ≤ B0

/-- Unified semantic RAM cost proxy for `u`-step execution (`43F` / `44F`). -/
def SemanticRAMCost (N : S8S10Net) (n u : Nat) : Nat :=
  (u + 1) * (N.maxPSlp + 1) * (n + u + 1)

/-- Allocation abstraction of a single 25-rule S8S10 step (matching `43F` PR #2). -/
inductive S8S10Step (r : Rule25) (N N' : S8S10Net) : Prop where
  | mk (posNode negNode : S8S10Node) (activeWire : Wire)
       (pos_mem : posNode ∈ N.nodes)
       (neg_mem : negNode ∈ N.nodes)
       (wire_mem : activeWire ∈ N.wires)
       (pos_tag : posNode.tag = .posTag (pairOfRule r).1)
       (neg_tag : negNode.tag = .negTag (pairOfRule r).2)
       (allocCount : Nat)
       (alloc_bound : allocCount ≤ maxDagAlloc r)
       (dag_ext : DAGExtension allocCount N.dag N'.dag) :
       S8S10Step r N N'

/-- Step-count indexed multi-step allocation trace. -/
inductive S8S10Trace : Nat → S8S10Net → S8S10Net → Prop where
  | refl (N : S8S10Net) : S8S10Trace 0 N N
  | step {u : Nat} {N1 N2 N3 : S8S10Net} (r : Rule25)
      (hst : S8S10Step r N1 N2) (hrest : S8S10Trace u N2 N3) :
      S8S10Trace (u + 1) N1 N3

theorem s8s10Step_dag_growth {r : Rule25} {N N' : S8S10Net} (hst : S8S10Step r N N') :
    N'.dag.size ≤ N.dag.size + 8 := by
  rcases hst with ⟨_, _, _, _, _, _, _, _, allocCount, alloc_bound, dag_ext⟩
  have hsz := dagExtension_size dag_ext
  have hle8 := theorem_25rule_partition_audit.2.2.2.2.2.2.2 r
  omega

theorem s8s10Trace_dag_growth {u : Nat} {N0 N : S8S10Net} (htr : S8S10Trace u N0 N) :
    N.dag.size ≤ N0.dag.size + 8 * u := by
  induction htr with
  | refl _ => omega
  | step _ hst _ ih =>
    have h1 := s8s10Step_dag_growth hst
    omega

/-! ### Explicit `44F` Audit Regression (`Raw44FRegression`)

In `44F` (`ClosedUTLCProvenanceBridge.lean`), `S8S10Step` split into `nonSplice` (using
`LeafOnlyDAGExtension`) and `splice` (using `DAGExtension`), and `translate44F` initialized
all nodes to `initLeafMeta`. However, **BOTH** `LeafOnlyDAGExtension.consLeaf` and
`DAGExtension.consLeaf` left leaf metadata `m : SemMeta` unconstrained beyond local
inequalities, and neither constructor constrained `N'.wires` against `N.wires`.

Below we faithfully reproduce `44F`'s exact `translate44F`, `Raw44FStep`, and `Raw44FTrace`,
and machine-check four explicit regression theorems:
1. `Raw44FRegression.unbounded`: in 1 `lam_app` (`beta`) step on `ii = (λx. x)(λx. x)`,
   `Raw44FTrace` reaches arbitrary `N.maxPSlp = k + 1` while keeping
   `conjShCount = 0`, `sqFFCount = 0`, `maxDiamondDepth = 0`.
2. `Raw44FRegression.raw44F_refutes_detQuasiPolyRAM`: on raw `44F` traces,
   `FullUTLC_DetQuasiPolyRAM` (and hence `FullUTLC_DetPolyRAM`) is **FALSE**.
3. `Raw44FRegression.raw44F_refutes_leafPieceBound`: on raw `44F` traces,
   `LeafPieceBound N.dag B0` is **UNSATISFIABLE** for every fixed `B0 : Nat`
   (showing why `44F`'s raw trace hypotheses needed `ProjectedMachine` separation!).
-/

namespace Raw44FRegression

def initLeafMeta44F : SemMeta := ⟨0, 1, abZero, 0, 0, 1, 0⟩

def AllInitLeaves44F (D : SemanticRopeDAG) : Prop :=
  ∀ (i : Nat) (nd : SemNode), D.nodes[i]? = some nd → nd = SemNode.leaf initLeafMeta44F

structure CompileState44F where
  net         : S8S10Net
  init_leaves : AllInitLeaves44F net.dag

def CompileState44F.addLeafWire (st : CompileState44F) (nd : Option S8S10Node)
    (src dst : PortId) (ch : Chirality) (d1 d2 : Nat) : CompileState44F :=
  let ropeId := st.net.dag.size
  let hcong : ∀ (j : Nat) (nj : SemNode), st.net.dag.nodes[j]? = some nj →
      nj.info.semId = initLeafMeta44F.semId → nj.info = initLeafMeta44F := by
    intro j nj hj _
    rw [st.init_leaves j nj hj]; rfl
  let dag' := st.net.dag.appendLeaf initLeafMeta44F (by decide) (by decide) (by decide) (by decide) hcong
  let w : Wire := ⟨src, dst, .pos, .neg, ch, d1, d2, ropeId⟩
  let nodes' := match nd with | some x => x :: st.net.nodes | none => st.net.nodes
  let nextId' := match nd with | some _ => st.net.nextNodeId + 1 | none => st.net.nextNodeId
  { net := {
      nodes := nodes'
      wires := w :: st.net.wires
      dag := dag'
      nextNodeId := nextId'
      wires_in_dag := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · change ropeId < (st.net.dag.appendLeaf ..).size
          rw [SemanticRopeDAG.appendLeaf_size]; omega
        · have hlt := st.net.wires_in_dag x hmem
          change x.ropeId < (st.net.dag.appendLeaf ..).size
          rw [SemanticRopeDAG.appendLeaf_size]; omega
      wires_pol := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · rfl
        · exact st.net.wires_pol x hmem
    }
    init_leaves := by
      intro i nd' hget
      by_cases hi : i < st.net.dag.nodes.length
      · change (st.net.dag.nodes ++ [SemNode.leaf initLeafMeta44F])[i]? = some nd' at hget
        rw [getElem?_append_lt st.net.dag.nodes _ hi] at hget
        exact st.init_leaves i nd' hget
      · by_cases heq : i = st.net.dag.nodes.length
        · subst heq
          change (st.net.dag.nodes ++ [SemNode.leaf initLeafMeta44F])[st.net.dag.nodes.length]? = some nd' at hget
          rw [getElem?_append_singleton_eq] at hget
          cases hget; rfl
        · change (st.net.dag.nodes ++ [SemNode.leaf initLeafMeta44F])[i]? = some nd' at hget
          rw [getElem?_append_singleton_gt st.net.dag.nodes _ (by omega)] at hget
          cases hget }

def compileUTLC44F (t : UTLC) (d : Nat) (st : CompileState44F) : CompileState44F :=
  match t with
  | .var k =>
    st.addLeafWire none (st.net.nextNodeId, d) (0, d - k) .neutral d (d - k)
  | .lam b =>
    let nid := st.net.nextNodeId
    let lamNode : S8S10Node := ⟨nid, .posTag .lam, d, 0, false⟩
    let st1 := st.addLeafWire (some lamNode) (nid, 0) (nid, 1) .left d d
    compileUTLC44F b (d + 1) st1
  | .app f a =>
    let nid := st.net.nextNodeId
    let appNode : S8S10Node := ⟨nid, .negTag .app, d, 0, false⟩
    let st1 := st.addLeafWire (some appNode) (nid, 0) (nid, 2) .right d d
    let st2 := compileUTLC44F f d st1
    compileUTLC44F a d st2

def initCompileState44F : CompileState44F :=
  let st0 : CompileState44F :=
    { net := { nodes := [], wires := [], dag := SemanticRopeDAG.empty, nextNodeId := 1,
               wires_in_dag := fun _ h => by cases h
               wires_pol := fun _ h => by cases h }
      init_leaves := fun _ _ h => by simp [SemanticRopeDAG.empty] at h }
  st0.addLeafWire none (0, 0) (0, 0) .neutral 0 0

def translate44F (ct : ClosedTerm) : S8S10Net :=
  (compileUTLC44F ct.term 0 initCompileState44F).net

inductive LeafOnlyDAGExtension44F : Nat → SemanticRopeDAG → SemanticRopeDAG → Prop where
  | nil (D : SemanticRopeDAG) : LeafOnlyDAGExtension44F 0 D D
  | consLeaf {k : Nat} {D1 D2 : SemanticRopeDAG} (m : SemMeta)
      (hp : 1 ≤ m.pieces)
      (hosc : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2))
      (hslp : m.pSlp ≤ m.pieces)
      (hbb : m.pSlp ≤ 2 * m.cBBLad + 1)
      (hcong : ∀ (j : Nat) (nj : SemNode), D1.nodes[j]? = some nj → nj.info.semId = m.semId → nj.info = m)
      (hrest : LeafOnlyDAGExtension44F k (D1.appendLeaf m hp hosc hslp hbb hcong) D2) :
      LeafOnlyDAGExtension44F (k + 1) D1 D2

/-- Faithful reproduction of `44F`'s `S8S10Step` (separating `nonSplice` and `splice`,
    yet permitting arbitrary leaf metadata via `consLeaf`). -/
inductive Raw44FStep (r : Rule25) (N N' : S8S10Net) : Prop where
  | nonSplice (posNode negNode : S8S10Node) (activeWire : Wire)
      (hclass : ruleClass r ≠ .splice)
      (pos_mem : posNode ∈ N.nodes)
      (neg_mem : negNode ∈ N.nodes)
      (wire_mem : activeWire ∈ N.wires)
      (pos_tag : posNode.tag = .posTag (pairOfRule r).1)
      (neg_tag : negNode.tag = .negTag (pairOfRule r).2)
      (allocCount : Nat)
      (alloc_bound : allocCount ≤ maxDagAlloc r)
      (dag_ext : LeafOnlyDAGExtension44F allocCount N.dag N'.dag) :
      Raw44FStep r N N'
  | splice (posNode negNode : S8S10Node) (activeWire : Wire)
      (hclass : ruleClass r = .splice)
      (pos_mem : posNode ∈ N.nodes)
      (neg_mem : negNode ∈ N.nodes)
      (wire_mem : activeWire ∈ N.wires)
      (pos_tag : posNode.tag = .posTag (pairOfRule r).1)
      (neg_tag : negNode.tag = .negTag (pairOfRule r).2)
      (allocCount : Nat)
      (alloc_bound : allocCount ≤ maxDagAlloc r)
      (dag_ext : DAGExtension allocCount N.dag N'.dag) :
      Raw44FStep r N N'

inductive Raw44FTrace : Nat → S8S10Net → S8S10Net → Prop where
  | refl (N : S8S10Net) : Raw44FTrace 0 N N
  | step {u : Nat} {N1 N2 N3 : S8S10Net} (r : Rule25)
      (hst : Raw44FStep r N1 N2) (hrest : Raw44FTrace u N2 N3) :
      Raw44FTrace (u + 1) N1 N3

/-- **Audit Regression Theorem 1 (`Raw44FRegression.unbounded`)**:
    `44F`'s `S8S10Step` inherited pre-PR#2 `43F`'s exact free-metadata loophole:
    on `ii = (λx. x)(λx. x)` in `1` `lam_app` step, it reaches arbitrary
    `N.maxPSlp = k + 1` (and a leaf with `pieces = k + 1`) while keeping
    `conjShCount = 0`, `sqFFCount = 0`, and `maxDiamondDepth = 0`! -/
theorem unbounded (k : Nat) :
    ∃ N : S8S10Net,
      Raw44FTrace 1 (translate44F ii) N ∧
      N.maxPSlp = k + 1 ∧
      (∃ (i : Nat) (m : SemMeta), N.dag.nodes[i]? = some (.leaf m) ∧ m.pieces = k + 1) ∧
      N.dag.conjShCount = 0 ∧
      N.dag.sqFFCount = 0 ∧
      N.dag.maxDiamondDepth = 0 := by
  let st := compileUTLC44F ii.term 0 initCompileState44F
  let D := st.net.dag
  let m : SemMeta := ⟨1, k + 1, abZero, k, 0, k + 1, k⟩
  have hp : 1 ≤ m.pieces := Nat.succ_pos k
  have ho : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2) := by dsimp [m]; omega
  have hs : m.pSlp ≤ m.pieces := Nat.le_refl _
  have hb : m.pSlp ≤ 2 * m.cBBLad + 1 := by dsimp [m]; omega
  have hc : ∀ (j : Nat) (nj : SemNode), D.nodes[j]? = some nj →
      nj.info.semId = m.semId → nj.info = m := by
    intro j nj hj he
    have hnd := st.init_leaves j nj hj
    rw [hnd] at he
    exact absurd he (by change ¬ (0 : Nat) = 1; decide)
  let D' := D.appendLeaf m hp ho hs hb hc
  let w : Wire := ⟨(0, 0), (0, 0), .pos, .neg, .neutral, 0, 0, D.size⟩
  let N : S8S10Net :=
    { nodes := []
      wires := [w]
      dag := D'
      nextNodeId := 1
      wires_in_dag := by
        intro z hz
        have : z = w := List.mem_singleton.mp hz
        subst z
        change D.size < (D.appendLeaf m hp ho hs hb hc).size
        rw [SemanticRopeDAG.appendLeaf_size]
        exact Nat.lt_succ_self _
      wires_pol := by
        intro z hz
        have : z = w := List.mem_singleton.mp hz
        subst z; rfl }
  have ext : DAGExtension 1 D D' := .consLeaf m hp ho hs hb hc (.nil _)
  have hstep : Raw44FStep .lam_app (translate44F ii) N :=
    .splice ⟨2, .posTag .lam, 0, 0, false⟩ ⟨1, .negTag .app, 0, 0, false⟩
      ⟨(1, 0), (1, 2), .pos, .neg, .right, 0, 0, 1⟩
      rfl (by decide) (by decide) (by decide) rfl rfl 1 (by decide) ext
  have hget : D'.nodes[D.size]? = some (.leaf m) :=
    getElem?_append_singleton_eq D.nodes (.leaf m)
  have hpslp : N.maxPSlp = k + 1 := by
    change max 0 (D'.pSlpOf D.size) = k + 1
    simp [SemanticRopeDAG.pSlpOf, SemanticRopeDAG.infoOf, hget, SemNode.info, m]
  have hall_leaf : ∀ i, i < D'.size → ∃ m', D'.nodes[i]? = some (.leaf m') := by
    intro i hi
    have hsz : D'.size = D.size + 1 := D.appendLeaf_size m hp ho hs hb hc
    by_cases hilt : i < D.size
    · have hnd : D.nodes[i]? = some (D.nodes[i]) := List.getElem?_eq_getElem hilt
      have hli := st.init_leaves i (D.nodes[i]) hnd
      refine ⟨initLeafMeta44F, ?_⟩
      change (D.nodes ++ [SemNode.leaf m])[i]? = some _
      rw [getElem?_append_lt D.nodes _ hilt, hnd, hli]
    · have hieq : i = D.size := by omega
      subst hieq
      exact ⟨m, hget⟩
  have hconj0 : D'.conjShCount = 0 := by
    unfold SemanticRopeDAG.conjShCount
    apply countBelow_eq_zero_iff.mpr
    intro i hi
    rcases hall_leaf i hi with ⟨m', hm'⟩
    unfold SemanticRopeDAG.isConjSh; rw [hm']
  have hsq0 : D'.sqFFCount = 0 := by
    unfold SemanticRopeDAG.sqFFCount
    apply countBelow_eq_zero_iff.mpr
    intro i hi
    rcases hall_leaf i hi with ⟨m', hm'⟩
    unfold SemanticRopeDAG.isDirectSqFF; rw [hm']
  have hdd0 : D'.maxDiamondDepth = 0 := by
    unfold SemanticRopeDAG.maxDiamondDepth
    apply maxBelow_eq_zero_of_all_zero
    intro i hi
    rcases hall_leaf i hi with ⟨m', hm'⟩
    rw [SemanticRopeDAG.diamondDepth.eq_def]
    split
    · rename_i l r m'' hc'; rw [hm'] at hc'; cases hc'
    · rfl
  exact ⟨N, .step _ hstep (.refl _), hpslp, ⟨D.size, m, hget, rfl⟩, hconj0, hsq0, hdd0⟩

/-- **Audit Regression Theorem 2 (`raw44F_refutes_detQuasiPolyRAM`)**:
    Because `Raw44FTrace` allows unbounded 1-step `maxPSlp = k + 1` on `ii`,
    `FullUTLC_DetQuasiPolyRAM` is **FALSE** on raw `44F` traces! -/
theorem raw44F_refutes_detQuasiPolyRAM :
    ¬ (∃ c b : Nat,
        ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
          Raw44FTrace u (translate44F ct) N →
          SemanticRAMCost N ct.term.size u ≤
            (ct.term.size + u + 2) ^ (c * log2Nat (ct.term.size + u + 2) + b)) := by
  rintro ⟨c, b, hqp⟩
  let bound := (ii.term.size + 1 + 2) ^ (c * log2Nat (ii.term.size + 1 + 2) + b)
  rcases unbounded bound with ⟨N, htr, hpslp, _, _, _, _⟩
  have hle := hqp ii 1 N htr
  have hcost : N.maxPSlp ≤ SemanticRAMCost N ii.term.size 1 := by
    unfold SemanticRAMCost
    have hsz : ii.term.size = 5 := rfl
    rw [hsz]; omega
  omega

/-- **Audit Regression Theorem 3 (`raw44F_refutes_leafPieceBound`)**:
    For EVERY fixed `B0 : Nat`, `LeafPieceBound N.dag B0` fails on raw `44F` traces!
    Thus `44F`'s raw trace hypotheses (`BoundedLogDiamondDepth`, `BoundedConjShDepth`)
    were vacuously unsatisfiable until restricted to a fixed `ProjectedMachine`. -/
theorem raw44F_refutes_leafPieceBound (B0 : Nat) :
    ¬ (∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
        Raw44FTrace u (translate44F ct) N → LeafPieceBound N.dag B0) := by
  intro hall
  rcases unbounded B0 with ⟨N, htr, _, ⟨i, m, hget, hp⟩, _, _, _⟩
  have hlb := (hall ii 1 N htr).2 i m hget
  omega

end Raw44FRegression

/-! ============================================================================
    PART 2: REAL, EXECUTABLE, DETERMINISTIC Beta-Free (`[w]X`) 25-Rule
            Operational S8S10 Reducer (`ConcreteS8S10Reducer`, `[机证]`)
    ============================================================================ -/

/-! ### 2A. Exact Canonical Positive Dyadic Rationals (`DyadPos`) &
            Thompson-`F` Piecewise-Affine Homeomorphisms (`PAHomeo`) -/

/-- Canonical positive dyadic rational `(2 * oddHalf + 1) * 2^exp > 0`.
    Every positive dyadic rational has a unique representation `(oddHalf, exp)`. -/
structure DyadPos where
  oddHalf : Nat
  exp     : Int
  deriving DecidableEq, Repr

def DyadPos.one : DyadPos := ⟨0, 0⟩
def DyadPos.two : DyadPos := ⟨0, 1⟩
def DyadPos.mant (d : DyadPos) : Nat := 2 * d.oddHalf + 1
def DyadPos.scale (d : DyadPos) (s : Int) : DyadPos := ⟨d.oddHalf, d.exp + s⟩

def stripTwosAux : Nat → Nat → Int → DyadPos
  | 0, _, e => ⟨0, e⟩
  | fuel + 1, m, e =>
    if m = 0 then ⟨0, e⟩
    else if m % 2 = 0 then stripTwosAux fuel (m / 2) (e + 1)
    else ⟨m / 2, e⟩

def stripTwos (m : Nat) (e : Int) : DyadPos :=
  stripTwosAux m m e

def DyadPos.cmp (a b : DyadPos) : Ordering :=
  if a.exp ≥ b.exp then
    compare (a.mant * 2 ^ (a.exp - b.exp).toNat) b.mant
  else
    compare a.mant (b.mant * 2 ^ (b.exp - a.exp).toNat)

def DyadPos.add (a b : DyadPos) : DyadPos :=
  if a.exp ≥ b.exp then
    stripTwos (a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant) b.exp
  else
    stripTwos (a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp

def DyadPos.sub (a b : DyadPos) : DyadPos :=
  if a.exp ≥ b.exp then
    stripTwos (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp
  else
    stripTwos (a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp

def encodeDyadPos (d : DyadPos) : Nat :=
  pairNat d.oddHalf (encodeInt d.exp)

theorem encodeDyadPos_inj {d1 d2 : DyadPos} (h : encodeDyadPos d1 = encodeDyadPos d2) :
    d1 = d2 := by
  rcases pairNat_inj h with ⟨h1, h2⟩
  have he := encodeInt_inj h2
  cases d1; cases d2; simp_all

/-- Signed dyadic rational `num * 2^exp` used to compute exact asymptotic shift `ab_inf`. -/
structure DyadInt where
  num : Int
  exp : Int
  deriving DecidableEq, Repr

def DyadInt.zero : DyadInt := ⟨0, 0⟩

def DyadInt.add (a b : DyadInt) : DyadInt :=
  if a.exp ≥ b.exp then
    ⟨a.num * (2 ^ (a.exp - b.exp).toNat : Nat) + b.num, b.exp⟩
  else
    ⟨a.num + b.num * (2 ^ (b.exp - a.exp).toNat : Nat), a.exp⟩

def DyadInt.ofDyadPos (d : DyadPos) : DyadInt :=
  ⟨(d.mant : Int), d.exp⟩

def DyadInt.neg (a : DyadInt) : DyadInt := ⟨-a.num, a.exp⟩

def DyadInt.toFloorInt (a : DyadInt) : Int :=
  if 0 ≤ a.exp then
    a.num * (2 ^ a.exp.toNat : Nat)
  else
    a.num / (2 ^ (-a.exp).toNat : Nat)

/-- A single bounded affine segment of a Thompson-`F` element on `[0, ∞)`:
    input width `dx > 0`, slope `2^logSlope`, output width `dx * 2^logSlope`. -/
structure Seg where
  dx       : DyadPos
  logSlope : Int
  deriving DecidableEq, Repr

def encodeSeg (s : Seg) : Nat :=
  pairNat (encodeDyadPos s.dx) (encodeInt s.logSlope)

theorem encodeSeg_inj {s1 s2 : Seg} (h : encodeSeg s1 = encodeSeg s2) : s1 = s2 := by
  rcases pairNat_inj h with ⟨h1, h2⟩
  have hd := encodeDyadPos_inj h1
  have hs := encodeInt_inj h2
  cases s1; cases s2; simp_all

/-- Adjacent elements of a slope list are pairwise distinct (`s_i ≠ s_{i+1}`). -/
def AdjacentDistinct : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ AdjacentDistinct (b :: rest)

/-- Full slope sequence of a piecewise-affine map including the final slope-`1` (`logSlope = 0`) ray. -/
def slopesOf (l : List Seg) : List Int :=
  l.map (·.logSlope) ++ [0]

/-- Canonical segment list: adjacent segments have distinct slopes and the final bounded segment
    (if any) has `logSlope ≠ 0`. Equivalently `AdjacentDistinct (slopesOf l)`. -/
def CanonicalSegs (l : List Seg) : Prop :=
  AdjacentDistinct (slopesOf l)

/-- Pass 1 of simplification: coalesce adjacent segments with equal `logSlope`. -/
def mergeAdjAux (cur : Seg) : List Seg → List Seg
  | [] => [cur]
  | y :: rest =>
    if cur.logSlope = y.logSlope then
      mergeAdjAux ⟨cur.dx.add y.dx, cur.logSlope⟩ rest
    else
      cur :: mergeAdjAux y rest

def mergeAdj : List Seg → List Seg
  | [] => []
  | x :: rest => mergeAdjAux x rest

theorem mergeAdjAux_length_le (cur : Seg) (rest : List Seg) :
    (mergeAdjAux cur rest).length ≤ rest.length + 1 := by
  induction rest generalizing cur with
  | nil => simp [mergeAdjAux]
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]
      have := ih ⟨cur.dx.add y.dx, cur.logSlope⟩
      simp only [List.length_cons]
      omega
    · rw [if_neg h]
      simp only [List.length_cons]
      have := ih y
      omega

theorem mergeAdj_length_le (l : List Seg) : (mergeAdj l).length ≤ l.length := by
  cases l with
  | nil => simp [mergeAdj]
  | cons x xs => simpa [mergeAdj] using mergeAdjAux_length_le x xs

theorem mergeAdjAux_head_slope (cur : Seg) (rest : List Seg) :
    ∃ y ys, mergeAdjAux cur rest = y :: ys ∧ y.logSlope = cur.logSlope := by
  induction rest generalizing cur with
  | nil => exact ⟨cur, [], rfl, rfl⟩
  | cons z zs ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = z.logSlope
    · rw [if_pos h]
      exact ih ⟨cur.dx.add z.dx, cur.logSlope⟩
    · rw [if_neg h]
      exact ⟨cur, mergeAdjAux z zs, rfl, rfl⟩

theorem mergeAdjAux_adjDistinct (cur : Seg) (rest : List Seg) :
    AdjacentDistinct ((mergeAdjAux cur rest).map (·.logSlope)) := by
  induction rest generalizing cur with
  | nil => simp [mergeAdjAux, AdjacentDistinct]
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]
      exact ih ⟨cur.dx.add y.dx, cur.logSlope⟩
    · rw [if_neg h]
      simp only [List.map_cons]
      rcases mergeAdjAux_head_slope y ys with ⟨z, zs, hmz, hsz⟩
      have hrec := ih y
      rw [hmz] at hrec ⊢
      simp only [List.map_cons] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem mergeAdj_adjDistinct (l : List Seg) : AdjacentDistinct ((mergeAdj l).map (·.logSlope)) := by
  cases l with
  | nil => simp [mergeAdj, AdjacentDistinct]
  | cons x xs => exact mergeAdjAux_adjDistinct x xs

/-- Pass 2 of simplification: drop trailing segments of `logSlope = 0` (redundant with the final ray). -/
def dropTrailZero : List Seg → List Seg
  | [] => []
  | x :: xs =>
    match dropTrailZero xs with
    | [] => if x.logSlope = 0 then [] else [x]
    | ys => x :: ys

theorem dropTrailZero_length_le (l : List Seg) : (dropTrailZero l).length ≤ l.length := by
  induction l with
  | nil => simp [dropTrailZero]
  | cons x xs ih =>
    unfold dropTrailZero
    cases h : dropTrailZero xs with
    | nil =>
      by_cases h0 : x.logSlope = 0 <;> simp [h0]
    | cons y ys =>
      rw [h] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem dropTrailZero_head_eq {x : Seg} {xs : List Seg} {y : Seg} {ys : List Seg}
    (h : dropTrailZero (x :: xs) = y :: ys) : y = x := by
  unfold dropTrailZero at h
  cases hd : dropTrailZero xs with
  | nil =>
    rw [hd] at h
    by_cases h0 : x.logSlope = 0
    · simp [h0] at h
    · simp [h0] at h; exact h.1.symm
  | cons z zs =>
    rw [hd] at h
    injection h with h1 _
    exact h1.symm

theorem dropTrailZero_canonical (l : List Seg)
    (hadj : AdjacentDistinct (l.map (·.logSlope))) :
    CanonicalSegs (dropTrailZero l) := by
  induction l with
  | nil => simp [dropTrailZero, CanonicalSegs, slopesOf, AdjacentDistinct]
  | cons x xs ih =>
    have hadj_xs : AdjacentDistinct (xs.map (·.logSlope)) := by
      cases xs with
      | nil => trivial
      | cons z zs => exact hadj.2
    have hrec := ih hadj_xs
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil =>
      by_cases h0 : x.logSlope = 0
      · simp [h0, CanonicalSegs, slopesOf, AdjacentDistinct]
      · simp [h0, CanonicalSegs, slopesOf, AdjacentDistinct]
    | cons y ys =>
      rw [hd] at hrec
      have hne : x.logSlope ≠ y.logSlope := by
        cases xs with
        | nil => simp [dropTrailZero] at hd
        | cons z zs =>
          have hyz : y = z := dropTrailZero_head_eq hd
          subst hyz
          exact hadj.1
      unfold CanonicalSegs slopesOf at hrec ⊢
      simp only [List.map_cons, List.cons_append] at hrec ⊢
      exact ⟨hne, hrec⟩

def simplifySegs (l : List Seg) : List Seg :=
  dropTrailZero (mergeAdj l)

theorem simplifySegs_length_le (l : List Seg) : (simplifySegs l).length ≤ l.length :=
  Nat.le_trans (dropTrailZero_length_le _) (mergeAdj_length_le l)

theorem simplifySegs_canonical (l : List Seg) : CanonicalSegs (simplifySegs l) :=
  dropTrailZero_canonical (mergeAdj l) (mergeAdj_adjDistinct l)

/-- Exact canonical Thompson-`F` piecewise-affine homeomorphism on `[0, ∞)`. -/
structure PAHomeo where
  segs      : List Seg
  canonical : CanonicalSegs segs

theorem PAHomeo.ext {g1 g2 : PAHomeo} (h : g1.segs = g2.segs) : g1 = g2 := by
  cases g1; cases g2; simp only at h; subst h; rfl

def PAHomeo.id : PAHomeo := ⟨[], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xGen : PAHomeo := ⟨[⟨DyadPos.two, -1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xInv : PAHomeo := ⟨[⟨DyadPos.one, 1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xSq : PAHomeo :=
  ⟨[⟨DyadPos.two, -2⟩, ⟨DyadPos.one, -1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩

def PAHomeo.pieces (g : PAHomeo) : Nat := g.segs.length + 1

/-- Exact inverse segment list: each `(dx, s)` becomes `(dx * 2^s, -s)`. -/
def invSegs (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale s.logSlope, -s.logSlope⟩)

def PAHomeo.inv (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (invSegs g.segs), simplifySegs_canonical _⟩

theorem PAHomeo.pieces_inv_le (g : PAHomeo) : g.inv.pieces ≤ g.pieces := by
  unfold PAHomeo.pieces PAHomeo.inv
  dsimp only
  have h1 := simplifySegs_length_le (invSegs g.segs)
  have h2 : (invSegs g.segs).length = g.segs.length := List.length_map _
  omega

/-- Exact Thompson-`F` right-shift lift `[g]` (`t ↦ t` on `[0, 1]`, `1 + g(t - 1)` on `[1, ∞)`). -/
def PAHomeo.lift (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (⟨DyadPos.one, 0⟩ :: g.segs), simplifySegs_canonical _⟩

theorem PAHomeo.pieces_lift_le (g : PAHomeo) : g.lift.pieces ≤ g.pieces + 1 := by
  unfold PAHomeo.pieces PAHomeo.lift
  dsimp only
  have h1 := simplifySegs_length_le (⟨DyadPos.one, 0⟩ :: g.segs)
  simp only [List.length_cons] at h1
  omega

/-- Exact two-pointer merge composition `compAux hs gs` (left-to-right `h · g`, i.e., `t ↦ g(h(t))`).
    Structurally recursive in `fuel = hs.length + gs.length` (strictly sufficient since every
    non-base step reduces `hs.length + gs.length` by `≥ 1`), enabling exact kernel reduction! -/
def compAuxFuel : Nat → List Seg → List Seg → List Seg
  | 0, hs, gs => hs ++ gs
  | _, [], gs => gs
  | _, hs, [] => hs
  | fuel + 1, h :: hs, g :: gs =>
    let dyH := h.dx.scale h.logSlope
    match DyadPos.cmp dyH g.dx with
    | .lt =>
      let gRem : Seg := ⟨g.dx.sub dyH, g.logSlope⟩
      ⟨h.dx, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel hs (gRem :: gs)
    | .eq =>
      ⟨h.dx, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel hs gs
    | .gt =>
      let dxUsed := g.dx.scale (-h.logSlope)
      let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
      ⟨dxUsed, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel (hRem :: hs) gs

def compAux (hs gs : List Seg) : List Seg :=
  compAuxFuel (hs.length + gs.length) hs gs

/-- Exact recursive step count of `compAux` (for work-dominance theorem). -/
def compWorkFuel : Nat → List Seg → List Seg → Nat
  | 0, hs, gs => hs.length + gs.length + 1
  | _, [], gs => gs.length + 1
  | _, hs, [] => hs.length + 1
  | fuel + 1, h :: hs, g :: gs =>
    let dyH := h.dx.scale h.logSlope
    match DyadPos.cmp dyH g.dx with
    | .lt =>
      let gRem : Seg := ⟨g.dx.sub dyH, g.logSlope⟩
      1 + compWorkFuel fuel hs (gRem :: gs)
    | .eq =>
      1 + compWorkFuel fuel hs gs
    | .gt =>
      let dxUsed := g.dx.scale (-h.logSlope)
      let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
      1 + compWorkFuel fuel (hRem :: hs) gs

def compWork (hs gs : List Seg) : Nat :=
  compWorkFuel (hs.length + gs.length) hs gs

theorem compAuxFuel_length_le (fuel : Nat) :
    ∀ hs gs : List Seg, (compAuxFuel fuel hs gs).length ≤ hs.length + gs.length := by
  induction fuel with
  | zero => intro hs gs; simp [compAuxFuel]
  | succ fuel ih =>
    intro hs gs
    cases hs with
    | nil => simp [compAuxFuel]
    | cons h hs =>
      cases gs with
      | nil => simp [compAuxFuel]
      | cons g gs =>
        unfold compAuxFuel
        dsimp only
        cases DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt =>
          simp only [List.length_cons]
          have := ih hs (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs)
          simp only [List.length_cons] at this
          omega
        | eq =>
          simp only [List.length_cons]
          have := ih hs gs
          omega
        | gt =>
          simp only [List.length_cons]
          have := ih (⟨h.dx.sub (g.dx.scale (-h.logSlope)), h.logSlope⟩ :: hs) gs
          simp only [List.length_cons] at this
          omega

theorem compAux_length_le (hs gs : List Seg) : (compAux hs gs).length ≤ hs.length + gs.length :=
  compAuxFuel_length_le (hs.length + gs.length) hs gs

theorem compWorkFuel_le (fuel : Nat) :
    ∀ hs gs : List Seg, compWorkFuel fuel hs gs ≤ hs.length + gs.length + 1 := by
  induction fuel with
  | zero => intro hs gs; simp [compWorkFuel]
  | succ fuel ih =>
    intro hs gs
    cases hs with
    | nil => simp [compWorkFuel]
    | cons h hs =>
      cases gs with
      | nil => simp [compWorkFuel]
      | cons g gs =>
        unfold compWorkFuel
        dsimp only
        cases DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt =>
          simp only [List.length_cons]
          have := ih hs (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: gs)
          simp only [List.length_cons] at this
          omega
        | eq =>
          simp only [List.length_cons]
          have := ih hs gs
          omega
        | gt =>
          simp only [List.length_cons]
          have := ih (⟨h.dx.sub (g.dx.scale (-h.logSlope)), h.logSlope⟩ :: hs) gs
          simp only [List.length_cons] at this
          omega

theorem compWork_le (hs gs : List Seg) : compWork hs gs ≤ hs.length + gs.length + 1 :=
  compWorkFuel_le (hs.length + gs.length) hs gs

def PAHomeo.comp (h g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (compAux h.segs g.segs), simplifySegs_canonical _⟩

/-- **Unconditional Exact `R_cm = 0` Theorem for Thompson's Group `F` (`[机证]`)**:
    `pieces(h · g) + 1 ≤ pieces(h) + pieces(g)`. -/
theorem PAHomeo.pieces_comp_rcm_zero (h g : PAHomeo) :
    (PAHomeo.comp h g).pieces + 1 ≤ h.pieces + g.pieces := by
  unfold PAHomeo.pieces PAHomeo.comp
  dsimp only
  have h1 := simplifySegs_length_le (compAux h.segs g.segs)
  have h2 := compAux_length_le h.segs g.segs
  omega

/-- Beta-free `[w]X` bridge transformation (`cdd102` / PR #7): unconditionally `lift(w) · X`. -/
def PAHomeo.xBridge (w : PAHomeo) : PAHomeo :=
  PAHomeo.comp (PAHomeo.lift w) PAHomeo.xGen

theorem PAHomeo.pieces_xBridge_le (w : PAHomeo) : w.xBridge.pieces ≤ w.pieces + 2 := by
  have h1 := PAHomeo.pieces_comp_rcm_zero w.lift PAHomeo.xGen
  have h2 := PAHomeo.pieces_lift_le w
  have hx : PAHomeo.xGen.pieces = 2 := rfl
  change w.xBridge.pieces + 1 ≤ w.lift.pieces + PAHomeo.xGen.pieces at h1
  omega

/-- Exact dyadic point evaluation `evalPt g pt = g(pt)` on `(0, ∞)`. -/
def evalPtAux (segs : List Seg) (xRem : DyadPos) (yAcc : Option DyadPos) : DyadPos :=
  match segs with
  | [] =>
    match yAcc with
    | none => xRem
    | some y => y.add xRem
  | seg :: rest =>
    match DyadPos.cmp xRem seg.dx with
    | .gt =>
      let dy := seg.dx.scale seg.logSlope
      let yAcc' := match yAcc with | none => some dy | some y => some (y.add dy)
      evalPtAux rest (xRem.sub seg.dx) yAcc'
    | _ =>
      let dy := xRem.scale seg.logSlope
      match yAcc with
      | none => dy
      | some y => y.add dy

def evalPtWork (segs : List Seg) (xRem : DyadPos) : Nat :=
  match segs with
  | [] => 1
  | seg :: rest =>
    match DyadPos.cmp xRem seg.dx with
    | .gt => 1 + evalPtWork rest (xRem.sub seg.dx)
    | _ => 1

theorem evalPtWork_le (segs : List Seg) (xRem : DyadPos) :
    evalPtWork segs xRem ≤ segs.length + 1 := by
  induction segs generalizing xRem with
  | nil => simp [evalPtWork]
  | cons seg rest ih =>
    simp only [evalPtWork, List.length_cons]
    cases hc : DyadPos.cmp xRem seg.dx with
    | lt => simp
    | eq => simp
    | gt =>
      have := ih (xRem.sub seg.dx)
      simp; omega

def PAHomeo.evalPt (g : PAHomeo) (pt : DyadPos) : DyadPos :=
  evalPtAux g.segs pt none

-- Exact PR #3 Turns / Oscillation Counter & Unconditional `pieces ≤ (osc + 1) * (maxSlopeLog + 2)`
def turnsAux (dir : Int) : List Int → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    let step : Int := if a < b then 1 else if b < a then -1 else 0
    let rev : Nat := if (dir == 1 && step == -1) || (dir == -1 && step == 1) then 1 else 0
    let nextDir : Int := if step == 0 then dir else step
    rev + turnsAux nextDir (b :: rest)

def minIntList : List Int → Int
  | [] => 0
  | [x] => x
  | x :: xs => min x (minIntList xs)

def maxIntList : List Int → Int
  | [] => 0
  | [x] => x
  | x :: xs => max x (maxIntList xs)

theorem minIntList_le_of_mem {xs : List Int} {x : Int} (hx : x ∈ xs) : minIntList xs ≤ x := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases hx with
      | head => exact Int.le_refl x
      | tail _ h => cases h
    | cons b bs =>
      cases hx with
      | head => exact Int.min_le_left x (minIntList (b :: bs))
      | tail _ htl => exact Int.le_trans (Int.min_le_right a _) (ih htl)

theorem le_maxIntList_of_mem {xs : List Int} {x : Int} (hx : x ∈ xs) : x ≤ maxIntList xs := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases hx with
      | head => exact Int.le_refl x
      | tail _ h => cases h
    | cons b bs =>
      cases hx with
      | head => exact Int.le_max_left x (maxIntList (b :: bs))
      | tail _ htl => exact Int.le_trans (ih htl) (Int.le_max_right a _)

def dirSlack (dir x lo hi : Int) : Nat :=
  if dir = 1 then (hi - x).toNat
  else if dir = -1 then (x - lo).toNat
  else (hi - lo).toNat

theorem turns_length_bound (lo hi : Int) (hlo : lo ≤ hi) :
    ∀ (xs : List Int) (dir : Int),
      (dir = -1 ∨ dir = 0 ∨ dir = 1) →
      AdjacentDistinct xs →
      (∀ z ∈ xs, lo ≤ z ∧ z ≤ hi) →
      match xs with
      | [] => True
      | x :: _ =>
        xs.length ≤ turnsAux dir xs * ((hi - lo).toNat + 1) + dirSlack dir x lo hi + 1 := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; trivial
  | cons x rest ih =>
    intro dir hdir hadj hbnd
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, turnsAux]
      omega
    | cons y ys =>
      have hne : x ≠ y := hadj.1
      have hadj' : AdjacentDistinct (y :: ys) := hadj.2
      have hx : lo ≤ x ∧ x ≤ hi := hbnd x (List.Mem.head _)
      have hy : lo ≤ y ∧ y ≤ hi := hbnd y (List.Mem.tail _ (List.Mem.head _))
      have hbnd' : ∀ z ∈ y :: ys, lo ≤ z ∧ z ≤ hi := fun z hz => hbnd z (List.Mem.tail _ hz)
      let S := (hi - lo).toNat
      by_cases hxy : x < y
      · have hrec := ih 1 (Or.inr (Or.inr rfl)) hadj' hbnd'
        simp only [List.length_cons] at hrec ⊢
        unfold turnsAux
        simp only [hxy, ↓reduceIte]
        have hslack_y : dirSlack 1 y lo hi ≤ S := by simp [dirSlack, S]; omega
        rcases hdir with rfl | rfl | rfl
        · -- dir = -1, step = 1 => reversal (+1)
          have hstep_eq : (if ((-1 : Int) == 1 && (1 : Int) == -1) || ((-1 : Int) == -1 && (1 : Int) == 1) then 1 else 0) = 1 := rfl
          have hnd_eq : (if ((1 : Int) == 0) then (-1 : Int) else 1) = 1 := rfl
          rw [hstep_eq, hnd_eq, Nat.add_mul, Nat.one_mul]
          dsimp [S] at hslack_y
          omega
        · -- dir = 0, step = 1 => no reversal, slack strictly drops
          have hstep_eq : (if ((0 : Int) == 1 && (1 : Int) == -1) || ((0 : Int) == -1 && (1 : Int) == 1) then 1 else 0) = 0 := rfl
          have hnd_eq : (if ((1 : Int) == 0) then (0 : Int) else 1) = 1 := rfl
          rw [hstep_eq, hnd_eq, Nat.zero_add]
          have hdrop : dirSlack 1 y lo hi + 1 ≤ dirSlack 0 x lo hi := by simp [dirSlack]; omega
          omega
        · -- dir = 1, step = 1 => no reversal, slack strictly drops
          have hstep_eq : (if ((1 : Int) == 1 && (1 : Int) == -1) || ((1 : Int) == -1 && (1 : Int) == 1) then 1 else 0) = 0 := rfl
          have hnd_eq : (if ((1 : Int) == 0) then (1 : Int) else 1) = 1 := rfl
          rw [hstep_eq, hnd_eq, Nat.zero_add]
          have hdrop : dirSlack 1 y lo hi + 1 ≤ dirSlack 1 x lo hi := by simp [dirSlack]; omega
          omega
      · have hyx : y < x := by omega
        have hrec := ih (-1) (Or.inl rfl) hadj' hbnd'
        simp only [List.length_cons] at hrec ⊢
        unfold turnsAux
        simp only [hxy, hyx, ↓reduceIte]
        have hslack_y : dirSlack (-1) y lo hi ≤ S := by simp [dirSlack, S]; omega
        rcases hdir with rfl | rfl | rfl
        · -- dir = -1, step = -1 => no reversal, slack drops
          have hstep_eq : (if ((-1 : Int) == 1 && (-1 : Int) == -1) || ((-1 : Int) == -1 && (-1 : Int) == 1) then 1 else 0) = 0 := rfl
          have hnd_eq : (if ((-1 : Int) == 0) then (-1 : Int) else -1) = -1 := rfl
          rw [hstep_eq, hnd_eq, Nat.zero_add]
          have hdrop : dirSlack (-1) y lo hi + 1 ≤ dirSlack (-1) x lo hi := by simp [dirSlack]; omega
          omega
        · -- dir = 0, step = -1 => no reversal, slack drops
          have hstep_eq : (if ((0 : Int) == 1 && (-1 : Int) == -1) || ((0 : Int) == -1 && (-1 : Int) == 1) then 1 else 0) = 0 := rfl
          have hnd_eq : (if ((-1 : Int) == 0) then (0 : Int) else -1) = -1 := rfl
          rw [hstep_eq, hnd_eq, Nat.zero_add]
          have hdrop : dirSlack (-1) y lo hi + 1 ≤ dirSlack 0 x lo hi := by simp [dirSlack]; omega
          omega
        · -- dir = 1, step = -1 => reversal (+1)
          have hstep_eq : (if ((1 : Int) == 1 && (-1 : Int) == -1) || ((1 : Int) == -1 && (-1 : Int) == 1) then 1 else 0) = 1 := rfl
          have hnd_eq : (if ((-1 : Int) == 0) then (1 : Int) else -1) = -1 := rfl
          rw [hstep_eq, hnd_eq, Nat.add_mul, Nat.one_mul]
          dsimp [S] at hslack_y
          omega

def PAHomeo.osc (g : PAHomeo) : Nat := turnsAux 0 (slopesOf g.segs)

def PAHomeo.maxSlopeLog (g : PAHomeo) : Nat :=
  let sl := slopesOf g.segs
  (maxIntList sl - minIntList sl).toNat

/-- **PR #3 Exact Geometric Turns/Oscillation Theorem on Canonical `PAHomeo` (`[机证]`)**:
    For EVERY canonical Thompson-`F` element `g`,
    `g.pieces ≤ (g.osc + 1) * (g.maxSlopeLog + 2)`! -/
theorem PAHomeo.pieces_le_osc_slope (g : PAHomeo) :
    g.pieces ≤ (g.osc + 1) * (g.maxSlopeLog + 2) := by
  let sl := slopesOf g.segs
  have hlen : sl.length = g.pieces := by
    simp [sl, slopesOf, PAHomeo.pieces]
  have hmem0 : (0 : Int) ∈ sl := by
    simp [sl, slopesOf]
  have hlo_le_hi : minIntList sl ≤ maxIntList sl :=
    Int.le_trans (minIntList_le_of_mem hmem0) (le_maxIntList_of_mem hmem0)
  have hbnd : ∀ z ∈ sl, minIntList sl ≤ z ∧ z ≤ maxIntList sl := fun z hz =>
    ⟨minIntList_le_of_mem hz, le_maxIntList_of_mem hz⟩
  have hmain := turns_length_bound (minIntList sl) (maxIntList sl) hlo_le_hi sl 0
    (Or.inr (Or.inl rfl)) g.canonical hbnd
  cases hsl : sl with
  | nil => simp [sl, slopesOf] at hsl
  | cons x xs =>
    have hmain' : (x :: xs).length ≤
        turnsAux 0 (x :: xs) * ((maxIntList sl - minIntList sl).toNat + 1) +
        dirSlack 0 x (minIntList sl) (maxIntList sl) + 1 := by
      simpa [hsl] using hmain
    have hslack : dirSlack 0 x (minIntList sl) (maxIntList sl) = g.maxSlopeLog := by
      simp [dirSlack, PAHomeo.maxSlopeLog, sl]
    have hosc_eq : turnsAux 0 (x :: xs) = g.osc := by
      unfold PAHomeo.osc; rw [← hsl]
    have hspan : (maxIntList sl - minIntList sl).toNat = g.maxSlopeLog := rfl
    have hlen' : (x :: xs).length = g.pieces := by rw [← hsl]; exact hlen
    rw [hlen', hosc_eq, hspan, hslack] at hmain'
    have hmul : (g.osc + 1) * (g.maxSlopeLog + 1) = g.osc * (g.maxSlopeLog + 1) + g.maxSlopeLog + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle1 : g.pieces ≤ (g.osc + 1) * (g.maxSlopeLog + 1) := by omega
    have hle2 : (g.osc + 1) * (g.maxSlopeLog + 1) ≤ (g.osc + 1) * (g.maxSlopeLog + 2) :=
      Nat.mul_le_mul_left (g.osc + 1) (by omega)
    exact Nat.le_trans hle1 hle2

/-- Exact abelianization `ab(g) = (ab0, abInf) ∈ ℤ × ℤ` computed purely from `g : PAHomeo`. -/
def PAHomeo.ab (g : PAHomeo) : ABDrift :=
  let ab0 : Int := match g.segs with | [] => 0 | s :: _ => s.logSlope
  let delta : DyadInt := g.segs.foldl (fun acc s =>
    let dy := DyadInt.ofDyadPos (s.dx.scale s.logSlope)
    let dx := DyadInt.ofDyadPos s.dx
    acc.add (dy.add dx.neg)) DyadInt.zero
  (ab0, delta.toFloorInt)

def PAHomeo.semId (g : PAHomeo) : Nat :=
  encodeListNat (g.segs.map encodeSeg)

theorem PAHomeo.semId_inj {g1 g2 : PAHomeo} (h : g1.semId = g2.semId) : g1 = g2 := by
  have h1 := encodeListNat_inj h
  have hsegs : g1.segs = g2.segs := by
    have hmap : ∀ (l1 l2 : List Seg), l1.map encodeSeg = l2.map encodeSeg → l1 = l2 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 hm; cases l2 with | nil => rfl | cons _ _ => simp at hm
      | cons a as ih =>
        intro l2 hm
        cases l2 with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hm
          rw [encodeSeg_inj hm.1, ih bs hm.2]
    exact hmap g1.segs g2.segs h1
  exact PAHomeo.ext hsegs

/-- Exact deterministic `SemMeta` derived uniquely from canonical `g : PAHomeo` (ZERO free fields!). -/
def PAHomeo.toSemMeta (g : PAHomeo) : SemMeta :=
  { semId       := g.semId
    pieces      := g.pieces
    ab          := g.ab
    osc         := g.osc
    maxSlopeLog := g.maxSlopeLog
    pSlp        := g.pieces
    cBBLad      := g.segs.length }

theorem PAHomeo.toSemMeta_laws (g : PAHomeo) :
    let m := g.toSemMeta
    1 ≤ m.pieces ∧
    m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2) ∧
    m.pSlp ≤ m.pieces ∧
    m.pSlp ≤ 2 * m.cBBLad + 1 := by
  refine ⟨?_, g.pieces_le_osc_slope, Nat.le_refl _, ?_⟩
  · simp [PAHomeo.toSemMeta, PAHomeo.pieces]
  · simp [PAHomeo.toSemMeta, PAHomeo.pieces]; omega

theorem PAHomeo.toSemMeta_congruent {g1 g2 : PAHomeo}
    (h : g1.toSemMeta.semId = g2.toSemMeta.semId) : g1.toSemMeta = g2.toSemMeta := by
  have heq : g1 = g2 := PAHomeo.semId_inj h
  rw [heq]

/-! ### 2B. Exact Free-Product Reflection-Key Algebra in `* C₂` (PR #8) -/

/-- Free-product reduction step in `*_{o} C₂`: cancels adjacent equal involutions `a · a = 1`. -/
def pushRefl (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a = b then bs else a :: b :: bs

def reduceRefl (l : List Nat) : List Nat :=
  l.foldr pushRefl []

def ReducedRefl : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ ReducedRefl (b :: rest)

theorem pushRefl_reduced (a : Nat) (l : List Nat) (hr : ReducedRefl l) :
    ReducedRefl (pushRefl a l) := by
  cases l with
  | nil => trivial
  | cons b bs =>
    unfold pushRefl
    by_cases h : a = b
    · simp only [h, ↓reduceIte]
      cases bs with
      | nil => trivial
      | cons c cs => exact hr.2
    · simp only [h, ↓reduceIte]
      exact ⟨h, hr⟩

theorem reduceRefl_reduced (l : List Nat) : ReducedRefl (reduceRefl l) := by
  induction l with
  | nil => trivial
  | cons a as ih => exact pushRefl_reduced a (reduceRefl as) ih

theorem pushRefl_length_le (a : Nat) (l : List Nat) : (pushRefl a l).length ≤ l.length + 1 := by
  cases l with
  | nil => simp [pushRefl]
  | cons b bs =>
    unfold pushRefl
    by_cases h : a = b <;> simp [h] <;> omega

theorem reduceRefl_length_le (l : List Nat) : (reduceRefl l).length ≤ l.length := by
  induction l with
  | nil => simp [reduceRefl]
  | cons a as ih =>
    have h := pushRefl_length_le a (reduceRefl as)
    change (pushRefl a (reduceRefl as)).length ≤ as.length + 1
    omega

theorem pushRefl_invol (a : Nat) (l : List Nat) (hr : ReducedRefl l) :
    pushRefl a (pushRefl a l) = l := by
  cases l with
  | nil => simp [pushRefl]
  | cons b bs =>
    unfold pushRefl
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      cases bs with
      | nil => rfl
      | cons c cs =>
        have hne : a ≠ c := hr.1
        simp [hne]
    · simp [hab]

theorem foldr_pushRefl_reduced (xs l : List Nat) (hr : ReducedRefl l) :
    ReducedRefl (xs.foldr pushRefl l) := by
  induction xs with
  | nil => exact hr
  | cons a as ih => exact pushRefl_reduced a _ ih

theorem foldr_pushRefl_rev_cancel (h l : List Nat) (hr : ReducedRefl l) :
    h.reverse.foldr pushRefl (h.foldr pushRefl l) = l := by
  induction h generalizing l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hred : ReducedRefl (as.foldr pushRefl l) := foldr_pushRefl_reduced as l hr
    rw [pushRefl_invol a _ hred]
    exact ih l hr

/-- Exact reflection conjugation `conjRefl H L = reduceRefl (H ++ L ++ H.reverse)`.
    For any palindromic reflection `H = H.reverse`, this is literally `H · L · H`! -/
def conjRefl (H L : List Nat) : List Nat :=
  reduceRefl (H ++ L ++ H.reverse)

theorem conjRefl_length_le (H L : List Nat) :
    (conjRefl H L).length ≤ 2 * H.length + L.length := by
  unfold conjRefl
  have h := reduceRefl_length_le (H ++ L ++ H.reverse)
  simp only [List.length_append, List.length_reverse] at h
  omega

theorem reduceRefl_eq_of_reduced (l : List Nat) (hr : ReducedRefl l) :
    reduceRefl l = l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b bs =>
      have hrec := ih hr.2
      change pushRefl a (reduceRefl (b :: bs)) = a :: b :: bs
      rw [hrec]
      simp [pushRefl, hr.1]

/-- **PR #8 Rack / Reflection Involution Law (`conjRefl_invol`, `[机证]`)**:
    For every palindromic reflection `H` (`H = H.reverse`) and reduced key `L`,
    `conjRefl H (conjRefl H L) = L`! -/
theorem conjRefl_invol (H L : List Nat) (hpal : H.reverse = H) (hr : ReducedRefl L) :
    conjRefl H (conjRefl H L) = L := by
  unfold conjRefl reduceRefl
  have hfold_app : ∀ (x y z : List Nat), (x ++ y).foldr pushRefl z = x.foldr pushRefl (y.foldr pushRefl z) := by
    intro x y z; exact List.foldr_append
  have hstep : ∀ (x y : List Nat),
      (x ++ y).foldr pushRefl [] = x.foldr pushRefl (y.foldr pushRefl []) := fun x y => List.foldr_append
  rw [hpal]
  simp only [List.append_assoc, List.foldr_append]
  have h1 : (H.foldr pushRefl []) = reduceRefl H := rfl
  have hrH : ReducedRefl (H.foldr pushRefl []) := reduceRefl_reduced H
  have hrLH : ReducedRefl (L.foldr pushRefl (H.foldr pushRefl [])) :=
    foldr_pushRefl_reduced L _ hrH
  have hrHLH : ReducedRefl (H.foldr pushRefl (L.foldr pushRefl (H.foldr pushRefl []))) :=
    foldr_pushRefl_reduced H _ hrLH
  have hcancel_right : ∀ (a b : List Nat), ReducedRefl b →
      a.foldr pushRefl (a.reverse.foldr pushRefl b) = b := by
    intro a b hrb
    have := foldr_pushRefl_rev_cancel a.reverse b hrb
    simpa [List.reverse_reverse] using this
  have hcancel_H : ∀ (b : List Nat), ReducedRefl b →
      H.foldr pushRefl (H.foldr pushRefl b) = b := by
    intro b hrb
    have := foldr_pushRefl_rev_cancel H b hrb
    rwa [hpal] at this
  have hassoc_push : ∀ (x y z : List Nat),
      ReducedRefl z →
      (x.foldr pushRefl y).foldr pushRefl z = x.foldr pushRefl (y.foldr pushRefl z) := by
    intro x
    induction x with
    | nil => intro y z _; rfl
    | cons a as ih =>
      intro y z hrz
      simp only [List.foldr_cons]
      have hy : ∀ (u : List Nat),
          (pushRefl a u).foldr pushRefl z = pushRefl a (u.foldr pushRefl z) := by
        intro u
        cases u with
        | nil => rfl
        | cons b bs =>
          unfold pushRefl
          by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte, List.foldr_cons]
            have hred_bs : ReducedRefl (bs.foldr pushRefl z) := foldr_pushRefl_reduced bs z hrz
            exact (pushRefl_invol a _ hred_bs).symm
          · simp [hab]
      rw [hy, ih y z hrz]
  rw [hassoc_push H _ _ hrH]
  rw [hassoc_push L _ _ hrH]
  rw [hassoc_push H [] _ hrH]
  simp only [List.foldr_nil]
  rw [hcancel_H [] trivial]
  rw [hcancel_H _ (foldr_pushRefl_reduced L [] trivial)]
  exact reduceRefl_eq_of_reduced L hr

/-! ### 2C. Concrete Timestamped `TSWord` & Append-Only `WordDAG` (ZERO Free Metadata!) -/

/-- Algebraic timestamped wire expression `TSWord` (using `cdd102`'s beta-free `[w]X` rule `xBridge e w`). -/
inductive TSWord where
  | id
  | xGen
  | xInv
  | xSq
  | inv     (w : TSWord)
  | lift    (w : TSWord)
  | xBridge (e : Nat) (w : TSWord)
  | cat     (l r : TSWord)
  deriving DecidableEq, Repr

def TSWord.evalPA : TSWord → PAHomeo
  | .id          => PAHomeo.id
  | .xGen        => PAHomeo.xGen
  | .xInv        => PAHomeo.xInv
  | .xSq         => PAHomeo.xSq
  | .inv w       => w.evalPA.inv
  | .lift w      => w.evalPA.lift
  | .xBridge _ w => w.evalPA.xBridge
  | .cat l r     => PAHomeo.comp l.evalPA r.evalPA

def TSWord.wordLen : TSWord → Nat
  | .id          => 0
  | .xGen        => 1
  | .xInv        => 1
  | .xSq         => 2
  | .inv w       => w.wordLen
  | .lift w      => w.wordLen + 1
  | .xBridge _ w => w.wordLen + 2
  | .cat l r     => l.wordLen + r.wordLen

/-- DAG node representation of a `TSWord` stored inside `OpNet.words`. -/
inductive WordNode where
  | id
  | xGen
  | xInv
  | xSq
  | inv     (w : Nat)
  | lift    (w : Nat)
  | xBridge (e : Nat) (w : Nat)
  | cat     (l r : Nat)
  deriving DecidableEq, Repr

def WordNode.isCompound : WordNode → Bool
  | .id | .xGen | .xInv | .xSq => false
  | .inv _ | .lift _ | .xBridge _ _ | .cat _ _ => true

def WordNodeWF (i : Nat) : WordNode → Prop
  | .id | .xGen | .xInv | .xSq => True
  | .inv w => w < i
  | .lift w => w < i
  | .xBridge _ w => w < i
  | .cat l r => l < i ∧ r < i

/-- Concrete entry of `WordDAG`: `pa` and `wordLen` are **uniquely determined**
    by `node` and earlier entries (enforced by `WordEntrySound` — ZERO free metadata!). -/
structure WordEntry where
  node    : WordNode
  pa      : PAHomeo
  wordLen : Nat

def evalPAOfList (es : List WordEntry) (idx : Nat) : PAHomeo :=
  match es[idx]? with
  | some e => e.pa
  | none   => PAHomeo.id

def wordLenOfList (es : List WordEntry) (idx : Nat) : Nat :=
  match es[idx]? with
  | some e => e.wordLen
  | none   => 0

def evalWordNodePA (es : List WordEntry) : WordNode → PAHomeo
  | .id          => PAHomeo.id
  | .xGen        => PAHomeo.xGen
  | .xInv        => PAHomeo.xInv
  | .xSq         => PAHomeo.xSq
  | .inv w       => (evalPAOfList es w).inv
  | .lift w      => (evalPAOfList es w).lift
  | .xBridge _ w => (evalPAOfList es w).xBridge
  | .cat l r     => PAHomeo.comp (evalPAOfList es l) (evalPAOfList es r)

def evalWordNodeLen (es : List WordEntry) : WordNode → Nat
  | .id          => 0
  | .xGen        => 1
  | .xInv        => 1
  | .xSq         => 2
  | .inv w       => wordLenOfList es w
  | .lift w      => wordLenOfList es w + 1
  | .xBridge _ w => wordLenOfList es w + 2
  | .cat l r     => wordLenOfList es l + wordLenOfList es r

def WordEntrySound (es : List WordEntry) (e : WordEntry) : Prop :=
  e.pa = evalWordNodePA es e.node ∧ e.wordLen = evalWordNodeLen es e.node

/-- Concrete append-only `WordDAG` embedded in every `OpNet`.
    Indices `0, 1, 2, 3` are the 4 canonical constant leaves `id, X, X⁻¹, X²`
    (`pieces ≤ 3`); every index `≥ 4` is a compound `TSWord` operation! -/
structure WordDAG where
  entries       : List WordEntry
  hBase         : 4 ≤ entries.length
  hInit0        : entries[0]? = some ⟨.id, PAHomeo.id, 0⟩
  hInit1        : entries[1]? = some ⟨.xGen, PAHomeo.xGen, 1⟩
  hInit2        : entries[2]? = some ⟨.xInv, PAHomeo.xInv, 1⟩
  hInit3        : entries[3]? = some ⟨.xSq, PAHomeo.xSq, 2⟩
  hRestCompound : ∀ (i : Nat) (e : WordEntry), 4 ≤ i → entries[i]? = some e → e.node.isCompound = true
  hWf           : ∀ (i : Nat) (e : WordEntry), entries[i]? = some e → WordNodeWF i e.node
  hSound        : ∀ (i : Nat) (e : WordEntry), entries[i]? = some e → WordEntrySound entries e

def WordDAG.size (W : WordDAG) : Nat := W.entries.length

def WordDAG.paOf (W : WordDAG) (i : Nat) : PAHomeo := evalPAOfList W.entries i
def WordDAG.lenOf (W : WordDAG) (i : Nat) : Nat := wordLenOfList W.entries i

/-- Unfold any `WordDAG` index `i < W.size` into its exact algebraic `TSWord`. -/
def WordDAG.toTSWord (W : WordDAG) (i : Nat) : TSWord :=
  match h : W.entries[i]? with
  | none => .id
  | some e =>
    match hn : e.node with
    | .id => .id
    | .xGen => .xGen
    | .xInv => .xInv
    | .xSq => .xSq
    | .inv w =>
      have : w < i := by have hwf := W.hWf i e h; rw [hn] at hwf; exact hwf
      .inv (W.toTSWord w)
    | .lift w =>
      have : w < i := by have hwf := W.hWf i e h; rw [hn] at hwf; exact hwf
      .lift (W.toTSWord w)
    | .xBridge ev w =>
      have : w < i := by have hwf := W.hWf i e h; rw [hn] at hwf; exact hwf
      .xBridge ev (W.toTSWord w)
    | .cat l r =>
      have hwf : l < i ∧ r < i := by have h1 := W.hWf i e h; rw [hn] at h1; exact h1
      .cat (W.toTSWord l) (W.toTSWord r)
termination_by i
decreasing_by
  · assumption
  · assumption
  · assumption
  · exact hwf.1
  · exact hwf.2

/-- **Uniqueness / Zero-Free-Metadata Theorem (`WordDAG.paOf_eq_toTSWord_evalPA`, `[机证]`)**:
    For EVERY index `i < W.size`, the cached `W.paOf i` equals `(W.toTSWord i).evalPA`! -/
theorem WordDAG.paOf_eq_toTSWord_evalPA (W : WordDAG) (i : Nat) (hi : i < W.size) :
    W.paOf i = (W.toTSWord i).evalPA := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hget : W.entries[i]? = some (W.entries[i]) := List.getElem?_eq_getElem hi
    have hwf := W.hWf i (W.entries[i]) hget
    have hsnd := (W.hSound i (W.entries[i]) hget).1
    have hpa : W.paOf i = (W.entries[i]).pa := by unfold WordDAG.paOf evalPAOfList; rw [hget]
    rw [hpa, hsnd, WordDAG.toTSWord.eq_def]
    split
    · rename_i hnone; rw [hget] at hnone; cases hnone
    · rename_i e he
      rw [hget] at he; injection he with heq; subst heq
      split
      · rename_i hn; rw [hn]; rfl
      · rename_i hn; rw [hn]; rfl
      · rename_i hn; rw [hn]; rfl
      · rename_i hn; rw [hn]; rfl
      · rename_i w hn
        dsimp only
        rw [hn] at hwf ⊢
        change (W.paOf w).inv = (W.toTSWord w).evalPA.inv
        exact congrArg PAHomeo.inv (ih w hwf (by unfold WordNodeWF at hwf; omega))
      · rename_i w hn
        dsimp only
        rw [hn] at hwf ⊢
        change (W.paOf w).lift = (W.toTSWord w).evalPA.lift
        exact congrArg PAHomeo.lift (ih w hwf (by unfold WordNodeWF at hwf; omega))
      · rename_i ev w hn
        dsimp only
        rw [hn] at hwf ⊢
        change (W.paOf w).xBridge = (W.toTSWord w).evalPA.xBridge
        exact congrArg PAHomeo.xBridge (ih w hwf (by unfold WordNodeWF at hwf; omega))
      · rename_i l r hn
        dsimp only
        rw [hn] at hwf ⊢
        change PAHomeo.comp (W.paOf l) (W.paOf r) = PAHomeo.comp (W.toTSWord l).evalPA (W.toTSWord r).evalPA
        rw [ih l hwf.1 (by unfold WordNodeWF at hwf; omega),
            ih r hwf.2 (by unfold WordNodeWF at hwf; omega)]

/-- Initial 4-entry base `WordDAG` containing `[id, X, X⁻¹, X²]`. -/
def WordDAG.base : WordDAG where
  entries :=
    [ ⟨.id, PAHomeo.id, 0⟩,
      ⟨.xGen, PAHomeo.xGen, 1⟩,
      ⟨.xInv, PAHomeo.xInv, 1⟩,
      ⟨.xSq, PAHomeo.xSq, 2⟩ ]
  hBase := by decide
  hInit0 := rfl
  hInit1 := rfl
  hInit2 := rfl
  hInit3 := rfl
  hRestCompound := by
    intro i e hge hget
    have hlt := lt_of_getElem?_eq_some hget
    simp at hlt; omega
  hWf := by
    intro i e hget
    match i with
    | 0 => simp at hget; subst hget; trivial
    | 1 => simp at hget; subst hget; trivial
    | 2 => simp at hget; subst hget; trivial
    | 3 => simp at hget; subst hget; trivial
    | n + 4 => simp at hget
  hSound := by
    intro i e hget
    match i with
    | 0 => simp at hget; subst hget; exact ⟨rfl, rfl⟩
    | 1 => simp at hget; subst hget; exact ⟨rfl, rfl⟩
    | 2 => simp at hget; subst hget; exact ⟨rfl, rfl⟩
    | 3 => simp at hget; subst hget; exact ⟨rfl, rfl⟩
    | n + 4 => simp at hget

theorem evalWordNodePA_append (es : List WordEntry) (eNew : WordEntry) (nd : WordNode)
    (hwf : WordNodeWF es.length nd) :
    evalWordNodePA (es ++ [eNew]) nd = evalWordNodePA es nd := by
  cases nd with
  | id | xGen | xInv | xSq => rfl
  | inv w =>
    simp only [evalWordNodePA, evalPAOfList, getElem?_append_lt es _ hwf]
  | lift w =>
    simp only [evalWordNodePA, evalPAOfList, getElem?_append_lt es _ hwf]
  | xBridge _ w =>
    simp only [evalWordNodePA, evalPAOfList, getElem?_append_lt es _ hwf]
  | cat l r =>
    simp only [evalWordNodePA, evalPAOfList, getElem?_append_lt es _ hwf.1, getElem?_append_lt es _ hwf.2]

theorem evalWordNodeLen_append (es : List WordEntry) (eNew : WordEntry) (nd : WordNode)
    (hwf : WordNodeWF es.length nd) :
    evalWordNodeLen (es ++ [eNew]) nd = evalWordNodeLen es nd := by
  cases nd with
  | id | xGen | xInv | xSq => rfl
  | inv w =>
    simp only [evalWordNodeLen, wordLenOfList, getElem?_append_lt es _ hwf]
  | lift w =>
    simp only [evalWordNodeLen, wordLenOfList, getElem?_append_lt es _ hwf]
  | xBridge _ w =>
    simp only [evalWordNodeLen, wordLenOfList, getElem?_append_lt es _ hwf]
  | cat l r =>
    simp only [evalWordNodeLen, wordLenOfList, getElem?_append_lt es _ hwf.1, getElem?_append_lt es _ hwf.2]

theorem wordNodeWF_mono {i j : Nat} {nd : WordNode} (hij : i ≤ j) (hwf : WordNodeWF i nd) :
    WordNodeWF j nd := by
  cases nd with
  | id | xGen | xInv | xSq => trivial
  | inv _ => exact Nat.lt_of_lt_of_le hwf hij
  | lift _ => exact Nat.lt_of_lt_of_le hwf hij
  | xBridge _ _ => exact Nat.lt_of_lt_of_le hwf hij
  | cat _ _ => exact ⟨Nat.lt_of_lt_of_le hwf.1 hij, Nat.lt_of_lt_of_le hwf.2 hij⟩

/-- Append one compound `WordNode` to `W : WordDAG`, deterministically computing `pa` and `wordLen`. -/
def WordDAG.appendCompound (W : WordDAG) (nd : WordNode)
    (hcomp : nd.isCompound = true) (hwf : WordNodeWF W.size nd) : WordDAG :=
  let eNew : WordEntry := ⟨nd, evalWordNodePA W.entries nd, evalWordNodeLen W.entries nd⟩
  { entries := W.entries ++ [eNew]
    hBase := by simp; have := W.hBase; omega
    hInit0 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit0
    hInit1 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit1
    hInit2 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit2
    hInit3 := by rw [getElem?_append_lt W.entries _ (by have := W.hBase; omega)]; exact W.hInit3
    hRestCompound := by
      intro i e hge hget
      by_cases hi : i < W.entries.length
      · rw [getElem?_append_lt W.entries _ hi] at hget
        exact W.hRestCompound i e hge hget
      · by_cases heq : i = W.entries.length
        · subst heq; rw [getElem?_append_singleton_eq] at hget; cases hget; exact hcomp
        · rw [getElem?_append_singleton_gt W.entries _ (by omega)] at hget; cases hget
    hWf := by
      intro i e hget
      by_cases hi : i < W.entries.length
      · rw [getElem?_append_lt W.entries _ hi] at hget
        exact W.hWf i e hget
      · by_cases heq : i = W.entries.length
        · subst heq; rw [getElem?_append_singleton_eq] at hget; cases hget; exact hwf
        · rw [getElem?_append_singleton_gt W.entries _ (by omega)] at hget; cases hget
    hSound := by
      intro i e hget
      by_cases hi : i < W.entries.length
      · rw [getElem?_append_lt W.entries _ hi] at hget
        have h1 := W.hSound i e hget
        have hwfi := wordNodeWF_mono (Nat.le_of_lt hi) (W.hWf i e hget)
        exact ⟨h1.1.trans (evalWordNodePA_append W.entries eNew e.node hwfi).symm,
               h1.2.trans (evalWordNodeLen_append W.entries eNew e.node hwfi).symm⟩
      · by_cases heq : i = W.entries.length
        · subst heq; rw [getElem?_append_singleton_eq] at hget; cases hget
          exact ⟨(evalWordNodePA_append W.entries eNew nd hwf).symm,
                 (evalWordNodeLen_append W.entries eNew nd hwf).symm⟩
        · rw [getElem?_append_singleton_gt W.entries _ (by omega)] at hget; cases hget }

theorem WordDAG.appendCompound_size (W : WordDAG) (nd : WordNode)
    (hcomp : nd.isCompound = true) (hwf : WordNodeWF W.size nd) :
    (W.appendCompound nd hcomp hwf).size = W.size + 1 := by
  simp [WordDAG.appendCompound, WordDAG.size]

/-- Project a `WordEntry` directly onto a `SemNode` of `SemanticRopeDAG`.
    - Base entries `id, xGen, xInv, xSq` become `.leaf` (`pieces ≤ 3`),
    - Compound entries `inv w`, `lift w`, `xBridge e w`, `cat l r` become `.cat`
      with exact `R_cm = 0` (`inv w ↦ cat w 0`, `lift w ↦ cat w 1`, `xBridge e w ↦ cat w 3`,
      `cat l r ↦ cat l r`)! -/
def projectWordEntry (e : WordEntry) : SemNode :=
  let m := e.pa.toSemMeta
  match e.node with
  | .id | .xGen | .xInv | .xSq => .leaf m
  | .inv w       => .cat w 0 m
  | .lift w      => .cat w 1 m
  | .xBridge _ w => .cat w 3 m
  | .cat l r     => .cat l r m

theorem projectWordEntry_info (e : WordEntry) : (projectWordEntry e).info = e.pa.toSemMeta := by
  unfold projectWordEntry
  cases e.node <;> rfl

/-- Project a concrete `WordDAG` into a `SemanticRopeDAG`, proving all 7 Thompson-`F` laws! -/
def projectWordDAG (W : WordDAG) : SemanticRopeDAG where
  nodes := W.entries.map projectWordEntry
  well_formed := by
    intro i l r m hget
    rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget
      injection hget with hpe
      have hwf := W.hWf i e hc
      have hge4 : 4 ≤ i := by
        by_cases h4 : 4 ≤ i
        · exact h4
        · exfalso
          match i with
          | 0 => rw [W.hInit0] at hc; cases hc; simp [projectWordEntry] at hpe
          | 1 => rw [W.hInit1] at hc; cases hc; simp [projectWordEntry] at hpe
          | 2 => rw [W.hInit2] at hc; cases hc; simp [projectWordEntry] at hpe
          | 3 => rw [W.hInit3] at hc; cases hc; simp [projectWordEntry] at hpe
          | _ + 4 => omega
      unfold projectWordEntry at hpe
      cases hn : e.node with
      | id | xGen | xInv | xSq => rw [hn] at hpe; cases hpe
      | inv w => rw [hn] at hpe hwf; cases hpe; exact ⟨hwf, by omega⟩
      | lift w => rw [hn] at hpe hwf; cases hpe; exact ⟨hwf, by omega⟩
      | xBridge _ w => rw [hn] at hpe hwf; cases hpe; exact ⟨hwf, by omega⟩
      | cat l' r' => rw [hn] at hpe hwf; cases hpe; exact hwf
  pos_pieces := by
    intro i nd hget
    rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe; subst hpe
      rw [projectWordEntry_info]
      exact (PAHomeo.toSemMeta_laws e.pa).1
  rcm_zero := by
    intro i l r m hget
    rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe
      have hsnd := (W.hSound i e hc).1
      have hmap_pc : ∀ idx, (match (W.entries.map projectWordEntry)[idx]? with
          | some nd => nd.info.pieces | none => 1) = (evalPAOfList W.entries idx).pieces := by
        intro idx
        rw [List.getElem?_map]
        unfold evalPAOfList
        cases W.entries[idx]? with
        | none => rfl
        | some e' => simp [Option.map, projectWordEntry_info, PAHomeo.toSemMeta]
      rw [hmap_pc l, hmap_pc r]
      have hp0 : (evalPAOfList W.entries 0).pieces = 1 := by
        unfold evalPAOfList; rw [W.hInit0]; rfl
      have hp1 : (evalPAOfList W.entries 1).pieces = 2 := by
        unfold evalPAOfList; rw [W.hInit1]; rfl
      have hp3 : (evalPAOfList W.entries 3).pieces = 3 := by
        unfold evalPAOfList; rw [W.hInit3]; rfl
      unfold projectWordEntry at hpe
      cases hn : e.node with
      | id | xGen | xInv | xSq => rw [hn] at hpe; cases hpe
      | inv w =>
        rw [hn] at hpe hsnd; cases hpe
        change e.pa.pieces + 1 ≤ (evalPAOfList W.entries l).pieces + (evalPAOfList W.entries 0).pieces
        rw [hsnd, hp0]; exact Nat.add_le_add_right (PAHomeo.pieces_inv_le _) 1
      | lift w =>
        rw [hn] at hpe hsnd; cases hpe
        change e.pa.pieces + 1 ≤ (evalPAOfList W.entries l).pieces + (evalPAOfList W.entries 1).pieces
        rw [hsnd, hp1]; dsimp only [evalWordNodePA]
        have := PAHomeo.pieces_lift_le (evalPAOfList W.entries l); omega
      | xBridge _ w =>
        rw [hn] at hpe hsnd; cases hpe
        change e.pa.pieces + 1 ≤ (evalPAOfList W.entries l).pieces + (evalPAOfList W.entries 3).pieces
        rw [hsnd, hp3]; dsimp only [evalWordNodePA]
        have := PAHomeo.pieces_xBridge_le (evalPAOfList W.entries l); omega
      | cat l' r' =>
        rw [hn] at hpe hsnd; cases hpe
        change e.pa.pieces + 1 ≤ (evalPAOfList W.entries l).pieces + (evalPAOfList W.entries r).pieces
        rw [hsnd]; exact PAHomeo.pieces_comp_rcm_zero _ _
  quot_congruent := by
    intro i j ni nj hi hj hsid
    rw [List.getElem?_map] at hi hj
    cases hci : W.entries[i]? with
    | none => rw [hci] at hi; cases hi
    | some ei =>
      cases hcj : W.entries[j]? with
      | none => rw [hcj] at hj; cases hj
      | some ej =>
        rw [hci] at hi; rw [hcj] at hj
        injection hi with hpi; injection hj with hpj
        subst hpi; subst hpj
        rw [projectWordEntry_info, projectWordEntry_info] at hsid ⊢
        exact PAHomeo.toSemMeta_congruent hsid
  osc_slope_slp := by
    intro i nd hget
    rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe; subst hpe
      rw [projectWordEntry_info]
      exact (PAHomeo.toSemMeta_laws e.pa).2.1
  slp_le_pieces := by
    intro i nd hget
    rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe; subst hpe
      rw [projectWordEntry_info]
      exact (PAHomeo.toSemMeta_laws e.pa).2.2.1
  slp_le_bb_lad := by
    intro i nd hget
    rw [List.getElem?_map] at hget
    cases hc : W.entries[i]? with
    | none => rw [hc] at hget; cases hget
    | some e =>
      rw [hc] at hget; injection hget with hpe; subst hpe
      rw [projectWordEntry_info]
      exact (PAHomeo.toSemMeta_laws e.pa).2.2.2

theorem projectWordDAG_size (W : WordDAG) : (projectWordDAG W).size = W.size := by
  simp [projectWordDAG, SemanticRopeDAG.size, WordDAG.size]

/-- **Unconditional Leaf Piece Bound `B0 = 3` on EVERY `projectWordDAG W` (`[机证]`)**:
    Because indices `0..3` are the ONLY leaves (`id, X, X⁻¹, X²`), every leaf in
    `projectWordDAG W` unconditionally satisfies `m.pieces ≤ 3`! -/
theorem projectWordDAG_leafPieceBound_3 (W : WordDAG) :
    LeafPieceBound (projectWordDAG W) 3 := by
  refine ⟨by decide, ?_⟩
  intro i m hget
  change (W.entries.map projectWordEntry)[i]? = some (.leaf m) at hget
  rw [List.getElem?_map] at hget
  cases hc : W.entries[i]? with
  | none => rw [hc] at hget; cases hget
  | some e =>
    rw [hc] at hget; injection hget with hpe
    by_cases hge4 : 4 ≤ i
    · have hcomp := W.hRestCompound i e hge4 hc
      unfold projectWordEntry at hpe
      cases hn : e.node <;> rw [hn] at hcomp hpe <;> simp [WordNode.isCompound] at hcomp <;> cases hpe
    · match i with
      | 0 => rw [W.hInit0] at hc; cases hc; cases hpe; decide
      | 1 => rw [W.hInit1] at hc; cases hc; cases hpe; decide
      | 2 => rw [W.hInit2] at hc; cases hc; cases hpe; decide
      | 3 => rw [W.hInit3] at hc; cases hc; cases hpe; decide
      | _ + 4 => omega

/-- **Core Projection Extension Theorem (`projectWordDAG_appendCompound_ext`, `[机证]`)**:
    Appending any compound `WordNode` to `W` projects to an EXACT `1`-node `DAGExtension`! -/
theorem projectWordDAG_appendCompound_ext (W : WordDAG) (nd : WordNode)
    (hcomp : nd.isCompound = true) (hwf : WordNodeWF W.size nd) :
    DAGExtension 1 (projectWordDAG W) (projectWordDAG (W.appendCompound nd hcomp hwf)) := by
  let eNew : WordEntry := ⟨nd, evalWordNodePA W.entries nd, evalWordNodeLen W.entries nd⟩
  let m := eNew.pa.toSemMeta
  have hlaws := PAHomeo.toSemMeta_laws eNew.pa
  have hcong : ∀ (j : Nat) (nj : SemNode), (projectWordDAG W).nodes[j]? = some nj →
      nj.info.semId = m.semId → nj.info = m := by
    intro j nj hj hsid
    change (W.entries.map projectWordEntry)[j]? = some nj at hj
    rw [List.getElem?_map] at hj
    cases hc : W.entries[j]? with
    | none => rw [hc] at hj; cases hj
    | some ej =>
      rw [hc] at hj; injection hj with hpj; subst hpj
      rw [projectWordEntry_info] at hsid ⊢
      exact PAHomeo.toSemMeta_congruent hsid
  have hpc_eq : ∀ idx, (projectWordDAG W).pieceCount idx = (evalPAOfList W.entries idx).pieces := by
    intro idx
    unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf projectWordDAG evalPAOfList
    dsimp only
    rw [List.getElem?_map]
    cases W.entries[idx]? with
    | none => rfl
    | some ej => simp [Option.map, projectWordEntry_info, PAHomeo.toSemMeta]
  have hp0 : (evalPAOfList W.entries 0).pieces = 1 := by unfold evalPAOfList; rw [W.hInit0]; rfl
  have hp1 : (evalPAOfList W.entries 1).pieces = 2 := by unfold evalPAOfList; rw [W.hInit1]; rfl
  have hp3 : (evalPAOfList W.entries 3).pieces = 3 := by unfold evalPAOfList; rw [W.hInit3]; rfl
  have hnodes_eq : (projectWordDAG (W.appendCompound nd hcomp hwf)).nodes =
      (projectWordDAG W).nodes ++ [projectWordEntry eNew] := by
    simp [projectWordDAG, WordDAG.appendCompound, eNew]
  cases nd with
  | id | xGen | xInv | xSq => simp [WordNode.isCompound] at hcomp
  | inv w =>
    have hl : w < (projectWordDAG W).size := by rw [projectWordDAG_size]; exact hwf
    have hr : 0 < (projectWordDAG W).size := by
      rw [projectWordDAG_size]; unfold WordDAG.size; have := W.hBase; omega
    have hrcm : m.pieces + 1 ≤ (projectWordDAG W).pieceCount w + (projectWordDAG W).pieceCount 0 := by
      rw [hpc_eq w, hpc_eq 0, hp0]
      change (evalPAOfList W.entries w).inv.pieces + 1 ≤ _
      exact Nat.add_le_add_right (PAHomeo.pieces_inv_le _) 1
    have heq : projectWordDAG (W.appendCompound (.inv w) hcomp hwf) =
        (projectWordDAG W).appendCat w 0 m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong :=
      SemanticRopeDAG.ext hnodes_eq
    rw [heq]
    exact DAGExtension.consCat w 0 m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong (DAGExtension.nil _)
  | lift w =>
    have hl : w < (projectWordDAG W).size := by rw [projectWordDAG_size]; exact hwf
    have hr : 1 < (projectWordDAG W).size := by
      rw [projectWordDAG_size]; unfold WordDAG.size; have := W.hBase; omega
    have hrcm : m.pieces + 1 ≤ (projectWordDAG W).pieceCount w + (projectWordDAG W).pieceCount 1 := by
      rw [hpc_eq w, hpc_eq 1, hp1]
      change (evalPAOfList W.entries w).lift.pieces + 1 ≤ _
      have := PAHomeo.pieces_lift_le (evalPAOfList W.entries w); omega
    have heq : projectWordDAG (W.appendCompound (.lift w) hcomp hwf) =
        (projectWordDAG W).appendCat w 1 m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong :=
      SemanticRopeDAG.ext hnodes_eq
    rw [heq]
    exact DAGExtension.consCat w 1 m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong (DAGExtension.nil _)
  | xBridge ev w =>
    have hl : w < (projectWordDAG W).size := by rw [projectWordDAG_size]; exact hwf
    have hr : 3 < (projectWordDAG W).size := by
      rw [projectWordDAG_size]; unfold WordDAG.size; have := W.hBase; omega
    have hrcm : m.pieces + 1 ≤ (projectWordDAG W).pieceCount w + (projectWordDAG W).pieceCount 3 := by
      rw [hpc_eq w, hpc_eq 3, hp3]
      change (evalPAOfList W.entries w).xBridge.pieces + 1 ≤ _
      have := PAHomeo.pieces_xBridge_le (evalPAOfList W.entries w); omega
    have heq : projectWordDAG (W.appendCompound (.xBridge ev w) hcomp hwf) =
        (projectWordDAG W).appendCat w 3 m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong :=
      SemanticRopeDAG.ext hnodes_eq
    rw [heq]
    exact DAGExtension.consCat w 3 m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong (DAGExtension.nil _)
  | cat l r =>
    have hl : l < (projectWordDAG W).size := by rw [projectWordDAG_size]; exact hwf.1
    have hr : r < (projectWordDAG W).size := by rw [projectWordDAG_size]; exact hwf.2
    have hrcm : m.pieces + 1 ≤ (projectWordDAG W).pieceCount l + (projectWordDAG W).pieceCount r := by
      rw [hpc_eq l, hpc_eq r]
      change (PAHomeo.comp (evalPAOfList W.entries l) (evalPAOfList W.entries r)).pieces + 1 ≤ _
      exact PAHomeo.pieces_comp_rcm_zero _ _
    have heq : projectWordDAG (W.appendCompound (.cat l r) hcomp hwf) =
        (projectWordDAG W).appendCat l r m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong :=
      SemanticRopeDAG.ext hnodes_eq
    rw [heq]
    exact DAGExtension.consCat l r m hl hr hlaws.1 hrcm hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2 hcong (DAGExtension.nil _)

-- Safe bounded-allocation WordDAG builders (return `(W', idx)` with `≤ 1` allocation)
def WordDAG.safeInv (W : WordDAG) (w : Nat) : WordDAG × Nat :=
  if h : w < W.size then
    if w = 0 then (W, 0)
    else (W.appendCompound (.inv w) rfl h, W.size)
  else (W, 0)

def WordDAG.safeLift (W : WordDAG) (w : Nat) : WordDAG × Nat :=
  if h : w < W.size then
    if w = 0 then (W, 0)
    else (W.appendCompound (.lift w) rfl h, W.size)
  else (W, 0)

def WordDAG.safeXBridge (W : WordDAG) (ev w : Nat) : WordDAG × Nat :=
  if h : w < W.size then
    (W.appendCompound (.xBridge ev w) rfl h, W.size)
  else (W, 1)

def WordDAG.safeCat (W : WordDAG) (l r : Nat) : WordDAG × Nat :=
  if h : l < W.size ∧ r < W.size then
    if l = 0 then (W, r)
    else if r = 0 then (W, l)
    else (W.appendCompound (.cat l r) rfl h, W.size)
  else (W, 0)

theorem WordDAG.safeInv_spec (W : WordDAG) (w : Nat) :
    let res := W.safeInv w
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    ∃ k, k ≤ 1 ∧ DAGExtension k (projectWordDAG W) (projectWordDAG res.1) := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeInv
  split
  · rename_i hw
    split
    · exact ⟨Nat.le_refl _, by dsimp only; omega, 0, by omega, DAGExtension.nil _⟩
    · refine ⟨?_, ?_, 1, by omega, projectWordDAG_appendCompound_ext W (.inv w) rfl hw⟩
      · dsimp only; rw [WordDAG.appendCompound_size]; omega
      · dsimp only; rw [WordDAG.appendCompound_size]; omega
  · exact ⟨Nat.le_refl _, by dsimp only; omega, 0, by omega, DAGExtension.nil _⟩

theorem WordDAG.safeLift_spec (W : WordDAG) (w : Nat) :
    let res := W.safeLift w
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    ∃ k, k ≤ 1 ∧ DAGExtension k (projectWordDAG W) (projectWordDAG res.1) := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeLift
  split
  · rename_i hw
    split
    · exact ⟨Nat.le_refl _, by dsimp only; omega, 0, by omega, DAGExtension.nil _⟩
    · refine ⟨?_, ?_, 1, by omega, projectWordDAG_appendCompound_ext W (.lift w) rfl hw⟩
      · dsimp only; rw [WordDAG.appendCompound_size]; omega
      · dsimp only; rw [WordDAG.appendCompound_size]; omega
  · exact ⟨Nat.le_refl _, by dsimp only; omega, 0, by omega, DAGExtension.nil _⟩

theorem WordDAG.safeXBridge_spec (W : WordDAG) (ev w : Nat) :
    let res := W.safeXBridge ev w
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    ∃ k, k ≤ 1 ∧ DAGExtension k (projectWordDAG W) (projectWordDAG res.1) := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeXBridge
  split
  · rename_i hw
    refine ⟨?_, ?_, 1, by omega, projectWordDAG_appendCompound_ext W (.xBridge ev w) rfl hw⟩
    · dsimp only; rw [WordDAG.appendCompound_size]; omega
    · dsimp only; rw [WordDAG.appendCompound_size]; omega
  · exact ⟨Nat.le_refl _, by dsimp only; omega, 0, by omega, DAGExtension.nil _⟩

theorem WordDAG.safeCat_spec (W : WordDAG) (l r : Nat) :
    let res := W.safeCat l r
    W.size ≤ res.1.size ∧ res.2 < res.1.size ∧
    ∃ k, k ≤ 1 ∧ DAGExtension k (projectWordDAG W) (projectWordDAG res.1) := by
  have h4 : 4 ≤ W.size := W.hBase
  unfold WordDAG.safeCat
  split
  · rename_i hlr
    split
    · exact ⟨Nat.le_refl _, hlr.2, 0, by omega, DAGExtension.nil _⟩
    · split
      · exact ⟨Nat.le_refl _, hlr.1, 0, by omega, DAGExtension.nil _⟩
      · refine ⟨?_, ?_, 1, by omega, projectWordDAG_appendCompound_ext W (.cat l r) rfl hlr⟩
        · dsimp only; rw [WordDAG.appendCompound_size]; omega
        · dsimp only; rw [WordDAG.appendCompound_size]; omega
  · exact ⟨Nat.le_refl _, by dsimp only; omega, 0, by omega, DAGExtension.nil _⟩

/-! ### 2D. Concrete Port-Wired `OpNode`, `OpNet`, `translateOp`, `activePairs`, &
            Deterministic 25-Rule Beta-Free (`[w]X`) Local Rewiring `fireActivePair` -/

def WordDAGExtLe (budget : Nat) (W1 W2 : WordDAG) : Prop :=
  ∃ k, k ≤ budget ∧ DAGExtension k (projectWordDAG W1) (projectWordDAG W2)

theorem wordDAGExtLe_refl (W : WordDAG) (b : Nat) : WordDAGExtLe b W W :=
  ⟨0, Nat.zero_le b, DAGExtension.nil _⟩

theorem wordDAGExtLe_mono {b1 b2 : Nat} {W1 W2 : WordDAG} (h : b1 ≤ b2)
    (he : WordDAGExtLe b1 W1 W2) : WordDAGExtLe b2 W1 W2 := by
  rcases he with ⟨k, hk, hd⟩
  exact ⟨k, Nat.le_trans hk h, hd⟩

theorem wordDAGExtLe_trans {b1 b2 : Nat} {W1 W2 W3 : WordDAG}
    (h1 : WordDAGExtLe b1 W1 W2) (h2 : WordDAGExtLe b2 W2 W3) :
    WordDAGExtLe (b1 + b2) W1 W3 := by
  rcases h1 with ⟨k1, hk1, hd1⟩
  rcases h2 with ⟨k2, hk2, hd2⟩
  exact ⟨k1 + k2, Nat.add_le_add hk1 hk2, dagExtension_trans hd1 hd2⟩

/-- Build the shared shift table `X^{-2}, ..., X^{-(n+1)}` in `n` compound `cat` nodes. -/
def WordDAG.buildShiftChain : Nat → WordDAG
  | 0 => WordDAG.base
  | n + 1 =>
    let W := WordDAG.buildShiftChain n
    let prev : Nat := if n = 0 then 2 else 3 + n
    if h : prev < W.size ∧ 2 < W.size then
      W.appendCompound (.cat prev 2) rfl h
    else W

theorem WordDAG.buildShiftChain_size (n : Nat) : (WordDAG.buildShiftChain n).size = 4 + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold WordDAG.buildShiftChain
    dsimp only
    have hprev : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size := by
      rw [ih]; split <;> omega
    have h2 : 2 < (WordDAG.buildShiftChain n).size := by rw [ih]; omega
    have hcond : (if n = 0 then 2 else 3 + n) < (WordDAG.buildShiftChain n).size ∧
        2 < (WordDAG.buildShiftChain n).size := ⟨hprev, h2⟩
    simp only [hcond, and_self, ↓reduceDIte]
    rw [WordDAG.appendCompound_size, ih]; omega

def shiftIdx (n k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 2
  | m + 2 => if m < n then 4 + m else 0

theorem shiftIdx_lt (n k : Nat) : shiftIdx n k < (WordDAG.buildShiftChain n).size := by
  rw [WordDAG.buildShiftChain_size]
  cases k with
  | zero => simp [shiftIdx]; omega
  | succ k' =>
    cases k' with
    | zero => simp [shiftIdx]; omega
    | succ m =>
      unfold shiftIdx
      by_cases hm : m < n <;> simp [hm] <;> omega

inductive PortSlot where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  deriving DecidableEq, Repr

/-- Explicit connection at a node's port: target endpoint, `WordDAG` index `wordId`,
    and polarity orientation (`fwd = true` iff this port is `+` sending to `-`). -/
structure PortConn where
  target : PortEndpoint
  wordId : Nat
  fwd    : Bool
  deriving DecidableEq, Repr

/-- Concrete operational interaction-net node with explicit `port0, port1, port2` wiring,
    fan metadata (`fanId, fanWord`), and free-product reflection key `reflKey`. -/
structure OpNode where
  id      : Nat
  tag     : NodeTag
  port0   : Option PortConn
  port1   : Option PortConn
  port2   : Option PortConn
  fanId   : Nat
  fanWord : Nat
  reflKey : List Nat
  deriving DecidableEq, Repr

def PortConn.wordIn (sz : Nat) (c : PortConn) : Prop := c.wordId < sz

def optConnIn (sz : Nat) : Option PortConn → Prop
  | none => True
  | some c => c.wordId < sz

def OpNode.wordsIn (sz : Nat) (nd : OpNode) : Prop :=
  nd.fanWord < sz ∧ optConnIn sz nd.port0 ∧ optConnIn sz nd.port1 ∧ optConnIn sz nd.port2

theorem optConnIn_mono {sz1 sz2 : Nat} (h : sz1 ≤ sz2) {oc : Option PortConn}
    (hw : optConnIn sz1 oc) : optConnIn sz2 oc := by
  cases oc with
  | none => trivial
  | some c => exact Nat.lt_of_lt_of_le hw h

theorem OpNode.wordsIn_mono {sz1 sz2 : Nat} (h : sz1 ≤ sz2) {nd : OpNode}
    (hw : nd.wordsIn sz1) : nd.wordsIn sz2 :=
  ⟨Nat.lt_of_lt_of_le hw.1 h, optConnIn_mono h hw.2.1,
   optConnIn_mono h hw.2.2.1, optConnIn_mono h hw.2.2.2⟩

theorem OpNode.mk_zero_wordsIn {sz : Nat} (h0 : 0 < sz) (nid : Nat) (tag : NodeTag) :
    (OpNode.mk nid tag none none none 0 0 []).wordsIn sz :=
  ⟨h0, trivial, trivial, trivial⟩

def OpNode.getPort (nd : OpNode) : PortSlot → Option PortConn
  | .p0 => nd.port0
  | .p1 => nd.port1
  | .p2 => nd.port2

def OpNode.setPort (nd : OpNode) (slot : PortSlot) (c : Option PortConn) : OpNode :=
  match slot with
  | .p0 => { nd with port0 := c }
  | .p1 => { nd with port1 := c }
  | .p2 => { nd with port2 := c }

theorem OpNode.setPort_wordsIn {sz : Nat} {nd : OpNode} {slot : PortSlot} {c : Option PortConn}
    (hnd : nd.wordsIn sz) (hc : optConnIn sz c) : (nd.setPort slot c).wordsIn sz := by
  cases slot with
  | p0 => exact ⟨hnd.1, hc, hnd.2.2.1, hnd.2.2.2⟩
  | p1 => exact ⟨hnd.1, hnd.2.1, hc, hnd.2.2.2⟩
  | p2 => exact ⟨hnd.1, hnd.2.1, hnd.2.2.1, hc⟩

def findNode (nodes : List OpNode) (nid : Nat) : Option OpNode :=
  nodes.find? (fun nd => nd.id == nid)

theorem findNode_mem {nodes : List OpNode} {nid : Nat} {nd : OpNode}
    (h : findNode nodes nid = some nd) : nd ∈ nodes ∧ nd.id = nid := by
  unfold findNode at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, eq_of_beq hpred⟩

def setNodePort (nodes : List OpNode) (nid : Nat) (slot : PortSlot)
    (c : Option PortConn) : List OpNode :=
  nodes.map (fun nd => if nd.id == nid then nd.setPort slot c else nd)

theorem setNodePort_wordsIn {sz : Nat} {nodes : List OpNode} {nid : Nat} {slot : PortSlot}
    {c : Option PortConn} (hall : ∀ nd ∈ nodes, nd.wordsIn sz) (hc : optConnIn sz c) :
    ∀ nd ∈ setNodePort nodes nid slot c, nd.wordsIn sz := by
  intro nd hmem
  unfold setNodePort at hmem
  rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
  by_cases h : (x.id == nid) = true
  · simp only [h, ite_true]
    exact OpNode.setPort_wordsIn (hall x hx) hc
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hall x hx

/-- Connect a `+` endpoint `posEp` to a `-` endpoint `negEp` with wire `wId`. -/
def connectEndpoints (nodes : List OpNode) (posEp negEp : PortEndpoint) (wId : Nat) : List OpNode :=
  let nodes1 := match posEp with
    | .root => nodes
    | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)
  match negEp with
  | .root => nodes1
  | .node nid nslot => setNodePort nodes1 nid nslot (some ⟨posEp, wId, false⟩)

theorem connectEndpoints_wordsIn {sz : Nat} {nodes : List OpNode}
    {posEp negEp : PortEndpoint} {wId : Nat}
    (hall : ∀ nd ∈ nodes, nd.wordsIn sz) (hw : wId < sz) :
    ∀ nd ∈ connectEndpoints nodes posEp negEp wId, nd.wordsIn sz := by
  unfold connectEndpoints
  have h1 : ∀ (nd : OpNode), nd ∈ (match posEp with
      | .root => nodes
      | .node pid pslot => setNodePort nodes pid pslot (some ⟨negEp, wId, true⟩)) →
      nd.wordsIn sz := by
    cases posEp with
    | root => exact hall
    | node pid pslot => exact setNodePort_wordsIn hall (show optConnIn sz (some ⟨negEp, wId, true⟩) from hw)
  cases negEp with
  | root => exact h1
  | node nid nslot => exact setNodePort_wordsIn h1 (show optConnIn sz (some ⟨posEp, wId, false⟩) from hw)

def removeNodes (nodes : List OpNode) (id1 id2 : Nat) : List OpNode :=
  nodes.filter (fun nd => nd.id != id1 && nd.id != id2)

theorem removeNodes_wordsIn {sz : Nat} {nodes : List OpNode} {id1 id2 : Nat}
    (hall : ∀ nd ∈ nodes, nd.wordsIn sz) :
    ∀ nd ∈ removeNodes nodes id1 id2, nd.wordsIn sz := by
  intro nd hmem
  exact hall nd (List.mem_filter.mp hmem).1

/-- Concrete operational interaction-net state `OpNet`. -/
structure OpNet where
  nodes      : List OpNode
  words      : WordDAG
  nextId     : Nat
  nextFanId  : Nat
  eventClock : Nat
  hNodesWf   : ∀ nd ∈ nodes, nd.wordsIn words.size

/-- Genuine principal-to-principal active pair detected from explicit `port0` wiring. -/
structure ActivePair where
  posId  : Nat
  negId  : Nat
  rule   : Rule25
  wordId : Nat
  deriving DecidableEq, Repr

/-- Exact active-pair detector: finds every `(posNode, negNode)` whose principal ports
    `port0` are mutually wired (`posNode.port0 = some ⟨.node negId .p0, wId, true⟩` and
    `negNode.port0 = some ⟨.node posId .p0, _, _⟩`). -/
def activePairs (net : OpNet) : List ActivePair :=
  net.nodes.filterMap fun u =>
    match u.tag, u.port0 with
    | .posTag pt, some c =>
      if c.fwd then
        match c.target with
        | .node vid .p0 =>
          match findNode net.nodes vid with
          | some v =>
            match v.tag, v.port0 with
            | .negTag nt, some c' =>
              if c'.target == .node u.id .p0 then
                some ⟨u.id, v.id, ruleOfPair pt nt, c.wordId⟩
              else none
            | _, _ => none
          | none => none
        | _ => none
      else none
    | _, _ => none

theorem activePairs_sound (net : OpNet) {ap : ActivePair} (hmem : ap ∈ activePairs net) :
    ∃ (u v : OpNode) (c : PortConn),
      u ∈ net.nodes ∧ v ∈ net.nodes ∧
      u.id = ap.posId ∧ v.id = ap.negId ∧
      u.tag = .posTag (pairOfRule ap.rule).1 ∧
      v.tag = .negTag (pairOfRule ap.rule).2 ∧
      u.port0 = some c ∧ c.fwd = true ∧ c.target = .node v.id .p0 ∧ c.wordId = ap.wordId := by
  unfold activePairs at hmem
  rcases List.mem_filterMap.mp hmem with ⟨u, hu_mem, hu_some⟩
  cases htag : u.tag with
  | negTag _ => rw [htag] at hu_some; simp at hu_some
  | posTag pt =>
    rw [htag] at hu_some
    cases hp0 : u.port0 with
    | none => rw [hp0] at hu_some; simp at hu_some
    | some c =>
      rw [hp0] at hu_some
      dsimp only at hu_some
      cases hfwd : c.fwd with
      | false => rw [hfwd] at hu_some; simp at hu_some
      | true =>
        rw [hfwd] at hu_some; simp only [↓reduceIte] at hu_some
        cases htgt : c.target with
        | root => rw [htgt] at hu_some; simp at hu_some
        | node vid slot =>
          rw [htgt] at hu_some
          cases slot with
          | p1 => simp at hu_some
          | p2 => simp at hu_some
          | p0 =>
            dsimp only at hu_some
            cases hfv : findNode net.nodes vid with
            | none => rw [hfv] at hu_some; simp at hu_some
            | some v =>
              rw [hfv] at hu_some; dsimp only at hu_some
              cases hvtag : v.tag with
              | posTag _ => rw [hvtag] at hu_some; simp at hu_some
              | negTag nt =>
                rw [hvtag] at hu_some
                cases hvp0 : v.port0 with
                | none => rw [hvp0] at hu_some; simp at hu_some
                | some c' =>
                  rw [hvp0] at hu_some; dsimp only at hu_some
                  by_cases hback : (c'.target == PortEndpoint.node u.id PortSlot.p0) = true
                  · simp only [hback, ite_true] at hu_some
                    injection hu_some with hap
                    subst hap
                    rcases findNode_mem hfv with ⟨hv_mem, hvid⟩
                    have hpr := theorem_25rule_partition_audit.1 pt nt
                    refine ⟨u, v, c, hu_mem, hv_mem, rfl, rfl, ?_, ?_, hp0, hfwd, ?_, rfl⟩
                    · rw [hpr]; exact htag
                    · rw [hpr]; exact hvtag
                    · rw [hvid]; exact htgt
                  · simp only [hback, Bool.false_eq_true, ↓reduceIte] at hu_some; cases hu_some

-- -----------------------------------------------------------------------------
-- Concrete Port-Wired Closed-UTLC Compiler `translateOp : ClosedTerm → OpNet`
-- -----------------------------------------------------------------------------

inductive Plug where
  | port (ep : PortEndpoint) (wId : Nat)
  | var  (dbIdx : Nat)
  deriving DecidableEq, Repr

structure OpCompileState where
  nodes     : List OpNode
  nextId    : Nat
  nextFanId : Nat
  nShift    : Nat
  hWf       : ∀ nd ∈ nodes, nd.wordsIn (WordDAG.buildShiftChain nShift).size

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (fanId fanWord : Nat)
    (reflKey : List Nat) (hfw : fanWord < (WordDAG.buildShiftChain st.nShift).size) :
    OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, none, none, none, fanId, fanWord, reflKey⟩
  let st' : OpCompileState :=
    { nodes := nd :: st.nodes
      nextId := nid + 1
      nextFanId := if fanId = 0 then st.nextFanId else max st.nextFanId (fanId + 1)
      nShift := st.nShift
      hWf := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hfw, trivial, trivial, trivial⟩
        · exact st.hWf x hmem }
  (st', nid)

def OpCompileState.wire (st : OpCompileState) (posEp negEp : PortEndpoint) (wId : Nat)
    (hw : wId < (WordDAG.buildShiftChain st.nShift).size) : OpCompileState :=
  { st with
    nodes := connectEndpoints st.nodes posEp negEp wId
    hWf := connectEndpoints_wordsIn st.hWf hw }

/-- Build a binary tree of `dupNeg` fans fanning out from `srcEp` (`+`) to a non-empty list
    of variable use sites `uses : List (PortEndpoint × Nat)` (each `(targetNegPort, shiftDepth)`). -/
def wireVarUses (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) :
    OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0 0 [] (by rw [WordDAG.buildShiftChain_size]; omega)
    st1.wire srcEp (.node eid .p0) 0 (by rw [WordDAG.buildShiftChain_size]; omega)
  | [(ep, k)] =>
    st.wire srcEp ep (shiftIdx st.nShift k) (shiftIdx_lt st.nShift k)
  | (ep1, k1) :: rest =>
    let fid := st.nextFanId
    let (st1, dupId) := st.addNode (.negTag .dupNeg) fid 0 [fid] (by rw [WordDAG.buildShiftChain_size]; omega)
    let st2 := st1.wire srcEp (.node dupId .p0) 0 (by rw [WordDAG.buildShiftChain_size]; omega)
    let st3 := st2.wire (.node dupId .p1) ep1 (shiftIdx st2.nShift k1) (shiftIdx_lt st2.nShift k1)
    wireVarUses (.node dupId .p2) rest st3

theorem wireVarUses_nShift (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) :
    (wireVarUses srcEp uses st).nShift = st.nShift := by
  induction uses generalizing srcEp st with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons u2 rest2 =>
      unfold wireVarUses
      dsimp only
      exact ih _ _

/-- Structural post-order UTLC-to-`OpNet` compiler (`compileOpRec`). -/
def compileOpRec (t : UTLC) (st : OpCompileState) :
    Plug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0 0 [] (by rw [WordDAG.buildShiftChain_size]; omega)
    let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep w =>
        let wSafe := if h : w < (WordDAG.buildShiftChain st2.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st2.nShift).size := by
          dsimp [wSafe]; split
          · assumption
          · rw [WordDAG.buildShiftChain_size]; omega
        (bodyEnv, st2.wire ep (.node lid .p2) wSafe hw)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses : List (PortEndpoint × Nat) :=
      envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv : List (Nat × PortEndpoint × Nat) :=
      envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUses (.node lid .p1) boundUses st3
    (.port (.node lid .p0) 0, freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0 0 [] (by rw [WordDAG.buildShiftChain_size]; omega)
    let (fnPlug, fnEnv, st2) := compileOpRec fn st1
    let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep w =>
        let wSafe := if h : w < (WordDAG.buildShiftChain st3.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st3.nShift).size := by
          dsimp [wSafe]; split
          · assumption
          · rw [WordDAG.buildShiftChain_size]; omega
        (fnEnv, st3.wire ep (.node aid .p0) wSafe hw)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep w =>
        let wSafe := if h : w < (WordDAG.buildShiftChain st4.nShift).size then w else 0
        let hw : wSafe < (WordDAG.buildShiftChain st4.nShift).size := by
          dsimp [wSafe]; split
          · assumption
          · rw [WordDAG.buildShiftChain_size]; omega
        (argEnv, st4.wire ep (.node aid .p1) wSafe hw)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2) 0, env1 ++ env2, st5)

theorem compileOpRec_nShift (t : UTLC) (st : OpCompileState) :
    (compileOpRec t st).2.2.nShift = st.nShift := by
  induction t generalizing st with
  | var _ => rfl
  | lam body ih =>
    unfold compileOpRec
    dsimp only
    rw [wireVarUses_nShift]
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have hbody := ih (st.addNode (.posTag .lam) 0 0 [] h0).1
    cases (compileOpRec body (st.addNode (.posTag .lam) 0 0 [] h0).1).1 with
    | port _ _ => exact hbody
    | var _ => exact hbody
  | app fn arg ihf iha =>
    unfold compileOpRec
    dsimp only
    have h0 : 0 < (WordDAG.buildShiftChain st.nShift).size := by rw [WordDAG.buildShiftChain_size]; omega
    have h1 := ihf (st.addNode (.negTag .app) 0 0 [] h0).1
    have h2 := iha (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2
    cases (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).1 <;>
      cases (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0 0 [] h0).1).2.2).1 <;>
      simpa [OpCompileState.wire] using h2.trans h1

/-- **Genuine Port-Wired Closed-UTLC Compiler `translateOp : ClosedTerm → OpNet`**.
    Compiles any closed UTLC term `ct` into a genuinely wired `OpNet` with shared shift table
    `WordDAG.buildShiftChain ct.term.size` (size `ct.term.size + 4`)! -/
def translateOp (ct : ClosedTerm) : OpNet :=
  let n := ct.term.size
  let st0 : OpCompileState := ⟨[], 0, 1, n, fun _ h => by cases h⟩
  let res := compileOpRec ct.term st0
  let st1 := res.2.2
  have hn : st1.nShift = n := compileOpRec_nShift ct.term st0
  let stFinal : OpCompileState := match res.1 with
    | .port ep w =>
      let wSafe := if _ : w < (WordDAG.buildShiftChain st1.nShift).size then w else 0
      let hw : wSafe < (WordDAG.buildShiftChain st1.nShift).size := by
        dsimp [wSafe]; split
        · assumption
        · rw [WordDAG.buildShiftChain_size]; omega
      st1.wire ep .root wSafe hw
    | .var _ => st1
  have hnF : stFinal.nShift = n := by
    cases h : res.1 with
    | port ep w => simp only [stFinal, h, OpCompileState.wire]; exact hn
    | var k => simp only [stFinal, h]; exact hn
  { nodes := stFinal.nodes
    words := WordDAG.buildShiftChain n
    nextId := stFinal.nextId
    nextFanId := stFinal.nextFanId
    eventClock := 0
    hNodesWf := by
      intro nd hnd
      have h := stFinal.hWf nd hnd
      rwa [hnF] at h }

theorem translateOp_words_size (ct : ClosedTerm) :
    (translateOp ct).words.size = ct.term.size + 4 := by
  unfold translateOp
  dsimp only
  rw [WordDAG.buildShiftChain_size]; omega

-- -----------------------------------------------------------------------------
-- Deterministic Local Rewiring `fireActivePair : OpNet → ActivePair → OpNet`
-- Covering ALL 25 Polarized Rules (`9 ERA + 11 DEMAND + 5 Splicing`) with
-- Beta-Free `[w]X` on `lam_app` and Exact `evalPt` + Reflection Keys on `dupPos_dupNeg`!
-- -----------------------------------------------------------------------------

/-- Helper: extract target endpoint and wordId of an auxiliary port (defaulting safely to `(.root, 0)`). -/
def auxConn (nd : OpNode) (slot : PortSlot) : PortEndpoint × Nat :=
  match nd.getPort slot with
  | some c => (c.target, c.wordId)
  | none   => (.root, 0)

theorem auxConn_word_lt {sz : Nat} {nd : OpNode} (hnd : nd.wordsIn sz) (h4 : 4 ≤ sz)
    (slot : PortSlot) : (auxConn nd slot).2 < sz := by
  unfold auxConn OpNode.getPort
  cases slot with
  | p0 =>
    have h := hnd.2.1
    cases hc : nd.port0 with
    | none => dsimp only; omega
    | some c => rw [hc] at h; exact h
  | p1 =>
    have h := hnd.2.2.1
    cases hc : nd.port1 with
    | none => dsimp only; omega
    | some c => rw [hc] at h; exact h
  | p2 =>
    have h := hnd.2.2.2
    cases hc : nd.port2 with
    | none => dsimp only; omega
    | some c => rw [hc] at h; exact h

/-- Handler 1 (`9 ERA` rules, `0` WordDAG allocs): erase partner's auxiliary ports with fresh erasers. -/
def fireEra (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have hbase : ∀ nd ∈ baseNodes, nd.wordsIn s.words.size := removeNodes_wordsIn s.hNodesWf
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have h0s : 0 < s.words.size := by omega
  have huw : u.wordsIn s.words.size := s.hNodesWf u hu
  have hvw : v.wordsIn s.words.size := s.hNodesWf v hv
  match u.tag, v.tag with
  | .posTag .eraPos, .negTag nt =>
    match nt with
    | .eraNeg =>
      { s with nodes := baseNodes, eventClock := s.eventClock + 1, hNodesWf := hbase }
    | .frc | .nfrcNeg =>
      let c1 := auxConn v .p1
      let eid := s.nextId
      let eraNd : OpNode := ⟨eid, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nodes1 := connectEndpoints (eraNd :: baseNodes) (.node eid .p0) c1.1 c1.2
      { nodes := nodes1, words := s.words, nextId := eid + 1, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hm
          · exact OpNode.mk_zero_wordsIn h0s _ _
          · exact hbase x hm) (auxConn_word_lt hvw h4 .p1) }
    | .app =>
      let c1 := auxConn v .p1
      let c2 := auxConn v .p2
      let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1
        · exact OpNode.mk_zero_wordsIn h0s _ _
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact OpNode.mk_zero_wordsIn h0s _ _
          · exact hbase x h2
      let nodes1 := connectEndpoints nodes0 c1.1 (.node e1 .p0) c1.2
      let nodes2 := connectEndpoints nodes1 (.node e2 .p0) c2.1 c2.2
      { nodes := nodes2, words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt hvw h4 .p1))
          (auxConn_word_lt hvw h4 .p2) }
    | .dupNeg =>
      let c1 := auxConn v .p1
      let c2 := auxConn v .p2
      let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1
        · exact OpNode.mk_zero_wordsIn h0s _ _
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact OpNode.mk_zero_wordsIn h0s _ _
          · exact hbase x h2
      let nodes1 := connectEndpoints nodes0 (.node e1 .p0) c1.1 c1.2
      let nodes2 := connectEndpoints nodes1 (.node e2 .p0) c2.1 c2.2
      { nodes := nodes2, words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt hvw h4 .p1))
          (auxConn_word_lt hvw h4 .p2) }
  | .posTag pt, .negTag .eraNeg =>
    match pt with
    | .eraPos =>
      { s with nodes := baseNodes, eventClock := s.eventClock + 1, hNodesWf := hbase }
    | .nfrcPos =>
      let c1 := auxConn u .p1
      let eid := s.nextId
      let eraNd : OpNode := ⟨eid, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nodes1 := connectEndpoints (eraNd :: baseNodes) c1.1 (.node eid .p0) c1.2
      { nodes := nodes1, words := s.words, nextId := eid + 1, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hm
          · exact OpNode.mk_zero_wordsIn h0s _ _
          · exact hbase x hm) (auxConn_word_lt huw h4 .p1) }
    | .lam | .lapp =>
      let c1 := auxConn u .p1
      let c2 := auxConn u .p2
      let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .posTag .eraPos, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1
        · exact OpNode.mk_zero_wordsIn h0s _ _
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact OpNode.mk_zero_wordsIn h0s _ _
          · exact hbase x h2
      let nodes1 := connectEndpoints nodes0 (.node e1 .p0) c1.1 c1.2
      let nodes2 := connectEndpoints nodes1 c2.1 (.node e2 .p0) c2.2
      { nodes := nodes2, words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt huw h4 .p1))
          (auxConn_word_lt huw h4 .p2) }
    | .dupPos =>
      let c1 := auxConn u .p1
      let c2 := auxConn u .p2
      let e1 := s.nextId; let e2 := s.nextId + 1
      let nd1 : OpNode := ⟨e1, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nd2 : OpNode := ⟨e2, .negTag .eraNeg, none, none, none, 0, 0, []⟩
      let nodes0 := nd1 :: nd2 :: baseNodes
      have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | h1
        · exact OpNode.mk_zero_wordsIn h0s _ _
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact OpNode.mk_zero_wordsIn h0s _ _
          · exact hbase x h2
      let nodes1 := connectEndpoints nodes0 c1.1 (.node e1 .p0) c1.2
      let nodes2 := connectEndpoints nodes1 c2.1 (.node e2 .p0) c2.2
      { nodes := nodes2, words := s.words, nextId := s.nextId + 2, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn (connectEndpoints_wordsIn h0 (auxConn_word_lt huw h4 .p1))
          (auxConn_word_lt huw h4 .p2) }
  | _, _ => s

theorem fireEra_words_eq (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) :
    (fireEra s u v hu hv).words = s.words := by
  unfold fireEra
  dsimp only
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

/-- Handler 2 (`lapp_app`, `lapp_frc`, `lapp_nfrcNeg`: 3 lazy-app demand rules, `0` WordDAG allocs):
    unwraps the lazy `lapp` wrapper and forwards the existing auxiliary wires without new words. -/
def fireLappDemand (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have hbase : ∀ nd ∈ baseNodes, nd.wordsIn s.words.size := removeNodes_wordsIn s.hNodesWf
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have h0s : 0 < s.words.size := by omega
  have huw : u.wordsIn s.words.size := s.hNodesWf u hu
  have hvw : v.wordsIn s.words.size := s.hNodesWf v hv
  let cu1 := auxConn u .p1
  let cu2 := auxConn u .p2
  let cv1 := auxConn v .p1
  let cv2 := auxConn v .p2
  let nid := s.nextId
  let appNd : OpNode := ⟨nid, .negTag .app, none, none, none, 0, 0, []⟩
  let nodes0 := appNd :: baseNodes
  have h0 : ∀ x ∈ nodes0, x.wordsIn s.words.size := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm
    · exact OpNode.mk_zero_wordsIn h0s _ _
    · exact hbase x hm
  let nodes1 := connectEndpoints nodes0 cu2.1 (.node nid .p0) cu2.2
  let nodes2 := connectEndpoints nodes1 cv1.1 (.node nid .p1) cv1.2
  let nodes3 := connectEndpoints nodes2 (.node nid .p2) (if v.tag == .negTag .app then cv2.1 else cu1.1)
    (if v.tag == .negTag .app then cv2.2 else cu1.2)
  have hw3 : (if v.tag == .negTag .app then cv2.2 else cu1.2) < s.words.size := by
    split
    · exact auxConn_word_lt hvw h4 .p2
    · exact auxConn_word_lt huw h4 .p1
  { nodes := nodes3, words := s.words, nextId := nid + 1, nextFanId := s.nextFanId,
    eventClock := s.eventClock + 1,
    hNodesWf := connectEndpoints_wordsIn
      (connectEndpoints_wordsIn
        (connectEndpoints_wordsIn h0 (auxConn_word_lt huw h4 .p2))
        (auxConn_word_lt hvw h4 .p1)) hw3 }

theorem fireLappDemand_words_eq (s : OpNet) (u v : OpNode) (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) :
    (fireLappDemand s u v hu hv).words = s.words := rfl

/-- Handler 3 (ALL 7 single-cat `DEMAND` rules: `lam_frc`, `lam_nfrcNeg`, `nfrcPos_app`,
    `nfrcPos_frc`, `nfrcPos_dupNeg`, `dupPos_frc`, `dupPos_nfrcNeg`; `≤ 1` WordDAG alloc). -/
def fireSingleDemand (s : OpNet) (u v : OpNode) (wId : Nat)
    (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have huw : u.wordsIn s.words.size := s.hNodesWf u hu
  have hvw : v.wordsIn s.words.size := s.hNodesWf v hv
  match u.tag with
  | .posTag .nfrcPos =>
    let cu1 := auxConn u .p1
    let r1 := s.words.safeCat cu1.2 wId
    let W1 := r1.1; let wNew := r1.2
    have hspec := s.words.safeCat_spec cu1.2 wId
    have hbase1 : ∀ x ∈ baseNodes, x.wordsIn W1.size := fun x hx =>
      OpNode.wordsIn_mono hspec.1 (removeNodes_wordsIn s.hNodesWf x hx)
    have h41 : 4 ≤ W1.size := Nat.le_trans h4 hspec.1
    have h01 : 0 < W1.size := by omega
    let nid := s.nextId; let h1 := s.nextId + 1; let h2 := s.nextId + 2
    let vCopy : OpNode := ⟨nid, v.tag, none, none, none, v.fanId, v.fanWord, v.reflKey⟩
    have hvCopyWf : vCopy.wordsIn W1.size :=
      ⟨Nat.lt_of_lt_of_le hvw.1 hspec.1, trivial, trivial, trivial⟩
    let cv1 := auxConn v .p1
    let cv2 := auxConn v .p2
    have hwv1 : cv1.2 < W1.size := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p1) hspec.1
    have hwv2 : cv2.2 < W1.size := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p2) hspec.1
    let nodesA := match v.tag with
      | .negTag .frc =>
        let wNd : OpNode := ⟨h1, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let ns0 := vCopy :: wNd :: baseNodes
        let ns1 := connectEndpoints ns0 cu1.1 (.node nid .p0) wNew
        let ns2 := connectEndpoints ns1 (.node nid .p1) (.node h1 .p0) 0
        connectEndpoints ns2 (.node h1 .p1) cv1.1 cv1.2
      | .negTag .app =>
        let wNd1 : OpNode := ⟨h1, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let ns0 := vCopy :: wNd1 :: wNd2 :: baseNodes
        let ns1 := connectEndpoints ns0 cu1.1 (.node nid .p0) wNew
        let ns2 := connectEndpoints ns1 cv1.1 (.node h1 .p1) cv1.2
        let ns3 := connectEndpoints ns2 (.node h1 .p0) (.node nid .p1) 0
        let ns4 := connectEndpoints ns3 (.node nid .p2) (.node h2 .p0) 0
        connectEndpoints ns4 (.node h2 .p1) cv2.1 cv2.2
      | _ =>
        let wNd1 : OpNode := ⟨h1, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let ns0 := vCopy :: wNd1 :: wNd2 :: baseNodes
        let ns1 := connectEndpoints ns0 cu1.1 (.node nid .p0) wNew
        let ns2 := connectEndpoints ns1 (.node nid .p1) (.node h1 .p0) 0
        let ns3 := connectEndpoints ns2 (.node h1 .p1) cv1.1 cv1.2
        let ns4 := connectEndpoints ns3 (.node nid .p2) (.node h2 .p0) 0
        connectEndpoints ns4 (.node h2 .p1) cv2.1 cv2.2
    { nodes := nodesA, words := W1, nextId := s.nextId + 3, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf := by
        dsimp only [nodesA]
        split
        · apply connectEndpoints_wordsIn _ hwv1
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hspec.2.1
          intro x hx; rcases List.mem_cons.mp hx with rfl | h1'
          · exact hvCopyWf
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact OpNode.mk_zero_wordsIn h01 _ _
            · exact hbase1 x h2'
        · apply connectEndpoints_wordsIn _ hwv2
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hwv1
          apply connectEndpoints_wordsIn _ hspec.2.1
          intro x hx; rcases List.mem_cons.mp hx with rfl | h1'
          · exact hvCopyWf
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact OpNode.mk_zero_wordsIn h01 _ _
            · rcases List.mem_cons.mp h2' with rfl | h3'
              · exact OpNode.mk_zero_wordsIn h01 _ _
              · exact hbase1 x h3'
        · apply connectEndpoints_wordsIn _ hwv2
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hwv1
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hspec.2.1
          intro x hx; rcases List.mem_cons.mp hx with rfl | h1'
          · exact hvCopyWf
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact OpNode.mk_zero_wordsIn h01 _ _
            · rcases List.mem_cons.mp h2' with rfl | h3'
              · exact OpNode.mk_zero_wordsIn h01 _ _
              · exact hbase1 x h3' }
  | _ =>
    let cv1 := auxConn v .p1
    let r1 := s.words.safeCat wId cv1.2
    let W1 := r1.1; let wNew := r1.2
    have hspec := s.words.safeCat_spec wId cv1.2
    have hbase1 : ∀ x ∈ baseNodes, x.wordsIn W1.size := fun x hx =>
      OpNode.wordsIn_mono hspec.1 (removeNodes_wordsIn s.hNodesWf x hx)
    have h41 : 4 ≤ W1.size := Nat.le_trans h4 hspec.1
    have h01 : 0 < W1.size := by omega
    let nid := s.nextId; let h1 := s.nextId + 1; let h2 := s.nextId + 2
    let uCopy : OpNode := ⟨nid, u.tag, none, none, none, u.fanId, u.fanWord, u.reflKey⟩
    have huCopyWf : uCopy.wordsIn W1.size :=
      ⟨Nat.lt_of_lt_of_le huw.1 hspec.1, trivial, trivial, trivial⟩
    let cu1 := auxConn u .p1
    let cu2 := auxConn u .p2
    have hwu1 : cu1.2 < W1.size := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p1) hspec.1
    have hwu2 : cu2.2 < W1.size := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p2) hspec.1
    let nodesA := match u.tag with
      | .posTag .lam =>
        let wNd1 : OpNode := ⟨h1, .negTag .nfrcNeg, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        let ns0 := uCopy :: wNd1 :: wNd2 :: baseNodes
        let ns1 := connectEndpoints ns0 (.node nid .p0) cv1.1 wNew
        let ns2 := connectEndpoints ns1 (.node nid .p1) (.node h1 .p0) 0
        let ns3 := connectEndpoints ns2 (.node h1 .p1) cu1.1 cu1.2
        let ns4 := connectEndpoints ns3 cu2.1 (.node h2 .p1) cu2.2
        connectEndpoints ns4 (.node h2 .p0) (.node nid .p2) 0
      | _ =>
        let wNd1 : OpNode := ⟨h1, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        let wNd2 : OpNode := ⟨h2, .posTag .nfrcPos, none, none, none, 0, 0, []⟩
        let ns0 := uCopy :: wNd1 :: wNd2 :: baseNodes
        let ns1 := connectEndpoints ns0 (.node nid .p0) cv1.1 wNew
        let ns2 := connectEndpoints ns1 cu1.1 (.node h1 .p1) cu1.2
        let ns3 := connectEndpoints ns2 (.node h1 .p0) (.node nid .p1) 0
        let ns4 := connectEndpoints ns3 cu2.1 (.node h2 .p1) cu2.2
        connectEndpoints ns4 (.node h2 .p0) (.node nid .p2) 0
    { nodes := nodesA, words := W1, nextId := s.nextId + 3, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf := by
        dsimp only [nodesA]
        split
        · apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hwu2
          apply connectEndpoints_wordsIn _ hwu1
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hspec.2.1
          intro x hx; rcases List.mem_cons.mp hx with rfl | h1'
          · exact huCopyWf
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact OpNode.mk_zero_wordsIn h01 _ _
            · rcases List.mem_cons.mp h2' with rfl | h3'
              · exact OpNode.mk_zero_wordsIn h01 _ _
              · exact hbase1 x h3'
        · apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hwu2
          apply connectEndpoints_wordsIn _ h01
          apply connectEndpoints_wordsIn _ hwu1
          apply connectEndpoints_wordsIn _ hspec.2.1
          intro x hx; rcases List.mem_cons.mp hx with rfl | h1'
          · exact huCopyWf
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact OpNode.mk_zero_wordsIn h01 _ _
            · rcases List.mem_cons.mp h2' with rfl | h3'
              · exact OpNode.mk_zero_wordsIn h01 _ _
              · exact hbase1 x h3' }

theorem fireSingleDemand_ext (s : OpNet) (u v : OpNode) (wId : Nat)
    (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) :
    WordDAGExtLe 1 s.words (fireSingleDemand s u v wId hu hv).words := by
  unfold fireSingleDemand
  dsimp only
  split
  · exact (s.words.safeCat_spec (auxConn u .p1).2 wId).2.2
  · exact (s.words.safeCat_spec wId (auxConn v .p1).2).2.2

/-- Handler 4 (`nfrcPos_nfrcNeg`: annihilation of `H` and `K`, `≤ 2` WordDAG allocs). -/
def fireNfrcAnn (s : OpNet) (u v : OpNode) (wId : Nat) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  let cu1 := auxConn u .p1
  let cv1 := auxConn v .p1
  let r1 := s.words.safeCat cu1.2 wId
  let r2 := r1.1.safeCat r1.2 cv1.2
  have h1 := s.words.safeCat_spec cu1.2 wId
  have h2 := r1.1.safeCat_spec r1.2 cv1.2
  have hbase2 : ∀ x ∈ baseNodes, x.wordsIn r2.1.size := fun x hx =>
    OpNode.wordsIn_mono (Nat.le_trans h1.1 h2.1) (removeNodes_wordsIn s.hNodesWf x hx)
  let nodes' :=
    if cu1.1 == .node v.id .p1 then baseNodes
    else connectEndpoints baseNodes cu1.1 cv1.1 r2.2
  { nodes := nodes', words := r2.1, nextId := s.nextId, nextFanId := s.nextFanId,
    eventClock := s.eventClock + 1,
    hNodesWf := by
      dsimp only [nodes']
      split
      · exact hbase2
      · exact connectEndpoints_wordsIn hbase2 h2.2.1 }

theorem fireNfrcAnn_ext (s : OpNet) (u v : OpNode) (wId : Nat) :
    WordDAGExtLe 2 s.words (fireNfrcAnn s u v wId).words := by
  unfold fireNfrcAnn
  exact wordDAGExtLe_trans
    (s.words.safeCat_spec (auxConn u .p1).2 wId).2.2
    ((s.words.safeCat (auxConn u .p1).2 wId).1.safeCat_spec
      (s.words.safeCat (auxConn u .p1).2 wId).2 (auxConn v .p1).2).2.2

/-- Handler 5 (`lam_app` / `beta` with **`cdd102` BETA-FREE `[w]X` RULE**, `≤ 6 ≤ 7` WordDAG allocs). -/
def fireBeta (s : OpNet) (u v : OpNode) (wId : Nat) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  let cVar := auxConn u .p1
  let cBody := auxConn u .p2
  let cArg := auxConn v .p1
  let cRes := auxConn v .p2
  let r1 := s.words.safeXBridge s.eventClock wId
  let r2 := r1.1.safeInv r1.2
  have h1 := s.words.safeXBridge_spec s.eventClock wId
  have h2 := r1.1.safeInv_spec r1.2
  let uSelfLoop := (cVar.1 == .node u.id .p2)
  let vSelfLoop := (cRes.1 == .node v.id .p1)
  if uSelfLoop && vSelfLoop then
    { nodes := baseNodes, words := r2.1, nextId := s.nextId, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf := fun x hx => OpNode.wordsIn_mono (Nat.le_trans h1.1 h2.1) (removeNodes_wordsIn s.hNodesWf x hx) }
  else if uSelfLoop then
    let r3 := r2.1.safeCat cArg.2 r2.2
    let r4 := r3.1.safeCat r3.2 cVar.2
    let r5 := r4.1.safeCat r4.2 r1.2
    let r6 := r5.1.safeCat r5.2 cRes.2
    have h3 := r2.1.safeCat_spec cArg.2 r2.2
    have h4 := r3.1.safeCat_spec r3.2 cVar.2
    have h5 := r4.1.safeCat_spec r4.2 r1.2
    have h6 := r5.1.safeCat_spec r5.2 cRes.2
    have hsz : s.words.size ≤ r6.1.size :=
      Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
    let nodes' := connectEndpoints baseNodes cArg.1 cRes.1 r6.2
    { nodes := nodes', words := r6.1, nextId := s.nextId, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn
        (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h6.2.1 }
  else if vSelfLoop then
    let r3 := r2.1.safeCat cBody.2 r1.2
    let r4 := r3.1.safeCat r3.2 cRes.2
    let r5 := r4.1.safeCat r4.2 r2.2
    let r6 := r5.1.safeCat r5.2 cVar.2
    have h3 := r2.1.safeCat_spec cBody.2 r1.2
    have h4 := r3.1.safeCat_spec r3.2 cRes.2
    have h5 := r4.1.safeCat_spec r4.2 r2.2
    have h6 := r5.1.safeCat_spec r5.2 cVar.2
    have hsz : s.words.size ≤ r6.1.size :=
      Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
    let nodes' := connectEndpoints baseNodes cBody.1 cVar.1 r6.2
    { nodes := nodes', words := r6.1, nextId := s.nextId, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn
        (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h6.2.1 }
  else
    let r3 := r2.1.safeCat cArg.2 r2.2
    let r4 := r3.1.safeCat r3.2 cVar.2
    let r5 := r4.1.safeCat cBody.2 r1.2
    let r6 := r5.1.safeCat r5.2 cRes.2
    have h3 := r2.1.safeCat_spec cArg.2 r2.2
    have h4 := r3.1.safeCat_spec r3.2 cVar.2
    have h5 := r4.1.safeCat_spec cBody.2 r1.2
    have h6 := r5.1.safeCat_spec r5.2 cRes.2
    have hsz : s.words.size ≤ r6.1.size :=
      Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
    have hwAV_lt : r4.2 < r6.1.size := Nat.lt_of_lt_of_le h4.2.1 (Nat.le_trans h5.1 h6.1)
    let nodes1 := connectEndpoints baseNodes cArg.1 cVar.1 r4.2
    let nodes2 := connectEndpoints nodes1 cBody.1 cRes.1 r6.2
    { nodes := nodes2, words := r6.1, nextId := s.nextId, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf := connectEndpoints_wordsIn
        (connectEndpoints_wordsIn
          (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx))
          hwAV_lt)
        h6.2.1 }

theorem fireBeta_ext (s : OpNet) (u v : OpNode) (wId : Nat) :
    WordDAGExtLe 7 s.words (fireBeta s u v wId).words := by
  unfold fireBeta
  dsimp only
  have h1 := (s.words.safeXBridge_spec s.eventClock wId).2.2
  have h2 := ((s.words.safeXBridge s.eventClock wId).1.safeInv_spec (s.words.safeXBridge s.eventClock wId).2).2.2
  have h12 : WordDAGExtLe 2 s.words _ := wordDAGExtLe_trans h1 h2
  by_cases hc1 : (((auxConn u .p1).1 == .node u.id .p2) && ((auxConn v .p2).1 == .node v.id .p1)) = true
  · simp only [hc1, ite_true]
    exact wordDAGExtLe_mono (by omega) h12
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : ((auxConn u .p1).1 == .node u.id .p2) = true
    · simp only [hc2, ite_true]
      exact wordDAGExtLe_mono (by omega) (wordDAGExtLe_trans h12
        (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
          (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
            (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2))))
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
      by_cases hc3 : ((auxConn v .p2).1 == .node v.id .p1) = true
      · simp only [hc3, ite_true]
        exact wordDAGExtLe_mono (by omega) (wordDAGExtLe_trans h12
          (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
            (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
              (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2))))
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
        exact wordDAGExtLe_mono (by omega) (wordDAGExtLe_trans h12
          (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
            (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
              (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2))))

/-- Handler 6 (`dupPos_dupNeg`: exact Thompson-`F` point comparison `evalPt` deciding `dup_ann` vs
    `dup_comm`, updating free-product reflection keys `H → L, HLH`, `≤ 5` WordDAG allocs!). -/
def fireDupDup (s : OpNet) (u v : OpNode) (wId : Nat)
    (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have huw : u.wordsIn s.words.size := s.hNodesWf u hu
  have hvw : v.wordsIn s.words.size := s.hNodesWf v hv
  let cp1 := auxConn u .p1
  let cp2 := auxConn u .p2
  let cn1 := auxConn v .p1
  let cn2 := auxConn v .p2
  let ptP := (PAHomeo.comp (s.words.paOf u.fanWord) (s.words.paOf wId)).evalPt DyadPos.one
  let ptN := (s.words.paOf v.fanWord).evalPt DyadPos.one
  match DyadPos.cmp ptP ptN with
  | .eq =>
    let cross12 := (cn1.1 == .node u.id .p2)
    let cross21 := (cn2.1 == .node u.id .p1)
    if cross12 && cross21 then
      { nodes := baseNodes, words := s.words, nextId := s.nextId, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1, hNodesWf := removeNodes_wordsIn s.hNodesWf }
    else if cross12 then
      let r1 := s.words.safeCat cp1.2 wId
      let r2 := r1.1.safeCat r1.2 cn1.2
      let r3 := r2.1.safeCat r2.2 wId
      let r4 := r3.1.safeCat r3.2 cn2.2
      have h1 := s.words.safeCat_spec cp1.2 wId
      have h2 := r1.1.safeCat_spec r1.2 cn1.2
      have h3 := r2.1.safeCat_spec r2.2 wId
      have h4' := r3.1.safeCat_spec r3.2 cn2.2
      have hsz : s.words.size ≤ r4.1.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
      let nodes' := connectEndpoints baseNodes cp1.1 cn2.1 r4.2
      { nodes := nodes', words := r4.1, nextId := s.nextId, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn
          (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h4'.2.1 }
    else if cross21 then
      let r1 := s.words.safeCat cp2.2 wId
      let r2 := r1.1.safeCat r1.2 cn2.2
      let r3 := r2.1.safeCat r2.2 wId
      let r4 := r3.1.safeCat r3.2 cn1.2
      have h1 := s.words.safeCat_spec cp2.2 wId
      have h2 := r1.1.safeCat_spec r1.2 cn2.2
      have h3 := r2.1.safeCat_spec r2.2 wId
      have h4' := r3.1.safeCat_spec r3.2 cn1.2
      have hsz : s.words.size ≤ r4.1.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
      let nodes' := connectEndpoints baseNodes cp2.1 cn1.1 r4.2
      { nodes := nodes', words := r4.1, nextId := s.nextId, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn
          (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx)) h4'.2.1 }
    else
      let r1 := s.words.safeCat cp1.2 wId
      let r2 := r1.1.safeCat r1.2 cn1.2
      let r3 := r2.1.safeCat cp2.2 wId
      let r4 := r3.1.safeCat r3.2 cn2.2
      have h1 := s.words.safeCat_spec cp1.2 wId
      have h2 := r1.1.safeCat_spec r1.2 cn1.2
      have h3 := r2.1.safeCat_spec cp2.2 wId
      have h4' := r3.1.safeCat_spec r3.2 cn2.2
      have hsz : s.words.size ≤ r4.1.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4'.1))
      have hw1_lt : r2.2 < r4.1.size := Nat.lt_of_lt_of_le h2.2.1 (Nat.le_trans h3.1 h4'.1)
      let nodes1 := connectEndpoints baseNodes cp1.1 cn1.1 r2.2
      let nodes2 := connectEndpoints nodes1 cp2.1 cn2.1 r4.2
      { nodes := nodes2, words := r4.1, nextId := s.nextId, nextFanId := s.nextFanId,
        eventClock := s.eventClock + 1,
        hNodesWf := connectEndpoints_wordsIn
          (connectEndpoints_wordsIn
            (fun x hx => OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x hx))
            hw1_lt)
          h4'.2.1 }
  | ord =>
    let pHigh := (ord == .gt)
    let rkN0 := v.reflKey
    let rkN1 := if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey
    let rkP0 := u.reflKey
    let rkP1 := if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey
    let r1 := s.words.safeInv wId
    let r2 := r1.1.safeCat v.fanWord r1.2
    let r3 := r2.1.safeCat u.fanWord wId
    have h1 := s.words.safeInv_spec wId
    have h2 := r1.1.safeCat_spec v.fanWord r1.2
    have h3 := r2.1.safeCat_spec u.fanWord wId
    have hsz : s.words.size ≤ r3.1.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)
    have hfanN_lt : r2.2 < r3.1.size := Nat.lt_of_lt_of_le h2.2.1 h3.1
    have hfanP_lt : r3.2 < r3.1.size := h3.2.1
    have hwp1 : cp1.2 < r3.1.size := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p1) hsz
    have hwp2 : cp2.2 < r3.1.size := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p2) hsz
    have hwn1 : cn1.2 < r3.1.size := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p1) hsz
    have hwn2 : cn2.2 < r3.1.size := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p2) hsz
    let wSafe := if _ : wId < r3.1.size then wId else 0
    have hwSafe : wSafe < r3.1.size := by
      dsimp [wSafe]; split
      · assumption
      · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) r3.1.hBase
    let cn0 := s.nextId; let cn1Id := s.nextId + 1
    let cp0 := s.nextId + 2; let cp1Id := s.nextId + 3
    let ndN0 : OpNode := ⟨cn0, .negTag .dupNeg, none, none, none, v.fanId, r2.2, rkN0⟩
    let ndN1 : OpNode := ⟨cn1Id, .negTag .dupNeg, none, none, none, v.fanId, r2.2, rkN1⟩
    let ndP0 : OpNode := ⟨cp0, .posTag .dupPos, none, none, none, u.fanId, r3.2, rkP0⟩
    let ndP1 : OpNode := ⟨cp1Id, .posTag .dupPos, none, none, none, u.fanId, r3.2, rkP1⟩
    let ns0 := ndN0 :: ndN1 :: ndP0 :: ndP1 :: baseNodes
    have hns0 : ∀ x ∈ ns0, x.wordsIn r3.1.size := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h1'
      · exact ⟨hfanN_lt, trivial, trivial, trivial⟩
      · rcases List.mem_cons.mp h1' with rfl | h2'
        · exact ⟨hfanN_lt, trivial, trivial, trivial⟩
        · rcases List.mem_cons.mp h2' with rfl | h3'
          · exact ⟨hfanP_lt, trivial, trivial, trivial⟩
          · rcases List.mem_cons.mp h3' with rfl | h4''
            · exact ⟨hfanP_lt, trivial, trivial, trivial⟩
            · exact OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x h4'')
    let ns1 := connectEndpoints ns0 cp1.1 (.node cn0 .p0) cp1.2
    let ns2 := connectEndpoints ns1 cp2.1 (.node cn1Id .p0) cp2.2
    let ns3 := connectEndpoints ns2 (.node cp0 .p0) cn1.1 cn1.2
    let ns4 := connectEndpoints ns3 (.node cp1Id .p0) cn2.1 cn2.2
    let ns5 := connectEndpoints ns4 (.node cn0 .p1) (.node cp0 .p1) wSafe
    let ns6 := connectEndpoints ns5 (.node cn0 .p2) (.node cp1Id .p1) wSafe
    let ns7 := connectEndpoints ns6 (.node cn1Id .p1) (.node cp0 .p2) wSafe
    let ns8 := connectEndpoints ns7 (.node cn1Id .p2) (.node cp1Id .p2) wSafe
    { nodes := ns8, words := r3.1, nextId := s.nextId + 4, nextFanId := s.nextFanId,
      eventClock := s.eventClock + 1,
      hNodesWf :=
        connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
          (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
            (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwp1) hwp2)
            hwn1) hwn2) hwSafe) hwSafe) hwSafe) hwSafe }

theorem fireDupDup_ext (s : OpNet) (u v : OpNode) (wId : Nat)
    (hu : u ∈ s.nodes) (hv : v ∈ s.nodes) :
    WordDAGExtLe 5 s.words (fireDupDup s u v wId hu hv).words := by
  unfold fireDupDup
  dsimp only
  cases DyadPos.cmp ((s.words.paOf u.fanWord).comp (s.words.paOf wId) |>.evalPt DyadPos.one)
      ((s.words.paOf v.fanWord).evalPt DyadPos.one) with
  | eq =>
    dsimp only
    by_cases hc1 : (((auxConn v .p1).1 == .node u.id .p2) && ((auxConn v .p2).1 == .node u.id .p1)) = true
    · simp only [hc1, ite_true]
      exact wordDAGExtLe_refl _ 5
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases hc2 : ((auxConn v .p1).1 == .node u.id .p2) = true
      · simp only [hc2, ite_true]
        exact wordDAGExtLe_mono (by omega) (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
          (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
            (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2)))
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        by_cases hc3 : ((auxConn v .p2).1 == .node u.id .p1) = true
        · simp only [hc3, ite_true]
          exact wordDAGExtLe_mono (by omega) (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
            (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
              (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2)))
        · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
          exact wordDAGExtLe_mono (by omega) (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
            (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2
              (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2)))
  | lt | gt =>
    dsimp only
    exact wordDAGExtLe_mono (by omega)
      (wordDAGExtLe_trans (s.words.safeInv_spec wId).2.2
        (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2))

/-- Handler 7 (`dupPos_app`, `≤ 3` WordDAG allocs): copies `app` across `dupPos`. -/
def fireDupApp (s : OpNet) (u v : OpNode) (wId : Nat)
    (hv : v ∈ s.nodes) : OpNet :=
  let baseNodes := removeNodes s.nodes u.id v.id
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have hvw : v.wordsIn s.words.size := s.hNodesWf v hv
  let cp1 := auxConn u .p1
  let cp2 := auxConn u .p2
  let cArg := auxConn v .p1
  let cRes := auxConn v .p2
  let r1 := s.words.safeCat u.fanWord wId
  let r2 := r1.1.safeCat cp1.2 wId
  let r3 := r2.1.safeCat cp2.2 wId
  have h1 := s.words.safeCat_spec u.fanWord wId
  have h2 := r1.1.safeCat_spec cp1.2 wId
  have h3 := r2.1.safeCat_spec cp2.2 wId
  have hsz : s.words.size ≤ r3.1.size := Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)
  have hfan_lt : r1.2 < r3.1.size := Nat.lt_of_lt_of_le h1.2.1 (Nat.le_trans h2.1 h3.1)
  have hwp1_lt : r2.2 < r3.1.size := Nat.lt_of_lt_of_le h2.2.1 h3.1
  have hwp2_lt : r3.2 < r3.1.size := h3.2.1
  have hwArg : cArg.2 < r3.1.size := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p1) hsz
  have hwRes : cRes.2 < r3.1.size := Nat.lt_of_lt_of_le (auxConn_word_lt hvw h4 .p2) hsz
  have h0_lt : 0 < r3.1.size := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) r3.1.hBase
  let a0 := s.nextId; let a1 := s.nextId + 1
  let fN := s.nextId + 2; let fP := s.nextId + 3
  let ndA0 : OpNode := ⟨a0, .negTag .app, none, none, none, 0, 0, []⟩
  let ndA1 : OpNode := ⟨a1, .negTag .app, none, none, none, 0, 0, []⟩
  let ndFN : OpNode := ⟨fN, .negTag .dupNeg, none, none, none, u.fanId, r1.2, u.reflKey⟩
  let ndFP : OpNode := ⟨fP, .posTag .dupPos, none, none, none, u.fanId, r1.2, u.reflKey⟩
  let ns0 := ndA0 :: ndA1 :: ndFN :: ndFP :: baseNodes
  have hns0 : ∀ x ∈ ns0, x.wordsIn r3.1.size := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1'
    · exact ⟨h0_lt, trivial, trivial, trivial⟩
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · exact ⟨h0_lt, trivial, trivial, trivial⟩
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · exact ⟨hfan_lt, trivial, trivial, trivial⟩
        · rcases List.mem_cons.mp h3' with rfl | h4''
          · exact ⟨hfan_lt, trivial, trivial, trivial⟩
          · exact OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x h4'')
  let ns1 := connectEndpoints ns0 cp1.1 (.node a0 .p0) r2.2
  let ns2 := connectEndpoints ns1 cp2.1 (.node a1 .p0) r3.2
  let ns3 := connectEndpoints ns2 cArg.1 (.node fN .p0) cArg.2
  let ns4 := connectEndpoints ns3 (.node fP .p0) cRes.1 cRes.2
  let ns5 := connectEndpoints ns4 (.node fN .p1) (.node a0 .p1) 0
  let ns6 := connectEndpoints ns5 (.node fN .p2) (.node a1 .p1) 0
  let ns7 := connectEndpoints ns6 (.node a0 .p2) (.node fP .p1) 0
  let ns8 := connectEndpoints ns7 (.node a1 .p2) (.node fP .p2) 0
  { nodes := ns8, words := r3.1, nextId := s.nextId + 4, nextFanId := s.nextFanId,
    eventClock := s.eventClock + 1,
    hNodesWf :=
      connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
        (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
          (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwp1_lt) hwp2_lt)
          hwArg) hwRes) h0_lt) h0_lt) h0_lt) h0_lt }

theorem fireDupApp_ext (s : OpNet) (u v : OpNode) (wId : Nat) (hv : v ∈ s.nodes) :
    WordDAGExtLe 3 s.words (fireDupApp s u v wId hv).words := by
  unfold fireDupApp
  exact wordDAGExtLe_trans (s.words.safeCat_spec u.fanWord wId).2.2
    (wordDAGExtLe_trans (WordDAG.safeCat_spec _ _ _).2.2 (WordDAG.safeCat_spec _ _ _).2.2)

/-- Pure word-DAG allocation helper for `fireLamDup` (6 bounded steps). -/
def fireLamDupWords (W : WordDAG) (fanWord wId cn1w cn2w : Nat) :
    WordDAG × Nat × Nat × Nat :=
  let r1 := W.safeInv wId
  let r2 := r1.1.safeCat fanWord r1.2
  let r3 := r2.1.safeLift r2.2
  let r4 := r3.1.safeCat 2 r3.2
  let r5 := r4.1.safeCat wId cn1w
  let r6 := r5.1.safeCat wId cn2w
  (r6.1, r4.2, r5.2, r6.2)

/-- Non-projection wrapper so `whnf ((fireLamDup ...).words)` stops in O(1) without unfolding `r1..r6`. -/
def fireLamDupDag (W : WordDAG) (fanWord wId cn1w cn2w : Nat) : WordDAG :=
  (fireLamDupWords W fanWord wId cn1w cn2w).1

theorem fireLamDupWords_spec (W : WordDAG) (fanWord wId cn1w cn2w : Nat) :
    W.size ≤ (fireLamDupDag W fanWord wId cn1w cn2w).size ∧
    (fireLamDupWords W fanWord wId cn1w cn2w).2.1 < (fireLamDupDag W fanWord wId cn1w cn2w).size ∧
    (fireLamDupWords W fanWord wId cn1w cn2w).2.2.1 < (fireLamDupDag W fanWord wId cn1w cn2w).size ∧
    (fireLamDupWords W fanWord wId cn1w cn2w).2.2.2 < (fireLamDupDag W fanWord wId cn1w cn2w).size ∧
    WordDAGExtLe 6 W (fireLamDupDag W fanWord wId cn1w cn2w) := by
  unfold fireLamDupDag fireLamDupWords
  dsimp only
  have h1 := W.safeInv_spec wId
  generalize W.safeInv wId = r1 at h1 ⊢
  have h2 := r1.1.safeCat_spec fanWord r1.2
  generalize r1.1.safeCat fanWord r1.2 = r2 at h2 ⊢
  have h3 := r2.1.safeLift_spec r2.2
  generalize r2.1.safeLift r2.2 = r3 at h3 ⊢
  have h4 := r3.1.safeCat_spec 2 r3.2
  generalize r3.1.safeCat 2 r3.2 = r4 at h4 ⊢
  have h5 := r4.1.safeCat_spec wId cn1w
  generalize r4.1.safeCat wId cn1w = r5 at h5 ⊢
  have h6 := r5.1.safeCat_spec wId cn2w
  generalize r5.1.safeCat wId cn2w = r6 at h6 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 (Nat.le_trans h5.1 h6.1))))
  · exact Nat.lt_of_lt_of_le h4.2.1 (Nat.le_trans h5.1 h6.1)
  · exact Nat.lt_of_lt_of_le h5.2.1 h6.1
  · exact h6.2.1
  · exact wordDAGExtLe_trans h1.2.2
      (wordDAGExtLe_trans h2.2.2
        (wordDAGExtLe_trans h3.2.2
          (wordDAGExtLe_trans h4.2.2
            (wordDAGExtLe_trans h5.2.2 h6.2.2))))

theorem fireLamDupDag_ext (W : WordDAG) (fanWord wId cn1w cn2w : Nat) :
    WordDAGExtLe 6 W (fireLamDupDag W fanWord wId cn1w cn2w) :=
  (fireLamDupWords_spec W fanWord wId cn1w cn2w).2.2.2.2

/-- Pure node-rewiring helper for `fireLamDup` (keeps `fireLamDup` O(1) to unfold in kernel!). -/
def fireLamDupNodes (s : OpNet) (u v : OpNode) (wId : Nat) (isLapp : Bool) : List OpNode :=
  let baseNodes := removeNodes s.nodes u.id v.id
  let cVar := auxConn u .p1
  let cBody := auxConn u .p2
  let cn1 := auxConn v .p1
  let cn2 := auxConn v .p2
  let ws := fireLamDupWords s.words v.fanWord wId cn1.2 cn2.2
  let l0 := s.nextId; let l1 := s.nextId + 1
  let fP := s.nextId + 2; let fN := s.nextId + 3
  let lamTag : NodeTag := if isLapp then .posTag .lapp else .posTag .lam
  let ndL0 : OpNode := ⟨l0, lamTag, none, none, none, 0, 0, []⟩
  let ndL1 : OpNode := ⟨l1, lamTag, none, none, none, 0, 0, []⟩
  let ndFP : OpNode := ⟨fP, .posTag .dupPos, none, none, none, v.fanId, ws.2.1, v.reflKey⟩
  let ndFN : OpNode := ⟨fN, .negTag .dupNeg, none, none, none, v.fanId, ws.2.1, v.reflKey⟩
  let ns0 := ndL0 :: ndL1 :: ndFP :: ndFN :: baseNodes
  let ns1 := connectEndpoints ns0 (.node l0 .p0) cn1.1 ws.2.2.1
  let ns2 := connectEndpoints ns1 (.node l1 .p0) cn2.1 ws.2.2.2
  if cVar.1 == .node u.id .p2 then
    let nsA := connectEndpoints ns2 (.node fP .p0) (.node fN .p0) cVar.2
    let nsB := connectEndpoints nsA (.node l0 .p1) (.node fP .p1) 0
    let nsC := connectEndpoints nsB (.node l1 .p1) (.node fP .p2) 0
    let nsD := connectEndpoints nsC (.node fN .p1) (.node l0 .p2) 0
    connectEndpoints nsD (.node fN .p2) (.node l1 .p2) 0
  else
    let nsA := connectEndpoints ns2 (.node fP .p0) cVar.1 cVar.2
    let nsB := connectEndpoints nsA cBody.1 (.node fN .p0) cBody.2
    let nsC := connectEndpoints nsB (.node l0 .p1) (.node fP .p1) 0
    let nsD := connectEndpoints nsC (.node l1 .p1) (.node fP .p2) 0
    let nsE := connectEndpoints nsD (.node fN .p1) (.node l0 .p2) 0
    connectEndpoints nsE (.node fN .p2) (.node l1 .p2) 0

theorem fireLamDupNodes_wf (s : OpNet) (u v : OpNode) (wId : Nat) (isLapp : Bool) (hu : u ∈ s.nodes) :
    let dag := fireLamDupDag s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2
    ∀ x ∈ fireLamDupNodes s u v wId isLapp, x.wordsIn dag.size := by
  dsimp only
  let ws := fireLamDupWords s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2
  let dag := fireLamDupDag s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2
  have hws := fireLamDupWords_spec s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2
  have h4 : 4 ≤ s.words.size := s.words.hBase
  have huw : u.wordsIn s.words.size := s.hNodesWf u hu
  have hsz : s.words.size ≤ dag.size := hws.1
  have hfan_lt : ws.2.1 < dag.size := hws.2.1
  have hwn1_lt : ws.2.2.1 < dag.size := hws.2.2.1
  have hwn2_lt : ws.2.2.2 < dag.size := hws.2.2.2.1
  have hwVar : (auxConn u .p1).2 < dag.size := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p1) hsz
  have hwBody : (auxConn u .p2).2 < dag.size := Nat.lt_of_lt_of_le (auxConn_word_lt huw h4 .p2) hsz
  have h0_lt : 0 < dag.size := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) dag.hBase
  unfold fireLamDupNodes
  dsimp only
  have hns0 : ∀ x ∈ (⟨s.nextId, if isLapp then .posTag .lapp else .posTag .lam, none, none, none, 0, 0, []⟩ : OpNode) ::
      ⟨s.nextId + 1, if isLapp then .posTag .lapp else .posTag .lam, none, none, none, 0, 0, []⟩ ::
      ⟨s.nextId + 2, .posTag .dupPos, none, none, none, v.fanId, ws.2.1, v.reflKey⟩ ::
      ⟨s.nextId + 3, .negTag .dupNeg, none, none, none, v.fanId, ws.2.1, v.reflKey⟩ ::
      removeNodes s.nodes u.id v.id, x.wordsIn dag.size := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1'
    · exact ⟨h0_lt, trivial, trivial, trivial⟩
    · rcases List.mem_cons.mp h1' with rfl | h2'
      · exact ⟨h0_lt, trivial, trivial, trivial⟩
      · rcases List.mem_cons.mp h2' with rfl | h3'
        · exact ⟨hfan_lt, trivial, trivial, trivial⟩
        · rcases List.mem_cons.mp h3' with rfl | h4''
          · exact ⟨hfan_lt, trivial, trivial, trivial⟩
          · exact OpNode.wordsIn_mono hsz (removeNodes_wordsIn s.hNodesWf x h4'')
  split
  · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
      (connectEndpoints_wordsIn (connectEndpoints_wordsIn
        (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwn1_lt) hwn2_lt)
        hwVar) h0_lt) h0_lt) h0_lt) h0_lt
  · exact connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
      (connectEndpoints_wordsIn (connectEndpoints_wordsIn (connectEndpoints_wordsIn
        (connectEndpoints_wordsIn (connectEndpoints_wordsIn hns0 hwn1_lt) hwn2_lt)
        hwVar) hwBody) h0_lt) h0_lt) h0_lt) h0_lt

/-- Handler 8 (`lam_dupNeg` & `lapp_dupNeg`, `≤ 6` WordDAG allocs): copies `lam`/`lapp` across `dupNeg`
    using the exact Thompson-`F` lifted fan label `X⁻¹ · [v.fanWord · wId⁻¹]`! -/
def fireLamDup (s : OpNet) (u v : OpNode) (wId : Nat) (isLapp : Bool)
    (hu : u ∈ s.nodes) : OpNet :=
  { nodes := fireLamDupNodes s u v wId isLapp
    words := fireLamDupDag s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2
    nextId := s.nextId + 4
    nextFanId := s.nextFanId
    eventClock := s.eventClock + 1
    hNodesWf := fireLamDupNodes_wf s u v wId isLapp hu }

theorem OpNet.words_mk (ns : List OpNode) (ws : WordDAG) (ni nf ec : Nat)
    (hwf : ∀ nd ∈ ns, nd.wordsIn ws.size) :
    (OpNet.mk ns ws ni nf ec hwf).words = ws := rfl

theorem fireLamDup_ext (s : OpNet) (u v : OpNode) (wId : Nat) (isLapp : Bool) (hu : u ∈ s.nodes) :
    WordDAGExtLe 6 s.words (fireLamDup s u v wId isLapp hu).words := by
  have heq : (fireLamDup s u v wId isLapp hu).words =
      fireLamDupDag s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2 :=
    OpNet.words_mk _ _ _ _ _ _
  rw [heq]
  exact fireLamDupDag_ext s.words v.fanWord wId (auxConn v .p1).2 (auxConn v .p2).2

/-- **Complete Deterministic 25-Rule Beta-Free (`[w]X`) Local Rewiring Function (`fireActivePair`)**:
    Dispatches ALL 25 polarized rules (`9 ERA + 11 DEMAND + 5 splicing`) with ZERO free metadata! -/
def fireActivePair (s : OpNet) (ap : ActivePair) : OpNet :=
  match hu : findNode s.nodes ap.posId, hv : findNode s.nodes ap.negId with
  | some u, some v =>
    have hu_mem : u ∈ s.nodes := (findNode_mem hu).1
    have hv_mem : v ∈ s.nodes := (findNode_mem hv).1
    match ap.rule with
    -- 9 ERA rules (`0` allocs)
    | .eraPos_app | .eraPos_frc | .eraPos_nfrcNeg | .eraPos_eraNeg | .eraPos_dupNeg
    | .lam_eraNeg | .lapp_eraNeg | .nfrcPos_eraNeg | .dupPos_eraNeg =>
      fireEra s u v hu_mem hv_mem
    -- 3 lazy-app DEMAND rules (`0` allocs)
    | .lapp_app | .lapp_frc | .lapp_nfrcNeg =>
      fireLappDemand s u v hu_mem hv_mem
    -- 7 single-cat DEMAND rules (`≤ 1` alloc)
    | .lam_frc | .lam_nfrcNeg | .nfrcPos_app | .nfrcPos_frc | .nfrcPos_dupNeg
    | .dupPos_frc | .dupPos_nfrcNeg =>
      fireSingleDemand s u v ap.wordId hu_mem hv_mem
    -- 1 annihilation DEMAND rule (`≤ 2` allocs)
    | .nfrcPos_nfrcNeg =>
      fireNfrcAnn s u v ap.wordId
    -- 5 Splicing rules (`lam_app` beta-free `[w]X`, `dupPos_dupNeg` exact ANN/COMM + reflKey,
    --                   `dupPos_app`, `lam_dupNeg`, `lapp_dupNeg`)
    | .lam_app =>
      fireBeta s u v ap.wordId
    | .dupPos_dupNeg =>
      fireDupDup s u v ap.wordId hu_mem hv_mem
    | .dupPos_app =>
      fireDupApp s u v ap.wordId hv_mem
    | .lam_dupNeg =>
      fireLamDup s u v ap.wordId false hu_mem
    | .lapp_dupNeg =>
      fireLamDup s u v ap.wordId true hu_mem
  | _, _ => s

theorem fireActivePair_dag_ext (s : OpNet) (ap : ActivePair) :
    WordDAGExtLe (maxDagAlloc ap.rule) s.words (fireActivePair s ap).words := by
  unfold fireActivePair
  split
  · rename_i u v hu hv
    cases hr : ap.rule with
    | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
    | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg =>
      dsimp only; rw [fireEra_words_eq]; exact wordDAGExtLe_refl _ _
    | lapp_app | lapp_frc | lapp_nfrcNeg =>
      dsimp only; rw [fireLappDemand_words_eq]; exact wordDAGExtLe_refl _ _
    | lam_frc | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg
    | dupPos_frc | dupPos_nfrcNeg =>
      exact fireSingleDemand_ext s u v ap.wordId _ _
    | nfrcPos_nfrcNeg =>
      exact fireNfrcAnn_ext s u v ap.wordId
    | lam_app =>
      exact fireBeta_ext s u v ap.wordId
    | dupPos_dupNeg =>
      exact fireDupDup_ext s u v ap.wordId _ _
    | dupPos_app =>
      exact fireDupApp_ext s u v ap.wordId _
    | lam_dupNeg =>
      exact fireLamDup_ext s u v ap.wordId false _
    | lapp_dupNeg =>
      exact fireLamDup_ext s u v ap.wordId true _
  · exact wordDAGExtLe_refl _ _

/-! ============================================================================
    PART 3: Concrete Instantiation of `ProjectedMachine` & Defeat of `OneStep.lean`
    ============================================================================ -/

def endpointToPortId : PortEndpoint → PortId
  | .root => (0, 999)
  | .node nid .p0 => (nid, 0)
  | .node nid .p1 => (nid, 1)
  | .node nid .p2 => (nid, 2)

def wireOfConn (nid slotIdx : Nat) (ch : Chirality) (c : PortConn) : Wire :=
  ⟨(nid, slotIdx), endpointToPortId c.target, .pos, .neg, ch, 0, 0, c.wordId⟩

def extractNodeWires (nd : OpNode) : List Wire :=
  (match nd.port0 with | some c => if c.fwd then [wireOfConn nd.id 0 .neutral c] else [] | none => []) ++
  (match nd.port1 with | some c => if c.fwd then [wireOfConn nd.id 1 .left c] else [] | none => []) ++
  (match nd.port2 with | some c => if c.fwd then [wireOfConn nd.id 2 .right c] else [] | none => [])

def extractWires (nodes : List OpNode) : List Wire :=
  nodes.flatMap extractNodeWires

theorem extractNodeWires_valid {sz : Nat} {nd : OpNode} (hnd : nd.wordsIn sz)
    {w : Wire} (hw : w ∈ extractNodeWires nd) : w.ropeId < sz ∧ w.isPolarized = true := by
  unfold extractNodeWires at hw
  simp only [List.mem_append] at hw
  rcases hw with (h0 | h1) | h2
  · cases hp : nd.port0 with
    | none => rw [hp] at h0; cases h0
    | some c =>
      rw [hp] at h0
      by_cases hf : c.fwd = true
      · simp only [hf, ite_true, List.mem_singleton] at h0; subst h0
        have hlt := hnd.2.1; rw [hp] at hlt; exact ⟨hlt, rfl⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h0; cases h0
  · cases hp : nd.port1 with
    | none => rw [hp] at h1; cases h1
    | some c =>
      rw [hp] at h1
      by_cases hf : c.fwd = true
      · simp only [hf, ite_true, List.mem_singleton] at h1; subst h1
        have hlt := hnd.2.2.1; rw [hp] at hlt; exact ⟨hlt, rfl⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
  · cases hp : nd.port2 with
    | none => rw [hp] at h2; cases h2
    | some c =>
      rw [hp] at h2
      by_cases hf : c.fwd = true
      · simp only [hf, ite_true, List.mem_singleton] at h2; subst h2
        have hlt := hnd.2.2.2; rw [hp] at hlt; exact ⟨hlt, rfl⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2; cases h2

def projectOpNode (nd : OpNode) : S8S10Node :=
  ⟨nd.id, nd.tag, 0, nd.fanId, false⟩

/-- Deterministic projection `projectOpNet : OpNet → S8S10Net` (ZERO free metadata!). -/
def projectOpNet (s : OpNet) : S8S10Net where
  nodes := s.nodes.map projectOpNode
  wires := extractWires s.nodes
  dag := projectWordDAG s.words
  nextNodeId := s.nextId
  wires_in_dag := by
    intro w hw
    unfold extractWires at hw
    rcases List.mem_flatMap.mp hw with ⟨nd, hnd, hwn⟩
    rw [projectWordDAG_size]
    exact (extractNodeWires_valid (s.hNodesWf nd hnd) hwn).1
  wires_pol := by
    intro w hw
    unfold extractWires at hw
    rcases List.mem_flatMap.mp hw with ⟨nd, hnd, hwn⟩
    exact (extractNodeWires_valid (s.hNodesWf nd hnd) hwn).2

/-- Concrete initial net `translate ct := projectOpNet (translateOp ct)`. -/
def translate (ct : ClosedTerm) : S8S10Net :=
  projectOpNet (translateOp ct)

theorem translate_dag_size (ct : ClosedTerm) :
    (translate ct).dag.size = ct.term.size + 4 := by
  unfold translate projectOpNet
  dsimp only
  rw [projectWordDAG_size, translateOp_words_size]

/-- **PR #2 `ProjectedMachine` Interface** quantifying executions over ONE fixed finitely branching
    operational machine across ALL schedules. -/
structure ProjectedMachine where
  State   : Type
  init    : ClosedTerm → State
  next    : State → List State
  project : State → S8S10Net
  initial : ∀ ct, project (init ct) = translate ct
  step    : ∀ s t, t ∈ next s → ∃ r, S8S10Step r (project s) (project t)

namespace ProjectedMachine
variable (M : ProjectedMachine)

def outputs : Nat → M.State → List S8S10Net
  | 0, s => [M.project s]
  | u + 1, s => (M.next s).flatMap (outputs u)

def Reaches (ct : ClosedTerm) (u : Nat) (N : S8S10Net) : Prop :=
  N ∈ M.outputs u (M.init ct)

theorem reaches_zero (ct : ClosedTerm) : M.Reaches ct 0 (translate ct) := by
  simp [Reaches, outputs, M.initial]

theorem toTrace (ct : ClosedTerm) (u : Nat) {N : S8S10Net} (h : M.Reaches ct u N) :
    S8S10Trace u (translate ct) N := by
  unfold Reaches at h
  rw [← M.initial ct]
  generalize M.init ct = s at *
  induction u generalizing s with
  | zero =>
    rw [outputs, List.mem_singleton] at h
    rw [h]
    exact .refl _
  | succ u ih =>
    rw [outputs, List.mem_flatMap] at h
    obtain ⟨t, ht, tail⟩ := h
    obtain ⟨r, hr⟩ := M.step s t ht
    exact .step r hr (ih t tail)

private def sumWidths : List S8S10Net → Nat
  | [] => 0
  | N :: ns => N.maxPSlp + sumWidths ns

private theorem le_sumWidths {N : S8S10Net} {ns : List S8S10Net} (h : N ∈ ns) :
    N.maxPSlp ≤ sumWidths ns := by
  induction ns with
  | nil => cases h
  | cons x xs ih =>
    rw [sumWidths]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

/-- Finite bound across ALL schedules for any fixed input and fuel. -/
theorem fixed_input_finite (ct : ClosedTerm) (u : Nat) :
    ∃ b, ∀ N, M.Reaches ct u N → N.maxPSlp ≤ b :=
  ⟨sumWidths (M.outputs u (M.init ct)), fun _ h => le_sumWidths h⟩

end ProjectedMachine

/-- **Audit Regression Theorem 4 (`Raw44FRegression.raw44F_strict_separation`)**:
    NO fixed `ProjectedMachine` exhibits the spurious 1-step behavior of raw `44F` traces,
    even on `ii = (λx. x)(λx. x)`. -/
theorem Raw44FRegression.raw44F_strict_separation (M : ProjectedMachine) :
    ∃ N : S8S10Net, Raw44FRegression.Raw44FTrace 1 (Raw44FRegression.translate44F ii) N ∧
      ¬ M.Reaches ii 1 N := by
  obtain ⟨b, hb⟩ := M.fixed_input_finite ii 1
  obtain ⟨N, h, he, _, _, _, _⟩ := Raw44FRegression.unbounded b
  exact ⟨N, h, fun hn => by have := hb N hn; omega⟩

/-- **CONCRETE OPERATIONAL INSTANTIATION (`concreteProjectedMachine : ProjectedMachine`, `[机证]`)**:
    Instantiates PR #2's `ProjectedMachine` directly with our real executable 25-rule beta-free
    `[w]X` reducer (`OpNet`, `translateOp`, `activePairs`, `fireActivePair`), covering ALL schedules! -/
def concreteProjectedMachine : ProjectedMachine where
  State := OpNet
  init := translateOp
  next := fun s => (activePairs s).map (fireActivePair s)
  project := projectOpNet
  initial := fun _ => rfl
  step := by
    intro s t ht
    rcases List.mem_map.mp ht with ⟨ap, hap, rfl⟩
    rcases activePairs_sound s hap with ⟨u, v, c, hu, hv, _, _, hutag, hvtag, hp0, hfwd, _, _⟩
    rcases fireActivePair_dag_ext s ap with ⟨k, hk, hext⟩
    refine ⟨ap.rule, S8S10Step.mk (projectOpNode u) (projectOpNode v) (wireOfConn u.id 0 .neutral c)
      (List.mem_map_of_mem hu) (List.mem_map_of_mem hv) ?_ hutag hvtag k hk hext⟩
    change wireOfConn u.id 0 .neutral c ∈ extractWires s.nodes
    apply List.mem_flatMap.mpr
    refine ⟨u, hu, ?_⟩
    unfold extractNodeWires
    simp [hp0, hfwd]

/-- **Unconditional Linear DAG Growth on `concreteProjectedMachine` (`[机证]`)**:
    For EVERY closed UTLC term `ct`, step budget `u`, and reachable net `N`:
    `N.dag.size ≤ ct.term.size + 8 * u + 4 ≤ 9 * (ct.term.size + u + 1)`. -/
theorem theorem_concrete_25rule_linear_dag_growth (ct : ClosedTerm) (u : Nat) {N : S8S10Net}
    (h : concreteProjectedMachine.Reaches ct u N) :
    N.dag.size ≤ ct.term.size + 8 * u + 4 ∧
    N.dag.size ≤ 9 * (ct.term.size + u + 1) := by
  have htr := concreteProjectedMachine.toTrace ct u h
  have hgr := s8s10Trace_dag_growth htr
  have h0 := translate_dag_size ct
  omega

/-- **Unconditional `LeafPieceBound N.dag 3` on `concreteProjectedMachine` (`[机证]`)**:
    Every reachable state `N` of `concreteProjectedMachine` satisfies `LeafPieceBound N.dag 3`
    (ZERO leaf-bound assumptions needed for Pathway B `DiamondDepth`!). -/
theorem theorem_concrete_reachable_leafPieceBound_3 (ct : ClosedTerm) (u : Nat) {N : S8S10Net}
    (h : concreteProjectedMachine.Reaches ct u N) :
    LeafPieceBound N.dag 3 := by
  have hgen : ∀ (k : Nat) (s : OpNet) (M : S8S10Net),
      M ∈ concreteProjectedMachine.outputs k s → LeafPieceBound M.dag 3 := by
    intro k
    induction k with
    | zero =>
      intro s M hM
      rw [ProjectedMachine.outputs, List.mem_singleton] at hM
      subst hM
      exact projectWordDAG_leafPieceBound_3 s.words
    | succ k ih =>
      intro s M hM
      rw [ProjectedMachine.outputs, List.mem_flatMap] at hM
      rcases hM with ⟨t, _, htM⟩
      exact ih t M htM
  exact hgen u (concreteProjectedMachine.init ct) N h

/-- **Work-Dominance Bridge (`theorem_proxy_dominates_step_work`, `[机证]`)**:
    Directly answers PR #2's requirement (*"relate `SemanticRAMCost` to actual work"*):
    For any two live wires `w1, w2 ∈ (projectOpNet s).wires`, our actual `PAHomeo` composition
    `compWork` and point evaluation `evalPtWork` execute in at most `2 * N.maxPSlp + 1` and
    `N.maxPSlp` atomic dyadic segment steps respectively! -/
theorem theorem_proxy_dominates_step_work (s : OpNet)
    {w1 w2 : Wire} (hw1 : w1 ∈ (projectOpNet s).wires) (hw2 : w2 ∈ (projectOpNet s).wires)
    (pt : DyadPos) :
    let N := projectOpNet s
    compWork (s.words.paOf w1.ropeId).segs (s.words.paOf w2.ropeId).segs ≤ 2 * N.maxPSlp + 1 ∧
    evalPtWork (s.words.paOf w1.ropeId).segs pt ≤ N.maxPSlp := by
  have hp_eq : ∀ w ∈ (projectOpNet s).wires, (s.words.paOf w.ropeId).pieces ≤ (projectOpNet s).maxPSlp := by
    intro w hw
    have hlt : w.ropeId < s.words.size := by
      have h0 := (projectOpNet s).wires_in_dag w hw
      change w.ropeId < (projectWordDAG s.words).size at h0
      rwa [projectWordDAG_size] at h0
    have hget : s.words.entries[w.ropeId]? = some (s.words.entries[w.ropeId]) :=
      List.getElem?_eq_getElem hlt
    have hmem : (projectOpNet s).dag.pSlpOf w.ropeId ≤ (projectOpNet s).maxPSlp :=
      le_maxOverWires_of_mem (fun x => (projectOpNet s).dag.pSlpOf x.ropeId) (projectOpNet s).wires hw
    have heq : (projectOpNet s).dag.pSlpOf w.ropeId = (s.words.paOf w.ropeId).pieces := by
      unfold SemanticRopeDAG.pSlpOf SemanticRopeDAG.infoOf WordDAG.paOf evalPAOfList projectOpNet projectWordDAG
      dsimp only
      rw [List.getElem?_map, hget]
      simp [Option.map, projectWordEntry_info, PAHomeo.toSemMeta]
    omega
  have h1 := hp_eq w1 hw1
  have h2 := hp_eq w2 hw2
  have hcw := compWork_le (s.words.paOf w1.ropeId).segs (s.words.paOf w2.ropeId).segs
  have hew := evalPtWork_le (s.words.paOf w1.ropeId).segs pt
  unfold PAHomeo.pieces at h1 h2
  exact ⟨by omega, by omega⟩

/-- **HEADLINE DEFEAT OF `OneStep.lean` (`theorem_concrete_reducer_defeats_onestep_exploit`, `[机证]`)**:
    On `ii = (λx. x)(λx. x)` (`n = 5, u = 1`), executing our REAL beta-free `[w]X` reducer
    in the Lean 4 kernel proves:
    1. `translateOp ii` has EXACTLY 1 active pair (`lam_app` / `beta`),
    2. EVERY reachable 1-step state `N` of `concreteProjectedMachine` on `ii` satisfies
       `N.maxPSlp ≤ 4` (in fact `N.maxPSlp = 1`, with `[id]X⁻¹ · [id]X = id`!),
    3. A concrete 1-step reachable state `N` exists (normal form `λy. y`) with `N.maxPSlp = 1`! -/
theorem theorem_concrete_reducer_defeats_onestep_exploit :
    (activePairs (translateOp ii)).length = 1 ∧
    (∀ N : S8S10Net, concreteProjectedMachine.Reaches ii 1 N → N.maxPSlp ≤ 4) ∧
    (∃ N : S8S10Net, concreteProjectedMachine.Reaches ii 1 N ∧ N.maxPSlp = 1) := by
  have haps : (activePairs (translateOp ii)).length = 1 := by decide
  have hout : (concreteProjectedMachine.outputs 1 (concreteProjectedMachine.init ii)).map S8S10Net.maxPSlp = [1] := by
    decide
  refine ⟨haps, ?_, ?_⟩
  · intro N hN
    have hmem : N.maxPSlp ∈ (concreteProjectedMachine.outputs 1 (concreteProjectedMachine.init ii)).map S8S10Net.maxPSlp :=
      List.mem_map_of_mem hN
    rw [hout, List.mem_singleton] at hmem
    omega
  · cases hlist : concreteProjectedMachine.outputs 1 (concreteProjectedMachine.init ii) with
    | nil => rw [hlist] at hout; simp at hout
    | cons N rest =>
      rw [hlist] at hout
      simp only [List.map_cons, List.cons.injEq] at hout
      refine ⟨N, ?_, hout.1⟩
      unfold ProjectedMachine.Reaches
      rw [hlist]
      exact List.Mem.head rest

/-- **Multi-Step Executable Sanity Witness on `(λx. x x)(λy. y)` (`[机证]`)**:
    Exercises `translateOp` (`dupNeg` sharing fan creation), `lam_app` (`beta` with `[w]X`),
    `lam_dupNeg` (`dup_lam` with `X⁻¹ · [w⁻¹]`), and two subsequent `lam_app` steps in the
    Lean 4 kernel, verifying bounded exact `maxPSlp ≤ 4` at every step `u = 0, 1, 2, 3`! -/
theorem theorem_concrete_reducer_dupId_multistep :
    (∀ N, concreteProjectedMachine.Reaches dupIdTerm 0 N → N.maxPSlp ≤ 4) ∧
    (∀ N, concreteProjectedMachine.Reaches dupIdTerm 1 N → N.maxPSlp ≤ 4) ∧
    (∀ N, concreteProjectedMachine.Reaches dupIdTerm 2 N → N.maxPSlp ≤ 4) ∧
    (∀ N, concreteProjectedMachine.Reaches dupIdTerm 3 N → N.maxPSlp ≤ 4) ∧
    (∃ N, concreteProjectedMachine.Reaches dupIdTerm 3 N ∧ N.maxPSlp ≤ 4) := by
  have h0 : (concreteProjectedMachine.outputs 0 (concreteProjectedMachine.init dupIdTerm)).all (fun N => N.maxPSlp ≤ 4) = true := by decide
  have h1 : (concreteProjectedMachine.outputs 1 (concreteProjectedMachine.init dupIdTerm)).all (fun N => N.maxPSlp ≤ 4) = true := by decide
  have h2 : (concreteProjectedMachine.outputs 2 (concreteProjectedMachine.init dupIdTerm)).all (fun N => N.maxPSlp ≤ 4) = true := by decide
  have h3 : (concreteProjectedMachine.outputs 3 (concreteProjectedMachine.init dupIdTerm)).all (fun N => N.maxPSlp ≤ 4) = true := by decide
  have hne3 : (concreteProjectedMachine.outputs 3 (concreteProjectedMachine.init dupIdTerm)).isEmpty = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN; exact of_decide_eq_true (List.all_eq_true.mp h0 N hN)
  · intro N hN; exact of_decide_eq_true (List.all_eq_true.mp h1 N hN)
  · intro N hN; exact of_decide_eq_true (List.all_eq_true.mp h2 N hN)
  · intro N hN; exact of_decide_eq_true (List.all_eq_true.mp h3 N hN)
  · cases hl : concreteProjectedMachine.outputs 3 (concreteProjectedMachine.init dupIdTerm) with
    | nil => rw [hl] at hne3; cases hne3
    | cons N rest =>
      refine ⟨N, ?_, ?_⟩
      · unfold ProjectedMachine.Reaches; rw [hl]; exact List.Mem.head rest
      · exact of_decide_eq_true (List.all_eq_true.mp h3 N (by rw [hl]; exact List.Mem.head rest))

/-! ============================================================================
    PART 4: Unified 3-Pathway Boss-1 Master Bridge on `concreteProjectedMachine`
    ============================================================================ -/

/-! ### 4A. Machine-Parameterized Boss-1 Complexity Targets & `Slit_L1` Collapse -/

def PolyPSlpBound (M : ProjectedMachine) : Prop :=
  ∃ C d : Nat, ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    M.Reaches ct u N → N.maxPSlp ≤ C * (ct.term.size + u + 1) ^ d

def FullUTLC_DetPolyRAM_Deg (M : ProjectedMachine) (deg : Nat) : Prop :=
  ∃ C : Nat, ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    M.Reaches ct u N → SemanticRAMCost N ct.term.size u ≤ C * (ct.term.size + u + 1) ^ deg

def FullUTLC_DetPolyRAM (M : ProjectedMachine) : Prop :=
  ∃ deg : Nat, FullUTLC_DetPolyRAM_Deg M deg

def FullUTLC_DetQuasiPolyRAM (M : ProjectedMachine) : Prop :=
  ∃ c b : Nat, ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    M.Reaches ct u N →
      SemanticRAMCost N ct.term.size u ≤
        (ct.term.size + u + 2) ^ (c * log2Nat (ct.term.size + u + 2) + b)

def Slit_L1 (M : ProjectedMachine) : Prop :=
  ∃ A r : Nat, ∀ s : Nat,
    ∃ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      M.Reaches ct u N ∧ ct.term.size + u ≤ A * (s + 1) ^ r ∧ 2 ^ s ≤ N.maxPSlp

theorem maxPSlp_le_maxPieces (N : S8S10Net) : N.maxPSlp ≤ N.maxPieces := by
  unfold S8S10Net.maxPSlp S8S10Net.maxPieces
  apply maxOverWires_le
  intro w hw
  have hlt : w.ropeId < N.dag.size := N.wires_in_dag w hw
  have hget : N.dag.nodes[w.ropeId]? = some (N.dag.nodes[w.ropeId]) := List.getElem?_eq_getElem hlt
  have hslp : N.dag.pSlpOf w.ropeId ≤ N.dag.pieceCount w.ropeId := by
    unfold SemanticRopeDAG.pSlpOf SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
    rw [hget]
    exact N.dag.slp_le_pieces w.ropeId _ hget
  exact Nat.le_trans hslp (le_maxOverWires_of_mem (fun x => N.dag.pieceCount x.ropeId) N.wires hw)

theorem theorem_pslp_poly_implies_detPolyRAM_deg (M : ProjectedMachine) (C d : Nat)
    (h : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      M.Reaches ct u N → N.maxPSlp ≤ C * (ct.term.size + u + 1) ^ d) :
    FullUTLC_DetPolyRAM_Deg M (d + 2) := by
  refine ⟨C + 1, ?_⟩
  intro ct u N hR
  let m := ct.term.size + u + 1
  have hm_pos : 1 ≤ m := by omega
  have hpow_pos : 1 ≤ m ^ d := Nat.one_le_pow d m hm_pos
  have hp : N.maxPSlp + 1 ≤ (C + 1) * m ^ d := by
    have h1 : N.maxPSlp ≤ C * m ^ d := h ct u N hR
    have hmul : (C + 1) * m ^ d = C * m ^ d + m ^ d := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hu : u + 1 ≤ m := by omega
  unfold SemanticRAMCost
  have hstep1 : (u + 1) * (N.maxPSlp + 1) * m ≤ m * ((C + 1) * m ^ d) * m :=
    Nat.mul_le_mul_right m (Nat.mul_le_mul hu hp)
  have heq : m * ((C + 1) * m ^ d) * m = (C + 1) * m ^ (d + 2) := by
    have hp2 : m ^ (d + 2) = m ^ d * m * m := by
      rw [Nat.pow_succ, Nat.pow_succ]
    rw [hp2]
    calc m * ((C + 1) * m ^ d) * m
        = ((C + 1) * m ^ d * m) * m := by rw [Nat.mul_comm m ((C + 1) * m ^ d)]
      _ = (C + 1) * (m ^ d * m * m) := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (m ^ d)]
  rw [← heq]
  exact hstep1

theorem nat_le_pow2 (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.pow_succ]
    omega

theorem theorem_detPolyRAM_implies_quasipoly (M : ProjectedMachine)
    (h : FullUTLC_DetPolyRAM M) : FullUTLC_DetQuasiPolyRAM M := by
  rcases h with ⟨deg, C, hC⟩
  refine ⟨0, C + deg, ?_⟩
  intro ct u N hR
  have hcost := hC ct u N hR
  let m := ct.term.size + u + 1
  have h2le : 2 ≤ m + 1 := by omega
  have hC_le : C ≤ (m + 1) ^ C :=
    Nat.le_trans (nat_le_pow2 C) (Nat.pow_le_pow_left h2le C)
  have hm_le : m ^ deg ≤ (m + 1) ^ deg := Nat.pow_le_pow_left (by omega) deg
  have hprod : C * m ^ deg ≤ (m + 1) ^ (C + deg) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hC_le hm_le
  have hzero : 0 * log2Nat (ct.term.size + u + 2) + (C + deg) = C + deg := by simp
  rw [hzero]
  exact Nat.le_trans hcost hprod

theorem theorem_quasipoly_shuts_slitL1 (M : ProjectedMachine)
    (hqp : FullUTLC_DetQuasiPolyRAM M) : ¬ Slit_L1 M := by
  rcases hqp with ⟨c, b, hcb⟩
  rintro ⟨A, r, hSlit⟩
  rcases exp_beats_quasipoly A r c b with ⟨s0, hs0⟩
  rcases hSlit s0 with ⟨ct, u, N, hR, hsz, hpow⟩
  have hbeat := hs0 s0 (Nat.le_refl s0)
  have hcost := hcb ct u N hR
  have hpslp_le_cost : N.maxPSlp ≤ SemanticRAMCost N ct.term.size u := by
    unfold SemanticRAMCost
    have h1 : 1 ≤ u + 1 := by omega
    have h2 : 1 ≤ ct.term.size + u + 1 := by omega
    have hmul : 1 * (N.maxPSlp + 1) * 1 ≤ (u + 1) * (N.maxPSlp + 1) * (ct.term.size + u + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
    omega
  let x := ct.term.size + u + 2
  let y := A * (s0 + 1) ^ r + 2
  have hxy : x ≤ y := by omega
  have hlog : log2Nat x ≤ log2Nat y := log2Nat_mono hxy
  have hexp : c * log2Nat x + b ≤ c * log2Nat y + b := by
    have := Nat.mul_le_mul_left c hlog
    omega
  have hmono1 : x ^ (c * log2Nat x + b) ≤ y ^ (c * log2Nat x + b) :=
    Nat.pow_le_pow_left hxy _
  have hmono2 : y ^ (c * log2Nat x + b) ≤ y ^ (c * log2Nat y + b) :=
    Nat.pow_le_pow_right (by omega : 0 < y) hexp
  have hfinal : 2 ^ s0 ≤ y ^ (c * log2Nat y + b) :=
    Nat.le_trans hpow (Nat.le_trans hpslp_le_cost (Nat.le_trans hcost (Nat.le_trans hmono1 hmono2)))
  change y ^ (c * log2Nat y + b) < 2 ^ s0 at hbeat
  omega

/-! ### 4B. Pathway A (PR #1 `HalfOverlap` & `NoAmpSharing`) on `concreteProjectedMachine` -/

theorem SemanticRopeDAG.nodup_provOf (D : SemanticRopeDAG) (i : Nat) :
    NodupNat (D.provOf i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [SemanticRopeDAG.provOf.eq_def]
    split
    · rename_i l r m hget
      split
      · rename_i hlr
        dsimp only
        have hu : NodupNat (unionNodup (D.provOf l) (D.provOf r)) :=
          nodup_unionNodup _ _ (ih l hlr.1) (ih r hlr.2)
        split
        · split
          · exact hu
          · rename_i hnot
            apply NodupNat.cons _ hu
            intro hmem
            exact hnot ((memBool_eq_true_iff m.semId _).mpr hmem)
        · exact hu
      · exact NodupNat.nil
    · exact NodupNat.nil

theorem SemanticRopeDAG.provOf_subset_allSemIds (D : SemanticRopeDAG) (i : Nat) (hi : i < D.size) :
    ∀ s, s ∈ D.provOf i → s ∈ D.allSemIds := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hs
    rw [SemanticRopeDAG.provOf.eq_def] at hs
    split at hs
    · rename_i l r m hget
      split at hs
      · rename_i hlr
        dsimp only at hs
        have hmem_u : ∀ x, x ∈ unionNodup (D.provOf l) (D.provOf r) → x ∈ D.allSemIds := by
          intro x hx
          rcases (mem_unionNodup x _ _).mp hx with hl | hr
          · exact ih l hlr.1 (Nat.lt_trans hlr.1 hi) x hl
          · exact ih r hlr.2 (Nat.lt_trans hlr.2 hi) x hr
        split at hs
        · split at hs
          · exact hmem_u s hs
          · rcases List.mem_cons.mp hs with rfl | hrest
            · have hsid : D.semIdOf i = m.semId := by
                simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, hget, SemNode.info]
              rw [← hsid]
              exact D.semId_mem_allSemIds hi
            · exact hmem_u s hrest
        · exact hmem_u s hs
      · cases hs
    · cases hs

theorem SemanticRopeDAG.provOf_length_le_size (D : SemanticRopeDAG) (i : Nat) (hi : i < D.size) :
    (D.provOf i).length ≤ D.size := by
  rw [← D.allSemIds_length]
  exact length_le_of_nodup_subset (D.provOf i) D.allSemIds
    (D.nodup_provOf i) (D.provOf_subset_allSemIds i hi)

/-- PR #1 amplifying-class mass at DAG node `i`: `|provOf i| + 1`. -/
def SemanticRopeDAG.mass (D : SemanticRopeDAG) (i : Nat) : Nat :=
  (D.provOf i).length + 1

theorem SemanticRopeDAG.provOf_cat_eq (D : SemanticRopeDAG) {i l r : Nat} {m : SemMeta}
    (hget : D.nodes[i]? = some (.cat l r m)) :
    D.provOf i =
      let u := unionNodup (D.provOf l) (D.provOf r)
      if D.isSemAmp i then (if memBool m.semId u then u else m.semId :: u) else u := by
  have hwf := D.well_formed i l r m hget
  rw [SemanticRopeDAG.provOf.eq_def, hget]
  simp [hwf]

theorem SemanticRopeDAG.mass_children_le (D : SemanticRopeDAG) {i l r : Nat} {m : SemMeta}
    (hget : D.nodes[i]? = some (.cat l r m)) :
    D.mass l ≤ D.mass i ∧ D.mass r ≤ D.mass i := by
  have heq := D.provOf_cat_eq hget
  have hsub_u : ∀ x, x ∈ unionNodup (D.provOf l) (D.provOf r) → x ∈ D.provOf i := by
    intro x hx
    rw [heq]
    dsimp only
    split
    · split
      · exact hx
      · exact List.Mem.tail _ hx
    · exact hx
  unfold SemanticRopeDAG.mass
  constructor
  · have hlen := length_le_of_nodup_subset (D.provOf l) (D.provOf i) (D.nodup_provOf l)
      (fun x hx => hsub_u x ((mem_unionNodup x _ _).mpr (Or.inl hx)))
    omega
  · have hlen := length_le_of_nodup_subset (D.provOf r) (D.provOf i) (D.nodup_provOf r)
      (fun x hx => hsub_u x ((mem_unionNodup x _ _).mpr (Or.inr hx)))
    omega

/-- Base piece bound `BasePieceBound D B`: leaves and non-`[F, F]` (`ab ≠ 0`) nodes have `pieces ≤ B`. -/
def SemanticRopeDAG.BasePieceBound (D : SemanticRopeDAG) (B : Nat) : Prop :=
  1 ≤ B ∧ LeafPieceBound D B ∧ (∀ i, i < D.size → D.abOf i ≠ abZero → D.pieceCount i ≤ B)

/-- PR #1 local envelope condition `Fits D f`: room for both child budgets at every fresh amplification. -/
def SemanticRopeDAG.Fits (D : SemanticRopeDAG) (f : Nat → Nat) : Prop :=
  ∀ (i l r : Nat) (m : SemMeta), i < D.size → D.nodes[i]? = some (.cat l r m) →
    D.isSemAmp i = true → m.semId ∉ unionNodup (D.provOf l) (D.provOf r) →
    f (D.mass l) + f (D.mass r) ≤ f (D.mass i)

/-- PR #1 `HalfOverlap` condition directly on `SemanticRopeDAG`:
    at every fresh amplifying join, overlap is at most half the smaller child's mass. -/
def SemanticRopeDAG.HalfOverlap (D : SemanticRopeDAG) : Prop :=
  ∀ (i l r : Nat) (m : SemMeta), i < D.size → D.nodes[i]? = some (.cat l r m) →
    D.isSemAmp i = true → m.semId ∉ unionNodup (D.provOf l) (D.provOf r) →
    2 * max (D.mass l) (D.mass r) + min (D.mass l) (D.mass r) ≤ 2 * D.mass i

/-- Disjointness of sibling amplifying provenance (`NoAmpSharing`) directly on `SemanticRopeDAG`. -/
def SemanticRopeDAG.NoAmpSharing (D : SemanticRopeDAG) : Prop :=
  ∀ (i l r : Nat) (m : SemMeta), i < D.size → D.nodes[i]? = some (.cat l r m) →
    D.isSemAmp i = true → m.semId ∉ unionNodup (D.provOf l) (D.provOf r) →
    ∀ s, s ∈ D.provOf l → s ∉ D.provOf r

private theorem sq_overlap_aux {a b c : Nat} (hab : b ≤ a) (h : 2 * a + b ≤ 2 * c) :
    a * a + b * b ≤ c * c := by
  have step : b ≤ 2 * (c - a) := by omega
  have ac : a ≤ c := by omega
  have s1 := Nat.mul_le_mul_right b step
  have s2 := Nat.mul_le_mul_left (c - a) (show 2 * b ≤ c + a by omega)
  rw [Nat.mul_assoc] at s1
  rw [Nat.mul_left_comm, Nat.mul_add (c - a), Nat.sub_mul c a c,
      Nat.sub_mul c a a, Nat.mul_comm a c] at s2
  have s3 := Nat.mul_le_mul_right a ac
  have s4 := Nat.mul_le_mul_left c ac
  omega

theorem SemanticRopeDAG.halfOverlap_implies_fits_sq (D : SemanticRopeDAG)
    (h : D.HalfOverlap) : D.Fits (fun x => x * x) := by
  intro i l r m hi hget hamp hfresh
  have hstep := h i l r m hi hget hamp hfresh
  cases Nat.le_total (D.mass r) (D.mass l) with
  | inl e =>
    rw [Nat.max_eq_left e, Nat.min_eq_right e] at hstep
    exact sq_overlap_aux e hstep
  | inr e =>
    rw [Nat.max_eq_right e, Nat.min_eq_left e] at hstep
    rw [Nat.add_comm]
    exact sq_overlap_aux e hstep

theorem SemanticRopeDAG.noAmpSharing_implies_fits_id (D : SemanticRopeDAG)
    (h : D.NoAmpSharing) : D.Fits id := by
  intro i l r m hi hget hamp hfresh
  have hdisj := h i l r m hi hget hamp hfresh
  have heq := D.provOf_cat_eq hget
  have hmb : memBool m.semId (unionNodup (D.provOf l) (D.provOf r)) = false := by
    cases hc : memBool m.semId (unionNodup (D.provOf l) (D.provOf r))
    · rfl
    · exfalso; exact hfresh ((memBool_eq_true_iff m.semId _).mp hc)
  have hpi : D.provOf i = m.semId :: unionNodup (D.provOf l) (D.provOf r) := by
    rw [heq]; simp [hamp, hmb]
  have hlen := length_unionNodup_disjoint (D.provOf l) (D.provOf r) (D.nodup_provOf l) hdisj
  unfold id SemanticRopeDAG.mass
  rw [hpi, List.length_cons, hlen]
  omega

/-- **PR #1 Generic Piece-Envelope Theorem directly on `SemanticRopeDAG` (`[机证]`)**:
    For any monotone `f` with `1 ≤ f 1`, `BasePieceBound D B` and `D.Fits f` imply
    `D.pieceCount i ≤ 1 + (B - 1) * f (D.size + 1)` for every node `i < D.size`! -/
theorem theorem_pieceEnvelope_bound (D : SemanticRopeDAG) (f : Nat → Nat)
    (hmono : ∀ {x y}, x ≤ y → f x ≤ f y) (hpos : 1 ≤ f 1) (B : Nat)
    (hbase : D.BasePieceBound B) (hfits : D.Fits f) :
    ∀ i, i < D.size → D.pieceCount i ≤ 1 + (B - 1) * f (D.size + 1) := by
  have haux : ∀ i, i < D.size →
      D.pieceCount i - 1 ≤ (B - 1) * f (D.mass i) ∧
      ∀ s ∈ D.provOf i, ∀ j, j < D.size → D.semIdOf j = s →
        D.pieceCount j - 1 ≤ (B - 1) * f (D.mass i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hget : D.nodes[i]? = some (D.nodes[i]) := List.getElem?_eq_getElem hi
      cases hnd : D.nodes[i] with
      | leaf m =>
        rw [hnd] at hget
        have hpi : D.provOf i = [] := by
          rw [SemanticRopeDAG.provOf.eq_def, hget]
        have hpc : D.pieceCount i = m.pieces := by
          simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, hget, SemNode.info]
        have hleB : m.pieces ≤ B := hbase.2.1.2 i m hget
        have hf1 : 1 ≤ f (D.mass i) := by
          unfold SemanticRopeDAG.mass; rw [hpi]; exact hpos
        refine ⟨?_, ?_⟩
        · rw [hpc]
          exact Nat.le_trans (Nat.sub_le_sub_right hleB 1) (Nat.le_mul_of_pos_right _ hf1)
        · intro s hs; rw [hpi] at hs; cases hs
      | cat l r m =>
        rw [hnd] at hget
        have hwf := D.well_formed i l r m hget
        have hl_lt : l < D.size := Nat.lt_trans hwf.1 hi
        have hr_lt : r < D.size := Nat.lt_trans hwf.2 hi
        obtain ⟨hpl, hsl⟩ := ih l hwf.1 hl_lt
        obtain ⟨hpr, hsr⟩ := ih r hwf.2 hr_lt
        obtain ⟨hml, hmr⟩ := D.mass_children_le hget
        have hxl : (B - 1) * f (D.mass l) ≤ (B - 1) * f (D.mass i) :=
          Nat.mul_le_mul_left (B - 1) (hmono hml)
        have hxr : (B - 1) * f (D.mass r) ≤ (B - 1) * f (D.mass i) :=
          Nat.mul_le_mul_left (B - 1) (hmono hmr)
        have hold : ∀ s ∈ unionNodup (D.provOf l) (D.provOf r), ∀ j, j < D.size →
            D.semIdOf j = s → D.pieceCount j - 1 ≤ (B - 1) * f (D.mass i) := by
          intro s hs j hj hsid
          rcases (mem_unionNodup s _ _).mp hs with hsl_m | hsr_m
          · exact Nat.le_trans (hsl s hsl_m j hj hsid) hxl
          · exact Nat.le_trans (hsr s hsr_m j hj hsid) hxr
        have hroot : D.pieceCount i - 1 ≤ (B - 1) * f (D.mass i) := by
          by_cases hseen : m.semId ∈ unionNodup (D.provOf l) (D.provOf r)
          · have hsid_i : D.semIdOf i = m.semId := by
              simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, hget, SemNode.info]
            exact hold m.semId hseen i hi hsid_i
          · by_cases hamp : D.isSemAmp i = true
            · have hrcm_raw := D.rcm_zero i l r m hget
              have hgl : D.nodes[l]? = some (D.nodes[l]) := List.getElem?_eq_getElem hl_lt
              have hgr : D.nodes[r]? = some (D.nodes[r]) := List.getElem?_eq_getElem hr_lt
              have hrcm : D.pieceCount i + 1 ≤ D.pieceCount l + D.pieceCount r := by
                unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
                rw [hgl, hgr] at hrcm_raw
                rw [hget, hgl, hgr]
                exact hrcm_raw
              have hposl : 1 ≤ D.pieceCount l := by
                unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
                rw [hgl]; exact D.pos_pieces l _ hgl
              have hposr : 1 ≤ D.pieceCount r := by
                unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
                rw [hgr]; exact D.pos_pieces r _ hgr
              have hsubadd : D.pieceCount i - 1 ≤ (D.pieceCount l - 1) + (D.pieceCount r - 1) := by omega
              have hfit := Nat.mul_le_mul_left (B - 1) (hfits i l r m hi hget hamp hseen)
              rw [Nat.mul_add] at hfit
              exact Nat.le_trans hsubadd (Nat.le_trans (Nat.add_le_add hpl hpr) hfit)
            · by_cases hab0 : D.abOf i = abZero
              · have hpc_i : D.pieceCount i = m.pieces := by
                  simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, hget, SemNode.info]
                have hmab : m.ab = abZero := by
                  simpa [SemanticRopeDAG.abOf, SemanticRopeDAG.infoOf, hget, SemNode.info] using hab0
                have hnotlt : ¬ (max (D.pieceCount l) (D.pieceCount r) < m.pieces) := by
                  intro hlt
                  have htr : D.isSemAmp i = true := by
                    unfold SemanticRopeDAG.isSemAmp
                    rw [hget]
                    dsimp only
                    rw [hmab]
                    simp [hlt]
                  exact hamp htr
                have hl' := Nat.le_trans hpl hxl
                have hr' := Nat.le_trans hpr hxr
                omega
              · have hleB : D.pieceCount i ≤ B := hbase.2.2 i hi hab0
                have hfpos : 1 ≤ f (D.mass i) :=
                  Nat.le_trans hpos (hmono (by unfold SemanticRopeDAG.mass; omega))
                exact Nat.le_trans (Nat.sub_le_sub_right hleB 1) (Nat.le_mul_of_pos_right _ hfpos)
        refine ⟨hroot, ?_⟩
        intro s hs j hj hsid
        rw [D.provOf_cat_eq hget] at hs
        dsimp only at hs
        split at hs
        · split at hs
          · exact hold s hs j hj hsid
          · rcases List.mem_cons.mp hs with rfl | hrest
            · have hsid_i : D.semIdOf i = m.semId := by
                simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, hget, SemNode.info]
              have hpeq : D.pieceCount j = D.pieceCount i :=
                D.quot_pieceCount_eq hj hi (by rw [hsid, hsid_i])
              rw [hpeq]
              exact hroot
            · exact hold s hrest j hj hsid
        · exact hold s hs j hj hsid
  intro i hi
  have hm_le : D.mass i ≤ D.size + 1 := by
    unfold SemanticRopeDAG.mass
    have := D.provOf_length_le_size i hi
    omega
  have h1 := (haux i hi).1
  have h2 := Nat.mul_le_mul_left (B - 1) (hmono hm_le)
  omega

/-- Pathway A hypothesis (`HalfOverlap` on reachable nets of `M`). -/
def ReachableHalfOverlap (M : ProjectedMachine) (B : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    M.Reaches ct u N → N.dag.BasePieceBound B ∧ N.dag.HalfOverlap

/-- Pathway A strong hypothesis (`NoAmpSharing` on reachable nets of `M`). -/
def ReachableNoAmpSharing (M : ProjectedMachine) (B : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    M.Reaches ct u N → N.dag.BasePieceBound B ∧ N.dag.NoAmpSharing

/-- **Pathway A Headline Theorem (`theorem_pathwayA_halfOverlap_implies_detPolyRAM`, `[机证]`)**:
    PR #1 `HalfOverlap` on reachable states of `concreteProjectedMachine` yields:
    - Quadratic `P_max`: `N.maxPieces ≤ (100 * B + 1) * (n + u + 1)^2`,
    - `PolyPSlpBound concreteProjectedMachine`,
    - Degree-4 deterministic polynomial RAM (`FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 4`),
    - Refutation of `Slit_L1 concreteProjectedMachine`! -/
theorem theorem_pathwayA_halfOverlap_implies_detPolyRAM (B : Nat)
    (hHO : ReachableHalfOverlap concreteProjectedMachine B) :
    (∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPieces ≤ (100 * B + 1) * (ct.term.size + u + 1) ^ 2) ∧
    PolyPSlpBound concreteProjectedMachine ∧
    FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 4 ∧
    FullUTLC_DetPolyRAM concreteProjectedMachine ∧
    ¬ Slit_L1 concreteProjectedMachine := by
  have hmaxP : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPieces ≤ (100 * B + 1) * (ct.term.size + u + 1) ^ 2 := by
    intro ct u N hR
    rcases hHO ct u N hR with ⟨hb, ho⟩
    have hfits := N.dag.halfOverlap_implies_fits_sq ho
    have hgr := (theorem_concrete_25rule_linear_dag_growth ct u hR).2
    let m := ct.term.size + u + 1
    have hsz1 : N.dag.size + 1 ≤ 10 * m := by omega
    unfold S8S10Net.maxPieces
    apply maxOverWires_le
    intro w hw
    have hwi := N.wires_in_dag w hw
    have hp := theorem_pieceEnvelope_bound N.dag (fun x => x * x)
      (fun h => Nat.mul_le_mul h h) (Nat.le_refl 1) B hb hfits w.ropeId hwi
    have hsq : (N.dag.size + 1) * (N.dag.size + 1) ≤ (10 * m) * (10 * m) :=
      Nat.mul_le_mul hsz1 hsz1
    have h100 : (10 * m) * (10 * m) = 100 * m ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      calc (10 * m) * (10 * m)
          = 10 * (m * (10 * m)) := Nat.mul_assoc ..
        _ = 10 * ((10 * m) * m) := by rw [Nat.mul_comm m (10 * m)]
        _ = 10 * (10 * (m * m)) := by rw [Nat.mul_assoc]
        _ = 100 * (m * m) := by rw [← Nat.mul_assoc]
    have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    have hstep1 : 1 + (B - 1) * ((N.dag.size + 1) * (N.dag.size + 1)) ≤ 1 + B * (100 * m ^ 2) := by
      have := Nat.mul_le_mul (Nat.sub_le B 1) (h100 ▸ hsq)
      omega
    have hstep2 : 1 + B * (100 * m ^ 2) ≤ (100 * B + 1) * m ^ 2 := by
      have hcomm : B * (100 * m ^ 2) = (100 * B) * m ^ 2 := by
        rw [← Nat.mul_assoc, Nat.mul_comm B 100]
      have hadd : (100 * B + 1) * m ^ 2 = (100 * B) * m ^ 2 + m ^ 2 := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans hp (Nat.le_trans hstep1 hstep2)
  have hpslp : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPSlp ≤ (100 * B + 1) * (ct.term.size + u + 1) ^ 2 :=
    fun ct u N hR => Nat.le_trans (maxPSlp_le_maxPieces N) (hmaxP ct u N hR)
  have hdeg4 : FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 4 :=
    theorem_pslp_poly_implies_detPolyRAM_deg concreteProjectedMachine (100 * B + 1) 2 hpslp
  have hpoly : FullUTLC_DetPolyRAM concreteProjectedMachine := ⟨4, hdeg4⟩
  have hnotSlit : ¬ Slit_L1 concreteProjectedMachine :=
    theorem_quasipoly_shuts_slitL1 concreteProjectedMachine
      (theorem_detPolyRAM_implies_quasipoly concreteProjectedMachine hpoly)
  exact ⟨hmaxP, ⟨100 * B + 1, 2, hpslp⟩, hdeg4, hpoly, hnotSlit⟩

/-- **Pathway A Strong Corollary (`theorem_pathwayA_noAmpSharing_implies_cubic_detPolyRAM`, `[机证]`)**:
    `NoAmpSharing` on reachable states of `concreteProjectedMachine` yields linear `P_max`
    and Cubic (`Deg 3`) deterministic polynomial RAM! -/
theorem theorem_pathwayA_noAmpSharing_implies_cubic_detPolyRAM (B : Nat)
    (hNoSh : ReachableNoAmpSharing concreteProjectedMachine B) :
    (∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPieces ≤ (10 * B + 1) * (ct.term.size + u + 1)) ∧
    FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 3 ∧
    FullUTLC_DetPolyRAM concreteProjectedMachine ∧
    ¬ Slit_L1 concreteProjectedMachine := by
  have hmaxP : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPieces ≤ (10 * B + 1) * (ct.term.size + u + 1) := by
    intro ct u N hR
    rcases hNoSh ct u N hR with ⟨hb, hnsh⟩
    have hfits := N.dag.noAmpSharing_implies_fits_id hnsh
    have hgr := (theorem_concrete_25rule_linear_dag_growth ct u hR).2
    let m := ct.term.size + u + 1
    have hsz1 : N.dag.size + 1 ≤ 10 * m := by omega
    unfold S8S10Net.maxPieces
    apply maxOverWires_le
    intro w hw
    have hwi := N.wires_in_dag w hw
    have hp := theorem_pieceEnvelope_bound N.dag id
      (fun h => h) (Nat.le_refl 1) B hb hfits w.ropeId hwi
    have hstep1 : 1 + (B - 1) * (N.dag.size + 1) ≤ 1 + B * (10 * m) := by
      have := Nat.mul_le_mul (Nat.sub_le B 1) hsz1
      omega
    have hstep2 : 1 + B * (10 * m) ≤ (10 * B + 1) * m := by
      have hcomm : B * (10 * m) = (10 * B) * m := by
        rw [← Nat.mul_assoc, Nat.mul_comm B 10]
      have hadd : (10 * B + 1) * m = (10 * B) * m + m := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans hp (Nat.le_trans hstep1 hstep2)
  have hpslp : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPSlp ≤ (10 * B + 1) * (ct.term.size + u + 1) ^ 1 := by
    intro ct u N hR
    rw [Nat.pow_one]
    exact Nat.le_trans (maxPSlp_le_maxPieces N) (hmaxP ct u N hR)
  have hdeg3 : FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 3 :=
    theorem_pslp_poly_implies_detPolyRAM_deg concreteProjectedMachine (10 * B + 1) 1 hpslp
  have hpoly : FullUTLC_DetPolyRAM concreteProjectedMachine := ⟨3, hdeg3⟩
  have hnotSlit : ¬ Slit_L1 concreteProjectedMachine :=
    theorem_quasipoly_shuts_slitL1 concreteProjectedMachine
      (theorem_detPolyRAM_implies_quasipoly concreteProjectedMachine hpoly)
  exact ⟨hmaxP, hdeg3, hpoly, hnotSlit⟩

/-! ### 4C. Pathway B (`44D` `DiamondDepth = O(log(n+u))`) on `concreteProjectedMachine` -/

theorem le_maxBelow_of_lt (f : Nat → Nat) (k : Nat) :
    ∀ i, i < k → f i ≤ maxBelow f k := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [maxBelow]
    by_cases hik : i < k
    · exact Nat.le_trans (ih i hik) (Nat.le_max_left _ _)
    · have hieq : i = k := by omega
      subst hieq
      exact Nat.le_max_right _ _

theorem SemanticRopeDAG.diamondDepth_le_max (D : SemanticRopeDAG) {i : Nat} (hi : i < D.size) :
    D.diamondDepth i ≤ D.maxDiamondDepth :=
  le_maxBelow_of_lt (fun j => D.diamondDepth j) D.size i hi

/-- **Exact Exponential-in-`DiamondDepth` Piece Bound (`[机证]`)**:
    Under `LeafPieceBound D B0`, every DAG node `i < D.size` satisfies
    `D.pieceCount i ≤ B0 * 2 ^ (D.diamondDepth i)`. -/
theorem theorem_pieceCount_le_pow2_diamondDepth (D : SemanticRopeDAG) (B0 : Nat)
    (hlb : LeafPieceBound D B0) :
    ∀ i, i < D.size → D.pieceCount i ≤ B0 * 2 ^ (D.diamondDepth i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget : D.nodes[i]? = some (D.nodes[i]) := List.getElem?_eq_getElem hi
    cases hnd : D.nodes[i] with
    | leaf m =>
      rw [hnd] at hget
      have hdd : D.diamondDepth i = 0 := by
        rw [SemanticRopeDAG.diamondDepth.eq_def]
        split
        · rename_i l r m' hc; rw [hget] at hc; cases hc
        · rfl
      have hpc : D.pieceCount i = m.pieces := by
        simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, hget, SemNode.info]
      rw [hdd, hpc]
      simpa using hlb.2 i m hget
    | cat l r m =>
      rw [hnd] at hget
      have hwf := D.well_formed i l r m hget
      have hl_lt : l < D.size := Nat.lt_trans hwf.1 hi
      have hr_lt : r < D.size := Nat.lt_trans hwf.2 hi
      have hpl := ih l hwf.1 hl_lt
      have hpr := ih r hwf.2 hr_lt
      have hdd_eq : D.diamondDepth i =
          (if D.isDoubling i then 1 else 0) + max (D.diamondDepth l) (D.diamondDepth r) := by
        rw [SemanticRopeDAG.diamondDepth.eq_def]
        split
        · rename_i l' r' m' hc
          rw [hget] at hc; injection hc with hceq; injection hceq with hl' hr' hm'
          subst hl'; subst hr'; rfl
        · rename_i hne; exact absurd hget (hne l r m)
      have hgl : D.nodes[l]? = some (D.nodes[l]) := List.getElem?_eq_getElem hl_lt
      have hgr : D.nodes[r]? = some (D.nodes[r]) := List.getElem?_eq_getElem hr_lt
      have hpc_i : D.pieceCount i = m.pieces := by
        simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, hget, SemNode.info]
      by_cases hdub : D.isDoubling i = true
      · rw [hdd_eq, hdub]; simp only [ite_true]
        have hrcm_raw := D.rcm_zero i l r m hget
        have hrcm : D.pieceCount i + 1 ≤ D.pieceCount l + D.pieceCount r := by
          unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
          rw [hgl, hgr] at hrcm_raw
          rw [hget, hgl, hgr]
          exact hrcm_raw
        have hm1 : 2 ^ D.diamondDepth l ≤ 2 ^ max (D.diamondDepth l) (D.diamondDepth r) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hm2 : 2 ^ D.diamondDepth r ≤ 2 ^ max (D.diamondDepth l) (D.diamondDepth r) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        have hsum : D.pieceCount l + D.pieceCount r ≤
            B0 * 2 ^ max (D.diamondDepth l) (D.diamondDepth r) +
            B0 * 2 ^ max (D.diamondDepth l) (D.diamondDepth r) :=
          Nat.add_le_add (Nat.le_trans hpl (Nat.mul_le_mul_left B0 hm1))
            (Nat.le_trans hpr (Nat.mul_le_mul_left B0 hm2))
        have hpow : B0 * 2 ^ (1 + max (D.diamondDepth l) (D.diamondDepth r)) =
            B0 * 2 ^ max (D.diamondDepth l) (D.diamondDepth r) +
            B0 * 2 ^ max (D.diamondDepth l) (D.diamondDepth r) := by
          rw [Nat.add_comm 1 _, Nat.pow_succ, ← Nat.mul_assoc]
          omega
        omega
      · rw [hdd_eq]
        have hfalse : D.isDoubling i = false := by
          cases hc : D.isDoubling i
          · rfl
          · exact absurd hc hdub
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hnotlt : ¬ (max (D.pieceCount l) (D.pieceCount r) < m.pieces) := by
          intro hlt
          have htr : D.isDoubling i = true := by
            unfold SemanticRopeDAG.isDoubling
            rw [hget]
            exact decide_eq_true hlt
          exact hdub htr
        have hm1 : 2 ^ D.diamondDepth l ≤ 2 ^ max (D.diamondDepth l) (D.diamondDepth r) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hm2 : 2 ^ D.diamondDepth r ≤ 2 ^ max (D.diamondDepth l) (D.diamondDepth r) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        have h1 := Nat.le_trans hpl (Nat.mul_le_mul_left B0 hm1)
        have h2 := Nat.le_trans hpr (Nat.mul_le_mul_left B0 hm2)
        rw [hpc_i]
        omega

/-- Pathway B hypothesis (`DiamondDepth = O(log(n+u))`) on `M` —
    Notice **ZERO `LeafPieceBound` assumption** is needed on `concreteProjectedMachine`! -/
def BoundedLogDiamondDepthOn (M : ProjectedMachine) (C K : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    M.Reaches ct u N → N.dag.maxDiamondDepth ≤ C * log2Nat (ct.term.size + u + 1) + K

/-- **Pathway B Headline Theorem (`theorem_pathwayB_diamondDepth_implies_detPolyRAM`, `[机证]`)**:
    Combining `BoundedLogDiamondDepthOn concreteProjectedMachine C K` with our UNCONDITIONAL
    `theorem_concrete_reachable_leafPieceBound_3` yields:
    - Polynomial `P_max`: `N.maxPieces ≤ 3 * 2 ^ K * (n + u + 1) ^ C`,
    - `PolyPSlpBound concreteProjectedMachine`,
    - `FullUTLC_DetPolyRAM_Deg concreteProjectedMachine (C + 2)`,
    - Refutation of `Slit_L1 concreteProjectedMachine`! -/
theorem theorem_pathwayB_diamondDepth_implies_detPolyRAM (C K : Nat)
    (hDD : BoundedLogDiamondDepthOn concreteProjectedMachine C K) :
    (∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPieces ≤ 3 * 2 ^ K * (ct.term.size + u + 1) ^ C) ∧
    PolyPSlpBound concreteProjectedMachine ∧
    FullUTLC_DetPolyRAM_Deg concreteProjectedMachine (C + 2) ∧
    FullUTLC_DetPolyRAM concreteProjectedMachine ∧
    ¬ Slit_L1 concreteProjectedMachine := by
  have hmaxP : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPieces ≤ 3 * 2 ^ K * (ct.term.size + u + 1) ^ C := by
    intro ct u N hR
    have hlb3 : LeafPieceBound N.dag 3 := theorem_concrete_reachable_leafPieceBound_3 ct u hR
    have hdd := hDD ct u N hR
    let m := ct.term.size + u + 1
    unfold S8S10Net.maxPieces
    apply maxOverWires_le
    intro w hw
    have hwi := N.wires_in_dag w hw
    have hp := theorem_pieceCount_le_pow2_diamondDepth N.dag 3 hlb3 w.ropeId hwi
    have hdm : N.dag.diamondDepth w.ropeId ≤ C * log2Nat m + K :=
      Nat.le_trans (N.dag.diamondDepth_le_max hwi) hdd
    have hpow1 : 2 ^ N.dag.diamondDepth w.ropeId ≤ 2 ^ (C * log2Nat m + K) :=
      Nat.pow_le_pow_right (by omega) hdm
    have hpow2 : 2 ^ (C * log2Nat m + K) ≤ 2 ^ K * m ^ C := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ (C * log2Nat m)) (2 ^ K)]
      apply Nat.mul_le_mul_left (2 ^ K)
      rw [Nat.mul_comm C (log2Nat m), Nat.pow_mul]
      exact Nat.pow_le_pow_left (pow2_log2Nat_le (by omega)) C
    have hstep := Nat.mul_le_mul_left 3 (Nat.le_trans hpow1 hpow2)
    rw [← Nat.mul_assoc] at hstep
    exact Nat.le_trans hp hstep
  have hpslp : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      concreteProjectedMachine.Reaches ct u N →
      N.maxPSlp ≤ 3 * 2 ^ K * (ct.term.size + u + 1) ^ C :=
    fun ct u N hR => Nat.le_trans (maxPSlp_le_maxPieces N) (hmaxP ct u N hR)
  have hdeg : FullUTLC_DetPolyRAM_Deg concreteProjectedMachine (C + 2) :=
    theorem_pslp_poly_implies_detPolyRAM_deg concreteProjectedMachine (3 * 2 ^ K) C hpslp
  have hpoly : FullUTLC_DetPolyRAM concreteProjectedMachine := ⟨C + 2, hdeg⟩
  have hnotSlit : ¬ Slit_L1 concreteProjectedMachine :=
    theorem_quasipoly_shuts_slitL1 concreteProjectedMachine
      (theorem_detPolyRAM_implies_quasipoly concreteProjectedMachine hpoly)
  exact ⟨hmaxP, ⟨3 * 2 ^ K, C, hpslp⟩, hdeg, hpoly, hnotSlit⟩

/-! ### 4D. Pathway C (`cdd102` + `45B/C` Run-Bounded Cut Automaton + Reflection-Key `ANN` Separation) -/

/-- Run-length encoded binary stack `RLEStack` for the `cdd102` / `45B-C` Cut Automaton. -/
abbrev RLEStack := List (Bool × Nat)

/-- Canonical RLE invariant: positive run counts and strictly alternating adjacent bits. -/
def RLEStack.IsCanonical : RLEStack → Prop
  | [] => True
  | [(_, c)] => 1 ≤ c
  | (b1, c1) :: (b2, c2) :: rest => 1 ≤ c1 ∧ b1 ≠ b2 ∧ RLEStack.IsCanonical ((b2, c2) :: rest)

def RLEStack.runCount (st : RLEStack) : Nat := st.length

/-- Push one bit onto a canonical `RLEStack`. -/
def rlePush (b : Bool) : RLEStack → RLEStack
  | [] => [(b, 1)]
  | (b0, c) :: rest =>
    if b == b0 then (b0, c + 1) :: rest else (b, 1) :: (b0, c) :: rest

/-- Pop one bit from a canonical `RLEStack`. -/
def rlePopOne : RLEStack → Option (Bool × RLEStack)
  | [] => none
  | (b, c) :: rest =>
    match c with
    | 0 => rlePopOne rest
    | 1 => some (b, rest)
    | k + 2 => some (b, (b, k + 1) :: rest)

/-- Exact Thompson-`F` generator `X` action on `RLEStack`:
    `00 ↦ 0`, `01 ↦ 10`, `1 ↦ 11`. -/
def cutStepX (st : RLEStack) : RLEStack :=
  match rlePopOne st with
  | none => []
  | some (true, st1) => rlePush true (rlePush true st1)
  | some (false, st1) =>
    match rlePopOne st1 with
    | none => [(false, 1)]
    | some (false, st2) => rlePush false st2
    | some (true, st2) => rlePush true (rlePush false st2)

/-- Exact Thompson-`F` inverse generator `X⁻¹` action on `RLEStack`:
    `0 ↦ 00`, `10 ↦ 01`, `11 ↦ 1`. -/
def cutStepXInv (st : RLEStack) : RLEStack :=
  match rlePopOne st with
  | none => []
  | some (false, st1) => rlePush false (rlePush false st1)
  | some (true, st1) =>
    match rlePopOne st1 with
    | none => [(true, 1)]
    | some (false, st2) => rlePush false (rlePush true st2)
    | some (true, st2) => rlePush true st2

/-- Exact lifted generator `[f]` action on `RLEStack`: fixes `0 · w`, maps `1 · w ↦ 1 · f(w)`. -/
def cutStepLift (f : RLEStack → RLEStack) (st : RLEStack) : RLEStack :=
  match rlePopOne st with
  | none => []
  | some (false, st1) => rlePush false st1
  | some (true, st1) => rlePush true (f st1)

/-- Kernel-verified sanity check: `cutStepXInv` inverts `cutStepX` on canonical RLE stacks! -/
theorem cutStepX_inv_sanity :
    cutStepXInv (cutStepX [(false, 3), (true, 2)]) = [(false, 3), (true, 2)] ∧
    cutStepXInv (cutStepX [(false, 1), (true, 4), (false, 2)]) = [(false, 1), (true, 4), (false, 2)] ∧
    cutStepXInv (cutStepX [(true, 2), (false, 5)]) = [(true, 2), (false, 5)] := by
  decide

/-- Boundedness predicate for canonical cut-automaton stacks:
    at most `b` runs, every run length in `[1, L]`. -/
def RLEBounded (b L : Nat) (st : RLEStack) : Prop :=
  st.IsCanonical ∧ st.runCount ≤ b ∧ ∀ p ∈ st, 1 ≤ p.2 ∧ p.2 ≤ L

/-- Finite enumerator of canonical `RLEStack`s of exact length `k` starting with bit `b`. -/
def enumWithHead (b : Bool) : Nat → Nat → List RLEStack
  | 0, _ => []
  | 1, L => (List.range L).map (fun c => [(b, c + 1)])
  | k + 2, L =>
    (List.range L).flatMap (fun c =>
      (enumWithHead (!b) (k + 1) L).map (fun tl => (b, c + 1) :: tl))

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hf : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (List.Mem.head as), ih (fun x hx => hf x (List.Mem.tail a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem enumWithHead_length (k L : Nat) :
    ∀ b : Bool, (enumWithHead b (k + 1) L).length = L ^ (k + 1) := by
  induction k with
  | zero =>
    intro b
    simp [enumWithHead, List.length_map, List.length_range]
  | succ k ih =>
    intro b
    unfold enumWithHead
    rw [length_flatMap_const (List.range L) _ (L ^ (k + 1))]
    · rw [List.length_range, Nat.mul_comm, ← Nat.pow_succ]
    · intro c _
      rw [List.length_map, ih (!b)]

theorem mem_enumWithHead (k L : Nat) :
    ∀ (b : Bool) (c : Nat) (tl : RLEStack),
      RLEStack.IsCanonical ((b, c) :: tl) →
      tl.length = k →
      (∀ p ∈ ((b, c) :: tl), 1 ≤ p.2 ∧ p.2 ≤ L) →
      ((b, c) :: tl) ∈ enumWithHead b (k + 1) L := by
  induction k with
  | zero =>
    intro b c tl _ hlen hbnd
    cases tl with
    | nil =>
      have hc := hbnd (b, c) (List.Mem.head _)
      unfold enumWithHead
      apply List.mem_map.mpr
      refine ⟨c - 1, List.mem_range.mpr (by omega), ?_⟩
      have heq : c - 1 + 1 = c := by omega
      rw [heq]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro b c tl hcan hlen hbnd
    cases tl with
    | nil => simp at hlen
    | cons p rest =>
      rcases p with ⟨b2, c2⟩
      have hcan1 := hcan
      unfold RLEStack.IsCanonical at hcan1
      have hbne : b ≠ b2 := hcan1.2.1
      have hcan_tl : RLEStack.IsCanonical ((b2, c2) :: rest) := hcan1.2.2
      have hb2 : b2 = !b := by cases b <;> cases b2 <;> simp_all
      subst hb2
      have hrec := ih (!b) c2 rest hcan_tl (by simp at hlen; omega)
        (fun q hq => hbnd q (List.Mem.tail _ hq))
      have hc := hbnd (b, c) (List.Mem.head _)
      unfold enumWithHead
      apply List.mem_flatMap.mpr
      refine ⟨c - 1, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨(!b, c2) :: rest, hrec, ?_⟩
      have heq : c - 1 + 1 = c := by omega
      rw [heq]

/-- Complete finite state-space enumerator of all canonical `RLEStack`s with
    `runCount ≤ b` and max run length `≤ L`. -/
def enumRLEStacks (b L : Nat) : List RLEStack :=
  [[]] ++ (List.range b).flatMap (fun k =>
    enumWithHead false (k + 1) L ++ enumWithHead true (k + 1) L)

theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (M : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a (List.Mem.head as)
    have h2 := ih (fun x hx => hf x (List.Mem.tail a hx))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Run-Bounded Cut-Automaton State-Space Theorem (`theorem_rle_stack_card_bound`, `[机证]`)**:
    1. Every canonical `RLEStack` with `runCount ≤ b` and all run lengths in `[1, L]`
       belongs to `enumRLEStacks b L`,
    2. `(enumRLEStacks b L).length ≤ 2 * (b + 1) * (L + 1) ^ b`! -/
theorem theorem_rle_stack_card_bound (b L : Nat) :
    (∀ st : RLEStack, RLEBounded b L st → st ∈ enumRLEStacks b L) ∧
    (enumRLEStacks b L).length ≤ 2 * (b + 1) * (L + 1) ^ b := by
  constructor
  · intro st hst
    rcases hst with ⟨hcan, hrc, hbnd⟩
    unfold enumRLEStacks
    cases st with
    | nil => exact List.Mem.head _
    | cons p rest =>
      rcases p with ⟨bit, c⟩
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      have hlt : rest.length < b := by
        unfold RLEStack.runCount at hrc; simp at hrc; omega
      refine ⟨rest.length, List.mem_range.mpr hlt, ?_⟩
      have hmem := mem_enumWithHead rest.length L bit c rest hcan rfl hbnd
      cases bit
      · exact List.mem_append_left _ hmem
      · exact List.mem_append_right _ hmem
  · unfold enumRLEStacks
    simp only [List.length_append, List.length_singleton]
    have hfm : ((List.range b).flatMap (fun k =>
        enumWithHead false (k + 1) L ++ enumWithHead true (k + 1) L)).length ≤
        b * (2 * (L + 1) ^ b) := by
      have hle := length_flatMap_le (List.range b)
        (fun k => enumWithHead false (k + 1) L ++ enumWithHead true (k + 1) L)
        (2 * (L + 1) ^ b)
      rw [List.length_range] at hle
      apply hle
      intro k hk
      have hkb : k < b := List.mem_range.mp hk
      rw [List.length_append, enumWithHead_length k L false, enumWithHead_length k L true]
      have hpow1 : L ^ (k + 1) ≤ (L + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      have hpow2 : (L + 1) ^ (k + 1) ≤ (L + 1) ^ b :=
        Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega)
      have hpow := Nat.le_trans hpow1 hpow2
      omega
    have hpos : 1 ≤ (L + 1) ^ b := Nat.one_le_pow b (L + 1) (by omega)
    have hmul : 2 * (b + 1) * (L + 1) ^ b = b * (2 * (L + 1) ^ b) + 2 * (L + 1) ^ b := by
      calc 2 * (b + 1) * (L + 1) ^ b
          = (2 * b + 2) * (L + 1) ^ b := by rw [Nat.mul_add, Nat.mul_one]
        _ = (2 * b) * (L + 1) ^ b + 2 * (L + 1) ^ b := Nat.add_mul ..
        _ = b * (2 * (L + 1) ^ b) + 2 * (L + 1) ^ b := by
            rw [Nat.mul_comm 2 b, Nat.mul_assoc]
    omega

/-- Operational reachability of concrete `OpNet` states on `concreteProjectedMachine`. -/
def opOutputs : Nat → OpNet → List OpNet
  | 0, s => [s]
  | u + 1, s => ((activePairs s).map (fireActivePair s)).flatMap (opOutputs u)

def OpReaches (ct : ClosedTerm) (u : Nat) (s : OpNet) : Prop :=
  s ∈ opOutputs u (translateOp ct)

theorem opOutputs_map_project (u : Nat) (s : OpNet) :
    (opOutputs u s).map projectOpNet = concreteProjectedMachine.outputs u s := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih =>
    simp only [opOutputs, ProjectedMachine.outputs, concreteProjectedMachine, List.map_flatMap]
    congr 1
    funext t
    exact ih t

theorem opReaches_projects_to_reaches (ct : ClosedTerm) (u : Nat) {s : OpNet}
    (h : OpReaches ct u s) :
    concreteProjectedMachine.Reaches ct u (projectOpNet s) := by
  unfold ProjectedMachine.Reaches concreteProjectedMachine
  change projectOpNet s ∈ concreteProjectedMachine.outputs u (translateOp ct)
  rw [← opOutputs_map_project u (translateOp ct)]
  exact List.mem_map_of_mem h

/-- **Concrete Online-BK Work Cost**:
    Sums beta-free `[w]X` splicing (`u + 1`), reflection-key `ANN` online equality checks
    (`(u + 1) * (n + u + 1)^2`), and memoized `(WordDAG node × RLEStack)` cut-automaton `COMM`
    resolution (`(u + 1) * (dagSize + 1) * (|enumRLEStacks b L| + 1)`). -/
def OnlineBKWorkCost (n u dagSize b L : Nat) : Nat :=
  (u + 1) + (u + 1) * (n + u + 1) ^ 2 +
  (u + 1) * (dagSize + 1) * ((enumRLEStacks b L).length + 1)

/-- **Reflection-Key `ANN` Separation Hypothesis (`ReflKeyANNSeparation`)**:
    On reachable `OpNet` states of `concreteProjectedMachine`, exact geometric `dupPos_dupNeg`
    annihilation coincides with free-product reflection-key equality in `* C₂`, with key length
    bounded by `n + u + 1`. -/
def ReflKeyANNSeparation : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
    ∀ (ap : ActivePair), ap ∈ activePairs s → ap.rule = .dupPos_dupNeg →
      ∀ (up vn : OpNode), findNode s.nodes ap.posId = some up → findNode s.nodes ap.negId = some vn →
        (DyadPos.cmp ((s.words.paOf up.fanWord).comp (s.words.paOf ap.wordId) |>.evalPt DyadPos.one)
            ((s.words.paOf vn.fanWord).evalPt DyadPos.one) = .eq ↔
          reduceRefl up.reflKey = reduceRefl vn.reflKey) ∧
        (reduceRefl up.reflKey).length ≤ ct.term.size + u + 1 ∧
        (reduceRefl vn.reflKey).length ≤ ct.term.size + u + 1

/-- **Run-Bounded Correct-Side Cut Hypothesis (`RunBoundedCorrectSideCut cutQueries b C_L d_L`)**:
    On every reachable `OpNet` state `s` of `ct` at step `u`, every correct-side cut query stack
    in `cutQueries s` is a canonical `RLEStack` of at most `b = O(1)` runs and run lengths
    `≤ C_L * (n + u + 1)^d_L`. -/
def RunBoundedCorrectSideCut (cutQueries : OpNet → List RLEStack) (b C_L d_L : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
    ∀ st ∈ cutQueries s, RLEBounded b (C_L * (ct.term.size + u + 1) ^ d_L) st

/-- **Online-BK Deterministic Polynomial-Time RAM Target** on `concreteProjectedMachine`. -/
def OnlineBK_DetPolyRAM (b C_L d_L : Nat) : Prop :=
  ∃ C deg : Nat, ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
    OnlineBKWorkCost ct.term.size u (projectOpNet s).dag.size b
      (C_L * (ct.term.size + u + 1) ^ d_L) ≤ C * (ct.term.size + u + 1) ^ deg

/-- **Pathway C Headline Theorem (`theorem_pathwayC_runBoundedCut_reflKey_implies_onlineBKPolyRAM`, `[机证]`)**:
    Under `ReflKeyANNSeparation` and `RunBoundedCorrectSideCut cutQueries b C_L d_L`
    (`b = O(1)`, `L = poly(n + u)`), ALL four online-BK components hold on `concreteProjectedMachine`:
    1. Unconditional linear DAG growth `≤ 9 * (n + u + 1)`,
    2. Exact reflection-key `ANN` equivalence + `O(n + u)` key length work bound on every reachable `dupPos_dupNeg` pair,
    3. Every reachable cut-query stack `st ∈ cutQueries s` hits the finite memo table `enumRLEStacks b L`,
    4. Explicit deterministic polynomial-time online-BK bound `OnlineBK_DetPolyRAM b C_L d_L`
       with degree `max 3 (b * d_L + 2)`! -/
theorem theorem_pathwayC_runBoundedCut_reflKey_implies_onlineBKPolyRAM
    (cutQueries : OpNet → List RLEStack) (b C_L d_L : Nat)
    (hRefl : ReflKeyANNSeparation)
    (hCut : RunBoundedCorrectSideCut cutQueries b C_L d_L) :
    (∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
      (projectOpNet s).dag.size ≤ 9 * (ct.term.size + u + 1)) ∧
    (∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
      ∀ (ap : ActivePair), ap ∈ activePairs s → ap.rule = .dupPos_dupNeg →
        ∀ (up vn : OpNode), findNode s.nodes ap.posId = some up → findNode s.nodes ap.negId = some vn →
          (DyadPos.cmp ((s.words.paOf up.fanWord).comp (s.words.paOf ap.wordId) |>.evalPt DyadPos.one)
              ((s.words.paOf vn.fanWord).evalPt DyadPos.one) = .eq ↔
            reduceRefl up.reflKey = reduceRefl vn.reflKey) ∧
          (reduceRefl up.reflKey).length + (reduceRefl vn.reflKey).length ≤ 2 * (ct.term.size + u + 1)) ∧
    (∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
      ∀ st ∈ cutQueries s, st ∈ enumRLEStacks b (C_L * (ct.term.size + u + 1) ^ d_L)) ∧
    OnlineBK_DetPolyRAM b C_L d_L := by
  have hdag : ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
      (projectOpNet s).dag.size ≤ 9 * (ct.term.size + u + 1) := by
    intro ct u s hs
    exact (theorem_concrete_25rule_linear_dag_growth ct u (opReaches_projects_to_reaches ct u hs)).2
  have hann : ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
      ∀ (ap : ActivePair), ap ∈ activePairs s → ap.rule = .dupPos_dupNeg →
        ∀ (up vn : OpNode), findNode s.nodes ap.posId = some up → findNode s.nodes ap.negId = some vn →
          (DyadPos.cmp ((s.words.paOf up.fanWord).comp (s.words.paOf ap.wordId) |>.evalPt DyadPos.one)
              ((s.words.paOf vn.fanWord).evalPt DyadPos.one) = .eq ↔
            reduceRefl up.reflKey = reduceRefl vn.reflKey) ∧
          (reduceRefl up.reflKey).length + (reduceRefl vn.reflKey).length ≤ 2 * (ct.term.size + u + 1) := by
    intro ct u s hs ap hap hrule up vn hup hvn
    rcases hRefl ct u s hs ap hap hrule up vn hup hvn with ⟨heq, hl1, hl2⟩
    exact ⟨heq, by omega⟩
  have hmem : ∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
      ∀ st ∈ cutQueries s, st ∈ enumRLEStacks b (C_L * (ct.term.size + u + 1) ^ d_L) :=
    fun ct u s hs st hst => (theorem_rle_stack_card_bound b _).1 st (hCut ct u s hs st hst)
  refine ⟨hdag, hann, hmem, ?_⟩
  let deg := max 3 (b * d_L + 2)
  let Ctot := 2 + 30 * (b + 1) * (C_L + 1) ^ b
  refine ⟨Ctot, deg, ?_⟩
  intro ct u s hs
  let m := ct.term.size + u + 1
  let L := C_L * m ^ d_L
  have hm_pos : 1 ≤ m := by omega
  have hdag_le : (projectOpNet s).dag.size + 1 ≤ 10 * m := by
    have := hdag ct u s hs; omega
  have hcard : (enumRLEStacks b L).length ≤ 2 * (b + 1) * (L + 1) ^ b :=
    (theorem_rle_stack_card_bound b L).2
  have hL1 : L + 1 ≤ (C_L + 1) * m ^ d_L := by
    have hmp : 1 ≤ m ^ d_L := Nat.one_le_pow d_L m hm_pos
    have hadd : (C_L + 1) * m ^ d_L = C_L * m ^ d_L + m ^ d_L := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hLb : (L + 1) ^ b ≤ (C_L + 1) ^ b * m ^ (b * d_L) := by
    have hp1 : (L + 1) ^ b ≤ ((C_L + 1) * m ^ d_L) ^ b := Nat.pow_le_pow_left hL1 b
    have hp2 : ((C_L + 1) * m ^ d_L) ^ b = (C_L + 1) ^ b * (m ^ d_L) ^ b := Nat.mul_pow _ _ b
    have hp3 : (m ^ d_L) ^ b = m ^ (b * d_L) := by
      rw [← Nat.pow_mul, Nat.mul_comm d_L b]
    rw [hp2, hp3] at hp1
    exact hp1
  have hcard1 : (enumRLEStacks b L).length + 1 ≤ 3 * (b + 1) * (L + 1) ^ b := by
    have hp : 1 ≤ (L + 1) ^ b := Nat.one_le_pow b (L + 1) (by omega)
    have hbp : 1 ≤ (b + 1) * (L + 1) ^ b :=
      Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (Nat.succ_pos b) hp)
    have h2 : 2 * (b + 1) * (L + 1) ^ b = 2 * ((b + 1) * (L + 1) ^ b) := Nat.mul_assoc ..
    have h3 : 3 * (b + 1) * (L + 1) ^ b = 3 * ((b + 1) * (L + 1) ^ b) := Nat.mul_assoc ..
    omega
  have hterm1 : u + 1 ≤ m ^ 3 := by
    have hm1 : u + 1 ≤ m := by omega
    have hm3 : m ≤ m ^ 3 := by
      simpa [Nat.pow_one] using Nat.pow_le_pow_right hm_pos (by omega : 1 ≤ 3)
    exact Nat.le_trans hm1 hm3
  have hterm2 : (u + 1) * m ^ 2 ≤ m ^ 3 := by
    have hu : u + 1 ≤ m := by omega
    have h3 : m ^ 3 = m * m ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h3]
    exact Nat.mul_le_mul_right (m ^ 2) hu
  have hterm3 : (u + 1) * ((projectOpNet s).dag.size + 1) * ((enumRLEStacks b L).length + 1) ≤
      30 * (b + 1) * (C_L + 1) ^ b * m ^ (b * d_L + 2) := by
    have hu : u + 1 ≤ m := by omega
    have hstep1 : (u + 1) * ((projectOpNet s).dag.size + 1) ≤ m * (10 * m) :=
      Nat.mul_le_mul hu hdag_le
    have hstep2 : (enumRLEStacks b L).length + 1 ≤
        3 * (b + 1) * ((C_L + 1) ^ b * m ^ (b * d_L)) :=
      Nat.le_trans hcard1 (Nat.mul_le_mul_left (3 * (b + 1)) hLb)
    have hprod := Nat.mul_le_mul hstep1 hstep2
    have heq : m * (10 * m) * (3 * (b + 1) * ((C_L + 1) ^ b * m ^ (b * d_L))) =
        30 * (b + 1) * (C_L + 1) ^ b * m ^ (b * d_L + 2) := by
      have hm2 : m ^ (b * d_L + 2) = m ^ (b * d_L) * m * m := by
        rw [Nat.pow_succ, Nat.pow_succ]
      rw [hm2]
      calc m * (10 * m) * (3 * (b + 1) * ((C_L + 1) ^ b * m ^ (b * d_L)))
          = 10 * (m * m) * (3 * (b + 1) * (C_L + 1) ^ b * m ^ (b * d_L)) := by
              rw [Nat.mul_left_comm m 10 m, ← Nat.mul_assoc (3 * (b + 1))]
        _ = (10 * (3 * (b + 1) * (C_L + 1) ^ b)) * (m ^ (b * d_L) * (m * m)) := by
              rw [Nat.mul_assoc 10 (m * m), Nat.mul_left_comm (m * m) (3 * (b + 1) * (C_L + 1) ^ b),
                  ← Nat.mul_assoc 10, Nat.mul_comm (m * m) (m ^ (b * d_L))]
        _ = 30 * (b + 1) * (C_L + 1) ^ b * (m ^ (b * d_L) * m * m) := by
              rw [← Nat.mul_assoc (m ^ (b * d_L)) m m]
              congr 1
              rw [← Nat.mul_assoc 10 (3 * (b + 1)), ← Nat.mul_assoc 10 3]
    rw [heq] at hprod
    exact hprod
  have hm3_deg : m ^ 3 ≤ m ^ deg := Nat.pow_le_pow_right hm_pos (Nat.le_max_left _ _)
  have hmb_deg : m ^ (b * d_L + 2) ≤ m ^ deg := Nat.pow_le_pow_right hm_pos (Nat.le_max_right _ _)
  unfold OnlineBKWorkCost
  change (u + 1) + (u + 1) * m ^ 2 +
    (u + 1) * ((projectOpNet s).dag.size + 1) * ((enumRLEStacks b L).length + 1) ≤ Ctot * m ^ deg
  have h1 := Nat.le_trans hterm1 hm3_deg
  have h2 := Nat.le_trans hterm2 hm3_deg
  have h3 := Nat.le_trans hterm3 (Nat.mul_le_mul_left (30 * (b + 1) * (C_L + 1) ^ b) hmb_deg)
  have hsum_eq : Ctot * m ^ deg = 2 * m ^ deg + 30 * (b + 1) * (C_L + 1) ^ b * m ^ deg := by
    change (2 + 30 * (b + 1) * (C_L + 1) ^ b) * m ^ deg = _
    rw [Nat.add_mul]
  omega

/-! ### 4E. Grand Master Capstone (`track45f_concrete_projected_machine_master`, `[机证]`) -/

/-- **Track 45F Grand Master Theorem (`track45f_concrete_projected_machine_master`, `[机证]`)**:
    Closes PR #2's operational-instantiation gap concretely in standalone `Init`-only Lean `4.24.0`:
    1. **Explicit `44F` Audit Regression (`Raw44FRegression`)**: raw `44F` traces refute
       `DetQuasiPolyRAM`, refute `LeafPieceBound B0` for every `B0`, and separate strictly from
       every `ProjectedMachine`.
    2. **Real Executable 25-Rule Beta-Free (`[w]X`) Reducer & `concreteProjectedMachine`**:
       `9 ERA + 11 DEMAND + 5 splicing = 25` rules (`≤ 8` allocs/step), unconditional linear DAG
       growth (`≤ 9 * (n + u + 1)`), unconditional `LeafPieceBound N.dag 3`, and exact work
       dominance (`compWork ≤ 2 * maxPSlp + 1 ∧ evalPtWork ≤ maxPSlp`).
    3. **Permanent Kernel-Verified Defeat of `OneStep.lean` & Multi-Step Sanity**:
       on `ii = (λx. x)(λx. x)`, `concreteProjectedMachine` has 1 active pair and EVERY 1-step
       state satisfies `maxPSlp ≤ 4` (uniquely `maxPSlp = 1`); multi-step `(λx. x x)(λy. y)`
       maintains `maxPSlp ≤ 4` across `u = 0, 1, 2, 3`.
    4. **Unified 3-Pathway Boss-1 Collapse on `concreteProjectedMachine`**:
       - **Pathway A (PR #1 `HalfOverlap` / `NoAmpSharing`)** ⇒ Quadratic / Linear `P_max` ⇒
         `Deg 4` / `Deg 3` `FullUTLC_DetPolyRAM concreteProjectedMachine` & `¬ Slit_L1`;
       - **Pathway B (`44D` `DiamondDepth`, ZERO `LeafPieceBound` assumption)** ⇒ Polynomial `P_max`
         ⇒ `Deg (C + 2)` `FullUTLC_DetPolyRAM concreteProjectedMachine` & `¬ Slit_L1`;
       - **Pathway C (`cdd102` + `45B/C` Run-Bounded Cut Automaton + Reflection-Key `ANN`)** ⇒
         Finite state-space bound `≤ 2 * (b + 1) * (L + 1)^b` ⇒ `OnlineBK_DetPolyRAM`! -/
theorem track45f_concrete_projected_machine_master :
    -- (1) Honest 44F audit regression & strict separation from ProjectedMachine
    ((¬ (∃ c b : Nat, ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
          Raw44FRegression.Raw44FTrace u (Raw44FRegression.translate44F ct) N →
          SemanticRAMCost N ct.term.size u ≤
            (ct.term.size + u + 2) ^ (c * log2Nat (ct.term.size + u + 2) + b))) ∧
     (∀ B0 : Nat, ¬ (∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
          Raw44FRegression.Raw44FTrace u (Raw44FRegression.translate44F ct) N →
          LeafPieceBound N.dag B0)) ∧
     (∀ M : ProjectedMachine, ∃ N : S8S10Net,
          Raw44FRegression.Raw44FTrace 1 (Raw44FRegression.translate44F ii) N ∧
          ¬ M.Reaches ii 1 N)) ∧
    -- (2) Concrete 25-rule beta-free [w]X ProjectedMachine invariants & work dominance
    ((∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
          concreteProjectedMachine.Reaches ct u N →
          N.dag.size ≤ 9 * (ct.term.size + u + 1) ∧ LeafPieceBound N.dag 3) ∧
     (∀ (s : OpNet) (w1 w2 : Wire) (pt : DyadPos),
          w1 ∈ (projectOpNet s).wires → w2 ∈ (projectOpNet s).wires →
          compWork (s.words.paOf w1.ropeId).segs (s.words.paOf w2.ropeId).segs ≤
            2 * (projectOpNet s).maxPSlp + 1 ∧
          evalPtWork (s.words.paOf w1.ropeId).segs pt ≤ (projectOpNet s).maxPSlp)) ∧
    -- (3) Kernel-verified permanent defeat of OneStep.lean exploit & multi-step sanity
    (((activePairs (translateOp ii)).length = 1 ∧
      (∀ N : S8S10Net, concreteProjectedMachine.Reaches ii 1 N → N.maxPSlp ≤ 4) ∧
      (∃ N : S8S10Net, concreteProjectedMachine.Reaches ii 1 N ∧ N.maxPSlp = 1)) ∧
     ((∀ N, concreteProjectedMachine.Reaches dupIdTerm 0 N → N.maxPSlp ≤ 4) ∧
      (∀ N, concreteProjectedMachine.Reaches dupIdTerm 1 N → N.maxPSlp ≤ 4) ∧
      (∀ N, concreteProjectedMachine.Reaches dupIdTerm 2 N → N.maxPSlp ≤ 4) ∧
      (∀ N, concreteProjectedMachine.Reaches dupIdTerm 3 N → N.maxPSlp ≤ 4) ∧
      (∃ N, concreteProjectedMachine.Reaches dupIdTerm 3 N ∧ N.maxPSlp ≤ 4))) ∧
    -- (4A) Pathway A: PR #1 HalfOverlap & NoAmpSharing on concreteProjectedMachine
    ((∀ B : Nat, ReachableHalfOverlap concreteProjectedMachine B →
          PolyPSlpBound concreteProjectedMachine ∧
          FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 4 ∧
          FullUTLC_DetPolyRAM concreteProjectedMachine ∧
          ¬ Slit_L1 concreteProjectedMachine) ∧
     (∀ B : Nat, ReachableNoAmpSharing concreteProjectedMachine B →
          FullUTLC_DetPolyRAM_Deg concreteProjectedMachine 3 ∧
          FullUTLC_DetPolyRAM concreteProjectedMachine ∧
          ¬ Slit_L1 concreteProjectedMachine)) ∧
    -- (4B) Pathway B: 44D DiamondDepth on concreteProjectedMachine (ZERO LeafPieceBound assumption!)
    (∀ C K : Nat, BoundedLogDiamondDepthOn concreteProjectedMachine C K →
          PolyPSlpBound concreteProjectedMachine ∧
          FullUTLC_DetPolyRAM_Deg concreteProjectedMachine (C + 2) ∧
          FullUTLC_DetPolyRAM concreteProjectedMachine ∧
          ¬ Slit_L1 concreteProjectedMachine) ∧
    -- (4C) Pathway C: cdd102 + 45B/C Run-Bounded Cut Automaton + Reflection-Key ANN on concreteProjectedMachine
    ((∀ b L : Nat,
          (∀ st : RLEStack, RLEBounded b L st → st ∈ enumRLEStacks b L) ∧
          (enumRLEStacks b L).length ≤ 2 * (b + 1) * (L + 1) ^ b) ∧
     (∀ (cutQueries : OpNet → List RLEStack) (b C_L d_L : Nat),
          ReflKeyANNSeparation → RunBoundedCorrectSideCut cutQueries b C_L d_L →
          (∀ (ct : ClosedTerm) (u : Nat) (s : OpNet), OpReaches ct u s →
            ∀ st ∈ cutQueries s, st ∈ enumRLEStacks b (C_L * (ct.term.size + u + 1) ^ d_L)) ∧
          OnlineBK_DetPolyRAM b C_L d_L)) := by
  refine ⟨⟨Raw44FRegression.raw44F_refutes_detQuasiPolyRAM,
           Raw44FRegression.raw44F_refutes_leafPieceBound,
           Raw44FRegression.raw44F_strict_separation⟩,
          ⟨?_, ?_⟩,
          ⟨theorem_concrete_reducer_defeats_onestep_exploit,
           theorem_concrete_reducer_dupId_multistep⟩,
          ⟨?_, ?_⟩, ?_,
          ⟨theorem_rle_stack_card_bound, ?_⟩⟩
  · intro ct u N hR
    exact ⟨(theorem_concrete_25rule_linear_dag_growth ct u hR).2,
           theorem_concrete_reachable_leafPieceBound_3 ct u hR⟩
  · intro s w1 w2 pt hw1 hw2
    exact theorem_proxy_dominates_step_work s hw1 hw2 pt
  · intro B hHO
    exact (theorem_pathwayA_halfOverlap_implies_detPolyRAM B hHO).2
  · intro B hNoSh
    exact (theorem_pathwayA_noAmpSharing_implies_cubic_detPolyRAM B hNoSh).2
  · intro C K hDD
    exact (theorem_pathwayB_diamondDepth_implies_detPolyRAM C K hDD).2
  · intro cutQueries b C_L d_L hRefl hCut
    exact (theorem_pathwayC_runBoundedCut_reflKey_implies_onlineBKPolyRAM cutQueries b C_L d_L hRefl hCut).2.2

end S8S10.ConcreteProjectedS8S10Machine
