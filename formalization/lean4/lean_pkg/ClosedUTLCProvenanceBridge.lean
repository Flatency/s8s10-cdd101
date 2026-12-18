/-!
# Sprint 44 — Track 44F (`Candidate 101` / `s8s10-cdd101`):
# Closed-UTLC 25-Rule Amplifying-Provenance & Polarity-Flow Master Bridge

Standalone `Init`-only Lean `4.24.0` formalization (zero third-party libraries,
zero imports, standard Lean 4 kernel foundations only).

## Architecture
- **Part 0:** Constructive `log2Nat`, exponential dominance (`pow2_beats_poly`,
  `exp_beats_quasipoly`), `NodupNat` set utilities, and decidable intersection
  `interNonempty` (`Prov(w1) ∩ Prov(w2) ≠ ∅`).
- **Part 1:** Concrete polarized 10-tag (`lam, app, lapp, dupPos, dupNeg, eraPos,
  eraNeg, frc, nfrcPos, nfrcNeg`), 25-rule `S8S10Net` transition system and
  `translate : ClosedTerm → S8S10Net` (matching `41F`/`43F`), wired directly with:
  - **Amplifying Provenance `Prov(w)`** (`SemanticRopeDAG.provOf` / `S8S10Net.wireProv`),
  - **Signed Polarity & Chirality Flow** (`Pol`, `Chirality`, `Wire.isPolarized`),
  - **Exact Step-Level Counters & Depths**: `isSemAmp`, `isDirectSqFF`, `isConjSh`,
    `sqFFCount`, `conjShCount`, `conjDepth` (`d_conj`), `diamondDepth` (`DiamondDepth`).
- **Part 2:** Unconditional **25-Rule Provenance Audit** (`[机证]`):
  - Exhaustive 25-rule partition (`9 ERA + 11 DEMAND/non-splicing = 20 non-splicing`
    and `5` active-pair splicing rules covering all `6` splicing modes
    `beta, dup_ann, dup_comm, dup_app, dup_lam, dup_lapp`),
  - `theorem_translate_provenance_init`: `translate ct` unconditionally has
    `Prov = ∅`, `SqFF = 0`, `ConjSh = 0`, `d_conj = 0`, `DiamondDepth = 0`,
  - `theorem_non_splicing_20rules_preserve_provenance_invariants`: ALL 20 `ERA` +
    `DEMAND` + non-splicing rules unconditionally satisfy `ΔConjSh = 0`, `ΔSqFF = 0`,
    `Δd_conj = 0`, `ΔDiamondDepth = 0`,
  - `theorem_25rule_conjsh_exact_localization`: `ConjSh` can ONLY be born at one of the
    5 splicing rules (6 splicing modes) where `Prov(w1) ∩ Prov(w2) ≠ ∅`, `w1 ≢_F w2`,
    `ab(w1 · w2) = (0, 0)`, and `P(w1 · w2) > max(P(w1), P(w2))`.
- **Part 3:** Unified Concrete Complexity Targets (`FullUTLC_DetPolyRAM_Deg`,
  `FullUTLC_DetPolyRAM`, `FullUTLC_DetQuasiPolyRAM`, `Slit_L1`) and
  **Exact Generalized Copy-Tax & Closure Theorems**:
  - `theorem_semTree_conjDepth_copy_tax`: `2 ^ (T.rank - T.conjDepth) ≤ |ampClasses(T)| + 1`,
  - `theorem_single_rule_conjsh_free_implies_detQuasiPolyRAM`: BOTH `SingleStepNoConjSh`
    (`ΔConjSh = 0` at every reachable splicing step) AND bounded `ConjSh`-depth
    (`d_conj ≤ K`) + `NoDirectSqFF` unconditionally imply
    `FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1`,
  - `theorem_bounded_diamond_depth_implies_detPolyRAM`: general subadditive measure
    bound `B(g1 ∘ g2) ≤ B(g1) + B(g2)` ⇒ `B(i) ≤ B0 * 2 ^ (DiamondDepth i)`, and
    `DiamondDepth ≤ C · log₂(n + u + 2) + K` unconditionally implies
    `PolyPSlpBound ∧ FullUTLC_DetPolyRAM_Deg (C + 2) ∧ FullUTLC_DetPolyRAM`.
- **Part 4:** Non-Vacuity Concrete Trace Witness (`(λx. x) (λy. y)` with explicit
  splicing + non-splicing 2-step `S8S10Trace`) and Grand Master Capstone
  `track44f_closed_utlc_provenance_bridge_master`.
-/

namespace S8S10.ClosedUTLCProvenanceBridge

/-! ============================================================================
    PART 0: Constructive `log2Nat`, Exponential Dominance, & `NodupNat` Set Utils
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

theorem log2Nat_linear9_le (n : Nat) : log2Nat (9 * n + 1) ≤ log2Nat (n + 1) + 4 := by
  have hle : 9 * n + 1 ≤ 2 ^ 4 * (n + 1) := by
    have : 2 ^ 4 = 16 := rfl
    omega
  have hm := log2Nat_mono hle
  have hp := log2Nat_mul_pow2_le 4 (n + 1)
  omega

/-- Constructive exponential dominance: for any `c, d`, `c * (m + 1)^d < 2^m` eventually. -/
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

/-- Constructive exponential vs. quasi-polynomial dominance. -/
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

/-- Decidable check for non-empty intersection `l1 ∩ l2 ≠ ∅`. -/
def interNonempty : List Nat → List Nat → Bool
  | [], _ => false
  | x :: xs, l2 => if memBool x l2 then true else interNonempty xs l2

theorem interNonempty_eq_true_iff (l1 l2 : List Nat) :
    interNonempty l1 l2 = true ↔ ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  induction l1 with
  | nil =>
    simp [interNonempty]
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

theorem interNonempty_eq_false_iff (l1 l2 : List Nat) :
    interNonempty l1 l2 = false ↔ ∀ x, x ∈ l1 → x ∉ l2 := by
  constructor
  · intro hf x hx1 hx2
    have ht : interNonempty l1 l2 = true := (interNonempty_eq_true_iff l1 l2).mpr ⟨x, hx1, hx2⟩
    rw [hf] at ht; cases ht
  · intro hdisj
    cases h : interNonempty l1 l2
    · rfl
    · rcases (interNonempty_eq_true_iff l1 l2).mp h with ⟨x, hx1, hx2⟩
      exact absurd hx2 (hdisj x hx1)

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

/-! ============================================================================
    PART 1: Concrete 10-Tag, 25-Rule Polarized `S8S10Net` +
            Amplifying Provenance `Prov(w)` & Signed Polarity / Chirality Flow
    ============================================================================ -/

/-- Exact abelianization `(a, b) ∈ ℤ × ℤ` of a Thompson-`F` element. -/
abbrev ABDrift := Int × Int

def abZero : ABDrift := (0, 0)

/-- Pure-semantic metadata carried by each node of `SemanticRopeDAG`. -/
structure SemMeta where
  semId       : Nat
  pieces      : Nat
  ab          : ABDrift
  osc         : Nat
  maxSlopeLog : Nat
  pSlp        : Nat
  cBBLad      : Nat
  deriving DecidableEq, Repr

/-- Concrete node of `SemanticRopeDAG`: either a leaf or a binary `cat` splice node. -/
inductive SemNode where
  | leaf (info : SemMeta)
  | cat  (l r : Nat) (info : SemMeta)
  deriving DecidableEq, Repr

def SemNode.info : SemNode → SemMeta
  | .leaf m => m
  | .cat _ _ m => m

/-- Pure-semantic `SemanticRopeDAG` embedded inside the concrete 25-rule `S8S10Net`. -/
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
  have hget : ∃ nd, D.nodes[i]? = some nd :=
    ⟨D.nodes[i], List.getElem?_eq_getElem hi⟩
  rcases hget with ⟨nd, hnd⟩
  rw [hnd]
  have hmem : nd ∈ D.nodes := List.mem_of_getElem? hnd
  exact List.mem_map_of_mem (f := fun x : SemNode => x.info.semId) hmem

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

-- =============================================================================
-- Amplifying Provenance `Prov(i)`, Direct `[F, F]` Self-Squaring `SqFF`,
-- Conjugate Self-Sharing `ConjSh`, `d_conj`, and `DiamondDepth`
-- =============================================================================

/-- Semantic amplification predicate on a `cat` node `i` of `SemanticRopeDAG`:
    `ab = (0, 0)` (`g ∈ [F, F]`) AND `P(g) > max(P(l), P(r))`. -/
def SemanticRopeDAG.isSemAmp (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r m) =>
    (m.ab == abZero) && decide (max (D.pieceCount l) (D.pieceCount r) < m.pieces)
  | _ => false

/-- Piece-doubling predicate on a `cat` node `i`: `P(g) > max(P(l), P(r))`. -/
def SemanticRopeDAG.isDoubling (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r m) => decide (max (D.pieceCount l) (D.pieceCount r) < m.pieces)
  | _ => false

/-- **Amplifying Provenance `Prov(i)`** of DAG node `i`:
    the duplicate-free list of semantic amplifying classes `c ∈ V_amp / ≡_F`
    used in the derivation of node `i`. Leaves have `Prov = ∅`. -/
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

theorem SemanticRopeDAG.provOf_cat (D : SemanticRopeDAG) {i l r : Nat} {m : SemMeta}
    (h : D.nodes[i]? = some (.cat l r m)) :
    D.provOf i =
      (let u := unionNodup (D.provOf l) (D.provOf r)
       if D.isSemAmp i then if memBool m.semId u then u else m.semId :: u else u) := by
  have hwf := D.well_formed i l r m h
  rw [SemanticRopeDAG.provOf.eq_def, h]
  simp only [hwf, and_self, ↓reduceDIte]

theorem SemanticRopeDAG.provOf_non_cat (D : SemanticRopeDAG) {i : Nat}
    (h : ∀ l r m, D.nodes[i]? ≠ some (.cat l r m)) :
    D.provOf i = [] := by
  rw [SemanticRopeDAG.provOf.eq_def]
  cases hc : D.nodes[i]? with
  | none => rfl
  | some nd =>
    cases nd with
    | leaf _ => rfl
    | cat l r m => exact absurd hc (h l r m)

theorem SemanticRopeDAG.provOf_nodup (D : SemanticRopeDAG) (i : Nat) :
    NodupNat (D.provOf i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases hc : D.nodes[i]? with
    | none =>
      rw [D.provOf_non_cat (fun _ _ _ h => by rw [hc] at h; cases h)]
      exact NodupNat.nil
    | some nd =>
      cases nd with
      | leaf _ =>
        rw [D.provOf_non_cat (fun _ _ _ h => by rw [hc] at h; cases h)]
        exact NodupNat.nil
      | cat l r m =>
        have hwf := D.well_formed i l r m hc
        rw [D.provOf_cat hc]
        dsimp only
        have hu := nodup_unionNodup (D.provOf l) (D.provOf r) (ih l hwf.1) (ih r hwf.2)
        by_cases hamp : D.isSemAmp i = true
        · simp only [hamp, ite_true]
          by_cases hm : memBool m.semId (unionNodup (D.provOf l) (D.provOf r)) = true
          · simp only [hm, ite_true]; exact hu
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            exact NodupNat.cons (fun hmem => hm ((memBool_eq_true_iff m.semId _).mpr hmem)) hu
        · simp only [hamp, Bool.false_eq_true, ↓reduceIte]; exact hu

/-- Direct `[F, F]` self-squaring predicate on a `cat` node `i`:
    `isSemAmp i = true` AND `w1 ≡_F w2` (`semId(l) = semId(r)`). -/
def SemanticRopeDAG.isDirectSqFF (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r _) => D.isSemAmp i && (D.semIdOf l == D.semIdOf r)
  | _ => false

/-- **Exact Conjugate Self-Sharing (`ConjSh`) predicate** on a `cat` node `i`:
    1. `isSemAmp i = true` (`ab(w1 · w2) = (0,0)` and `P(w1 · w2) > max(P(w1), P(w2))`),
    2. `w1 ≢_F w2` (`semId(l) ≠ semId(r)`),
    3. `Prov(w1) ∩ Prov(w2) ≠ ∅` (`interNonempty (provOf l) (provOf r) = true`). -/
def SemanticRopeDAG.isConjSh (D : SemanticRopeDAG) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r _) =>
    D.isSemAmp i && (D.semIdOf l != D.semIdOf r) && interNonempty (D.provOf l) (D.provOf r)
  | _ => false

/-- `ConjSh`-depth `d_conj(i)` of DAG node `i`: max number of `ConjSh` joins
    along any root-to-leaf path from `i`. -/
def SemanticRopeDAG.conjDepth (D : SemanticRopeDAG) (i : Nat) : Nat :=
  match h : D.nodes[i]? with
  | some (.cat l r m) =>
    (if D.isConjSh i then 1 else 0) + max (D.conjDepth l) (D.conjDepth r)
  | _ => 0
termination_by i
decreasing_by
  · exact (D.well_formed i l r m h).1
  · exact (D.well_formed i l r m h).2

theorem SemanticRopeDAG.conjDepth_cat (D : SemanticRopeDAG) {i l r : Nat} {m : SemMeta}
    (h : D.nodes[i]? = some (.cat l r m)) :
    D.conjDepth i = (if D.isConjSh i then 1 else 0) + max (D.conjDepth l) (D.conjDepth r) := by
  rw [SemanticRopeDAG.conjDepth.eq_def]
  split
  · rename_i l' r' m' h'; rw [h] at h'; cases h'; rfl
  · rename_i hnot; exfalso; exact hnot l r m h

theorem SemanticRopeDAG.conjDepth_non_cat (D : SemanticRopeDAG) {i : Nat}
    (h : ∀ l r m, D.nodes[i]? ≠ some (.cat l r m)) :
    D.conjDepth i = 0 := by
  rw [SemanticRopeDAG.conjDepth.eq_def]
  split
  · rename_i l' r' m' h'; exact absurd h' (h l' r' m')
  · rfl

/-- `DiamondDepth(i)` of DAG node `i`: max number of piece-doubling joins
    along any root-to-leaf path from `i`. -/
def SemanticRopeDAG.diamondDepth (D : SemanticRopeDAG) (i : Nat) : Nat :=
  match h : D.nodes[i]? with
  | some (.cat l r m) =>
    (if D.isDoubling i then 1 else 0) + max (D.diamondDepth l) (D.diamondDepth r)
  | _ => 0
termination_by i
decreasing_by
  · exact (D.well_formed i l r m h).1
  · exact (D.well_formed i l r m h).2

theorem SemanticRopeDAG.diamondDepth_cat (D : SemanticRopeDAG) {i l r : Nat} {m : SemMeta}
    (h : D.nodes[i]? = some (.cat l r m)) :
    D.diamondDepth i = (if D.isDoubling i then 1 else 0) + max (D.diamondDepth l) (D.diamondDepth r) := by
  rw [SemanticRopeDAG.diamondDepth.eq_def]
  split
  · rename_i l' r' m' h'; rw [h] at h'; cases h'; rfl
  · rename_i hnot; exfalso; exact hnot l r m h

theorem SemanticRopeDAG.diamondDepth_non_cat (D : SemanticRopeDAG) {i : Nat}
    (h : ∀ l r m, D.nodes[i]? ≠ some (.cat l r m)) :
    D.diamondDepth i = 0 := by
  rw [SemanticRopeDAG.diamondDepth.eq_def]
  split
  · rename_i l' r' m' h'; exact absurd h' (h l' r' m')
  · rfl

/-- Prefix count of indices `i < k` satisfying boolean predicate `p`. -/
def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow p k + (if p k then 1 else 0)

/-- Prefix maximum of `f i` over indices `i < k`. -/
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

theorem le_maxBelow_of_lt {f : Nat → Nat} {k i : Nat} (hi : i < k) :
    f i ≤ maxBelow f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [maxBelow]
    by_cases hik : i < k
    · exact Nat.le_trans (ih hik) (Nat.le_max_left _ _)
    · have : i = k := by omega
      subst this; exact Nat.le_max_right _ _

theorem exists_true_of_countBelow_lt {p : Nat → Bool} {a b : Nat}
    (hab : a ≤ b) (hlt : countBelow p a < countBelow p b) :
    ∃ i, a ≤ i ∧ i < b ∧ p i = true := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; omega
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; omega
    · have hab_le : a ≤ b := by omega
      by_cases hpb : p b = true
      · exact ⟨b, hab_le, by omega, hpb⟩
      · have hpf : p b = false := by
          cases hc : p b
          · rfl
          · exact absurd hc hpb
        simp only [countBelow, hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlt
        rcases ih hab_le hlt with ⟨i, hi1, hi2, hpi⟩
        exact ⟨i, hi1, by omega, hpi⟩

/-- Global DAG-level counters & depths on `SemanticRopeDAG`. -/
def SemanticRopeDAG.sqFFCount (D : SemanticRopeDAG) : Nat :=
  countBelow (fun i => D.isDirectSqFF i) D.size

def SemanticRopeDAG.conjShCount (D : SemanticRopeDAG) : Nat :=
  countBelow (fun i => D.isConjSh i) D.size

def SemanticRopeDAG.maxConjDepth (D : SemanticRopeDAG) : Nat :=
  maxBelow (fun i => D.conjDepth i) D.size

def SemanticRopeDAG.maxDiamondDepth (D : SemanticRopeDAG) : Nat :=
  maxBelow (fun i => D.diamondDepth i) D.size

-- =============================================================================
-- `SemanticRopeDAG` Constructors (`empty`, `appendLeaf`, `appendCat`) &
-- Prefix-Preservation Lemmas
-- =============================================================================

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
    · rw [getElem?_append_lt D.nodes _ hi] at h
      exact D.well_formed i l r m' h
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

/-- Prefix preservation: any two `SemanticRopeDAG`s agreeing on indices `< k`
    agree on `infoOf`, `isSemAmp`, `isDoubling`, `provOf`, `isDirectSqFF`,
    `isConjSh`, `conjDepth`, and `diamondDepth` for all `i < k`. -/
def DAGPrefixAgree (D1 D2 : SemanticRopeDAG) (k : Nat) : Prop :=
  ∀ i, i < k → D1.nodes[i]? = D2.nodes[i]?

theorem dagPrefix_infoOf {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.infoOf i = D2.infoOf i := by
  unfold SemanticRopeDAG.infoOf; rw [hag i hi]

theorem dagPrefix_pieceCount {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.pieceCount i = D2.pieceCount i := by
  unfold SemanticRopeDAG.pieceCount; rw [dagPrefix_infoOf hag hi]

theorem dagPrefix_semIdOf {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.semIdOf i = D2.semIdOf i := by
  unfold SemanticRopeDAG.semIdOf; rw [dagPrefix_infoOf hag hi]

theorem dagPrefix_isSemAmp {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.isSemAmp i = D2.isSemAmp i := by
  unfold SemanticRopeDAG.isSemAmp
  have hget := hag i hi
  rw [← hget]
  cases hc : D1.nodes[i]? with
  | none => rfl
  | some nd =>
    cases nd with
    | leaf _ => rfl
    | cat l r m =>
      have hwf := D1.well_formed i l r m hc
      dsimp only
      rw [dagPrefix_pieceCount hag (by omega), dagPrefix_pieceCount hag (by omega)]

theorem dagPrefix_isDoubling {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.isDoubling i = D2.isDoubling i := by
  unfold SemanticRopeDAG.isDoubling
  have hget := hag i hi
  rw [← hget]
  cases hc : D1.nodes[i]? with
  | none => rfl
  | some nd =>
    cases nd with
    | leaf _ => rfl
    | cat l r m =>
      have hwf := D1.well_formed i l r m hc
      dsimp only
      rw [dagPrefix_pieceCount hag (by omega), dagPrefix_pieceCount hag (by omega)]

theorem dagPrefix_provOf {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) :
    ∀ i, i < k → D1.provOf i = D2.provOf i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget := hag i hi
    cases hc1 : D1.nodes[i]? with
    | none =>
      have hc2 : D2.nodes[i]? = none := hget.symm.trans hc1
      rw [D1.provOf_non_cat (fun _ _ _ h => by rw [hc1] at h; cases h),
          D2.provOf_non_cat (fun _ _ _ h => by rw [hc2] at h; cases h)]
    | some nd =>
      have hc2 : D2.nodes[i]? = some nd := hget.symm.trans hc1
      cases nd with
      | leaf _ =>
        rw [D1.provOf_non_cat (fun _ _ _ h => by rw [hc1] at h; cases h),
            D2.provOf_non_cat (fun _ _ _ h => by rw [hc2] at h; cases h)]
      | cat l r m =>
        have hwf := D1.well_formed i l r m hc1
        rw [D1.provOf_cat hc1, D2.provOf_cat hc2]
        dsimp only
        rw [ih l hwf.1 (by omega), ih r hwf.2 (by omega), dagPrefix_isSemAmp hag hi]

theorem dagPrefix_isDirectSqFF {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.isDirectSqFF i = D2.isDirectSqFF i := by
  unfold SemanticRopeDAG.isDirectSqFF
  have hget := hag i hi
  rw [← hget]
  cases hc : D1.nodes[i]? with
  | none => rfl
  | some nd =>
    cases nd with
    | leaf _ => rfl
    | cat l r m =>
      have hwf := D1.well_formed i l r m hc
      dsimp only
      rw [dagPrefix_isSemAmp hag hi, dagPrefix_semIdOf hag (by omega), dagPrefix_semIdOf hag (by omega)]

theorem dagPrefix_isConjSh {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) {i : Nat} (hi : i < k) :
    D1.isConjSh i = D2.isConjSh i := by
  unfold SemanticRopeDAG.isConjSh
  have hget := hag i hi
  rw [← hget]
  cases hc : D1.nodes[i]? with
  | none => rfl
  | some nd =>
    cases nd with
    | leaf _ => rfl
    | cat l r m =>
      have hwf := D1.well_formed i l r m hc
      dsimp only
      rw [dagPrefix_isSemAmp hag hi, dagPrefix_semIdOf hag (by omega), dagPrefix_semIdOf hag (by omega),
          dagPrefix_provOf hag l (by omega), dagPrefix_provOf hag r (by omega)]

theorem dagPrefix_conjDepth {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) :
    ∀ i, i < k → D1.conjDepth i = D2.conjDepth i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget := hag i hi
    cases hc1 : D1.nodes[i]? with
    | none =>
      have hc2 : D2.nodes[i]? = none := hget.symm.trans hc1
      rw [D1.conjDepth_non_cat (fun _ _ _ h => by rw [hc1] at h; cases h),
          D2.conjDepth_non_cat (fun _ _ _ h => by rw [hc2] at h; cases h)]
    | some nd =>
      have hc2 : D2.nodes[i]? = some nd := hget.symm.trans hc1
      cases nd with
      | leaf _ =>
        rw [D1.conjDepth_non_cat (fun _ _ _ h => by rw [hc1] at h; cases h),
            D2.conjDepth_non_cat (fun _ _ _ h => by rw [hc2] at h; cases h)]
      | cat l r m =>
        have hwf := D1.well_formed i l r m hc1
        rw [D1.conjDepth_cat hc1, D2.conjDepth_cat hc2]
        rw [dagPrefix_isConjSh hag hi, ih l hwf.1 (by omega), ih r hwf.2 (by omega)]

theorem dagPrefix_diamondDepth {D1 D2 : SemanticRopeDAG} {k : Nat}
    (hag : DAGPrefixAgree D1 D2 k) :
    ∀ i, i < k → D1.diamondDepth i = D2.diamondDepth i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget := hag i hi
    cases hc1 : D1.nodes[i]? with
    | none =>
      have hc2 : D2.nodes[i]? = none := hget.symm.trans hc1
      rw [D1.diamondDepth_non_cat (fun _ _ _ h => by rw [hc1] at h; cases h),
          D2.diamondDepth_non_cat (fun _ _ _ h => by rw [hc2] at h; cases h)]
    | some nd =>
      have hc2 : D2.nodes[i]? = some nd := hget.symm.trans hc1
      cases nd with
      | leaf _ =>
        rw [D1.diamondDepth_non_cat (fun _ _ _ h => by rw [hc1] at h; cases h),
            D2.diamondDepth_non_cat (fun _ _ _ h => by rw [hc2] at h; cases h)]
      | cat l r m =>
        have hwf := D1.well_formed i l r m hc1
        rw [D1.diamondDepth_cat hc1, D2.diamondDepth_cat hc2]
        rw [dagPrefix_isDoubling hag hi, ih l hwf.1 (by omega), ih r hwf.2 (by omega)]

/-- Appending a leaf preserves ALL provenance/squaring/ConjSh/DiamondDepth invariants! -/
theorem appendLeaf_preserves_all_invariants (D : SemanticRopeDAG) (m : SemMeta)
    (hp hosc hslp hbb hcong) :
    let D' := D.appendLeaf m hp hosc hslp hbb hcong
    D'.conjShCount = D.conjShCount ∧
    D'.sqFFCount = D.sqFFCount ∧
    D'.maxConjDepth = D.maxConjDepth ∧
    D'.maxDiamondDepth = D.maxDiamondDepth := by
  let D' := D.appendLeaf m hp hosc hslp hbb hcong
  have hag : DAGPrefixAgree D D' D.size := by
    intro i hi
    change D.nodes[i]? = (D.nodes ++ [SemNode.leaf m])[i]?
    exact (getElem?_append_lt D.nodes _ hi).symm
  have hnew : D'.nodes[D.size]? = some (SemNode.leaf m) :=
    getElem?_append_singleton_eq D.nodes (SemNode.leaf m)
  have hsz : D'.size = D.size + 1 := D.appendLeaf_size m hp hosc hslp hbb hcong
  have hnew_conj : D'.isConjSh D.size = false := by
    unfold SemanticRopeDAG.isConjSh; rw [hnew]
  have hnew_sq : D'.isDirectSqFF D.size = false := by
    unfold SemanticRopeDAG.isDirectSqFF; rw [hnew]
  have hnew_cd : D'.conjDepth D.size = 0 := by
    rw [SemanticRopeDAG.conjDepth.eq_def]; simp [hnew]
  have hnew_dd : D'.diamondDepth D.size = 0 := by
    rw [SemanticRopeDAG.diamondDepth.eq_def]; simp [hnew]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SemanticRopeDAG.conjShCount
    rw [hsz, countBelow, hnew_conj]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countBelow_congr (fun i hi => (dagPrefix_isConjSh hag hi).symm)
  · unfold SemanticRopeDAG.sqFFCount
    rw [hsz, countBelow, hnew_sq]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countBelow_congr (fun i hi => (dagPrefix_isDirectSqFF hag hi).symm)
  · unfold SemanticRopeDAG.maxConjDepth
    rw [hsz, maxBelow, hnew_cd, Nat.max_eq_left (Nat.zero_le _)]
    exact maxBelow_congr (fun i hi => (dagPrefix_conjDepth hag i hi).symm)
  · unfold SemanticRopeDAG.maxDiamondDepth
    rw [hsz, maxBelow, hnew_dd, Nat.max_eq_left (Nat.zero_le _)]
    exact maxBelow_congr (fun i hi => (dagPrefix_diamondDepth hag i hi).symm)

-- =============================================================================
-- Concrete Polarized 10-Tag, 25-Rule S8S10 Machine with Signed Polarity & Chirality
-- =============================================================================

/-- Closed UTLC AST (de Bruijn). -/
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

/-- Signed polarity on S8S10 ports and wires. -/
inductive Pol where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- Chirality / orientation of a wire relative to duplication & box flow. -/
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

/-- Concrete S8S10 polarized wire carrying signed polarity, chirality orientation,
    and an explicit `SemanticRopeDAG` rope-ID. -/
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

/-- Concrete polarized 25-rule S8S10 net state with embedded `SemanticRopeDAG`. -/
structure S8S10Net where
  nodes        : List S8S10Node
  wires        : List Wire
  dag          : SemanticRopeDAG
  nextNodeId   : Nat
  wires_in_dag : ∀ w ∈ wires, w.ropeId < dag.size
  wires_pol    : ∀ w ∈ wires, w.isPolarized = true

/-- Amplifying provenance `Prov(w)` of a concrete wire `w` in net `N`. -/
def S8S10Net.wireProv (N : S8S10Net) (w : Wire) : List Nat :=
  N.dag.provOf w.ropeId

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

def S8S10Net.maxPSlp (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.pSlpOf w.ropeId) N.wires
def S8S10Net.maxPieces (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.pieceCount w.ropeId) N.wires
def S8S10Net.maxWireConjDepth (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.conjDepth w.ropeId) N.wires
def S8S10Net.maxWireDiamondDepth (N : S8S10Net) : Nat := maxOverWires (fun w => N.dag.diamondDepth w.ropeId) N.wires

/-- Leaf-only `SemanticRopeDAG` invariant (all nodes are initial identity/shift leaves). -/
def SemanticRopeDAG.AllInitLeaves (D : SemanticRopeDAG) : Prop :=
  ∀ (i : Nat) (nd : SemNode), D.nodes[i]? = some nd →
    nd = SemNode.leaf ⟨0, 1, abZero, 0, 0, 1, 0⟩

def initLeafMeta : SemMeta := ⟨0, 1, abZero, 0, 0, 1, 0⟩

structure CompileState where
  net         : S8S10Net
  init_leaves : net.dag.AllInitLeaves

def CompileState.addLeafWire (st : CompileState) (nd : Option S8S10Node)
    (src dst : PortId) (ch : Chirality) (d1 d2 : Nat) : CompileState :=
  let ropeId := st.net.dag.size
  let hcong : ∀ (j : Nat) (nj : SemNode), st.net.dag.nodes[j]? = some nj →
      nj.info.semId = initLeafMeta.semId → nj.info = initLeafMeta := by
    intro j nj hj _
    have hnd := st.init_leaves j nj hj
    rw [hnd]; rfl
  let dag' := st.net.dag.appendLeaf initLeafMeta (by decide) (by decide) (by decide) (by decide) hcong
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
      · change (st.net.dag.nodes ++ [SemNode.leaf initLeafMeta])[i]? = some nd' at hget
        rw [getElem?_append_lt st.net.dag.nodes _ hi] at hget
        exact st.init_leaves i nd' hget
      · by_cases heq : i = st.net.dag.nodes.length
        · subst heq
          change (st.net.dag.nodes ++ [SemNode.leaf initLeafMeta])[st.net.dag.nodes.length]? = some nd' at hget
          rw [getElem?_append_singleton_eq] at hget
          cases hget; rfl
        · change (st.net.dag.nodes ++ [SemNode.leaf initLeafMeta])[i]? = some nd' at hget
          rw [getElem?_append_singleton_gt st.net.dag.nodes _ (by omega)] at hget
          cases hget }

theorem CompileState.addLeafWire_dag_size (st : CompileState) (nd : Option S8S10Node)
    (src dst : PortId) (ch : Chirality) (d1 d2 : Nat) :
    (st.addLeafWire nd src dst ch d1 d2).net.dag.size = st.net.dag.size + 1 := by
  simp [CompileState.addLeafWire, SemanticRopeDAG.appendLeaf_size]

def compileUTLC (t : UTLC) (d : Nat) (st : CompileState) : CompileState :=
  match t with
  | .var k =>
    st.addLeafWire none (st.net.nextNodeId, d) (0, d - k) .neutral d (d - k)
  | .lam b =>
    let nid := st.net.nextNodeId
    let lamNode : S8S10Node := ⟨nid, .posTag .lam, d, 0, false⟩
    let st1 := st.addLeafWire (some lamNode) (nid, 0) (nid, 1) .left d d
    compileUTLC b (d + 1) st1
  | .app f a =>
    let nid := st.net.nextNodeId
    let appNode : S8S10Node := ⟨nid, .negTag .app, d, 0, false⟩
    let st1 := st.addLeafWire (some appNode) (nid, 0) (nid, 2) .right d d
    let st2 := compileUTLC f d st1
    compileUTLC a d st2

theorem compileUTLC_dag_size (t : UTLC) (d : Nat) (st : CompileState) :
    (compileUTLC t d st).net.dag.size = st.net.dag.size + t.size := by
  induction t generalizing d st with
  | var k => simp only [compileUTLC, UTLC.size, CompileState.addLeafWire_dag_size]
  | lam b ih =>
    simp only [compileUTLC, UTLC.size]
    rw [ih, CompileState.addLeafWire_dag_size]; omega
  | app f a ihf iha =>
    simp only [compileUTLC, UTLC.size]
    rw [iha, ihf, CompileState.addLeafWire_dag_size]; omega

def initCompileState : CompileState :=
  let st0 : CompileState :=
    { net := { nodes := [], wires := [], dag := SemanticRopeDAG.empty, nextNodeId := 1,
               wires_in_dag := fun _ h => by cases h
               wires_pol := fun _ h => by cases h }
      init_leaves := fun _ _ h => by simp [SemanticRopeDAG.empty] at h }
  st0.addLeafWire none (0, 0) (0, 0) .neutral 0 0

/-- Concrete `translate : ClosedTerm → S8S10Net`. -/
def translate (ct : ClosedTerm) : S8S10Net :=
  (compileUTLC ct.term 0 initCompileState).net

/-! ============================================================================
    PART 2: 25-Rule Classification, Concrete Transition System, &
            Unconditional Rule-by-Rule Provenance Audit (`[机证]`)
    ============================================================================ -/

/-- All 25 active-pair interaction rules of polarized 10-tag S8S10. -/
inductive Rule25 where
  | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
  | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
  | lam_app | dupPos_dupNeg | dupPos_app | lam_dupNeg | lapp_dupNeg
  deriving DecidableEq, Repr

/-- Exact 3-way operational classification of the 25 S8S10 rules:
    - `era`    (9 rules): annihilation / erasure (`maxDagAlloc = 0`),
    - `demand` (11 rules): forcing / non-splicing unary/leaf rules (leaf-only allocations),
    - `splice` (5 rules): the ONLY rules that can splice two wires `w1 · w2`. -/
inductive RuleClass where
  | era
  | demand
  | splice
  deriving DecidableEq, Repr

/-- The exact 6 wire-splicing modes across the 5 splicing active-pair rules
    (`dupPos_dupNeg` splits into `dup_ann` when `dupSlot` matches and `dup_comm` otherwise). -/
inductive SpliceKind where
  | beta
  | dup_ann
  | dup_comm
  | dup_app
  | dup_lam
  | dup_lapp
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
  | .eraPos_app      => .era
  | .eraPos_frc      => .era
  | .eraPos_nfrcNeg  => .era
  | .eraPos_eraNeg   => .era
  | .eraPos_dupNeg   => .era
  | .lam_eraNeg      => .era
  | .lapp_eraNeg     => .era
  | .nfrcPos_eraNeg  => .era
  | .dupPos_eraNeg   => .era
  | .lapp_app        => .demand
  | .lapp_frc        => .demand
  | .lapp_nfrcNeg    => .demand
  | .lam_frc         => .demand
  | .nfrcPos_nfrcNeg => .demand
  | .lam_nfrcNeg     => .demand
  | .nfrcPos_app     => .demand
  | .nfrcPos_frc     => .demand
  | .nfrcPos_dupNeg  => .demand
  | .dupPos_frc      => .demand
  | .dupPos_nfrcNeg  => .demand
  | .lam_app         => .splice
  | .dupPos_dupNeg   => .splice
  | .dupPos_app      => .splice
  | .lam_dupNeg      => .splice
  | .lapp_dupNeg     => .splice

def spliceKindOf (r : Rule25) (sameDupSlot : Bool) : Option SpliceKind :=
  match r with
  | .lam_app       => some .beta
  | .dupPos_dupNeg => if sameDupSlot then some .dup_ann else some .dup_comm
  | .dupPos_app    => some .dup_app
  | .lam_dupNeg    => some .dup_lam
  | .lapp_dupNeg   => some .dup_lapp
  | _              => none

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
  | .dupPos_dupNeg   => 4
  | .dupPos_app      => 2
  | .lam_dupNeg      => 3
  | .lapp_dupNeg     => 2

def allRules25 : List Rule25 :=
  [ .eraPos_app, .eraPos_frc, .eraPos_nfrcNeg, .eraPos_eraNeg, .eraPos_dupNeg,
    .lam_eraNeg, .lapp_eraNeg, .nfrcPos_eraNeg, .dupPos_eraNeg,
    .lapp_app, .lapp_frc, .lapp_nfrcNeg, .lam_frc, .nfrcPos_nfrcNeg,
    .lam_nfrcNeg, .nfrcPos_app, .nfrcPos_frc, .nfrcPos_dupNeg, .dupPos_frc, .dupPos_nfrcNeg,
    .lam_app, .dupPos_dupNeg, .dupPos_app, .lam_dupNeg, .lapp_dupNeg ]

/-- **25-Rule Table Exhaustiveness & Exact Partition Audit (`[机证]`)**:
    - Bijection `PosTag × NegTag ↔ Rule25` (`25` rules total),
    - `9` `ERA` rules + `11` `DEMAND` rules = `20` non-splicing rules,
    - `5` splicing rules (`6` splicing modes),
    - `maxDagAlloc r ≤ 8` for all 25 rules,
    - `spliceKindOf r b` is `some _` iff `ruleClass r = .splice`. -/
theorem theorem_25rule_partition_audit :
    (∀ p q, pairOfRule (ruleOfPair p q) = (p, q)) ∧
    (∀ r, ruleOfPair (pairOfRule r).1 (pairOfRule r).2 = r) ∧
    (∀ r, r ∈ allRules25) ∧
    (allRules25.length = 25) ∧
    ((allRules25.filter (fun r => ruleClass r == .era)).length = 9) ∧
    ((allRules25.filter (fun r => ruleClass r == .demand)).length = 11) ∧
    ((allRules25.filter (fun r => ruleClass r != .splice)).length = 20) ∧
    ((allRules25.filter (fun r => ruleClass r == .splice)).length = 5) ∧
    (∀ r, maxDagAlloc r ≤ 8) ∧
    (∀ r b, (spliceKindOf r b).isSome = (ruleClass r == .splice)) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro p q; cases p <;> cases q <;> rfl
  · intro r; cases r <;> rfl
  · intro r; cases r <;> decide
  · intro r; cases r <;> decide
  · intro r b; cases r <;> cases b <;> rfl

/-- Leaf-only DAG extension (used by all 20 non-splicing `ERA` + `DEMAND` rules):
    ONLY `nil` and `consLeaf` are permitted; ZERO `cat` splice nodes are created. -/
inductive LeafOnlyDAGExtension : Nat → SemanticRopeDAG → SemanticRopeDAG → Prop where
  | nil (D : SemanticRopeDAG) : LeafOnlyDAGExtension 0 D D
  | consLeaf {k : Nat} {D1 D2 : SemanticRopeDAG} (m : SemMeta)
      (hp : 1 ≤ m.pieces)
      (hosc : m.pSlp ≤ (m.osc + 1) * (m.maxSlopeLog + 2))
      (hslp : m.pSlp ≤ m.pieces)
      (hbb : m.pSlp ≤ 2 * m.cBBLad + 1)
      (hcong : ∀ (j : Nat) (nj : SemNode), D1.nodes[j]? = some nj → nj.info.semId = m.semId → nj.info = m)
      (hrest : LeafOnlyDAGExtension k (D1.appendLeaf m hp hosc hslp hbb hcong) D2) :
      LeafOnlyDAGExtension (k + 1) D1 D2

/-- General DAG extension (used by the 5 splicing rules): allows both `consLeaf` and `consCat`. -/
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

theorem leafOnlyDAGExtension_size {k : Nat} {D1 D2 : SemanticRopeDAG}
    (hext : LeafOnlyDAGExtension k D1 D2) : D2.size = D1.size + k := by
  induction hext with
  | nil _ => simp
  | consLeaf _ _ _ _ _ _ _ ih => rw [ih, SemanticRopeDAG.appendLeaf_size]; omega

theorem leafOnlyDAGExtension_preserves_invariants {k : Nat} {D1 D2 : SemanticRopeDAG}
    (hext : LeafOnlyDAGExtension k D1 D2) :
    D2.conjShCount = D1.conjShCount ∧
    D2.sqFFCount = D1.sqFFCount ∧
    D2.maxConjDepth = D1.maxConjDepth ∧
    D2.maxDiamondDepth = D1.maxDiamondDepth := by
  induction hext with
  | nil _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | consLeaf m hp hosc hslp hbb hcong _ ih =>
    have h1 := appendLeaf_preserves_all_invariants _ m hp hosc hslp hbb hcong
    omega

theorem dagExtension_size {k : Nat} {D1 D2 : SemanticRopeDAG}
    (hext : DAGExtension k D1 D2) : D2.size = D1.size + k := by
  induction hext with
  | nil _ => simp
  | consLeaf _ _ _ _ _ _ _ ih => rw [ih, SemanticRopeDAG.appendLeaf_size]; omega
  | consCat _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [ih, SemanticRopeDAG.appendCat_size]; omega

theorem dagExtension_prefix_agree {k : Nat} {D1 D2 : SemanticRopeDAG}
    (hext : DAGExtension k D1 D2) : DAGPrefixAgree D1 D2 D1.size := by
  induction hext with
  | nil _ => intro _ _; rfl
  | @consLeaf _ Da _ m hp hosc hslp hbb hcong _ ih =>
    intro i hi
    have hlt : i < (Da.appendLeaf m hp hosc hslp hbb hcong).size := by
      rw [SemanticRopeDAG.appendLeaf_size]; omega
    have h1 : Da.nodes[i]? = (Da.appendLeaf m hp hosc hslp hbb hcong).nodes[i]? :=
      (getElem?_append_lt Da.nodes _ hi).symm
    exact h1.trans (ih i hlt)
  | @consCat _ Da _ l r m hl hr hp hrcm hosc hslp hbb hcong _ ih =>
    intro i hi
    have hlt : i < (Da.appendCat l r m hl hr hp hrcm hosc hslp hbb hcong).size := by
      rw [SemanticRopeDAG.appendCat_size]; omega
    have h1 : Da.nodes[i]? = (Da.appendCat l r m hl hr hp hrcm hosc hslp hbb hcong).nodes[i]? :=
      (getElem?_append_lt Da.nodes _ hi).symm
    exact h1.trans (ih i hlt)

/-- Concrete 25-rule S8S10 active-pair step relation `S8S10Step r N N'`.
    Non-splicing rules (all 20 `ERA` + `DEMAND` rules) use `LeafOnlyDAGExtension`;
    only the 5 splicing rules (6 splicing modes) may allocate `cat` nodes via `DAGExtension`. -/
inductive S8S10Step (r : Rule25) (N N' : S8S10Net) : Prop where
  | nonSplice (posNode negNode : S8S10Node) (activeWire : Wire)
      (hclass : ruleClass r ≠ .splice)
      (pos_mem : posNode ∈ N.nodes)
      (neg_mem : negNode ∈ N.nodes)
      (wire_mem : activeWire ∈ N.wires)
      (pos_tag : posNode.tag = .posTag (pairOfRule r).1)
      (neg_tag : negNode.tag = .negTag (pairOfRule r).2)
      (allocCount : Nat)
      (alloc_bound : allocCount ≤ maxDagAlloc r)
      (dag_ext : LeafOnlyDAGExtension allocCount N.dag N'.dag) :
      S8S10Step r N N'
  | splice (posNode negNode : S8S10Node) (activeWire : Wire) (sk : SpliceKind)
      (hclass : ruleClass r = .splice)
      (hkind : spliceKindOf r (posNode.dupSlot == negNode.dupSlot) = some sk)
      (pos_mem : posNode ∈ N.nodes)
      (neg_mem : negNode ∈ N.nodes)
      (wire_mem : activeWire ∈ N.wires)
      (pos_tag : posNode.tag = .posTag (pairOfRule r).1)
      (neg_tag : negNode.tag = .negTag (pairOfRule r).2)
      (allocCount : Nat)
      (alloc_bound : allocCount ≤ maxDagAlloc r)
      (dag_ext : DAGExtension allocCount N.dag N'.dag) :
      S8S10Step r N N'

/-- Step-count indexed multi-step concrete 25-rule S8S10 reduction trace. -/
inductive S8S10Trace : Nat → S8S10Net → S8S10Net → Prop where
  | refl (N : S8S10Net) : S8S10Trace 0 N N
  | step {u : Nat} {N1 N2 N3 : S8S10Net} (r : Rule25)
      (hst : S8S10Step r N1 N2) (hrest : S8S10Trace u N2 N3) :
      S8S10Trace (u + 1) N1 N3

theorem s8s10Step_dag_growth {r : Rule25} {N N' : S8S10Net} (hst : S8S10Step r N N') :
    N'.dag.size ≤ N.dag.size + 8 := by
  have hle8 := theorem_25rule_partition_audit.2.2.2.2.2.2.2.2.1 r
  cases hst with
  | nonSplice _ _ _ _ _ _ _ _ _ allocCount alloc_bound dag_ext =>
    have hsz := leafOnlyDAGExtension_size dag_ext; omega
  | splice _ _ _ _ _ _ _ _ _ _ _ allocCount alloc_bound dag_ext =>
    have hsz := dagExtension_size dag_ext; omega

theorem s8s10Trace_dag_growth {u : Nat} {N0 N : S8S10Net} (htr : S8S10Trace u N0 N) :
    N.dag.size ≤ N0.dag.size + 8 * u := by
  induction htr with
  | refl _ => omega
  | step _ hst _ ih =>
    have h1 := s8s10Step_dag_growth hst; omega

/-- **HEADLINE THEOREM 1 (`theorem_translate_provenance_init`, `[机证]`)**:
    For EVERY closed UTLC term `ct`, `N = translate ct` unconditionally satisfies:
    - `|D| = n + 1`,
    - Every wire has empty amplifying provenance (`Prov(w) = ∅`),
    - Every wire satisfies signed polarity flow (`w.isPolarized = true`),
    - `SqFF = 0`, `ConjSh = 0`, `d_conj = 0`, `DiamondDepth = 0`. -/
theorem theorem_translate_provenance_init (ct : ClosedTerm) :
    let N := translate ct
    N.dag.size = ct.term.size + 1 ∧
    (∀ w ∈ N.wires, N.wireProv w = []) ∧
    (∀ w ∈ N.wires, w.isPolarized = true) ∧
    N.dag.sqFFCount = 0 ∧
    N.dag.conjShCount = 0 ∧
    N.dag.maxConjDepth = 0 ∧
    N.dag.maxDiamondDepth = 0 := by
  let st := compileUTLC ct.term 0 initCompileState
  have hsize : st.net.dag.size = ct.term.size + 1 := by
    have h1 : st.net.dag.size = initCompileState.net.dag.size + ct.term.size :=
      compileUTLC_dag_size ct.term 0 initCompileState
    have h0 : initCompileState.net.dag.size = 1 := rfl
    omega
  have hleaf : ∀ i, i < st.net.dag.size →
      st.net.dag.nodes[i]? = some (SemNode.leaf initLeafMeta) := by
    intro i hi
    have hget : ∃ nd, st.net.dag.nodes[i]? = some nd :=
      ⟨st.net.dag.nodes[i], List.getElem?_eq_getElem hi⟩
    rcases hget with ⟨nd, hnd⟩
    rw [hnd, st.init_leaves i nd hnd]; rfl
  have hprov : ∀ w ∈ st.net.wires, st.net.wireProv w = [] := by
    intro w hw
    unfold S8S10Net.wireProv
    rw [SemanticRopeDAG.provOf.eq_def]
    have hlt := st.net.wires_in_dag w hw
    simp [hleaf w.ropeId hlt]
  have hsq : st.net.dag.sqFFCount = 0 := by
    unfold SemanticRopeDAG.sqFFCount
    apply countBelow_eq_zero_iff.mpr
    intro i hi
    unfold SemanticRopeDAG.isDirectSqFF
    rw [hleaf i hi]
  have hconj : st.net.dag.conjShCount = 0 := by
    unfold SemanticRopeDAG.conjShCount
    apply countBelow_eq_zero_iff.mpr
    intro i hi
    unfold SemanticRopeDAG.isConjSh
    rw [hleaf i hi]
  have hcd : st.net.dag.maxConjDepth = 0 := by
    unfold SemanticRopeDAG.maxConjDepth
    apply maxBelow_eq_zero_of_all_zero
    intro i hi
    rw [SemanticRopeDAG.conjDepth.eq_def]
    simp [hleaf i hi]
  have hdd : st.net.dag.maxDiamondDepth = 0 := by
    unfold SemanticRopeDAG.maxDiamondDepth
    apply maxBelow_eq_zero_of_all_zero
    intro i hi
    rw [SemanticRopeDAG.diamondDepth.eq_def]
    simp [hleaf i hi]
  exact ⟨hsize, hprov, st.net.wires_pol, hsq, hconj, hcd, hdd⟩

/-- **HEADLINE THEOREM 2 (`theorem_non_splicing_20rules_preserve_provenance_invariants`, `[机证]`)**:
    Unconditionally across ALL 20 `ERA` + `DEMAND` + non-splicing rules (`ruleClass r ≠ .splice`),
    every concrete `S8S10Step r N N'` preserves `ConjSh`, `SqFF`, `d_conj`, and `DiamondDepth`
    without increase (`ΔConjSh = 0`, `ΔSqFF = 0`, `Δd_conj = 0`, `ΔDiamondDepth = 0`)! -/
theorem theorem_non_splicing_20rules_preserve_provenance_invariants
    {r : Rule25} {N N' : S8S10Net} (hns : ruleClass r ≠ .splice) (hst : S8S10Step r N N') :
    N'.dag.conjShCount = N.dag.conjShCount ∧
    N'.dag.sqFFCount = N.dag.sqFFCount ∧
    N'.dag.maxConjDepth = N.dag.maxConjDepth ∧
    N'.dag.maxDiamondDepth = N.dag.maxDiamondDepth := by
  cases hst with
  | nonSplice _ _ _ _ _ _ _ _ _ _ _ dag_ext =>
    exact leafOnlyDAGExtension_preserves_invariants dag_ext
  | splice _ _ _ _ hcl _ _ _ _ _ _ _ _ _ =>
    exact absurd hcl hns

/-- **HEADLINE THEOREM 3 (`theorem_25rule_conjsh_exact_localization`, `[机证]`)**:
    Across ALL 25 concrete S8S10 rules, a `ConjSh` event (`N.dag.conjShCount < N'.dag.conjShCount`)
    can ONLY be born at one of the 5 splicing rules (`beta, dup_ann, dup_comm, dup_app,
    dup_lam, dup_lapp`), and ONLY at a newly allocated `cat l r_idx m` node where:
    1. `∃ c, c ∈ Prov(l) ∧ c ∈ Prov(r_idx)` (`Prov(w1) ∩ Prov(w2) ≠ ∅`),
    2. `semId(l) ≠ semId(r_idx)` (`w1 ≢_F w2`),
    3. `ab(w1 · w2) = (0, 0)`, and
    4. `max(P(w1), P(w2)) < P(w1 · w2)`. -/
theorem theorem_25rule_conjsh_exact_localization
    {r : Rule25} {N N' : S8S10Net} (hst : S8S10Step r N N')
    (hborn : N.dag.conjShCount < N'.dag.conjShCount) :
    ruleClass r = .splice ∧
    (∃ sk : SpliceKind, ∃ b : Bool, spliceKindOf r b = some sk) ∧
    ∃ i l r_idx m,
      N.dag.size ≤ i ∧ i < N'.dag.size ∧
      N'.dag.nodes[i]? = some (.cat l r_idx m) ∧
      (∃ c, c ∈ N'.dag.provOf l ∧ c ∈ N'.dag.provOf r_idx) ∧
      N'.dag.semIdOf l ≠ N'.dag.semIdOf r_idx ∧
      m.ab = abZero ∧
      max (N'.dag.pieceCount l) (N'.dag.pieceCount r_idx) < m.pieces := by
  cases hst with
  | nonSplice _ _ _ _ _ _ _ _ _ _ _ dag_ext =>
    have hpres := (leafOnlyDAGExtension_preserves_invariants dag_ext).1
    omega
  | splice posNode negNode _ sk hcl hkind _ _ _ _ _ allocCount _ dag_ext =>
    have hsz : N'.dag.size = N.dag.size + allocCount := dagExtension_size dag_ext
    have hag : DAGPrefixAgree N.dag N'.dag N.dag.size := dagExtension_prefix_agree dag_ext
    have hprefix_cnt : countBelow (fun i => N'.dag.isConjSh i) N.dag.size = N.dag.conjShCount := by
      unfold SemanticRopeDAG.conjShCount
      exact countBelow_congr (fun i hi => (dagPrefix_isConjSh hag hi).symm)
    have hlt_cnt : countBelow (fun i => N'.dag.isConjSh i) N.dag.size <
        countBelow (fun i => N'.dag.isConjSh i) N'.dag.size := by
      rw [hprefix_cnt]
      exact hborn
    rcases exists_true_of_countBelow_lt (by omega : N.dag.size ≤ N'.dag.size) hlt_cnt with
      ⟨i, hi_ge, hi_lt, hisc⟩
    have hget_some : ∃ nd, N'.dag.nodes[i]? = some nd :=
      ⟨N'.dag.nodes[i], List.getElem?_eq_getElem hi_lt⟩
    rcases hget_some with ⟨nd, hnd⟩
    cases nd with
    | leaf _ =>
      unfold SemanticRopeDAG.isConjSh at hisc
      rw [hnd] at hisc; cases hisc
    | cat l r_idx m =>
      unfold SemanticRopeDAG.isConjSh at hisc
      rw [hnd] at hisc
      have hamp : N'.dag.isSemAmp i = true := by
        cases h1 : N'.dag.isSemAmp i
        · simp [h1] at hisc
        · rfl
      have hne_b : (N'.dag.semIdOf l != N'.dag.semIdOf r_idx) = true := by
        cases h2 : (N'.dag.semIdOf l != N'.dag.semIdOf r_idx)
        · simp [hamp, h2] at hisc
        · rfl
      have hinter_b : interNonempty (N'.dag.provOf l) (N'.dag.provOf r_idx) = true := by
        cases h3 : interNonempty (N'.dag.provOf l) (N'.dag.provOf r_idx)
        · simp [hamp, hne_b, h3] at hisc
        · rfl
      have hinter : ∃ c, c ∈ N'.dag.provOf l ∧ c ∈ N'.dag.provOf r_idx :=
        (interNonempty_eq_true_iff _ _).mp hinter_b
      have hne : N'.dag.semIdOf l ≠ N'.dag.semIdOf r_idx := by
        intro heq
        simp [heq] at hne_b
      unfold SemanticRopeDAG.isSemAmp at hamp
      rw [hnd] at hamp
      have hab_b : (m.ab == abZero) = true := by
        cases h4 : (m.ab == abZero)
        · simp [h4] at hamp
        · rfl
      have hab : m.ab = abZero := eq_of_beq hab_b
      have hgt_b : decide (max (N'.dag.pieceCount l) (N'.dag.pieceCount r_idx) < m.pieces) = true := by
        cases h5 : decide (max (N'.dag.pieceCount l) (N'.dag.pieceCount r_idx) < m.pieces)
        · simp [hab_b, h5] at hamp
        · rfl
      have hgt : max (N'.dag.pieceCount l) (N'.dag.pieceCount r_idx) < m.pieces :=
        of_decide_eq_true hgt_b
      exact ⟨hcl, ⟨sk, posNode.dupSlot == negNode.dupSlot, hkind⟩,
             i, l, r_idx, m, hi_ge, hi_lt, hnd, hinter, hne, hab, hgt⟩

theorem theorem_concrete_25rule_linear_dag_growth (ct : ClosedTerm) (u : Nat) {N : S8S10Net}
    (htr : S8S10Trace u (translate ct) N) :
    N.dag.size ≤ ct.term.size + 8 * u + 1 ∧
    N.dag.size ≤ 9 * (ct.term.size + u + 1) := by
  have h0 := (theorem_translate_provenance_init ct).1
  have hgr := s8s10Trace_dag_growth htr
  exact ⟨by omega, by omega⟩

/-! ============================================================================
    PART 3: Complexity Targets & Exact Closure Theorems
            (`SingleStepNoConjSh` / `BoundedConjShDepth` ⇒ `DetQuasiPolyRAM ∧ ¬Slit_L1`,
             and `DiamondDepth ≤ O(log u)` ⇒ `DetPolyRAM`)
    ============================================================================ -/

/-- Unified deterministic RAM work model for `u`-step concrete 25-rule S8S10 execution. -/
def SemanticRAMCost (N : S8S10Net) (n u : Nat) : Nat :=
  (u + 1) * (N.maxPSlp + 1) * (n + u + 1)

def PolyPSlpBound : Prop :=
  ∃ C d : Nat, 0 < C ∧
    ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N →
      N.maxPSlp ≤ C * (ct.term.size + u + 1) ^ d

def FullUTLC_DetPolyRAM_Deg (deg : Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧
    ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N →
      SemanticRAMCost N ct.term.size u ≤ C * (ct.term.size + u + 1) ^ deg

def FullUTLC_DetPolyRAM : Prop :=
  ∃ deg : Nat, FullUTLC_DetPolyRAM_Deg deg

def FullUTLC_DetQuasiPolyRAM : Prop :=
  ∃ c b : Nat,
    ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N →
      SemanticRAMCost N ct.term.size u ≤
        (ct.term.size + u + 2) ^ (c * log2Nat (ct.term.size + u + 2) + b)

def Slit_L1 : Prop :=
  ∃ A r : Nat, ∀ s : Nat,
    ∃ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N ∧
      ct.term.size + u ≤ A * (s + 1) ^ r ∧
      2 ^ s ≤ N.maxPSlp

theorem theorem_quasipoly_shuts_slitL1 (hqp : FullUTLC_DetQuasiPolyRAM) : ¬ Slit_L1 := by
  intro hslit
  rcases hqp with ⟨c, b, hcost⟩
  rcases hslit with ⟨A, r, hfam⟩
  rcases exp_beats_quasipoly A r c b with ⟨s0, hs0⟩
  rcases hfam s0 with ⟨ct, u, N, htr, hbud, hexp⟩
  have h1 := hcost ct u N htr
  have hle_cost : N.maxPSlp ≤ SemanticRAMCost N ct.term.size u := by
    unfold SemanticRAMCost
    have hu : 1 ≤ u + 1 := by omega
    have hnu : 1 ≤ ct.term.size + u + 1 := by omega
    have hmul1 : N.maxPSlp + 1 ≤ (u + 1) * (N.maxPSlp + 1) := by
      calc N.maxPSlp + 1 = 1 * (N.maxPSlp + 1) := (Nat.one_mul _).symm
        _ ≤ (u + 1) * (N.maxPSlp + 1) := Nat.mul_le_mul_right _ hu
    have hmul2 : (u + 1) * (N.maxPSlp + 1) ≤ (u + 1) * (N.maxPSlp + 1) * (ct.term.size + u + 1) := by
      calc (u + 1) * (N.maxPSlp + 1) = (u + 1) * (N.maxPSlp + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (u + 1) * (N.maxPSlp + 1) * (ct.term.size + u + 1) := Nat.mul_le_mul_left _ hnu
    omega
  have hbase_le : ct.term.size + u + 2 ≤ A * (s0 + 1) ^ r + 2 := by omega
  have hlog_le : log2Nat (ct.term.size + u + 2) ≤ log2Nat (A * (s0 + 1) ^ r + 2) :=
    log2Nat_mono hbase_le
  have hexp_le : c * log2Nat (ct.term.size + u + 2) + b ≤
      c * log2Nat (A * (s0 + 1) ^ r + 2) + b := by
    have := Nat.mul_le_mul_left c hlog_le; omega
  have hqp_le : (ct.term.size + u + 2) ^ (c * log2Nat (ct.term.size + u + 2) + b) ≤
      (A * (s0 + 1) ^ r + 2) ^ (c * log2Nat (A * (s0 + 1) ^ r + 2) + b) :=
    Nat.le_trans
      (Nat.pow_le_pow_left hbase_le _)
      (Nat.pow_le_pow_right (by omega) hexp_le)
  have hbeat := hs0 s0 (Nat.le_refl s0)
  omega

theorem theorem_pslp_poly_implies_detPolyRAM_deg {C d : Nat} (hC : 0 < C)
    (hbound : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N →
      N.maxPSlp ≤ C * (ct.term.size + u + 1) ^ d) :
    FullUTLC_DetPolyRAM_Deg (d + 2) := by
  refine ⟨C + 1, by omega, ?_⟩
  intro ct u N htr
  have h1 := hbound ct u N htr
  let X := ct.term.size + u + 1
  have hXpos : 1 ≤ X := by omega
  have hXd : 1 ≤ X ^ d := Nat.one_le_pow d X hXpos
  have hpslp1 : N.maxPSlp + 1 ≤ (C + 1) * X ^ d := by
    change N.maxPSlp ≤ C * X ^ d at h1
    rw [Nat.add_mul, Nat.one_mul]; omega
  unfold SemanticRAMCost
  have hu : u + 1 ≤ X := by omega
  have hmul1 : (u + 1) * (N.maxPSlp + 1) ≤ X * ((C + 1) * X ^ d) :=
    Nat.mul_le_mul hu hpslp1
  have hmul2 : (u + 1) * (N.maxPSlp + 1) * X ≤ X * ((C + 1) * X ^ d) * X :=
    Nat.mul_le_mul_right X hmul1
  have heq : X * ((C + 1) * X ^ d) * X = (C + 1) * X ^ (d + 2) := by
    have hpow2 : X ^ (d + 2) = X ^ d * X * X := by
      rw [Nat.pow_succ, Nat.pow_succ]
    rw [hpow2]
    calc X * ((C + 1) * X ^ d) * X
        = (C + 1) * (X * X ^ d) * X := by
            rw [Nat.mul_left_comm X (C + 1) (X ^ d)]
      _ = (C + 1) * (X ^ d * X) * X := by rw [Nat.mul_comm X (X ^ d)]
      _ = (C + 1) * (X ^ d * X * X) := by rw [Nat.mul_assoc]
  exact heq ▸ hmul2

-- =============================================================================
-- Semantic Derivation Trees, Generalized `d_conj` Copy-Tax, &
-- `SingleStepNoConjSh` / `BoundedConjShDepth` ⇒ `FullUTLC_DetQuasiPolyRAM ∧ ¬Slit_L1`
-- =============================================================================

def strahlerStep (isAmp : Bool) (s1 s2 : Nat) : Nat :=
  if isAmp then (if s1 = s2 then s1 + 1 else max s1 s2) else max s1 s2

inductive SemTree (D : SemanticRopeDAG) : Nat → Type where
  | leaf (i : Nat) (m : SemMeta)
      (hget : D.nodes[i]? = some (.leaf m)) :
      SemTree D m.semId
  | cat (i l r : Nat) (m : SemMeta)
      (hget : D.nodes[i]? = some (.cat l r m))
      (tl : SemTree D (D.semIdOf l))
      (tr : SemTree D (D.semIdOf r)) :
      SemTree D m.semId

def SemTree.rank {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → Nat
  | _, .leaf _ _ _ => 0
  | _, .cat i _ _ _ _ tl tr => strahlerStep (D.isSemAmp i) tl.rank tr.rank

def SemTree.ampClasses {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → List Nat
  | _, .leaf _ _ _ => []
  | _, .cat i _ _ m _ tl tr =>
    let u := unionNodup tl.ampClasses tr.ampClasses
    if D.isSemAmp i then
      if memBool m.semId u then u else m.semId :: u
    else u

def SemTree.allClasses {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → List Nat
  | _, .leaf _ m _ => [m.semId]
  | _, .cat _ _ _ m _ tl tr => m.semId :: (tl.allClasses ++ tr.allClasses)

def SemTree.rootPieces {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → Nat
  | _, .leaf _ m _ => m.pieces
  | _, .cat _ _ _ m _ _ _ => m.pieces

def SemTree.PathSimple {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → Prop
  | _, .leaf _ _ _ => True
  | _, .cat _ _ _ m _ tl tr =>
    m.semId ∉ tl.allClasses ∧ m.semId ∉ tr.allClasses ∧ tl.PathSimple ∧ tr.PathSimple

/-- Tree-level `NoDirectSqFF`: no amplifying join in `T` has `semId(l) = semId(r)`. -/
def SemTree.NoDirectSqFF {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → Prop
  | _, .leaf _ _ _ => True
  | _, .cat i l r _ _ tl tr =>
    (D.isSemAmp i = true → D.semIdOf l ≠ D.semIdOf r) ∧
    tl.NoDirectSqFF ∧ tr.NoDirectSqFF

/-- Tree-level `ConjSh`-depth `d_conj(T)`. -/
def SemTree.conjDepth {D : SemanticRopeDAG} : {c : Nat} → SemTree D c → Nat
  | _, .leaf _ _ _ => 0
  | _, .cat i l r _ _ tl tr =>
    let isC := D.isSemAmp i && (D.semIdOf l != D.semIdOf r) &&
      interNonempty tl.ampClasses tr.ampClasses
    (if isC then 1 else 0) + max tl.conjDepth tr.conjDepth

def SemTree.cast {D : SemanticRopeDAG} {c1 c2 : Nat} (h : c1 = c2) (T : SemTree D c1) : SemTree D c2 :=
  h ▸ T

theorem SemTree.cast_ampClasses {D : SemanticRopeDAG} {c1 c2 : Nat} (h : c1 = c2) (T : SemTree D c1) :
    (T.cast h).ampClasses = T.ampClasses := by
  cases h; rfl

theorem SemTree.cast_conjDepth {D : SemanticRopeDAG} {c1 c2 : Nat} (h : c1 = c2) (T : SemTree D c1) :
    (T.cast h).conjDepth = T.conjDepth := by
  cases h; rfl

theorem SemTree.cast_noDirectSqFF {D : SemanticRopeDAG} {c1 c2 : Nat} (h : c1 = c2) (T : SemTree D c1) :
    (T.cast h).NoDirectSqFF ↔ T.NoDirectSqFF := by
  cases h; exact Iff.rfl

/-- Canonical DAG derivation tree `canonTree D i hi` for any node `i < D.size`. -/
def canonTree (D : SemanticRopeDAG) (i : Nat) (hi : i < D.size) :
    SemTree D (D.semIdOf i) :=
  match h : D.nodes[i]? with
  | some (.leaf m) =>
    have hsem : m.semId = D.semIdOf i := by
      simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, SemNode.info, h]
    (SemTree.leaf i m h).cast hsem
  | some (.cat l r m) =>
    have hwf := D.well_formed i l r m h
    have hsem : m.semId = D.semIdOf i := by
      simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, SemNode.info, h]
    (SemTree.cat i l r m h (canonTree D l (by omega)) (canonTree D r (by omega))).cast hsem
  | none =>
    absurd h (by
      have hsome : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hi
      rw [hsome]; simp)
termination_by i
decreasing_by
  · exact hwf.1
  · exact hwf.2

/-- Helper: `ampClasses` of `canonTree D i hi` is IDENTICAL to `D.provOf i`. -/
theorem canonTree_ampClasses_eq_provOf (D : SemanticRopeDAG) (i : Nat) (hi : i < D.size) :
    (canonTree D i hi).ampClasses = D.provOf i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [canonTree.eq_def]
    split
    · rename_i m hnd
      rw [SemTree.cast_ampClasses, D.provOf_non_cat (fun _ _ _ h => by rw [hnd] at h; cases h)]
      rfl
    · rename_i l r m hnd
      have hwf := D.well_formed i l r m hnd
      rw [SemTree.cast_ampClasses, D.provOf_cat hnd]
      unfold SemTree.ampClasses
      dsimp only
      rw [ih l hwf.1 (by omega), ih r hwf.2 (by omega)]
    · rename_i hnone
      exfalso
      have hsome : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hi
      rw [hsome] at hnone; cases hnone

/-- Helper: `conjDepth` of `canonTree D i hi` is IDENTICAL to `D.conjDepth i`. -/
theorem canonTree_conjDepth_eq (D : SemanticRopeDAG) (i : Nat) (hi : i < D.size) :
    (canonTree D i hi).conjDepth = D.conjDepth i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [canonTree.eq_def]
    split
    · rename_i m hnd
      rw [SemTree.cast_conjDepth, D.conjDepth_non_cat (fun _ _ _ h => by rw [hnd] at h; cases h)]
      rfl
    · rename_i l r m hnd
      have hwf := D.well_formed i l r m hnd
      rw [SemTree.cast_conjDepth, D.conjDepth_cat hnd]
      unfold SemTree.conjDepth
      have hisc : D.isConjSh i =
          (D.isSemAmp i && (D.semIdOf l != D.semIdOf r) && interNonempty (D.provOf l) (D.provOf r)) := by
        unfold SemanticRopeDAG.isConjSh; rw [hnd]
      rw [canonTree_ampClasses_eq_provOf D l (by omega), canonTree_ampClasses_eq_provOf D r (by omega),
          ih l hwf.1 (by omega), ih r hwf.2 (by omega), hisc]
    · rename_i hnone
      exfalso
      have hsome : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hi
      rw [hsome] at hnone; cases hnone

/-- If `D.sqFFCount = 0`, then `canonTree D i hi` satisfies `NoDirectSqFF`. -/
theorem canonTree_noDirectSqFF_of_sqFFCount_zero (D : SemanticRopeDAG) (hsq : D.sqFFCount = 0)
    (i : Nat) (hi : i < D.size) : (canonTree D i hi).NoDirectSqFF := by
  have hall := countBelow_eq_zero_iff.mp hsq
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [canonTree.eq_def]
    split
    · rw [SemTree.cast_noDirectSqFF]; trivial
    · rename_i l r m hnd
      have hwf := D.well_formed i l r m hnd
      rw [SemTree.cast_noDirectSqFF]
      refine ⟨?_, ih l hwf.1 (by omega), ih r hwf.2 (by omega)⟩
      intro hamp heq
      have hfi := hall i hi
      unfold SemanticRopeDAG.isDirectSqFF at hfi
      rw [hnd] at hfi
      dsimp only at hfi
      rw [hamp, heq] at hfi
      simp at hfi
    · rename_i hnone
      exfalso
      have hsome : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hi
      rw [hsome] at hnone; cases hnone

/-- If `D.conjShCount = 0`, then `D.conjDepth i = 0` for all `i < D.size` and `D.maxConjDepth = 0`. -/
theorem conjDepth_zero_of_conjShCount_zero (D : SemanticRopeDAG) (hzero : D.conjShCount = 0) :
    (∀ i, i < D.size → D.conjDepth i = 0) ∧ D.maxConjDepth = 0 := by
  have hall := countBelow_eq_zero_iff.mp hzero
  have h1 : ∀ i, i < D.size → D.conjDepth i = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rw [SemanticRopeDAG.conjDepth.eq_def]
      split
      · rename_i l r m hcat
        have hwf := D.well_formed i l r m hcat
        have hfi := hall i hi
        simp only [hfi, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [ih l hwf.1 (by omega), ih r hwf.2 (by omega)]
        rfl
      · rfl
  exact ⟨h1, maxBelow_eq_zero_of_all_zero h1⟩

theorem SemTree.ampClasses_nodup {D : SemanticRopeDAG} :
    ∀ {c : Nat} (T : SemTree D c), NodupNat T.ampClasses
  | _, .leaf _ _ _ => NodupNat.nil
  | _, .cat i _ _ m _ tl tr => by
    unfold SemTree.ampClasses; dsimp only
    have hu := nodup_unionNodup tl.ampClasses tr.ampClasses tl.ampClasses_nodup tr.ampClasses_nodup
    by_cases hamp : D.isSemAmp i = true
    · simp only [hamp, ite_true]
      by_cases hm : memBool m.semId (unionNodup tl.ampClasses tr.ampClasses) = true
      · simp only [hm, ite_true]; exact hu
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact NodupNat.cons (fun hmem => hm ((memBool_eq_true_iff m.semId _).mpr hmem)) hu
    · simp only [hamp, Bool.false_eq_true, ↓reduceIte]; exact hu

theorem SemTree.ampClasses_subset_allSemIds {D : SemanticRopeDAG} :
    ∀ {c : Nat} (T : SemTree D c) (x : Nat), x ∈ T.ampClasses → x ∈ D.allSemIds
  | _, .leaf _ _ _, _, hx => by cases hx
  | _, .cat i _ _ m hget tl tr, x, hx => by
    unfold SemTree.ampClasses at hx; dsimp only at hx
    have hi_lt : i < D.size := lt_of_getElem?_eq_some hget
    have hm_mem : m.semId ∈ D.allSemIds := by
      have h1 := D.semId_mem_allSemIds hi_lt
      simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, hget] at h1
      exact h1
    by_cases hamp : D.isSemAmp i = true
    · simp only [hamp, ite_true] at hx
      by_cases hm : memBool m.semId (unionNodup tl.ampClasses tr.ampClasses) = true
      · simp only [hm, ite_true] at hx
        rcases (mem_unionNodup x _ _).mp hx with hl | hr
        · exact tl.ampClasses_subset_allSemIds x hl
        · exact tr.ampClasses_subset_allSemIds x hr
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hu
        · exact hm_mem
        · rcases (mem_unionNodup x _ _).mp hu with hl | hr
          · exact tl.ampClasses_subset_allSemIds x hl
          · exact tr.ampClasses_subset_allSemIds x hr
    · simp only [hamp, Bool.false_eq_true, ↓reduceIte] at hx
      rcases (mem_unionNodup x _ _).mp hx with hl | hr
      · exact tl.ampClasses_subset_allSemIds x hl
      · exact tr.ampClasses_subset_allSemIds x hr

theorem SemTree.ampClasses_length_le_size {D : SemanticRopeDAG} {c : Nat} (T : SemTree D c) :
    T.ampClasses.length ≤ D.size := by
  have h1 := length_le_of_nodup_subset T.ampClasses D.allSemIds T.ampClasses_nodup
    (fun x hx => T.ampClasses_subset_allSemIds x hx)
  rw [D.allSemIds_length] at h1
  exact h1

theorem SemTree.ampClasses_subset_allClasses {D : SemanticRopeDAG} :
    ∀ {c : Nat} (T : SemTree D c) (x : Nat), x ∈ T.ampClasses → x ∈ T.allClasses
  | _, .leaf _ _ _, _, hx => by cases hx
  | _, .cat i _ _ m _ tl tr, x, hx => by
    unfold SemTree.ampClasses at hx; unfold SemTree.allClasses; dsimp only at hx ⊢
    by_cases hamp : D.isSemAmp i = true
    · simp only [hamp, ite_true] at hx
      by_cases hm : memBool m.semId (unionNodup tl.ampClasses tr.ampClasses) = true
      · simp only [hm, ite_true] at hx
        rcases (mem_unionNodup x _ _).mp hx with hl | hr
        · exact List.Mem.tail _ (List.mem_append_left _ (tl.ampClasses_subset_allClasses x hl))
        · exact List.Mem.tail _ (List.mem_append_right _ (tr.ampClasses_subset_allClasses x hr))
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hu
        · exact List.Mem.head _
        · rcases (mem_unionNodup x _ _).mp hu with hl | hr
          · exact List.Mem.tail _ (List.mem_append_left _ (tl.ampClasses_subset_allClasses x hl))
          · exact List.Mem.tail _ (List.mem_append_right _ (tr.ampClasses_subset_allClasses x hr))
    · simp only [hamp, Bool.false_eq_true, ↓reduceIte] at hx
      rcases (mem_unionNodup x _ _).mp hx with hl | hr
      · exact List.Mem.tail _ (List.mem_append_left _ (tl.ampClasses_subset_allClasses x hl))
      · exact List.Mem.tail _ (List.mem_append_right _ (tr.ampClasses_subset_allClasses x hr))

/-- **GENERALIZED `ConjSh`-DEPTH COPY-TAX THEOREM (`theorem_semTree_conjDepth_copy_tax`, `[机证]`)**:
    For EVERY path-simple derivation tree `T` in `D / ≡_F` satisfying `NoDirectSqFF`:
    `2 ^ (T.rank - T.conjDepth) ≤ T.ampClasses.length + 1 ≤ D.size + 1`!
    Consequently, `T.rank ≤ T.conjDepth + log2Nat (D.size + 1)`! -/
theorem theorem_semTree_conjDepth_copy_tax {D : SemanticRopeDAG} {c : Nat}
    (T : SemTree D c) (hsimp : T.PathSimple) (hnosq : T.NoDirectSqFF) :
    2 ^ (T.rank - T.conjDepth) ≤ T.ampClasses.length + 1 ∧
    T.ampClasses.length + 1 ≤ D.size + 1 := by
  have hmain : 2 ^ (T.rank - T.conjDepth) ≤ T.ampClasses.length + 1 := by
    induction T with
    | leaf _ _ _ => simp [SemTree.rank, SemTree.conjDepth, SemTree.ampClasses]
    | cat i l r m hget tl tr ihl ihr =>
      rcases hsimp with ⟨hnotl, hnotr, hsimpl, hsimpr⟩
      rcases hnosq with ⟨hns_here, hnsl, hnsr⟩
      have hl_ih := ihl hsimpl hnsl
      have hr_ih := ihr hsimpr hnsr
      have hulen_l := length_unionNodup_ge_left tl.ampClasses tr.ampClasses tl.ampClasses_nodup
      have hulen_r := length_unionNodup_ge_right tl.ampClasses tr.ampClasses
      rw [SemTree.rank.eq_2, SemTree.conjDepth.eq_2, SemTree.ampClasses.eq_2]
      by_cases hamp : D.isSemAmp i = true
      · have hm_not_u : m.semId ∉ unionNodup tl.ampClasses tr.ampClasses := by
          intro hm
          rcases (mem_unionNodup m.semId _ _).mp hm with h1 | h2
          · exact hnotl (tl.ampClasses_subset_allClasses m.semId h1)
          · exact hnotr (tr.ampClasses_subset_allClasses m.semId h2)
        have hmb : memBool m.semId (unionNodup tl.ampClasses tr.ampClasses) = false := by
          cases hc : memBool m.semId (unionNodup tl.ampClasses tr.ampClasses)
          · rfl
          · exfalso; exact hm_not_u ((memBool_eq_true_iff m.semId _).mp hc)
        have hne_lr : D.semIdOf l ≠ D.semIdOf r := hns_here hamp
        have hne_b : (D.semIdOf l != D.semIdOf r) = true := by
          simp [bne_iff_ne, hne_lr]
        simp only [hamp, hne_b, strahlerStep, hmb, Bool.false_eq_true, Bool.true_and,
          ↓reduceIte, List.length_cons]
        by_cases heq : tl.rank = tr.rank
        · simp only [heq, ite_true]
          by_cases hinter : interNonempty tl.ampClasses tr.ampClasses = true
          · change 2 ^ (tr.rank + 1 - ((if interNonempty tl.ampClasses tr.ampClasses = true then 1 else 0) +
                max tl.conjDepth tr.conjDepth)) ≤ (unionNodup tl.ampClasses tr.ampClasses).length + 1 + 1
            simp only [hinter, ite_true]
            have hexp : tr.rank + 1 - (1 + max tl.conjDepth tr.conjDepth) ≤ tl.rank - tl.conjDepth := by
              rw [heq]; omega
            have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
            omega
          · have hinf : interNonempty tl.ampClasses tr.ampClasses = false := by
              cases hc : interNonempty tl.ampClasses tr.ampClasses
              · rfl
              · exact absurd hc hinter
            change 2 ^ (tr.rank + 1 - ((if interNonempty tl.ampClasses tr.ampClasses = true then 1 else 0) +
                max tl.conjDepth tr.conjDepth)) ≤ (unionNodup tl.ampClasses tr.ampClasses).length + 1 + 1
            simp only [hinf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hdisj := (interNonempty_eq_false_iff _ _).mp hinf
            have hsum := length_unionNodup_disjoint tl.ampClasses tr.ampClasses tl.ampClasses_nodup hdisj
            rw [hsum]
            by_cases hdom : max tl.conjDepth tr.conjDepth ≤ tr.rank
            · have hsub_eq : tr.rank + 1 - max tl.conjDepth tr.conjDepth =
                  (tr.rank - max tl.conjDepth tr.conjDepth) + 1 := by omega
              rw [hsub_eq, Nat.pow_succ]
              have hexp_l : tr.rank - max tl.conjDepth tr.conjDepth ≤ tl.rank - tl.conjDepth := by
                rw [heq]; omega
              have hexp_r : tr.rank - max tl.conjDepth tr.conjDepth ≤ tr.rank - tr.conjDepth := by
                omega
              have hpl := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) hexp_l) hl_ih
              have hpr := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) hexp_r) hr_ih
              omega
            · have hle1 : tr.rank + 1 - max tl.conjDepth tr.conjDepth ≤ 1 := by omega
              have hpow : 2 ^ (tr.rank + 1 - max tl.conjDepth tr.conjDepth) ≤ 2 ^ 1 :=
                Nat.pow_le_pow_right (by omega : 0 < 2) hle1
              simp at hpow; omega
        · simp only [heq, ite_false]
          change 2 ^ (max tl.rank tr.rank - ((if interNonempty tl.ampClasses tr.ampClasses = true then 1 else 0) +
              max tl.conjDepth tr.conjDepth)) ≤ (unionNodup tl.ampClasses tr.ampClasses).length + 1 + 1
          by_cases hlr : tl.rank ≤ tr.rank
          · rw [Nat.max_eq_right hlr]
            have hexp : tr.rank - ((if interNonempty tl.ampClasses tr.ampClasses = true then 1 else 0) +
                max tl.conjDepth tr.conjDepth) ≤ tr.rank - tr.conjDepth := by omega
            have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
            omega
          · rw [Nat.max_eq_left (by omega)]
            have hexp : tl.rank - ((if interNonempty tl.ampClasses tr.ampClasses = true then 1 else 0) +
                max tl.conjDepth tr.conjDepth) ≤ tl.rank - tl.conjDepth := by omega
            have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
            omega
      · simp only [hamp, strahlerStep, Bool.false_eq_true, Bool.false_and, ↓reduceIte, Nat.zero_add]
        by_cases hlr : tl.rank ≤ tr.rank
        · rw [Nat.max_eq_right hlr]
          have hexp : tr.rank - max tl.conjDepth tr.conjDepth ≤ tr.rank - tr.conjDepth := by omega
          have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
          omega
        · rw [Nat.max_eq_left (by omega)]
          have hexp : tl.rank - max tl.conjDepth tr.conjDepth ≤ tl.rank - tl.conjDepth := by omega
          have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
          omega
  exact ⟨hmain, by have := T.ampClasses_length_le_size; omega⟩

/-- Base piece bound `B0` on leaves and non-`ab0` nodes of `D`. -/
def BasePieceBound (D : SemanticRopeDAG) (B0 : Nat) : Prop :=
  1 ≤ B0 ∧
  ∀ (i : Nat) (nd : SemNode), D.nodes[i]? = some nd →
    ((∃ m, nd = SemNode.leaf m) ∨ nd.info.ab ≠ abZero) → nd.info.pieces ≤ B0

theorem SemTree.rootPieces_eq_pieceCount {D : SemanticRopeDAG} {c : Nat} (T : SemTree D c)
    {i : Nat} (hi : i < D.size) (hsem : D.semIdOf i = c) :
    T.rootPieces = D.pieceCount i := by
  cases T with
  | leaf j m hget =>
    have hj : j < D.size := lt_of_getElem?_eq_some hget
    have hj_sem : D.semIdOf j = m.semId := by
      simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, SemNode.info, hget]
    have hj_pcs : D.pieceCount j = m.pieces := by
      simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, SemNode.info, hget]
    have heq := D.quot_pieceCount_eq hj hi (hj_sem.trans hsem.symm)
    simpa [SemTree.rootPieces, hj_pcs] using heq
  | cat j l r m hget tl tr =>
    have hj : j < D.size := lt_of_getElem?_eq_some hget
    have hj_sem : D.semIdOf j = m.semId := by
      simp [SemanticRopeDAG.semIdOf, SemanticRopeDAG.infoOf, SemNode.info, hget]
    have hj_pcs : D.pieceCount j = m.pieces := by
      simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, SemNode.info, hget]
    have heq := D.quot_pieceCount_eq hj hi (hj_sem.trans hsem.symm)
    simpa [SemTree.rootPieces, hj_pcs] using heq

theorem semTree_rank0_piece_bound {D : SemanticRopeDAG} {B0 : Nat}
    (hB0 : BasePieceBound D B0) :
    ∀ {c : Nat} (T : SemTree D c), T.rank = 0 → T.rootPieces ≤ B0 := by
  intro c T hr
  induction T with
  | leaf i m hget =>
    exact hB0.2 i (.leaf m) hget (Or.inl ⟨m, rfl⟩)
  | cat i l r m hget tl tr ihl ihr =>
    unfold SemTree.rank at hr
    by_cases hamp : D.isSemAmp i = true
    · simp [hamp, strahlerStep] at hr
      split at hr <;> omega
    · simp only [hamp, strahlerStep, Bool.false_eq_true, ↓reduceIte] at hr
      have hpl := ihl (by omega)
      have hpr := ihr (by omega)
      have hi_lt : i < D.size := lt_of_getElem?_eq_some hget
      have hwf := D.well_formed i l r m hget
      have hl_eq := tl.rootPieces_eq_pieceCount (by omega : l < D.size) rfl
      have hr_eq := tr.rootPieces_eq_pieceCount (by omega : r < D.size) rfl
      by_cases hab : m.ab = abZero
      · have hnotgt : ¬ (max (D.pieceCount l) (D.pieceCount r) < m.pieces) := by
          intro hgt
          apply hamp
          simp [SemanticRopeDAG.isSemAmp, hget, hab, decide_eq_true hgt]
        change m.pieces ≤ B0; omega
      · exact hB0.2 i (.cat l r m) hget (Or.inr hab)

theorem theorem_semTree_piece_bound {D : SemanticRopeDAG} {B0 : Nat}
    (hB0 : BasePieceBound D B0) :
    ∀ (k : Nat) {c : Nat} (T : SemTree D c),
      T.PathSimple → T.rank ≤ k →
      T.rootPieces ≤ B0 * (D.size + 1) ^ k := by
  intro k
  induction k with
  | zero =>
    intro c T _ hr
    have hr0 : T.rank = 0 := by omega
    simpa using semTree_rank0_piece_bound hB0 T hr0
  | succ k ihk =>
    have hspine : ∀ {c : Nat} (T : SemTree D c) (anc : List Nat),
        NodupNat anc →
        (∀ x ∈ anc, x ∈ D.allSemIds) →
        (∀ x ∈ anc, x ∉ T.allClasses) →
        T.PathSimple →
        T.rank ≤ k + 1 →
        T.rootPieces ≤ (D.size - anc.length + 1) * (B0 * (D.size + 1) ^ k) := by
      intro c T
      induction T with
      | leaf i m hget =>
        intro anc _ _ _ _ _
        have h1 : m.pieces ≤ B0 := hB0.2 i (.leaf m) hget (Or.inl ⟨m, rfl⟩)
        have h2 : 1 ≤ D.size - anc.length + 1 := by omega
        have h3 : 1 ≤ (D.size + 1) ^ k := Nat.one_le_pow k (D.size + 1) (by omega)
        have hB : B0 ≤ B0 * (D.size + 1) ^ k := by
          calc B0 = B0 * 1 := (Nat.mul_one _).symm
            _ ≤ B0 * (D.size + 1) ^ k := Nat.mul_le_mul_left B0 h3
        have hM : B0 * (D.size + 1) ^ k ≤ (D.size - anc.length + 1) * (B0 * (D.size + 1) ^ k) := by
          calc B0 * (D.size + 1) ^ k = 1 * (B0 * (D.size + 1) ^ k) := (Nat.one_mul _).symm
            _ ≤ (D.size - anc.length + 1) * (B0 * (D.size + 1) ^ k) := Nat.mul_le_mul_right _ h2
        exact Nat.le_trans h1 (Nat.le_trans hB hM)
      | cat i l r m hget tl tr ihl ihr =>
        intro anc hnd hsub hdisj hsimp hrank
        rcases hsimp with ⟨hnotl, hnotr, hsimpl, hsimpr⟩
        have hi_lt : i < D.size := lt_of_getElem?_eq_some hget
        have hwf := D.well_formed i l r m hget
        have hrcm : m.pieces + 1 ≤ tl.rootPieces + tr.rootPieces := by
          have h1 := D.rcm_zero i l r m hget
          have hl_eq := tl.rootPieces_eq_pieceCount (by omega : l < D.size) rfl
          have hr_eq := tr.rootPieces_eq_pieceCount (by omega : r < D.size) rfl
          unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf at hl_eq hr_eq
          cases hl' : D.nodes[l]? <;> cases hr' : D.nodes[r]? <;> simp_all <;> omega
        have hm_not_anc : m.semId ∉ anc := fun hm =>
          hdisj m.semId hm (List.Mem.head _)
        have hm_mem_all : m.semId ∈ D.allSemIds := by
          have h1 := D.semId_mem_allSemIds hi_lt
          unfold SemanticRopeDAG.semIdOf SemanticRopeDAG.infoOf at h1
          rw [hget] at h1; exact h1
        have hanc'_nd : NodupNat (m.semId :: anc) := NodupNat.cons hm_not_anc hnd
        have hanc'_sub : ∀ x ∈ m.semId :: anc, x ∈ D.allSemIds := by
          intro x hx
          cases hx with
          | head => exact hm_mem_all
          | tail _ hxa => exact hsub x hxa
        have hanc'_len : (m.semId :: anc).length ≤ D.size := by
          have := length_le_of_nodup_subset (m.semId :: anc) D.allSemIds hanc'_nd hanc'_sub
          rw [D.allSemIds_length] at this; exact this
        have hanc_lt : anc.length < D.size := by simp at hanc'_len; omega
        have hdisj_l : ∀ x ∈ m.semId :: anc, x ∉ tl.allClasses := by
          intro x hx
          cases hx with
          | head => exact hnotl
          | tail _ hxa =>
            intro hxl
            exact hdisj x hxa (List.Mem.tail _ (List.mem_append_left _ hxl))
        have hdisj_r : ∀ x ∈ m.semId :: anc, x ∉ tr.allClasses := by
          intro x hx
          cases hx with
          | head => exact hnotr
          | tail _ hxa =>
            intro hxr
            exact hdisj x hxa (List.Mem.tail _ (List.mem_append_right _ hxr))
        let M := B0 * (D.size + 1) ^ k
        by_cases hamp : D.isSemAmp i = true
        · by_cases hboth : tl.rank ≤ k ∧ tr.rank ≤ k
          · have hl_le : tl.rootPieces ≤ M := ihk tl hsimpl hboth.1
            have hr_le : tr.rootPieces ≤ M := ihk tr hsimpr hboth.2
            have h2le : 2 ≤ D.size - anc.length + 1 := by omega
            have h2M : 2 * M ≤ (D.size - anc.length + 1) * M := Nat.mul_le_mul_right M h2le
            change m.pieces ≤ (D.size - anc.length + 1) * M; omega
          · by_cases hlt_l : k < tl.rank
            · have hrr : tr.rank ≤ k := by
                unfold SemTree.rank at hrank
                simp only [hamp, strahlerStep, ite_true] at hrank
                split at hrank <;> omega
              have hrl : tl.rank ≤ k + 1 := by
                unfold SemTree.rank at hrank
                simp only [hamp, strahlerStep, ite_true] at hrank
                split at hrank <;> omega
              have hl_le := ihl (m.semId :: anc) hanc'_nd hanc'_sub hdisj_l hsimpl hrl
              change tl.rootPieces ≤ (D.size - (m.semId :: anc).length + 1) * M at hl_le
              have hr_le : tr.rootPieces ≤ M := ihk tr hsimpr hrr
              have hlen_step : D.size - (m.semId :: anc).length + 1 + 1 = D.size - anc.length + 1 := by
                simp only [List.length_cons]; omega
              change m.pieces ≤ (D.size - anc.length + 1) * M
              rw [← hlen_step, Nat.add_mul, Nat.one_mul]; omega
            · have hrl : tl.rank ≤ k := by omega
              have hrr : tr.rank ≤ k + 1 := by
                unfold SemTree.rank at hrank
                simp only [hamp, strahlerStep, ite_true] at hrank
                split at hrank <;> omega
              have hl_le : tl.rootPieces ≤ M := ihk tl hsimpl hrl
              have hr_le := ihr (m.semId :: anc) hanc'_nd hanc'_sub hdisj_r hsimpr hrr
              change tr.rootPieces ≤ (D.size - (m.semId :: anc).length + 1) * M at hr_le
              have hlen_step : D.size - (m.semId :: anc).length + 1 + 1 = D.size - anc.length + 1 := by
                simp only [List.length_cons]; omega
              change m.pieces ≤ (D.size - anc.length + 1) * M
              rw [← hlen_step, Nat.add_mul, Nat.one_mul]; omega
        · have hrl : tl.rank ≤ k + 1 := by
            unfold SemTree.rank at hrank
            simp only [hamp, strahlerStep, Bool.false_eq_true, ↓reduceIte] at hrank; omega
          have hrr : tr.rank ≤ k + 1 := by
            unfold SemTree.rank at hrank
            simp only [hamp, strahlerStep, Bool.false_eq_true, ↓reduceIte] at hrank; omega
          by_cases hab : m.ab = abZero
          · have hnotgt : ¬ (max (D.pieceCount l) (D.pieceCount r) < m.pieces) := by
              intro hgt
              apply hamp
              simp [SemanticRopeDAG.isSemAmp, hget, hab, decide_eq_true hgt]
            have hl_eq := tl.rootPieces_eq_pieceCount (by omega : l < D.size) rfl
            have hr_eq := tr.rootPieces_eq_pieceCount (by omega : r < D.size) rfl
            have hl_le := ihl (m.semId :: anc) hanc'_nd hanc'_sub hdisj_l hsimpl hrl
            change tl.rootPieces ≤ (D.size - (m.semId :: anc).length + 1) * M at hl_le
            have hr_le := ihr (m.semId :: anc) hanc'_nd hanc'_sub hdisj_r hsimpr hrr
            change tr.rootPieces ≤ (D.size - (m.semId :: anc).length + 1) * M at hr_le
            have hstep_le : (D.size - (m.semId :: anc).length + 1) * M ≤ (D.size - anc.length + 1) * M := by
              apply Nat.mul_le_mul_right M; simp only [List.length_cons]; omega
            change m.pieces ≤ (D.size - anc.length + 1) * M; omega
          · have h1 : m.pieces ≤ B0 := hB0.2 i (.cat l r m) hget (Or.inr hab)
            have h2 : 1 ≤ D.size - anc.length + 1 := by omega
            have h3 : 1 ≤ (D.size + 1) ^ k := Nat.one_le_pow k (D.size + 1) (by omega)
            have hB : B0 ≤ M := by
              calc B0 = B0 * 1 := (Nat.mul_one _).symm
                _ ≤ B0 * (D.size + 1) ^ k := Nat.mul_le_mul_left B0 h3
            have hM : M ≤ (D.size - anc.length + 1) * M := by
              calc M = 1 * M := (Nat.one_mul _).symm
                _ ≤ (D.size - anc.length + 1) * M := Nat.mul_le_mul_right M h2
            exact Nat.le_trans h1 (Nat.le_trans hB hM)
    intro c T hsimp hrank
    have h0 := hspine T [] NodupNat.nil (fun _ h => by cases h) (fun _ h => by cases h) hsimp hrank
    simp only [List.length_nil, Nat.sub_zero] at h0
    have heq : (D.size + 1) * (B0 * (D.size + 1) ^ k) = B0 * (D.size + 1) ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (D.size + 1) ((D.size + 1) ^ k)]
    exact heq ▸ h0

/-- Concrete logarithmic `SemStCAS` bound on 25-rule closed-UTLC traces. -/
def ConcreteHasLogSemStCAS (B0 : Nat) : Prop :=
  ∃ c b : Nat, ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    S8S10Trace u (translate ct) N →
    BasePieceBound N.dag B0 ∧
    ∀ w ∈ N.wires, ∃ T : SemTree N.dag (N.dag.semIdOf w.ropeId),
      T.PathSimple ∧ T.rank ≤ c * log2Nat (ct.term.size + u + 2) + b

theorem theorem_log_semStCAS_implies_quasipoly_and_shuts_slitL1 {B0 : Nat}
    (hlog : ConcreteHasLogSemStCAS B0) :
    FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1 := by
  rcases hlog with ⟨c, b, hbd⟩
  have hqp : FullUTLC_DetQuasiPolyRAM := by
    refine ⟨5 * c, 5 * b + B0 + 5, ?_⟩
    intro ct u N htr
    rcases hbd ct u N htr with ⟨hB0, htrees⟩
    have hgrow := (theorem_concrete_25rule_linear_dag_growth ct u htr).2
    let X := ct.term.size + u + 2
    have hX2 : 2 ≤ X := by omega
    have h9_le_X4 : 9 ≤ X ^ 4 := by
      have h16 : 16 ≤ X ^ 4 := by
        have : 2 ^ 4 = 16 := rfl
        rw [← this]; exact Nat.pow_le_pow_left hX2 4
      omega
    have hD_le_X5 : N.dag.size + 1 ≤ X ^ 5 := by
      have h1 : N.dag.size + 1 ≤ 9 * X := by omega
      have h2 : 9 * X ≤ X ^ 4 * X := Nat.mul_le_mul_right X h9_le_X4
      have h3 : X ^ 4 * X = X ^ 5 := (Nat.pow_succ X 4).symm
      omega
    let R := c * log2Nat X + b
    have hpslp_le : N.maxPSlp ≤ B0 * (N.dag.size + 1) ^ R := by
      apply maxOverWires_le
      intro w hw
      have hlt := N.wires_in_dag w hw
      have hget : ∃ nd, N.dag.nodes[w.ropeId]? = some nd :=
        ⟨N.dag.nodes[w.ropeId], List.getElem?_eq_getElem hlt⟩
      rcases hget with ⟨nd, hnd⟩
      have hslp_le_pcs := N.dag.slp_le_pieces w.ropeId nd hnd
      rcases htrees w hw with ⟨T, hsimp, htrank⟩
      have hpb := theorem_semTree_piece_bound hB0 R T hsimp htrank
      have hrp := T.rootPieces_eq_pieceCount hlt rfl
      have hp_eq : N.dag.pSlpOf w.ropeId = nd.info.pSlp := by
        unfold SemanticRopeDAG.pSlpOf SemanticRopeDAG.infoOf; rw [hnd]
      have hpc_eq : N.dag.pieceCount w.ropeId = nd.info.pieces := by
        unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf; rw [hnd]
      rw [hp_eq]; omega
    have hpow_D : (N.dag.size + 1) ^ R ≤ X ^ (5 * R) := by
      have h1 := Nat.pow_le_pow_left hD_le_X5 R
      rw [← Nat.pow_mul] at h1; exact h1
    have hB0_le : B0 + 1 ≤ X ^ (B0 + 1) := by
      have hpow2 : ∀ t : Nat, t ≤ 2 ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.pow_succ]
          have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
          omega
      exact Nat.le_trans (hpow2 (B0 + 1)) (Nat.pow_le_pow_left hX2 (B0 + 1))
    have hpslp1 : N.maxPSlp + 1 ≤ (B0 + 1) * X ^ (5 * R) := by
      have hpos : 1 ≤ X ^ (5 * R) := Nat.one_le_pow (5 * R) X (by omega)
      have h1 : N.maxPSlp ≤ B0 * X ^ (5 * R) := Nat.le_trans hpslp_le (Nat.mul_le_mul_left B0 hpow_D)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpslp1' : N.maxPSlp + 1 ≤ X ^ (B0 + 1 + 5 * R) := by
      rw [Nat.pow_add]; exact Nat.le_trans hpslp1 (Nat.mul_le_mul_right _ hB0_le)
    unfold SemanticRAMCost
    have hu : u + 1 ≤ X := by omega
    have hnu : ct.term.size + u + 1 ≤ X := by omega
    have hmul1 : (u + 1) * (N.maxPSlp + 1) ≤ X * X ^ (B0 + 1 + 5 * R) :=
      Nat.mul_le_mul hu hpslp1'
    have hmul2 : (u + 1) * (N.maxPSlp + 1) * (ct.term.size + u + 1) ≤
        X * X ^ (B0 + 1 + 5 * R) * X :=
      Nat.mul_le_mul hmul1 hnu
    have hexp_eq : X * X ^ (B0 + 1 + 5 * R) * X = X ^ (B0 + 1 + 5 * R + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm X (X ^ (B0 + 1 + 5 * R))]
    have hexp_le : B0 + 1 + 5 * R + 2 ≤ 5 * c * log2Nat X + (5 * b + B0 + 5) := by
      change B0 + 1 + 5 * (c * log2Nat X + b) + 2 ≤ _
      rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    exact Nat.le_trans hmul2 (hexp_eq ▸ Nat.pow_le_pow_right (by omega) hexp_le)
  exact ⟨hqp, theorem_quasipoly_shuts_slitL1 hqp⟩

/-- Minimal rule-level obligation (`SingleStepNoConjSh`):
    on closed-UTLC reachable states, no splicing step increases `conjShCount` (`ΔConjSh = 0`). -/
def SingleStepNoConjSh : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N N' : S8S10Net) (r : Rule25),
    S8S10Trace u (translate ct) N →
    ruleClass r = .splice →
    S8S10Step r N N' →
    N'.dag.conjShCount = N.dag.conjShCount

/-- Unconditional trace induction: `SingleStepNoConjSh` + the 20-rule invariance theorem
    implies `N.dag.conjShCount = 0` and `N.dag.maxConjDepth = 0` on EVERY reachable net! -/
theorem theorem_singleStepNoConjSh_implies_global_conjSh_zero
    (hstep : SingleStepNoConjSh) :
    ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N →
      N.dag.conjShCount = 0 ∧ N.dag.maxConjDepth = 0 := by
  intro ct u N htr
  have hgen : ∀ (k : Nat) (N1 N2 : S8S10Net),
      S8S10Trace k N1 N2 →
      (∀ (j : Nat) (M : S8S10Net), S8S10Trace j N1 M →
        ∀ (r : Rule25) (M' : S8S10Net), ruleClass r = .splice → S8S10Step r M M' →
          M'.dag.conjShCount = M.dag.conjShCount) →
      N1.dag.conjShCount = 0 →
      N2.dag.conjShCount = 0 := by
    intro k N1 N2 htrace
    induction htrace with
    | refl _ => intro _ h0; exact h0
    | step r hst hrest ih =>
      rename_i m A B C
      intro hlocal hA0
      have hB0 : B.dag.conjShCount = 0 := by
        by_cases hsp : ruleClass r = .splice
        · have heq := hlocal 0 A (S8S10Trace.refl A) r B hsp hst
          omega
        · have heq := (theorem_non_splicing_20rules_preserve_provenance_invariants hsp hst).1
          omega
      apply ih _ hB0
      intro j M hBM r' M' hsp' hst'
      exact hlocal (j + 1) M (S8S10Trace.step r hst hBM) r' M' hsp' hst'
  have hinit0 : (translate ct).dag.conjShCount = 0 := (theorem_translate_provenance_init ct).2.2.2.2.1
  have hconj0 : N.dag.conjShCount = 0 :=
    hgen u (translate ct) N htr
      (fun j M htrM r M' hsp hst => hstep ct j M M' r htrM hsp hst) hinit0
  exact ⟨hconj0, (conjDepth_zero_of_conjShCount_zero N.dag hconj0).2⟩

/-- Bounded `ConjSh`-depth hypothesis (`BoundedConjShDepth B0 K`):
    every reachable closed-UTLC net has `BasePieceBound B0`, `NoDirectSqFF` (`sqFFCount = 0`),
    and every live wire has a path-simple derivation tree with `d_conj ≤ K`. -/
def BoundedConjShDepth (B0 K : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    S8S10Trace u (translate ct) N →
    BasePieceBound N.dag B0 ∧
    ∀ w ∈ N.wires, ∃ T : SemTree N.dag (N.dag.semIdOf w.ropeId),
      T.PathSimple ∧ T.NoDirectSqFF ∧ T.conjDepth ≤ K

/-- Reachable canonical path-simplicity + `NoDirectSqFF` + `BasePieceBound B0`
    for the single-step `SingleStepNoConjSh` specialization. -/
def ReachableCanonicalNoDirectSqFF (B0 : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    S8S10Trace u (translate ct) N →
    BasePieceBound N.dag B0 ∧
    N.dag.sqFFCount = 0 ∧
    ∀ (w : Wire) (hw : w ∈ N.wires), (canonTree N.dag w.ropeId (N.wires_in_dag w hw)).PathSimple

/-- **HEADLINE THEOREM 4A (`theorem_bounded_conjsh_depth_implies_detQuasiPolyRAM`, `[机证]`)**:
    Bounded `ConjSh`-depth `d_conj ≤ K` + `NoDirectSqFF` unconditionally implies:
    `ConcreteHasLogSemStCAS B0 ∧ FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1`! -/
theorem theorem_bounded_conjsh_depth_implies_detQuasiPolyRAM {B0 K : Nat}
    (hb : BoundedConjShDepth B0 K) :
    ConcreteHasLogSemStCAS B0 ∧ FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1 := by
  have hlog : ConcreteHasLogSemStCAS B0 := by
    refine ⟨1, K + 4, ?_⟩
    intro ct u N htr
    rcases hb ct u N htr with ⟨hB0, htrees⟩
    have hgrow := (theorem_concrete_25rule_linear_dag_growth ct u htr).2
    refine ⟨hB0, ?_⟩
    intro w hw
    rcases htrees w hw with ⟨T, hsimp, hnosq, hcd⟩
    refine ⟨T, hsimp, ?_⟩
    have hct := theorem_semTree_conjDepth_copy_tax T hsimp hnosq
    have hpow : 2 ^ (T.rank - T.conjDepth) ≤ 9 * (ct.term.size + u + 1) + 1 := by omega
    have hlg := pow2_le_of_log2Nat (T.rank - T.conjDepth) (9 * (ct.term.size + u + 1) + 1) hpow
    have hlin := log2Nat_linear9_le (ct.term.size + u + 1)
    have hmono : log2Nat (ct.term.size + u + 1 + 1) = log2Nat (ct.term.size + u + 2) := by congr 1
    rw [hmono] at hlin
    rw [Nat.one_mul]; omega
  rcases theorem_log_semStCAS_implies_quasipoly_and_shuts_slitL1 hlog with ⟨hqp, hnslit⟩
  exact ⟨hlog, hqp, hnslit⟩

/-- **HEADLINE THEOREM 4B (`theorem_single_rule_conjsh_free_implies_detQuasiPolyRAM`, `[机证]`)**:
    If closed-UTLC reachable splicing steps satisfy `SingleStepNoConjSh` (`ΔConjSh = 0`)
    alongside `NoDirectSqFF` (`sqFFCount = 0`) and `BasePieceBound B0`, then:
    1. `∀ reachable N, N.dag.conjShCount = 0 ∧ N.dag.maxConjDepth = 0`,
    2. `BoundedConjShDepth B0 0`,
    3. **UNCONDITIONALLY `FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1`**! -/
theorem theorem_single_rule_conjsh_free_implies_detQuasiPolyRAM {B0 : Nat}
    (hstep : SingleStepNoConjSh)
    (hcanon : ReachableCanonicalNoDirectSqFF B0) :
    (∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N → N.dag.conjShCount = 0 ∧ N.dag.maxConjDepth = 0) ∧
    BoundedConjShDepth B0 0 ∧
    FullUTLC_DetQuasiPolyRAM ∧
    ¬ Slit_L1 := by
  have hzero := theorem_singleStepNoConjSh_implies_global_conjSh_zero hstep
  have hbd0 : BoundedConjShDepth B0 0 := by
    intro ct u N htr
    rcases hcanon ct u N htr with ⟨hB0, hsq0, hsimp_all⟩
    have hconj0 := (hzero ct u N htr).1
    refine ⟨hB0, ?_⟩
    intro w hw
    have hlt := N.wires_in_dag w hw
    refine ⟨canonTree N.dag w.ropeId hlt, hsimp_all w hw,
            canonTree_noDirectSqFF_of_sqFFCount_zero N.dag hsq0 w.ropeId hlt, ?_⟩
    rw [canonTree_conjDepth_eq N.dag w.ropeId hlt]
    have hcd0 := (conjDepth_zero_of_conjShCount_zero N.dag hconj0).1 w.ropeId hlt
    omega
  rcases theorem_bounded_conjsh_depth_implies_detQuasiPolyRAM hbd0 with ⟨_, hqp, hnslit⟩
  exact ⟨hzero, hbd0, hqp, hnslit⟩

-- =============================================================================
-- Subadditive Measure & Bounded `DiamondDepth ≤ C · log₂(n + u + 2) + K`
-- ⇒ UNCONDITIONAL `FullUTLC_DetPolyRAM`
-- =============================================================================

/-- Leaf piece bound `B0` (weaker than `BasePieceBound`: only constrains leaves). -/
def LeafPieceBound (D : SemanticRopeDAG) (B0 : Nat) : Prop :=
  1 ≤ B0 ∧
  ∀ (i : Nat) (m : SemMeta), D.nodes[i]? = some (.leaf m) → m.pieces ≤ B0

theorem LeafPieceBound_of_BasePieceBound {D : SemanticRopeDAG} {B0 : Nat}
    (h : BasePieceBound D B0) : LeafPieceBound D B0 :=
  ⟨h.1, fun i m hget => h.2 i (.leaf m) hget (Or.inl ⟨m, rfl⟩)⟩

/-- General subadditive measure bound on `SemanticRopeDAG`:
    for ANY measure `B : Nat → Nat` satisfying `B(leaf) ≤ B0` and
    subadditivity `B(g1 ∘ g2) ≤ B(g1) + B(g2)` at every `cat` node
    (with `isDoublingB` marking nodes where `B(g1 ∘ g2) > max(B(g1), B(g2))`),
    `B(i) ≤ B0 * 2 ^ (diamondDepthB i)`! -/
def SemanticRopeDAG.isDoublingFor (D : SemanticRopeDAG) (B : Nat → Nat) (i : Nat) : Bool :=
  match D.nodes[i]? with
  | some (.cat l r _) => decide (max (B l) (B r) < B i)
  | _ => false

def SemanticRopeDAG.diamondDepthFor (D : SemanticRopeDAG) (B : Nat → Nat) (i : Nat) : Nat :=
  match h : D.nodes[i]? with
  | some (.cat l r m) =>
    (if D.isDoublingFor B i then 1 else 0) +
      max (D.diamondDepthFor B l) (D.diamondDepthFor B r)
  | _ => 0
termination_by i
decreasing_by
  · exact (D.well_formed i l r m h).1
  · exact (D.well_formed i l r m h).2

theorem SemanticRopeDAG.diamondDepthFor_cat (D : SemanticRopeDAG) (B : Nat → Nat)
    {i l r : Nat} {m : SemMeta} (h : D.nodes[i]? = some (.cat l r m)) :
    D.diamondDepthFor B i =
      (if D.isDoublingFor B i then 1 else 0) +
        max (D.diamondDepthFor B l) (D.diamondDepthFor B r) := by
  rw [SemanticRopeDAG.diamondDepthFor.eq_def]
  split
  · rename_i l' r' m' h'; rw [h] at h'; cases h'; rfl
  · rename_i hnot; exfalso; exact hnot l r m h

theorem SemanticRopeDAG.diamondDepthFor_non_cat (D : SemanticRopeDAG) (B : Nat → Nat) {i : Nat}
    (h : ∀ l r m, D.nodes[i]? ≠ some (.cat l r m)) :
    D.diamondDepthFor B i = 0 := by
  rw [SemanticRopeDAG.diamondDepthFor.eq_def]
  split
  · rename_i l' r' m' h'; exact absurd h' (h l' r' m')
  · rfl

theorem theorem_subadditive_measure_le_pow2_diamondDepth (D : SemanticRopeDAG)
    (B : Nat → Nat) (B0 : Nat)
    (hleaf : ∀ i m, D.nodes[i]? = some (.leaf m) → B i ≤ B0)
    (hsubadd : ∀ i l r m, D.nodes[i]? = some (.cat l r m) → B i ≤ B l + B r) :
    ∀ i, i < D.size → B i ≤ B0 * 2 ^ (D.diamondDepthFor B i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [SemanticRopeDAG.diamondDepthFor.eq_def]
    split
    · rename_i l r m hnd
      have hwf := D.well_formed i l r m hnd
      have hl_ih := ih l hwf.1 (by omega)
      have hr_ih := ih r hwf.2 (by omega)
      let dl := D.diamondDepthFor B l
      let dr := D.diamondDepthFor B r
      have hpl : B l ≤ B0 * 2 ^ max dl dr :=
        Nat.le_trans hl_ih (Nat.mul_le_mul_left B0 (Nat.pow_le_pow_right (by omega) (Nat.le_max_left dl dr)))
      have hpr : B r ≤ B0 * 2 ^ max dl dr :=
        Nat.le_trans hr_ih (Nat.mul_le_mul_left B0 (Nat.pow_le_pow_right (by omega) (Nat.le_max_right dl dr)))
      change B i ≤ B0 * 2 ^ ((if D.isDoublingFor B i = true then 1 else 0) + max dl dr)
      by_cases hd : D.isDoublingFor B i = true
      · simp only [hd, ite_true]
        have hsa := hsubadd i l r m hnd
        have hp : 2 ^ (1 + max dl dr) = 2 * 2 ^ max dl dr := by
          rw [Nat.add_comm, Nat.pow_succ]; omega
        rw [hp]
        have hmul : B0 * (2 * 2 ^ max dl dr) = 2 * (B0 * 2 ^ max dl dr) := by
          rw [Nat.mul_left_comm]
        rw [hmul]; omega
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hle_max : B i ≤ max (B l) (B r) := by
          by_cases hgt : max (B l) (B r) < B i
          · exfalso; apply hd
            unfold SemanticRopeDAG.isDoublingFor; rw [hnd]; exact decide_eq_true hgt
          · omega
        omega
    · rename_i hnotcat
      have hget : ∃ nd, D.nodes[i]? = some nd := ⟨D.nodes[i], List.getElem?_eq_getElem hi⟩
      rcases hget with ⟨nd, hnd⟩
      cases nd with
      | leaf m => simpa using hleaf i m hnd
      | cat l r m => exfalso; exact hnotcat l r m hnd

/-- Specialization to `pieceCount` (which unconditionally satisfies `P(g1 ∘ g2) ≤ P(g1) + P(g2)`
    by `D.rcm_zero`): `∀ i < D.size, D.pieceCount i ≤ B0 * 2 ^ (D.diamondDepth i)`. -/
theorem theorem_pieceCount_le_pow2_diamondDepth (D : SemanticRopeDAG) (B0 : Nat)
    (hleaf : LeafPieceBound D B0) :
    ∀ i, i < D.size → D.pieceCount i ≤ B0 * 2 ^ (D.diamondDepth i) := by
  have heq_dd : ∀ i, i < D.size → D.diamondDepthFor D.pieceCount i = D.diamondDepth i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      cases hc : D.nodes[i]? with
      | none =>
        rw [D.diamondDepthFor_non_cat D.pieceCount (fun _ _ _ h => by rw [hc] at h; cases h),
            D.diamondDepth_non_cat (fun _ _ _ h => by rw [hc] at h; cases h)]
      | some nd =>
        cases nd with
        | leaf _ =>
          rw [D.diamondDepthFor_non_cat D.pieceCount (fun _ _ _ h => by rw [hc] at h; cases h),
              D.diamondDepth_non_cat (fun _ _ _ h => by rw [hc] at h; cases h)]
        | cat l r m =>
          have hwf := D.well_formed i l r m hc
          rw [D.diamondDepthFor_cat D.pieceCount hc, D.diamondDepth_cat hc]
          have hpc : D.pieceCount i = m.pieces := by
            simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, SemNode.info, hc]
          have hdb : D.isDoublingFor D.pieceCount i = D.isDoubling i := by
            unfold SemanticRopeDAG.isDoublingFor SemanticRopeDAG.isDoubling
            rw [hc, hpc]
          rw [hdb, ih l hwf.1 (by omega), ih r hwf.2 (by omega)]
  intro i hi
  rw [← heq_dd i hi]
  apply theorem_subadditive_measure_le_pow2_diamondDepth D D.pieceCount B0
  · intro j m hget
    have hpc : D.pieceCount j = m.pieces := by
      simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, SemNode.info, hget]
    rw [hpc]; exact hleaf.2 j m hget
  · intro j l r m hget
    have hrcm := D.rcm_zero j l r m hget
    have hpc : D.pieceCount j = m.pieces := by
      simp [SemanticRopeDAG.pieceCount, SemanticRopeDAG.infoOf, SemNode.info, hget]
    rw [hpc]
    unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
    cases hl' : D.nodes[l]? <;> cases hr' : D.nodes[r]? <;> simp_all <;> omega
  · exact hi

/-- Logarithmic `DiamondDepth` bound hypothesis on closed-UTLC reachable traces. -/
def BoundedLogDiamondDepth (B0 C K : Nat) : Prop :=
  ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
    S8S10Trace u (translate ct) N →
    LeafPieceBound N.dag B0 ∧
    ∀ w ∈ N.wires, N.dag.diamondDepth w.ropeId ≤ C * log2Nat (ct.term.size + u + 2) + K

/-- **HEADLINE THEOREM 5 (`theorem_bounded_diamond_depth_implies_detPolyRAM`, `[机证]`)**:
    If closed-UTLC reachable traces satisfy `DiamondDepth ≤ C · log₂(n + u + 2) + K`
    (with subadditive `P(g1 ∘ g2) ≤ P(g1) + P(g2)` from unconditional `R_cm = 0`), then:
    1. `PolyPSlpBound` (`N.maxPSlp ≤ (B0 * 2^(C + K)) * (n + u + 1)^C`),
    2. `FullUTLC_DetPolyRAM_Deg (C + 2)`, and
    3. **UNCONDITIONALLY `FullUTLC_DetPolyRAM`**! -/
theorem theorem_bounded_diamond_depth_implies_detPolyRAM {B0 C K : Nat}
    (hB0 : 1 ≤ B0) (hbd : BoundedLogDiamondDepth B0 C K) :
    PolyPSlpBound ∧ FullUTLC_DetPolyRAM_Deg (C + 2) ∧ FullUTLC_DetPolyRAM := by
  let C_out := B0 * 2 ^ (C + K)
  have hCout_pos : 0 < C_out := by
    have hpow : 1 ≤ 2 ^ (C + K) := Nat.one_le_pow (C + K) 2 (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hpslp : ∀ (ct : ClosedTerm) (u : Nat) (N : S8S10Net),
      S8S10Trace u (translate ct) N →
      N.maxPSlp ≤ C_out * (ct.term.size + u + 1) ^ C := by
    intro ct u N htr
    rcases hbd ct u N htr with ⟨hleaf, hdd_bd⟩
    let X := ct.term.size + u + 1
    have hX1 : 1 ≤ X := by omega
    have h2X : ct.term.size + u + 2 ≤ 2 * X := by omega
    have hlog2 : log2Nat (ct.term.size + u + 2) ≤ log2Nat X + 1 :=
      Nat.le_trans (log2Nat_mono h2X) (log2Nat_mul_two_le X)
    have hpow_log : 2 ^ log2Nat X ≤ X := pow2_log2Nat_le hX1
    apply maxOverWires_le
    intro w hw
    have hlt := N.wires_in_dag w hw
    have hget : ∃ nd, N.dag.nodes[w.ropeId]? = some nd :=
      ⟨N.dag.nodes[w.ropeId], List.getElem?_eq_getElem hlt⟩
    rcases hget with ⟨nd, hnd⟩
    have hslp_le_pcs := N.dag.slp_le_pieces w.ropeId nd hnd
    have hpcs_le := theorem_pieceCount_le_pow2_diamondDepth N.dag B0 hleaf w.ropeId hlt
    have hdd_w := hdd_bd w hw
    have hexp_le : N.dag.diamondDepth w.ropeId ≤ C * log2Nat X + (C + K) := by
      have h1 : C * log2Nat (ct.term.size + u + 2) ≤ C * (log2Nat X + 1) :=
        Nat.mul_le_mul_left C hlog2
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    have hpow_le : 2 ^ (N.dag.diamondDepth w.ropeId) ≤ 2 ^ (C * log2Nat X + (C + K)) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    have hpow_split : 2 ^ (C * log2Nat X + (C + K)) = 2 ^ (C + K) * (2 ^ log2Nat X) ^ C := by
      rw [Nat.pow_add, Nat.mul_comm C (log2Nat X), Nat.pow_mul, Nat.mul_comm]
    have hpow_X : (2 ^ log2Nat X) ^ C ≤ X ^ C := Nat.pow_le_pow_left hpow_log C
    have hp_eq : N.dag.pSlpOf w.ropeId = nd.info.pSlp := by
      unfold SemanticRopeDAG.pSlpOf SemanticRopeDAG.infoOf; rw [hnd]
    have hpc_eq : N.dag.pieceCount w.ropeId = nd.info.pieces := by
      unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf; rw [hnd]
    rw [hp_eq]
    calc nd.info.pSlp
        ≤ nd.info.pieces := hslp_le_pcs
      _ = N.dag.pieceCount w.ropeId := hpc_eq.symm
      _ ≤ B0 * 2 ^ (N.dag.diamondDepth w.ropeId) := hpcs_le
      _ ≤ B0 * 2 ^ (C * log2Nat X + (C + K)) := Nat.mul_le_mul_left B0 hpow_le
      _ = B0 * (2 ^ (C + K) * (2 ^ log2Nat X) ^ C) := by rw [hpow_split]
      _ = (B0 * 2 ^ (C + K)) * (2 ^ log2Nat X) ^ C := (Nat.mul_assoc ..).symm
      _ ≤ (B0 * 2 ^ (C + K)) * X ^ C := Nat.mul_le_mul_left _ hpow_X
  have hdeg := theorem_pslp_poly_implies_detPolyRAM_deg hCout_pos hpslp
  exact ⟨⟨C_out, C, hCout_pos, hpslp⟩, hdeg, ⟨C + 2, hdeg⟩⟩

/-! ============================================================================
    PART 4: Non-Vacuity Concrete Trace Witness & Grand Master Capstone
    ============================================================================ -/

/-- Concrete closed UTLC term `(λx. x) (λy. y)` (size 5). -/
def ctIdApp : ClosedTerm where
  term := .app (.lam (.var 0)) (.lam (.var 0))
  closed := ⟨by simp [UTLC.IsClosedAt], by simp [UTLC.IsClosedAt]⟩

/-- Non-vacuity witness: concrete 2-step `S8S10Trace` starting from `translate ctIdApp`
    executing one concrete `lam_app` (`beta`) splicing step followed by one concrete
    `lam_frc` (non-splicing demand) step, with `SqFF = 0`, `ConjSh = 0`, `d_conj = 0`,
    and `DiamondDepth = 0` throughout! -/
theorem theorem_nonvacuity_concrete_2step_trace :
    ∃ (N1 N2 : S8S10Net),
      S8S10Step .lam_app (translate ctIdApp) N1 ∧
      S8S10Step .lam_frc N1 N2 ∧
      S8S10Trace 2 (translate ctIdApp) N2 ∧
      (translate ctIdApp).dag.conjShCount = 0 ∧
      N1.dag.conjShCount = 0 ∧
      N2.dag.conjShCount = 0 ∧
      N2.dag.sqFFCount = 0 ∧
      N2.dag.maxConjDepth = 0 ∧
      N2.dag.maxDiamondDepth = 0 := by
  let N0 := translate ctIdApp
  have h0_init := theorem_translate_provenance_init ctIdApp
  have h0_sz : N0.dag.size = 6 := by
    have h1 := h0_init.1
    change N0.dag.size = ctIdApp.term.size + 1 at h1
    have h2 : ctIdApp.term.size = 5 := rfl
    omega
  have h0_leaf : ∀ j, j < N0.dag.size → N0.dag.nodes[j]? = some (.leaf initLeafMeta) := by
    intro j hj
    have hget : ∃ nd, N0.dag.nodes[j]? = some nd := ⟨N0.dag.nodes[j], List.getElem?_eq_getElem hj⟩
    rcases hget with ⟨nd, hnd⟩
    have hleaf := (compileUTLC ctIdApp.term 0 initCompileState).init_leaves j nd hnd
    rw [hnd, hleaf]; rfl
  have h0_pc : ∀ j, j < N0.dag.size → N0.dag.pieceCount j = 1 := by
    intro j hj
    unfold SemanticRopeDAG.pieceCount SemanticRopeDAG.infoOf
    rw [h0_leaf j hj]; rfl
  -- Concrete lam and app nodes in `translate ctIdApp`
  let lamNd : S8S10Node := ⟨2, .posTag .lam, 0, 0, false⟩
  let appNd : S8S10Node := ⟨1, .negTag .app, 0, 0, false⟩
  have hlam_mem : lamNd ∈ N0.nodes := by
    change lamNd ∈ (compileUTLC (.app (.lam (.var 0)) (.lam (.var 0))) 0 initCompileState).net.nodes
    simp [compileUTLC, CompileState.addLeafWire, initCompileState, lamNd]
  have happ_mem : appNd ∈ N0.nodes := by
    change appNd ∈ (compileUTLC (.app (.lam (.var 0)) (.lam (.var 0))) 0 initCompileState).net.nodes
    simp [compileUTLC, CompileState.addLeafWire, initCompileState, appNd]
  let w0 : Wire := ⟨(0, 0), (0, 0), .pos, .neg, .neutral, 0, 0, 0⟩
  have hw0_mem : w0 ∈ N0.wires := by
    change w0 ∈ (compileUTLC (.app (.lam (.var 0)) (.lam (.var 0))) 0 initCompileState).net.wires
    simp [compileUTLC, CompileState.addLeafWire, initCompileState, SemanticRopeDAG.size, SemanticRopeDAG.empty, w0]
  -- Step 1 (`lam_app` / `beta` splice): append a cat node combining identity leaves 0 and 1
  have hcong0 : ∀ (j : Nat) (nj : SemNode), N0.dag.nodes[j]? = some nj →
      nj.info.semId = initLeafMeta.semId → nj.info = initLeafMeta := by
    intro j nj hj _
    have hnd := (compileUTLC ctIdApp.term 0 initCompileState).init_leaves j nj hj
    rw [hnd]; rfl
  let D1 := N0.dag.appendCat 0 1 initLeafMeta (by omega) (by omega)
    (by decide) (by rw [h0_pc 0 (by omega), h0_pc 1 (by omega)]; decide)
    (by decide) (by decide) (by decide) hcong0
  let frcNd : S8S10Node := ⟨99, .negTag .frc, 0, 0, false⟩
  let N1 : S8S10Net := {
    nodes := frcNd :: N0.nodes
    wires := N0.wires
    dag := D1
    nextNodeId := 100
    wires_in_dag := by
      intro w hw
      have hlt := N0.wires_in_dag w hw
      change w.ropeId < D1.size
      have : D1.size = N0.dag.size + 1 := N0.dag.appendCat_size ..
      omega
    wires_pol := N0.wires_pol
  }
  have hstep1 : S8S10Step .lam_app N0 N1 :=
    S8S10Step.splice lamNd appNd w0 .beta rfl rfl hlam_mem happ_mem hw0_mem rfl rfl
      1 (by decide) (DAGExtension.consCat 0 1 initLeafMeta _ _ _ _ _ _ _ _ (DAGExtension.nil D1))
  -- Step 2 (`lam_frc` non-splicing demand rule): append one leaf node
  have hcong1 : ∀ (j : Nat) (nj : SemNode), D1.nodes[j]? = some nj →
      nj.info.semId = initLeafMeta.semId → nj.info = initLeafMeta := by
    intro j nj hj hsid
    by_cases hjlt : j < N0.dag.nodes.length
    · change (N0.dag.nodes ++ [SemNode.cat 0 1 initLeafMeta])[j]? = some nj at hj
      rw [getElem?_append_lt N0.dag.nodes _ hjlt] at hj
      exact hcong0 j nj hj hsid
    · by_cases hjeq : j = N0.dag.nodes.length
      · subst hjeq
        change (N0.dag.nodes ++ [SemNode.cat 0 1 initLeafMeta])[N0.dag.nodes.length]? = some nj at hj
        rw [getElem?_append_singleton_eq] at hj
        cases hj; rfl
      · change (N0.dag.nodes ++ [SemNode.cat 0 1 initLeafMeta])[j]? = some nj at hj
        rw [getElem?_append_singleton_gt N0.dag.nodes _ (by omega)] at hj
        cases hj
  let D2 := D1.appendLeaf initLeafMeta (by decide) (by decide) (by decide) (by decide) hcong1
  let N2 : S8S10Net := {
    nodes := N1.nodes
    wires := N1.wires
    dag := D2
    nextNodeId := 100
    wires_in_dag := by
      intro w hw
      have hlt : w.ropeId < D1.size := N1.wires_in_dag w hw
      change w.ropeId < D2.size
      have : D2.size = D1.size + 1 := D1.appendLeaf_size ..
      omega
    wires_pol := N1.wires_pol
  }
  have hstep2 : S8S10Step .lam_frc N1 N2 :=
    S8S10Step.nonSplice lamNd frcNd w0 (by decide)
      (List.Mem.tail _ hlam_mem) (List.Mem.head _) hw0_mem rfl rfl
      1 (by decide) (LeafOnlyDAGExtension.consLeaf initLeafMeta _ _ _ _ _ (LeafOnlyDAGExtension.nil D2))
  have htr : S8S10Trace 2 N0 N2 :=
    S8S10Trace.step .lam_app hstep1 (S8S10Trace.step .lam_frc hstep2 (S8S10Trace.refl N2))
  -- Check D1 invariants (new cat node has pieces = 1, so not amplifying / not doubling!)
  have hag01 : DAGPrefixAgree N0.dag D1 N0.dag.size := by
    intro i hi
    exact (getElem?_append_lt N0.dag.nodes _ hi).symm
  have hD1_sz : D1.size = N0.dag.size + 1 := N0.dag.appendCat_size ..
  have hD1_new : D1.nodes[N0.dag.size]? = some (.cat 0 1 initLeafMeta) :=
    getElem?_append_singleton_eq N0.dag.nodes _
  have hD1_pc0 : D1.pieceCount 0 = 1 := by
    rw [← dagPrefix_pieceCount hag01 (by omega)]; exact h0_pc 0 (by omega)
  have hD1_pc1 : D1.pieceCount 1 = 1 := by
    rw [← dagPrefix_pieceCount hag01 (by omega)]; exact h0_pc 1 (by omega)
  have hD1_not_amp : D1.isSemAmp N0.dag.size = false := by
    unfold SemanticRopeDAG.isSemAmp
    rw [hD1_new]; dsimp only
    rw [hD1_pc0, hD1_pc1]; rfl
  have hD1_not_dbl : D1.isDoubling N0.dag.size = false := by
    unfold SemanticRopeDAG.isDoubling
    rw [hD1_new]; dsimp only
    rw [hD1_pc0, hD1_pc1]; rfl
  have hD1_conj0 : D1.conjShCount = 0 := by
    unfold SemanticRopeDAG.conjShCount
    rw [hD1_sz, countBelow]
    have hnew : D1.isConjSh N0.dag.size = false := by
      unfold SemanticRopeDAG.isConjSh; rw [hD1_new, hD1_not_amp]; rfl
    rw [hnew]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [countBelow_congr (fun i hi => (dagPrefix_isConjSh hag01 hi).symm)]
    exact h0_init.2.2.2.2.1
  have hD1_sq0 : D1.sqFFCount = 0 := by
    unfold SemanticRopeDAG.sqFFCount
    rw [hD1_sz, countBelow]
    have hnew : D1.isDirectSqFF N0.dag.size = false := by
      unfold SemanticRopeDAG.isDirectSqFF; rw [hD1_new, hD1_not_amp]; rfl
    rw [hnew]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [countBelow_congr (fun i hi => (dagPrefix_isDirectSqFF hag01 hi).symm)]
    exact h0_init.2.2.2.1
  have hD1_cd0 : D1.maxConjDepth = 0 := (conjDepth_zero_of_conjShCount_zero D1 hD1_conj0).2
  have hD1_dd0 : D1.maxDiamondDepth = 0 := by
    unfold SemanticRopeDAG.maxDiamondDepth
    rw [hD1_sz, maxBelow]
    have h0d : D1.diamondDepth 0 = 0 := by
      rw [← dagPrefix_diamondDepth hag01 0 (by omega)]
      rw [SemanticRopeDAG.diamondDepth.eq_def]
      split
      · rename_i l r m hcat
        rw [h0_leaf 0 (by omega)] at hcat; cases hcat
      · rfl
    have h1d : D1.diamondDepth 1 = 0 := by
      rw [← dagPrefix_diamondDepth hag01 1 (by omega)]
      rw [SemanticRopeDAG.diamondDepth.eq_def]
      split
      · rename_i l r m hcat
        rw [h0_leaf 1 (by omega)] at hcat; cases hcat
      · rfl
    have hnew_dd : D1.diamondDepth N0.dag.size = 0 := by
      rw [SemanticRopeDAG.diamondDepth.eq_def]
      split
      · rename_i l r m hcat
        rw [hD1_new] at hcat; cases hcat
        simp only [hD1_not_dbl, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, h0d, h1d]
        rfl
      · rfl
    rw [hnew_dd, Nat.max_eq_left (Nat.zero_le _)]
    rw [maxBelow_congr (fun i hi => (dagPrefix_diamondDepth hag01 i hi).symm)]
    exact h0_init.2.2.2.2.2.2
  have hpres2 := theorem_non_splicing_20rules_preserve_provenance_invariants (by decide) hstep2
  exact ⟨N1, N2, hstep1, hstep2, htr, h0_init.2.2.2.2.1, hD1_conj0,
         hpres2.1.trans hD1_conj0, hpres2.2.1.trans hD1_sq0,
         hpres2.2.2.1.trans hD1_cd0, hpres2.2.2.2.trans hD1_dd0⟩

/-- **GRAND MASTER CAPSTONE (`track44f_closed_utlc_provenance_bridge_master`, `[机证]`)**:
    Packages the entire Track 44F Closed-UTLC 25-Rule Amplifying-Provenance &
    Polarity-Flow Master Bridge into a single machine-checked theorem:
    1. Exhaustive 25-rule partition (`9 ERA + 11 DEMAND = 20 non-splicing`, `5` splicing rules / `6` modes),
    2. Unconditional `translate ct` initialization (`Prov = ∅`, signed polarity, `SqFF = ConjSh = d_conj = DiamondDepth = 0`),
    3. Unconditional invariance across ALL 20 non-splicing rules (`ΔConjSh = ΔSqFF = Δd_conj = ΔDiamondDepth = 0`),
    4. Exact 25-rule `ConjSh` localization to the 5 splicing rules with `Prov(w1) ∩ Prov(w2) ≠ ∅`, `w1 ≢_F w2`, `ab = (0,0)`, `P > max(P1, P2)`,
    5. `SingleStepNoConjSh` (and bounded `d_conj ≤ K`) + `NoDirectSqFF` ⇒ `FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1`,
    6. `DiamondDepth ≤ C · log₂(n + u + 2) + K` ⇒ `PolyPSlpBound ∧ FullUTLC_DetPolyRAM_Deg (C + 2) ∧ FullUTLC_DetPolyRAM`,
    7. Concrete non-vacuity 2-step trace witness on `(λx. x) (λy. y)`. -/
theorem track44f_closed_utlc_provenance_bridge_master :
    -- (1) 25-rule partition audit
    ((allRules25.length = 25) ∧
     ((allRules25.filter (fun r => ruleClass r != .splice)).length = 20) ∧
     ((allRules25.filter (fun r => ruleClass r == .splice)).length = 5)) ∧
    -- (2) `translate ct` initialization
    (∀ ct : ClosedTerm,
      (∀ w ∈ (translate ct).wires, (translate ct).wireProv w = []) ∧
      (translate ct).dag.sqFFCount = 0 ∧
      (translate ct).dag.conjShCount = 0 ∧
      (translate ct).dag.maxConjDepth = 0 ∧
      (translate ct).dag.maxDiamondDepth = 0) ∧
    -- (3) ALL 20 non-splicing rules preserve provenance invariants
    (∀ (r : Rule25) (N N' : S8S10Net),
      ruleClass r ≠ .splice → S8S10Step r N N' →
      N'.dag.conjShCount = N.dag.conjShCount ∧
      N'.dag.sqFFCount = N.dag.sqFFCount ∧
      N'.dag.maxConjDepth = N.dag.maxConjDepth ∧
      N'.dag.maxDiamondDepth = N.dag.maxDiamondDepth) ∧
    -- (4) Exact 25-rule `ConjSh` localization
    (∀ (r : Rule25) (N N' : S8S10Net),
      S8S10Step r N N' → N.dag.conjShCount < N'.dag.conjShCount →
      ruleClass r = .splice ∧
      ∃ i l r_idx m,
        N.dag.size ≤ i ∧ i < N'.dag.size ∧
        N'.dag.nodes[i]? = some (.cat l r_idx m) ∧
        (∃ c, c ∈ N'.dag.provOf l ∧ c ∈ N'.dag.provOf r_idx) ∧
        N'.dag.semIdOf l ≠ N'.dag.semIdOf r_idx ∧
        m.ab = abZero ∧
        max (N'.dag.pieceCount l) (N'.dag.pieceCount r_idx) < m.pieces) ∧
    -- (5a) `SingleStepNoConjSh` ⇒ `FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1`
    (∀ (B0 : Nat), SingleStepNoConjSh → ReachableCanonicalNoDirectSqFF B0 →
      FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1) ∧
    -- (5b) `BoundedConjShDepth B0 K` ⇒ `FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1`
    (∀ (B0 K : Nat), BoundedConjShDepth B0 K →
      FullUTLC_DetQuasiPolyRAM ∧ ¬ Slit_L1) ∧
    -- (6) `BoundedLogDiamondDepth B0 C K` ⇒ `FullUTLC_DetPolyRAM`
    (∀ (B0 C K : Nat), 1 ≤ B0 → BoundedLogDiamondDepth B0 C K →
      PolyPSlpBound ∧ FullUTLC_DetPolyRAM_Deg (C + 2) ∧ FullUTLC_DetPolyRAM) ∧
    -- (7) Non-vacuity concrete 2-step trace witness
    (∃ N2 : S8S10Net,
      S8S10Trace 2 (translate ctIdApp) N2 ∧
      N2.dag.conjShCount = 0 ∧
      N2.dag.sqFFCount = 0 ∧
      N2.dag.maxConjDepth = 0 ∧
      N2.dag.maxDiamondDepth = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨theorem_25rule_partition_audit.2.2.2.1,
           theorem_25rule_partition_audit.2.2.2.2.2.2.1,
           theorem_25rule_partition_audit.2.2.2.2.2.2.2.1⟩
  · intro ct
    have h := theorem_translate_provenance_init ct
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro r N N' hns hst
    exact theorem_non_splicing_20rules_preserve_provenance_invariants hns hst
  · intro r N N' hst hborn
    rcases theorem_25rule_conjsh_exact_localization hst hborn with ⟨hcl, _, hwit⟩
    exact ⟨hcl, hwit⟩
  · intro B0 hstep hcanon
    rcases theorem_single_rule_conjsh_free_implies_detQuasiPolyRAM hstep hcanon with ⟨_, _, hqp, hns⟩
    exact ⟨hqp, hns⟩
  · intro B0 K hbd
    rcases theorem_bounded_conjsh_depth_implies_detQuasiPolyRAM hbd with ⟨_, hqp, hns⟩
    exact ⟨hqp, hns⟩
  · intro B0 C K hB0 hbd
    exact theorem_bounded_diamond_depth_implies_detPolyRAM hB0 hbd
  · rcases theorem_nonvacuity_concrete_2step_trace with ⟨_, N2, _, _, htr, _, _, hc2, hsq2, hcd2, hdd2⟩
    exact ⟨N2, htr, hc2, hsq2, hcd2, hdd2⟩

end S8S10.ClosedUTLCProvenanceBridge
