/-!
# Sprint 67 — Track 67C2 (`s8s10-cdd101`):
# AMORTIZED TOTAL-MISS `M_total = ∑_g M_g` CUBIC-TO-QUADRATIC / PURE DEGREE `D = 3`
# ONLINE COLE–VISHKIN `OpNet` PROVER

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive (every declaration depends strictly on `{propext, Quot.sound}` only,
  with concrete empty-foundation witnesses depending on ZERO foundations!)
- ZERO retired seams

## Core Amortization Lever (`66C` `O(N^3 · polylog N) / D = 4` -> `67C2` `O(N^2 · polylog N) / D = 3`):
In Track `66C`, the worst-case bound replaced `M_total := ∑_g M_g` with `S · W_max`
(assuming every gate in the DAG suffers the peak width `W_max`), paying
`O((n + u) · W_max · log W_max · H_max · log^2 N · log log N) -> O(N^3 · polylog N) / D = 4`.

Track `67C2` retains the EXACT total-miss sum `M_total := sumGateMisses caches` alongside
`66C`'s `H^1` zero-allocation `TopDownLCP` and `O(log(W_max + 2))` Okasaki Red-Black
`GateIntervalTree`:
  1. **Exact Call-Count Amortization & `M_total` RAM Bound (`theorem_amortized_total_miss_ram_bound`)**:
     `totalCalls ≤ Q + 3 · M_total` (EXACT!) and
     `T_RAM ≤ on0.ramCost + C · (n + u + M_total + 1) · (H_max + 1) · natLog2 (W_cap + 2) · log^2 N · log log N`,
     with `W_cap` appearing ONLY logarithmically (inside `natLog2 (W_cap + 2)` and `amortCVBits`)!
  2. **Unconditional `N_M := n + u + M_total + 1` Collapse (`theorem_uncond_Mtotal_quadratic_polylog_deg3`)**:
     Eliminates `H_max` unconditionally AND uses `W_max ≤ M_total` to prove
     `O(N_M^2 · log^3 N_M · log log N_M)`, `O(N_M^2 · log^4 N_M)`, and PURE DEGREE `D = 3` (`O(N_M^3)`)!
  3. **Corollary A (`theorem_corollaryA_linear_Mtotal_quadratic_polylog_and_deg3` & `theorem_corollaryA_avg_miss_const_deg3`)**:
     Whenever `M_total ≤ c · (n + u + 1)` (or equivalently `W_avg := M_total / (S + 1) ≤ c_avg`),
     EVEN WITHOUT `H_max = O(log N)` AND EVEN IF hot gates spike to `W_max = Θ(u)`:
     `O((n + u)^2 · log^3(n + u) · log log(n + u))`, `O((n + u)^2 · log^4(n + u))`,
     AND **PURE DEGREE `D = 3` (`O((n + u)^3)`)** — a `25×` collapse from `63C`'s `D = 75`
     (`75 -> 7 -> 5 -> 4 -> 3`)!
  4. **Corollary B (`theorem_corollaryB_conjA_under_polylog_Mtotal_and_poly_Wmax`)**:
     Because `W_cap` ONLY enters inside `natLog2 (W_cap + 2)`, amortized
     `M_total = O((n + u) · log^p(n + u))` AND `H_max = O(log^q(n + u))` ALREADY yield
     **Conjecture A near-linear time `O((n + u) · log^{p + q + 3}(n + u) · log log(n + u))`**,
     EVEN IF `W_cap` IS POLYNOMIAL (`W_cap ≤ cW · (n + u + 1)^k`, e.g. `W_cap = (n + u + 1)^5`)!
  5. **Strict Domination Over `66C` + Unbounded Spike Separation (`theorem_strict_domination_over_66C`)**!
  6. **Empty-Foundation Executable Witnesses + Grand Constructive Master Capstone**!
-/

namespace S8S10.AmortizedTotalMissOnlineOpNet

/-! ============================================================================
    SECTION 1: Constructive Arithmetic, `natLog2`, `cvRounds`, & Sharp
               Polylog-to-Linear Domination Lemmas
    ============================================================================ -/

/-- Self-contained strong induction on `Nat` (100% constructive, `Init`-only). -/
theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ r ih =>
      intro m hm
      by_cases hlt : m < r
      · exact ih m hlt
      · have heq : m = r := by omega
        subst heq
        exact step m ih
  exact hall (n + 1) n (Nat.lt_succ_self n)

theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

theorem nat_pow_mono_exp {a k1 k2 : Nat} (ha : 1 ≤ a) (h : k1 ≤ k2) : a ^ k1 ≤ a ^ k2 :=
  Nat.pow_le_pow_right ha h

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

/-- Fuel-indexed constructive base-2 floor logarithm `natLog2`. -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat :=
  natLog2Aux n n

private theorem natLog2Aux_pow_bound : ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero => intro n hn; simp [natLog2Aux]; omega
  | succ f ih =>
    intro n hn
    unfold natLog2Aux
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]; simp; omega
    · rw [if_neg h1]
      have hsub := ih (n / 2) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 ^ (natLog2Aux f (n / 2) + 1) * 2 := by
        rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]
      rw [hpow]; omega

theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) :=
  natLog2Aux_pow_bound n n (Nat.le_refl n)

private theorem natLog2Aux_pow_lower : ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n → 2 ^ (natLog2Aux fuel n) ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro n hn h1; omega
  | succ f ih =>
    intro n hn h1
    unfold natLog2Aux
    by_cases hle1 : n ≤ 1
    · rw [if_pos hle1]; simp; omega
    · rw [if_neg hle1]
      have hsub := ih (n / 2) (by omega) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2)) = 2 ^ (natLog2Aux f (n / 2)) * 2 := by
        rw [Nat.add_comm, Nat.pow_succ]
      rw [hpow]; omega

theorem natLog2_pow_lower {n : Nat} (h1 : 1 ≤ n) : 2 ^ (natLog2 n) ≤ n :=
  natLog2Aux_pow_lower n n (Nat.le_refl n) h1

private theorem natLog2Aux_mono : ∀ (fuel1 fuel2 a b : Nat), a ≤ fuel1 → b ≤ fuel2 → a ≤ b →
    natLog2Aux fuel1 a ≤ natLog2Aux fuel2 b := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ a _ ha _ _; simp [natLog2Aux]
  | succ f1 ih =>
    intro fuel2 a b ha hb hab
    cases fuel2 with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp [natLog2Aux]
    | succ f2 =>
      unfold natLog2Aux
      by_cases ha1 : a ≤ 1
      · rw [if_pos ha1]; exact Nat.zero_le _
      · have hb1 : ¬ (b ≤ 1) := by omega
        rw [if_neg ha1, if_neg hb1]
        have hsub := ih f2 (a / 2) (b / 2) (by omega) (by omega) (by omega)
        omega

theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b :=
  natLog2Aux_mono a b a b (Nat.le_refl a) (Nat.le_refl b) h

private theorem natLog2Aux_eq_of_ge : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 →
    natLog2Aux f1 n = natLog2Aux f2 n := by
  intro f1 f2 n h1 h2
  exact Nat.le_antisymm (natLog2Aux_mono f1 f2 n n h1 h2 (Nat.le_refl n))
    (natLog2Aux_mono f2 f1 n n h2 h1 (Nat.le_refl n))

theorem natLog2_eq_succ_div2 {n : Nat} (h : 2 ≤ n) : natLog2 n = 1 + natLog2 (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    conv => lhs; unfold natLog2; unfold natLog2Aux
    have hgt : ¬ (m + 1 ≤ 1) := by omega
    rw [if_neg hgt]
    congr 1
    unfold natLog2
    exact natLog2Aux_eq_of_ge m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)

theorem natLog2_le_self (n : Nat) : natLog2 n ≤ n := by
  induction n using nat_strong_ind with
  | step k ih =>
    by_cases hk : k ≤ 1
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [natLog2_eq_succ_div2 (by omega)]
      have hsub := ih (k / 2) (by omega)
      omega

theorem natLog2_ge_one_of_two_le {n : Nat} (h : 2 ≤ n) : 1 ≤ natLog2 n :=
  Nat.le_trans (by decide : 1 ≤ natLog2 2) (natLog2_mono h)

theorem natLog2_two_mul_le (n : Nat) : natLog2 (2 * n) ≤ natLog2 n + 1 := by
  by_cases hn : n = 0
  · subst hn; decide
  · rw [natLog2_eq_succ_div2 (by omega)]
    have hdiv : (2 * n) / 2 = n := by omega
    rw [hdiv]; omega

theorem natLog2_pow2 (k : Nat) : natLog2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      have hp := pow2_pos m
      rw [Nat.pow_succ]; omega
    rw [natLog2_eq_succ_div2 h2]
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]; omega

theorem natLog2_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) : natLog2 n ≤ k := by
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le k
  · have hlow := natLog2_pow_lower (by omega : 1 ≤ n)
    have hlt : 2 ^ natLog2 n < 2 ^ k := Nat.lt_of_le_of_lt hlow h
    by_cases hle : natLog2 n ≤ k
    · exact hle
    · have hge : k ≤ natLog2 n := by omega
      have hpow := nat_pow_mono_exp (a := 2) (by decide) hge
      omega

theorem natLog2_mul_le (a b : Nat) : natLog2 (a * b) ≤ natLog2 a + natLog2 b + 1 := by
  have ha := natLog2_pow_bound a
  have hb := natLog2_pow_bound b
  have hmul : a * b < 2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) := by
    have h1 : a * b ≤ (2 ^ (natLog2 a + 1) - 1) * (2 ^ (natLog2 b + 1) - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hp1 := pow2_pos (natLog2 a + 1)
    have hp2 := pow2_pos (natLog2 b + 1)
    have hstrict : (2 ^ (natLog2 a + 1) - 1) * (2 ^ (natLog2 b + 1) - 1) <
                   2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) := by
      have hle1 : (2 ^ (natLog2 a + 1) - 1) * (2 ^ (natLog2 b + 1) - 1) ≤
                  (2 ^ (natLog2 a + 1) - 1) * 2 ^ (natLog2 b + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hlt2 : (2 ^ (natLog2 a + 1) - 1) * 2 ^ (natLog2 b + 1) <
                  2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hp2
      exact Nat.lt_of_le_of_lt hle1 hlt2
    exact Nat.lt_of_le_of_lt h1 hstrict
  rw [← Nat.pow_add] at hmul
  have hpow : natLog2 (a * b) < (natLog2 a + 1) + (natLog2 b + 1) := by
    by_cases h0 : a * b = 0
    · rw [h0]; change 0 < _; omega
    · have hlow := natLog2_pow_lower (by omega : 1 ≤ a * b)
      by_cases hlt : natLog2 (a * b) < (natLog2 a + 1) + (natLog2 b + 1)
      · exact hlt
      · have hge := nat_pow_mono_exp (a := 2) (by decide) (show (natLog2 a + 1) + (natLog2 b + 1) ≤ natLog2 (a * b) by omega)
        omega
  omega

theorem natLog2_pow_le (a k : Nat) : natLog2 (a ^ k) ≤ k * (natLog2 a + 1) := by
  induction k with
  | zero => simp [Nat.pow_zero]; decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have hm := natLog2_mul_le (a ^ m) a
    have hsp : (m + 1) * (natLog2 a + 1) = m * (natLog2 a + 1) + (natLog2 a + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem natLog2_succ_add_one_le_two_mul_add_two (W : Nat) :
    natLog2 (W + 1) + 1 ≤ 2 * natLog2 (W + 2) := by
  have h1 : natLog2 (W + 1) ≤ natLog2 (W + 2) := natLog2_mono (by omega)
  have h2 : 1 ≤ natLog2 (W + 2) := natLog2_ge_one_of_two_le (by omega)
  omega

/-- Key Corollary B logarithm collapse: ANY polynomial bound `W ≤ cW * N ^ k` (`1 ≤ N`)
    has `natLog2 (W + 2) ≤ (natLog2 (cW + 2) + k + 1) * (natLog2 N + 1)`! -/
theorem natLog2_poly_bound {W cW N k : Nat} (hN : 1 ≤ N) (hW : W ≤ cW * N ^ k) :
    natLog2 (W + 2) ≤ (natLog2 (cW + 2) + k + 1) * (natLog2 N + 1) := by
  have hNk : 1 ≤ N ^ k := Nat.pow_pos hN
  have hW2 : W + 2 ≤ (cW + 2) * N ^ k := by
    rw [Nat.add_mul]; omega
  have h1 := Nat.le_trans (natLog2_mono hW2) (natLog2_mul_le (cW + 2) (N ^ k))
  have h2 := natLog2_pow_le N k
  have hL1 : 1 ≤ natLog2 N + 1 := by omega
  have h3 : natLog2 (cW + 2) * 1 ≤ natLog2 (cW + 2) * (natLog2 N + 1) := Nat.mul_le_mul_left _ hL1
  rw [Nat.mul_one] at h3
  have hsp : (natLog2 (cW + 2) + k + 1) * (natLog2 N + 1) =
             natLog2 (cW + 2) * (natLog2 N + 1) + k * (natLog2 N + 1) + (natLog2 N + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Cole–Vishkin iterated bitwidth contraction (`B -> ⌊log₂ B⌋ + 2`) and round counter `cvRounds B`. -/
def cvStep (B : Nat) : Nat := natLog2 B + 2

def cvRoundsAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, B => if B ≤ 4 then 0 else 1 + cvRoundsAux fuel (cvStep B)

def cvRounds (B : Nat) : Nat := cvRoundsAux B B

private theorem cvStep_lt {B : Nat} (h : 5 ≤ B) : cvStep B < B := by
  unfold cvStep
  by_cases h8 : B < 8
  · have : B = 5 ∨ B = 6 ∨ B = 7 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have hdiv := natLog2_eq_succ_div2 (by omega : 2 ≤ B)
    have hself := natLog2_le_self (B / 2)
    omega

private theorem cvRoundsAux_le_sub : ∀ (fuel B : Nat), cvRoundsAux fuel B ≤ B := by
  intro fuel
  induction fuel with
  | zero => intro B; exact Nat.zero_le B
  | succ f ih =>
    intro B
    unfold cvRoundsAux
    by_cases h4 : B ≤ 4
    · rw [if_pos h4]; exact Nat.zero_le B
    · rw [if_neg h4]
      have hlt := cvStep_lt (by omega : 5 ≤ B)
      have hsub := ih (cvStep B)
      omega

theorem cvRounds_le_succ (B : Nat) : cvRounds B ≤ B + 1 :=
  Nat.le_trans (cvRoundsAux_le_sub B B) (Nat.le_succ B)

private theorem cvRoundsAux_le_log2_add4 : ∀ (fuel B : Nat), cvRoundsAux fuel B ≤ natLog2 B + 4 := by
  intro fuel
  induction fuel with
  | zero => intro B; exact Nat.zero_le _
  | succ f _ih =>
    intro B
    unfold cvRoundsAux
    by_cases h4 : B ≤ 4
    · rw [if_pos h4]; exact Nat.zero_le _
    · rw [if_neg h4]
      have hsub := cvRoundsAux_le_sub f (cvStep B)
      have hcs : cvStep B = natLog2 B + 2 := rfl
      omega

theorem cvRounds_le_log2_add4 (B : Nat) : cvRounds B ≤ natLog2 B + 4 :=
  cvRoundsAux_le_log2_add4 B B

theorem cvRounds_succ_le_mul_loglog (B c L : Nat) (_hL : 1 ≤ L) (hB : B + 1 ≤ c * L) :
    cvRounds B + 1 ≤ (natLog2 c + 6) * (natLog2 L + 1) := by
  have h1 := cvRounds_le_log2_add4 B
  have h2 : natLog2 B ≤ natLog2 (c * L) := natLog2_mono (by omega)
  have h3 := natLog2_mul_le c L
  have h4 : natLog2 c * 1 ≤ natLog2 c * (natLog2 L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hsp : (natLog2 c + 6) * (natLog2 L + 1) = natLog2 c * (natLog2 L + 1) + 6 * (natLog2 L + 1) :=
    Nat.add_mul _ _ _
  have hsp2 : 6 * (natLog2 L + 1) = 5 * (natLog2 L + 1) + (natLog2 L + 1) := by
    rw [show (6 : Nat) = 5 + 1 by decide, Nat.add_mul, Nat.one_mul]
  omega

/-- Sharp elementary domination `(k + 1) ^ 4 ≤ 41 * 2 ^ k` (tight at `k = 5`: `1296 ≤ 1312`!). -/
theorem pow4_succ_le_41_mul_pow2 (k : Nat) : (k + 1) ^ 4 ≤ 41 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    by_cases hm : m < 5
    · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hge5 : 5 ≤ m := by omega
      have hpow4 : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
        have hsq2 : (m + 2) ^ 2 = m * m + 4 * m + 4 := by
          rw [Nat.pow_succ, Nat.pow_one]; simp only [Nat.add_mul, Nat.mul_add]; omega
        have hsq1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
          rw [Nat.pow_succ, Nat.pow_one]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have h4a : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by
          rw [show (4 : Nat) = 2 + 2 by decide, Nat.pow_add]
        have h4b : (m + 1) ^ 4 = (m + 1) ^ 2 * (m + 1) ^ 2 := by
          rw [show (4 : Nat) = 2 + 2 by decide, Nat.pow_add]
        let q := m * m
        have h1 : (m + 2) ^ 4 = q * q + 8 * (m * q) + 24 * q + 32 * m + 16 := by
          rw [h4a, hsq2]
          simp only [Nat.add_mul, Nat.mul_add]
          have a1 : m * m * (4 * m) = 4 * (m * q) := by dsimp only [q]; ac_rfl
          have a2 : 4 * m * (m * m) = 4 * (m * q) := by dsimp only [q]; ac_rfl
          have a3 : 4 * m * (4 * m) = 16 * q := by dsimp only [q]; ac_rfl
          have a4 : m * m * 4 = 4 * q := by dsimp only [q]; ac_rfl
          have a5 : 4 * (m * m) = 4 * q := by dsimp only [q]
          rw [a1, a2, a3, a4, a5]; dsimp only [q]; omega
        have h2 : 2 * (m + 1) ^ 4 = 2 * (q * q) + 8 * (m * q) + 12 * q + 8 * m + 2 := by
          rw [h4b, hsq1]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          have a1 : m * m * (2 * m) = 2 * (m * q) := by dsimp only [q]; ac_rfl
          have a2 : 2 * m * (m * m) = 2 * (m * q) := by dsimp only [q]; ac_rfl
          have a3 : 2 * m * (2 * m) = 4 * q := by dsimp only [q]; ac_rfl
          rw [a1, a2, a3]; dsimp only [q]; omega
        have hq_ge : 5 * m ≤ q := Nat.mul_le_mul_right m hge5
        have hq25 : 25 ≤ q := Nat.le_trans (by omega : 25 ≤ 5 * m) hq_ge
        have hqq : 25 * q ≤ q * q := Nat.mul_le_mul_right q hq25
        omega
      have hstep : 2 * (41 * 2 ^ m) = 41 * 2 ^ (m + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have hm2 := Nat.mul_le_mul_left 2 ih
      change (m + 2) ^ 4 ≤ 41 * 2 ^ (m + 1)
      omega

/-- Exact polylog-to-linear domination `(natLog2 N + 1) ^ 4 ≤ 41 * N` for all `1 ≤ N`! -/
theorem natLog2_succ_pow4_le_41_mul {N : Nat} (hN : 1 ≤ N) :
    (natLog2 N + 1) ^ 4 ≤ 41 * N :=
  Nat.le_trans (pow4_succ_le_41_mul_pow2 (natLog2 N)) (Nat.mul_le_mul_left 41 (natLog2_pow_lower hN))

/-! ============================================================================
    SECTION 2: Concrete Zero-Allocation `TopDownLCP` Stack Machine & Exact
               `66C` `H^1` `DetLCStore` / `onlineOneCallWork` Cost Model
    ============================================================================ -/

/-- Concrete `DetLCStore` node matching `66C`'s 3-constructor locally-consistent rope arena. -/
inductive DetLCNode where
  | sym (a : Nat) : DetLCNode
  | run (child : Nat) (cnt : Nat) (lvl : Nat) (len : Nat) : DetLCNode
  | blk (children : List Nat) (lvl : Nat) (len : Nat) : DetLCNode
  deriving DecidableEq, Repr

abbrev DetLCStore := List DetLCNode

def DetLCStore.empty : DetLCStore := []

def nodeLen (st : DetLCStore) (u : Nat) : Nat :=
  match st.getD u (.sym 0) with
  | .sym _ => 1
  | .run _ _ _ len => len
  | .blk _ _ len => len

def nodeLevel (st : DetLCStore) (u : Nat) : Nat :=
  match st.getD u (.sym 0) with
  | .sym _ => 0
  | .run _ _ lvl _ => lvl
  | .blk _ lvl _ => lvl

def StoreExtends (s1 s2 : DetLCStore) : Prop :=
  ∃ ext, s2 = s1 ++ ext

theorem storeExtends_refl (s : DetLCStore) : StoreExtends s s :=
  ⟨[], by simp⟩

theorem storeExtends_trans {s1 s2 s3 : DetLCStore} (h1 : StoreExtends s1 s2) (h2 : StoreExtends s2 s3) :
    StoreExtends s1 s3 := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

theorem storeExtends_length_le {s1 s2 : DetLCStore} (h : StoreExtends s1 s2) :
    s1.length ≤ s2.length := by
  rcases h with ⟨ext, rfl⟩
  simp

/-- Exact recursive flattening of a node id (fuel-indexed, 100% total). -/
def flattenNodeFuel : Nat → DetLCStore → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, st, u =>
    match st.getD u (.sym 0) with
    | .sym a => [a]
    | .run c cnt _ _ => (List.replicate cnt (flattenNodeFuel fuel st c)).flatten
    | .blk cs _ _ => (cs.map (flattenNodeFuel fuel st)).flatten

def flattenNode (st : DetLCStore) (u : Nat) : List Nat :=
  flattenNodeFuel (nodeLevel st u + 1) st u

/-- Exact longest common prefix of two symbol lists. -/
def listLCPNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => if a == b then 1 + listLCPNat xs ys else 0

/-- Pure read-only top-down expansion helper (`expandTop` / `expandTopWork`) from Track `66C`:
    expands a single `(node_id, multiplicity)` stack entry with ZERO `DetLCStore` mutations! -/
def expandTop (st : DetLCStore) (u c : Nat) (rest : List (Nat × Nat)) : List (Nat × Nat) :=
  let tail := if c ≤ 1 then rest else (u, c - 1) :: rest
  match st.getD u (.sym 0) with
  | .sym _ => tail
  | .run child cnt _ _ => (child, cnt) :: tail
  | .blk cs _ _ => cs.map (fun child => (child, 1)) ++ tail

def expandTopWork (st : DetLCStore) (u : Nat) : Nat :=
  match st.getD u (.sym 0) with
  | .sym _ => 1
  | .run _ _ _ _ => 2
  | .blk cs _ _ => cs.length + 2

/-- Pure read-only synchronized stack machine `lcpTopDownFuel` (ZERO store allocations!). -/
def lcpTopDownFuel : Nat → DetLCStore → List (Nat × Nat) → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | 0, _, _, _, acc, w => (acc, w + 1)
  | fuel + 1, st, s1, s2, acc, w =>
    match s1, s2 with
    | (u, c1) :: r1, (v, c2) :: r2 =>
      if u == v then
        let m := min c1 c2
        let s1' := if c1 ≤ m then r1 else (u, c1 - m) :: r1
        let s2' := if c2 ≤ m then r2 else (v, c2 - m) :: r2
        lcpTopDownFuel fuel st s1' s2' (acc + m * nodeLen st u) (w + 2)
      else
        let lu := nodeLevel st u
        let lv := nodeLevel st v
        if lu == 0 && lv == 0 then
          (acc, w + 1)
        else if lv < lu then
          lcpTopDownFuel fuel st (expandTop st u c1 r1) ((v, c2) :: r2) acc (w + expandTopWork st u)
        else if lu < lv then
          lcpTopDownFuel fuel st ((u, c1) :: r1) (expandTop st v c2 r2) acc (w + expandTopWork st v)
        else
          lcpTopDownFuel fuel st (expandTop st u c1 r1) (expandTop st v c2 r2) acc
            (w + expandTopWork st u + expandTopWork st v)
    | _, _ => (acc, w + 1)

/-- Zero-allocation top-down LCP (`detLCLCPTopDown`): returns `(lcpLen, ramWork)` without
    touching `DetLCStore` (`lcpNodeBudget = 0`)! -/
def detLCLCPTopDown (B H : Nat) (st : DetLCStore) (u v : Nat) : Nat × Nat :=
  if u == v then (nodeLen st u, 1)
  else
    let fuel := 100 * (H + 1) * (cvRounds B + 18) + 4
    lcpTopDownFuel fuel st [(u, 1)] [(v, 1)] 0 0

/-- Exact `66C` `H^1` node & RAM work cost budgets (zero LCP store mutations, `O(log St)` RB interning). -/
def internCost (St : Nat) : Nat := 2 * natLog2 (St + 1) + 4

theorem internCost_mono {St1 St2 : Nat} (h : St1 ≤ St2) : internCost St1 ≤ internCost St2 := by
  unfold internCost
  have := natLog2_mono (show St1 + 1 ≤ St2 + 1 by omega)
  omega

theorem internCost_le_of_le_pow2 {B St : Nat} (hSt : St ≤ 2 ^ B) : internCost St ≤ 2 * B + 6 := by
  unfold internCost
  have hp := pow2_pos B
  have hle : St + 1 ≤ 2 ^ (B + 1) := by rw [Nat.pow_succ]; omega
  have h1 : natLog2 (St + 1) ≤ B + 1 := by
    rw [← natLog2_pow2 (B + 1)]
    exact natLog2_mono hle
  omega

def lcpNodeBudget (_B _H : Nat) : Nat := 0

def lcpWorkBudget (B H _S : Nat) : Nat :=
  25000 * (H + 1) * (cvRounds B + 1) + 1

theorem lcpWorkBudget_mono {B H St1 St2 : Nat} (_h : St1 ≤ St2) :
    lcpWorkBudget B H St1 ≤ lcpWorkBudget B H St2 :=
  Nat.le_refl _

theorem lcpWorkBudget_height_bound (B H St : Nat) :
    lcpWorkBudget B H St ≤ 25001 * (H + 1) * (cvRounds B + 1) := by
  unfold lcpWorkBudget
  have hpos : 1 ≤ (H + 1) * (cvRounds B + 1) := Nat.mul_pos (by omega) (by omega)
  have hsp : 25001 * (H + 1) * (cvRounds B + 1) =
             25000 * (H + 1) * (cvRounds B + 1) + 1 * ((H + 1) * (cvRounds B + 1)) := by
    rw [Nat.mul_assoc 25001, Nat.mul_assoc 25000, ← Nat.add_mul]
  rw [Nat.one_mul] at hsp
  omega

def stepNodeBudget (B : Nat) : Nat := 70 * (cvRounds B + 1) + 28
def opNodeBudget (B H : Nat) : Nat := (2 * H + 3) * stepNodeBudget B

def stepWorkBudget (B St : Nat) : Nat :=
  14000000 * (cvRounds B + 1) * (internCost St + 1) + 100

def opWorkBudget (B H St : Nat) : Nat :=
  (2 * H + 3) * stepWorkBudget B St + 100

theorem opWorkBudget_mono {B H St1 St2 : Nat} (h : St1 ≤ St2) :
    opWorkBudget B H St1 ≤ opWorkBudget B H St2 := by
  unfold opWorkBudget stepWorkBudget
  have hi := internCost_mono h
  have hm := Nat.mul_le_mul_left (14000000 * (cvRounds B + 1)) (show internCost St1 + 1 ≤ internCost St2 + 1 by omega)
  have hm2 := Nat.mul_le_mul_left (2 * H + 3) (show 14000000 * (cvRounds B + 1) * (internCost St1 + 1) + 100 ≤
    14000000 * (cvRounds B + 1) * (internCost St2 + 1) + 100 by omega)
  omega

theorem opWorkBudget_height_bound (B H St : Nat) (hSt : St ≤ 2 ^ B) :
    opWorkBudget B H St ≤ 440000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
  unfold opWorkBudget stepWorkBudget
  have hi := internCost_le_of_le_pow2 hSt
  have hi7 : internCost St + 1 ≤ 7 * (B + 1) := by omega
  have hS : 14000000 * (cvRounds B + 1) * (internCost St + 1) + 100 ≤
            98000100 * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left (14000000 * (cvRounds B + 1)) hi7
    have hc : (14000000 * 7 : Nat) = 98000000 := by decide
    have heq : 14000000 * (cvRounds B + 1) * (7 * (B + 1)) = 98000000 * (cvRounds B + 1) * (B + 1) := by
      rw [← hc]; ac_rfl
    rw [heq] at hm
    have hpos : 1 ≤ (cvRounds B + 1) * (B + 1) := Nat.mul_pos (by omega) (by omega)
    have hc2 : (98000100 : Nat) = 98000000 + 100 := by decide
    have hsp : 98000100 * (cvRounds B + 1) * (B + 1) =
               98000000 * (cvRounds B + 1) * (B + 1) + 100 * ((cvRounds B + 1) * (B + 1)) := by
      rw [Nat.mul_assoc 98000100, Nat.mul_assoc 98000000, hc2, Nat.add_mul]
    omega
  have h2H : 2 * H + 3 ≤ 3 * (H + 1) := by omega
  have hm2 := Nat.mul_le_mul h2H hS
  have hc3 : (3 * 98000100 : Nat) = 294000300 := by decide
  have heq2 : 3 * (H + 1) * (98000100 * (cvRounds B + 1) * (B + 1)) =
              294000300 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    rw [← hc3]; ac_rfl
  rw [heq2] at hm2
  have hpos2 : 1 ≤ (H + 1) * (cvRounds B + 1) * (B + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hc4 : (440000000 : Nat) = 294000300 + 145999700 := by decide
  have hsp2 : 440000000 * (H + 1) * (cvRounds B + 1) * (B + 1) =
              294000300 * (H + 1) * (cvRounds B + 1) * (B + 1) +
              145999700 * ((H + 1) * (cvRounds B + 1) * (B + 1)) := by
    have hL : ∀ k, k * (H + 1) * (cvRounds B + 1) * (B + 1) = k * ((H + 1) * (cvRounds B + 1) * (B + 1)) :=
      fun k => by ac_rfl
    rw [hL 440000000, hL 294000300, hc4, Nat.add_mul]
  omega

def gateNodeBudget (B H : Nat) : Nat :=
  12 * opNodeBudget B H + 2 * lcpNodeBudget B H + 8

def gateWorkBudget (B H St : Nat) : Nat :=
  12 * opWorkBudget B H St + 2 * lcpWorkBudget B H St + 2 * internCost St + 100

theorem gateWorkBudget_mono {B H St1 St2 : Nat} (h : St1 ≤ St2) :
    gateWorkBudget B H St1 ≤ gateWorkBudget B H St2 := by
  unfold gateWorkBudget
  have h1 := opWorkBudget_mono (B := B) (H := H) h
  have h2 := lcpWorkBudget_mono (B := B) (H := H) h
  have h3 := internCost_mono h
  omega

theorem gateWorkBudget_height_bound (B H St : Nat) (hSt : St ≤ 2 ^ B) :
    gateWorkBudget B H St ≤ 5300000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
  unfold gateWorkBudget
  have hop := opWorkBudget_height_bound B H St hSt
  have hlcp := lcpWorkBudget_height_bound B H St
  have hic := internCost_le_of_le_pow2 hSt
  have hpos : 1 ≤ (H + 1) * (cvRounds B + 1) * (B + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlcpB : lcpWorkBudget B H St ≤ 25001 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left (25001 * (H + 1) * (cvRounds B + 1)) (by omega : 1 ≤ B + 1)
    rw [Nat.mul_one] at hm
    exact Nat.le_trans hlcp hm
  have hicB : internCost St ≤ 6 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    have h1 : 1 ≤ (H + 1) * (cvRounds B + 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : B + 1 ≤ (H + 1) * (cvRounds B + 1) * (B + 1) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (B + 1) h1
    have h3 : 6 * (H + 1) * (cvRounds B + 1) * (B + 1) = 6 * ((H + 1) * (cvRounds B + 1) * (B + 1)) := by ac_rfl
    omega
  have h12 : 12 * opWorkBudget B H St ≤ 5280000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left 12 hop
    have hc : (12 * 440000000 : Nat) = 5280000000 := by decide
    have heq : 12 * (440000000 * (H + 1) * (cvRounds B + 1) * (B + 1)) =
               5280000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by rw [← hc]; ac_rfl
    rwa [heq] at hm
  have h2l : 2 * lcpWorkBudget B H St ≤ 50002 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left 2 hlcpB
    have hc : (2 * 25001 : Nat) = 50002 := by decide
    have heq : 2 * (25001 * (H + 1) * (cvRounds B + 1) * (B + 1)) =
               50002 * (H + 1) * (cvRounds B + 1) * (B + 1) := by rw [← hc]; ac_rfl
    rwa [heq] at hm
  have h2i : 2 * internCost St ≤ 12 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left 2 hicB
    have hc : (2 * 6 : Nat) = 12 := by decide
    have heq : 2 * (6 * (H + 1) * (cvRounds B + 1) * (B + 1)) =
               12 * (H + 1) * (cvRounds B + 1) * (B + 1) := by rw [← hc]; ac_rfl
    rwa [heq] at hm
  have hsp : 5300000000 * (H + 1) * (cvRounds B + 1) * (B + 1) =
             5280000000 * (H + 1) * (cvRounds B + 1) * (B + 1) +
             50002 * (H + 1) * (cvRounds B + 1) * (B + 1) +
             12 * (H + 1) * (cvRounds B + 1) * (B + 1) +
             19949986 * ((H + 1) * (cvRounds B + 1) * (B + 1)) := by
    have hc : (5300000000 : Nat) = 5280000000 + 50002 + 12 + 19949986 := by decide
    have hL : ∀ k, k * (H + 1) * (cvRounds B + 1) * (B + 1) = k * ((H + 1) * (cvRounds B + 1) * (B + 1)) :=
      fun k => by ac_rfl
    rw [hL 5300000000, hL 5280000000, hL 50002, hL 12, hc]
    repeat rw [Nat.add_mul]
  omega

/-- Per-call node & RAM work envelopes for `evalOnlineFusedFSLP` matching Track `66C` (`O(log(W + 2) · H · r · B^2)`). -/
def onlineOneCallNodes (B H W : Nat) : Nat :=
  let lw := natLog2 (W + 1) + 1
  (6 * lw + 8) * lcpNodeBudget B (H + 2) + (4 * lw + 2 * B + 40) * opNodeBudget B (H + 2) + 24

def onlineOneCallWork (B H W St : Nat) : Nat :=
  let lw := natLog2 (W + 1) + 1
  (6 * lw + 8) * lcpWorkBudget B (H + 2) St + (4 * lw + 2 * B + 44) * opWorkBudget B (H + 2) St +
    12 * internCost St + 160 * lw * (H + 2) + 64 * lw + B + 200

theorem onlineOneCallWork_mono {B H W St1 St2 : Nat} (h : St1 ≤ St2) :
    onlineOneCallWork B H W St1 ≤ onlineOneCallWork B H W St2 := by
  unfold onlineOneCallWork; dsimp only
  have a := lcpWorkBudget_mono (B := B) (H := H + 2) h
  have b := opWorkBudget_mono (B := B) (H := H + 2) h
  have c := Nat.mul_le_mul_left (6 * (natLog2 (W + 1) + 1) + 8) a
  have d := Nat.mul_le_mul_left (4 * (natLog2 (W + 1) + 1) + 2 * B + 44) b
  have e := internCost_mono h
  omega

theorem onlineOneCallNodes_mono_W {B H W1 W2 : Nat} (h : W1 ≤ W2) :
    onlineOneCallNodes B H W1 ≤ onlineOneCallNodes B H W2 := by
  unfold onlineOneCallNodes; dsimp only
  have hlw : natLog2 (W1 + 1) + 1 ≤ natLog2 (W2 + 1) + 1 :=
    Nat.add_le_add_right (natLog2_mono (by omega)) 1
  have h1 := Nat.mul_le_mul_right (lcpNodeBudget B (H + 2)) (show 6 * (natLog2 (W1 + 1) + 1) + 8 ≤ 6 * (natLog2 (W2 + 1) + 1) + 8 by omega)
  have h2 := Nat.mul_le_mul_right (opNodeBudget B (H + 2)) (show 4 * (natLog2 (W1 + 1) + 1) + 2 * B + 40 ≤ 4 * (natLog2 (W2 + 1) + 1) + 2 * B + 40 by omega)
  omega

theorem onlineOneCallWork_mono_W {B H W1 W2 St : Nat} (h : W1 ≤ W2) :
    onlineOneCallWork B H W1 St ≤ onlineOneCallWork B H W2 St := by
  unfold onlineOneCallWork; dsimp only
  have hlw : natLog2 (W1 + 1) + 1 ≤ natLog2 (W2 + 1) + 1 :=
    Nat.add_le_add_right (natLog2_mono (by omega)) 1
  have h1 := Nat.mul_le_mul_right (lcpWorkBudget B (H + 2) St) (show 6 * (natLog2 (W1 + 1) + 1) + 8 ≤ 6 * (natLog2 (W2 + 1) + 1) + 8 by omega)
  have h2 := Nat.mul_le_mul_right (opWorkBudget B (H + 2) St) (show 4 * (natLog2 (W1 + 1) + 1) + 2 * B + 44 ≤ 4 * (natLog2 (W2 + 1) + 1) + 2 * B + 44 by omega)
  have h3 := Nat.mul_le_mul_right (H + 2) (show 160 * (natLog2 (W1 + 1) + 1) ≤ 160 * (natLog2 (W2 + 1) + 1) by omega)
  omega

/-- Exact `H^1 · log(W + 2) · (cvRounds B + 1) · (B + 1)^2` per-call RAM upper bound! -/
theorem onlineOneCallWork_height_bound (B H W St : Nat) (hSt : St ≤ 2 ^ B) :
    onlineOneCallWork B H W St ≤
      80000000000 * natLog2 (W + 2) * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
  unfold onlineOneCallWork; dsimp only
  let lw := natLog2 (W + 1) + 1
  let L2 := natLog2 (W + 2)
  have hL2_1 : 1 ≤ L2 := natLog2_ge_one_of_two_le (by omega)
  have hlw_le : lw ≤ 2 * L2 := natLog2_succ_add_one_le_two_mul_add_two W
  have hlcp := lcpWorkBudget_height_bound B (H + 2) St
  have hop := opWorkBudget_height_bound B (H + 2) St hSt
  have hic := internCost_le_of_le_pow2 hSt
  have hH3 : H + 2 + 1 ≤ 3 * (H + 1) := by omega
  have hBsq : B + 1 ≤ (B + 1) ^ 2 := by
    rw [show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (B + 1) (by omega : 1 ≤ B + 1)
  have hLcpQ : lcpWorkBudget B (H + 2) St ≤ 75003 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 25001 hH3) (Nat.le_refl (cvRounds B + 1))) hBsq
    rw [← Nat.mul_assoc 25001 3 (H + 1)] at hm1
    have h0 : lcpWorkBudget B (H + 2) St ≤ 25001 * (H + 2 + 1) * (cvRounds B + 1) * (B + 1) := by
      have hm := Nat.mul_le_mul_left (25001 * (H + 2 + 1) * (cvRounds B + 1)) (by omega : 1 ≤ B + 1)
      rw [Nat.mul_one] at hm; exact Nat.le_trans hlcp hm
    exact Nat.le_trans h0 hm1
  have hOpQ : opWorkBudget B (H + 2) St ≤ 1320000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 440000000 hH3) (Nat.le_refl (cvRounds B + 1))) (Nat.le_refl (B + 1))
    rw [← Nat.mul_assoc 440000000 3 (H + 1)] at hm1
    exact Nat.le_trans hop hm1
  have hTerm1 : (6 * lw + 8) * lcpWorkBudget B (H + 2) St ≤
      1500060 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hm := Nat.mul_le_mul (by omega : 6 * lw + 8 ≤ 20 * L2) hLcpQ
    have hc : (20 * 75003 : Nat) = 1500060 := by decide
    have heq : 20 * L2 * (75003 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) =
               1500060 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by rw [← hc]; ac_rfl
    rwa [heq] at hm
  have hTerm2 : (4 * lw + 2 * B + 44) * opWorkBudget B (H + 2) St ≤
      71280000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hcoeff : 4 * lw + 2 * B + 44 ≤ 54 * L2 * (B + 1) := by
      have h1 : 54 * L2 * (B + 1) = 54 * L2 * B + 54 * L2 := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : 2 * B ≤ 54 * L2 * B := Nat.mul_le_mul_right B (by omega)
      omega
    have hm := Nat.mul_le_mul hcoeff hOpQ
    have hc : (54 * 1320000000 : Nat) = 71280000000 := by decide
    have heq : 54 * L2 * (B + 1) * (1320000000 * (H + 1) * (cvRounds B + 1) * (B + 1)) =
               71280000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      rw [← hc, show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rwa [heq] at hm
  have hTerm3 : 12 * internCost St + 160 * lw * (H + 2) + 64 * lw + B + 200 ≤
      3000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hB1 : 1 ≤ (B + 1) ^ 2 := Nat.pow_pos (by omega)
    have hP_pos : 1 ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega)) hB1
    have hB_le : B + 1 ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      have hL : 1 ≤ L2 * (H + 1) * (cvRounds B + 1) := Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega)
      simpa [Nat.one_mul] using Nat.mul_le_mul hL hBsq
    have hLH_le : L2 * (H + 1) ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (L2 * (H + 1)) (by omega : 1 ≤ cvRounds B + 1)) hB1
      simpa [Nat.mul_one] using h2
    have hL2_le : L2 ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left L2 (by omega : 1 ≤ H + 1)) (by omega : 1 ≤ cvRounds B + 1)) hB1
      simpa [Nat.mul_one] using this
    have h160 : 160 * lw * (H + 2) ≤ 960 * (L2 * (H + 1)) := by
      have ha : 160 * lw ≤ 320 * L2 := by omega
      have hb := Nat.mul_le_mul ha (by omega : H + 2 ≤ 3 * (H + 1))
      have hc : (320 * 3 : Nat) = 960 := by decide
      have heq : 320 * L2 * (3 * (H + 1)) = 960 * (L2 * (H + 1)) := by rw [← hc]; ac_rfl
      rwa [heq] at hb
    have hsp : 3000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 =
               3000 * (L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := by ac_rfl
    rw [hsp]; omega
  have hsp : 80000000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 =
             1500060 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 +
             71280000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 +
             3000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 +
             8718496940 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hc : (80000000000 : Nat) = 1500060 + 71280000000 + 3000 + 8718496940 := by decide
    have hL : ∀ k, k * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 =
                   k * (L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := fun k => by ac_rfl
    rw [hL 80000000000, hL 1500060, hL 71280000000, hL 3000, hL 8718496940, hc]
    repeat rw [Nat.add_mul]
  dsimp only [lw, L2] at hTerm1 hTerm2 hTerm3 hsp ⊢
  omega

/-! ============================================================================
    SECTION 3: Concrete Okasaki Red-Black `GateIntervalTree` & `OnlineGateCache`
               with Machine-Proved `height ≤ 2 · ⌊log₂(W + 1)⌋` & Exact
               Per-Gate Miss/Entry/Merge Conservation!
    ============================================================================ -/

inductive RBColor where
  | red : RBColor
  | blk : RBColor
  deriving DecidableEq, Repr

/-- Dyadic interval cell `(slot1 + 0.pref1 0*, slot1 + 0.pref1 1*] -> (slot2 + 0.pref2 ...)`. -/
structure CellKey where
  slot1 : Nat
  keyLo : Nat
  keyHi : Nat
  slot2 : Nat
  deriving DecidableEq, Repr

/-- Strict lexicographic ordering key `(slot1, keyLo)` for pairwise-disjoint dyadic cells. -/
def cellLt (a b : CellKey) : Bool :=
  a.slot1 < b.slot1 || (a.slot1 == b.slot1 && a.keyHi < b.keyLo)

def cellCovers (c : CellKey) (slot pos : Nat) : Bool :=
  c.slot1 == slot && c.keyLo ≤ pos && pos ≤ c.keyHi

def cellLtPoint (c : CellKey) (slot pos : Nat) : Bool :=
  c.slot1 < slot || (c.slot1 == slot && c.keyHi < pos)

/-- Concrete Okasaki Red-Black interval BST `GateIntervalTree`. -/
inductive GateIntervalTree where
  | leaf : GateIntervalTree
  | node (c : RBColor) (l : GateIntervalTree) (k : CellKey) (r : GateIntervalTree) : GateIntervalTree
  deriving DecidableEq, Repr

def gateTreeSize : GateIntervalTree → Nat
  | .leaf => 0
  | .node _ l _ r => gateTreeSize l + 1 + gateTreeSize r

def gateTreeHeight : GateIntervalTree → Nat
  | .leaf => 0
  | .node _ l _ r => max (gateTreeHeight l) (gateTreeHeight r) + 1

def gateTreeMem (x : CellKey) : GateIntervalTree → Prop
  | .leaf => False
  | .node _ l k r => x = k ∨ gateTreeMem x l ∨ gateTreeMem x r

def rbIsBlack : GateIntervalTree → Prop
  | .leaf => True
  | .node .blk _ _ _ => True
  | .node .red _ _ _ => False

/-- Exact Okasaki Red-Black invariant with black-height `bh`. -/
def gateRBInv : Nat → GateIntervalTree → Prop
  | bh, .leaf => bh = 0
  | bh, .node .blk l _ r =>
    ∃ bh', bh = bh' + 1 ∧ gateRBInv bh' l ∧ gateRBInv bh' r
  | bh, .node .red l _ r =>
    rbIsBlack l ∧ rbIsBlack r ∧ gateRBInv bh l ∧ gateRBInv bh r

/-- Weak Red-Black invariant allowing a temporary red-red violation at the root only
    (used during Okasaki upward balancing). -/
def gateRBAlmost (bh : Nat) : GateIntervalTree → Prop
  | .leaf => bh = 0
  | .node .blk l _ r => ∃ bh', bh = bh' + 1 ∧ gateRBInv bh' l ∧ gateRBInv bh' r
  | .node .red l _ r => gateRBInv bh l ∧ gateRBInv bh r

theorem gateRBInv_to_almost {bh : Nat} {t : GateIntervalTree} (h : gateRBInv bh t) :
    gateRBAlmost bh t := by
  cases t with
  | leaf => exact h
  | node c l k r =>
    cases c with
    | blk => exact h
    | red => exact ⟨h.2.2.1, h.2.2.2⟩

theorem gateRBInv_size_lower : ∀ {bh : Nat} {t : GateIntervalTree},
    gateRBInv bh t → 2 ^ bh ≤ gateTreeSize t + 1 := by
  intro bh t
  induction t generalizing bh with
  | leaf =>
    intro h; rw [gateRBInv] at h; subst h; decide
  | node c l k r ihl ihr =>
    intro h
    cases c with
    | blk =>
      rcases h with ⟨bh', rfl, hl, hr⟩
      have h1 := ihl hl
      have h2 := ihr hr
      have hpow : 2 ^ (bh' + 1) = 2 ^ bh' + 2 ^ bh' := by rw [Nat.pow_succ, Nat.mul_two]
      unfold gateTreeSize; omega
    | red =>
      rcases h with ⟨_, _, hl, hr⟩
      have h1 := ihl hl
      have h2 := ihr hr
      unfold gateTreeSize; omega

theorem gateRBInv_height_le : ∀ {bh : Nat} {t : GateIntervalTree},
    gateRBInv bh t →
    (rbIsBlack t → gateTreeHeight t ≤ 2 * bh) ∧
    gateTreeHeight t ≤ 2 * bh + 1 := by
  intro bh t
  induction t generalizing bh with
  | leaf =>
    intro h; rw [gateRBInv] at h; subst h
    exact ⟨fun _ => Nat.le_refl 0, by decide⟩
  | node c l k r ihl ihr =>
    intro h
    cases c with
    | blk =>
      rcases h with ⟨bh', rfl, hl, hr⟩
      have h1 := (ihl hl).2
      have h2 := (ihr hr).2
      unfold gateTreeHeight
      exact ⟨fun _ => by omega, by omega⟩
    | red =>
      rcases h with ⟨hbl, hbr, hl, hr⟩
      have h1 := (ihl hl).1 hbl
      have h2 := (ihr hr).1 hbr
      unfold gateTreeHeight
      exact ⟨fun hred => False.elim hred, by omega⟩

theorem gateRBInv_height_le_two_log2 {bh : Nat} {t : GateIntervalTree}
    (hblk : rbIsBlack t) (hrb : gateRBInv bh t) :
    gateTreeHeight t ≤ 2 * natLog2 (gateTreeSize t + 1) := by
  have hsz := gateRBInv_size_lower hrb
  have hht := (gateRBInv_height_le hrb).1 hblk
  have hlog : bh ≤ natLog2 (gateTreeSize t + 1) := by
    rw [← natLog2_pow2 bh]
    exact natLog2_mono hsz
  omega

/-- Okasaki left/right balance rotations (pure functional, 100% total). -/
def rbBalanceL : RBColor → GateIntervalTree → CellKey → GateIntervalTree → GateIntervalTree
  | .blk, .node .red (.node .red a x b) y c, z, d =>
    .node .red (.node .blk a x b) y (.node .blk c z d)
  | .blk, .node .red a x (.node .red b y c), z, d =>
    .node .red (.node .blk a x b) y (.node .blk c z d)
  | c, l, k, r => .node c l k r

def rbBalanceR : RBColor → GateIntervalTree → CellKey → GateIntervalTree → GateIntervalTree
  | .blk, a, x, .node .red (.node .red b y c) z d =>
    .node .red (.node .blk a x b) y (.node .blk c z d)
  | .blk, a, x, .node .red b y (.node .red c z d) =>
    .node .red (.node .blk a x b) y (.node .blk c z d)
  | c, l, k, r => .node c l k r

def rbMakeBlack : GateIntervalTree → GateIntervalTree
  | .leaf => .leaf
  | .node _ l k r => .node .blk l k r

theorem rbBalanceL_size (c : RBColor) (l : GateIntervalTree) (k : CellKey) (r : GateIntervalTree) :
    gateTreeSize (rbBalanceL c l k r) = gateTreeSize l + 1 + gateTreeSize r := by
  cases c with
  | red => rfl
  | blk =>
    cases l with
    | leaf => rfl
    | node cl ll kl lr =>
      cases cl with
      | blk => rfl
      | red =>
        cases ll with
        | node cll lll kll llr =>
          cases cll with
          | red => simp [rbBalanceL, gateTreeSize]; omega
          | blk =>
            cases lr with
            | leaf => rfl
            | node clr lrl klr lrr =>
              cases clr with
              | red => simp [rbBalanceL, gateTreeSize]; omega
              | blk => rfl
        | leaf =>
          cases lr with
          | leaf => rfl
          | node clr lrl klr lrr =>
            cases clr with
            | red => simp [rbBalanceL, gateTreeSize]; omega
            | blk => rfl

theorem rbBalanceR_size (c : RBColor) (l : GateIntervalTree) (k : CellKey) (r : GateIntervalTree) :
    gateTreeSize (rbBalanceR c l k r) = gateTreeSize l + 1 + gateTreeSize r := by
  cases c with
  | red => rfl
  | blk =>
    cases r with
    | leaf => rfl
    | node cr rl kr rr =>
      cases cr with
      | blk => rfl
      | red =>
        cases rl with
        | node crl rll krl rlr =>
          cases crl with
          | red => simp [rbBalanceR, gateTreeSize]; omega
          | blk =>
            cases rr with
            | leaf => rfl
            | node crr rrl krr rrr =>
              cases crr with
              | red => simp [rbBalanceR, gateTreeSize]; omega
              | blk => rfl
        | leaf =>
          cases rr with
          | leaf => rfl
          | node crr rrl krr rrr =>
            cases crr with
            | red => simp [rbBalanceR, gateTreeSize]; omega
            | blk => rfl

theorem rbMakeBlack_size (t : GateIntervalTree) : gateTreeSize (rbMakeBlack t) = gateTreeSize t := by
  cases t <;> rfl

theorem rbBalanceL_rb {bh : Nat} {l r : GateIntervalTree} {k : CellKey}
    (hl : gateRBAlmost bh l) (hr : gateRBInv bh r) :
    gateRBInv (bh + 1) (rbBalanceL .blk l k r) := by
  cases l with
  | leaf =>
    exact ⟨bh, rfl, hl, hr⟩
  | node cl ll kl lr =>
    cases cl with
    | blk => exact ⟨bh, rfl, hl, hr⟩
    | red =>
      rcases hl with ⟨hll, hlr⟩
      cases ll with
      | node cll lll kll llr =>
        cases cll with
        | red =>
          rcases hll with ⟨hblll, hbllr, h1, h2⟩
          simp only [rbBalanceL, gateRBInv]
          exact ⟨trivial, trivial, ⟨bh, rfl, h1, h2⟩, ⟨bh, rfl, hlr, hr⟩⟩
        | blk =>
          cases lr with
          | leaf =>
            exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
          | node clr lrl klr lrr =>
            cases clr with
            | red =>
              rcases hlr with ⟨_, _, h1, h2⟩
              simp only [rbBalanceL, gateRBInv]
              exact ⟨trivial, trivial, ⟨bh, rfl, hll, h1⟩, ⟨bh, rfl, h2, hr⟩⟩
            | blk =>
              exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
      | leaf =>
        cases lr with
        | leaf =>
          exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
        | node clr lrl klr lrr =>
          cases clr with
          | red =>
            rcases hlr with ⟨_, _, h1, h2⟩
            simp only [rbBalanceL, gateRBInv]
            exact ⟨trivial, trivial, ⟨bh, rfl, hll, h1⟩, ⟨bh, rfl, h2, hr⟩⟩
          | blk =>
            exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩

theorem rbBalanceR_rb {bh : Nat} {l r : GateIntervalTree} {k : CellKey}
    (hl : gateRBInv bh l) (hr : gateRBAlmost bh r) :
    gateRBInv (bh + 1) (rbBalanceR .blk l k r) := by
  cases r with
  | leaf =>
    exact ⟨bh, rfl, hl, hr⟩
  | node cr rl kr rr =>
    cases cr with
    | blk => exact ⟨bh, rfl, hl, hr⟩
    | red =>
      rcases hr with ⟨hrl, hrr⟩
      cases rl with
      | node crl rll krl rlr =>
        cases crl with
        | red =>
          rcases hrl with ⟨_, _, h1, h2⟩
          simp only [rbBalanceR, gateRBInv]
          exact ⟨trivial, trivial, ⟨bh, rfl, hl, h1⟩, ⟨bh, rfl, h2, hrr⟩⟩
        | blk =>
          cases rr with
          | leaf =>
            exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
          | node crr rrl krr rrr =>
            cases crr with
            | red =>
              rcases hrr with ⟨_, _, h1, h2⟩
              simp only [rbBalanceR, gateRBInv]
              exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h1, h2⟩⟩
            | blk =>
              exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
      | leaf =>
        cases rr with
        | leaf =>
          exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
        | node crr rrl krr rrr =>
          cases crr with
          | red =>
            rcases hrr with ⟨_, _, h1, h2⟩
            simp only [rbBalanceR, gateRBInv]
            exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h1, h2⟩⟩
          | blk =>
            exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩

/-- Executable Okasaki RB insertion (returns `(newTree, stepsVisited)`). -/
def gateRBInsertAux (x : CellKey) : GateIntervalTree → GateIntervalTree × Nat
  | .leaf => (.node .red .leaf x .leaf, 1)
  | .node c l k r =>
    if cellLt x k then
      let (l', w) := gateRBInsertAux x l
      (rbBalanceL c l' k r, w + 1)
    else if cellLt k x then
      let (r', w) := gateRBInsertAux x r
      (rbBalanceR c l k r', w + 1)
    else
      (.node c l x r, 1)

def gateRBInsert (x : CellKey) (t : GateIntervalTree) : GateIntervalTree × Nat :=
  let (t', w) := gateRBInsertAux x t
  (rbMakeBlack t', w + 1)

/-- Executable `O(log W)` binary-search lookup on `GateIntervalTree`:
    returns `(Option CellKey, stepsVisited)`! -/
def gateRBLookup (slot pos : Nat) : GateIntervalTree → Option CellKey × Nat
  | .leaf => (none, 1)
  | .node _ l k r =>
    if cellCovers k slot pos then (some k, 1)
    else if cellLtPoint k slot pos then
      let (res, w) := gateRBLookup slot pos r
      (res, w + 1)
    else
      let (res, w) := gateRBLookup slot pos l
      (res, w + 1)

theorem gateRBLookup_steps_le (slot pos : Nat) (t : GateIntervalTree) :
    (gateRBLookup slot pos t).2 ≤ gateTreeHeight t + 1 := by
  induction t with
  | leaf => exact Nat.le_refl 1
  | node c l k r ihl ihr =>
    unfold gateRBLookup gateTreeHeight
    by_cases h1 : cellCovers k slot pos = true
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : cellLtPoint k slot pos = true
      · rw [if_pos h2]; dsimp only; omega
      · rw [if_neg h2]; dsimp only; omega

theorem gateRBInsertAux_spec (x : CellKey) :
    ∀ (bh : Nat) (t : GateIntervalTree),
      gateRBInv bh t →
      let res := gateRBInsertAux x t
      (rbIsBlack t → gateRBInv bh res.1) ∧
      gateRBAlmost bh res.1 ∧
      gateTreeSize t ≤ gateTreeSize res.1 ∧
      gateTreeSize res.1 ≤ gateTreeSize t + 1 ∧
      res.2 ≤ gateTreeHeight t + 1 := by
  intro bh t
  induction t generalizing bh with
  | leaf =>
    intro h
    rw [gateRBInv] at h; subst h
    dsimp only [gateRBInsertAux, gateTreeSize, gateTreeHeight]
    exact ⟨fun _ => ⟨trivial, trivial, rfl, rfl⟩, ⟨rfl, rfl⟩, by omega, by omega, by omega⟩
  | node c l k r ihl ihr =>
    intro h
    dsimp only [gateRBInsertAux, gateTreeHeight]
    cases c with
    | blk =>
      rcases h with ⟨bh', rfl, hl, hr⟩
      by_cases hlt1 : cellLt x k = true
      · rw [if_pos hlt1]
        have hl' := ihl bh' hl
        rcases cl : gateRBInsertAux x l with ⟨l', w⟩
        rw [cl] at hl'; dsimp only at hl' ⊢
        have hrb := rbBalanceL_rb (k := k) hl'.2.1 hr
        have hsz := rbBalanceL_size .blk l' k r
        refine ⟨fun _ => hrb, gateRBInv_to_almost hrb, ?_, ?_, ?_⟩
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · omega
      · rw [if_neg hlt1]
        by_cases hlt2 : cellLt k x = true
        · rw [if_pos hlt2]
          have hr' := ihr bh' hr
          rcases cr : gateRBInsertAux x r with ⟨r', w⟩
          rw [cr] at hr'; dsimp only at hr' ⊢
          have hrb := rbBalanceR_rb (k := k) hl hr'.2.1
          have hsz := rbBalanceR_size .blk l k r'
          refine ⟨fun _ => hrb, gateRBInv_to_almost hrb, ?_, ?_, ?_⟩
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · omega
        · rw [if_neg hlt2]; dsimp only
          have hrb : gateRBInv (bh' + 1) (.node .blk l x r) := ⟨bh', rfl, hl, hr⟩
          exact ⟨fun _ => hrb, gateRBInv_to_almost hrb, by dsimp only [gateTreeSize]; omega,
                 by dsimp only [gateTreeSize]; omega, by omega⟩
    | red =>
      rcases h with ⟨hbl, hbr, hl, hr⟩
      by_cases hlt1 : cellLt x k = true
      · rw [if_pos hlt1]
        have hl' := ihl bh hl
        rcases cl : gateRBInsertAux x l with ⟨l', w⟩
        rw [cl] at hl'; dsimp only at hl' ⊢
        have hrbL := hl'.1 hbl
        have halm : gateRBAlmost bh (rbBalanceL .red l' k r) := ⟨hrbL, hr⟩
        have hsz := rbBalanceL_size .red l' k r
        refine ⟨fun hred => False.elim hred, halm, ?_, ?_, ?_⟩
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · omega
      · rw [if_neg hlt1]
        by_cases hlt2 : cellLt k x = true
        · rw [if_pos hlt2]
          have hr' := ihr bh hr
          rcases cr : gateRBInsertAux x r with ⟨r', w⟩
          rw [cr] at hr'; dsimp only at hr' ⊢
          have hrbR := hr'.1 hbr
          have halm : gateRBAlmost bh (rbBalanceR .red l k r') := ⟨hl, hrbR⟩
          have hsz := rbBalanceR_size .red l k r'
          refine ⟨fun hred => False.elim hred, halm, ?_, ?_, ?_⟩
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · omega
        · rw [if_neg hlt2]; dsimp only
          exact ⟨fun hred => False.elim hred, ⟨hl, hr⟩, by dsimp only [gateTreeSize]; omega,
                 by dsimp only [gateTreeSize]; omega, by omega⟩

theorem gateRBInsert_spec (x : CellKey) (bh : Nat) (t : GateIntervalTree) (hrb : gateRBInv bh t) :
    let res := gateRBInsert x t
    rbIsBlack res.1 ∧
    (∃ bh', gateRBInv bh' res.1) ∧
    gateTreeSize t ≤ gateTreeSize res.1 ∧
    gateTreeSize res.1 ≤ gateTreeSize t + 1 ∧
    res.2 ≤ gateTreeHeight t + 2 := by
  have h := gateRBInsertAux_spec x bh t hrb
  unfold gateRBInsert
  rcases c : gateRBInsertAux x t with ⟨t', w⟩
  rw [c] at h; dsimp only at h ⊢
  rw [rbMakeBlack_size]
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, by omega⟩
  · cases t' <;> trivial
  · cases t' with
    | leaf => exact ⟨0, rfl⟩
    | node c' l' k' r' =>
      cases c' with
      | blk => exact ⟨bh, h.2.1⟩
      | red => exact ⟨bh + 1, ⟨bh, rfl, h.2.1.1, h.2.1.2⟩⟩

/-- Concrete per-gate balanced cache `OnlineGateCache` with `O(1)` ray + Okasaki RB `GateIntervalTree`
    + exact `misses` / `merges` counters! -/
structure OnlineGateCache where
  ray    : Option (Nat × Int)
  cells  : GateIntervalTree
  misses : Nat
  merges : Nat
  deriving DecidableEq, Repr

def emptyGateCache : OnlineGateCache := ⟨none, .leaf, 0, 0⟩

def gateCacheEntries (gc : OnlineGateCache) : Nat :=
  (if gc.ray.isSome then 1 else 0) + gateTreeSize gc.cells

def GateCacheBalanced (gc : OnlineGateCache) : Prop :=
  rbIsBlack gc.cells ∧ ∃ bh, gateRBInv bh gc.cells

theorem gateCacheBalanced_empty : GateCacheBalanced emptyGateCache :=
  ⟨trivial, ⟨0, rfl⟩⟩

/-- Exact `O(log(W + 1))` Okasaki RB height guarantee for `OnlineGateCache`! -/
theorem theorem_gateIntervalTree_height_le_2logW (gc : OnlineGateCache) (W : Nat)
    (hbal : GateCacheBalanced gc) (hW : gateCacheEntries gc ≤ W) :
    gateTreeHeight gc.cells ≤ 2 * natLog2 (W + 1) := by
  rcases hbal with ⟨hblk, ⟨bh, hrb⟩⟩
  have hsz : gateTreeSize gc.cells ≤ W := by unfold gateCacheEntries at hW; omega
  exact Nat.le_trans (gateRBInv_height_le_two_log2 hblk hrb)
    (Nat.mul_le_mul_left 2 (natLog2_mono (by omega)))

/-- Executable `O(log(W + 2))` cache lookup (`O(1)` ray check + `O(log W)` Okasaki RB descent). -/
def lookupGateCache (gc : OnlineGateCache) (slot pos : Nat) : Bool × Nat :=
  match gc.ray with
  | some (r, _) =>
    if r ≤ slot then (true, 1)
    else
      let (opt, w) := gateRBLookup slot pos gc.cells
      (opt.isSome, w + 1)
  | none =>
    let (opt, w) := gateRBLookup slot pos gc.cells
    (opt.isSome, w + 1)

theorem lookupGateCache_steps_le (gc : OnlineGateCache) (slot pos W : Nat)
    (hbal : GateCacheBalanced gc) (hW : gateCacheEntries gc ≤ W) :
    (lookupGateCache gc slot pos).2 ≤ 2 * natLog2 (W + 1) + 2 := by
  have hht := theorem_gateIntervalTree_height_le_2logW gc W hbal hW
  have hlu := gateRBLookup_steps_le slot pos gc.cells
  unfold lookupGateCache
  cases gc.ray with
  | none => dsimp only; omega
  | some rs =>
    rcases rs with ⟨r, sh⟩; dsimp only
    by_cases h : r ≤ slot
    · rw [if_pos h]; omega
    · rw [if_neg h]; dsimp only; omega

/-- Executable `O(log(W + 2))` cache insertion with optional coalescing (`useCoalesce`):
    returns `(gcNew, dMerges, stepsVisited)` satisfying exact conservation
    `gateCacheEntries gcNew + dMerges = gateCacheEntries gc + 1`! -/
def insertGateCache (useCoalesce : Bool) (gc : OnlineGateCache) (isRay : Bool)
    (rayThresh : Nat) (rayShift : Int) (cell : CellKey) :
    OnlineGateCache × Nat × Nat :=
  if isRay then
    match gc.ray with
    | none =>
      ({ gc with ray := some (rayThresh, rayShift), misses := gc.misses + 1 }, 0, 1)
    | some (r0, sh0) =>
      if useCoalesce && sh0 == rayShift then
        ({ gc with ray := some (min rayThresh r0, sh0), misses := gc.misses + 1, merges := gc.merges + 1 }, 1, 1)
      else
        let (tNew, w) := gateRBInsert cell gc.cells
        let dm := if gateTreeSize tNew == gateTreeSize gc.cells then 1 else 0
        ({ gc with cells := tNew, misses := gc.misses + 1, merges := gc.merges + dm }, dm, w + 1)
  else
    let (tNew, w) := gateRBInsert cell gc.cells
    let dm := if gateTreeSize tNew == gateTreeSize gc.cells then 1 else 0
    ({ gc with cells := tNew, misses := gc.misses + 1, merges := gc.merges + dm }, dm, w + 1)

theorem insertGateCache_spec (useCoalesce : Bool) (gc : OnlineGateCache) (isRay : Bool)
    (rayThresh : Nat) (rayShift : Int) (cell : CellKey) (W : Nat)
    (hbal : GateCacheBalanced gc) (hW : gateCacheEntries gc ≤ W) :
    let res := insertGateCache useCoalesce gc isRay rayThresh rayShift cell
    GateCacheBalanced res.1 ∧
    res.1.misses = gc.misses + 1 ∧
    res.1.merges = gc.merges + res.2.1 ∧
    gateCacheEntries res.1 ≤ gateCacheEntries gc + 1 ∧
    gateCacheEntries res.1 + res.2.1 = gateCacheEntries gc + 1 ∧
    res.2.2 ≤ 2 * natLog2 (W + 1) + 3 := by
  have hht := theorem_gateIntervalTree_height_le_2logW gc W hbal hW
  rcases hbal with ⟨hblk, ⟨bh, hrb⟩⟩
  have hins := gateRBInsert_spec cell bh gc.cells hrb
  rcases ci : gateRBInsert cell gc.cells with ⟨tNew, w⟩
  rw [ci] at hins; dsimp only at hins
  have hcellBranch :
      let dm := if gateTreeSize tNew == gateTreeSize gc.cells then 1 else 0
      let gc' : OnlineGateCache := { gc with cells := tNew, misses := gc.misses + 1, merges := gc.merges + dm }
      GateCacheBalanced gc' ∧
      gc'.misses = gc.misses + 1 ∧
      gc'.merges = gc.merges + dm ∧
      gateCacheEntries gc' ≤ gateCacheEntries gc + 1 ∧
      gateCacheEntries gc' + dm = gateCacheEntries gc + 1 ∧
      w + 1 ≤ 2 * natLog2 (W + 1) + 3 := by
    dsimp only
    refine ⟨⟨hins.1, hins.2.1⟩, rfl, rfl, ?_, ?_, by omega⟩
    · unfold gateCacheEntries; dsimp only; omega
    · unfold gateCacheEntries; dsimp only
      by_cases heq : gateTreeSize tNew = gateTreeSize gc.cells
      · have hbt : (gateTreeSize tNew == gateTreeSize gc.cells) = true := decide_eq_true heq
        rw [if_pos hbt]; omega
      · have hbf : ¬ ((gateTreeSize tNew == gateTreeSize gc.cells) = true) :=
          fun h => heq (of_decide_eq_true h)
        rw [if_neg hbf]; omega
  unfold insertGateCache
  by_cases hir : isRay = true
  · rw [if_pos hir]
    cases hr : gc.ray with
    | none =>
      dsimp only
      refine ⟨⟨hblk, ⟨bh, hrb⟩⟩, rfl, rfl, ?_, ?_, by omega⟩
      · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]; omega
      · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]; omega
    | some rs =>
      rcases rs with ⟨r0, sh0⟩
      dsimp only
      by_cases hc : (useCoalesce && sh0 == rayShift) = true
      · rw [if_pos hc]; dsimp only
        refine ⟨⟨hblk, ⟨bh, hrb⟩⟩, rfl, rfl, ?_, ?_, by omega⟩
        · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, ↓reduceIte]; omega
        · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, ↓reduceIte]
      · rw [if_neg hc]; dsimp only; rw [ci, ← hr]; exact hcellBranch
  · rw [if_neg hir]; dsimp only; rw [ci]; exact hcellBranch


/-! ============================================================================
    SECTION 4: Concrete `OnlineFusedState`, `M_total = ∑_g M_g`, `W_avg`,
               Executable `evalOnlineFusedFSLP`, Exact Conservation, &
               EXACT `totalCalls ≤ Q + 3 · M_total` Amortization Theorem!
    ============================================================================ -/

/-- Exact list-update helper lemmas (100% constructive, `Init`-only). -/
theorem list_set_getD_self {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length → (xs.set i v).getD i d = v := by
  intro xs
  induction xs with
  | nil => intro i _ h; exact False.elim (Nat.not_lt_zero _ h)
  | cons a rest ih =>
    intro i v hi
    cases i with
    | zero => simp [List.getD]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.set_cons_succ, List.getD, List.getElem?_cons_succ]
      exact ih k v (by omega)

theorem list_set_getD_ne {α : Type} (d : α) :
    ∀ (xs : List α) (i j : Nat) (v : α), j ≠ i → (xs.set i v).getD j d = xs.getD j d := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons a rest ih =>
    intro i j v hne
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [List.set_cons_succ, List.getD, List.getElem?_cons_succ]
        exact ih k m v (by omega)

/-- Exact aggregate counters over all gate caches `cs : List OnlineGateCache`:
    - `sumGateMisses cs`   = `M_total = ∑_g M_g`
    - `sumGateEntries cs`  = `∑_g |cache_g|`
    - `sumGateMerges cs`   = `∑_g merges_g`
    - `maxGateMisses cs`   = `W_max = max_g M_g`
    - `activeGateCount cs` = `S_active = |{g | M_g ≥ 1}|`
    - `avgGateMisses cs`   = `W_avg = M_total / (S + 1)`! -/
def sumGateMisses : List OnlineGateCache → Nat
  | [] => 0
  | gc :: rest => gc.misses + sumGateMisses rest

def sumGateEntries : List OnlineGateCache → Nat
  | [] => 0
  | gc :: rest => gateCacheEntries gc + sumGateEntries rest

def sumGateMerges : List OnlineGateCache → Nat
  | [] => 0
  | gc :: rest => gc.merges + sumGateMerges rest

def maxGateMisses : List OnlineGateCache → Nat
  | [] => 0
  | gc :: rest => max gc.misses (maxGateMisses rest)

def activeGateCount : List OnlineGateCache → Nat
  | [] => 0
  | gc :: rest => (if 0 < gc.misses then 1 else 0) + activeGateCount rest

def avgGateMisses (cs : List OnlineGateCache) : Nat :=
  sumGateMisses cs / (cs.length + 1)

def avgActiveGateMisses (cs : List OnlineGateCache) : Nat :=
  sumGateMisses cs / (activeGateCount cs + 1)

theorem activeGateCount_le_length (cs : List OnlineGateCache) :
    activeGateCount cs ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons gc rest ih =>
    unfold activeGateCount; simp only [List.length_cons]
    by_cases h : 0 < gc.misses
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

/-- **KEY STRUCTURAL INEQUALITY 1**: For EVERY gate cache list, `W_max ≤ M_total`! -/
theorem maxGateMisses_le_sumGateMisses (cs : List OnlineGateCache) :
    maxGateMisses cs ≤ sumGateMisses cs := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons gc rest ih =>
    unfold maxGateMisses sumGateMisses; omega

/-- **KEY STRUCTURAL INEQUALITY 2**: For EVERY gate cache list, `M_total ≤ S_active · W_max`! -/
theorem sumGateMisses_le_active_mul_max (cs : List OnlineGateCache) :
    sumGateMisses cs ≤ activeGateCount cs * maxGateMisses cs := by
  induction cs with
  | nil => decide
  | cons gc rest ih =>
    unfold sumGateMisses activeGateCount maxGateMisses
    have hW_rest : maxGateMisses rest ≤ max gc.misses (maxGateMisses rest) := Nat.le_max_right _ _
    have hrec := Nat.le_trans ih (Nat.mul_le_mul_left (activeGateCount rest) hW_rest)
    by_cases hpos : 0 < gc.misses
    · rw [if_pos hpos, Nat.add_mul, Nat.one_mul]
      have hgc : gc.misses ≤ max gc.misses (maxGateMisses rest) := Nat.le_max_left _ _
      omega
    · rw [if_neg hpos, Nat.zero_add]
      have hgc0 : gc.misses = 0 := by omega
      omega

/-- **KEY STRUCTURAL INEQUALITY 3**: `M_total ≤ S · W_max` (showing `66C`'s `S · W_max` is ALWAYS an upper bound on `M_total`)! -/
theorem sumGateMisses_le_length_mul_max (cs : List OnlineGateCache) :
    sumGateMisses cs ≤ cs.length * maxGateMisses cs :=
  Nat.le_trans (sumGateMisses_le_active_mul_max cs)
    (Nat.mul_le_mul_right (maxGateMisses cs) (activeGateCount_le_length cs))

/-- **KEY STRUCTURAL INEQUALITY 4**: Exact Euclidean bracket on amortized average misses `W_avg := M_total / (S + 1)`:
    `(S + 1) · W_avg ≤ M_total < (S + 1) · (W_avg + 1)` AND `W_avg ≤ W_max`! -/
theorem avgGateMisses_bracket_and_le_max (cs : List OnlineGateCache) :
    (cs.length + 1) * avgGateMisses cs ≤ sumGateMisses cs ∧
    sumGateMisses cs < (cs.length + 1) * (avgGateMisses cs + 1) ∧
    avgGateMisses cs ≤ maxGateMisses cs := by
  unfold avgGateMisses
  have hpos : 0 < cs.length + 1 := Nat.succ_pos _
  have hdiv := Nat.div_add_mod (sumGateMisses cs) (cs.length + 1)
  have hmod := Nat.mod_lt (sumGateMisses cs) hpos
  have hmul : (cs.length + 1) * (sumGateMisses cs / (cs.length + 1) + 1) =
              (cs.length + 1) * (sumGateMisses cs / (cs.length + 1)) + (cs.length + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have hle_max : sumGateMisses cs / (cs.length + 1) ≤ maxGateMisses cs := by
    have hsm := sumGateMisses_le_length_mul_max cs
    have hsm' : sumGateMisses cs ≤ (cs.length + 1) * maxGateMisses cs := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hdm := Nat.div_le_div_right (c := cs.length + 1) hsm'
    have hmuldiv : (cs.length + 1) * maxGateMisses cs / (cs.length + 1) = maxGateMisses cs :=
      Nat.mul_div_right (maxGateMisses cs) hpos
    omega
  exact ⟨by omega, by omega, hle_max⟩

theorem getD_misses_le_maxGateMisses :
    ∀ (cs : List OnlineGateCache) (i : Nat),
      (cs.getD i emptyGateCache).misses ≤ maxGateMisses cs := by
  intro cs
  induction cs with
  | nil => intro i; simp [List.getD, emptyGateCache, maxGateMisses]
  | cons gc rest ih =>
    intro i
    cases i with
    | zero => simp [List.getD, maxGateMisses]; exact Nat.le_max_left _ _
    | succ k =>
      have h := ih k
      simp only [List.getD, List.getElem?_cons_succ] at h ⊢
      unfold maxGateMisses; omega

theorem sumGateMisses_eq_entries_add_merges :
    ∀ (cs : List OnlineGateCache),
      (∀ i < cs.length, (cs.getD i emptyGateCache).misses =
        gateCacheEntries (cs.getD i emptyGateCache) + (cs.getD i emptyGateCache).merges) →
      sumGateMisses cs = sumGateEntries cs + sumGateMerges cs := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons gc rest ih =>
    intro hall
    have h0 := hall 0 (by simp)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    have hrest : ∀ i < rest.length,
        (rest.getD i emptyGateCache).misses =
        gateCacheEntries (rest.getD i emptyGateCache) + (rest.getD i emptyGateCache).merges := by
      intro i hi
      have hk := hall (i + 1) (by simp; omega)
      simpa [List.getD] using hk
    have hih := ih hrest
    unfold sumGateMisses sumGateEntries sumGateMerges
    omega

theorem sumGateMisses_append_empty (cs : List OnlineGateCache) :
    sumGateMisses (cs ++ [emptyGateCache]) = sumGateMisses cs := by
  induction cs with
  | nil => rfl
  | cons gc rest ih => unfold sumGateMisses; simp [ih]

theorem sumGateMerges_append_empty (cs : List OnlineGateCache) :
    sumGateMerges (cs ++ [emptyGateCache]) = sumGateMerges cs := by
  induction cs with
  | nil => rfl
  | cons gc rest ih => unfold sumGateMerges; simp [ih]

theorem maxGateMisses_append_empty (cs : List OnlineGateCache) :
    maxGateMisses (cs ++ [emptyGateCache]) = maxGateMisses cs := by
  induction cs with
  | nil => rfl
  | cons gc rest ih => unfold maxGateMisses; simp [ih]

theorem sumGateMisses_set_succ :
    ∀ (cs : List OnlineGateCache) (i : Nat) (gcNew : OnlineGateCache),
      i < cs.length →
      gcNew.misses = (cs.getD i emptyGateCache).misses + 1 →
      sumGateMisses (cs.set i gcNew) = sumGateMisses cs + 1 := by
  intro cs
  induction cs with
  | nil => intro _ _ h _; exact False.elim (Nat.not_lt_zero _ h)
  | cons gc rest ih =>
    intro i gcNew hi hinc
    cases i with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hinc
      simp only [List.set_cons_zero, sumGateMisses]; omega
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.getD, List.getElem?_cons_succ] at hinc
      have hrec := ih k gcNew (by omega) hinc
      simp only [List.set_cons_succ, sumGateMisses]; omega

theorem sumGateMerges_set_add :
    ∀ (cs : List OnlineGateCache) (i dm : Nat) (gcNew : OnlineGateCache),
      i < cs.length →
      gcNew.merges = (cs.getD i emptyGateCache).merges + dm →
      sumGateMerges (cs.set i gcNew) = sumGateMerges cs + dm := by
  intro cs
  induction cs with
  | nil => intro _ _ _ h _; exact False.elim (Nat.not_lt_zero _ h)
  | cons gc rest ih =>
    intro i dm gcNew hi hinc
    cases i with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hinc
      simp only [List.set_cons_zero, sumGateMerges]; omega
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.getD, List.getElem?_cons_succ] at hinc
      have hrec := ih k dm gcNew (by omega) hinc
      simp only [List.set_cons_succ, sumGateMerges]; omega

theorem maxGateMisses_mono_pointwise :
    ∀ (cs1 cs2 : List OnlineGateCache),
      cs1.length = cs2.length →
      (∀ i < cs1.length, (cs1.getD i emptyGateCache).misses ≤ (cs2.getD i emptyGateCache).misses) →
      maxGateMisses cs1 ≤ maxGateMisses cs2 := by
  intro cs1
  induction cs1 with
  | nil =>
    intro cs2 hlen _
    cases cs2 with
    | nil => exact Nat.le_refl 0
    | cons _ _ => cases hlen
  | cons a r1 ih =>
    intro cs2 hlen hpt
    cases cs2 with
    | nil => cases hlen
    | cons b r2 =>
      simp only [List.length_cons] at hlen
      have h0 := hpt 0 (by simp)
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
      have hrec := ih r2 (by omega) (fun i hi => by
        have hk := hpt (i + 1) (by simp; omega)
        simpa [List.getD] using hk)
      unfold maxGateMisses
      exact Nat.max_le.mpr ⟨Nat.le_trans h0 (Nat.le_max_left _ _), Nat.le_trans hrec (Nat.le_max_right _ _)⟩

/-- Concrete `OnlineFSLPGate` matching Track `66C`'s 5-gate FSLP DAG. -/
inductive OnlineFSLPGate where
  | id : OnlineFSLPGate
  | genxPow (m : Nat) : OnlineFSLPGate
  | genXPow (m : Nat) : OnlineFSLPGate
  | lift (g : Nat) : OnlineFSLPGate
  | cat (u v : Nat) : OnlineFSLPGate
  deriving DecidableEq, Repr

abbrev OnlineFSLP := List OnlineFSLPGate

/-- Concrete `OnlineFusedState` hosting `GateIntervalTree` caches, `sqInfo`, `storeLen`,
    and exact call/hit/miss/merge/jump counters! -/
structure OnlineFusedState where
  B           : Nat
  useCoalesce : Bool
  dag         : OnlineFSLP
  sqInfo      : List (Nat × Nat)
  caches      : List OnlineGateCache
  storeLen    : Nat
  totalCalls  : Nat
  totalHits   : Nat
  totalMisses : Nat
  totalMerges : Nat
  totalJumps  : Nat
  deriving DecidableEq, Repr

def emptyOnlineFusedState (B : Nat) (useCoalesce : Bool) : OnlineFusedState :=
  ⟨B, useCoalesce, [], [], [], 0, 0, 0, 0, 0, 0⟩

def addOnlineGate (st : OnlineFusedState) (g : OnlineFSLPGate) : OnlineFusedState × Nat :=
  let gid := st.dag.length
  let sqEntry : Nat × Nat :=
    match g with
    | .cat u v =>
      if u == v && u < gid then
        let (b, s) := st.sqInfo.getD u (u, 0)
        (b, s + 1)
      else (gid, 0)
    | _ => (gid, 0)
  ({ st with dag := st.dag ++ [g], sqInfo := st.sqInfo ++ [sqEntry], caches := st.caches ++ [emptyGateCache] }, gid)

/-- Exact per-gate and global conservation law + Okasaki RB balance across all gates! -/
def OnlineCacheConservation (st : OnlineFusedState) : Prop :=
  st.caches.length = st.dag.length ∧
  (∀ g < st.caches.length,
    GateCacheBalanced (st.caches.getD g emptyGateCache) ∧
    (st.caches.getD g emptyGateCache).misses =
      gateCacheEntries (st.caches.getD g emptyGateCache) + (st.caches.getD g emptyGateCache).merges) ∧
  st.totalMisses = sumGateMisses st.caches ∧
  st.totalMerges = sumGateMerges st.caches

theorem emptyOnlineFusedState_cons (B : Nat) (useC : Bool) :
    OnlineCacheConservation (emptyOnlineFusedState B useC) :=
  ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), rfl, rfl⟩

theorem addOnlineGate_cons (st : OnlineFusedState) (g : OnlineFSLPGate)
    (hcons : OnlineCacheConservation st) :
    let res := addOnlineGate st g
    OnlineCacheConservation res.1 ∧
    res.2 = st.dag.length ∧
    res.1.dag.length = st.dag.length + 1 ∧
    res.1.B = st.B ∧
    res.1.useCoalesce = st.useCoalesce ∧
    res.1.storeLen = st.storeLen ∧
    res.1.totalCalls = st.totalCalls ∧
    res.1.totalMisses = st.totalMisses ∧
    res.1.totalMerges = st.totalMerges ∧
    maxGateMisses res.1.caches = maxGateMisses st.caches := by
  unfold addOnlineGate; dsimp only
  refine ⟨?_, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, maxGateMisses_append_empty st.caches⟩
  refine ⟨by simp [hcons.1], ?_, by rw [sumGateMisses_append_empty]; exact hcons.2.2.1,
          by rw [sumGateMerges_append_empty]; exact hcons.2.2.2⟩
  intro i hi; simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < st.caches.length
  · have hget : (st.caches ++ [emptyGateCache]).getD i emptyGateCache = st.caches.getD i emptyGateCache := by
      simp [List.getD, List.getElem?_append_left hlt]
    rw [hget]; exact hcons.2.1 i hlt
  · have hi_eq : i = st.caches.length := by omega
    subst hi_eq
    have hget : (st.caches ++ [emptyGateCache]).getD st.caches.length emptyGateCache = emptyGateCache := by
      simp [List.getD]
    rw [hget]; exact ⟨gateCacheBalanced_empty, rfl⟩

/-- Exact per-stage `DetLC` + `TopDownLCP` + `GateIntervalTree` node & RAM work charging functions
    mirroring Track `66C`'s `lookupGateCache_spec`, `evalOnlineJumpStage_sound`,
    `evalOnlineStructStage_sound`, and `insertGateCache_spec`! -/
def lookupStageNodes (B H steps : Nat) : Nat :=
  steps * (lcpNodeBudget B (H + 2) + opNodeBudget B (H + 2))

def lookupStageWork (B H St steps : Nat) : Nat :=
  steps * (lcpWorkBudget B (H + 2) St + opWorkBudget B (H + 2) St + 26 * (H + 2) + 9)

def jumpStageNodes (B H : Nat) : Nat :=
  2 * lcpNodeBudget B (H + 2) + (2 * B + 9) * opNodeBudget B (H + 2)

def jumpStageWork (B H St : Nat) : Nat :=
  2 * lcpWorkBudget B (H + 2) St + (2 * B + 10) * opWorkBudget B (H + 2) St + B + 24

def structStageNodes (B H : Nat) : Nat :=
  2 * lcpNodeBudget B (H + 2) + 12 * opNodeBudget B (H + 2) + 12

def structStageWork (B H St : Nat) : Nat :=
  2 * lcpWorkBudget B (H + 2) St + 12 * opWorkBudget B (H + 2) St + 4 * internCost St + 40

def insertStageNodes (B H steps : Nat) : Nat :=
  (2 * steps) * lcpNodeBudget B (H + 2) + (steps + 18) * opNodeBudget B (H + 2) + 8

def insertStageWork (B H St steps : Nat) : Nat :=
  (2 * steps) * lcpWorkBudget B (H + 2) St + (steps + 18) * opWorkBudget B (H + 2) St +
    4 * internCost St + 52 * (steps - 1) * (H + 2) + 15 * steps + 60

theorem four_stage_nodes_le_oneCall (B H W sL sI : Nat)
    (hsL : sL ≤ 2 * (natLog2 (W + 1) + 1))
    (hsI : sI ≤ 2 * (natLog2 (W + 1) + 1) + 1) :
    lookupStageNodes B H sL + jumpStageNodes B H + structStageNodes B H + insertStageNodes B H sI ≤
      onlineOneCallNodes B H W := by
  unfold lookupStageNodes jumpStageNodes structStageNodes insertStageNodes onlineOneCallNodes
  dsimp only
  let lw := natLog2 (W + 1) + 1
  have h1 : sL * (lcpNodeBudget B (H + 2) + opNodeBudget B (H + 2)) =
            sL * lcpNodeBudget B (H + 2) + sL * opNodeBudget B (H + 2) := Nat.mul_add _ _ _
  have hlcp : sL * lcpNodeBudget B (H + 2) + 2 * lcpNodeBudget B (H + 2) +
              2 * lcpNodeBudget B (H + 2) + (2 * sI) * lcpNodeBudget B (H + 2) ≤
              (6 * lw + 8) * lcpNodeBudget B (H + 2) := by
    have h := Nat.mul_le_mul_right (lcpNodeBudget B (H + 2)) (by dsimp only [lw] at *; omega : sL + 2 + 2 + 2 * sI ≤ 6 * lw + 8)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h; exact h
  have hop : sL * opNodeBudget B (H + 2) + (2 * B + 9) * opNodeBudget B (H + 2) +
             12 * opNodeBudget B (H + 2) + (sI + 18) * opNodeBudget B (H + 2) ≤
             (4 * lw + 2 * B + 40) * opNodeBudget B (H + 2) := by
    have h := Nat.mul_le_mul_right (opNodeBudget B (H + 2)) (by dsimp only [lw] at *; omega : sL + (2 * B + 9) + 12 + (sI + 18) ≤ 4 * lw + 2 * B + 40)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h; exact h
  dsimp only [lw] at hlcp hop
  rw [h1]; omega

theorem four_stage_work_le_oneCall (B H W St sL sI : Nat)
    (hsL : sL ≤ 2 * (natLog2 (W + 1) + 1))
    (hsI : sI ≤ 2 * (natLog2 (W + 1) + 1) + 1) :
    lookupStageWork B H St sL + jumpStageWork B H St + structStageWork B H St + insertStageWork B H St sI ≤
      onlineOneCallWork B H W St := by
  unfold lookupStageWork jumpStageWork structStageWork insertStageWork onlineOneCallWork
  dsimp only
  let lw := natLog2 (W + 1) + 1
  have h1 : sL * (lcpWorkBudget B (H + 2) St + opWorkBudget B (H + 2) St + 26 * (H + 2) + 9) =
            sL * lcpWorkBudget B (H + 2) St + sL * opWorkBudget B (H + 2) St +
            26 * sL * (H + 2) + 9 * sL := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm sL 9,
        ← Nat.mul_assoc, Nat.mul_comm sL 26]
  have hlcp : sL * lcpWorkBudget B (H + 2) St + 2 * lcpWorkBudget B (H + 2) St +
              2 * lcpWorkBudget B (H + 2) St + (2 * sI) * lcpWorkBudget B (H + 2) St ≤
              (6 * lw + 8) * lcpWorkBudget B (H + 2) St := by
    have h := Nat.mul_le_mul_right (lcpWorkBudget B (H + 2) St) (by dsimp only [lw] at *; omega : sL + 2 + 2 + 2 * sI ≤ 6 * lw + 8)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h; exact h
  have hop : sL * opWorkBudget B (H + 2) St + (2 * B + 10) * opWorkBudget B (H + 2) St +
             12 * opWorkBudget B (H + 2) St + (sI + 18) * opWorkBudget B (H + 2) St ≤
             (4 * lw + 2 * B + 44) * opWorkBudget B (H + 2) St := by
    have h := Nat.mul_le_mul_right (opWorkBudget B (H + 2) St) (by dsimp only [lw] at *; omega : sL + (2 * B + 10) + 12 + (sI + 18) ≤ 4 * lw + 2 * B + 44)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h; exact h
  have hH : 26 * sL * (H + 2) + 52 * (sI - 1) * (H + 2) ≤ 160 * lw * (H + 2) := by
    have h := Nat.mul_le_mul_right (H + 2) (by dsimp only [lw] at *; omega : 26 * sL + 52 * (sI - 1) ≤ 160 * lw)
    rw [Nat.add_mul] at h; exact h
  have hLw : 9 * sL + 15 * sI ≤ 64 * lw + 15 := by dsimp only [lw] at *; omega
  dsimp only [lw] at hlcp hop hH hLw
  rw [h1]; omega

/-- Executable 4-stage online evaluator mirroring Track `66C`'s `evalOnlineFusedFSLPFuel`
    with REAL Okasaki RB `lookupGateCache` & `insertGateCache` + exact `DetLC`/`TopDownLCP`
    node & work accounting! -/
def evalOnlineJumpStage (H : Nat)
    (rec : OnlineFusedState → Nat → (Nat × Nat) → OnlineFusedState × (Nat × Nat) × Nat)
    (st1 : OnlineFusedState) (gid : Nat) (x : Nat × Nat) :
    OnlineFusedState × Option (Nat × Nat) × Nat :=
  let (base, sqS) := st1.sqInfo.getD gid (gid, 0)
  if 2 ≤ sqS ∧ base < gid then
    let (stB, yB, wB) := rec st1 base x
    let nJ := jumpStageNodes stB.B H
    let stJ : OnlineFusedState := { stB with storeLen := stB.storeLen + nJ }
    let wJ := jumpStageWork stB.B H stJ.storeLen
    if sqS ≤ stB.B then
      ({ stJ with totalJumps := stJ.totalJumps + 1 }, some yB, wB + wJ)
    else
      (stJ, none, wB + wJ)
  else
    (st1, none, 0)

def evalOnlineStructStage (H : Nat)
    (rec : OnlineFusedState → Nat → (Nat × Nat) → OnlineFusedState × (Nat × Nat) × Nat)
    (stJ : OnlineFusedState) (jumpOpt : Option (Nat × Nat))
    (gid : Nat) (x : Nat × Nat) :
    OnlineFusedState × (Nat × Nat) × Nat :=
  match jumpOpt with
  | some yJ => (stJ, yJ, 0)
  | none =>
    match stJ.dag.getD gid .id with
    | .id => (stJ, x, 0)
    | .genxPow m =>
      let st' : OnlineFusedState := { stJ with storeLen := stJ.storeLen + structStageNodes stJ.B H }
      (st', (x.1 + m, x.2), structStageWork stJ.B H st'.storeLen)
    | .genXPow m =>
      let st' : OnlineFusedState := { stJ with storeLen := stJ.storeLen + structStageNodes stJ.B H }
      (st', (x.1, x.2 + m), structStageWork stJ.B H st'.storeLen)
    | .lift g =>
      if g < gid then
        if x.1 == 0 then (stJ, x, 0)
        else
          let (stU, yU, wU) := rec stJ g (x.1 - 1, x.2)
          (stU, (yU.1 + 1, yU.2), wU)
      else (stJ, x, 0)
    | .cat u v =>
      if u < gid ∧ v < gid then
        let (stU, yU, wU) := rec stJ u x
        let (stV, yV, wV) := rec stU v yU
        let stC : OnlineFusedState := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
        (stC, yV, wU + wV + structStageWork stV.B H stC.storeLen)
      else (stJ, x, 0)

def evalOnlineInsertStage (H : Nat) (stE : OnlineFusedState) (gid : Nat)
    (x y : Nat × Nat) (wPre : Nat) :
    OnlineFusedState × (Nat × Nat) × Nat :=
  let gcNow := stE.caches.getD gid emptyGateCache
  let cell : CellKey := ⟨x.1, x.2, x.2, y.1⟩
  let (gcNew, dMerges, sIns) := insertGateCache stE.useCoalesce gcNow false 0 0 cell
  let stLenNew := stE.storeLen + insertStageNodes stE.B H sIns
  let wIns := insertStageWork stE.B H stLenNew sIns
  let stOut : OnlineFusedState :=
    { stE with
      caches := stE.caches.set gid gcNew,
      storeLen := stLenNew,
      totalCalls := stE.totalCalls + 1,
      totalMisses := stE.totalMisses + 1,
      totalMerges := stE.totalMerges + dMerges }
  (stOut, y, wPre + wIns)

def evalOnlineFusedFSLPFuel (H : Nat) :
    Nat → OnlineFusedState → Nat → (Nat × Nat) → OnlineFusedState × (Nat × Nat) × Nat
  | 0, st, _, x => (st, x, 0)
  | fuel + 1, st, gid, x =>
    match lookupGateCache (st.caches.getD gid emptyGateCache) x.1 x.2 with
    | (isHit, sScan) =>
      let stLen1 := st.storeLen + lookupStageNodes st.B H sScan
      let wScan := lookupStageWork st.B H stLen1 sScan
      let st1 : OnlineFusedState := { st with storeLen := stLen1 }
      if isHit then
        let stHit : OnlineFusedState :=
          { st1 with totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1 }
        (stHit, x, wScan)
      else
        let jRes := evalOnlineJumpStage H (evalOnlineFusedFSLPFuel H fuel) st1 gid x
        let eRes := evalOnlineStructStage H (evalOnlineFusedFSLPFuel H fuel) jRes.1 jRes.2.1 gid x
        evalOnlineInsertStage H eRes.1 gid x eRes.2.1 (wScan + jRes.2.2 + eRes.2.2)

/-- Executable zero-oracle online evaluator `evalOnlineFusedFSLPAux`! -/
def evalOnlineFusedFSLPAux (H : Nat) (st : OnlineFusedState) (gid : Nat) (x : Nat × Nat) :
    OnlineFusedState × (Nat × Nat) × Nat :=
  evalOnlineFusedFSLPFuel H (gid + 1) st gid x

theorem evalOnlineJumpStage_congr (H : Nat)
    (rec1 rec2 : OnlineFusedState → Nat → (Nat × Nat) → OnlineFusedState × (Nat × Nat) × Nat)
    (st1 : OnlineFusedState) (gid : Nat) (x : Nat × Nat)
    (hrec : ∀ g' < gid, ∀ st' x', rec1 st' g' x' = rec2 st' g' x') :
    evalOnlineJumpStage H rec1 st1 gid x = evalOnlineJumpStage H rec2 st1 gid x := by
  unfold evalOnlineJumpStage; dsimp only
  by_cases hsq : 2 ≤ (st1.sqInfo.getD gid (gid, 0)).2 ∧ (st1.sqInfo.getD gid (gid, 0)).1 < gid
  · rw [if_pos hsq, if_pos hsq, hrec _ hsq.2 st1 x]
  · rw [if_neg hsq, if_neg hsq]

theorem evalOnlineStructStage_congr (H : Nat)
    (rec1 rec2 : OnlineFusedState → Nat → (Nat × Nat) → OnlineFusedState × (Nat × Nat) × Nat)
    (stJ : OnlineFusedState) (jOpt : Option (Nat × Nat)) (gid : Nat) (x : Nat × Nat)
    (hrec : ∀ g' < gid, ∀ st' x', rec1 st' g' x' = rec2 st' g' x') :
    evalOnlineStructStage H rec1 stJ jOpt gid x = evalOnlineStructStage H rec2 stJ jOpt gid x := by
  unfold evalOnlineStructStage
  cases jOpt with
  | some _ => rfl
  | none =>
    dsimp only
    cases stJ.dag.getD gid .id with
    | id | genxPow _ | genXPow _ => rfl
    | lift u =>
      dsimp only
      by_cases hu : u < gid
      · rw [if_pos hu, if_pos hu]
        by_cases hx0 : (x.1 == 0) = true
        · rw [if_pos hx0, if_pos hx0]
        · rw [if_neg hx0, if_neg hx0, hrec u hu stJ (x.1 - 1, x.2)]
      · rw [if_neg hu, if_neg hu]
    | cat u v =>
      dsimp only
      by_cases huv : u < gid ∧ v < gid
      · rw [if_pos huv, if_pos huv, hrec u huv.1 stJ x]
        rcases rec2 stJ u x with ⟨stU, yU, wU⟩
        dsimp only; rw [hrec v huv.2 stU yU]
      · rw [if_neg huv, if_neg huv]

theorem evalOnlineFusedFSLPFuel_eq (H gid : Nat) :
    ∀ (f1 f2 : Nat) (st : OnlineFusedState) (x : Nat × Nat),
      gid < f1 → gid < f2 →
      evalOnlineFusedFSLPFuel H f1 st gid x = evalOnlineFusedFSLPFuel H f2 st gid x := by
  induction gid using nat_strong_ind with | step g ih =>
  intro f1 f2 st x hf1 hf2
  cases f1 with
  | zero => exact False.elim (Nat.not_lt_zero _ hf1)
  | succ k1 =>
    cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ hf2)
    | succ k2 =>
      unfold evalOnlineFusedFSLPFuel
      cases hlu : lookupGateCache (st.caches.getD g emptyGateCache) x.1 x.2 with
      | mk isHit sScan =>
        dsimp only
        by_cases hh : isHit = true
        · rw [if_pos hh, if_pos hh]
        · rw [if_neg hh, if_neg hh]
          have hrec : ∀ g' < g, ∀ st' x',
              evalOnlineFusedFSLPFuel H k1 st' g' x' = evalOnlineFusedFSLPFuel H k2 st' g' x' :=
            fun g' hg' st' x' => ih g' hg' k1 k2 st' x' (by omega) (by omega)
          rw [evalOnlineJumpStage_congr H _ _ _ g x hrec]
          rcases evalOnlineJumpStage H (evalOnlineFusedFSLPFuel H k2) _ g x with ⟨stJ, jOpt, wJ⟩
          dsimp only
          rw [evalOnlineStructStage_congr H _ _ stJ jOpt g x hrec]

theorem evalOnlineFusedFSLPAux_eq (H : Nat) (st : OnlineFusedState) (gid : Nat) (x : Nat × Nat) :
    evalOnlineFusedFSLPAux H st gid x =
      match lookupGateCache (st.caches.getD gid emptyGateCache) x.1 x.2 with
      | (isHit, sScan) =>
        let stLen1 := st.storeLen + lookupStageNodes st.B H sScan
        let wScan := lookupStageWork st.B H stLen1 sScan
        let st1 : OnlineFusedState := { st with storeLen := stLen1 }
        if isHit then
          ({ st1 with totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1 }, x, wScan)
        else
          let jRes := evalOnlineJumpStage H (evalOnlineFusedFSLPAux H) st1 gid x
          let eRes := evalOnlineStructStage H (evalOnlineFusedFSLPAux H) jRes.1 jRes.2.1 gid x
          evalOnlineInsertStage H eRes.1 gid x eRes.2.1 (wScan + jRes.2.2 + eRes.2.2) := by
  unfold evalOnlineFusedFSLPAux
  conv => lhs; unfold evalOnlineFusedFSLPFuel
  cases hlu : lookupGateCache (st.caches.getD gid emptyGateCache) x.1 x.2 with
  | mk isHit sScan =>
    dsimp only
    by_cases hh : isHit = true
    · rw [if_pos hh, if_pos hh]
    · rw [if_neg hh, if_neg hh]
      have hrec : ∀ g' < gid, ∀ st' x',
          evalOnlineFusedFSLPFuel H gid st' g' x' = evalOnlineFusedFSLPFuel H (g' + 1) st' g' x' :=
        fun g' hg' st' x' => evalOnlineFusedFSLPFuel_eq H g' gid (g' + 1) st' x' hg' (Nat.lt_succ_self g')
      rw [evalOnlineJumpStage_congr H _ _ _ gid x hrec]
      rcases evalOnlineJumpStage H (fun st' g' x' => evalOnlineFusedFSLPFuel H (g' + 1) st' g' x') _ gid x with ⟨stJ, jOpt, wJ⟩
      dsimp only
      rw [evalOnlineStructStage_congr H _ _ stJ jOpt gid x hrec]

/-- **PURE COUNTER MONOTONICITY & EXACT `totalCalls ≤ 1 + 3 · ΔM_total` AMORTIZATION** (ZERO `W_cap` hypothesis!):
    Proves by strong induction on `gid` that EVERY call to `evalOnlineFusedFSLPAux` preserves
    `OnlineCacheConservation` (Okasaki RB balance + `misses = entries + merges` on every gate),
    monotonically grows `storeLen`, every gate's `misses`, `maxGateMisses`, `totalCalls`, `totalMisses`,
    and `totalMerges`, AND satisfies the exact call-count amortization law
    `res.1.totalCalls - st.totalCalls ≤ 1 + 3 * (res.1.totalMisses - st.totalMisses)`! -/
theorem evalOnlineFusedFSLPAux_monotone_counters (H gid : Nat) :
    ∀ (st : OnlineFusedState) (x : Nat × Nat),
      gid < st.dag.length →
      OnlineCacheConservation st →
      let res := evalOnlineFusedFSLPAux H st gid x
      res.1.B = st.B ∧
      res.1.useCoalesce = st.useCoalesce ∧
      res.1.dag = st.dag ∧
      OnlineCacheConservation res.1 ∧
      (∀ i < st.caches.length, (st.caches.getD i emptyGateCache).misses ≤ (res.1.caches.getD i emptyGateCache).misses) ∧
      maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧
      st.storeLen ≤ res.1.storeLen ∧
      st.totalCalls + 1 ≤ res.1.totalCalls ∧
      st.totalMisses ≤ res.1.totalMisses ∧
      st.totalMerges ≤ res.1.totalMerges ∧
      res.1.totalCalls - st.totalCalls ≤ 1 + 3 * (res.1.totalMisses - st.totalMisses) := by
  induction gid using nat_strong_ind with | step g ih =>
  intro st x hg hcons
  rw [evalOnlineFusedFSLPAux_eq]
  cases hlu : lookupGateCache (st.caches.getD g emptyGateCache) x.1 x.2 with
  | mk isHit sScan =>
  dsimp only
  let stLen1 := st.storeLen + lookupStageNodes st.B H sScan
  let st1 : OnlineFusedState := { st with storeLen := stLen1 }
  by_cases hh : isHit = true
  · rw [if_pos hh]; dsimp only
    exact ⟨rfl, rfl, rfl, hcons, fun _ _ => Nat.le_refl _, Nat.le_refl _, by omega,
           by omega, Nat.le_refl _, Nat.le_refl _, by omega⟩
  · rw [if_neg hh]
    have hcons1 : OnlineCacheConservation st1 := hcons
    -- Stage 2 (Jump): ≤ 1 recursive call on `base < g`
    have hJ :
        let jRes := evalOnlineJumpStage H (evalOnlineFusedFSLPAux H) st1 g x
        jRes.1.B = st.B ∧ jRes.1.useCoalesce = st.useCoalesce ∧ jRes.1.dag = st.dag ∧
        OnlineCacheConservation jRes.1 ∧
        (∀ i < st.caches.length, (st.caches.getD i emptyGateCache).misses ≤ (jRes.1.caches.getD i emptyGateCache).misses) ∧
        maxGateMisses st.caches ≤ maxGateMisses jRes.1.caches ∧
        st1.storeLen ≤ jRes.1.storeLen ∧
        st.totalCalls ≤ jRes.1.totalCalls ∧
        st.totalMisses ≤ jRes.1.totalMisses ∧
        st.totalMerges ≤ jRes.1.totalMerges ∧
        jRes.1.totalCalls - st.totalCalls ≤ 1 + 3 * (jRes.1.totalMisses - st.totalMisses) := by
      unfold evalOnlineJumpStage; dsimp only
      by_cases hsq : 2 ≤ (st1.sqInfo.getD g (g, 0)).2 ∧ (st1.sqInfo.getD g (g, 0)).1 < g
      · rw [if_pos hsq]
        have hB := ih (st1.sqInfo.getD g (g, 0)).1 hsq.2 st1 x (Nat.lt_trans hsq.2 hg) hcons1
        rcases cb : evalOnlineFusedFSLPAux H st1 (st1.sqInfo.getD g (g, 0)).1 x with ⟨stB, yB, wB⟩
        rw [cb] at hB; dsimp only at hB ⊢
        rcases hB with ⟨hB1, hC1, hD1, hconsB, hptB, hmxB, hslB, htcB, htmB, htmgB, hamB⟩
        have htc1 : st1.totalCalls = st.totalCalls := rfl
        have htm1 : st1.totalMisses = st.totalMisses := rfl
        rw [htc1] at htcB hamB
        rw [htm1] at htmB hamB
        by_cases hle : (st1.sqInfo.getD g (g, 0)).2 ≤ stB.B
        · rw [if_pos hle]; dsimp only
          exact ⟨hB1, hC1, hD1, hconsB, hptB, hmxB, by omega, by omega, htmB, htmgB, hamB⟩
        · rw [if_neg hle]; dsimp only
          exact ⟨hB1, hC1, hD1, hconsB, hptB, hmxB, by omega, by omega, htmB, htmgB, hamB⟩
      · rw [if_neg hsq]; dsimp only
        exact ⟨rfl, rfl, rfl, hcons1, fun _ _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
               Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only [st1]; omega⟩
    rcases cj : evalOnlineJumpStage H (evalOnlineFusedFSLPAux H) st1 g x with ⟨stJ, jOpt, wJ⟩
    rw [cj] at hJ; dsimp only at hJ ⊢
    rcases hJ with ⟨hBJ, hCJ, hDJ, hconsJ, hptJ, hmxJ, hslJ, htcJ, htmJ, htmgJ, hamJ⟩
    -- Stage 3 (Struct): ≤ 2 recursive calls on `u, v < g`
    have hE :
        let eRes := evalOnlineStructStage H (evalOnlineFusedFSLPAux H) stJ jOpt g x
        eRes.1.B = st.B ∧ eRes.1.useCoalesce = st.useCoalesce ∧ eRes.1.dag = st.dag ∧
        OnlineCacheConservation eRes.1 ∧
        (∀ i < stJ.caches.length, (stJ.caches.getD i emptyGateCache).misses ≤ (eRes.1.caches.getD i emptyGateCache).misses) ∧
        maxGateMisses stJ.caches ≤ maxGateMisses eRes.1.caches ∧
        stJ.storeLen ≤ eRes.1.storeLen ∧
        stJ.totalCalls ≤ eRes.1.totalCalls ∧
        stJ.totalMisses ≤ eRes.1.totalMisses ∧
        stJ.totalMerges ≤ eRes.1.totalMerges ∧
        eRes.1.totalCalls - stJ.totalCalls ≤ 2 + 3 * (eRes.1.totalMisses - stJ.totalMisses) := by
      unfold evalOnlineStructStage
      cases jOpt with
      | some _ =>
        dsimp only
        exact ⟨hBJ, hCJ, hDJ, hconsJ, fun _ _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
               Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
      | none =>
        dsimp only
        cases stJ.dag.getD g .id with
        | id =>
          dsimp only
          exact ⟨hBJ, hCJ, hDJ, hconsJ, fun _ _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
                 Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
        | genxPow _ | genXPow _ =>
          dsimp only
          exact ⟨hBJ, hCJ, hDJ, hconsJ, fun _ _ => Nat.le_refl _, Nat.le_refl _, by omega,
                 Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
        | lift u =>
          dsimp only
          by_cases hu : u < g
          · rw [if_pos hu]
            by_cases hx0 : (x.1 == 0) = true
            · rw [if_pos hx0]; dsimp only
              exact ⟨hBJ, hCJ, hDJ, hconsJ, fun _ _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
                     Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
            · rw [if_neg hx0]; dsimp only
              have hU := ih u hu stJ (x.1 - 1, x.2) (by rw [hDJ]; exact Nat.lt_trans hu hg) hconsJ
              rcases cu : evalOnlineFusedFSLPAux H stJ u (x.1 - 1, x.2) with ⟨stU, yU, wU⟩
              rw [cu] at hU; dsimp only at hU ⊢
              exact ⟨hU.1.trans hBJ, hU.2.1.trans hCJ, hU.2.2.1.trans hDJ, hU.2.2.2.1, hU.2.2.2.2.1,
                     hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1, by omega, hU.2.2.2.2.2.2.2.2.1,
                     hU.2.2.2.2.2.2.2.2.2.1, by omega⟩
          · rw [if_neg hu]; dsimp only
            exact ⟨hBJ, hCJ, hDJ, hconsJ, fun _ _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
                   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
        | cat u v =>
          dsimp only
          by_cases huv : u < g ∧ v < g
          · rw [if_pos huv]; dsimp only
            have hU := ih u huv.1 stJ x (by rw [hDJ]; exact Nat.lt_trans huv.1 hg) hconsJ
            rcases cu : evalOnlineFusedFSLPAux H stJ u x with ⟨stU, yU, wU⟩
            rw [cu] at hU; dsimp only at hU ⊢
            rcases hU with ⟨hBU, hCU, hDU, hconsU, hptU, hmxU, hslU, htcU, htmU, htmgU, hamU⟩
            have hV := ih v huv.2 stU yU (by rw [hDU, hDJ]; exact Nat.lt_trans huv.2 hg) hconsU
            rcases cv : evalOnlineFusedFSLPAux H stU v yU with ⟨stV, yV, wV⟩
            rw [cv] at hV; dsimp only at hV ⊢
            rcases hV with ⟨hBV, hCV, hDV, hconsV, hptV, hmxV, hslV, htcV, htmV, htmgV, hamV⟩
            have hclU : stU.caches.length = stJ.caches.length := by rw [hconsU.1, hDU, ← hconsJ.1]
            exact ⟨hBV.trans (hBU.trans hBJ), hCV.trans (hCU.trans hCJ), hDV.trans (hDU.trans hDJ), hconsV,
                   fun i hi => Nat.le_trans (hptU i hi) (hptV i (by omega)),
                   Nat.le_trans hmxU hmxV, by omega, by omega, by omega, by omega, by omega⟩
          · rw [if_neg huv]; dsimp only
            exact ⟨hBJ, hCJ, hDJ, hconsJ, fun _ _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
                   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
    rcases ce : evalOnlineStructStage H (evalOnlineFusedFSLPAux H) stJ jOpt g x with ⟨stE, yE, wE⟩
    rw [ce] at hE; dsimp only at hE ⊢
    rcases hE with ⟨hBE, hCE, hDE, hconsE, hptE, hmxE, hslE, htcE, htmE, htmgE, hamE⟩
    -- Stage 4 (Insert): +1 call, +1 miss, preserves conservation + RB balance!
    unfold evalOnlineInsertStage; dsimp only
    have hgE : g < stE.caches.length := by rw [hconsE.1, hDE]; exact hg
    have hbalE : GateCacheBalanced (stE.caches.getD g emptyGateCache) := (hconsE.2.1 g hgE).1
    have hins := insertGateCache_spec stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0
      ⟨x.1, x.2, x.2, yE.1⟩ (gateCacheEntries (stE.caches.getD g emptyGateCache)) hbalE (Nat.le_refl _)
    rcases ci : insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0 ⟨x.1, x.2, x.2, yE.1⟩ with ⟨gcN, dm, sI⟩
    rw [ci] at hins; dsimp only at hins
    have hconsOut : OnlineCacheConservation
        { stE with
          caches := stE.caches.set g gcN,
          storeLen := stE.storeLen + insertStageNodes stE.B H sI,
          totalCalls := stE.totalCalls + 1,
          totalMisses := stE.totalMisses + 1,
          totalMerges := stE.totalMerges + dm } := by
      refine ⟨by simp [hconsE.1], ?_, ?_, ?_⟩
      · intro i hi; simp only [List.length_set] at hi
        by_cases hig : i = g
        · subst hig; rw [list_set_getD_self _ _ _ _ hgE]
          have h0 := (hconsE.2.1 i hgE).2
          exact ⟨hins.1, by omega⟩
        · rw [list_set_getD_ne _ _ _ _ _ hig]; exact hconsE.2.1 i hi
      · rw [sumGateMisses_set_succ _ _ _ hgE hins.2.1, hconsE.2.2.1]
      · rw [sumGateMerges_set_add _ _ dm _ hgE hins.2.2.1, hconsE.2.2.2]
    have hptI : ∀ i < stE.caches.length,
        (stE.caches.getD i emptyGateCache).misses ≤ ((stE.caches.set g gcN).getD i emptyGateCache).misses := by
      intro i hi
      by_cases hig : i = g
      · subst hig; rw [list_set_getD_self _ _ _ _ hgE]; omega
      · rw [list_set_getD_ne _ _ _ _ _ hig]; exact Nat.le_refl _
    have hmxI : maxGateMisses stE.caches ≤ maxGateMisses (stE.caches.set g gcN) :=
      maxGateMisses_mono_pointwise stE.caches (stE.caches.set g gcN) (by simp) hptI
    have hclJ : stJ.caches.length = st.caches.length := by rw [hconsJ.1, hDJ, ← hcons.1]
    have hclE : stE.caches.length = st.caches.length := by rw [hconsE.1, hDE, ← hcons.1]
    have hsl1 : st1.storeLen = st.storeLen + lookupStageNodes st.B H sScan := rfl
    refine ⟨hBE, hCE, hDE, hconsOut,
            fun i hi => Nat.le_trans (hptJ i hi) (Nat.le_trans (hptE i (by omega)) (hptI i (by omega))),
            Nat.le_trans hmxJ (Nat.le_trans hmxE hmxI),
            by omega,
            by omega, by omega, by omega, by omega⟩


/-- Helper: extract per-gate `gateCacheEntries ≤ W_cap` from `OnlineCacheConservation` & `maxGateMisses ≤ W_cap`. -/
theorem gateCacheEntries_le_W_of_max {st : OnlineFusedState} {g W_cap : Nat}
    (hcons : OnlineCacheConservation st) (hg : g < st.dag.length) (hW : maxGateMisses st.caches ≤ W_cap) :
    gateCacheEntries (st.caches.getD g emptyGateCache) ≤ W_cap := by
  have hlt : g < st.caches.length := by rw [hcons.1]; exact hg
  have he : gateCacheEntries (st.caches.getD g emptyGateCache) ≤ (st.caches.getD g emptyGateCache).misses := by
    have h0 := (hcons.2.1 g hlt).2; omega
  exact Nat.le_trans he (Nat.le_trans (getD_misses_le_maxGateMisses st.caches g) hW)

/-- **PER-EVALUATION NODE & `O(log(W + 2))` WORK THEOREM** (by strong induction on `gid`!):
    Propagates `maxGateMisses ≤ W_cap` cleanly using `evalOnlineFusedFSLPAux_monotone_counters`,
    proving exact `storeLen` & `ramWork` bounds via `four_stage_nodes_le_oneCall` and
    `four_stage_work_le_oneCall`! -/
theorem evalOnlineFusedFSLPAux_amortized_work (H W_cap gid : Nat) :
    ∀ (st : OnlineFusedState) (x : Nat × Nat),
      gid < st.dag.length →
      OnlineCacheConservation st →
      maxGateMisses (evalOnlineFusedFSLPAux H st gid x).1.caches ≤ W_cap →
      let res := evalOnlineFusedFSLPAux H st gid x
      res.1.storeLen ≤ st.storeLen + (res.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧
      res.2.2 ≤ (res.1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap res.1.storeLen := by
  induction gid using nat_strong_ind with | step g ih =>
  intro st x hg hcons hWfin
  have hglt : g < st.caches.length := by rw [hcons.1]; exact hg
  have hbalG : GateCacheBalanced (st.caches.getD g emptyGateCache) := (hcons.2.1 g hglt).1
  have hMonoAll := evalOnlineFusedFSLPAux_monotone_counters H g st x hg hcons
  have hWst : maxGateMisses st.caches ≤ W_cap := Nat.le_trans hMonoAll.2.2.2.2.2.1 hWfin
  have hWg : gateCacheEntries (st.caches.getD g emptyGateCache) ≤ W_cap :=
    gateCacheEntries_le_W_of_max hcons hg hWst
  rw [evalOnlineFusedFSLPAux_eq] at hWfin ⊢
  cases hlu : lookupGateCache (st.caches.getD g emptyGateCache) x.1 x.2 with
  | mk isHit sScan =>
  rw [hlu] at hWfin; dsimp only at hWfin ⊢
  have hsScan : sScan ≤ 2 * (natLog2 (W_cap + 1) + 1) := by
    have h := lookupGateCache_steps_le (st.caches.getD g emptyGateCache) x.1 x.2 W_cap hbalG hWg
    rw [hlu] at h; dsimp only at h; omega
  let stLen1 := st.storeLen + lookupStageNodes st.B H sScan
  let wScan := lookupStageWork st.B H stLen1 sScan
  let st1 : OnlineFusedState := { st with storeLen := stLen1 }
  by_cases hh : isHit = true
  · rw [if_pos hh]; dsimp only
    have hN1 := four_stage_nodes_le_oneCall st.B H W_cap sScan 1 hsScan (by omega)
    have hW1 := four_stage_work_le_oneCall st.B H W_cap (st.storeLen + lookupStageNodes st.B H sScan) sScan 1 hsScan (by omega)
    have h1 : st.totalCalls + 1 - st.totalCalls = 1 := by omega
    rw [h1, Nat.one_mul, Nat.one_mul]
    exact ⟨by omega, by omega⟩
  · rw [if_neg hh] at hWfin ⊢
    have hcons1 : OnlineCacheConservation st1 := hcons
    -- First obtain counter monotonicity of Stage 2 (Jump)
    have hJm :
        let jRes := evalOnlineJumpStage H (evalOnlineFusedFSLPAux H) st1 g x
        jRes.1.B = st.B ∧ jRes.1.dag = st.dag ∧ OnlineCacheConservation jRes.1 ∧
        maxGateMisses st.caches ≤ maxGateMisses jRes.1.caches ∧
        st1.storeLen ≤ jRes.1.storeLen ∧ st.totalCalls ≤ jRes.1.totalCalls := by
      unfold evalOnlineJumpStage; dsimp only
      by_cases hsq : 2 ≤ (st1.sqInfo.getD g (g, 0)).2 ∧ (st1.sqInfo.getD g (g, 0)).1 < g
      · rw [if_pos hsq]
        have hB := evalOnlineFusedFSLPAux_monotone_counters H (st1.sqInfo.getD g (g, 0)).1 st1 x (Nat.lt_trans hsq.2 hg) hcons1
        rcases cb : evalOnlineFusedFSLPAux H st1 (st1.sqInfo.getD g (g, 0)).1 x with ⟨stB, yB, wB⟩
        rw [cb] at hB; dsimp only at hB ⊢
        rcases hB with ⟨hB1, _, hD1, hconsB, _, hmxB, hslB, htcB, _, _, _⟩
        have htc1 : st1.totalCalls = st.totalCalls := rfl
        rw [htc1] at htcB
        by_cases hle : (st1.sqInfo.getD g (g, 0)).2 ≤ stB.B
        · rw [if_pos hle]; dsimp only
          exact ⟨hB1, hD1, hconsB, hmxB, by omega, by omega⟩
        · rw [if_neg hle]; dsimp only
          exact ⟨hB1, hD1, hconsB, hmxB, by omega, by omega⟩
      · rw [if_neg hsq]; dsimp only
        exact ⟨rfl, rfl, hcons1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    rcases cj : evalOnlineJumpStage H (evalOnlineFusedFSLPAux H) st1 g x with ⟨stJ, jOpt, wJ⟩
    rw [cj] at hJm hWfin; dsimp only at hJm hWfin ⊢
    rcases hJm with ⟨hBJ, hDJ, hconsJ, hmxJ, hslJ, htcJ⟩
    -- Next obtain counter monotonicity of Stage 3 (Struct)
    have hEm :
        let eRes := evalOnlineStructStage H (evalOnlineFusedFSLPAux H) stJ jOpt g x
        eRes.1.B = st.B ∧ eRes.1.dag = st.dag ∧ OnlineCacheConservation eRes.1 ∧
        maxGateMisses stJ.caches ≤ maxGateMisses eRes.1.caches ∧
        stJ.storeLen ≤ eRes.1.storeLen ∧ stJ.totalCalls ≤ eRes.1.totalCalls := by
      unfold evalOnlineStructStage
      cases jOpt with
      | some _ => exact ⟨hBJ, hDJ, hconsJ, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      | none =>
        dsimp only
        cases stJ.dag.getD g .id with
        | id => exact ⟨hBJ, hDJ, hconsJ, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
        | genxPow _ | genXPow _ =>
          dsimp only
          exact ⟨hBJ, hDJ, hconsJ, Nat.le_refl _, by omega, Nat.le_refl _⟩
        | lift u =>
          dsimp only
          by_cases hu : u < g
          · rw [if_pos hu]
            by_cases hx0 : (x.1 == 0) = true
            · rw [if_pos hx0]; exact ⟨hBJ, hDJ, hconsJ, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
            · rw [if_neg hx0]
              have hU := evalOnlineFusedFSLPAux_monotone_counters H u stJ (x.1 - 1, x.2) (by rw [hDJ]; exact Nat.lt_trans hu hg) hconsJ
              rcases cu : evalOnlineFusedFSLPAux H stJ u (x.1 - 1, x.2) with ⟨stU, yU, wU⟩
              rw [cu] at hU; dsimp only at hU ⊢
              rcases hU with ⟨hBU, _, hDU, hconsU, _, hmxU, hslU, htcU, _, _, _⟩
              exact ⟨hBU.trans hBJ, hDU.trans hDJ, hconsU, hmxU, hslU, by omega⟩
          · rw [if_neg hu]; exact ⟨hBJ, hDJ, hconsJ, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
        | cat u v =>
          dsimp only
          by_cases huv : u < g ∧ v < g
          · rw [if_pos huv]
            have hU := evalOnlineFusedFSLPAux_monotone_counters H u stJ x (by rw [hDJ]; exact Nat.lt_trans huv.1 hg) hconsJ
            rcases cu : evalOnlineFusedFSLPAux H stJ u x with ⟨stU, yU, wU⟩
            rw [cu] at hU; dsimp only at hU ⊢
            have hV := evalOnlineFusedFSLPAux_monotone_counters H v stU yU (by rw [hU.2.2.1, hDJ]; exact Nat.lt_trans huv.2 hg) hU.2.2.2.1
            rcases cv : evalOnlineFusedFSLPAux H stU v yU with ⟨stV, yV, wV⟩
            rw [cv] at hV; dsimp only at hV ⊢
            exact ⟨hV.1.trans (hU.1.trans hBJ), hV.2.2.1.trans (hU.2.2.1.trans hDJ), hV.2.2.2.1,
                   Nat.le_trans hU.2.2.2.2.2.1 hV.2.2.2.2.2.1, by omega, by omega⟩
          · rw [if_neg huv]; exact ⟨hBJ, hDJ, hconsJ, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    rcases ce : evalOnlineStructStage H (evalOnlineFusedFSLPAux H) stJ jOpt g x with ⟨stE, yE, wE⟩
    rw [ce] at hEm hWfin; dsimp only at hEm hWfin ⊢
    rcases hEm with ⟨hBE, hDE, hconsE, hmxE, hslE, htcE⟩
    -- Back-propagate W_cap through Insert -> Struct -> Jump!
    unfold evalOnlineInsertStage at hWfin ⊢; dsimp only at hWfin ⊢
    have hgE : g < stE.caches.length := by rw [hconsE.1, hDE]; exact hg
    have hbalE : GateCacheBalanced (stE.caches.getD g emptyGateCache) := (hconsE.2.1 g hgE).1
    have hmxI : maxGateMisses stE.caches ≤ maxGateMisses (stE.caches.set g (insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0 ⟨x.1, x.2, x.2, yE.1⟩).1) := by
      have hins0 := insertGateCache_spec stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0
        ⟨x.1, x.2, x.2, yE.1⟩ (gateCacheEntries (stE.caches.getD g emptyGateCache)) hbalE (Nat.le_refl _)
      rcases ci : insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0 ⟨x.1, x.2, x.2, yE.1⟩ with ⟨gcN, dm, sI⟩
      rw [ci] at hins0; dsimp only at hins0 ⊢
      refine maxGateMisses_mono_pointwise stE.caches (stE.caches.set g gcN) (by simp) (fun i hi => ?_)
      by_cases hig : i = g
      · subst hig; rw [list_set_getD_self _ _ _ _ hgE]; omega
      · rw [list_set_getD_ne _ _ _ _ _ hig]; exact Nat.le_refl _
    have hWE : maxGateMisses stE.caches ≤ W_cap := Nat.le_trans hmxI hWfin
    have hWJ : maxGateMisses stJ.caches ≤ W_cap := Nat.le_trans hmxE hWE
    have hWgE : gateCacheEntries (stE.caches.getD g emptyGateCache) ≤ W_cap :=
      gateCacheEntries_le_W_of_max hconsE (by rw [hDE]; exact hg) hWE
    have hins := insertGateCache_spec stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0
      ⟨x.1, x.2, x.2, yE.1⟩ W_cap hbalE hWgE
    rcases ci : insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) false 0 0 ⟨x.1, x.2, x.2, yE.1⟩ with ⟨gcN, dm, sI⟩
    rw [ci] at hins; dsimp only at hins ⊢
    have hsI : sI ≤ 2 * (natLog2 (W_cap + 1) + 1) + 1 := by omega
    -- Now invoke ih on Stage 2 (Jump)
    have hJw :
        stJ.storeLen ≤ stLen1 + (stJ.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + jumpStageNodes st.B H ∧
        wJ ≤ (stJ.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stJ.storeLen + jumpStageWork st.B H stJ.storeLen := by
      unfold evalOnlineJumpStage at cj; dsimp only at cj
      by_cases hsq : 2 ≤ (st1.sqInfo.getD g (g, 0)).2 ∧ (st1.sqInfo.getD g (g, 0)).1 < g
      · rw [if_pos hsq] at cj
        let base := (st1.sqInfo.getD g (g, 0)).1
        let sqS := (st1.sqInfo.getD g (g, 0)).2
        have hBm := evalOnlineFusedFSLPAux_monotone_counters H base st1 x (Nat.lt_trans hsq.2 hg) hcons1
        rcases cb : evalOnlineFusedFSLPAux H st1 base x with ⟨stB, yB, wB⟩
        rw [cb] at cj hBm; dsimp only at cj hBm
        have hWB : maxGateMisses stB.caches ≤ W_cap := by
          by_cases hle : sqS ≤ stB.B
          · rw [if_pos hle] at cj; cases cj; exact hWJ
          · rw [if_neg hle] at cj; cases cj; exact hWJ
        have hBw := ih base hsq.2 st1 x (Nat.lt_trans hsq.2 hg) hcons1 (by rw [cb]; exact hWB)
        rw [cb] at hBw; dsimp only at hBw
        have h1sl : st1.storeLen = stLen1 := rfl
        have h1tc : st1.totalCalls = st.totalCalls := rfl
        have h1B : st1.B = st.B := rfl
        rw [h1sl, h1tc, h1B] at hBw
        have hBmB : stB.B = st.B := hBm.1
        have hwm := Nat.mul_le_mul_left (stB.totalCalls - st.totalCalls)
          (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (show stB.storeLen ≤ stB.storeLen + jumpStageNodes stB.B H by omega))
        by_cases hle : sqS ≤ stB.B
        · rw [if_pos hle] at cj; cases cj; dsimp only; rw [hBmB] at hwm ⊢
          exact ⟨Nat.add_le_add_right hBw.1 _, Nat.add_le_add_right (Nat.le_trans hBw.2 hwm) _⟩
        · rw [if_neg hle] at cj; cases cj; dsimp only; rw [hBmB] at hwm ⊢
          exact ⟨Nat.add_le_add_right hBw.1 _, Nat.add_le_add_right (Nat.le_trans hBw.2 hwm) _⟩
      · rw [if_neg hsq] at cj; cases cj; exact ⟨by dsimp only [st1]; omega, by omega⟩
    -- Now invoke ih on Stage 3 (Struct)
    have hEw :
        stE.storeLen ≤ stJ.storeLen + (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap + structStageNodes st.B H ∧
        wE ≤ (stE.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stE.storeLen + structStageWork st.B H stE.storeLen := by
      unfold evalOnlineStructStage at ce
      cases jOpt with
      | some _ => cases ce; exact ⟨by omega, by omega⟩
      | none =>
        dsimp only at ce
        cases hget : stJ.dag.getD g .id with
        | id => rw [hget] at ce; cases ce; exact ⟨by omega, by omega⟩
        | genxPow _ | genXPow _ =>
          rw [hget] at ce; cases ce; dsimp only; rw [hBJ]; exact ⟨by omega, by omega⟩
        | lift u =>
          rw [hget] at ce; dsimp only at ce
          by_cases hu : u < g
          · rw [if_pos hu] at ce
            by_cases hx0 : (x.1 == 0) = true
            · rw [if_pos hx0] at ce; cases ce; exact ⟨by omega, by omega⟩
            · rw [if_neg hx0] at ce
              rcases cu : evalOnlineFusedFSLPAux H stJ u (x.1 - 1, x.2) with ⟨stU, yU, wU⟩
              rw [cu] at ce; dsimp only at ce; cases ce
              have hUw := ih u hu stJ (x.1 - 1, x.2) (by rw [hDJ]; exact Nat.lt_trans hu hg) hconsJ (by rw [cu]; exact hWE)
              rw [cu] at hUw; dsimp only at hUw; rw [hBJ] at hUw
              rcases hUw with ⟨hUw1, hUw2⟩
              exact ⟨by omega, by omega⟩
          · rw [if_neg hu] at ce; cases ce; exact ⟨by omega, by omega⟩
        | cat u v =>
          rw [hget] at ce; dsimp only at ce
          by_cases huv : u < g ∧ v < g
          · rw [if_pos huv] at ce
            have hUm := evalOnlineFusedFSLPAux_monotone_counters H u stJ x (by rw [hDJ]; exact Nat.lt_trans huv.1 hg) hconsJ
            rcases cu : evalOnlineFusedFSLPAux H stJ u x with ⟨stU, yU, wU⟩
            rw [cu] at ce hUm; dsimp only at ce hUm
            have hVm := evalOnlineFusedFSLPAux_monotone_counters H v stU yU (by rw [hUm.2.2.1, hDJ]; exact Nat.lt_trans huv.2 hg) hUm.2.2.2.1
            rcases cv : evalOnlineFusedFSLPAux H stU v yU with ⟨stV, yV, wV⟩
            rw [cv] at ce hVm; cases ce; dsimp only at hVm hWE ⊢
            have hWV : maxGateMisses stV.caches ≤ W_cap := hWE
            have hWU : maxGateMisses stU.caches ≤ W_cap := Nat.le_trans hVm.2.2.2.2.2.1 hWV
            have hUw := ih u huv.1 stJ x (by rw [hDJ]; exact Nat.lt_trans huv.1 hg) hconsJ (by rw [cu]; exact hWU)
            have hVw := ih v huv.2 stU yU (by rw [hUm.2.2.1, hDJ]; exact Nat.lt_trans huv.2 hg) hUm.2.2.2.1 (by rw [cv]; exact hWV)
            rw [cu] at hUw; rw [cv] at hVw; dsimp only at hUw hVw
            rw [hBJ] at hUw; rw [hUm.1, hBJ] at hVw; rw [hVm.1, hUm.1, hBJ]
            have hcalls_sp : (stU.totalCalls - stJ.totalCalls) + (stV.totalCalls - stU.totalCalls) = stV.totalCalls - stJ.totalCalls := by
              have := hUm.2.2.2.2.2.2.2.1; have := hVm.2.2.2.2.2.2.2.1; omega
            have hmulN : (stU.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap +
                         (stV.totalCalls - stU.totalCalls) * onlineOneCallNodes st.B H W_cap =
                         (stV.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap := by
              rw [← Nat.add_mul, hcalls_sp]
            let stFin := stV.storeLen + structStageNodes st.B H
            have hwmU := Nat.mul_le_mul_left (stU.totalCalls - stJ.totalCalls)
              (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (show stU.storeLen ≤ stFin by have := hVm.2.2.2.2.2.2.1; dsimp only [stFin]; omega))
            have hwmV := Nat.mul_le_mul_left (stV.totalCalls - stU.totalCalls)
              (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (show stV.storeLen ≤ stFin by dsimp only [stFin]; omega))
            have hmulW : (stU.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stFin +
                         (stV.totalCalls - stU.totalCalls) * onlineOneCallWork st.B H W_cap stFin =
                         (stV.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stFin := by
              rw [← Nat.add_mul, hcalls_sp]
            have hUVn : stV.storeLen ≤ stJ.storeLen + (stV.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap := by
              calc stV.storeLen
                  ≤ stU.storeLen + (stV.totalCalls - stU.totalCalls) * onlineOneCallNodes st.B H W_cap := hVw.1
                _ ≤ (stJ.storeLen + (stU.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap) +
                    (stV.totalCalls - stU.totalCalls) * onlineOneCallNodes st.B H W_cap := Nat.add_le_add_right hUw.1 _
                _ = stJ.storeLen + ((stU.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap +
                    (stV.totalCalls - stU.totalCalls) * onlineOneCallNodes st.B H W_cap) := Nat.add_assoc _ _ _
                _ = stJ.storeLen + (stV.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap := by rw [hmulN]
            have hUVw : wU + wV ≤ (stV.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stFin := by
              calc wU + wV
                  ≤ (stU.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stFin +
                    (stV.totalCalls - stU.totalCalls) * onlineOneCallWork st.B H W_cap stFin :=
                      Nat.add_le_add (Nat.le_trans hUw.2 hwmU) (Nat.le_trans hVw.2 hwmV)
                _ = (stV.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stFin := hmulW
            exact ⟨Nat.add_le_add_right hUVn _, Nat.add_le_add_right hUVw _⟩
          · rw [if_neg huv] at ce; cases ce; exact ⟨by omega, by omega⟩
    -- Combine all 4 stages into (stE.totalCalls + 1 - st.totalCalls) * oneCall!
    rw [hBE]
    let stOutLen := stE.storeLen + insertStageNodes st.B H sI
    have h4N := four_stage_nodes_le_oneCall st.B H W_cap sScan sI hsScan hsI
    have h4W := four_stage_work_le_oneCall st.B H W_cap stOutLen sScan sI hsScan hsI
    have hcalls_tot : (stJ.totalCalls - st.totalCalls) + (stE.totalCalls - stJ.totalCalls) + 1 =
                      stE.totalCalls + 1 - st.totalCalls := by omega
    have hmulN : ((stJ.totalCalls - st.totalCalls) + (stE.totalCalls - stJ.totalCalls) + 1) * onlineOneCallNodes st.B H W_cap =
                 (stJ.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap +
                 (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap +
                 onlineOneCallNodes st.B H W_cap := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hmulW : ((stJ.totalCalls - st.totalCalls) + (stE.totalCalls - stJ.totalCalls) + 1) * onlineOneCallWork st.B H W_cap stOutLen =
                 (stJ.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen +
                 (stE.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen +
                 onlineOneCallWork st.B H W_cap stOutLen := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hle1 : stLen1 ≤ stOutLen := by dsimp only [stOutLen]; dsimp only [st1] at hslJ; omega
    have hleJ : stJ.storeLen ≤ stOutLen := by dsimp only [stOutLen]; omega
    have hleE : stE.storeLen ≤ stOutLen := by dsimp only [stOutLen]; omega
    have hwScanM : lookupStageWork st.B H stLen1 sScan ≤ lookupStageWork st.B H stOutLen sScan := by
      unfold lookupStageWork
      exact Nat.mul_le_mul_left sScan (by
        have a := lcpWorkBudget_mono (B := st.B) (H := H + 2) hle1
        have b := opWorkBudget_mono (B := st.B) (H := H + 2) hle1; omega)
    have hwJM : jumpStageWork st.B H stJ.storeLen ≤ jumpStageWork st.B H stOutLen := by
      unfold jumpStageWork
      have a := lcpWorkBudget_mono (B := st.B) (H := H + 2) hleJ
      have b := Nat.mul_le_mul_left (2 * st.B + 10) (opWorkBudget_mono (B := st.B) (H := H + 2) hleJ)
      omega
    have hwEM : structStageWork st.B H stE.storeLen ≤ structStageWork st.B H stOutLen := by
      unfold structStageWork
      have a := lcpWorkBudget_mono (B := st.B) (H := H + 2) hleE
      have b := opWorkBudget_mono (B := st.B) (H := H + 2) hleE
      have c := internCost_mono hleE; omega
    have hwmJ := Nat.mul_le_mul_left (stJ.totalCalls - st.totalCalls)
      (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hleJ)
    have hwmE := Nat.mul_le_mul_left (stE.totalCalls - stJ.totalCalls)
      (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hleE)
    have htotN : stE.storeLen + insertStageNodes st.B H sI ≤
        st.storeLen + ((stJ.totalCalls - st.totalCalls) + (stE.totalCalls - stJ.totalCalls) + 1) * onlineOneCallNodes st.B H W_cap := by
      rw [hmulN]
      have h1 := hJw.1; have h2 := hEw.1; dsimp only [stLen1] at h1
      calc stE.storeLen + insertStageNodes st.B H sI
          ≤ (stJ.storeLen + (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap + structStageNodes st.B H) +
            insertStageNodes st.B H sI := Nat.add_le_add_right h2 _
        _ ≤ ((st.storeLen + lookupStageNodes st.B H sScan + (stJ.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap +
              jumpStageNodes st.B H) + (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap +
              structStageNodes st.B H) + insertStageNodes st.B H sI :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _
        _ = st.storeLen + ((stJ.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap +
              (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap) +
              (lookupStageNodes st.B H sScan + jumpStageNodes st.B H + structStageNodes st.B H + insertStageNodes st.B H sI) := by ac_rfl
        _ ≤ st.storeLen + ((stJ.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap +
              (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap) +
              onlineOneCallNodes st.B H W_cap := Nat.add_le_add_left h4N _
        _ = st.storeLen + ((stJ.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap +
              (stE.totalCalls - stJ.totalCalls) * onlineOneCallNodes st.B H W_cap + onlineOneCallNodes st.B H W_cap) := by ac_rfl
    have htotW : lookupStageWork st.B H stLen1 sScan + wJ + wE + insertStageWork st.B H stOutLen sI ≤
        ((stJ.totalCalls - st.totalCalls) + (stE.totalCalls - stJ.totalCalls) + 1) * onlineOneCallWork st.B H W_cap stOutLen := by
      rw [hmulW]
      have hwJ' : wJ ≤ (stJ.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen + jumpStageWork st.B H stOutLen :=
        Nat.le_trans hJw.2 (Nat.add_le_add hwmJ hwJM)
      have hwE' : wE ≤ (stE.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen + structStageWork st.B H stOutLen :=
        Nat.le_trans hEw.2 (Nat.add_le_add hwmE hwEM)
      calc lookupStageWork st.B H stLen1 sScan + wJ + wE + insertStageWork st.B H stOutLen sI
          ≤ lookupStageWork st.B H stOutLen sScan +
            ((stJ.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen + jumpStageWork st.B H stOutLen) +
            ((stE.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen + structStageWork st.B H stOutLen) +
            insertStageWork st.B H stOutLen sI :=
              Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hwScanM hwJ') hwE') _
        _ = (stJ.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen +
            (stE.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen +
            (lookupStageWork st.B H stOutLen sScan + jumpStageWork st.B H stOutLen +
             structStageWork st.B H stOutLen + insertStageWork st.B H stOutLen sI) := by ac_rfl
        _ ≤ (stJ.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen +
            (stE.totalCalls - stJ.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen +
            onlineOneCallWork st.B H W_cap stOutLen := Nat.add_le_add_left h4W _
    rw [← hcalls_tot]
    exact ⟨htotN, htotW⟩

/-- Executable multi-query online evaluator `runOnlineQueryTrace`. -/
def runOnlineQueryTrace (H : Nat) (st : OnlineFusedState) :
    List (Nat × (Nat × Nat)) → OnlineFusedState × Nat
  | [] => (st, 0)
  | (gid, x) :: rest =>
    let (st1, _, w1) := evalOnlineFusedFSLPAux H st gid x
    let (stF, wR) := runOnlineQueryTrace H st1 rest
    (stF, w1 + wR)

theorem runOnlineQueryTrace_counters (H : Nat) (st : OnlineFusedState) (qs : List (Nat × (Nat × Nat)))
    (hcons : OnlineCacheConservation st)
    (hqs : ∀ q ∈ qs, q.1 < st.dag.length) :
    let res := runOnlineQueryTrace H st qs
    res.1.B = st.B ∧ res.1.useCoalesce = st.useCoalesce ∧ res.1.dag = st.dag ∧
    OnlineCacheConservation res.1 ∧
    maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧
    st.storeLen ≤ res.1.storeLen ∧
    st.totalCalls ≤ res.1.totalCalls ∧
    st.totalMisses ≤ res.1.totalMisses ∧
    st.totalMerges ≤ res.1.totalMerges ∧
    res.1.totalCalls - st.totalCalls ≤ qs.length + 3 * (res.1.totalMisses - st.totalMisses) := by
  induction qs generalizing st with
  | nil =>
    unfold runOnlineQueryTrace; dsimp only
    exact ⟨rfl, rfl, rfl, hcons, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp⟩
  | cons q rest ih =>
    rcases q with ⟨gid, x⟩
    have hg : gid < st.dag.length := hqs (gid, x) List.mem_cons_self
    have hm1 := evalOnlineFusedFSLPAux_monotone_counters H gid st x hg hcons
    unfold runOnlineQueryTrace
    rcases c1 : evalOnlineFusedFSLPAux H st gid x with ⟨st1, y1, w1⟩
    rw [c1] at hm1; dsimp only at hm1 ⊢
    rcases hm1 with ⟨hB1, hC1, hD1, hcons1, _, hmx1, hsl1, htc1, htm1, htmg1, ham1⟩
    have hrec := ih st1 hcons1 (fun q' hq' => by rw [hD1]; exact hqs q' (List.mem_cons_of_mem _ hq'))
    rcases c2 : runOnlineQueryTrace H st1 rest with ⟨stF, wR⟩
    rw [c2] at hrec; dsimp only at hrec ⊢
    rcases hrec with ⟨hB2, hC2, hD2, hcons2, hmx2, hsl2, htc2, htm2, htmg2, ham2⟩
    simp only [List.length_cons]
    exact ⟨hB2.trans hB1, hC2.trans hC1, hD2.trans hD1, hcons2,
           Nat.le_trans hmx1 hmx2, by omega, by omega, by omega, by omega, by omega⟩

/-- **EXACT QUERY-TRACE `M_total` AMORTIZED CALL & WORK BOUND**:
    Proves `totalCalls ≤ Q + 3 · M_total`, `sumGateEntries + totalMerges = M_total`,
    `W_max ≤ M_total ≤ S · W_max`, and `work ≤ (Q + 3 · M_total) · onlineOneCallWork B H W_cap St`! -/
theorem runOnlineQueryTrace_amortized_spec (H W_cap : Nat) :
    ∀ (qs : List (Nat × (Nat × Nat))) (st : OnlineFusedState),
      OnlineCacheConservation st →
      (∀ q ∈ qs, q.1 < st.dag.length) →
      maxGateMisses (runOnlineQueryTrace H st qs).1.caches ≤ W_cap →
      let res := runOnlineQueryTrace H st qs
      res.1.storeLen ≤ st.storeLen + (res.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧
      res.2 ≤ (res.1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap res.1.storeLen := by
  intro qs
  induction qs with
  | nil =>
    intro st _ _ _
    unfold runOnlineQueryTrace; dsimp only
    exact ⟨by simp, by simp⟩
  | cons q rest ih =>
    rcases q with ⟨gid, x⟩
    intro st hcons hqs hWfin
    have hg : gid < st.dag.length := hqs (gid, x) List.mem_cons_self
    have hm1 := evalOnlineFusedFSLPAux_monotone_counters H gid st x hg hcons
    unfold runOnlineQueryTrace at hWfin ⊢
    rcases c1 : evalOnlineFusedFSLPAux H st gid x with ⟨st1, y1, w1⟩
    rw [c1] at hm1 hWfin; dsimp only at hm1 hWfin ⊢
    rcases hm1 with ⟨hB1, _, hD1, hcons1, _, _, hsl1, htc1, _, _, _⟩
    have hcntR := runOnlineQueryTrace_counters H st1 rest hcons1 (fun q' hq' => by rw [hD1]; exact hqs q' (List.mem_cons_of_mem _ hq'))
    rcases c2 : runOnlineQueryTrace H st1 rest with ⟨stF, wR⟩
    rw [c2] at hcntR hWfin; dsimp only at hcntR hWfin ⊢
    rcases hcntR with ⟨_, _, _, _, hmxR, hslR, htcR, _, _, _⟩
    have hW1 : maxGateMisses st1.caches ≤ W_cap := Nat.le_trans hmxR hWfin
    have hw1 := evalOnlineFusedFSLPAux_amortized_work H W_cap gid st x hg hcons (by rw [c1]; exact hW1)
    rw [c1] at hw1; dsimp only at hw1
    have hwR := ih st1 hcons1 (fun q' hq' => by rw [hD1]; exact hqs q' (List.mem_cons_of_mem _ hq')) (by rw [c2]; exact hWfin)
    rw [c2] at hwR; dsimp only at hwR
    rw [hB1] at hwR
    have hsp : (st1.totalCalls - st.totalCalls) + (stF.totalCalls - st1.totalCalls) = stF.totalCalls - st.totalCalls := by omega
    have hmulN : (st1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap +
                 (stF.totalCalls - st1.totalCalls) * onlineOneCallNodes st.B H W_cap =
                 (stF.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap := by
      rw [← Nat.add_mul, hsp]
    have hwm1 := Nat.mul_le_mul_left (st1.totalCalls - st.totalCalls)
      (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hslR)
    have hmulW : (st1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stF.storeLen +
                 (stF.totalCalls - st1.totalCalls) * onlineOneCallWork st.B H W_cap stF.storeLen =
                 (stF.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stF.storeLen := by
      rw [← Nat.add_mul, hsp]
    exact ⟨by omega, by omega⟩

/-! ============================================================================
    SECTION 5: Executable 9-Rule `OnlineOpNet` Schedule Driver,
               `W_cap`-Decoupled `amortCVBits`,
               **HEADLINE THEOREM 1 (`theorem_amortized_total_miss_ram_bound`)**,
               **UNCONDITIONAL `N_M` COLLAPSE**,
               **COROLLARY A (`M_total = O(u)` -> `O((n+u)^2 · polylog)` & PURE `D = 3`)**,
               **COROLLARY B (CONJECTURE A UNDER POLYNOMIAL `W_cap = u^k`)**,
               & **STRICT DOMINATION OVER `66C`**!
    ============================================================================ -/

/-- Exact 9-rule `OnlineOpNet` step descriptor (each step adds `≤ 18` DAG gates, `≤ 2` incremental `F_2` gates,
    makes `≤ 1` `evalOnlineTopSign` query, and pays `≤ 20` rule/rewiring RAM overhead — matching `66C` 1-for-1!). -/
structure OpStepDesc where
  newGates : List OnlineFSLPGate
  f2Adds   : Nat
  queryOpt : Option (Nat × (Nat × Nat))
  overhead : Nat
  deriving DecidableEq, Repr

/-- Valid 9-rule step envelope matching Track `66C`'s `stepOnlineOpNet`:
    `newGates.length ≤ 18`, `f2Adds ≤ 2`, `overhead ≤ 20`, and any query hits an existing gate! -/
def OpStepValid (dagLen : Nat) (step : OpStepDesc) : Prop :=
  step.newGates.length ≤ 18 ∧
  step.f2Adds ≤ 2 ∧
  step.overhead ≤ 20 ∧
  ∀ q, step.queryOpt = some q → q.1 < dagLen + step.newGates.length

/-- Concrete executable `OnlineOpNet` state (zero offline tables, zero retired seams!). -/
structure OnlineOpNet where
  slpLen       : Nat
  fused        : OnlineFusedState
  totalQueries : Nat
  ramCost      : Nat
  deriving DecidableEq, Repr

def addOnlineGates (st : OnlineFusedState) : List OnlineFSLPGate → OnlineFusedState
  | [] => st
  | g :: gs => addOnlineGates (addOnlineGate st g).1 gs

theorem addOnlineGates_cons (st : OnlineFusedState) (gs : List OnlineFSLPGate)
    (hcons : OnlineCacheConservation st) :
    let st' := addOnlineGates st gs
    OnlineCacheConservation st' ∧
    st'.dag.length = st.dag.length + gs.length ∧
    st'.B = st.B ∧ st'.useCoalesce = st.useCoalesce ∧
    st'.storeLen = st.storeLen ∧
    st'.totalCalls = st.totalCalls ∧
    st'.totalMisses = st.totalMisses ∧
    st'.totalMerges = st.totalMerges ∧
    maxGateMisses st'.caches = maxGateMisses st.caches := by
  induction gs generalizing st with
  | nil =>
    unfold addOnlineGates; dsimp only
    exact ⟨hcons, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons g rest ih =>
    unfold addOnlineGates
    have h1 := addOnlineGate_cons st g hcons
    have hr := ih (addOnlineGate st g).1 h1.1
    dsimp only at h1 hr ⊢
    simp only [List.length_cons]
    exact ⟨hr.1, by omega, hr.2.2.1.trans h1.2.2.2.1, hr.2.2.2.1.trans h1.2.2.2.2.1,
           hr.2.2.2.2.1.trans h1.2.2.2.2.2.1, hr.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
           hr.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
           hr.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2⟩

/-- One-time incremental `F_2` boot from empty `DetLCStore` (`storeLen = 0`). -/
def bootOnlineOpNet (H : Nat) (on0 : OnlineOpNet) : OnlineOpNet :=
  let stLen1 := on0.fused.storeLen + on0.slpLen * gateNodeBudget on0.fused.B (H + 2)
  let wBoot := on0.slpLen * gateWorkBudget on0.fused.B (H + 2) stLen1
  { on0 with fused := { on0.fused with storeLen := stLen1 }, ramCost := on0.ramCost + wBoot }

/-- Single executable 9-rule `OnlineOpNet` step (DAG gate wiring + optional `evalOnlineTopSign` + incremental `F_2`). -/
def stepOnlineOpNet (H : Nat) (on : OnlineOpNet) (step : OpStepDesc) : OnlineOpNet :=
  let f1 := addOnlineGates on.fused step.newGates
  let (f2, dQ, wQ) :=
    match step.queryOpt with
    | none => (f1, 0, 0)
    | some (gid, x) =>
      let (f', _, w) := evalOnlineFusedFSLPAux H f1 gid x
      (f', 1, w)
  let stLen3 := f2.storeLen + step.f2Adds * gateNodeBudget f2.B (H + 2)
  let wF2 := step.f2Adds * gateWorkBudget f2.B (H + 2) stLen3
  { slpLen := on.slpLen + step.f2Adds,
    fused := { f2 with storeLen := stLen3 },
    totalQueries := on.totalQueries + dQ,
    ramCost := on.ramCost + step.overhead + wQ + wF2 }

def runOnlineOpSched (H : Nat) : OnlineOpNet → List OpStepDesc → OnlineOpNet
  | on, [] => on
  | on, s :: rest => runOnlineOpSched H (stepOnlineOpNet H on s) rest

def runIncOnlineOpSched (H : Nat) (on0 : OnlineOpNet) (sched : List OpStepDesc) : OnlineOpNet :=
  runOnlineOpSched H (bootOnlineOpNet H on0) sched

def SchedValid : Nat → List OpStepDesc → Prop
  | _, [] => True
  | dagLen, s :: rest => OpStepValid dagLen s ∧ SchedValid (dagLen + s.newGates.length) rest

/-- Pure counter monotonicity & exact `totalCalls ≤ Q + 3 · M_total` over an entire `u`-step `OnlineOpNet` schedule! -/
theorem runOnlineOpSched_counters (H : Nat) :
    ∀ (sched : List OpStepDesc) (on : OnlineOpNet),
      OnlineCacheConservation on.fused →
      SchedValid on.fused.dag.length sched →
      let onF := runOnlineOpSched H on sched
      onF.fused.B = on.fused.B ∧
      onF.fused.useCoalesce = on.fused.useCoalesce ∧
      OnlineCacheConservation onF.fused ∧
      onF.fused.dag.length ≤ on.fused.dag.length + 18 * sched.length ∧
      onF.slpLen ≤ on.slpLen + 2 * sched.length ∧
      on.totalQueries ≤ onF.totalQueries ∧
      onF.totalQueries ≤ on.totalQueries + sched.length ∧
      maxGateMisses on.fused.caches ≤ maxGateMisses onF.fused.caches ∧
      on.fused.storeLen ≤ onF.fused.storeLen ∧
      on.fused.totalCalls ≤ onF.fused.totalCalls ∧
      on.fused.totalMisses ≤ onF.fused.totalMisses ∧
      on.fused.totalMerges ≤ onF.fused.totalMerges ∧
      onF.fused.totalCalls - on.fused.totalCalls ≤
        (onF.totalQueries - on.totalQueries) + 3 * (onF.fused.totalMisses - on.fused.totalMisses) := by
  intro sched
  induction sched with
  | nil =>
    intro on hcons _
    unfold runOnlineOpSched; dsimp only
    exact ⟨rfl, rfl, hcons, by simp, by simp, Nat.le_refl _, by simp, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp⟩
  | cons s rest ih =>
    intro on hcons hval
    rcases hval with ⟨hsVal, hrestVal⟩
    rcases hsVal with ⟨hgLen, hf2, hov, hqOk⟩
    have hg1 := addOnlineGates_cons on.fused s.newGates hcons
    rcases hg1 with ⟨hconsG, hdagG, hBG, hCG, hslG, htcG, htmG, htmgG, hmxG⟩
    let f1 := addOnlineGates on.fused s.newGates
    have hStep1 :
        let on1 := stepOnlineOpNet H on s
        on1.fused.B = on.fused.B ∧
        on1.fused.useCoalesce = on.fused.useCoalesce ∧
        OnlineCacheConservation on1.fused ∧
        on1.fused.dag.length = on.fused.dag.length + s.newGates.length ∧
        on1.slpLen = on.slpLen + s.f2Adds ∧
        on.totalQueries ≤ on1.totalQueries ∧
        on1.totalQueries ≤ on.totalQueries + 1 ∧
        maxGateMisses on.fused.caches ≤ maxGateMisses on1.fused.caches ∧
        on.fused.storeLen ≤ on1.fused.storeLen ∧
        on.fused.totalCalls ≤ on1.fused.totalCalls ∧
        on.fused.totalMisses ≤ on1.fused.totalMisses ∧
        on.fused.totalMerges ≤ on1.fused.totalMerges ∧
        on1.fused.totalCalls - on.fused.totalCalls ≤
          (on1.totalQueries - on.totalQueries) + 3 * (on1.fused.totalMisses - on.fused.totalMisses) := by
      unfold stepOnlineOpNet; dsimp only
      cases hq : s.queryOpt with
      | none =>
        dsimp only
        refine ⟨hBG, hCG, hconsG, hdagG, rfl, by omega, by omega, by rw [hmxG]; exact Nat.le_refl _,
                by omega, by omega, by omega, by omega, by omega⟩
      | some q =>
        rcases q with ⟨gid, x⟩
        dsimp only
        have hgid : gid < f1.dag.length := by dsimp only [f1]; rw [hdagG]; exact hqOk (gid, x) hq
        have hm := evalOnlineFusedFSLPAux_monotone_counters H gid f1 x hgid hconsG
        cases ce : evalOnlineFusedFSLPAux H f1 gid x with
        | mk f2 p2 =>
          rcases p2 with ⟨y2, w2⟩
          rw [ce] at hm; dsimp only at hm ⊢
          rcases hm with ⟨hB2, hC2, hD2, hcons2, _, hmx2, hsl2, htc2, htm2, htmg2, ham2⟩
          dsimp only [f1] at hD2 hmx2 hsl2 htc2 htm2 htmg2 ham2
          refine ⟨hB2.trans hBG, hC2.trans hCG, hcons2, by rw [hD2, hdagG], rfl, by omega, by omega,
                  by rw [← hmxG]; exact hmx2, by omega, by omega, by omega, by omega, by omega⟩
    unfold runOnlineOpSched
    let on1 := stepOnlineOpNet H on s
    rcases hStep1 with ⟨hB1, hC1, hcons1, hdl1, hslp1, hq1L, hq1, hmx1, hsl1, htc1, htm1, htmg1, ham1⟩
    have hRec := ih on1 hcons1 (by dsimp only [on1]; rw [hdl1]; exact hrestVal)
    dsimp only [on1] at hRec hB1 hC1 hcons1 hdl1 hslp1 hq1L hq1 hmx1 hsl1 htc1 htm1 htmg1 ham1 ⊢
    rcases hRec with ⟨hBR, hCR, hconsR, hdlR, hslpR, hqRL, hqR, hmxR, hslR, htcR, htmR, htmgR, hamR⟩
    simp only [List.length_cons]
    refine ⟨hBR.trans hB1, hCR.trans hC1, hconsR, by omega, by omega, by omega, by omega,
            Nat.le_trans hmx1 hmxR, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact node & RAM work bound across an entire `u`-step `OnlineOpNet` schedule! -/
theorem runOnlineOpSched_ram_bound (H W_cap : Nat) :
    ∀ (sched : List OpStepDesc) (on : OnlineOpNet),
      OnlineCacheConservation on.fused →
      SchedValid on.fused.dag.length sched →
      maxGateMisses (runOnlineOpSched H on sched).fused.caches ≤ W_cap →
      let onF := runOnlineOpSched H on sched
      onF.fused.storeLen ≤ on.fused.storeLen +
        (2 * sched.length) * gateNodeBudget on.fused.B (H + 2) +
        (onF.fused.totalCalls - on.fused.totalCalls) * onlineOneCallNodes on.fused.B H W_cap ∧
      onF.ramCost ≤ on.ramCost +
        20 * sched.length +
        (2 * sched.length) * gateWorkBudget on.fused.B (H + 2) onF.fused.storeLen +
        (onF.fused.totalCalls - on.fused.totalCalls) * onlineOneCallWork on.fused.B H W_cap onF.fused.storeLen := by
  intro sched
  induction sched with
  | nil =>
    intro on _ _ _
    unfold runOnlineOpSched; dsimp only
    exact ⟨by simp, by simp⟩
  | cons s rest ih =>
    intro on hcons hval hWfin
    rcases hval with ⟨hsVal, hrestVal⟩
    rcases hsVal with ⟨hgLen, hf2, hov, hqOk⟩
    have hg1 := addOnlineGates_cons on.fused s.newGates hcons
    rcases hg1 with ⟨hconsG, hdagG, hBG, hCG, hslG, htcG, htmG, htmgG, hmxG⟩
    let f1 := addOnlineGates on.fused s.newGates
    let on1 := stepOnlineOpNet H on s
    have hdl1 : on1.fused.dag.length = on.fused.dag.length + s.newGates.length := by
      unfold on1 stepOnlineOpNet; dsimp only
      cases hq : s.queryOpt with
      | none => exact hdagG
      | some q =>
        rcases q with ⟨gid, x⟩
        dsimp only
        have hgid : gid < f1.dag.length := by dsimp only [f1]; rw [hdagG]; exact hqOk (gid, x) hq
        have hm := evalOnlineFusedFSLPAux_monotone_counters H gid f1 x hgid hconsG
        cases ce : evalOnlineFusedFSLPAux H f1 gid x with
        | mk f2 p2 =>
          rw [ce] at hm; dsimp only at hm ⊢; rw [hm.2.2.1]; exact hdagG
    have hStep1_cnt := runOnlineOpSched_counters H [s] on hcons ⟨⟨hgLen, hf2, hov, hqOk⟩, trivial⟩
    have hcons1 : OnlineCacheConservation on1.fused := by
      unfold runOnlineOpSched at hStep1_cnt; exact hStep1_cnt.2.2.1
    have hRec_cnt := runOnlineOpSched_counters H rest on1 hcons1 (by rw [hdl1]; exact hrestVal)
    unfold runOnlineOpSched at hWfin ⊢
    let onF := runOnlineOpSched H on1 rest
    have hW1 : maxGateMisses on1.fused.caches ≤ W_cap := Nat.le_trans hRec_cnt.2.2.2.2.2.2.2.1 hWfin
    -- Bound single step `on -> on1`
    have hStep1_ram :
        on1.fused.storeLen ≤ on.fused.storeLen +
          2 * gateNodeBudget on.fused.B (H + 2) +
          (on1.fused.totalCalls - on.fused.totalCalls) * onlineOneCallNodes on.fused.B H W_cap ∧
        on1.ramCost ≤ on.ramCost + 20 +
          2 * gateWorkBudget on.fused.B (H + 2) on1.fused.storeLen +
          (on1.fused.totalCalls - on.fused.totalCalls) * onlineOneCallWork on.fused.B H W_cap on1.fused.storeLen := by
      unfold on1 stepOnlineOpNet at hW1 ⊢; dsimp only at hW1 ⊢
      cases hq : s.queryOpt with
      | none =>
        rw [hq] at hW1; dsimp only at hW1 ⊢
        rw [hBG]
        have hn : s.f2Adds * gateNodeBudget on.fused.B (H + 2) ≤ 2 * gateNodeBudget on.fused.B (H + 2) :=
          Nat.mul_le_mul_right _ hf2
        have hw : s.f2Adds * gateWorkBudget on.fused.B (H + 2) (f1.storeLen + s.f2Adds * gateNodeBudget on.fused.B (H + 2)) ≤
                  2 * gateWorkBudget on.fused.B (H + 2) (f1.storeLen + s.f2Adds * gateNodeBudget on.fused.B (H + 2)) :=
          Nat.mul_le_mul_right _ hf2
        dsimp only [f1] at hw ⊢
        exact ⟨by omega, by omega⟩
      | some q =>
        rcases q with ⟨gid, x⟩
        rw [hq] at hW1; dsimp only at hW1 ⊢
        have hgid : gid < f1.dag.length := by dsimp only [f1]; rw [hdagG]; exact hqOk (gid, x) hq
        have hm := evalOnlineFusedFSLPAux_monotone_counters H gid f1 x hgid hconsG
        have hw := evalOnlineFusedFSLPAux_amortized_work H W_cap gid f1 x hgid hconsG (by
          cases ce : evalOnlineFusedFSLPAux H f1 gid x with
          | mk f2 p2 => rw [ce] at hW1; exact hW1)
        cases ce : evalOnlineFusedFSLPAux H f1 gid x with
        | mk f2 p2 =>
          rcases p2 with ⟨y2, w2⟩
          rw [ce] at hm hw; dsimp only at hm hw ⊢
          have hB2 : f2.B = on.fused.B := hm.1.trans hBG
          rw [hB2]
          rw [hBG] at hw
          have hn : s.f2Adds * gateNodeBudget on.fused.B (H + 2) ≤ 2 * gateNodeBudget on.fused.B (H + 2) :=
            Nat.mul_le_mul_right _ hf2
          let stFin1 := f2.storeLen + s.f2Adds * gateNodeBudget on.fused.B (H + 2)
          have hgw : s.f2Adds * gateWorkBudget on.fused.B (H + 2) stFin1 ≤ 2 * gateWorkBudget on.fused.B (H + 2) stFin1 :=
            Nat.mul_le_mul_right _ hf2
          have hwm := Nat.mul_le_mul_left (f2.totalCalls - f1.totalCalls)
            (onlineOneCallWork_mono (B := on.fused.B) (H := H) (W := W_cap) (show f2.storeLen ≤ stFin1 by dsimp only [stFin1]; omega))
          dsimp only [stFin1, f1] at hw hgw hwm ⊢
          rw [hslG] at hw
          rw [htcG] at hw hwm
          exact ⟨by omega, by omega⟩
    have hRec_ram := ih on1 hcons1 (by rw [hdl1]; exact hrestVal) hWfin
    have hB1 : on1.fused.B = on.fused.B := by unfold runOnlineOpSched at hStep1_cnt; exact hStep1_cnt.1
    rw [hB1] at hRec_ram
    have htc1 : on.fused.totalCalls ≤ on1.fused.totalCalls := by unfold runOnlineOpSched at hStep1_cnt; exact hStep1_cnt.2.2.2.2.2.2.2.2.2.1
    have htcR : on1.fused.totalCalls ≤ onF.fused.totalCalls := hRec_cnt.2.2.2.2.2.2.2.2.2.1
    have hslR : on1.fused.storeLen ≤ onF.fused.storeLen := hRec_cnt.2.2.2.2.2.2.2.2.1
    have hcsp : (on1.fused.totalCalls - on.fused.totalCalls) + (onF.fused.totalCalls - on1.fused.totalCalls) =
                onF.fused.totalCalls - on.fused.totalCalls := by omega
    have hmulN : (on1.fused.totalCalls - on.fused.totalCalls) * onlineOneCallNodes on.fused.B H W_cap +
                 (onF.fused.totalCalls - on1.fused.totalCalls) * onlineOneCallNodes on.fused.B H W_cap =
                 (onF.fused.totalCalls - on.fused.totalCalls) * onlineOneCallNodes on.fused.B H W_cap := by
      rw [← Nat.add_mul, hcsp]
    have hmulW : (on1.fused.totalCalls - on.fused.totalCalls) * onlineOneCallWork on.fused.B H W_cap onF.fused.storeLen +
                 (onF.fused.totalCalls - on1.fused.totalCalls) * onlineOneCallWork on.fused.B H W_cap onF.fused.storeLen =
                 (onF.fused.totalCalls - on.fused.totalCalls) * onlineOneCallWork on.fused.B H W_cap onF.fused.storeLen := by
      rw [← Nat.add_mul, hcsp]
    have hwm1 := Nat.mul_le_mul_left (on1.fused.totalCalls - on.fused.totalCalls)
      (onlineOneCallWork_mono (B := on.fused.B) (H := H) (W := W_cap) hslR)
    have hgw1 := Nat.mul_le_mul_left 2 (gateWorkBudget_mono (B := on.fused.B) (H := H + 2) hslR)
    have hGN_sp : 2 * (rest.length + 1) * gateNodeBudget on.fused.B (H + 2) =
                  2 * gateNodeBudget on.fused.B (H + 2) + 2 * rest.length * gateNodeBudget on.fused.B (H + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_comm]
    have hGW_sp : 2 * (rest.length + 1) * gateWorkBudget on.fused.B (H + 2) onF.fused.storeLen =
                  2 * gateWorkBudget on.fused.B (H + 2) onF.fused.storeLen +
                  2 * rest.length * gateWorkBudget on.fused.B (H + 2) onF.fused.storeLen := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_comm]
    simp only [List.length_cons]
    dsimp only [onF] at hRec_ram htcR hslR hcsp hmulN hmulW hwm1 hgw1 hGW_sp ⊢
    dsimp only [on1] at hStep1_ram hRec_ram htc1 htcR hslR hcsp hmulN hmulW hwm1 hgw1 hGW_sp ⊢
    exact ⟨by omega, by omega⟩

/-! ### Part 5.2: `W_cap`-Decoupled Logarithmic Bitwidth `amortCVBits`, Store Capacity Lemma,
        and Factored `M_total` Work Algebra! -/

/-- **`W_cap`-DECOUPLED LOGARITHMIC BITWIDTH (`amortCVBits`)**:
    Notice `W_cap` ONLY enters inside `natLog2 (W_cap + 1)` — NEVER linearly!
    Even if `W_cap = (n + u + 1)^5` (polynomial!), `amortCVBits` remains `O(log(n + u + M_total + H))`! -/
def amortCVBits (S_slp_max u M_total W_cap H : Nat) : Nat :=
  6 * natLog2 (S_slp_max + u + M_total + natLog2 (W_cap + 1) + H + 64) + 32

/-- Unconditional worst-case height envelope eliminating `H_max` completely (matching `66C`!). -/
def onlineHeightCap (M S : Nat) : Nat := natLog2 (M + 1) + 3 * S + 8
def amortUncondHeight (M S_max S_slp_max : Nat) : Nat :=
  max (onlineHeightCap M S_max) (S_slp_max + 2)

def amortUncondCVBits (S_max S_slp_max M u M_total W_cap : Nat) : Nat :=
  amortCVBits S_slp_max u M_total W_cap (amortUncondHeight M S_max S_slp_max)

/-- Explicit uniform PURE polynomial degree **`D = 3`** (`25×` collapse from `63C`'s `D = 75`: `75 -> 7 -> 5 -> 4 -> 3`!). -/
def amortGrandDeg : Nat := 3

private theorem amort_pow5_mul1_4 (a b X : Nat) : (a * X) * (b * X ^ 4) = (a * b) * X ^ 5 := by
  have hx : X * X ^ 4 = X ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  rw [Nat.mul_assoc a X, ← Nat.mul_assoc X b, Nat.mul_comm X b, Nat.mul_assoc b X, hx, ← Nat.mul_assoc]

private theorem amort_pow4_mul1_3 (a b X : Nat) : (a * X) * (b * X ^ 3) = (a * b) * X ^ 4 := by
  have hx : X * X ^ 3 = X ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  rw [Nat.mul_assoc a X, ← Nat.mul_assoc X b, Nat.mul_comm X b, Nat.mul_assoc b X, hx, ← Nat.mul_assoc]

private theorem amort_pow3_mul1_2 (a b X : Nat) : (a * X) * (b * X ^ 2) = (a * b) * X ^ 3 := by
  have hx : X * X ^ 2 = X ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  rw [Nat.mul_assoc a X, ← Nat.mul_assoc X b, Nat.mul_comm X b, Nat.mul_assoc b X, hx, ← Nat.mul_assoc]

private theorem amort_pow2_mul1_1 (a b X : Nat) : (a * X) * (b * X) = (a * b) * X ^ 2 := by
  have hx : X * X = X ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  rw [Nat.mul_assoc a X, ← Nat.mul_assoc X b, Nat.mul_comm X b, Nat.mul_assoc b X, hx, ← Nat.mul_assoc]

/-- **STORE CAPACITY LEMMA FOR `amortCVBits` (`W_cap` ONLY LOGARITHMIC!)**:
    Proves `(S_slp_max + 2 * u) * gateNodeBudget B (H + 2) + (u + 3 * M_total) * onlineOneCallNodes B H W_cap ≤ 2 ^ B`! -/
theorem amortCV_store_cap_bound (S_slp_max u M_total W_cap H : Nat) :
    let B := amortCVBits S_slp_max u M_total W_cap H
    (S_slp_max + 2 * u) * gateNodeBudget B (H + 2) +
      (u + 3 * M_total) * onlineOneCallNodes B H W_cap ≤ 2 ^ B := by
  let X := S_slp_max + u + M_total + natLog2 (W_cap + 1) + H + 64
  let B := amortCVBits S_slp_max u M_total W_cap H
  have hX1 : 1 ≤ X := by dsimp only [X]; omega
  have hB_le : B + 1 ≤ 7 * X := by
    have hl := natLog2_le_self X
    dsimp only [B, X] at hl ⊢; unfold amortCVBits; omega
  have hcv : cvRounds B ≤ 7 * X := Nat.le_trans (cvRounds_le_succ B) hB_le
  have hStep : stepNodeBudget B ≤ 520 * X := by
    unfold stepNodeBudget; dsimp only [X] at *; omega
  have hOp : opNodeBudget B (H + 2) ≤ 1560 * X ^ 2 := by
    unfold opNodeBudget
    have hm := Nat.mul_le_mul (by dsimp only [X]; omega : 2 * (H + 2) + 3 ≤ 3 * X) hStep
    rw [amort_pow2_mul1_1 3 520 X] at hm; exact hm
  have hX23 : X ^ 2 ≤ X ^ 3 := nat_pow_mono_exp hX1 (by omega : 2 ≤ 3)
  have hX34 : X ^ 3 ≤ X ^ 4 := nat_pow_mono_exp hX1 (by omega : 3 ≤ 4)
  have hX45 : X ^ 4 ≤ X ^ 5 := nat_pow_mono_exp hX1 (by omega : 4 ≤ 5)
  have hX56 : X ^ 5 ≤ X ^ 6 := nat_pow_mono_exp hX1 (by omega : 5 ≤ 6)
  have hGate : gateNodeBudget B (H + 2) ≤ 25000 * X ^ 3 := by
    unfold gateNodeBudget lcpNodeBudget
    have h12 : 12 * opNodeBudget B (H + 2) ≤ 18720 * X ^ 3 := by
      have hm := Nat.mul_le_mul_left 12 (Nat.le_trans hOp (Nat.mul_le_mul_left 1560 hX23))
      rw [← Nat.mul_assoc] at hm; exact hm
    have h8 : 8 ≤ 6280 * X ^ 3 := by have : 1 ≤ X ^ 3 := Nat.pow_pos hX1; omega
    have hsp : 25000 * X ^ 3 = 18720 * X ^ 3 + 6280 * X ^ 3 := by repeat rw [← Nat.add_mul]
    omega
  have hOne : onlineOneCallNodes B H W_cap ≤ 55000 * X ^ 4 := by
    unfold onlineOneCallNodes lcpNodeBudget; dsimp only
    have hBt : (4 * (natLog2 (W_cap + 1) + 1) + 2 * B + 40) * opNodeBudget B (H + 2) ≤ 31200 * X ^ 4 := by
      have hm := Nat.mul_le_mul (by dsimp only [X] at *; omega : 4 * (natLog2 (W_cap + 1) + 1) + 2 * B + 40 ≤ 20 * X) hOp
      rw [amort_pow3_mul1_2 20 1560 X] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_left 31200 hX34)
    have h24 : 24 ≤ 23800 * X ^ 4 := by have : 1 ≤ X ^ 4 := Nat.pow_pos hX1; omega
    have hsp : 55000 * X ^ 4 = 31200 * X ^ 4 + 23800 * X ^ 4 := by repeat rw [← Nat.add_mul]
    omega
  have hGtot : (S_slp_max + 2 * u) * gateNodeBudget B (H + 2) ≤ 75000 * X ^ 6 := by
    have hm := Nat.mul_le_mul (by dsimp only [X]; omega : S_slp_max + 2 * u ≤ 3 * X) hGate
    rw [amort_pow4_mul1_3 3 25000 X] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_left 75000 (Nat.le_trans hX45 hX56))
  have hTtot : (u + 3 * M_total) * onlineOneCallNodes B H W_cap ≤ 220000 * X ^ 6 := by
    have hm := Nat.mul_le_mul (by dsimp only [X]; omega : u + 3 * M_total ≤ 4 * X) hOne
    rw [amort_pow5_mul1_4 4 55000 X] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_left 220000 hX56)
  have hSum : (S_slp_max + 2 * u) * gateNodeBudget B (H + 2) +
              (u + 3 * M_total) * onlineOneCallNodes B H W_cap ≤ 2 ^ 19 * X ^ 6 := by
    have hsp : 2 ^ 19 * X ^ 6 = 75000 * X ^ 6 + 220000 * X ^ 6 + 229288 * X ^ 6 := by
      have h19 : (2 ^ 19 : Nat) = 75000 + 220000 + 229288 := by decide
      rw [h19]; repeat rw [Nat.add_mul]
    omega
  let t := natLog2 X
  have hX_lt : X ≤ 2 ^ (t + 1) := Nat.le_of_lt (natLog2_pow_bound X)
  have hX6 : X ^ 6 ≤ 2 ^ (6 * t + 6) := by
    have ha := nat_pow_mono_base (k := 6) hX_lt
    rw [← Nat.pow_mul, show (t + 1) * 6 = 6 * t + 6 by omega] at ha; exact ha
  have hpow := Nat.mul_le_mul (Nat.le_refl (2 ^ 19)) hX6
  rw [← Nat.pow_add] at hpow
  have hexp : 2 ^ (19 + (6 * t + 6)) ≤ 2 ^ B :=
    nat_pow_mono_exp (by decide) (by dsimp only [B, t, X]; unfold amortCVBits; omega)
  exact Nat.le_trans hSum (Nat.le_trans hpow hexp)

/-- Core factored `M_total` RAM work algebra (`H^1`, linear in `n + u + M_total + 1`, ONLY `log(W_cap + 2)` in `W_cap`!). -/
private theorem amortCV_factored_work_bound (n B0 u M_total W_cap H B St : Nat) (hSt : St ≤ 2 ^ B) :
    20 * u + (B0 * (n + 1) + 2 * u) * gateWorkBudget B (H + 2) St +
      (u + 3 * M_total) * onlineOneCallWork B H W_cap St ≤
      260000000000 * (B0 + 3) * (n + u + M_total + 1) * (H + 1) *
        natLog2 (W_cap + 2) * (cvRounds B + 1) * (B + 1) ^ 2 := by
  let L2 := natLog2 (W_cap + 2)
  let P := (H + 1) * L2 * (cvRounds B + 1) * (B + 1) ^ 2
  have hL2_1 : 1 ≤ L2 := natLog2_ge_one_of_two_le (by omega)
  have hP_pos : 1 ≤ P :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hL2_1) (by omega)) (Nat.pow_pos (by omega))
  have hGW0 := gateWorkBudget_height_bound B (H + 2) St hSt
  have hH3 : H + 2 + 1 ≤ 3 * (H + 1) := by omega
  have hBsq : B + 1 ≤ (B + 1) ^ 2 := by
    rw [show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (B + 1) (by omega : 1 ≤ B + 1)
  have hGW : gateWorkBudget B (H + 2) St ≤ 15900000000 * P := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5300000000 hH3) (Nat.le_refl (cvRounds B + 1))) hBsq
    have hmL1 : 5300000000 * (H + 2 + 1) * (cvRounds B + 1) * (B + 1) ≤
                5300000000 * (H + 2 + 1) * (cvRounds B + 1) * (B + 1) * L2 := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left _ hL2_1
    have htr := Nat.le_trans hGW0 (Nat.le_trans hmL1 (Nat.mul_le_mul_right L2 hm))
    have hc : (5300000000 * 3 : Nat) = 15900000000 := by decide
    have heq : 5300000000 * (3 * (H + 1)) * (cvRounds B + 1) * (B + 1) ^ 2 * L2 = 15900000000 * P := by
      dsimp only [P]; rw [← hc]; ac_rfl
    rwa [heq] at htr
  have hOW0 := onlineOneCallWork_height_bound B H W_cap St hSt
  have hOW : onlineOneCallWork B H W_cap St ≤ 80000000000 * P := by
    have heq : 80000000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 = 80000000000 * P := by
      dsimp only [P]; ac_rfl
    rwa [heq] at hOW0
  let Q := (B0 + 3) * (n + u + M_total + 1) * P
  have hQ_eq : 260000000000 * Q =
      260000000000 * (B0 + 3) * (n + u + M_total + 1) * (H + 1) * L2 * (cvRounds B + 1) * (B + 1) ^ 2 := by
    dsimp only [Q, P]; ac_rfl
  rw [← hQ_eq]
  have hTermA : 20 * u ≤ 20 * Q := by
    have h1 : u ≤ (B0 + 3) * (n + u + M_total + 1) := by
      have hm := Nat.mul_le_mul_right (n + u + M_total + 1) (by omega : 1 ≤ B0 + 3)
      rw [Nat.one_mul] at hm; omega
    have h2 : (B0 + 3) * (n + u + M_total + 1) ≤ Q := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left ((B0 + 3) * (n + u + M_total + 1)) hP_pos
    exact Nat.mul_le_mul_left 20 (Nat.le_trans h1 h2)
  have hTermB : (B0 * (n + 1) + 2 * u) * gateWorkBudget B (H + 2) St ≤ 15900000000 * Q := by
    have hc : B0 * (n + 1) + 2 * u ≤ (B0 + 3) * (n + u + M_total + 1) := by
      have h1 : B0 * (n + 1) ≤ B0 * (n + u + M_total + 1) := Nat.mul_le_mul_left B0 (by omega)
      have h2 : 2 * u ≤ 3 * (n + u + M_total + 1) := by omega
      rw [Nat.add_mul]; omega
    have hm := Nat.mul_le_mul hc hGW
    have heq : (B0 + 3) * (n + u + M_total + 1) * (15900000000 * P) = 15900000000 * Q := by
      dsimp only [Q]; ac_rfl
    rwa [heq] at hm
  have hTermC : (u + 3 * M_total) * onlineOneCallWork B H W_cap St ≤ 240000000000 * Q := by
    have hc : u + 3 * M_total ≤ 3 * (B0 + 3) * (n + u + M_total + 1) := by
      have h1 : 3 ≤ 3 * (B0 + 3) := by omega
      have h2 := Nat.mul_le_mul_right (n + u + M_total + 1) h1
      omega
    have hm := Nat.mul_le_mul hc hOW
    have hc3 : (3 * 80000000000 : Nat) = 240000000000 := by decide
    have heq : 3 * (B0 + 3) * (n + u + M_total + 1) * (80000000000 * P) = 240000000000 * Q := by
      dsimp only [Q]; rw [← hc3]; ac_rfl
    rwa [heq] at hm
  have hsp : 260000000000 * Q = 20 * Q + 15900000000 * Q + 240000000000 * Q + 4099999980 * Q := by
    have hc : (260000000000 : Nat) = 20 + 15900000000 + 240000000000 + 4099999980 := by decide
    rw [hc]; repeat rw [Nat.add_mul]
  omega

/-- Explicit coefficients (depend ONLY on `B0` — ZERO dependence on `n, u, M_total, W_cap, H_max`!). -/
def amortLogLogCoeff (B0 : Nat) : Nat :=
  let cB := 6 * natLog2 (B0 + 68) + 39
  260000000000 * (B0 + 3) * cB ^ 2 * (natLog2 cB + 6)

def amortPolylogCoeff (B0 : Nat) : Nat :=
  2 * amortLogLogCoeff B0

/-- Explicit unconditional `N_M := n + u + M_total + 1` coefficients (eliminating `H_max` & `W_max`!). -/
def amortUncondLogLogCoeff (B0 : Nat) : Nat :=
  let cBu := 6 * natLog2 (5 * B0 + 135) + 39
  260000000000 * (B0 + 3) * (4 * B0 + 66) * cBu ^ 2 * (natLog2 cBu + 6)

def amortUncondPolylogCoeff (B0 : Nat) : Nat :=
  2 * amortUncondLogLogCoeff B0

def amortUncondDeg3Coeff (B0 : Nat) : Nat :=
  41 * amortUncondPolylogCoeff B0

/-- **HEADLINE THEOREM 1 (`theorem_amortized_total_miss_ram_bound`)**:
    Starting from empty store (`storeLen = 0`) and empty counters (`totalCalls = 0, totalMisses = 0,
    totalMerges = 0, totalQueries = 0`) across any valid `u`-step 9-rule `OnlineOpNet` schedule:
    1. **EXACT CALL-COUNT AMORTIZATION**: `totalCalls ≤ Q + 3 · M_total` (with `Q ≤ u`)!
    2. **EXACT MISS CONSERVATION & STRUCTURAL BOUNDS**:
       `sumGateEntries + totalMerges = M_total = sumGateMisses`, `W_max ≤ M_total ≤ S_active · W_max ≤ S · W_max`!
    3. **EXACT `O(log(W_cap + 1))` BALANCED RB TREE HEIGHT** on every gate!
    4. **THREE EXPLICIT `M_total`-AMORTIZED RAM BOUNDS** (with `W_cap` ONLY inside `log(W_cap + 2)`!):
       - Factored: `≤ on0.ramCost + 260e9 · (B0 + 3) · (n + u + M_total + 1) · (H_max + 1) · natLog2 (W_cap + 2) · (cvRounds B + 1) · (B + 1)^2`
       - Iterated-Log (ZERO `B`!): `O((n + u + M_total + 1) · (H_max + 1) · log(W_cap + 2) · log^2 N_am · log log N_am)`
       - Polylog (ZERO `B`!): `O((n + u + M_total + 1) · (H_max + 1) · log(W_cap + 2) · log^3 N_am)`! -/
theorem theorem_amortized_total_miss_ram_bound
    (n B0 W_cap H_max : Nat) (sched : List OpStepDesc) (on0 : OnlineOpNet)
    (hCons0    : OnlineCacheConservation on0.fused)
    (hEmptySt  : on0.fused.storeLen = 0)
    (hEmptyCnt : on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
                 on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0)
    (hInitDAG  : on0.fused.dag.length ≤ B0 * (n + 1))
    (hInitSLP  : on0.slpLen ≤ B0 * (n + 1))
    (hValid    : SchedValid on0.fused.dag.length sched)
    (hObsW     : maxGateMisses (runIncOnlineOpSched H_max on0 sched).fused.caches ≤ W_cap)
    (hBits     : on0.fused.B = amortCVBits (B0 * (n + 1) + 2 * sched.length) sched.length
                   (runIncOnlineOpSched H_max on0 sched).fused.totalMisses W_cap H_max) :
    let onF := runIncOnlineOpSched H_max on0 sched
    let M_total := onF.fused.totalMisses
    let W_max := maxGateMisses onF.fused.caches
    let S_final := onF.fused.dag.length
    let B := on0.fused.B
    let N_am := n + sched.length + M_total + H_max + natLog2 (W_cap + 1) + 1
    OnlineCacheConservation onF.fused ∧
    sumGateEntries onF.fused.caches + onF.fused.totalMerges = M_total ∧
    M_total = sumGateMisses onF.fused.caches ∧
    W_max ≤ M_total ∧
    M_total ≤ activeGateCount onF.fused.caches * W_max ∧
    M_total ≤ S_final * W_max ∧
    onF.totalQueries ≤ sched.length ∧
    onF.fused.totalCalls ≤ onF.totalQueries + 3 * M_total ∧
    onF.fused.totalCalls ≤ sched.length + 3 * M_total ∧
    (∀ g < onF.fused.caches.length, gateTreeHeight (onF.fused.caches.getD g emptyGateCache).cells ≤ 2 * natLog2 (W_cap + 1)) ∧
    onF.ramCost ≤ on0.ramCost +
      260000000000 * (B0 + 3) * (n + sched.length + M_total + 1) * (H_max + 1) *
      natLog2 (W_cap + 2) * (cvRounds B + 1) * (B + 1) ^ 2 ∧
    onF.ramCost ≤ on0.ramCost +
      amortLogLogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
      natLog2 (W_cap + 2) * (natLog2 N_am + 1) ^ 2 * (natLog2 (natLog2 N_am + 1) + 1) ∧
    onF.ramCost ≤ on0.ramCost +
      amortPolylogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
      natLog2 (W_cap + 2) * (natLog2 N_am + 1) ^ 3 := by
  let _ := hInitDAG
  let onB := bootOnlineOpNet H_max on0
  let onF := runOnlineOpSched H_max onB sched
  let M_total := onF.fused.totalMisses
  let B := on0.fused.B
  have hconsB : OnlineCacheConservation onB.fused := hCons0
  have hcnt := runOnlineOpSched_counters H_max sched onB hconsB hValid
  have hram := runOnlineOpSched_ram_bound H_max W_cap sched onB hconsB hValid hObsW
  rcases hcnt with ⟨hBF, _, hconsF, hdagF, hslpF, _, hqF, _, hslBF, htcF, htmF, _, hamF⟩
  have hB_onB : onB.fused.B = B := rfl
  have hC0 : onB.fused.totalCalls = 0 := hEmptyCnt.1
  have hM0 : onB.fused.totalMisses = 0 := hEmptyCnt.2.1
  have hQ0 : onB.totalQueries = 0 := hEmptyCnt.2.2.2
  have hQ_le : onF.totalQueries ≤ sched.length := by
    dsimp only [onF] at *; rw [hQ0] at hqF; omega
  have hCalls_Q : onF.fused.totalCalls ≤ onF.totalQueries + 3 * M_total := by
    dsimp only [onF, M_total] at *; rw [hC0, hM0, hQ0] at hamF; omega
  have hCalls_u : onF.fused.totalCalls ≤ sched.length + 3 * M_total := by omega
  have hConsEq : sumGateEntries onF.fused.caches + onF.fused.totalMerges = M_total := by
    have hs := sumGateMisses_eq_entries_add_merges (runOnlineOpSched H_max onB sched).fused.caches (fun i hi => (hconsF.2.1 i hi).2)
    have h1 := hconsF.2.2.1; have h2 := hconsF.2.2.2
    dsimp only [onF, M_total]
    omega
  have hW_le_M : maxGateMisses onF.fused.caches ≤ M_total := by
    dsimp only [onF, M_total] at *
    rw [hconsF.2.2.1]; exact maxGateMisses_le_sumGateMisses _
  have hM_le_act : M_total ≤ activeGateCount onF.fused.caches * maxGateMisses onF.fused.caches := by
    dsimp only [onF, M_total] at *
    rw [hconsF.2.2.1]; exact sumGateMisses_le_active_mul_max _
  have hM_le_SW : M_total ≤ onF.fused.dag.length * maxGateMisses onF.fused.caches := by
    dsimp only [onF, M_total] at *
    rw [hconsF.2.2.1, ← hconsF.1]; exact sumGateMisses_le_length_mul_max _
  have hRB_ht : ∀ g < onF.fused.caches.length,
      gateTreeHeight (onF.fused.caches.getD g emptyGateCache).cells ≤ 2 * natLog2 (W_cap + 1) := by
    intro g hg
    dsimp only [onF] at hg ⊢
    exact theorem_gateIntervalTree_height_le_2logW _ W_cap (hconsF.2.1 g hg).1
      (gateCacheEntries_le_W_of_max hconsF (by rw [← hconsF.1]; exact hg) hObsW)
  -- Store capacity `onF.fused.storeLen ≤ 2 ^ B`!
  let S_slp_max := B0 * (n + 1) + 2 * sched.length
  have hCapTot := amortCV_store_cap_bound S_slp_max sched.length M_total W_cap H_max
  have hStFin_cap : onF.fused.storeLen ≤ 2 ^ B := by
    have hstB : onB.fused.storeLen = on0.slpLen * gateNodeBudget B (H_max + 2) := by
      unfold onB bootOnlineOpNet; rw [hEmptySt]; simp [B]
    have h1 : on0.slpLen + 2 * sched.length ≤ S_slp_max + 2 * sched.length := by dsimp only [S_slp_max]; omega
    have hm1 := Nat.mul_le_mul_right (gateNodeBudget B (H_max + 2)) h1
    rw [Nat.add_mul (n := on0.slpLen)] at hm1
    have hm2 := Nat.mul_le_mul_right (onlineOneCallNodes B H_max W_cap)
      (show onF.fused.totalCalls - onB.fused.totalCalls ≤ sched.length + 3 * M_total by rw [hC0]; omega)
    have hlen1 := hram.1
    rw [hB_onB] at hlen1
    have hCapB : (S_slp_max + 2 * sched.length) * gateNodeBudget B (H_max + 2) +
                 (sched.length + 3 * M_total) * onlineOneCallNodes B H_max W_cap ≤ 2 ^ B := by
      dsimp only [B]; rw [hBits]; exact hCapTot
    dsimp only [onF] at hlen1 hm2 ⊢
    omega
  -- Combine boot RAM + schedule RAM into `amortCV_factored_work_bound`!
  have hRam_comb : onF.ramCost ≤ on0.ramCost +
      (20 * sched.length + (B0 * (n + 1) + 2 * sched.length) * gateWorkBudget B (H_max + 2) onF.fused.storeLen +
       (sched.length + 3 * M_total) * onlineOneCallWork B H_max W_cap onF.fused.storeLen) := by
    have hramB : onB.ramCost = on0.ramCost + on0.slpLen * gateWorkBudget B (H_max + 2) onB.fused.storeLen := rfl
    have hgwB := Nat.mul_le_mul_left on0.slpLen (gateWorkBudget_mono (B := B) (H := H_max + 2) hslBF)
    have hmG := Nat.mul_le_mul_right (gateWorkBudget B (H_max + 2) onF.fused.storeLen)
      (show on0.slpLen + 2 * sched.length ≤ B0 * (n + 1) + 2 * sched.length by omega)
    rw [Nat.add_mul (n := on0.slpLen)] at hmG
    have hmW := Nat.mul_le_mul_right (onlineOneCallWork B H_max W_cap onF.fused.storeLen)
      (show onF.fused.totalCalls - onB.fused.totalCalls ≤ sched.length + 3 * M_total by rw [hC0]; omega)
    have hram2 := hram.2
    rw [hB_onB] at hram2
    dsimp only [onF] at hgwB hmG hmW hram2 ⊢
    omega
  have hFact := Nat.le_trans hRam_comb
    (Nat.add_le_add_left (amortCV_factored_work_bound n B0 sched.length M_total W_cap H_max B onF.fused.storeLen hStFin_cap) on0.ramCost)
  -- Derive ZERO-`B` Iterated-Log & Polylog forms!
  let N_am := n + sched.length + M_total + H_max + natLog2 (W_cap + 1) + 1
  let L_am := natLog2 N_am + 1
  let cB := 6 * natLog2 (B0 + 68) + 39
  have hL1 : 1 ≤ L_am := by dsimp only [L_am]; omega
  have hX_le : S_slp_max + sched.length + M_total + natLog2 (W_cap + 1) + H_max + 64 ≤ (B0 + 68) * N_am := by
    have h1 : B0 * (n + 1) ≤ B0 * N_am := Nat.mul_le_mul_left B0 (by dsimp only [N_am]; omega)
    have h2 : 3 * sched.length + M_total + natLog2 (W_cap + 1) + H_max + 64 ≤ 68 * N_am := by dsimp only [N_am]; omega
    rw [Nat.add_mul]; dsimp only [S_slp_max]; omega
  have hlogX : natLog2 (S_slp_max + sched.length + M_total + natLog2 (W_cap + 1) + H_max + 64) ≤
               (natLog2 (B0 + 68) + 1) * L_am := by
    have h1 := Nat.le_trans (natLog2_mono hX_le) (natLog2_mul_le (B0 + 68) N_am)
    have h2 : natLog2 (B0 + 68) * 1 ≤ natLog2 (B0 + 68) * L_am := Nat.mul_le_mul_left _ hL1
    rw [Nat.add_mul, Nat.one_mul]; dsimp only [L_am] at h2 ⊢; omega
  have hB_L : B + 1 ≤ cB * L_am := by
    have h33 : 33 ≤ 33 * L_am := by simpa [Nat.mul_one] using Nat.mul_le_mul_left 33 hL1
    have h6 := Nat.mul_le_mul_left 6 hlogX
    rw [← Nat.mul_assoc] at h6
    have hsp : cB * L_am = 6 * (natLog2 (B0 + 68) + 1) * L_am + 33 * L_am := by
      dsimp only [cB]; rw [← Nat.add_mul]; congr 1
    have hB_un : B = 6 * natLog2 (S_slp_max + sched.length + M_total + natLog2 (W_cap + 1) + H_max + 64) + 32 := by
      dsimp only [B]; rw [hBits]; rfl
    omega
  have hB2_L : (B + 1) ^ 2 ≤ cB ^ 2 * L_am ^ 2 := by
    have hm := nat_pow_mono_base (k := 2) hB_L; rwa [Nat.mul_pow] at hm
  have hcv_L : cvRounds B + 1 ≤ (natLog2 cB + 6) * (natLog2 L_am + 1) :=
    cvRounds_succ_le_mul_loglog B cB L_am hL1 hB_L
  let K := (n + sched.length + M_total + 1) * (H_max + 1) * natLog2 (W_cap + 2)
  have hForm2 : onF.ramCost ≤ on0.ramCost +
      amortLogLogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
      natLog2 (W_cap + 2) * L_am ^ 2 * (natLog2 L_am + 1) := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (260000000000 * (B0 + 3) * K) hcv_L) hB2_L
    have heqL : 260000000000 * (B0 + 3) * K * (cvRounds B + 1) * (B + 1) ^ 2 =
                260000000000 * (B0 + 3) * (n + sched.length + M_total + 1) * (H_max + 1) *
                natLog2 (W_cap + 2) * (cvRounds B + 1) * (B + 1) ^ 2 := by dsimp only [K]; ac_rfl
    have heqR : 260000000000 * (B0 + 3) * K * ((natLog2 cB + 6) * (natLog2 L_am + 1)) * (cB ^ 2 * L_am ^ 2) =
                amortLogLogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
                natLog2 (W_cap + 2) * L_am ^ 2 * (natLog2 L_am + 1) := by
      dsimp only [K, amortLogLogCoeff, cB]; ac_rfl
    rw [heqL, heqR] at hm
    exact Nat.le_trans hFact (Nat.add_le_add_left hm on0.ramCost)
  have hForm3 : onF.ramCost ≤ on0.ramCost +
      amortPolylogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
      natLog2 (W_cap + 2) * L_am ^ 3 := by
    have hll : natLog2 L_am + 1 ≤ 2 * L_am := by have := natLog2_le_self L_am; omega
    have hm := Nat.mul_le_mul_left (amortLogLogCoeff B0 * K * L_am ^ 2) hll
    have heqL : amortLogLogCoeff B0 * K * L_am ^ 2 * (natLog2 L_am + 1) =
                amortLogLogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
                natLog2 (W_cap + 2) * L_am ^ 2 * (natLog2 L_am + 1) := by dsimp only [K]; ac_rfl
    have heqR : amortLogLogCoeff B0 * K * L_am ^ 2 * (2 * L_am) =
                amortPolylogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
                natLog2 (W_cap + 2) * L_am ^ 3 := by
      dsimp only [K, amortPolylogCoeff]
      rw [show L_am ^ 3 = L_am ^ 2 * L_am by rw [Nat.pow_succ]]; ac_rfl
    rw [heqL, heqR] at hm
    exact Nat.le_trans hForm2 (Nat.add_le_add_left hm on0.ramCost)
  exact ⟨hconsF, hConsEq, hconsF.2.2.1, hW_le_M, hM_le_act, hM_le_SW,
         hQ_le, hCalls_Q, hCalls_u, hRB_ht, hFact, hForm2, hForm3⟩

/-- **UNCONDITIONAL `N_M := n + u + M_total + 1` QUADRATIC-POLYLOG & PURE DEGREE `D = 3` COLLAPSE**:
    ZERO hypothesis on `M_total`, ZERO hypothesis on `W_max`, ZERO hypothesis on `H_max`!
    Eliminates `H_max` via `amortUncondHeight` AND eliminates `W_max` via `W_max ≤ M_total`:
    1. `O(N_M^2 · log^3 N_M · log log N_M)`
    2. `O(N_M^2 · log^4 N_M)`
    3. **PURE DEGREE `D = 3` (`O(N_M^3)`)**! -/
theorem theorem_uncond_Mtotal_quadratic_polylog_deg3
    (n B0 M : Nat) (sched : List OpStepDesc) (on0 : OnlineOpNet)
    (hCons0    : OnlineCacheConservation on0.fused)
    (hEmptySt  : on0.fused.storeLen = 0)
    (hEmptyCnt : on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
                 on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0)
    (hInitDAG  : on0.fused.dag.length ≤ B0 * (n + 1))
    (hInitM    : M ≤ B0 * (n + 1))
    (hInitSLP  : on0.slpLen ≤ B0 * (n + 1))
    (hValid    : SchedValid on0.fused.dag.length sched)
    (hBits     :
      let S_max := B0 * (n + 1) + 18 * sched.length
      let S_slp_max := B0 * (n + 1) + 2 * sched.length
      let H := amortUncondHeight M S_max S_slp_max
      let M_tot := (runIncOnlineOpSched H on0 sched).fused.totalMisses
      on0.fused.B = amortUncondCVBits S_max S_slp_max M sched.length M_tot M_tot) :
    let S_max := B0 * (n + 1) + 18 * sched.length
    let S_slp_max := B0 * (n + 1) + 2 * sched.length
    let H := amortUncondHeight M S_max S_slp_max
    let onF := runIncOnlineOpSched H on0 sched
    let M_total := onF.fused.totalMisses
    let N_M := n + sched.length + M_total + 1
    OnlineCacheConservation onF.fused ∧
    onF.fused.totalCalls ≤ sched.length + 3 * M_total ∧
    onF.ramCost ≤ on0.ramCost +
      amortUncondLogLogCoeff B0 * N_M ^ 2 * (natLog2 N_M + 1) ^ 3 * (natLog2 (natLog2 N_M + 1) + 1) ∧
    onF.ramCost ≤ on0.ramCost +
      amortUncondPolylogCoeff B0 * N_M ^ 2 * (natLog2 N_M + 1) ^ 4 ∧
    onF.ramCost ≤ on0.ramCost +
      amortUncondDeg3Coeff B0 * N_M ^ amortGrandDeg := by
  let S_max := B0 * (n + 1) + 18 * sched.length
  let S_slp_max := B0 * (n + 1) + 2 * sched.length
  let H := amortUncondHeight M S_max S_slp_max
  let onF := runIncOnlineOpSched H on0 sched
  let M_total := onF.fused.totalMisses
  let N_M := n + sched.length + M_total + 1
  have hconsF := (runOnlineOpSched_counters H sched (bootOnlineOpNet H on0) hCons0 hValid).2.2.1
  have hObsW : maxGateMisses onF.fused.caches ≤ M_total := by
    rw [show M_total = sumGateMisses onF.fused.caches from hconsF.2.2.1]
    exact maxGateMisses_le_sumGateMisses onF.fused.caches
  have hBase := theorem_amortized_total_miss_ram_bound n B0 M_total H sched on0
    hCons0 hEmptySt hEmptyCnt hInitDAG hInitSLP hValid hObsW hBits
  dsimp only at hBase ⊢
  rcases hBase with ⟨hCF, _, _, _, _, _, _, _, hCalls_u, _, hFact, _, _⟩
  have hN1 : 1 ≤ N_M := by dsimp only [N_M]; omega
  let L_M := natLog2 N_M + 1
  have hL1 : 1 ≤ L_M := by dsimp only [L_M]; omega
  let cBu := 6 * natLog2 (5 * B0 + 135) + 39
  have hH_le : H + 1 ≤ (4 * B0 + 66) * N_M := by
    have hMlog : natLog2 (M + 1) ≤ B0 * N_M + 1 := by
      have h1 := natLog2_le_self (M + 1)
      have h2 : B0 * (n + 1) ≤ B0 * N_M := Nat.mul_le_mul_left B0 (by dsimp only [N_M]; omega)
      omega
    have hSm : S_max ≤ (B0 + 18) * N_M := by
      have h1 : B0 * (n + 1) ≤ B0 * N_M := Nat.mul_le_mul_left B0 (by dsimp only [N_M]; omega)
      have h2 : 18 * sched.length ≤ 18 * N_M := by dsimp only [N_M]; omega
      rw [Nat.add_mul]; dsimp only [S_max]; omega
    have hOC : onlineHeightCap M S_max + 1 ≤ (4 * B0 + 66) * N_M := by
      unfold onlineHeightCap
      have h12 : 12 ≤ 12 * N_M := by omega
      have hsp : (4 * B0 + 66) * N_M = B0 * N_M + 3 * ((B0 + 18) * N_M) + 12 * N_M := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add 3, ← Nat.mul_assoc 3 B0, ← Nat.mul_assoc 3 18]
        have h4 : 4 * B0 = B0 + 3 * B0 := by omega
        have h66 : 66 = 3 * 18 + 12 := by decide
        rw [h4, h66, Nat.add_mul, Nat.add_mul]; omega
      omega
    have hSl : S_slp_max + 2 + 1 ≤ (4 * B0 + 66) * N_M := by
      have h1 : B0 * (n + 1) ≤ B0 * N_M := Nat.mul_le_mul_left B0 (by dsimp only [N_M]; omega)
      have hsp : (4 * B0 + 66) * N_M = B0 * N_M + 3 * B0 * N_M + 66 * N_M := by
        have : 4 * B0 + 66 = B0 + 3 * B0 + 66 := by omega
        rw [this, Nat.add_mul, Nat.add_mul]
      dsimp only [S_slp_max]; omega
    dsimp only [H]; unfold amortUncondHeight; omega
  have hX_le : S_slp_max + sched.length + M_total + natLog2 (M_total + 1) + H + 64 ≤ (5 * B0 + 135) * N_M := by
    have h1 : B0 * (n + 1) ≤ B0 * N_M := Nat.mul_le_mul_left B0 (by dsimp only [N_M]; omega)
    have hml : natLog2 (M_total + 1) ≤ M_total + 1 := natLog2_le_self (M_total + 1)
    have hsp : (5 * B0 + 135) * N_M = B0 * N_M + (4 * B0 + 66) * N_M + 69 * N_M := by
      have : 5 * B0 + 135 = B0 + (4 * B0 + 66) + 69 := by omega
      rw [this]; repeat rw [Nat.add_mul]
    dsimp only [S_slp_max, N_M] at *; omega
  have hlogX : natLog2 (S_slp_max + sched.length + M_total + natLog2 (M_total + 1) + H + 64) ≤
               (natLog2 (5 * B0 + 135) + 1) * L_M := by
    have h1 := Nat.le_trans (natLog2_mono hX_le) (natLog2_mul_le (5 * B0 + 135) N_M)
    have h2 : natLog2 (5 * B0 + 135) * 1 ≤ natLog2 (5 * B0 + 135) * L_M := Nat.mul_le_mul_left _ hL1
    rw [Nat.add_mul, Nat.one_mul]; dsimp only [L_M] at h2 ⊢; omega
  have hB_L : on0.fused.B + 1 ≤ cBu * L_M := by
    have h33 : 33 ≤ 33 * L_M := by simpa [Nat.mul_one] using Nat.mul_le_mul_left 33 hL1
    have h6 := Nat.mul_le_mul_left 6 hlogX
    rw [← Nat.mul_assoc] at h6
    have hsp : cBu * L_M = 6 * (natLog2 (5 * B0 + 135) + 1) * L_M + 33 * L_M := by
      dsimp only [cBu]; rw [← Nat.add_mul]; congr 1
    rw [hBits]; unfold amortUncondCVBits amortCVBits
    dsimp only [H, S_max, S_slp_max, M_total, onF] at h6 ⊢; omega
  have hB2_L : (on0.fused.B + 1) ^ 2 ≤ cBu ^ 2 * L_M ^ 2 := by
    have hm := nat_pow_mono_base (k := 2) hB_L; rwa [Nat.mul_pow] at hm
  have hcv_L : cvRounds on0.fused.B + 1 ≤ (natLog2 cBu + 6) * (natLog2 L_M + 1) :=
    cvRounds_succ_le_mul_loglog on0.fused.B cBu L_M hL1 hB_L
  have hMlog : natLog2 (M_total + 2) ≤ L_M := by
    have h1 : M_total + 2 ≤ 2 * N_M := by dsimp only [N_M]; omega
    exact Nat.le_trans (natLog2_mono h1) (natLog2_two_mul_le N_M)
  have hLL : onF.ramCost ≤ on0.ramCost +
      amortUncondLogLogCoeff B0 * N_M ^ 2 * L_M ^ 3 * (natLog2 L_M + 1) := by
    have hN2 : N_M * (H + 1) ≤ (4 * B0 + 66) * N_M ^ 2 := by
      have hm := Nat.mul_le_mul_left N_M hH_le
      have heq : N_M * ((4 * B0 + 66) * N_M) = (4 * B0 + 66) * N_M ^ 2 := by
        rw [show N_M ^ 2 = N_M * N_M by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
      rwa [heq] at hm
    have hLog : natLog2 (M_total + 2) * (cvRounds on0.fused.B + 1) * (on0.fused.B + 1) ^ 2 ≤
                cBu ^ 2 * (natLog2 cBu + 6) * L_M ^ 3 * (natLog2 L_M + 1) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hMlog hcv_L) hB2_L
      have heq : L_M * ((natLog2 cBu + 6) * (natLog2 L_M + 1)) * (cBu ^ 2 * L_M ^ 2) =
                 cBu ^ 2 * (natLog2 cBu + 6) * L_M ^ 3 * (natLog2 L_M + 1) := by
        rw [show L_M ^ 3 = L_M * L_M ^ 2 by rw [Nat.mul_comm, ← Nat.pow_succ]]; ac_rfl
      rwa [heq] at hm
    have hAll := Nat.mul_le_mul (Nat.mul_le_mul_left (260000000000 * (B0 + 3)) hN2) hLog
    have heqL : 260000000000 * (B0 + 3) * (N_M * (H + 1)) *
                (natLog2 (M_total + 2) * (cvRounds on0.fused.B + 1) * (on0.fused.B + 1) ^ 2) =
                260000000000 * (B0 + 3) * N_M * (H + 1) * natLog2 (M_total + 2) *
                (cvRounds on0.fused.B + 1) * (on0.fused.B + 1) ^ 2 := by ac_rfl
    have heqR : 260000000000 * (B0 + 3) * ((4 * B0 + 66) * N_M ^ 2) *
                (cBu ^ 2 * (natLog2 cBu + 6) * L_M ^ 3 * (natLog2 L_M + 1)) =
                amortUncondLogLogCoeff B0 * N_M ^ 2 * L_M ^ 3 * (natLog2 L_M + 1) := by
      dsimp only [amortUncondLogLogCoeff, cBu]; ac_rfl
    rw [heqL, heqR] at hAll
    exact Nat.le_trans hFact (Nat.add_le_add_left hAll on0.ramCost)
  have hPL : onF.ramCost ≤ on0.ramCost + amortUncondPolylogCoeff B0 * N_M ^ 2 * L_M ^ 4 := by
    have hll : natLog2 L_M + 1 ≤ 2 * L_M := by have := natLog2_le_self L_M; omega
    have hm := Nat.mul_le_mul_left (amortUncondLogLogCoeff B0 * N_M ^ 2 * L_M ^ 3) hll
    have heq : amortUncondLogLogCoeff B0 * N_M ^ 2 * L_M ^ 3 * (2 * L_M) =
               amortUncondPolylogCoeff B0 * N_M ^ 2 * L_M ^ 4 := by
      dsimp only [amortUncondPolylogCoeff]
      rw [show L_M ^ 4 = L_M ^ 3 * L_M by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans hLL (Nat.add_le_add_left hm on0.ramCost)
  have hD3 : onF.ramCost ≤ on0.ramCost + amortUncondDeg3Coeff B0 * N_M ^ amortGrandDeg := by
    have hp4 : L_M ^ 4 ≤ 41 * N_M := natLog2_succ_pow4_le_41_mul hN1
    have hm := Nat.mul_le_mul_left (amortUncondPolylogCoeff B0 * N_M ^ 2) hp4
    have heq : amortUncondPolylogCoeff B0 * N_M ^ 2 * (41 * N_M) =
               amortUncondDeg3Coeff B0 * N_M ^ amortGrandDeg := by
      dsimp only [amortUncondDeg3Coeff, amortGrandDeg]
      rw [show N_M ^ 3 = N_M ^ 2 * N_M by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans hPL (Nat.add_le_add_left hm on0.ramCost)
  exact ⟨hCF, hCalls_u, hLL, hPL, hD3⟩

/-! ### Part 5.3: **COROLLARY A** (`M_total = O(n + u)` -> `O((n + u)^2 · log^3(n + u) · log log(n + u))`
        & PURE DEGREE `D = 3`, EVEN WITHOUT `H_max = O(log N)` AND EVEN WITH HOT GATES `W_max = Θ(u)`!) -/

def corALogLogCoeff (B0 c : Nat) : Nat :=
  let dC := natLog2 (c + 1) + 2
  amortUncondLogLogCoeff B0 * (c + 1) ^ 2 * dC ^ 3 * (natLog2 dC + 2)

def corAPolylogCoeff (B0 c : Nat) : Nat :=
  2 * corALogLogCoeff B0 c

def corADeg3Coeff (B0 c : Nat) : Nat :=
  41 * corAPolylogCoeff B0 c

/-- **HEADLINE THEOREM 2 — COROLLARY A (`theorem_corollaryA_linear_Mtotal_quadratic_polylog_and_deg3`)**:
    Whenever `M_total ≤ c · (n + u + 1)` — **EVEN WITHOUT `H_max = O(log N)` AND EVEN IF HOT GATES HAVE
    `W_max = Θ(u)`!** — `OnlineOpNet` collapses from `66C`'s `O(N^3 · polylog N) / D = 4` DOWN TO:
    1. **`O((n + u)^2 · log^3(n + u) · log log(n + u))`**
    2. **`O((n + u)^2 · log^4(n + u))`**
    3. **PURE DEGREE `D = 3`: `O((n + u)^3)` (`amortGrandDeg = 3`)**! -/
theorem theorem_corollaryA_linear_Mtotal_quadratic_polylog_and_deg3
    (n B0 M c : Nat) (sched : List OpStepDesc) (on0 : OnlineOpNet)
    (hCons0    : OnlineCacheConservation on0.fused)
    (hEmptySt  : on0.fused.storeLen = 0)
    (hEmptyCnt : on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
                 on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0)
    (hInitDAG  : on0.fused.dag.length ≤ B0 * (n + 1))
    (hInitM    : M ≤ B0 * (n + 1))
    (hInitSLP  : on0.slpLen ≤ B0 * (n + 1))
    (hValid    : SchedValid on0.fused.dag.length sched)
    (hBits     :
      let S_max := B0 * (n + 1) + 18 * sched.length
      let S_slp_max := B0 * (n + 1) + 2 * sched.length
      let H := amortUncondHeight M S_max S_slp_max
      let M_tot := (runIncOnlineOpSched H on0 sched).fused.totalMisses
      on0.fused.B = amortUncondCVBits S_max S_slp_max M sched.length M_tot M_tot)
    (hLinM     :
      let S_max := B0 * (n + 1) + 18 * sched.length
      let S_slp_max := B0 * (n + 1) + 2 * sched.length
      let H := amortUncondHeight M S_max S_slp_max
      (runIncOnlineOpSched H on0 sched).fused.totalMisses ≤ c * (n + sched.length + 1)) :
    let S_max := B0 * (n + 1) + 18 * sched.length
    let S_slp_max := B0 * (n + 1) + 2 * sched.length
    let H := amortUncondHeight M S_max S_slp_max
    let onF := runIncOnlineOpSched H on0 sched
    let N0 := n + sched.length + 1
    let L0 := natLog2 N0 + 1
    OnlineCacheConservation onF.fused ∧
    onF.fused.totalCalls ≤ (3 * c + 1) * N0 ∧
    onF.ramCost ≤ on0.ramCost + corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3 * (natLog2 L0 + 1) ∧
    onF.ramCost ≤ on0.ramCost + corAPolylogCoeff B0 c * N0 ^ 2 * L0 ^ 4 ∧
    onF.ramCost ≤ on0.ramCost + corADeg3Coeff B0 c * N0 ^ amortGrandDeg := by
  let S_max := B0 * (n + 1) + 18 * sched.length
  let S_slp_max := B0 * (n + 1) + 2 * sched.length
  let H := amortUncondHeight M S_max S_slp_max
  let onF := runIncOnlineOpSched H on0 sched
  let M_total := onF.fused.totalMisses
  let N0 := n + sched.length + 1
  let N_M := n + sched.length + M_total + 1
  let L0 := natLog2 N0 + 1
  let L_M := natLog2 N_M + 1
  let dC := natLog2 (c + 1) + 2
  have hU := theorem_uncond_Mtotal_quadratic_polylog_deg3 n B0 M sched on0
    hCons0 hEmptySt hEmptyCnt hInitDAG hInitM hInitSLP hValid hBits
  dsimp only at hU ⊢
  rcases hU with ⟨hCF, hCalls, hLL_M, _, _⟩
  have hN0_1 : 1 ≤ N0 := by dsimp only [N0]; omega
  have hL0_1 : 1 ≤ L0 := by dsimp only [L0]; omega
  have hCalls_N0 : onF.fused.totalCalls ≤ (3 * c + 1) * N0 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h1 : 3 * M_total ≤ 3 * (c * N0) := Nat.mul_le_mul_left 3 hLinM
    dsimp only [N0, M_total, onF, H, S_max, S_slp_max] at hCalls h1 ⊢; omega
  have hNM_le : N_M ≤ (c + 1) * N0 := by
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [N_M, N0, M_total, onF, H, S_max, S_slp_max] at hLinM ⊢; omega
  have hNM2 : N_M ^ 2 ≤ (c + 1) ^ 2 * N0 ^ 2 := by
    have hm := nat_pow_mono_base (k := 2) hNM_le; rwa [Nat.mul_pow] at hm
  have hLM_le : L_M ≤ dC * L0 := by
    have h1 := Nat.le_trans (natLog2_mono hNM_le) (natLog2_mul_le (c + 1) N0)
    have h2 : natLog2 (c + 1) * 1 ≤ natLog2 (c + 1) * L0 := Nat.mul_le_mul_left _ hL0_1
    have h3 : 2 * L0 = L0 + L0 := by omega
    have hsp : dC * L0 = natLog2 (c + 1) * L0 + 2 * L0 := by dsimp only [dC]; rw [Nat.add_mul]
    dsimp only [L_M, L0] at *; omega
  have hLM3 : L_M ^ 3 ≤ dC ^ 3 * L0 ^ 3 := by
    have hm := nat_pow_mono_base (k := 3) hLM_le; rwa [Nat.mul_pow] at hm
  have hlogLM : natLog2 L_M + 1 ≤ (natLog2 dC + 2) * (natLog2 L0 + 1) := by
    have h1 := Nat.le_trans (natLog2_mono hLM_le) (natLog2_mul_le dC L0)
    have hll1 : 1 ≤ natLog2 L0 + 1 := by omega
    have h2 : natLog2 dC * 1 ≤ natLog2 dC * (natLog2 L0 + 1) := Nat.mul_le_mul_left _ hll1
    have hsp : (natLog2 dC + 2) * (natLog2 L0 + 1) =
               natLog2 dC * (natLog2 L0 + 1) + 2 * (natLog2 L0 + 1) := Nat.add_mul _ _ _
    omega
  have hLL : onF.ramCost ≤ on0.ramCost + corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3 * (natLog2 L0 + 1) := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (amortUncondLogLogCoeff B0) hNM2) hLM3) hlogLM
    have heqR : amortUncondLogLogCoeff B0 * ((c + 1) ^ 2 * N0 ^ 2) * (dC ^ 3 * L0 ^ 3) *
                ((natLog2 dC + 2) * (natLog2 L0 + 1)) =
                corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3 * (natLog2 L0 + 1) := by
      dsimp only [corALogLogCoeff, dC]; ac_rfl
    rw [heqR] at hmul
    exact Nat.le_trans hLL_M (Nat.add_le_add_left hmul on0.ramCost)
  have hPL : onF.ramCost ≤ on0.ramCost + corAPolylogCoeff B0 c * N0 ^ 2 * L0 ^ 4 := by
    have hll : natLog2 L0 + 1 ≤ 2 * L0 := by have := natLog2_le_self L0; omega
    have hm := Nat.mul_le_mul_left (corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3) hll
    have heq : corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3 * (2 * L0) = corAPolylogCoeff B0 c * N0 ^ 2 * L0 ^ 4 := by
      dsimp only [corAPolylogCoeff]; rw [show L0 ^ 4 = L0 ^ 3 * L0 by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans hLL (Nat.add_le_add_left hm on0.ramCost)
  have hD3 : onF.ramCost ≤ on0.ramCost + corADeg3Coeff B0 c * N0 ^ amortGrandDeg := by
    have hp4 : L0 ^ 4 ≤ 41 * N0 := natLog2_succ_pow4_le_41_mul hN0_1
    have hm := Nat.mul_le_mul_left (corAPolylogCoeff B0 c * N0 ^ 2) hp4
    have heq : corAPolylogCoeff B0 c * N0 ^ 2 * (41 * N0) = corADeg3Coeff B0 c * N0 ^ amortGrandDeg := by
      dsimp only [corADeg3Coeff, amortGrandDeg]; rw [show N0 ^ 3 = N0 ^ 2 * N0 by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans hPL (Nat.add_le_add_left hm on0.ramCost)
  exact ⟨hCF, hCalls_N0, hLL, hPL, hD3⟩

/-- **COROLLARY A' (AVERAGE-MISS FORM `W_avg := M_total / (S + 1) ≤ c_avg` -> PURE `D = 3`!)**:
    Bounded amortized average misses per gate `W_avg ≤ c_avg` AUTOMATICALLY implies `M_total = O(n + u)`
    and collapses total RAM time to `O((n + u)^2 · log^3(n + u) · log log(n + u))` & PURE `D = 3`,
    EVEN IF hot gates spike to `W_max = Θ(u)` AND `H_max = Θ(n + u)`! -/
theorem theorem_corollaryA_avg_miss_const_deg3
    (n B0 M c_avg : Nat) (sched : List OpStepDesc) (on0 : OnlineOpNet)
    (hCons0    : OnlineCacheConservation on0.fused)
    (hEmptySt  : on0.fused.storeLen = 0)
    (hEmptyCnt : on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
                 on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0)
    (hInitDAG  : on0.fused.dag.length ≤ B0 * (n + 1))
    (hInitM    : M ≤ B0 * (n + 1))
    (hInitSLP  : on0.slpLen ≤ B0 * (n + 1))
    (hValid    : SchedValid on0.fused.dag.length sched)
    (hBits     :
      let S_max := B0 * (n + 1) + 18 * sched.length
      let S_slp_max := B0 * (n + 1) + 2 * sched.length
      let H := amortUncondHeight M S_max S_slp_max
      let M_tot := (runIncOnlineOpSched H on0 sched).fused.totalMisses
      on0.fused.B = amortUncondCVBits S_max S_slp_max M sched.length M_tot M_tot)
    (hAvgW     :
      let S_max := B0 * (n + 1) + 18 * sched.length
      let S_slp_max := B0 * (n + 1) + 2 * sched.length
      let H := amortUncondHeight M S_max S_slp_max
      avgGateMisses (runIncOnlineOpSched H on0 sched).fused.caches ≤ c_avg) :
    let S_max := B0 * (n + 1) + 18 * sched.length
    let S_slp_max := B0 * (n + 1) + 2 * sched.length
    let H := amortUncondHeight M S_max S_slp_max
    let onF := runIncOnlineOpSched H on0 sched
    let c := (B0 + 19) * (c_avg + 1)
    let N0 := n + sched.length + 1
    let L0 := natLog2 N0 + 1
    onF.fused.totalMisses ≤ c * N0 ∧
    onF.ramCost ≤ on0.ramCost + corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3 * (natLog2 L0 + 1) ∧
    onF.ramCost ≤ on0.ramCost + corAPolylogCoeff B0 c * N0 ^ 2 * L0 ^ 4 ∧
    onF.ramCost ≤ on0.ramCost + corADeg3Coeff B0 c * N0 ^ amortGrandDeg := by
  let S_max := B0 * (n + 1) + 18 * sched.length
  let S_slp_max := B0 * (n + 1) + 2 * sched.length
  let H := amortUncondHeight M S_max S_slp_max
  let onF := runIncOnlineOpSched H on0 sched
  let N0 := n + sched.length + 1
  have hcnt := runOnlineOpSched_counters H sched (bootOnlineOpNet H on0) hCons0 hValid
  have hconsF := hcnt.2.2.1
  have hdagF := hcnt.2.2.2.1
  have hbr := avgGateMisses_bracket_and_le_max onF.fused.caches
  have hS1 : onF.fused.caches.length + 1 ≤ (B0 + 19) * N0 := by
    have h1 : B0 * (n + 1) ≤ B0 * N0 := Nat.mul_le_mul_left B0 (by dsimp only [N0]; omega)
    have h2 : 18 * sched.length + 1 ≤ 19 * N0 := by dsimp only [N0]; omega
    have hcl : onF.fused.caches.length = onF.fused.dag.length := hconsF.1
    have hdl : onF.fused.dag.length ≤ on0.fused.dag.length + 18 * sched.length := hdagF
    rw [hcl, Nat.add_mul]; omega
  have hLinM : onF.fused.totalMisses ≤ ((B0 + 19) * (c_avg + 1)) * N0 := by
    have h1 : onF.fused.totalMisses ≤ (onF.fused.caches.length + 1) * (avgGateMisses onF.fused.caches + 1) := by
      have hm : sumGateMisses onF.fused.caches < (onF.fused.caches.length + 1) * (avgGateMisses onF.fused.caches + 1) := hbr.2.1
      have hteq : onF.fused.totalMisses = sumGateMisses onF.fused.caches := hconsF.2.2.1
      omega
    have hAvgW' : avgGateMisses onF.fused.caches ≤ c_avg := hAvgW
    have h2 := Nat.mul_le_mul hS1 (by omega : avgGateMisses onF.fused.caches + 1 ≤ c_avg + 1)
    have heq : (B0 + 19) * N0 * (c_avg + 1) = (B0 + 19) * (c_avg + 1) * N0 := by ac_rfl
    rw [heq] at h2
    exact Nat.le_trans h1 h2
  have hA := theorem_corollaryA_linear_Mtotal_quadratic_polylog_and_deg3 n B0 M ((B0 + 19) * (c_avg + 1))
    sched on0 hCons0 hEmptySt hEmptyCnt hInitDAG hInitM hInitSLP hValid hBits hLinM
  dsimp only at hA ⊢
  exact ⟨hLinM, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩

/-! ### Part 5.4: **COROLLARY B** (Conjecture A Near-Linear Time Under Amortized
        `M_total = O((n + u) · log^p(n + u))` AND `H_max = O(log^q(n + u))`,
        **EVEN IF `W_cap` IS POLYNOMIAL (`W_cap ≤ cW · (n + u + 1)^k`, e.g., `W_cap = u^5`)!**) -/

def corBLogLogCoeff (B0 cM cH cW p q k : Nat) : Nat :=
  let dW := natLog2 (cW + 2) + k + 1
  let C_am := 1 + cM * 2 ^ p + cH * 2 ^ q + 2 * dW
  let dA := natLog2 C_am + p + q + 3
  amortLogLogCoeff B0 * (cM + 1) * (cH + 1) * dW * dA ^ 2 * (natLog2 dA + 2)

def corBPolylogCoeff (B0 cM cH cW p q k : Nat) : Nat :=
  2 * corBLogLogCoeff B0 cM cH cW p q k

/-- **HEADLINE THEOREM 3 — COROLLARY B (`theorem_corollaryB_conjA_under_polylog_Mtotal_and_poly_Wmax`)**:
    Because `W_cap` ONLY appears inside `natLog2 (W_cap + 2)` and `amortCVBits` (`natLog2 (W_cap + 1)`),
    amortized `M_total ≤ cM · N0 · (log N0)^p` AND `H_max ≤ cH · (log N0)^q` ALREADY give
    **Conjecture A near-linear time** — **EVEN IF `W_cap` IS POLYNOMIAL OF ANY DEGREE `k` (`W_cap ≤ cW · N0^k`,
    e.g., `W_cap = (n + u + 1)^5`)!**
    - `ramCost ≤ on0.ramCost + corBLogLogCoeff · N0 · L0^(p + q + 3) · (natLog2 L0 + 1)`
    - `ramCost ≤ on0.ramCost + corBPolylogCoeff · N0 · L0^(p + q + 4)`! -/
theorem theorem_corollaryB_conjA_under_polylog_Mtotal_and_poly_Wmax
    (n B0 W_cap H_max cM cH cW p q k : Nat) (sched : List OpStepDesc) (on0 : OnlineOpNet)
    (hCons0    : OnlineCacheConservation on0.fused)
    (hEmptySt  : on0.fused.storeLen = 0)
    (hEmptyCnt : on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
                 on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0)
    (hInitDAG  : on0.fused.dag.length ≤ B0 * (n + 1))
    (hInitSLP  : on0.slpLen ≤ B0 * (n + 1))
    (hValid    : SchedValid on0.fused.dag.length sched)
    (hObsW     : maxGateMisses (runIncOnlineOpSched H_max on0 sched).fused.caches ≤ W_cap)
    (hBits     : on0.fused.B = amortCVBits (B0 * (n + 1) + 2 * sched.length) sched.length
                   (runIncOnlineOpSched H_max on0 sched).fused.totalMisses W_cap H_max)
    (hM_polylog :
      let N0 := n + sched.length + 1
      (runIncOnlineOpSched H_max on0 sched).fused.totalMisses ≤ cM * N0 * (natLog2 N0 + 1) ^ p)
    (hH_polylog :
      let N0 := n + sched.length + 1
      H_max ≤ cH * (natLog2 N0 + 1) ^ q)
    (hW_poly    :
      let N0 := n + sched.length + 1
      W_cap ≤ cW * N0 ^ k) :
    let onF := runIncOnlineOpSched H_max on0 sched
    let N0 := n + sched.length + 1
    let L0 := natLog2 N0 + 1
    OnlineCacheConservation onF.fused ∧
    onF.fused.totalCalls ≤ (3 * cM + 1) * N0 * L0 ^ p ∧
    onF.ramCost ≤ on0.ramCost +
      corBLogLogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 3) * (natLog2 L0 + 1) ∧
    onF.ramCost ≤ on0.ramCost +
      corBPolylogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 4) := by
  let onF := runIncOnlineOpSched H_max on0 sched
  let M_total := onF.fused.totalMisses
  let N0 := n + sched.length + 1
  let L0 := natLog2 N0 + 1
  let N_am := n + sched.length + M_total + H_max + natLog2 (W_cap + 1) + 1
  let L_am := natLog2 N_am + 1
  let dW := natLog2 (cW + 2) + k + 1
  let C_am := 1 + cM * 2 ^ p + cH * 2 ^ q + 2 * dW
  let dA := natLog2 C_am + p + q + 3
  have hN0_1 : 1 ≤ N0 := by dsimp only [N0]; omega
  have hL0_1 : 1 ≤ L0 := by dsimp only [L0]; omega
  have hBase := theorem_amortized_total_miss_ram_bound n B0 W_cap H_max sched on0
    hCons0 hEmptySt hEmptyCnt hInitDAG hInitSLP hValid hObsW hBits
  dsimp only at hBase ⊢
  rcases hBase with ⟨hCF, _, _, _, _, _, _, _, hCalls_u, _, _, hLL_am, _⟩
  -- 1. Call count bound
  have hCalls_B : onF.fused.totalCalls ≤ (3 * cM + 1) * N0 * L0 ^ p := by
    have hLp1 : 1 ≤ L0 ^ p := Nat.pow_pos hL0_1
    have hu : sched.length ≤ N0 * L0 ^ p := by
      have hm := Nat.mul_le_mul_left N0 hLp1
      rw [Nat.mul_one] at hm; dsimp only [N0] at *; omega
    have h3M : 3 * M_total ≤ 3 * cM * N0 * L0 ^ p := by
      have hm := Nat.mul_le_mul_left 3 hM_polylog
      have heq : 3 * (cM * N0 * L0 ^ p) = 3 * cM * N0 * L0 ^ p := by ac_rfl
      rwa [heq] at hm
    have hsp : (3 * cM + 1) * N0 * L0 ^ p = 3 * cM * N0 * L0 ^ p + N0 * L0 ^ p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    have hcu : onF.fused.totalCalls ≤ sched.length + 3 * M_total := hCalls_u
    omega
  -- 2. Logarithmic bound on polynomial W_cap
  have hWlog : natLog2 (W_cap + 2) ≤ dW * L0 := natLog2_poly_bound hN0_1 hW_poly
  have hWlog1 : natLog2 (W_cap + 1) ≤ dW * L0 :=
    Nat.le_trans (natLog2_mono (by omega : W_cap + 1 ≤ W_cap + 2)) hWlog
  -- 3. Polynomial envelope on N_am so log(N_am) = O(log N0)!
  have hL0_le : L0 ≤ 2 * N0 := by have := natLog2_le_self N0; dsimp only [L0, N0] at *; omega
  have hN0_pow_mono : ∀ e1 e2, e1 ≤ e2 → N0 ^ e1 ≤ N0 ^ e2 := fun _ _ h => nat_pow_mono_exp hN0_1 h
  have hN0_le_top : N0 ≤ N0 ^ (p + q + 1) := by
    simpa [Nat.pow_one] using hN0_pow_mono 1 (p + q + 1) (by omega)
  have hM_le_top : M_total ≤ (cM * 2 ^ p) * N0 ^ (p + q + 1) := by
    have h1 : L0 ^ p ≤ 2 ^ p * N0 ^ p := by
      have hm := nat_pow_mono_base (k := p) hL0_le; rwa [Nat.mul_pow] at hm
    have h2 := Nat.le_trans hM_polylog (Nat.mul_le_mul_left (cM * N0) h1)
    have h3 : N0 * N0 ^ p = N0 ^ (p + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have h4 : cM * N0 * (2 ^ p * N0 ^ p) = (cM * 2 ^ p) * N0 ^ (p + 1) := by
      calc cM * N0 * (2 ^ p * N0 ^ p) = (cM * 2 ^ p) * (N0 * N0 ^ p) := by ac_rfl
        _ = (cM * 2 ^ p) * N0 ^ (p + 1) := by rw [h3]
    rw [h4] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left (cM * 2 ^ p) (hN0_pow_mono (p + 1) (p + q + 1) (by omega)))
  have hH_le_top : H_max ≤ (cH * 2 ^ q) * N0 ^ (p + q + 1) := by
    have h1 : L0 ^ q ≤ 2 ^ q * N0 ^ q := by
      have hm := nat_pow_mono_base (k := q) hL0_le; rwa [Nat.mul_pow] at hm
    have h2 := Nat.le_trans hH_polylog (Nat.mul_le_mul_left cH h1)
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left (cH * 2 ^ q) (hN0_pow_mono q (p + q + 1) (by omega)))
  have hW1_le_top : natLog2 (W_cap + 1) ≤ (2 * dW) * N0 ^ (p + q + 1) := by
    have h1 := Nat.le_trans hWlog1 (Nat.mul_le_mul_left dW hL0_le)
    have h2 : dW * (2 * N0) = (2 * dW) * N0 := by ac_rfl
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 * dW) hN0_le_top)
  have hNam_le : N_am ≤ C_am * N0 ^ (p + q + 1) := by
    have hsp : C_am * N0 ^ (p + q + 1) =
               1 * N0 ^ (p + q + 1) + (cM * 2 ^ p) * N0 ^ (p + q + 1) +
               (cH * 2 ^ q) * N0 ^ (p + q + 1) + (2 * dW) * N0 ^ (p + q + 1) := by
      dsimp only [C_am]; repeat rw [Nat.add_mul]
    rw [Nat.one_mul] at hsp
    have hN0_eq : N_am = N0 + M_total + H_max + natLog2 (W_cap + 1) := by dsimp only [N_am, N0]; omega
    omega
  have hLam_le : L_am ≤ dA * L0 := by
    have h1 := Nat.le_trans (natLog2_mono hNam_le) (natLog2_mul_le C_am (N0 ^ (p + q + 1)))
    have h2 := natLog2_pow_le N0 (p + q + 1)
    have h3 : natLog2 C_am * 1 ≤ natLog2 C_am * L0 := Nat.mul_le_mul_left _ hL0_1
    rw [Nat.mul_one] at h3
    have hsp : dA * L0 = natLog2 C_am * L0 + (p + q + 1) * L0 + 2 * L0 := by
      dsimp only [dA]
      have : natLog2 C_am + p + q + 3 = natLog2 C_am + (p + q + 1) + 2 := by omega
      rw [this]; repeat rw [Nat.add_mul]
    dsimp only [L_am, L0] at *; omega
  have hLam2 : L_am ^ 2 ≤ dA ^ 2 * L0 ^ 2 := by
    have hm := nat_pow_mono_base (k := 2) hLam_le; rwa [Nat.mul_pow] at hm
  have hlogLam : natLog2 L_am + 1 ≤ (natLog2 dA + 2) * (natLog2 L0 + 1) := by
    have h1 := Nat.le_trans (natLog2_mono hLam_le) (natLog2_mul_le dA L0)
    have hll1 : 1 ≤ natLog2 L0 + 1 := by omega
    have h2 : natLog2 dA * 1 ≤ natLog2 dA * (natLog2 L0 + 1) := Nat.mul_le_mul_left _ hll1
    have hsp : (natLog2 dA + 2) * (natLog2 L0 + 1) =
               natLog2 dA * (natLog2 L0 + 1) + 2 * (natLog2 L0 + 1) := Nat.add_mul _ _ _
    omega
  -- 4. Combine all factors into N0 · L0^(p + q + 3) · (natLog2 L0 + 1)!
  have hF1 : n + sched.length + M_total + 1 ≤ (cM + 1) * N0 * L0 ^ p := by
    have hLp1 : 1 ≤ L0 ^ p := Nat.pow_pos hL0_1
    have h1 : N0 ≤ N0 * L0 ^ p := by simpa [Nat.mul_one] using Nat.mul_le_mul_left N0 hLp1
    have hMp : M_total ≤ cM * N0 * L0 ^ p := hM_polylog
    have hsp : (cM + 1) * N0 * L0 ^ p = cM * N0 * L0 ^ p + N0 * L0 ^ p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    have hN0_eq : n + sched.length + M_total + 1 = N0 + M_total := by dsimp only [N0]; omega
    omega
  have hF2 : H_max + 1 ≤ (cH + 1) * L0 ^ q := by
    have hLq1 : 1 ≤ L0 ^ q := Nat.pow_pos hL0_1
    have hHp : H_max ≤ cH * L0 ^ q := hH_polylog
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hLL : onF.ramCost ≤ on0.ramCost +
      corBLogLogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 3) * (natLog2 L0 + 1) := by
    have hmul := Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left (amortLogLogCoeff B0) hF1) hF2) hWlog)
        hLam2)
      hlogLam
    have hPowEq : L0 ^ p * L0 ^ q * L0 * L0 ^ 2 = L0 ^ (p + q + 3) := by
      rw [← Nat.pow_add, show L0 ^ (p + q) * L0 = L0 ^ (p + q + 1) by rw [Nat.pow_succ],
          ← Nat.pow_add]
    have heqR : amortLogLogCoeff B0 * ((cM + 1) * N0 * L0 ^ p) * ((cH + 1) * L0 ^ q) *
                (dW * L0) * (dA ^ 2 * L0 ^ 2) * ((natLog2 dA + 2) * (natLog2 L0 + 1)) =
                corBLogLogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 3) * (natLog2 L0 + 1) := by
      dsimp only [corBLogLogCoeff, dW, C_am, dA]
      rw [← hPowEq]; ac_rfl
    rw [heqR] at hmul
    exact Nat.le_trans hLL_am (Nat.add_le_add_left hmul on0.ramCost)
  have hPL : onF.ramCost ≤ on0.ramCost +
      corBPolylogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 4) := by
    have hll : natLog2 L0 + 1 ≤ 2 * L0 := by have := natLog2_le_self L0; omega
    have hm := Nat.mul_le_mul_left (corBLogLogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 3)) hll
    have heq : corBLogLogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 3) * (2 * L0) =
               corBPolylogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 4) := by
      dsimp only [corBPolylogCoeff]
      rw [show L0 ^ (p + q + 4) = L0 ^ (p + q + 3) * L0 by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans hLL (Nat.add_le_add_left hm on0.ramCost)
  exact ⟨hCF, hCalls_B, hLL, hPL⟩

/-- Concrete specialization of Corollary B: EVEN AT `W_cap = (n + u + 1)^5`, linear `M_total ≤ cM · (n + u + 1)`
    and `H_max ≤ cH · log(n + u + 1)` yield Conjecture A `O((n + u) · log^4(n + u) · log log(n + u))`! -/
theorem theorem_corollaryB_quasilinear_W_u5_witness
    (n B0 H_max cM cH : Nat) (sched : List OpStepDesc) (on0 : OnlineOpNet)
    (hCons0    : OnlineCacheConservation on0.fused)
    (hEmptySt  : on0.fused.storeLen = 0)
    (hEmptyCnt : on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
                 on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0)
    (hInitDAG  : on0.fused.dag.length ≤ B0 * (n + 1))
    (hInitSLP  : on0.slpLen ≤ B0 * (n + 1))
    (hValid    : SchedValid on0.fused.dag.length sched)
    (hObsW     : maxGateMisses (runIncOnlineOpSched H_max on0 sched).fused.caches ≤ (n + sched.length + 1) ^ 5)
    (hBits     : on0.fused.B = amortCVBits (B0 * (n + 1) + 2 * sched.length) sched.length
                   (runIncOnlineOpSched H_max on0 sched).fused.totalMisses ((n + sched.length + 1) ^ 5) H_max)
    (hM_lin    : (runIncOnlineOpSched H_max on0 sched).fused.totalMisses ≤ cM * (n + sched.length + 1))
    (hH_log    : H_max ≤ cH * (natLog2 (n + sched.length + 1) + 1)) :
    let onF := runIncOnlineOpSched H_max on0 sched
    let N0 := n + sched.length + 1
    let L0 := natLog2 N0 + 1
    onF.ramCost ≤ on0.ramCost + corBLogLogCoeff B0 cM cH 1 0 1 5 * N0 * L0 ^ 4 * (natLog2 L0 + 1) ∧
    onF.ramCost ≤ on0.ramCost + corBPolylogCoeff B0 cM cH 1 0 1 5 * N0 * L0 ^ 5 := by
  have hB := theorem_corollaryB_conjA_under_polylog_Mtotal_and_poly_Wmax
    n B0 ((n + sched.length + 1) ^ 5) H_max cM cH 1 0 1 5 sched on0
    hCons0 hEmptySt hEmptyCnt hInitDAG hInitSLP hValid hObsW hBits
    (by simpa [Nat.pow_zero, Nat.mul_one] using hM_lin)
    (by simpa [Nat.pow_one] using hH_log)
    (by simp)
  exact ⟨hB.2.2.1, hB.2.2.2⟩

/-! ### Part 5.5: **HEADLINE THEOREM 4 — STRICT DOMINATION OVER `66C` & UNBOUNDED SPIKE SEPARATION** -/

/-- Explicit parametric witness cache list with `S = k + 1` gates:
    1 hot gate with `W_max = k` misses + `k` cold gates with `1` miss each!
    Gives `M_total = 2 * k`, `W_max = k`, `S * W_max = k * (k + 1)`, `W_avg ≤ 1`,
    and unbounded `S * W_max / M_total = (k + 1) / 2` separation! -/
def hotGateCache (k : Nat) : OnlineGateCache := ⟨none, .leaf, k, k⟩
def coldGateCache : OnlineGateCache := ⟨none, .leaf, 1, 1⟩

def spikeWitnessCaches (k : Nat) : List OnlineGateCache :=
  hotGateCache k :: List.replicate k coldGateCache

theorem sumGateMisses_replicate_cold (k : Nat) :
    sumGateMisses (List.replicate k coldGateCache) = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, sumGateMisses, ih]
    dsimp only [coldGateCache]; omega

theorem maxGateMisses_replicate_cold (k : Nat) :
    maxGateMisses (List.replicate k coldGateCache) ≤ 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [List.replicate_succ, maxGateMisses]
    change max 1 (maxGateMisses (List.replicate m coldGateCache)) ≤ 1
    omega

theorem spikeWitnessCaches_exact (k : Nat) (hk : 1 ≤ k) :
    let cs := spikeWitnessCaches k
    cs.length = k + 1 ∧
    sumGateMisses cs = 2 * k ∧
    maxGateMisses cs = k ∧
    cs.length * maxGateMisses cs = k * (k + 1) ∧
    avgGateMisses cs ≤ 1 ∧
    (k + 1) * sumGateMisses cs = 2 * (cs.length * maxGateMisses cs) := by
  unfold spikeWitnessCaches
  have hsum : sumGateMisses (hotGateCache k :: List.replicate k coldGateCache) = 2 * k := by
    rw [sumGateMisses, sumGateMisses_replicate_cold]; dsimp only [hotGateCache]; omega
  have hmax : maxGateMisses (hotGateCache k :: List.replicate k coldGateCache) = k := by
    rw [maxGateMisses]; have hm := maxGateMisses_replicate_cold k; dsimp only [hotGateCache]
    exact Nat.max_eq_left (Nat.le_trans hm hk)
  have hlen : (hotGateCache k :: List.replicate k coldGateCache).length = k + 1 := by
    simp [List.length_replicate]
  have havg : avgGateMisses (hotGateCache k :: List.replicate k coldGateCache) ≤ 1 := by
    unfold avgGateMisses; rw [hsum, hlen]
    have hkp : k + 1 + 1 = k + 2 := by omega
    rw [hkp]
    have hdiv := Nat.div_add_mod (2 * k) (k + 2)
    by_cases h2 : 2 ≤ 2 * k / (k + 2)
    · have hm := Nat.mul_le_mul_left (k + 2) h2
      omega
    · omega
  refine ⟨hlen, hsum, hmax, by rw [hlen, hmax, Nat.mul_comm], havg, ?_⟩
  rw [hlen, hsum, hmax]; ac_rfl

/-- **HEADLINE THEOREM 4 (`theorem_strict_domination_over_66C`)**:
    1. On EVERY cache state `cs` and query count `Q`, `67C2`'s `Q + 3 · M_total` NEVER exceeds `66C`'s `Q + 3 · S · W_max`!
    2. For EVERY `k ≥ 1`, `spikeWitnessCaches k` witnesses an arbitrarily large `Ω(k)` separation:
       `S · W_max = k · (k + 1)` vs `M_total = 2 · k` (`(S · W_max) / M_total = (k + 1) / 2 -> ∞` while `W_avg ≤ 1`)! -/
theorem theorem_strict_domination_over_66C :
    (∀ (Q : Nat) (cs : List OnlineGateCache),
      Q + 3 * sumGateMisses cs ≤ Q + 3 * (cs.length * maxGateMisses cs)) ∧
    (∀ k : Nat, 1 ≤ k →
      let cs := spikeWitnessCaches k
      cs.length = k + 1 ∧
      sumGateMisses cs = 2 * k ∧
      maxGateMisses cs = k ∧
      avgGateMisses cs ≤ 1 ∧
      (k + 1) * sumGateMisses cs = 2 * (cs.length * maxGateMisses cs)) := by
  refine ⟨fun Q cs => ?_, fun k hk => ?_⟩
  · have h := sumGateMisses_le_length_mul_max cs; omega
  · have h := spikeWitnessCaches_exact k hk
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩


/-! ============================================================================
    SECTION 6: Empty-Foundation Executable Witnesses (`rfl` / `decide` ONLY —
               ZERO foundations, not even `propext` or `Quot.sound`!)
    ============================================================================ -/

/-- Concrete `DetLCStore` test fixture with `.sym`, `.run`, and `.blk` nodes. -/
def sampleDetLCStore : DetLCStore :=
  [ .sym 0,                 -- id 0: "0"
    .sym 1,                 -- id 1: "1"
    .run 0 4 1 4,           -- id 2: "0000" (lvl 1, len 4)
    .blk [2, 1] 2 5,        -- id 3: "00001" (lvl 2, len 5)
    .blk [2, 0] 2 5 ]       -- id 4: "00000" (lvl 2, len 5)

/-- Witness 1 (Empty foundation): `detLCLCPTopDown` returns exact LCP `4` matching `listLCPNat`,
    with `0` store mutations (`lcpNodeBudget = 0`)! -/
theorem witness_pure_topDownLCP :
    (detLCLCPTopDown 8 4 sampleDetLCStore 3 4).1 = 4 ∧
    listLCPNat (flattenNode sampleDetLCStore 3) (flattenNode sampleDetLCStore 4) = 4 ∧
    lcpNodeBudget 8 4 = 0 := by
  decide

/-- Concrete 7-cell Okasaki RB `GateIntervalTree` built strictly by `gateRBInsert`. -/
def sampleRBTree7 : GateIntervalTree :=
  let t0 := GateIntervalTree.leaf
  let t1 := (gateRBInsert ⟨0, 0, 1, 1⟩ t0).1
  let t2 := (gateRBInsert ⟨0, 2, 3, 2⟩ t1).1
  let t3 := (gateRBInsert ⟨0, 4, 5, 3⟩ t2).1
  let t4 := (gateRBInsert ⟨1, 0, 2, 4⟩ t3).1
  let t5 := (gateRBInsert ⟨1, 3, 5, 5⟩ t4).1
  let t6 := (gateRBInsert ⟨2, 0, 1, 6⟩ t5).1
  (gateRBInsert ⟨2, 2, 4, 7⟩ t6).1

/-- Witness 2 (Empty foundation): 7-entry Okasaki RB `GateIntervalTree` obeys
    `gateTreeSize = 7`, `gateTreeHeight ≤ 2 * natLog2 8 = 6`, exact hit & miss lookup! -/
theorem witness_pure_gateIntervalTree_rb :
    gateTreeSize sampleRBTree7 = 7 ∧
    gateTreeHeight sampleRBTree7 ≤ 2 * natLog2 (7 + 1) ∧
    (gateRBLookup 1 4 sampleRBTree7).1 = some ⟨1, 3, 5, 5⟩ ∧
    (gateRBLookup 3 0 sampleRBTree7).1 = none := by
  decide

/-- Concrete 4-gate `OnlineFusedState` executing 4 online queries (hits + misses) from empty caches. -/
def sampleOnlineTraceResult : OnlineFusedState × Nat :=
  let s0 := emptyOnlineFusedState 4 true
  let s1 := addOnlineGates s0 [.id, .genxPow 1, .genXPow 1, .cat 1 2]
  runOnlineQueryTrace 1 s1
    [ (3, (0, 0)), (3, (0, 0)), (2, (1, 0)), (3, (2, 0)) ]

/-- Witness 3 (Empty foundation): live multi-query trace obeys `totalCalls ≤ 4 + 3 * M_total`,
    `totalHits ≥ 2`, `sumGateEntries + totalMerges = M_total`, `W_max ≤ M_total < S * W_max`! -/
theorem witness_pure_onlineFused_trace :
    let stF := sampleOnlineTraceResult.1
    stF.totalCalls ≤ 4 + 3 * stF.totalMisses ∧
    2 ≤ stF.totalHits ∧
    sumGateEntries stF.caches + stF.totalMerges = stF.totalMisses ∧
    stF.totalMisses = sumGateMisses stF.caches ∧
    maxGateMisses stF.caches ≤ stF.totalMisses ∧
    stF.totalMisses < stF.dag.length * maxGateMisses stF.caches := by
  decide

/-- Witness 4 (Empty foundation): `spikeWitnessCaches 20` exhibits a `10.5×` spike ratio
    (`S = 21`, `W_max = 20`, `M_total = 40`, `S * W_max = 420`, `W_avg = 1`) via pure reduction! -/
theorem witness_pure_spike_separation_20 :
    let cs := spikeWitnessCaches 20
    cs.length = 21 ∧
    maxGateMisses cs = 20 ∧
    sumGateMisses cs = 40 ∧
    cs.length * maxGateMisses cs = 420 ∧
    avgGateMisses cs = 1 ∧
    10 * sumGateMisses cs < cs.length * maxGateMisses cs := by
  decide

/-- Witness 4b: `spikeWitnessCaches 100` exhibits a `50.5×` spike ratio (`S = 101`, `W_max = 100`, `M_total = 200`, `S * W_max = 10,100`)! -/
theorem witness_spike_separation_100 :
    let cs := spikeWitnessCaches 100
    cs.length = 101 ∧
    maxGateMisses cs = 100 ∧
    sumGateMisses cs = 200 ∧
    cs.length * maxGateMisses cs = 10100 ∧
    avgGateMisses cs ≤ 1 ∧
    50 * sumGateMisses cs < cs.length * maxGateMisses cs := by
  have h := spikeWitnessCaches_exact 100 (by decide)
  refine ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  rw [h.2.1, h.2.2.2.1]; decide

/-- Witness 5 (Empty foundation): `amortGrandDeg = 3 < 4` (`75 -> 7 -> 5 -> 4 -> 3`),
    tight `pow4_succ_le_41_mul_pow2` check at `k = 5`, and `cvRounds 64 = 3`! -/
theorem witness_pure_deg3_and_pow4_tight :
    amortGrandDeg = 3 ∧
    amortGrandDeg < 4 ∧
    (5 + 1) ^ 4 ≤ 41 * 2 ^ 5 ∧
    natLog2 1024 = 10 ∧
    cvRounds 64 = 3 := by
  decide

/-! ============================================================================
    SECTION 7: GRAND CONSTRUCTIVE MASTER CAPSTONE (`track67c2_amortized_mtotal_deg3_online_master`)
    ============================================================================ -/

/-- **TRACK 67C2 GRAND CONSTRUCTIVE MASTER THEOREM (`track67c2_amortized_mtotal_deg3_online_master`)**:
    Unites ALL SIX Track 67C2 machine-verified results inside a single standalone, `Init`-only,
    100% constructive, zero-retired-seam theorem:
    1. **Balanced `O(log W)` Okasaki RB `GateIntervalTree`** (`height ≤ 2 · ⌊log₂(W + 1)⌋`, exact `entries' + dm = entries + 1`);
    2. **Zero-Allocation `H^1` `TopDownLCP` & `O(log(W + 2) · H · r · B^2)` Per-Call Bound** (`lcpNodeBudget = 0`);
    3. **Headline Theorem 1 (`theorem_amortized_total_miss_ram_bound`)**:
       exact `totalCalls ≤ Q + 3 · M_total`, exact conservation `entries + merges = M_total`,
       `W_max ≤ M_total ≤ S_active · W_max ≤ S · W_max`, and `O((n + u + M_total + 1) · (H + 1) · log(W_cap + 2) · log^2 N · log log N)` RAM;
    4. **Unconditional `N_M := n + u + M_total + 1` Collapse & Corollary A (`M_total = O(n + u)` -> `O((n + u)^2 · log^3 · log log)` & PURE `D = 3`)**:
       EVEN WITHOUT `H_max = O(log N)` AND EVEN IF HOT GATES SPIKE TO `W_max = Θ(u)` (`75 -> 7 -> 5 -> 4 -> 3`, `25×` collapse!);
    5. **Corollary B (Conjecture A Near-Linear Under `M_total = O(u · polylog u) ∧ H_max = O(polylog u)`, EVEN AT POLYNOMIAL `W_cap = O(u^k)`)**;
    6. **Strict Domination Over `66C` & Unbounded `Ω(k)` Spike Separation**! -/
theorem track67c2_amortized_mtotal_deg3_online_master :
    -- (1) Okasaki RB GateIntervalTree O(log W) balance & conservation
    (∀ gc W, GateCacheBalanced gc → gateCacheEntries gc ≤ W →
      gateTreeHeight gc.cells ≤ 2 * natLog2 (W + 1)) ∧
    -- (2) Zero-allocation TopDownLCP & H^1 · log(W + 2) per-call RAM bound
    (lcpNodeBudget 64 32 = 0 ∧
     ∀ B H W St, St ≤ 2 ^ B →
      onlineOneCallWork B H W St ≤
        80000000000 * natLog2 (W + 2) * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) ∧
    -- (3) Exact M_total amortized total-miss RAM bound (with W_cap ONLY inside log(W_cap + 2)!)
    (∀ n B0 W_cap H_max sched on0,
      OnlineCacheConservation on0.fused →
      on0.fused.storeLen = 0 →
      (on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
       on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0) →
      on0.fused.dag.length ≤ B0 * (n + 1) →
      on0.slpLen ≤ B0 * (n + 1) →
      SchedValid on0.fused.dag.length sched →
      maxGateMisses (runIncOnlineOpSched H_max on0 sched).fused.caches ≤ W_cap →
      on0.fused.B = amortCVBits (B0 * (n + 1) + 2 * sched.length) sched.length
                      (runIncOnlineOpSched H_max on0 sched).fused.totalMisses W_cap H_max →
      let onF := runIncOnlineOpSched H_max on0 sched
      let M_total := onF.fused.totalMisses
      let N_am := n + sched.length + M_total + H_max + natLog2 (W_cap + 1) + 1
      onF.fused.totalCalls ≤ onF.totalQueries + 3 * M_total ∧
      onF.ramCost ≤ on0.ramCost +
        amortLogLogCoeff B0 * (n + sched.length + M_total + 1) * (H_max + 1) *
        natLog2 (W_cap + 2) * (natLog2 N_am + 1) ^ 2 * (natLog2 (natLog2 N_am + 1) + 1)) ∧
    -- (4) Corollary A: M_total ≤ c · (n + u + 1) => O((n+u)^2 · log^3 · log log) & PURE D = 3 (ZERO H_max hypothesis!)
    (∀ n B0 M c sched on0,
      OnlineCacheConservation on0.fused →
      on0.fused.storeLen = 0 →
      (on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
       on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0) →
      on0.fused.dag.length ≤ B0 * (n + 1) →
      M ≤ B0 * (n + 1) →
      on0.slpLen ≤ B0 * (n + 1) →
      SchedValid on0.fused.dag.length sched →
      (let S_max := B0 * (n + 1) + 18 * sched.length
       let S_slp_max := B0 * (n + 1) + 2 * sched.length
       let H := amortUncondHeight M S_max S_slp_max
       let M_tot := (runIncOnlineOpSched H on0 sched).fused.totalMisses
       on0.fused.B = amortUncondCVBits S_max S_slp_max M sched.length M_tot M_tot) →
      (let S_max := B0 * (n + 1) + 18 * sched.length
       let S_slp_max := B0 * (n + 1) + 2 * sched.length
       let H := amortUncondHeight M S_max S_slp_max
       (runIncOnlineOpSched H on0 sched).fused.totalMisses ≤ c * (n + sched.length + 1)) →
      let S_max := B0 * (n + 1) + 18 * sched.length
      let S_slp_max := B0 * (n + 1) + 2 * sched.length
      let H := amortUncondHeight M S_max S_slp_max
      let onF := runIncOnlineOpSched H on0 sched
      let N0 := n + sched.length + 1
      let L0 := natLog2 N0 + 1
      onF.ramCost ≤ on0.ramCost + corALogLogCoeff B0 c * N0 ^ 2 * L0 ^ 3 * (natLog2 L0 + 1) ∧
      onF.ramCost ≤ on0.ramCost + corADeg3Coeff B0 c * N0 ^ amortGrandDeg) ∧
    -- (5) Corollary B: Conjecture A near-linear under polylog M_total & polylog H_max, EVEN AT polynomial W_cap = cW · N0^k!
    (∀ n B0 W_cap H_max cM cH cW p q k sched on0,
      OnlineCacheConservation on0.fused →
      on0.fused.storeLen = 0 →
      (on0.fused.totalCalls = 0 ∧ on0.fused.totalMisses = 0 ∧
       on0.fused.totalMerges = 0 ∧ on0.totalQueries = 0) →
      on0.fused.dag.length ≤ B0 * (n + 1) →
      on0.slpLen ≤ B0 * (n + 1) →
      SchedValid on0.fused.dag.length sched →
      maxGateMisses (runIncOnlineOpSched H_max on0 sched).fused.caches ≤ W_cap →
      on0.fused.B = amortCVBits (B0 * (n + 1) + 2 * sched.length) sched.length
                      (runIncOnlineOpSched H_max on0 sched).fused.totalMisses W_cap H_max →
      (runIncOnlineOpSched H_max on0 sched).fused.totalMisses ≤ cM * (n + sched.length + 1) * (natLog2 (n + sched.length + 1) + 1) ^ p →
      H_max ≤ cH * (natLog2 (n + sched.length + 1) + 1) ^ q →
      W_cap ≤ cW * (n + sched.length + 1) ^ k →
      let onF := runIncOnlineOpSched H_max on0 sched
      let N0 := n + sched.length + 1
      let L0 := natLog2 N0 + 1
      onF.ramCost ≤ on0.ramCost + corBLogLogCoeff B0 cM cH cW p q k * N0 * L0 ^ (p + q + 3) * (natLog2 L0 + 1)) ∧
    -- (6) Strict domination over 66C + unbounded Ω(k) spike separation
    ((∀ Q cs, Q + 3 * sumGateMisses cs ≤ Q + 3 * (cs.length * maxGateMisses cs)) ∧
     (∀ k, 1 ≤ k →
      let cs := spikeWitnessCaches k
      sumGateMisses cs = 2 * k ∧ maxGateMisses cs = k ∧ avgGateMisses cs ≤ 1 ∧
      (k + 1) * sumGateMisses cs = 2 * (cs.length * maxGateMisses cs))) := by
  refine ⟨theorem_gateIntervalTree_height_le_2logW,
          ⟨rfl, onlineOneCallWork_height_bound⟩,
          fun n B0 W_cap H_max sched on0 h1 h2 h3 h4 h5 h6 h7 h8 => ?_,
          fun n B0 M c sched on0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_,
          fun n B0 W_cap H_max cM cH cW p q k sched on0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => ?_,
          ⟨theorem_strict_domination_over_66C.1, fun k hk => ?_⟩⟩
  · have h := theorem_amortized_total_miss_ram_bound n B0 W_cap H_max sched on0 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · have h := theorem_corollaryA_linear_Mtotal_quadratic_polylog_and_deg3 n B0 M c sched on0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  · have h := theorem_corollaryB_conjA_under_polylog_Mtotal_and_poly_Wmax n B0 W_cap H_max cM cH cW p q k sched on0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact h.2.2.1
  · have h := theorem_strict_domination_over_66C.2 k hk
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end S8S10.AmortizedTotalMissOnlineOpNet
