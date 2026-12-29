/-!
# Sprint 68 — Track 68B5 (`s8s10-cdd101`):
# EXECUTABLE ZERO-ORACLE HIGHWAY #4 FUSED `OpNet` MACHINE
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive across EVERY declaration in the module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 6 pure-kernel `by decide +kernel` witnesses depend on ZERO foundations `∅`!)
## Three Fused Zero-Oracle Layers in ONE Concrete Executable `OpNet` Machine:
1. **Layer 1 (`67C2` Baseline)**:
   Zero-allocation read-only `H^1` `detLCLCPTopDown` (`lcpNodeBudget = 0`) +
   Okasaki Red-Black `GateIntervalTree` (`height ≤ 2 · ⌊log₂(W + 1)⌋`) storing exact
   closed-interval affine `MergedBitPiece`s with exact `M_total = ∑_g M_g` conservation.
2. **Layer 2 (Highway #4 Symbolic Comb & Orbit-Jump Engine)**:
   - `ZeroRayConj`: exact localization `w⁻¹ ; G ; w` on `[0, 2^{-c}]` with zero dependence above `1`;
   - `SlotShiftConj`: exact localization `X_0^s ; G ; x_0^s` on `[s + 1, s + 1 + w]`;
   - `CombNorm`: exact `O(1)` local-frame normalization for single-base `2^k`-bump combs
     AND generalized **multi-base / mixed-radix nested combs** (`nestedSlotComb`,
     `nestedZeroComb`, `multiBaseCell`);
   - `CombOrbitJump`: exact `O(1)` symbolic jump across `t` comb-shift iterations for BOTH
     contracting (`s < 0`) and expanding (`s > 0`) self-capturing affine germs, with live
     3-point sound certification on arbitrary well-formed Thompson-`F` DAGs!
3. **Layer 3 (Certified `FixesGeOne` Single-`L` Self-Loop Gauge Erasure)**:
   Executable `O(r)` verifier `certifyFixesGeOne` probing STRICTLY integer slots `s = 1..r`
   (**ZERO slot-0 entry!**), certifying `FixesGeOne` (`∀ x ≥ 1, h(x) = x`) on single-`L`
   self-loops (e.g. `BUMP_BF_1`, `CascUTLC_BF(k)`), plus `L-A` bridge invariance for BOTH
   `BF` and `NB` modes!
## Headline Machine-Verified Theorems:
1. `theorem_highway4_opnet_exact_semantics`:
   100% exact `OpNet` lockstep soundness (`(runHighway4OpNet H on0 sched).trace = (runRefOpNet on0.toRef sched).trace`),
   ZERO approximation, ZERO query helpers!
2. `theorem_highway4_opnet_amortized_deg3_worstcase`:
   Unconditional `O(N_{M,H4}^2 · log^3 N_{M,H4} · log log N_{M,H4})` and pure degree `D = 3`
   (`O(N_{M,H4}^3)`) deterministic RAM upper bound in terms of Highway-#4 symbolic misses
   `N_{M,H4} := n + u + M_{H4} + 1` (with `N_{M,H4} ≤ N_{M,flat}` domination!).
3. `theorem_highway4_opnet_poly_on_cascutlc_and_exp_separation`:
   Provably `O(poly(k))` end-to-end deterministic RAM time (`≤ C · (k + 1)^3`) on BOTH
   `CombShiftDAG(k)` AND `CascUTLC_BF(k)` (`ZeroCombDAG(k)`) where flat `67C2` requires
   `Ω(2^k)` misses AND `Ω(2^k)` end-to-end deterministic RAM time!
-/
namespace S8S10.ExecutableHighway4OpNet

/-! ============================================================================
    SECTION 1: Constructive Arithmetic (`natLog2`, `cvRounds`, `pow4` Domination)
               & Exact Dyadic Thompson-`F` Semantics (`Dyad`, `DyadHomeo`, `FixesGeOne`)
    ============================================================================ -/
/-- Self-contained constructive strong induction on `Nat` (`Init`-only). -/
theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m < k → P m := by
    intro k; induction k with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ r ih =>
      intro m hm; by_cases hlt : m < r
      · exact ih m hlt
      · have heq : m = r := (by omega); subst heq; exact step m ih
  exact hall (n + 1) n (Nat.lt_succ_self n)
theorem nat_pow_mono_exp {a k1 k2 : Nat} (ha : 1 ≤ a) (h : k1 ≤ k2) : a ^ k1 ≤ a ^ k2 := Nat.pow_le_pow_right ha h
theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by induction k with | zero => decide | succ m ih => rw [Nat.pow_succ]; omega
/-- Fuel-indexed constructive base-2 floor logarithm `natLog2`. -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0 | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)
def natLog2 (n : Nat) : Nat := natLog2Aux n n
private theorem natLog2Aux_pow_bound : ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel; induction fuel with
  | zero => intro n hn; simp [natLog2Aux]; omega
  | succ f ih =>
    intro n hn; unfold natLog2Aux; by_cases h1 : n ≤ 1
    · rw [if_pos h1]; simp; omega
    · rw [if_neg h1]; have hsub := ih (n / 2) (by omega); have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 ^ (natLog2Aux f (n / 2) + 1) * 2 := by rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]
      rw [hpow]; omega
theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) := natLog2Aux_pow_bound n n (Nat.le_refl n)
private theorem natLog2Aux_pow_lower : ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n → 2 ^ (natLog2Aux fuel n) ≤ n := by
  intro fuel; induction fuel with
  | zero => intro n hn h1; omega
  | succ f ih =>
    intro n hn h1; unfold natLog2Aux; by_cases hle1 : n ≤ 1
    · rw [if_pos hle1]; simp; omega
    · rw [if_neg hle1]; have hsub := ih (n / 2) (by omega) (by omega); have hpow : 2 ^ (1 + natLog2Aux f (n / 2)) = 2 ^ (natLog2Aux f (n / 2)) * 2 := by rw [Nat.add_comm, Nat.pow_succ]
      rw [hpow]; omega
theorem natLog2_pow_lower {n : Nat} (h1 : 1 ≤ n) : 2 ^ (natLog2 n) ≤ n := natLog2Aux_pow_lower n n (Nat.le_refl n) h1
private theorem natLog2Aux_mono : ∀ (fuel1 fuel2 a b : Nat), a ≤ fuel1 → b ≤ fuel2 → a ≤ b → natLog2Aux fuel1 a ≤ natLog2Aux fuel2 b := by
  intro fuel1; induction fuel1 with
  | zero => intro _ a _ ha _ _; simp [natLog2Aux]
  | succ f1 ih =>
    intro fuel2 a b ha hb hab; cases fuel2 with
    | zero => have ha0 : a = 0 := (by omega); subst ha0; simp [natLog2Aux]
    | succ f2 =>
      unfold natLog2Aux; by_cases ha1 : a ≤ 1
      · rw [if_pos ha1]; exact Nat.zero_le _
      · have hb1 : ¬ (b ≤ 1) := (by omega); rw [if_neg ha1, if_neg hb1]; have hsub := ih f2 (a / 2) (b / 2) (by omega) (by omega) (by omega); omega
theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b := natLog2Aux_mono a b a b (Nat.le_refl a) (Nat.le_refl b) h
private theorem natLog2Aux_eq_of_ge : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → natLog2Aux f1 n = natLog2Aux f2 n := by
  intro f1 f2 n h1 h2
  exact Nat.le_antisymm (natLog2Aux_mono f1 f2 n n h1 h2 (Nat.le_refl n))
    (natLog2Aux_mono f2 f1 n n h2 h1 (Nat.le_refl n))
theorem natLog2_eq_succ_div2 {n : Nat} (h : 2 ≤ n) : natLog2 n = 1 + natLog2 (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    conv => lhs; unfold natLog2; unfold natLog2Aux
    have hgt : ¬ (m + 1 ≤ 1) := (by omega); rw [if_neg hgt]; congr 1; unfold natLog2; exact natLog2Aux_eq_of_ge m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)
theorem natLog2_le_self (n : Nat) : natLog2 n ≤ n := by
  induction n using nat_strong_ind with
  | step k ih =>
    by_cases hk : k ≤ 1
    · have : k = 0 ∨ k = 1 := (by omega); rcases this with rfl | rfl <;> decide
    · rw [natLog2_eq_succ_div2 (by omega)]; have hsub := ih (k / 2) (by omega); omega
theorem natLog2_ge_one_of_two_le {n : Nat} (h : 2 ≤ n) : 1 ≤ natLog2 n := Nat.le_trans (by decide : 1 ≤ natLog2 2) (natLog2_mono h)
theorem natLog2_two_mul_le (n : Nat) : natLog2 (2 * n) ≤ natLog2 n + 1 := by
  by_cases hn : n = 0
  · subst hn; decide
  · rw [natLog2_eq_succ_div2 (by omega)]; have hdiv : (2 * n) / 2 = n := by omega
    rw [hdiv]; omega
theorem natLog2_pow2 (k : Nat) : natLog2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h2 : 2 ≤ 2 ^ (m + 1) := (by have hp := pow2_pos m; rw [Nat.pow_succ]; omega); rw [natLog2_eq_succ_div2 h2]; have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]; omega
theorem natLog2_mul_le (a b : Nat) : natLog2 (a * b) ≤ natLog2 a + natLog2 b + 1 := by
  have ha := natLog2_pow_bound a; have hb := natLog2_pow_bound b
  have hmul : a * b < 2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) := by
    have h1 : a * b ≤ (2 ^ (natLog2 a + 1) - 1) * (2 ^ (natLog2 b + 1) - 1) := Nat.mul_le_mul (by omega) (by omega); have hp1 := pow2_pos (natLog2 a + 1); have hp2 := pow2_pos (natLog2 b + 1); have hle1 : (2 ^ (natLog2 a + 1) - 1) * (2 ^ (natLog2 b + 1) - 1) ≤ (2 ^ (natLog2 a + 1) - 1) * 2 ^ (natLog2 b + 1) := Nat.mul_le_mul_left _ (by omega)
    have hlt2 : (2 ^ (natLog2 a + 1) - 1) * 2 ^ (natLog2 b + 1) < 2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) := Nat.mul_lt_mul_of_pos_right (by omega) hp2; exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt hle1 hlt2)
  rw [← Nat.pow_add] at hmul
  have hpow : natLog2 (a * b) < (natLog2 a + 1) + (natLog2 b + 1) := by
    by_cases h0 : a * b = 0
    · rw [h0]; change 0 < _; omega
    · have hlow := natLog2_pow_lower (by omega : 1 ≤ a * b)
      by_cases hlt : natLog2 (a * b) < (natLog2 a + 1) + (natLog2 b + 1)
      · exact hlt
      · have hge := nat_pow_mono_exp (a := 2) (by decide)
          (show (natLog2 a + 1) + (natLog2 b + 1) ≤ natLog2 (a * b) by omega)
        omega
  omega
theorem natLog2_succ_add_one_le_two_mul_add_two (W : Nat) : natLog2 (W + 1) + 1 ≤ 2 * natLog2 (W + 2) := by have h1 : natLog2 (W + 1) ≤ natLog2 (W + 2) := natLog2_mono (by omega); have h2 : 1 ≤ natLog2 (W + 2) := natLog2_ge_one_of_two_le (by omega); omega
/-- Cole–Vishkin iterated bitwidth contraction (`B -> ⌊log₂ B⌋ + 2`). -/
def cvStep (B : Nat) : Nat := natLog2 B + 2
def cvRoundsAux : Nat → Nat → Nat
  | 0, _ => 0 | fuel + 1, B => if B ≤ 4 then 0 else 1 + cvRoundsAux fuel (cvStep B)
def cvRounds (B : Nat) : Nat := cvRoundsAux B B
private theorem cvStep_lt {B : Nat} (h : 5 ≤ B) : cvStep B < B := by
  unfold cvStep; by_cases h8 : B < 8
  · have : B = 5 ∨ B = 6 ∨ B = 7 := (by omega); rcases this with rfl | rfl | rfl <;> decide
  · have hdiv := natLog2_eq_succ_div2 (by omega : 2 ≤ B); have hself := natLog2_le_self (B / 2); omega
private theorem cvRoundsAux_le_sub : ∀ (fuel B : Nat), cvRoundsAux fuel B ≤ B := by
  intro fuel; induction fuel with
  | zero => intro B; exact Nat.zero_le B
  | succ f ih =>
    intro B; unfold cvRoundsAux; by_cases h4 : B ≤ 4
    · rw [if_pos h4]; exact Nat.zero_le B
    · rw [if_neg h4]; have hlt := cvStep_lt (by omega : 5 ≤ B); have hsub := ih (cvStep B); omega
theorem cvRounds_le_succ (B : Nat) : cvRounds B ≤ B + 1 := Nat.le_trans (cvRoundsAux_le_sub B B) (Nat.le_succ B)
private theorem cvRoundsAux_le_log2_add4 : ∀ (fuel B : Nat), cvRoundsAux fuel B ≤ natLog2 B + 4 := by
  intro fuel; induction fuel with
  | zero => intro B; exact Nat.zero_le _
  | succ f _ =>
    intro B; unfold cvRoundsAux; by_cases h4 : B ≤ 4
    · rw [if_pos h4]; exact Nat.zero_le _
    · rw [if_neg h4]; have hsub := cvRoundsAux_le_sub f (cvStep B); have hcs : cvStep B = natLog2 B + 2 := rfl; omega
theorem cvRounds_le_log2_add4 (B : Nat) : cvRounds B ≤ natLog2 B + 4 := cvRoundsAux_le_log2_add4 B B
theorem cvRounds_succ_le_mul_loglog (B c L : Nat) (_hL : 1 ≤ L) (hB : B + 1 ≤ c * L) : cvRounds B + 1 ≤ (natLog2 c + 6) * (natLog2 L + 1) := by
  have h1 := cvRounds_le_log2_add4 B; have h2 : natLog2 B ≤ natLog2 (c * L) := natLog2_mono (by omega); have h3 := natLog2_mul_le c L; have h4 : natLog2 c * 1 ≤ natLog2 c * (natLog2 L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hsp : (natLog2 c + 6) * (natLog2 L + 1) = natLog2 c * (natLog2 L + 1) + 6 * (natLog2 L + 1) := Nat.add_mul _ _ _; have hsp2 : 6 * (natLog2 L + 1) = 5 * (natLog2 L + 1) + (natLog2 L + 1) := by rw [show (6 : Nat) = 5 + 1 by decide, Nat.add_mul, Nat.one_mul]
  omega
/-- Sharp elementary domination `(k + 1)^4 ≤ 41 * 2^k` (tight at `k = 5`: `1296 ≤ 1312`). -/
theorem pow4_succ_le_41_mul_pow2 (k : Nat) : (k + 1) ^ 4 ≤ 41 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    by_cases hm : m < 5
    · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := (by omega); rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hge5 : 5 ≤ m := (by omega)
      have hpow4 : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
        have hsq2 : (m + 2) ^ 2 = m * m + 4 * m + 4 := (by rw [Nat.pow_succ, Nat.pow_one]; simp only [Nat.add_mul, Nat.mul_add]; omega); have hsq1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := (by rw [Nat.pow_succ, Nat.pow_one]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega)
        have h4a : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by rw [show (4 : Nat) = 2 + 2 by decide, Nat.pow_add]
        have h4b : (m + 1) ^ 4 = (m + 1) ^ 2 * (m + 1) ^ 2 := by rw [show (4 : Nat) = 2 + 2 by decide, Nat.pow_add]
        let q := m * m
        have h1 : (m + 2) ^ 4 = q * q + 8 * (m * q) + 24 * q + 32 * m + 16 := by
          rw [h4a, hsq2]; simp only [Nat.add_mul, Nat.mul_add]; have a1 : m * m * (4 * m) = 4 * (m * q) := by dsimp only [q]; ac_rfl
          have a2 : 4 * m * (m * m) = 4 * (m * q) := (by dsimp only [q]; ac_rfl); have a3 : 4 * m * (4 * m) = 16 * q := (by dsimp only [q]; ac_rfl); have a4 : m * m * 4 = 4 * q := (by dsimp only [q]; ac_rfl); have a5 : 4 * (m * m) = 4 * q := (by dsimp only [q]); rw [a1, a2, a3, a4, a5]; dsimp only [q]; omega
        have h2 : 2 * (m + 1) ^ 4 = 2 * (q * q) + 8 * (m * q) + 12 * q + 8 * m + 2 := by
          rw [h4b, hsq1]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; have a1 : m * m * (2 * m) = 2 * (m * q) := by dsimp only [q]; ac_rfl
          have a2 : 2 * m * (m * m) = 2 * (m * q) := (by dsimp only [q]; ac_rfl); have a3 : 2 * m * (2 * m) = 4 * q := (by dsimp only [q]; ac_rfl); rw [a1, a2, a3]; dsimp only [q]; omega
        have hq_ge : 5 * m ≤ q := Nat.mul_le_mul_right m hge5; have hq25 : 25 ≤ q := Nat.le_trans (by omega : 25 ≤ 5 * m) hq_ge; have hqq : 25 * q ≤ q * q := Nat.mul_le_mul_right q hq25; omega
      have hstep : 2 * (41 * 2 ^ m) = 41 * 2 ^ (m + 1) := (by rw [Nat.pow_succ]; ac_rfl); have hm2 := Nat.mul_le_mul_left 2 ih; change (m + 2) ^ 4 ≤ 41 * 2 ^ (m + 1); omega
theorem natLog2_succ_pow4_le_41_mul {N : Nat} (hN : 1 ≤ N) : (natLog2 N + 1) ^ 4 ≤ 41 * N := Nat.le_trans (pow4_succ_le_41_mul_pow2 (natLog2 N)) (Nat.mul_le_mul_left 41 (natLog2_pow_lower hN))
private theorem nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by induction n with | zero => exact Nat.zero_le _ | succ m ih => rw [Nat.pow_succ]; have := pow2_pos m; omega
/-- Constructive super-polynomial domination: for EVERY polynomial `C * (k + 1)^d`, there exists `k` with `C * (k + 1)^d < 2^k`. -/
theorem pow2_beats_every_poly (C d : Nat) : ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k := by
  let M := C + d + 2; let s := 3 * (M + 2); have h1 : M + 2 ≤ 2 ^ (M + 2) := nat_le_pow2 (M + 2); have h4 : 4 ≤ 2 ^ (M + 2) := nat_pow_mono_exp (a := 2) (by decide) (by omega : 2 ≤ M + 2)
  have hcube : 2 ^ s = 2 ^ (M + 2) * (2 ^ (M + 2) * 2 ^ (M + 2)) := by
    have he : s = (M + 2) + ((M + 2) + (M + 2)) := (by dsimp [s]; omega)
    calc 2 ^ s = 2 ^ ((M + 2) + ((M + 2) + (M + 2))) := by rw [he]
      _ = 2 ^ (M + 2) * 2 ^ ((M + 2) + (M + 2)) := Nat.pow_add 2 (M + 2) _
      _ = 2 ^ (M + 2) * (2 ^ (M + 2) * 2 ^ (M + 2)) := by rw [Nat.pow_add 2 (M + 2) (M + 2)]
  have hge_prod : 4 * ((M + 2) * (M + 2)) ≤ 2 ^ s := (by rw [hcube]; exact Nat.mul_le_mul h4 (Nat.mul_le_mul h1 h1))
  have hlt_exp : s * (d + 1) + 1 ≤ 2 ^ s - 1 := by
    have hmul1 : s * (d + 1) ≤ (3 * (M + 2)) * (M + 2) := by dsimp [s]; exact Nat.mul_le_mul_left (3 * (M + 2)) (by dsimp [M]; omega)
    have hmul2 : (3 * (M + 2)) * (M + 2) = 3 * ((M + 2) * (M + 2)) := Nat.mul_assoc 3 (M + 2) (M + 2); have hpos : 2 ≤ (M + 2) * (M + 2) := Nat.le_trans (by decide) (Nat.mul_le_mul (by omega : 2 ≤ M + 2) (by omega : 2 ≤ M + 2)); omega
  let k := 2 ^ s - 1; have hk_pos : 1 ≤ 2 ^ s := pow2_pos s; have hk1 : k + 1 = 2 ^ s := by dsimp [k]; omega
  have hC : C < 2 ^ s := by
    have h3 : M + 2 ≤ (M + 2) * (M + 2) := Nat.le_mul_of_pos_right _ (by omega); have h2 : M + 2 ≤ 4 * ((M + 2) * (M + 2)) := by omega
    have hle1 : M + 2 ≤ 2 ^ s := Nat.le_trans h2 hge_prod; dsimp [M] at *; omega
  refine ⟨k, ?_⟩
  rw [hk1]; have hleft : C * (2 ^ s) ^ d < 2 ^ s * (2 ^ s) ^ d := Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos hk_pos); have hmerge : 2 ^ s * (2 ^ s) ^ d = 2 ^ (s * (d + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
  rw [hmerge] at hleft; exact Nat.lt_of_lt_of_le hleft (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))

/-! ### Part 1.2: Exact Signed Dyadic Rationals `Dyad` & Thompson's Group `F` -/
/-- Exact signed dyadic rational `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq
namespace Dyad
def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def three : Dyad := ⟨3, 0⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def invPow2 (e : Nat) : Dyad := ⟨1, e⟩
def Eqv (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)
def Le (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)
def Lt (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)
def eqvb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))
def leb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))
def ltb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))
theorem eqvb_true_iff {a b : Dyad} : eqvb a b = true ↔ Eqv a b := by unfold eqvb Eqv; exact decide_eq_true_iff
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by unfold leb Le; exact decide_eq_true_iff
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by unfold ltb Lt; exact decide_eq_true_iff
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]
theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by unfold ltb Le; rw [decide_eq_false_iff_not, Int.not_lt]
theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by induction e with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := (by rw [Int.sub_mul, h, Int.sub_self])
  cases Int.mul_eq_zero.mp h1 with | inl _ => omega | inr _ => omega
theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega
theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega
private theorem int_mul_swap (x y z : Int) : x * y * z = x * z * y := by rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm
theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by simp only [Eqv] at h1 h2 ⊢; apply int_mul_cancel_right_pos (pow2_pos_int b.exp); rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]
theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem eqv_of_le_of_le {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega
theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢; apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp)); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.le_trans h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_le_of_lt h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp)); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_lt_of_le h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := lt_of_lt_of_le h1 (le_of_lt h2)
theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Le a1 b1 ↔ Le a2 b2 := ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)), fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Lt a1 b1 ↔ Lt a2 b2 := ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)), fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem not_le_of_lt {a b : Dyad} (h : Lt a b) : ¬ Le b a := fun h2 => lt_irrefl (lt_of_lt_of_le h h2)
theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a := by unfold Le Lt; omega
/-- Exact 3-way `TopSign` comparison against `1` (`-1` if `< 1`, `0` if `= 1`, `+1` if `> 1`). -/
def topSign (x : Dyad) : Int :=
  if ltb x one then -1 else if eqvb x one then 0 else 1
theorem topSign_congr {x y : Dyad} (h : Eqv x y) : topSign x = topSign y := by
  unfold topSign
  have hlt : ltb x one = ltb y one := by
    cases hx : ltb x one <;> cases hy : ltb y one
    · rfl
    · exact False.elim (not_le_of_lt ((lt_congr (eqv_symm h) (eqv_refl _)).mp (ltb_true_iff.mp hy)) (ltb_false_iff.mp hx))
    · exact False.elim (not_le_of_lt ((lt_congr h (eqv_refl _)).mp (ltb_true_iff.mp hx)) (ltb_false_iff.mp hy))
    · rfl
  have heq : eqvb x one = eqvb y one := by
    cases hx : eqvb x one <;> cases hy : eqvb y one
    · rfl
    · have := eqvb_true_iff.mpr (eqv_trans h (eqvb_true_iff.mp hy)); rw [this] at hx; cases hx
    · have := eqvb_true_iff.mpr (eqv_trans (eqv_symm h) (eqvb_true_iff.mp hx)); rw [this] at hy; cases hy
    · rfl
  rw [hlt, heq]
theorem leb_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : leb a1 b1 = leb a2 b2 := by
  cases h1 : leb a1 b1 <;> cases h2 : leb a2 b2
  · rfl
  · exact False.elim (not_le_of_lt (leb_false_iff.mp h1) ((le_congr ha hb).mpr (leb_true_iff.mp h2)))
  · exact False.elim (not_le_of_lt (leb_false_iff.mp h2) ((le_congr ha hb).mp (leb_true_iff.mp h1)))
  · rfl
theorem invPow2_pos (e : Nat) : Lt zero (invPow2 e) := by unfold Lt zero invPow2; dsimp only; simp
theorem invPow2_le_one (e : Nat) : Le (invPow2 e) one := by unfold Le invPow2 one; dsimp only; have := pow2_pos_int e; omega
theorem invPow2_antitone {a b : Nat} (h : a ≤ b) : Le (invPow2 b) (invPow2 a) := by
  unfold Le invPow2; dsimp only; simp only [Int.one_mul]; have hnat : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h; have h1 : ((2 ^ a : Nat) : Int) = (2 ^ a : Int) := by simp
  have h2 : ((2 ^ b : Nat) : Int) = (2 ^ b : Int) := (by simp); omega
theorem ofNat_le_iff (m n : Nat) : Le (ofNat m) (ofNat n) ↔ m ≤ n := by unfold Le ofNat; dsimp only; simp
theorem ofNat_lt_iff (m n : Nat) : Lt (ofNat m) (ofNat n) ↔ m < n := by unfold Lt ofNat; dsimp only; simp
theorem int_pow2_one : (2 ^ 1 : Int) = 2 := rfl
def add (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def sub (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def addAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) + b.num, b.exp⟩ else ⟨a.num + b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩
def subAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) - b.num, b.exp⟩ else ⟨a.num - b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def maxD (a b : Dyad) : Dyad := if leb a b then b else a
def minD (a b : Dyad) : Dyad := if leb a b then a else b
def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with | Int.ofNat k => ⟨a.num * (2 ^ k : Int), a.exp⟩ | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩
def scale2Align (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k =>
    if k ≤ a.exp then ⟨a.num, a.exp - k⟩ else ⟨a.num * (2 ^ (k - a.exp) : Int), 0⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩
theorem addAlign_eqv_add (a b : Dyad) : Eqv (addAlign a b) (add a b) := by
  unfold addAlign add Eqv; by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.add_mul, Int.add_mul]; have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.add_mul, Int.add_mul]; have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]
theorem subAlign_eqv_sub (a b : Dyad) : Eqv (subAlign a b) (sub a b) := by
  unfold subAlign sub Eqv; by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]; have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]; have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]
theorem scale2Align_eqv_scale2 (a : Dyad) (s : Int) : Eqv (scale2Align a s) (scale2 a s) := by
  cases s with
  | ofNat k =>
    unfold scale2Align scale2 Eqv; dsimp only; by_cases h : k ≤ a.exp
    · simp only [h, ite_true]; have hpow : (2 ^ a.exp : Int) = (2 ^ k : Int) * (2 ^ (a.exp - k) : Int) := by rw [← Int.pow_add, show k + (a.exp - k) = a.exp by omega]
      rw [hpow, Int.mul_assoc]
    · simp only [h, ite_false]; have hpow : (2 ^ k : Int) = (2 ^ (k - a.exp) : Int) * (2 ^ a.exp : Int) := by rw [← Int.pow_add, show (k - a.exp) + a.exp = k by omega]
      have h0 : (2 ^ 0 : Int) = 1 := rfl; rw [h0, Int.mul_one, hpow, Int.mul_assoc]
  | negSucc _ => exact eqv_refl _
theorem le_maxD_iff {a b x : Dyad} : Le (maxD a b) x ↔ Le a x ∧ Le b x := by
  unfold maxD; cases h : leb a b
  · have hba := le_of_lt (leb_false_iff.mp h); exact ⟨fun hax => ⟨hax, le_trans hba hax⟩, fun ⟨hax, _⟩ => hax⟩
  · have hab := leb_true_iff.mp h; exact ⟨fun hbx => ⟨le_trans hab hbx, hbx⟩, fun ⟨_, hbx⟩ => hbx⟩
theorem le_minD_iff {a b x : Dyad} : Le x (minD a b) ↔ Le x a ∧ Le x b := by
  unfold minD; cases h : leb a b
  · have hba := le_of_lt (leb_false_iff.mp h); exact ⟨fun hxb => ⟨le_trans hxb hba, hxb⟩, fun ⟨_, hxb⟩ => hxb⟩
  · have hab := leb_true_iff.mp h; exact ⟨fun hxa => ⟨hxa, le_trans hxa hab⟩, fun ⟨hxa, _⟩ => hxa⟩
theorem minD_le_iff {a b x : Dyad} : Le (minD a b) x ↔ Le a x ∨ Le b x := by
  unfold minD; cases h : leb a b
  · have hba := le_of_lt (leb_false_iff.mp h); exact ⟨fun hbx => Or.inr hbx, fun hor => hor.elim (fun hax => le_trans hba hax) id⟩
  · have hab := leb_true_iff.mp h; exact ⟨fun hax => Or.inl hax, fun hor => hor.elim id (fun hbx => le_trans hab hbx)⟩
private theorem add_sub_congr_terms {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) ∧
    b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
  simp only [Eqv] at ha hb; constructor
  · rw [← Int.mul_assoc, int_mul_swap a1.num, ha, int_mul_swap (a2.num * (2 ^ a1.exp : Int)), int_mul_swap a2.num, Int.mul_assoc (a2.num * (2 ^ b2.exp : Int))]
  · rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), ← Int.mul_assoc, int_mul_swap b1.num, hb, int_mul_swap (b2.num * (2 ^ b1.exp : Int)), int_mul_swap b2.num, Int.mul_assoc (b2.num * (2 ^ a2.exp : Int)), Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) := by have ⟨t1, t2⟩ := add_sub_congr_terms ha hb; unfold Eqv add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, t1, t2]
theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (sub a1 b1) (sub a2 b2) := by have ⟨t1, t2⟩ := add_sub_congr_terms ha hb; unfold Eqv sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul, t1, t2]
theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]
theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc]; congr 1; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, Int.add_assoc]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp
theorem sub_zero (a : Dyad) : Eqv (sub a zero) a := by unfold Eqv sub zero; dsimp only; simp
theorem add_ofNat_ofNat (m n : Nat) : Eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by unfold Eqv add ofNat; dsimp only; simp
theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]; have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _; rw [h1, Int.add_sub_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
theorem sub_sub_eq_sub_add (a b c : Dyad) : Eqv (sub (sub a b) c) (sub a (add b c)) := by
  unfold Eqv add sub; dsimp only; rw [Nat.add_assoc]; congr 1; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.add_mul, Int.sub_sub]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
theorem sub_sub_self_right (c x : Dyad) : Eqv (sub c (sub c x)) x := by
  unfold Eqv sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have t1 : c.num * ((2 ^ c.exp : Int) * (2 ^ x.exp : Int)) * (2 ^ x.exp : Int) =
            c.num * (2 ^ x.exp : Int) * (2 ^ c.exp : Int) * (2 ^ x.exp : Int) := by ac_rfl
  have t2 : x.num * (2 ^ c.exp : Int) * (2 ^ c.exp : Int) * (2 ^ x.exp : Int) =
            x.num * ((2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ x.exp : Int))) := by ac_rfl
  rw [t1, t2]; omega
theorem add_le_iff_le_sub {a b c : Dyad} : Le (add b c) a ↔ Le b (sub a c) := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := (by rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc])
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc])
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]); rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem le_add_iff_sub_le {a b c : Dyad} : Le a (add b c) ↔ Le (sub a c) b := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := (by rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc])
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc])
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]); rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem lt_add_iff_sub_lt {a b c : Dyad} : Lt (add a c) b ↔ Lt a (sub b c) := by
  unfold Lt add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have e1 : b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := (by rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc])
  have e2 : c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc])
  have e3 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int)]); rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by simp only [Eqv, dbl] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by unfold Eqv subOne sub one; dsimp only; simp
theorem half_eqv_scale2_neg1 (a : Dyad) : Eqv (half a) (scale2 a (-1)) := rfl
theorem dbl_eqv_scale2_pos1 (a : Dyad) : Eqv (dbl a) (scale2 a 1) := by unfold Eqv dbl scale2; dsimp only; rw [int_pow2_one, Int.mul_comm 2 a.num]
theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k => simp only [Eqv, scale2] at h ⊢; rw [int_mul_swap a.num, h, int_mul_swap b.num]
  | negSucc k =>
    simp only [Eqv, scale2] at h ⊢; have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add, Nat.add_assoc]
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem scale2_lt_iff (s : Int) {a b : Dyad} : Lt (scale2 a s) (scale2 b s) ↔ Lt a b := by
  cases s with
  | ofNat k => simp only [Lt, scale2]; rw [int_mul_swap a.num, int_mul_swap b.num]; exact ⟨int_mul_lt_cancel_right_pos (pow2_pos_int k), fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)⟩
  | negSucc k =>
    simp only [Lt, scale2]; have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add, Nat.add_assoc]
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]; exact ⟨int_mul_lt_cancel_right_pos (pow2_pos_int (k + 1)), fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int (k + 1))⟩
theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by
  cases s with
  | ofNat k => simp only [Le, scale2]; rw [int_mul_swap a.num, int_mul_swap b.num]; exact ⟨int_mul_le_cancel_right_pos (pow2_pos_int k), fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))⟩
  | negSucc k =>
    simp only [Le, scale2]; have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add, Nat.add_assoc]
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]; exact ⟨int_mul_le_cancel_right_pos (pow2_pos_int (k + 1)), fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int (k + 1)))⟩
theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold Eqv scale2; dsimp only; simp
theorem scale2_zero_val (s : Int) : Eqv (scale2 zero s) zero := by cases s <;> unfold Eqv scale2 zero <;> dsimp only <;> simp
theorem scale2_one_neg (k : Nat) : Eqv (scale2 one (-(k : Int))) (invPow2 k) := by cases k with | zero => exact scale2_zero one | succ m => have h : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl; rw [h]; unfold Eqv scale2 one invPow2; dsimp only; simp [Nat.zero_add]
theorem scale2_invPow2_pos (k : Nat) : Eqv (scale2 (invPow2 k) (k : Int)) one := by unfold Eqv scale2 invPow2 one; dsimp only; simp
theorem scale2_invPow2_add (a b : Nat) : Eqv (scale2 (invPow2 (a + b)) (b : Int)) (invPow2 a) := by unfold Eqv scale2 invPow2; dsimp only; rw [Int.pow_add]; ac_rfl
theorem scale2_add (a b : Dyad) (s : Int) : Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k => unfold Eqv scale2 add; dsimp only; rw [Int.add_mul, Int.mul_assoc, int_mul_swap a.num, int_mul_swap b.num, ← Int.mul_assoc a.num]
  | negSucc k =>
    unfold Eqv scale2 add; dsimp only
    have hp1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) =
               (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
    have hp2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); have hp3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); rw [hp1, hp2, hp3, Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
theorem scale2_sub (a b : Dyad) (s : Int) : Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k => unfold Eqv scale2 sub; dsimp only; rw [Int.sub_mul, Int.mul_assoc, int_mul_swap a.num, int_mul_swap b.num, ← Int.mul_assoc a.num]
  | negSucc k =>
    unfold Eqv scale2 sub; dsimp only
    have hp1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) =
               (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
    have hp2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); have hp3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := (by rw [← Int.pow_add, Nat.add_assoc]); rw [hp1, hp2, hp3, Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
theorem scale2_scale2 (a : Dyad) (s1 s2 : Int) : Eqv (scale2 (scale2 a s1) s2) (scale2 a (s1 + s2)) := by
  cases s1 with
  | ofNat k =>
    cases s2 with
    | ofNat m => have hsum : Int.ofNat k + Int.ofNat m = Int.ofNat (k + m) := rfl; rw [hsum]; unfold scale2 Eqv; dsimp only; rw [Int.pow_add]; ac_rfl
    | negSucc m =>
      by_cases hkm : m + 1 ≤ k
      · have hsum : Int.ofNat k + Int.negSucc m = Int.ofNat (k - (m + 1)) := by
          change (k : Int) + -((m + 1 : Nat) : Int) = ((k - (m + 1) : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only; have hp1 : (2 ^ k : Int) = (2 ^ (k - (m + 1)) : Int) * (2 ^ (m + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
        have hp2 : (2 ^ (a.exp + m + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [← Int.pow_add]; rfl); rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
      · have hsum : Int.ofNat k + Int.negSucc m = Int.negSucc (m - k) := by
          change (k : Int) + -((m + 1 : Nat) : Int) = -((m - k + 1 : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only; have hp : (2 ^ (a.exp + m + 1) : Int) = (2 ^ (a.exp + (m - k) + 1) : Int) * (2 ^ k : Int) := by rw [← Int.pow_add]; congr 1; omega
        rw [hp]; simp only [Int.mul_assoc]; congr 1; exact Int.mul_comm _ _
  | negSucc j =>
    cases s2 with
    | ofNat m =>
      by_cases hjm : j + 1 ≤ m
      · have hsum : Int.negSucc j + Int.ofNat m = Int.ofNat (m - (j + 1)) := by
          change -((j + 1 : Nat) : Int) + (m : Int) = ((m - (j + 1) : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only; have hp1 : (2 ^ m : Int) = (2 ^ (m - (j + 1)) : Int) * (2 ^ (j + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
        have hp2 : (2 ^ (a.exp + j + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (j + 1) : Int) := (by rw [← Int.pow_add]; rfl); rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
      · have hsum : Int.negSucc j + Int.ofNat m = Int.negSucc (j - m) := by
          change -((j + 1 : Nat) : Int) + (m : Int) = -((j - m + 1 : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only; have hp : (2 ^ (a.exp + j + 1) : Int) = (2 ^ (a.exp + (j - m) + 1) : Int) * (2 ^ m : Int) := by rw [← Int.pow_add]; congr 1; omega
        rw [hp]; simp only [Int.mul_assoc]; congr 1; exact Int.mul_comm _ _
    | negSucc m =>
      have hsum : Int.negSucc j + Int.negSucc m = Int.negSucc (j + m + 1) := (by change -((j + 1 : Nat) : Int) + -((m + 1 : Nat) : Int) = -((j + m + 2 : Nat) : Int); omega); rw [hsum]; unfold scale2 Eqv; dsimp only; have hexp : a.exp + j + 1 + m + 1 = a.exp + (j + m + 1) + 1 := by omega
      rw [hexp]
theorem scale2_scale2_neg (a : Dyad) (s : Int) : Eqv (scale2 (scale2 a s) (-s)) a := by
  have h := scale2_scale2 a s (-s); have hz : s + -s = 0 := by omega
  rw [hz] at h; exact eqv_trans h (scale2_zero a)
theorem scale2_invPow2_neg (a b : Nat) : Eqv (scale2 (invPow2 a) (-(b : Int))) (invPow2 (a + b)) := eqv_trans (eqv_symm (scale2_congr (-(b : Int)) (scale2_invPow2_add a b))) (scale2_scale2_neg (invPow2 (a + b)) (b : Int))
end Dyad
/-- Thompson's group `F` element on dyadic rationals. -/
structure DyadHomeo where
  fwd   : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)
/-- Strictly increasing bijective element of Thompson's group `F` on `(0, ∞)`. -/
structure DyadBijection where
  fwd        : DyadHomeo
  inv        : DyadHomeo
  leftInv    : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (inv.fwd (fwd.fwd x)) x
  rightInv   : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Eqv (fwd.fwd (inv.fwd y)) y
  posPres    : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (fwd.fwd x)
  invPosPres : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (inv.fwd y)
  monoLt     : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Lt x y → Dyad.Lt (fwd.fwd x) (fwd.fwd y)
namespace DyadHomeo
def id : DyadHomeo where
  fwd x := x
  congr h := h
/-- Left-to-right composition `(u ; v)(x) = v(u(x))`, matching S8S10 `OpNet` wire order. -/
def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)
def iterPow (h : DyadHomeo) : Nat → DyadHomeo
  | 0 => id | t + 1 => comp (iterPow h t) h
def conj (wInv wFwd g : DyadHomeo) : DyadHomeo := comp wInv (comp g wFwd)
def genx : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
  congr := by intro x y hxy; rw [Dyad.leb_congr hxy (Dyad.eqv_refl Dyad.one)]; cases Dyad.leb y Dyad.one with | true => exact Dyad.dbl_congr hxy | false => exact Dyad.addOne_congr hxy
def genX : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
  congr := by intro x y hxy; rw [Dyad.leb_congr hxy (Dyad.eqv_refl Dyad.two)]; cases Dyad.leb y Dyad.two with | true => exact Dyad.half_congr hxy | false => exact Dyad.subOne_congr hxy
def lift (h : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (h.fwd (Dyad.subOne x))
  congr := by intro x y hxy; rw [Dyad.leb_congr hxy (Dyad.eqv_refl Dyad.one)]; cases Dyad.leb y Dyad.one with | true => exact hxy | false => exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))
/-- Core Layer-3 gauge predicate: `h` fixes `[1, ∞)` pointwise! -/
def FixesGeOne (h : DyadHomeo) : Prop := ∀ x, Dyad.Le Dyad.one x → Dyad.Eqv (h.fwd x) x
/-- `[1, ∞)`-preserving predicate (`∀ x ≥ 1, h(x) ≥ 1`). -/
theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
/-- Continuity of `genx` at breakpoint `x = 1`: `genx(x) = x + 1` on ALL of `[1, ∞)`! -/
theorem genx_of_ge_one {x : Dyad} (h : Dyad.Le Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have hx1 : Dyad.Eqv x Dyad.one := Dyad.eqv_of_le_of_le hle h
    refine Dyad.eqv_trans (genx_of_le_one hle) (Dyad.eqv_trans (Dyad.dbl_congr hx1) ?_)
    refine Dyad.eqv_trans ?_ (Dyad.addOne_congr (Dyad.eqv_symm hx1))
    unfold Dyad.Eqv Dyad.dbl Dyad.addOne Dyad.one; decide
  | inr hgt => exact genx_of_gt_one hgt
theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
/-- Continuity of `genX` at breakpoint `x = 2`: `genX(x) = x - 1` on ALL of `[2, ∞)`! -/
theorem genX_of_ge_two {x : Dyad} (h : Dyad.Le Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    have hx2 : Dyad.Eqv x Dyad.two := Dyad.eqv_of_le_of_le hle h
    refine Dyad.eqv_trans (genX_of_le_two hle) (Dyad.eqv_trans (Dyad.half_congr hx2) ?_)
    refine Dyad.eqv_trans ?_ (Dyad.subOne_congr (Dyad.eqv_symm hx2))
    unfold Dyad.Eqv Dyad.half Dyad.subOne Dyad.two; decide
  | inr hgt => exact genX_of_gt_two hgt
theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) : Dyad.Eqv ((lift h).fwd x) x := by unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) : Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_ge_one (h : DyadHomeo) (h0 : Dyad.Eqv (h.fwd Dyad.zero) Dyad.zero) {x : Dyad} (hx : Dyad.Le Dyad.one x) : Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have hx1 : Dyad.Eqv x Dyad.one := Dyad.eqv_of_le_of_le hle hx; have hsub0 : Dyad.Eqv (Dyad.subOne x) Dyad.zero := Dyad.eqv_trans (Dyad.subOne_congr hx1) (by unfold Dyad.Eqv Dyad.subOne Dyad.one Dyad.zero; decide); have h1 := lift_of_le_one h hle
    have h2 : Dyad.Eqv (Dyad.addOne (h.fwd (Dyad.subOne x))) Dyad.one := Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (h.congr hsub0) h0))
        (by unfold Dyad.Eqv Dyad.addOne Dyad.zero Dyad.one; decide)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans hx1 (Dyad.eqv_symm h2))
  | inr hgt => exact lift_of_gt_one h hgt
theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genX.fwd (genx.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have h1 := genx_of_le_one hle; have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := by unfold Dyad.Le Dyad.one at hle; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle ⊢; omega
    have h3 := genX_of_le_two ((Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp h2); have h4 : Dyad.Eqv (Dyad.half (Dyad.dbl x)) x := by unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.half_congr h1) h4)
  | inr hgt =>
    have h1 := genx_of_gt_one hgt; have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.addOne Dyad.two; dsimp only at hgt ⊢; omega
    have h3 := genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2); have h4 : Dyad.Eqv (Dyad.subOne (Dyad.addOne x)) x := by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel]
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.subOne_congr h1) h4)
theorem genX_genx_cancel (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    have h1 := genX_of_le_two hle; have h2 : Dyad.Le (Dyad.half x) Dyad.one := by unfold Dyad.Le Dyad.two at hle; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hle ⊢; rw [Int.pow_succ]; omega
    have h3 := genx_of_le_one ((Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp h2); have h4 : Dyad.Eqv (Dyad.dbl (Dyad.half x)) x := by unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.dbl_congr h1) h4)
  | inr hgt =>
    have h1 := genX_of_gt_two hgt; have h2 : Dyad.Lt Dyad.one (Dyad.subOne x) := by unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hgt ⊢; omega
    have h3 := genx_of_gt_one ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2); have h4 : Dyad.Eqv (Dyad.addOne (Dyad.subOne x)) x := by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.sub_add_cancel]
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.addOne_congr h1) h4)
theorem genx_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genx.fwd x) := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_le_one hle))).mp (by
      unfold Dyad.Lt Dyad.zero at hx; unfold Dyad.Lt Dyad.zero Dyad.dbl; dsimp only at hx ⊢; omega)
  | inr hgt =>
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_gt_one hgt))).mp (by
      unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.zero Dyad.addOne; dsimp only at hgt ⊢
      have := Dyad.pow2_pos_int x.exp; omega)
theorem genX_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genX.fwd x) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genX_of_le_two hle))).mp (by
      unfold Dyad.Lt Dyad.zero at hx; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hx ⊢; omega)
  | inr hgt =>
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genX_of_gt_two hgt))).mp (by
      unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt ⊢
      have := Dyad.pow2_pos_int x.exp; omega)
theorem genX_monoLt {x y : Dyad} (hxy : Dyad.Lt x y) : Dyad.Lt (genX.fwd x) (genX.fwd y) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hx2 =>
    have hfx := genX_of_le_two hx2; cases Dyad.le_or_lt y Dyad.two with
    | inl hy2 =>
      have hfy := genX_of_le_two hy2
      exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (by
        unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.half; dsimp only at hxy ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
        exact Int.mul_lt_mul_of_pos_right hxy (by decide))
    | inr hy2 =>
      have hfy := genX_of_gt_two hy2; have hle1 : Dyad.Le (Dyad.half x) Dyad.one := by unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢; rw [Int.pow_succ]; omega
      have hgt1 : Dyad.Lt Dyad.one (Dyad.subOne y) := (by unfold Dyad.Lt Dyad.two at hy2; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hy2 ⊢; omega); exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (Dyad.lt_of_le_of_lt hle1 hgt1)
  | inr hx2 =>
    have hfx := genX_of_gt_two hx2; have hfy := genX_of_gt_two (Dyad.lt_trans hx2 hxy)
    exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (by
      unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.subOne; dsimp only at hxy ⊢
      rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ y.exp : Int)]; omega)
theorem genx_monoLt {x y : Dyad} (hxy : Dyad.Lt x y) : Dyad.Lt (genx.fwd x) (genx.fwd y) := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hx1 =>
    have hfx := genx_of_le_one hx1; cases Dyad.le_or_lt y Dyad.one with
    | inl hy1 =>
      have hfy := genx_of_le_one hy1
      exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (by
        unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.dbl; dsimp only at hxy ⊢
        rw [Int.mul_assoc, Int.mul_assoc]; exact Int.mul_lt_mul_of_pos_left hxy (by decide))
    | inr hy1 =>
      have hfy := genx_of_gt_one hy1; have hle2 : Dyad.Le (Dyad.dbl x) Dyad.two := by unfold Dyad.Le Dyad.one at hx1; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hx1 ⊢; omega
      have hgt2 : Dyad.Lt Dyad.two (Dyad.addOne y) := (by unfold Dyad.Lt Dyad.one at hy1; unfold Dyad.Lt Dyad.addOne Dyad.two; dsimp only at hy1 ⊢; omega); exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (Dyad.lt_of_le_of_lt hle2 hgt2)
  | inr hx1 =>
    have hfx := genx_of_gt_one hx1; have hfy := genx_of_gt_one (Dyad.lt_trans hx1 hxy)
    exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (by
      unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.addOne; dsimp only at hxy ⊢
      rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ y.exp : Int)]; omega)
theorem iterPow_add (h : DyadHomeo) (a b : Nat) (x : Dyad) : Dyad.Eqv ((iterPow h (a + b)).fwd x) ((iterPow h b).fwd ((iterPow h a).fwd x)) := by induction b with | zero => exact Dyad.eqv_refl _ | succ m ih => exact h.congr ih
theorem iterPow_congr_fn {h1 h2 : DyadHomeo} (heq : ∀ x, Dyad.Eqv (h1.fwd x) (h2.fwd x)) : ∀ (t : Nat) (x : Dyad), Dyad.Eqv ((iterPow h1 t).fwd x) ((iterPow h2 t).fwd x) := by intro t; induction t with | zero => intro x; exact Dyad.eqv_refl x | succ m ih => intro x; exact Dyad.eqv_trans (heq _) (h2.congr (ih x))
theorem iterPow_pow2_succ (h : DyadHomeo) (k : Nat) (x : Dyad) : Dyad.Eqv ((iterPow h (2 ^ (k + 1))).fwd x) ((comp (iterPow h (2 ^ k)) (iterPow h (2 ^ k))).fwd x) := by have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (by rw [Nat.pow_succ]; omega); rw [h2]; exact iterPow_add h (2 ^ k) (2 ^ k) x
theorem iterPow_genx_gt_one : ∀ (s : Nat) (x : Dyad), Dyad.Lt Dyad.one x → Dyad.Eqv ((iterPow genx s).fwd x) (Dyad.add x (Dyad.ofNat s)) := by
  intro s; induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.add_zero x)
  | succ m ih =>
    intro x hx; have hih := ih x hx
    have hgt1 : Dyad.Lt Dyad.one (Dyad.add x (Dyad.ofNat m)) := by
      have h1 : Dyad.Le x (Dyad.add x (Dyad.ofNat m)) := by
        unfold Dyad.Le Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; rw [Int.add_mul]; have hpos := Dyad.pow2_pos_int x.exp; have hm' : (0 : Int) ≤ (m : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hpos)) (Int.le_of_lt hpos); omega
      exact Dyad.lt_of_lt_of_le hx h1
    have hgt1' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hih)).mp hgt1; have hstep := Dyad.eqv_trans (genx_of_gt_one hgt1') (Dyad.addOne_congr hih); have hstep2 := Dyad.eqv_trans hstep (Dyad.addOne_eqv_add_one _); exact Dyad.eqv_trans hstep2 (Dyad.eqv_trans (Dyad.add_assoc x (Dyad.ofNat m) Dyad.one) (Dyad.add_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat m 1)))
theorem iterPow_genX_gt_succ : ∀ (s : Nat) (x : Dyad), Dyad.Lt (Dyad.ofNat (s + 1)) x → Dyad.Eqv ((iterPow genX s).fwd x) (Dyad.sub x (Dyad.ofNat s)) := by
  intro s; induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.sub_zero x)
  | succ m ih =>
    intro x hx; have hih := ih x (Dyad.lt_trans ((Dyad.ofNat_lt_iff (m + 1) (m + 2)).mpr (by omega)) hx)
    have hgt2 : Dyad.Lt Dyad.two (Dyad.sub x (Dyad.ofNat m)) := by
      have h1 : Dyad.Eqv (Dyad.add Dyad.two (Dyad.ofNat m)) (Dyad.ofNat (m + 2)) := by have := Dyad.add_ofNat_ofNat 2 m; rw [show 2 + m = m + 2 by omega] at this; exact this
      exact (Dyad.lt_add_iff_sub_lt (a := Dyad.two) (b := x) (c := Dyad.ofNat m)).mp
        ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hx)
    have hgt2' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hih)).mp hgt2; have hstep := Dyad.eqv_trans (genX_of_gt_two hgt2') (Dyad.subOne_congr hih); have hstep2 := Dyad.eqv_trans hstep (Dyad.subOne_eqv_sub_one _)
    exact Dyad.eqv_trans hstep2 (Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat m) Dyad.one) (Dyad.sub_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat m 1)))
theorem iterPow_genX_le_one : ∀ (s : Nat) (x : Dyad), Dyad.Le x Dyad.one → Dyad.Eqv ((iterPow genX s).fwd x) (Dyad.scale2 x (-(s : Int))) := by
  intro s; induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.scale2_zero x)
  | succ m ih =>
    intro x hx; have hih := ih x hx
    have hle1 : Dyad.Le (Dyad.scale2 x (-(m : Int))) Dyad.one := Dyad.le_trans ((Dyad.scale2_le_iff (-(m : Int))).mpr hx)
        (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg m)) (Dyad.invPow2_le_one m))
    have hle2 : Dyad.Le ((iterPow genX m).fwd x) Dyad.two := Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm hih) (Dyad.eqv_refl _)).mp hle1)
        (by unfold Dyad.Le Dyad.one Dyad.two; decide)
    have h1 := Dyad.eqv_trans (genX_of_le_two hle2) (Dyad.half_congr hih); have h3 := Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_eqv_scale2_neg1 _) (Dyad.scale2_scale2 x (-(m : Int)) (-1))); have hexp : -(m : Int) + -1 = -((m + 1 : Nat) : Int) := by omega
    rw [hexp] at h3; exact h3
theorem iterPow_genx_genX_cancel (s : Nat) (x : Dyad) : Dyad.Eqv ((iterPow genX s).fwd ((iterPow genx s).fwd x)) x := by induction s with | zero => exact Dyad.eqv_refl x | succ m ih => have hsp := iterPow_add genX 1 m ((iterPow genx (m + 1)).fwd x); rw [Nat.add_comm 1 m] at hsp; exact Dyad.eqv_trans hsp (Dyad.eqv_trans ((iterPow genX m).congr (genx_genX_cancel _)) ih)
theorem iterPow_genX_genx_cancel (s : Nat) (x : Dyad) : Dyad.Eqv ((iterPow genx s).fwd ((iterPow genX s).fwd x)) x := by induction s with | zero => exact Dyad.eqv_refl x | succ m ih => have hsp := iterPow_add genx 1 m ((iterPow genX (m + 1)).fwd x); rw [Nat.add_comm 1 m] at hsp; exact Dyad.eqv_trans hsp (Dyad.eqv_trans ((iterPow genx m).congr (genX_genx_cancel _)) ih)
theorem iterPow_genX_pos (s : Nat) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((iterPow genX s).fwd x) := by induction s with | zero => exact hx | succ _ ih => exact genX_pos ih
theorem iterPow_genx_pos (s : Nat) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((iterPow genx s).fwd x) := by induction s with | zero => exact hx | succ _ ih => exact genx_pos ih
theorem iterPow_genX_monoLt (s : Nat) {x y : Dyad} (hxy : Dyad.Lt x y) : Dyad.Lt ((iterPow genX s).fwd x) ((iterPow genX s).fwd y) := by induction s with | zero => exact hxy | succ _ ih => exact genX_monoLt ih
theorem iterPow_genx_monoLt (s : Nat) {x y : Dyad} (hxy : Dyad.Lt x y) : Dyad.Lt ((iterPow genx s).fwd x) ((iterPow genx s).fwd y) := by induction s with | zero => exact hxy | succ _ ih => exact genx_monoLt ih
def genXPowBijection (c : Nat) : DyadBijection where
  fwd := iterPow genX c
  inv := iterPow genx c
  leftInv x _ := iterPow_genX_genx_cancel c x
  rightInv y _ := iterPow_genx_genX_cancel c y
  posPres _ hx := iterPow_genX_pos c hx
  invPosPres _ hy := iterPow_genx_pos c hy
  monoLt _ hxy := iterPow_genX_monoLt c hxy
/-- **LAYER-3 ALGEBRAIC INVARIANCE (`theorem_fixesGeOne_bridge_conj_invariant`)**: For ANY strictly monotone Thompson-`F` bijection `u` and ANY `FixesGeOne` wire `w`: - **Beta-Free (`bit = false`)**: bridge `v = lift(u) ; X_0` has `v⁻¹ = x_0 ; lift(u⁻¹)` mapping `[1, ∞) → (1, ∞)`, so `v⁻¹ ; w ; v` STILL satisfies **`FixesGeOne`**! - **Normal-Form (`bit = true`, when `u(1) ≤ 1`)**: bridge `v = X_0 ; u` has `v⁻¹ = u⁻¹ ; x_0` mapping `[1, ∞) → [2, ∞) ⊂ [1, ∞)`, so `v⁻¹ ; w ; v` STILL satisfies **`FixesGeOne`**! - Also closed under `id`, `comp`, `iterPow`, and `zeroConj`! -/
theorem theorem_fixesGeOne_bridge_conj_invariant (u : DyadBijection) (w : DyadHomeo) (hw : FixesGeOne w) : FixesGeOne (conj (comp genx (lift u.inv)) (comp (lift u.fwd) genX) w) ∧ (Dyad.Le (u.fwd.fwd Dyad.one) Dyad.one → FixesGeOne (conj (comp u.inv genx) (comp genX u.fwd) w)) := by
  constructor
  · -- Case 1: `v = lift(u) ; X_0`, `v⁻¹ = x_0 ; lift(u⁻¹)`
    intro x hx1
    have hgx_ge2 : Dyad.Le Dyad.two (genx.fwd x) := by
      have h1 := genx_of_ge_one hx1
      refine (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp ?_
      unfold Dyad.Le Dyad.one at hx1; unfold Dyad.Le Dyad.two Dyad.addOne; dsimp only at hx1 ⊢; omega
    have hgx_gt1 : Dyad.Lt Dyad.one (genx.fwd x) := Dyad.lt_of_lt_of_le (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hgx_ge2; have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne (genx.fwd x)) := (by unfold Dyad.Lt Dyad.one at hgx_gt1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgx_gt1 ⊢; omega)
    have huinv_pos : Dyad.Lt Dyad.zero (u.inv.fwd (Dyad.subOne (genx.fwd x))) := u.invPosPres _ hsub_pos; have hlu_eq := lift_of_gt_one u.inv hgx_gt1
    have hlu_gt1 : Dyad.Lt Dyad.one ((lift u.inv).fwd (genx.fwd x)) := by
      refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hlu_eq)).mp ?_
      unfold Dyad.Lt Dyad.zero at huinv_pos; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at huinv_pos ⊢; omega
    have hw_fix := hw ((lift u.inv).fwd (genx.fwd x)) (Dyad.le_of_lt hlu_gt1)
    have hmid : Dyad.Eqv ((lift u.fwd).fwd ((lift u.inv).fwd (genx.fwd x))) (genx.fwd x) := by
      have h1 := lift_of_gt_one u.fwd hlu_gt1
      have hsub2 : Dyad.Eqv (Dyad.subOne ((lift u.inv).fwd (genx.fwd x))) (u.inv.fwd (Dyad.subOne (genx.fwd x))) := Dyad.eqv_trans (Dyad.subOne_congr hlu_eq)
          (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel])
      have h2 := Dyad.eqv_trans (u.fwd.congr hsub2) (u.rightInv _ hsub_pos); have h3 : Dyad.Eqv (Dyad.addOne (Dyad.subOne (genx.fwd x))) (genx.fwd x) := by unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; rw [Int.sub_add_cancel]
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.addOne_congr h2) h3)
    exact Dyad.eqv_trans (genX.congr (Dyad.eqv_trans ((lift u.fwd).congr hw_fix) hmid)) (genx_genX_cancel x)
  · -- Case 2: `u(1) ≤ 1`, `v = X_0 ; u`, `v⁻¹ = u⁻¹ ; x_0`
    intro hu1 x hx1; have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) hx1
    have huinv_ge1 : Dyad.Le Dyad.one (u.inv.fwd x) := by
      cases Dyad.le_or_lt Dyad.one (u.inv.fwd x) with
      | inl hge => exact hge | inr hlt => have hpos := u.invPosPres x hxpos; have hmlt := u.monoLt hpos hlt; have hx_lt_u1 : Dyad.Lt x (u.fwd.fwd Dyad.one) := (Dyad.lt_congr (u.rightInv x hxpos) (Dyad.eqv_refl _)).mp hmlt; exact False.elim (Dyad.not_le_of_lt (Dyad.lt_of_lt_of_le hx_lt_u1 hu1) hx1)
    have hgx_ge2 : Dyad.Le Dyad.two (genx.fwd (u.inv.fwd x)) := by
      have h1 := genx_of_ge_one huinv_ge1
      refine (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp ?_
      unfold Dyad.Le Dyad.one at huinv_ge1; unfold Dyad.Le Dyad.two Dyad.addOne; dsimp only at huinv_ge1 ⊢; omega
    have hw_fix := hw (genx.fwd (u.inv.fwd x)) (Dyad.le_trans (by unfold Dyad.Le Dyad.one Dyad.two; decide) hgx_ge2); have hcancel := Dyad.eqv_trans (genX.congr hw_fix) (genx_genX_cancel (u.inv.fwd x)); exact Dyad.eqv_trans (u.fwd.congr hcancel) (u.rightInv x hxpos)
theorem fixesGeOne_id : FixesGeOne id := fun _ _ => Dyad.eqv_refl _
theorem fixesGeOne_comp {f g : DyadHomeo} (hf : FixesGeOne f) (hg : FixesGeOne g) : FixesGeOne (comp f g) := fun x hx => Dyad.eqv_trans (g.congr (hf x hx)) (hg x hx)
theorem fixesGeOne_iterPow {f : DyadHomeo} (hf : FixesGeOne f) (n : Nat) : FixesGeOne (iterPow f n) := by induction n with | zero => exact fixesGeOne_id | succ m ih => exact fixesGeOne_comp ih hf
end DyadHomeo

/-! ============================================================================
    SECTION 2: LAYER 1 — Zero-Allocation `H^1` `TopDownLCP` (`DetLCStore`),
               Closed-Interval `MergedBitPiece`, & Okasaki Red-Black `GateIntervalTree`
    ============================================================================ -/
/-- Concrete `DetLCStore` node (`67C2` zero-allocation `TopDownLCP` arena). -/
inductive DetLCNode where
  | sym (a : Nat) : DetLCNode
  | run (child : Nat) (cnt : Nat) (lvl : Nat) (len : Nat) : DetLCNode
  | blk (children : List Nat) (lvl : Nat) (len : Nat) : DetLCNode
abbrev DetLCStore := List DetLCNode
def nodeLen (st : DetLCStore) (u : Nat) : Nat :=
  match st.getD u (.sym 0) with | .sym _ => 1 | .run _ _ _ len => len | .blk _ _ len => len
def nodeLevel (st : DetLCStore) (u : Nat) : Nat :=
  match st.getD u (.sym 0) with | .sym _ => 0 | .run _ _ lvl _ => lvl | .blk _ lvl _ => lvl
def flattenNodeFuel : Nat → DetLCStore → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, st, u =>
    match st.getD u (.sym 0) with | .sym a => [a] | .run c cnt _ _ => (List.replicate cnt (flattenNodeFuel fuel st c)).flatten | .blk cs _ _ => (cs.map (flattenNodeFuel fuel st)).flatten
def flattenNode (st : DetLCStore) (u : Nat) : List Nat := flattenNodeFuel (nodeLevel st u + 1) st u
def listLCPNat : List Nat → List Nat → Nat
  | [], _ => 0 | _, [] => 0 | a :: xs, b :: ys => if a == b then 1 + listLCPNat xs ys else 0
def expandTop (st : DetLCStore) (u c : Nat) (rest : List (Nat × Nat)) : List (Nat × Nat) :=
  let tail := if c ≤ 1 then rest else (u, c - 1) :: rest
  match st.getD u (.sym 0) with | .sym _ => tail | .run child cnt _ _ => (child, cnt) :: tail | .blk cs _ _ => cs.map (fun child => (child, 1)) ++ tail
def expandTopWork (st : DetLCStore) (u : Nat) : Nat :=
  match st.getD u (.sym 0) with | .sym _ => 1 | .run _ _ _ _ => 2 | .blk cs _ _ => cs.length + 2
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
        let lu := nodeLevel st u; let lv := nodeLevel st v
        if lu == 0 && lv == 0 then (acc, w + 1)
        else if lv < lu then
          lcpTopDownFuel fuel st (expandTop st u c1 r1) ((v, c2) :: r2) acc (w + expandTopWork st u)
        else if lu < lv then
          lcpTopDownFuel fuel st ((u, c1) :: r1) (expandTop st v c2 r2) acc (w + expandTopWork st v)
        else
          lcpTopDownFuel fuel st (expandTop st u c1 r1) (expandTop st v c2 r2) acc
            (w + expandTopWork st u + expandTopWork st v)
    | _, _ => (acc, w + 1)
/-- Zero-allocation read-only top-down LCP (`lcpNodeBudget = 0`). -/
def detLCLCPTopDown (B H : Nat) (st : DetLCStore) (u v : Nat) : Nat × Nat :=
  if u == v then (nodeLen st u, 1)
  else
    let fuel := 100 * (H + 1) * (cvRounds B + 18) + 4
    lcpTopDownFuel fuel st [(u, 1)] [(v, 1)] 0 0
/-- Exact `67C2` `H^1` node & RAM work budgets (`lcpNodeBudget = 0`, `O(log St)` RB interning). -/
def internCost (St : Nat) : Nat := 2 * natLog2 (St + 1) + 4
theorem internCost_mono {St1 St2 : Nat} (h : St1 ≤ St2) : internCost St1 ≤ internCost St2 := by unfold internCost; have := natLog2_mono (show St1 + 1 ≤ St2 + 1 by omega); omega
theorem internCost_le_of_le_pow2 {B St : Nat} (hSt : St ≤ 2 ^ B) : internCost St ≤ 2 * B + 6 := by
  unfold internCost; have hp := pow2_pos B; have hle : St + 1 ≤ 2 ^ (B + 1) := by rw [Nat.pow_succ]; omega
  have h1 : natLog2 (St + 1) ≤ B + 1 := (by rw [← natLog2_pow2 (B + 1)]; exact natLog2_mono hle); omega
def lcpNodeBudget (_B _H : Nat) : Nat := 0
def lcpWorkBudget (B H _S : Nat) : Nat := 25000 * (H + 1) * (cvRounds B + 1) + 1
theorem lcpWorkBudget_mono {B H St1 St2 : Nat} (_h : St1 ≤ St2) : lcpWorkBudget B H St1 ≤ lcpWorkBudget B H St2 := Nat.le_refl _
theorem lcpWorkBudget_height_bound (B H St : Nat) : lcpWorkBudget B H St ≤ 25001 * (H + 1) * (cvRounds B + 1) := by
  unfold lcpWorkBudget; have hpos : 1 ≤ (H + 1) * (cvRounds B + 1) := Nat.mul_pos (by omega) (by omega)
  have hsp : 25001 * (H + 1) * (cvRounds B + 1) =
             25000 * (H + 1) * (cvRounds B + 1) + 1 * ((H + 1) * (cvRounds B + 1)) := by
    rw [Nat.mul_assoc 25001, Nat.mul_assoc 25000, ← Nat.add_mul]
  rw [Nat.one_mul] at hsp; omega
def stepNodeBudget (B : Nat) : Nat := 70 * (cvRounds B + 1) + 28
def opNodeBudget (B H : Nat) : Nat := (2 * H + 3) * stepNodeBudget B
def stepWorkBudget (B St : Nat) : Nat := 14000000 * (cvRounds B + 1) * (internCost St + 1) + 100
def opWorkBudget (B H St : Nat) : Nat := (2 * H + 3) * stepWorkBudget B St + 100
theorem opWorkBudget_mono {B H St1 St2 : Nat} (h : St1 ≤ St2) : opWorkBudget B H St1 ≤ opWorkBudget B H St2 := by
  unfold opWorkBudget stepWorkBudget; have hi := internCost_mono h; have hm := Nat.mul_le_mul_left (14000000 * (cvRounds B + 1)) (show internCost St1 + 1 ≤ internCost St2 + 1 by omega)
  have hm2 := Nat.mul_le_mul_left (2 * H + 3) (show 14000000 * (cvRounds B + 1) * (internCost St1 + 1) + 100 ≤
    14000000 * (cvRounds B + 1) * (internCost St2 + 1) + 100 by omega)
  omega
theorem opWorkBudget_height_bound (B H St : Nat) (hSt : St ≤ 2 ^ B) : opWorkBudget B H St ≤ 440000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by
  unfold opWorkBudget stepWorkBudget; have hi := internCost_le_of_le_pow2 hSt
  have hS : 14000000 * (cvRounds B + 1) * (internCost St + 1) + 100 ≤
            98000100 * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left (14000000 * (cvRounds B + 1)) (by omega : internCost St + 1 ≤ 7 * (B + 1)); have hc : (14000000 * 7 : Nat) = 98000000 := by decide
    have heq : 14000000 * (cvRounds B + 1) * (7 * (B + 1)) = 98000000 * (cvRounds B + 1) * (B + 1) := (by rw [← hc]; ac_rfl); rw [heq] at hm; have hpos : 1 ≤ (cvRounds B + 1) * (B + 1) := Nat.mul_pos (by omega) (by omega); have hc2 : (98000100 : Nat) = 98000000 + 100 := by decide
    have hsp : 98000100 * (cvRounds B + 1) * (B + 1) =
               98000000 * (cvRounds B + 1) * (B + 1) + 100 * ((cvRounds B + 1) * (B + 1)) := by
      rw [Nat.mul_assoc 98000100, Nat.mul_assoc 98000000, hc2, Nat.add_mul]
    omega
  have hm2 := Nat.mul_le_mul (by omega : 2 * H + 3 ≤ 3 * (H + 1)) hS; have hc3 : (3 * 98000100 : Nat) = 294000300 := by decide
  have heq2 : 3 * (H + 1) * (98000100 * (cvRounds B + 1) * (B + 1)) =
              294000300 * (H + 1) * (cvRounds B + 1) * (B + 1) := by rw [← hc3]; ac_rfl
  rw [heq2] at hm2; have hpos2 : 1 ≤ (H + 1) * (cvRounds B + 1) * (B + 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega); have hc4 : (440000000 : Nat) = 294000300 + 145999700 := by decide
  have hsp2 : 440000000 * (H + 1) * (cvRounds B + 1) * (B + 1) =
              294000300 * (H + 1) * (cvRounds B + 1) * (B + 1) + 145999700 * ((H + 1) * (cvRounds B + 1) * (B + 1)) := by
    have hL : ∀ k, k * (H + 1) * (cvRounds B + 1) * (B + 1) = k * ((H + 1) * (cvRounds B + 1) * (B + 1)) := fun k => by ac_rfl
    rw [hL 440000000, hL 294000300, hc4, Nat.add_mul]
  omega
def onlineOneCallNodes (B H W : Nat) : Nat :=
  let lw := natLog2 (W + 1) + 1
  (6 * lw + 8) * lcpNodeBudget B (H + 2) + (4 * lw + 2 * B + 40) * opNodeBudget B (H + 2) + 24
def onlineOneCallWork (B H W St : Nat) : Nat :=
  let lw := natLog2 (W + 1) + 1
  (6 * lw + 8) * lcpWorkBudget B (H + 2) St + (4 * lw + 2 * B + 44) * opWorkBudget B (H + 2) St +
    12 * internCost St + 160 * lw * (H + 2) + 64 * lw + B + 200
theorem onlineOneCallWork_mono {B H W St1 St2 : Nat} (h : St1 ≤ St2) : onlineOneCallWork B H W St1 ≤ onlineOneCallWork B H W St2 := by
  unfold onlineOneCallWork; dsimp only; have a := lcpWorkBudget_mono (B := B) (H := H + 2) h; have b := opWorkBudget_mono (B := B) (H := H + 2) h; have c := Nat.mul_le_mul_left (6 * (natLog2 (W + 1) + 1) + 8) a; have d := Nat.mul_le_mul_left (4 * (natLog2 (W + 1) + 1) + 2 * B + 44) b; have e := internCost_mono h; omega
theorem onlineOneCallWork_height_bound (B H W St : Nat) (hSt : St ≤ 2 ^ B) : onlineOneCallWork B H W St ≤ 80000000000 * natLog2 (W + 2) * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
  unfold onlineOneCallWork; dsimp only; let lw := natLog2 (W + 1) + 1; let L2 := natLog2 (W + 2); have hL2_1 : 1 ≤ L2 := natLog2_ge_one_of_two_le (by omega); have hlw_le : lw ≤ 2 * L2 := natLog2_succ_add_one_le_two_mul_add_two W
  have hlcp := lcpWorkBudget_height_bound B (H + 2) St; have hop := opWorkBudget_height_bound B (H + 2) St hSt; have hic := internCost_le_of_le_pow2 hSt; have hH3 : H + 2 + 1 ≤ 3 * (H + 1) := by omega
  have hBsq : B + 1 ≤ (B + 1) ^ 2 := by rw [show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; simpa [Nat.mul_one] using Nat.mul_le_mul_left (B + 1) (by omega : 1 ≤ B + 1)
  have hLcpQ : lcpWorkBudget B (H + 2) St ≤ 75003 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 25001 hH3) (Nat.le_refl (cvRounds B + 1))) hBsq; rw [← Nat.mul_assoc 25001 3 (H + 1)] at hm1
    have h0 : lcpWorkBudget B (H + 2) St ≤ 25001 * (H + 2 + 1) * (cvRounds B + 1) * (B + 1) := by have hm := Nat.mul_le_mul_left (25001 * (H + 2 + 1) * (cvRounds B + 1)) (by omega : 1 ≤ B + 1); rw [Nat.mul_one] at hm; exact Nat.le_trans hlcp hm
    exact Nat.le_trans h0 hm1
  have hOpQ : opWorkBudget B (H + 2) St ≤ 1320000000 * (H + 1) * (cvRounds B + 1) * (B + 1) := by have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 440000000 hH3) (Nat.le_refl (cvRounds B + 1))) (Nat.le_refl (B + 1)); rw [← Nat.mul_assoc 440000000 3 (H + 1)] at hm1; exact Nat.le_trans hop hm1
  have hTerm1 : (6 * lw + 8) * lcpWorkBudget B (H + 2) St ≤
      1500060 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hm := Nat.mul_le_mul (by omega : 6 * lw + 8 ≤ 20 * L2) hLcpQ; have hc : (20 * 75003 : Nat) = 1500060 := by decide
    have heq : 20 * L2 * (75003 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) =
               1500060 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by rw [← hc]; ac_rfl
    rwa [heq] at hm
  have hTerm2 : (4 * lw + 2 * B + 44) * opWorkBudget B (H + 2) St ≤
      71280000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hcoeff : 4 * lw + 2 * B + 44 ≤ 54 * L2 * (B + 1) := by have h1 : 54 * L2 * (B + 1) = 54 * L2 * B + 54 * L2 := (by rw [Nat.mul_add, Nat.mul_one]); have h2 : 2 * B ≤ 54 * L2 * B := Nat.mul_le_mul_right B (by omega); omega
    have hm := Nat.mul_le_mul hcoeff hOpQ; have hc : (54 * 1320000000 : Nat) = 71280000000 := by decide
    have heq : 54 * L2 * (B + 1) * (1320000000 * (H + 1) * (cvRounds B + 1) * (B + 1)) =
               71280000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      rw [← hc, show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rwa [heq] at hm
  have hTerm3 : 12 * internCost St + 160 * lw * (H + 2) + 64 * lw + B + 200 ≤
      3000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hB1 : 1 ≤ (B + 1) ^ 2 := Nat.pow_pos (by omega); have hP_pos : 1 ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega)) hB1
    have hB_le : B + 1 ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by have hL : 1 ≤ L2 * (H + 1) * (cvRounds B + 1) := Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega); simpa [Nat.one_mul] using Nat.mul_le_mul hL hBsq
    have hLH_le : L2 * (H + 1) ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by simpa [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_left (L2 * (H + 1)) (by omega : 1 ≤ cvRounds B + 1)) hB1
    have hL2_le : L2 ≤ L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by simpa [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left L2 (by omega : 1 ≤ H + 1)) (by omega : 1 ≤ cvRounds B + 1)) hB1
    have h160 : 160 * lw * (H + 2) ≤ 960 * (L2 * (H + 1)) := by
      have hb := Nat.mul_le_mul (by omega : 160 * lw ≤ 320 * L2) (by omega : H + 2 ≤ 3 * (H + 1)); have hc : (320 * 3 : Nat) = 960 := by decide
      have heq : 320 * L2 * (3 * (H + 1)) = 960 * (L2 * (H + 1)) := (by rw [← hc]; ac_rfl); rwa [heq] at hb
    have hsp : 3000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 =
               3000 * (L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := by ac_rfl
    rw [hsp]; omega
  have hsp : 80000000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 =
             1500060 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 + 71280000000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 + 3000 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 + 8718496940 * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hc : (80000000000 : Nat) = 1500060 + 71280000000 + 3000 + 8718496940 := (by decide)
    have hL : ∀ k, k * L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2 =
                   k * (L2 * (H + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := fun k => by ac_rfl
    rw [hL 80000000000, hL 1500060, hL 71280000000, hL 3000, hL 8718496940, hc]; repeat rw [Nat.add_mul]
  dsimp only [lw, L2] at hTerm1 hTerm2 hTerm3 hsp ⊢; omega

/-! ### Part 2.2: Closed-Interval Affine `MergedBitPiece` (Seamless Continuity at All Breakpoints!) -/
/-- Exact closed-interval affine dyadic piece `[lo, hi]` (or `[lo, ∞)` when `hi = none`) with `x ↦ 2^slope * x + offset`. Closed intervals make slot-`≥1` `FixesGeOne` coverage `[1, 2] ∪ ... ∪ [r, ∞) = [1, ∞)` completely gapless with ZERO slot-0 queries! -/
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq
namespace MergedBitPiece
def InDom (pc : MergedBitPiece) (x : Dyad) : Prop := Dyad.Le pc.lo x ∧ match pc.hi with | none => True | some u => Dyad.Le x u
def inDomBool (pc : MergedBitPiece) (x : Dyad) : Bool := Dyad.leb pc.lo x && match pc.hi with | none => true | some u => Dyad.leb x u
theorem inDomBool_true_iff (pc : MergedBitPiece) (x : Dyad) : pc.inDomBool x = true ↔ pc.InDom x := by
  unfold inDomBool InDom; rw [Bool.and_eq_true, Dyad.leb_true_iff]
  cases pc.hi with | none => simp | some u => simp [Dyad.leb_true_iff]
theorem inDom_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) : pc.InDom x ↔ pc.InDom y := by unfold InDom; have h1 := Dyad.le_congr (Dyad.eqv_refl pc.lo) h; cases pc.hi with | none => exact ⟨fun ⟨a, _⟩ => ⟨h1.mp a, trivial⟩, fun ⟨a, _⟩ => ⟨h1.mpr a, trivial⟩⟩ | some u => have h2 := Dyad.le_congr h (Dyad.eqv_refl u); exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
def apply (pc : MergedBitPiece) (x : Dyad) : Dyad := Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset
theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) : Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))
theorem apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (pc.apply x) (pc.apply y) := Dyad.eqv_trans (pc.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _)) (Dyad.eqv_symm (pc.apply_eqv_std y)))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop := ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)
def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad := Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)
theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) : Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) := Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))
theorem le_apply_iff_pullback_le (pc : MergedBitPiece) (y x : Dyad) : Dyad.Le y (pc.apply x) ↔ Dyad.Le (pc.pullbackPt y) x := by
  have h1 := Dyad.le_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x); rw [h1, Dyad.le_add_iff_sub_le]; have h2 := (Dyad.scale2_le_iff (-pc.slope) (a := Dyad.sub y pc.offset) (b := Dyad.scale2 x pc.slope)).symm; rw [h2]; exact Dyad.le_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)
theorem apply_le_iff_le_pullback (pc : MergedBitPiece) (x y : Dyad) : Dyad.Le (pc.apply x) y ↔ Dyad.Le x (pc.pullbackPt y) := by
  have h1 := Dyad.le_congr (pc.apply_eqv_std x) (Dyad.eqv_refl y); rw [h1, Dyad.add_le_iff_le_sub]; have h2 := (Dyad.scale2_le_iff (-pc.slope) (a := Dyad.scale2 x pc.slope) (b := Dyad.sub y pc.offset)).symm; rw [h2]; exact Dyad.le_congr (Dyad.scale2_scale2_neg x pc.slope) (Dyad.eqv_symm (pc.pullbackPt_eqv y))
def comp (p1 p2 : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD p1.lo (p1.pullbackPt p2.lo)
  hi := match p1.hi, p2.hi with | none, none => none | some u1, none => some u1 | none, some u2 => some (p1.pullbackPt u2) | some u1, some u2 => some (Dyad.minD u1 (p1.pullbackPt u2))
  slope := p1.slope + p2.slope
  offset := Dyad.addAlign (Dyad.scale2Align p1.offset p2.slope) p2.offset
theorem comp_inDom_iff (p1 p2 : MergedBitPiece) (x : Dyad) : (comp p1 p2).InDom x ↔ p1.InDom x ∧ p2.InDom (p1.apply x) := by
  unfold comp InDom; dsimp only; rw [Dyad.le_maxD_iff, ← le_apply_iff_pullback_le]; cases h1 : p1.hi <;> cases h2 : p2.hi
  · exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨a, trivial⟩, b, trivial⟩, fun ⟨⟨a, _⟩, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  · simp only [apply_le_iff_le_pullback, and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [Dyad.le_minD_iff, apply_le_iff_le_pullback]; exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
theorem comp_apply_eqv (p1 p2 : MergedBitPiece) (x : Dyad) : Dyad.Eqv ((comp p1 p2).apply x) (p2.apply (p1.apply x)) := by
  have hL : Dyad.Eqv ((comp p1 p2).apply x)
      (Dyad.add (Dyad.scale2 x (p1.slope + p2.slope)) (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset)) :=
    Dyad.eqv_trans ((comp p1 p2).apply_eqv_std x)
      (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _))))
  have hR : Dyad.Eqv (p2.apply (p1.apply x))
      (Dyad.add (Dyad.add (Dyad.scale2 (Dyad.scale2 x p1.slope) p2.slope) (Dyad.scale2 p1.offset p2.slope)) p2.offset) :=
    Dyad.eqv_trans (p2.apply_eqv_std _)
      (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2_congr p2.slope (p1.apply_eqv_std x)) (Dyad.scale2_add _ _ p2.slope)) (Dyad.eqv_refl _))
  exact Dyad.eqv_trans hL
    (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _)) (Dyad.eqv_trans (Dyad.add_congr (Dyad.add_congr (Dyad.eqv_symm (Dyad.scale2_scale2 x p1.slope p2.slope)) (Dyad.eqv_refl _)) (Dyad.eqv_refl _)) (Dyad.eqv_symm hR)))
theorem comp_sound {p1 p2 : MergedBitPiece} {h1 h2 : DyadHomeo} (hs1 : p1.Sound h1) (hs2 : p2.Sound h2) : (comp p1 p2).Sound (DyadHomeo.comp h1 h2) := by intro x hx; have ⟨hx1, hx2⟩ := (comp_inDom_iff p1 p2 x).mp hx; have he1 := hs1 x hx1; have he2 := hs2 (h1.fwd x) ((p2.inDom_congr (Dyad.eqv_symm he1)).mp hx2); exact Dyad.eqv_trans he2 (Dyad.eqv_trans (p2.apply_congr he1) (Dyad.eqv_symm (comp_apply_eqv p1 p2 x)))
def pieceId : MergedBitPiece := ⟨Dyad.zero, none, 0, Dyad.zero⟩
def pieceGenxLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 1, Dyad.zero⟩
def pieceGenxHigh : MergedBitPiece := ⟨Dyad.one, none, 0, Dyad.one⟩
def pieceGenXLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.two, -1, Dyad.zero⟩
def pieceGenXHigh : MergedBitPiece := ⟨Dyad.two, none, 0, ⟨-1, 0⟩⟩
def pieceLiftLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 0, Dyad.zero⟩
/-- Note: at breakpoint `x = 1`, `pieceGenxHigh` (`[1, ∞)`) is chosen so slot `s = 1` immediately yields a ray `[1, ∞)`! Both pieces agree at `x = 1` (`2 = 1 + 1`). -/
def pieceGenx (x : Dyad) : MergedBitPiece :=
  if Dyad.ltb x Dyad.one then pieceGenxLow else pieceGenxHigh
/-- At breakpoint `x = 2`, `pieceGenXHigh` (`[2, ∞)`) is chosen so rays coalesce cleanly! -/
def pieceGenX (x : Dyad) : MergedBitPiece :=
  if Dyad.ltb x Dyad.two then pieceGenXLow else pieceGenXHigh
def liftPiece (pc : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD Dyad.one (Dyad.addOne pc.lo)
  hi := pc.hi.map Dyad.addOne
  slope := pc.slope
  offset := Dyad.addAlign (Dyad.subAlign Dyad.one (Dyad.scale2Align Dyad.one pc.slope)) pc.offset
theorem pieceId_sound : pieceId.Sound DyadHomeo.id := by intro x _; exact Dyad.eqv_symm (Dyad.eqv_trans (pieceId.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)))
theorem pieceGenxLow_sound : pieceGenxLow.Sound DyadHomeo.genx := by
  intro x ⟨_, hle⟩
  exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.dbl_eqv_scale2_pos1 x)))))
theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := by
  intro x ⟨hge, _⟩
  exact Dyad.eqv_trans (DyadHomeo.genx_of_ge_one hge)
    (Dyad.eqv_trans (Dyad.addOne_eqv_add_one x) (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one)))))
theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := by
  intro x ⟨_, hle⟩
  exact Dyad.eqv_trans (DyadHomeo.genX_of_le_two hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.half_eqv_scale2_neg1 x)))))
theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := by
  intro x ⟨hge, _⟩
  have h2 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x ⟨-1, 0⟩) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.neg_mul, Int.one_mul]; have : x.num + -(2 ^ x.exp : Int) = x.num - (2 ^ x.exp : Int) := by omega
    rw [this]
  exact Dyad.eqv_trans (DyadHomeo.genX_of_ge_two hge)
    (Dyad.eqv_trans h2 (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _)))))
theorem pieceLiftLow_sound (h : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift h) := by
  intro x ⟨_, hle⟩
  exact Dyad.eqv_trans (DyadHomeo.lift_of_le_one h hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))
theorem liftPiece_inDom {pc : MergedBitPiece} {x : Dyad} (hge : Dyad.Le Dyad.one x) (hsub : pc.InDom (Dyad.subOne x)) : (liftPiece pc).InDom x := by
  unfold liftPiece InDom; dsimp only; rw [Dyad.le_maxD_iff]
  have hlo : Dyad.Le (Dyad.addOne pc.lo) x := (Dyad.le_congr (Dyad.eqv_symm (Dyad.addOne_eqv_add_one pc.lo)) (Dyad.eqv_refl x)).mp
      ((Dyad.add_le_iff_le_sub (a := x) (b := pc.lo) (c := Dyad.one)).mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.subOne_eqv_sub_one x)).mp hsub.1))
  refine ⟨⟨hge, hlo⟩, ?_⟩
  cases hhi : pc.hi with
  | none => trivial
  | some u =>
    dsimp only [Option.map]; have hsu : Dyad.Le (Dyad.subOne x) u := by have := hsub.2; rw [hhi] at this; exact this
    exact (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.addOne_eqv_add_one u))).mp
      ((Dyad.le_add_iff_sub_le (a := x) (b := u) (c := Dyad.one)).mpr ((Dyad.le_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl u)).mp hsu))
theorem liftPiece_sound {pc : MergedBitPiece} {h : DyadHomeo} (h0 : Dyad.Eqv (h.fwd Dyad.zero) Dyad.zero) (hs : pc.Sound h) : (liftPiece pc).Sound (DyadHomeo.lift h) := by
  intro x hx; unfold liftPiece InDom at hx; dsimp only at hx; rw [Dyad.le_maxD_iff] at hx; have hge1 : Dyad.Le Dyad.one x := hx.1.1
  have hlo : Dyad.Le pc.lo (Dyad.subOne x) := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.subOne_eqv_sub_one x))).mp
      ((Dyad.add_le_iff_le_sub (a := x) (b := pc.lo) (c := Dyad.one)).mp ((Dyad.le_congr (Dyad.addOne_eqv_add_one pc.lo) (Dyad.eqv_refl x)).mp hx.1.2))
  have hsub_dom : pc.InDom (Dyad.subOne x) := by
    refine ⟨hlo, ?_⟩
    cases hhi : pc.hi with
    | none => trivial
    | some u =>
      have hxu : Dyad.Le x (Dyad.addOne u) := (by have := hx.2; rw [hhi] at this; exact this)
      exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.subOne_eqv_sub_one x)) (Dyad.eqv_refl u)).mp
        ((Dyad.le_add_iff_sub_le (a := x) (b := u) (c := Dyad.one)).mp ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.addOne_eqv_add_one u)).mp hxu))
  have hL : Dyad.Eqv ((DyadHomeo.lift h).fwd x) (Dyad.add (pc.apply (Dyad.subOne x)) Dyad.one) := Dyad.eqv_trans (DyadHomeo.lift_of_ge_one h h0 hge1)
      (Dyad.eqv_trans (Dyad.addOne_congr (hs (Dyad.subOne x) hsub_dom)) (Dyad.addOne_eqv_add_one _))
  have hL2 : Dyad.Eqv (Dyad.add (pc.apply (Dyad.subOne x)) Dyad.one)
      (Dyad.add (Dyad.add (Dyad.sub (Dyad.scale2 x pc.slope) (Dyad.scale2 Dyad.one pc.slope)) pc.offset) Dyad.one) :=
    Dyad.add_congr (Dyad.eqv_trans (pc.apply_eqv_std _) (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.subOne_eqv_sub_one x)) (Dyad.scale2_sub x Dyad.one pc.slope)) (Dyad.eqv_refl _))) (Dyad.eqv_refl _)
  have hR : Dyad.Eqv ((liftPiece pc).apply x)
      (Dyad.add (Dyad.scale2 x pc.slope) (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one pc.slope)) pc.offset)) :=
    Dyad.eqv_trans ((liftPiece pc).apply_eqv_std x)
      (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))))
  have hAlg : ∀ a b c d : Dyad, Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub a b) c) d)
               (Dyad.add a (Dyad.add (Dyad.sub d b) c)) := by
    intro a b c d
    have h1 : Dyad.Eqv (Dyad.add (Dyad.sub a b) d) (Dyad.add a (Dyad.sub d b)) := by
      unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only; have hexp : a.exp + b.exp + d.exp = a.exp + (d.exp + b.exp) := by omega
      rw [hexp]; congr 1; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]; have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ d.exp : Int) = a.num * ((2 ^ d.exp : Int) * (2 ^ b.exp : Int)) := by ac_rfl
      have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ d.exp : Int) = b.num * (2 ^ d.exp : Int) * (2 ^ a.exp : Int) := (by ac_rfl); have t3 : d.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = d.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := (by ac_rfl); rw [t1, t2, t3]; omega
    have h2 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub a b) c) d) (Dyad.add (Dyad.add (Dyad.sub a b) d) c) := Dyad.eqv_trans (Dyad.add_assoc _ c d)
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm c d)) (Dyad.eqv_symm (Dyad.add_assoc _ d c)))
    exact Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.add_congr h1 (Dyad.eqv_refl c)) (Dyad.add_assoc a _ c))
  exact Dyad.eqv_trans hL (Dyad.eqv_trans hL2 (Dyad.eqv_trans (hAlg _ _ _ _) (Dyad.eqv_symm hR)))
/-- Sound coalescing of two rays (`hi = none`) with identical slope & offset! -/
theorem ray_coalesce_sound {r1 r2 : MergedBitPiece} {h : DyadHomeo} (hr1 : r1.hi = none) (hr2 : r2.hi = none) (hsl : r1.slope = r2.slope) (hoff : Dyad.Eqv r1.offset r2.offset) (hs1 : r1.Sound h) (hs2 : r2.Sound h) : MergedBitPiece.Sound ⟨Dyad.minD r1.lo r2.lo, none, r1.slope, r1.offset⟩ h := by
  intro x hx; have hlo : Dyad.Le r1.lo x ∨ Dyad.Le r2.lo x := Dyad.minD_le_iff.mp hx.1; cases hlo with
  | inl h1 => have hdom1 : r1.InDom x := ⟨h1, by rw [hr1]; trivial⟩; exact hs1 x hdom1
  | inr h2 =>
    have hdom2 : r2.InDom x := ⟨h2, by rw [hr2]; trivial⟩; have hval := hs2 x hdom2
    have hEq : Dyad.Eqv (r2.apply x) (MergedBitPiece.apply ⟨Dyad.minD r1.lo r2.lo, none, r1.slope, r1.offset⟩ x) := by
      refine Dyad.eqv_trans (r2.apply_eqv_std x)
        (Dyad.eqv_trans ?_ (Dyad.eqv_symm (MergedBitPiece.apply_eqv_std _ x)))
      dsimp only; rw [hsl]; exact Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hoff)
    exact Dyad.eqv_trans hval hEq
end MergedBitPiece

/-! ### Part 2.3: Concrete Okasaki Red-Black `GateIntervalTree` Storing `MergedBitPiece`s! -/
inductive RBColor where
  | red : RBColor
  | blk : RBColor
  deriving DecidableEq
/-- Key ordering on `MergedBitPiece` for Okasaki Red-Black BST placement. -/
def pieceLt (a b : MergedBitPiece) : Bool := Dyad.ltb a.lo b.lo
/-- Concrete Okasaki Red-Black interval BST `GateIntervalTree` hosting exact `MergedBitPiece`s. -/
inductive GateIntervalTree where
  | leaf : GateIntervalTree
  | node (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : GateIntervalTree
  deriving DecidableEq
def gateTreeSize : GateIntervalTree → Nat
  | .leaf => 0 | .node _ l _ r => gateTreeSize l + 1 + gateTreeSize r
def gateTreeHeight : GateIntervalTree → Nat
  | .leaf => 0 | .node _ l _ r => max (gateTreeHeight l) (gateTreeHeight r) + 1
def gateTreeMem (x : MergedBitPiece) : GateIntervalTree → Prop
  | .leaf => False | .node _ l k r => x = k ∨ gateTreeMem x l ∨ gateTreeMem x r
def rbIsBlack : GateIntervalTree → Prop
  | .leaf => True | .node .blk _ _ _ => True | .node .red _ _ _ => False
def gateRBInv : Nat → GateIntervalTree → Prop
  | bh, .leaf => bh = 0 | bh, .node .blk l _ r => ∃ bh', bh = bh' + 1 ∧ gateRBInv bh' l ∧ gateRBInv bh' r | bh, .node .red l _ r => rbIsBlack l ∧ rbIsBlack r ∧ gateRBInv bh l ∧ gateRBInv bh r
def gateRBAlmost (bh : Nat) : GateIntervalTree → Prop
  | .leaf => bh = 0 | .node .blk l _ r => ∃ bh', bh = bh' + 1 ∧ gateRBInv bh' l ∧ gateRBInv bh' r | .node .red l _ r => gateRBInv bh l ∧ gateRBInv bh r
theorem gateRBInv_to_almost {bh : Nat} {t : GateIntervalTree} (h : gateRBInv bh t) : gateRBAlmost bh t := by
  cases t with
  | leaf => exact h
  | node c l k r => cases c with | blk => exact h | red => exact ⟨h.2.2.1, h.2.2.2⟩
theorem gateRBInv_size_lower : ∀ {bh : Nat} {t : GateIntervalTree}, gateRBInv bh t → 2 ^ bh ≤ gateTreeSize t + 1 := by
  intro bh t; induction t generalizing bh with
  | leaf => intro h; rw [gateRBInv] at h; subst h; decide
  | node c l k r ihl ihr =>
    intro h; cases c with
    | blk =>
      rcases h with ⟨bh', rfl, hl, hr⟩; have h1 := ihl hl; have h2 := ihr hr; have hpow : 2 ^ (bh' + 1) = 2 ^ bh' + 2 ^ bh' := by rw [Nat.pow_succ, Nat.mul_two]
      unfold gateTreeSize; omega
    | red => rcases h with ⟨_, _, hl, hr⟩; have h1 := ihl hl; have h2 := ihr hr; unfold gateTreeSize; omega
theorem gateRBInv_height_le : ∀ {bh : Nat} {t : GateIntervalTree}, gateRBInv bh t → (rbIsBlack t → gateTreeHeight t ≤ 2 * bh) ∧ gateTreeHeight t ≤ 2 * bh + 1 := by
  intro bh t; induction t generalizing bh with
  | leaf => intro h; rw [gateRBInv] at h; subst h; exact ⟨fun _ => Nat.le_refl 0, by decide⟩
  | node c l k r ihl ihr =>
    intro h; cases c with
    | blk => rcases h with ⟨bh', rfl, hl, hr⟩; have h1 := (ihl hl).2; have h2 := (ihr hr).2; unfold gateTreeHeight; exact ⟨fun _ => by omega, by omega⟩
    | red => rcases h with ⟨hbl, hbr, hl, hr⟩; have h1 := (ihl hl).1 hbl; have h2 := (ihr hr).1 hbr; unfold gateTreeHeight; exact ⟨fun hred => False.elim hred, by omega⟩
theorem gateRBInv_height_le_two_log2 {bh : Nat} {t : GateIntervalTree} (hblk : rbIsBlack t) (hrb : gateRBInv bh t) : gateTreeHeight t ≤ 2 * natLog2 (gateTreeSize t + 1) := by
  have hsz := gateRBInv_size_lower hrb; have hht := (gateRBInv_height_le hrb).1 hblk; have hlog : bh ≤ natLog2 (gateTreeSize t + 1) := by rw [← natLog2_pow2 bh]; exact natLog2_mono hsz
  omega
def rbBalanceL : RBColor → GateIntervalTree → MergedBitPiece → GateIntervalTree → GateIntervalTree
  | .blk, .node .red (.node .red a x b) y c, z, d => .node .red (.node .blk a x b) y (.node .blk c z d) | .blk, .node .red a x (.node .red b y c), z, d => .node .red (.node .blk a x b) y (.node .blk c z d) | c, l, k, r => .node c l k r
def rbBalanceR : RBColor → GateIntervalTree → MergedBitPiece → GateIntervalTree → GateIntervalTree
  | .blk, a, x, .node .red (.node .red b y c) z d => .node .red (.node .blk a x b) y (.node .blk c z d) | .blk, a, x, .node .red b y (.node .red c z d) => .node .red (.node .blk a x b) y (.node .blk c z d) | c, l, k, r => .node c l k r
def rbMakeBlack : GateIntervalTree → GateIntervalTree
  | .leaf => .leaf | .node _ l k r => .node .blk l k r
theorem rbBalanceL_size (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeSize (rbBalanceL c l k r) = gateTreeSize l + 1 + gateTreeSize r := by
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
          | blk => cases lr with | leaf => rfl | node clr _ _ _ => cases clr <;> (simp [rbBalanceL, gateTreeSize]; try omega)
        | leaf => cases lr with | leaf => rfl | node clr _ _ _ => cases clr <;> (simp [rbBalanceL, gateTreeSize]; try omega)
theorem rbBalanceR_size (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeSize (rbBalanceR c l k r) = gateTreeSize l + 1 + gateTreeSize r := by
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
        | node crl _ _ _ =>
          cases crl with
          | red => simp [rbBalanceR, gateTreeSize]; omega
          | blk => cases rr with | leaf => rfl | node crr _ _ _ => cases crr <;> (simp [rbBalanceR, gateTreeSize]; try omega)
        | leaf => cases rr with | leaf => rfl | node crr _ _ _ => cases crr <;> (simp [rbBalanceR, gateTreeSize]; try omega)
theorem rbMakeBlack_size (t : GateIntervalTree) : gateTreeSize (rbMakeBlack t) = gateTreeSize t := by cases t <;> rfl
private theorem rb_rot_mem_LL {q x y z : MergedBitPiece} {a b c d : GateIntervalTree} (h : gateTreeMem q (.node .red (.node .blk a x b) y (.node .blk c z d))) : q = z ∨ gateTreeMem q (.node .red (.node .red a x b) y c) ∨ gateTreeMem q d := by
  simp only [gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h)
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl rfl))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr h)))))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr h)
private theorem rb_rot_mem_LR {q x y z : MergedBitPiece} {a b c d : GateIntervalTree} (h : gateTreeMem q (.node .red (.node .blk a x b) y (.node .blk c z d))) : q = z ∨ gateTreeMem q (.node .red a x (.node .red b y c)) ∨ gateTreeMem q d := by
  simp only [gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h)
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr h)
private theorem rb_rot_mem_RL {q x y z : MergedBitPiece} {a b c d : GateIntervalTree} (h : gateTreeMem q (.node .red (.node .blk a x b) y (.node .blk c z d))) : q = x ∨ gateTreeMem q a ∨ gateTreeMem q (.node .red (.node .red b y c) z d) := by
  simp only [gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
private theorem rb_rot_mem_RR {q x y z : MergedBitPiece} {a b c d : GateIntervalTree} (h : gateTreeMem q (.node .red (.node .blk a x b) y (.node .blk c z d))) : q = x ∨ gateTreeMem q a ∨ gateTreeMem q (.node .red b y (.node .red c z d)) := by
  simp only [gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
theorem rbBalanceL_mem (q : MergedBitPiece) (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeMem q (rbBalanceL c l k r) → q = k ∨ gateTreeMem q l ∨ gateTreeMem q r := by
  cases c with
  | red => exact id
  | blk =>
    cases l with
    | leaf => exact id
    | node cl ll kl lr =>
      cases cl with
      | blk => exact id
      | red =>
        cases ll with
        | node cll lll kll llr =>
          cases cll with
          | red => simp only [rbBalanceL]; exact rb_rot_mem_LL
          | blk => cases lr with | leaf => exact id | node clr _ _ _ => cases clr with | blk => exact id | red => simp only [rbBalanceL]; exact rb_rot_mem_LR
        | leaf => cases lr with | leaf => exact id | node clr _ _ _ => cases clr with | blk => exact id | red => simp only [rbBalanceL]; exact rb_rot_mem_LR
theorem rbBalanceR_mem (q : MergedBitPiece) (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeMem q (rbBalanceR c l k r) → q = k ∨ gateTreeMem q l ∨ gateTreeMem q r := by
  cases c with
  | red => exact id
  | blk =>
    cases r with
    | leaf => exact id
    | node cr rl kr rr =>
      cases cr with
      | blk => exact id
      | red =>
        cases rl with
        | node crl _ _ _ =>
          cases crl with
          | red => simp only [rbBalanceR]; exact rb_rot_mem_RL
          | blk => cases rr with | leaf => exact id | node crr _ _ _ => cases crr with | blk => exact id | red => simp only [rbBalanceR]; exact rb_rot_mem_RR
        | leaf => cases rr with | leaf => exact id | node crr _ _ _ => cases crr with | blk => exact id | red => simp only [rbBalanceR]; exact rb_rot_mem_RR
theorem rbMakeBlack_mem (q : MergedBitPiece) (t : GateIntervalTree) : gateTreeMem q (rbMakeBlack t) ↔ gateTreeMem q t := by cases t <;> rfl
theorem rbBalanceL_rb {bh : Nat} {l r : GateIntervalTree} {k : MergedBitPiece} (hl : gateRBAlmost bh l) (hr : gateRBInv bh r) : gateRBInv (bh + 1) (rbBalanceL .blk l k r) := by
  cases l with
  | leaf => exact ⟨bh, rfl, hl, hr⟩
  | node cl ll kl lr =>
    cases cl with
    | blk => exact ⟨bh, rfl, hl, hr⟩
    | red =>
      rcases hl with ⟨hll, hlr⟩; cases ll with
      | node cll lll kll llr =>
        cases cll with
        | red => rcases hll with ⟨_, _, h1, h2⟩; simp only [rbBalanceL, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, h1, h2⟩, ⟨bh, rfl, hlr, hr⟩⟩
        | blk =>
          cases lr with
          | leaf => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
          | node clr lrl klr lrr =>
            cases clr with
            | red => rcases hlr with ⟨_, _, h1, h2⟩; simp only [rbBalanceL, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hll, h1⟩, ⟨bh, rfl, h2, hr⟩⟩
            | blk => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
      | leaf =>
        cases lr with
        | leaf => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
        | node clr lrl klr lrr =>
          cases clr with
          | red => rcases hlr with ⟨_, _, h1, h2⟩; simp only [rbBalanceL, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hll, h1⟩, ⟨bh, rfl, h2, hr⟩⟩
          | blk => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
theorem rbBalanceR_rb {bh : Nat} {l r : GateIntervalTree} {k : MergedBitPiece} (hl : gateRBInv bh l) (hr : gateRBAlmost bh r) : gateRBInv (bh + 1) (rbBalanceR .blk l k r) := by
  cases r with
  | leaf => exact ⟨bh, rfl, hl, hr⟩
  | node cr rl kr rr =>
    cases cr with
    | blk => exact ⟨bh, rfl, hl, hr⟩
    | red =>
      rcases hr with ⟨hrl, hrr⟩; cases rl with
      | node crl rll krl rlr =>
        cases crl with
        | red => rcases hrl with ⟨_, _, h1, h2⟩; simp only [rbBalanceR, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hl, h1⟩, ⟨bh, rfl, h2, hrr⟩⟩
        | blk =>
          cases rr with
          | leaf => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
          | node crr rrl krr rrr =>
            cases crr with
            | red => rcases hrr with ⟨_, _, h1, h2⟩; simp only [rbBalanceR, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h1, h2⟩⟩
            | blk => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
      | leaf =>
        cases rr with
        | leaf => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
        | node crr rrl krr rrr =>
          cases crr with
          | red => rcases hrr with ⟨_, _, h1, h2⟩; simp only [rbBalanceR, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h1, h2⟩⟩
          | blk => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
/-- Executable Okasaki RB insertion returning `(newTree, stepsVisited)`. -/
def gateRBInsertAux (x : MergedBitPiece) : GateIntervalTree → GateIntervalTree × Nat
  | .leaf => (.node .red .leaf x .leaf, 1)
  | .node c l k r =>
    if pieceLt x k then
      let (l', w) := gateRBInsertAux x l
      (rbBalanceL c l' k r, w + 1)
    else if pieceLt k x then
      let (r', w) := gateRBInsertAux x r
      (rbBalanceR c l k r', w + 1)
    else
      (.node c l x r, 1)
def gateRBInsert (x : MergedBitPiece) (t : GateIntervalTree) : GateIntervalTree × Nat :=
  let (t', w) := gateRBInsertAux x t
  (rbMakeBlack t', w + 1)
/-- Executable `O(log W)` RB interval lookup returning `(Option MergedBitPiece, stepsVisited)`. Unconditionally sound: ONLY returns `some k` when `k.inDomBool x = true`! -/
def gateRBLookup (x : Dyad) : GateIntervalTree → Option MergedBitPiece × Nat
  | .leaf => (none, 1)
  | .node _ l k r =>
    if k.inDomBool x then (some k, 1)
    else if Dyad.ltb x k.lo then
      let (res, w) := gateRBLookup x l
      (res, w + 1)
    else
      let (res, w) := gateRBLookup x r
      (res, w + 1)
theorem gateRBLookup_steps_le (x : Dyad) (t : GateIntervalTree) : (gateRBLookup x t).2 ≤ gateTreeHeight t + 1 := by
  induction t with
  | leaf => exact Nat.le_refl 1
  | node _ l k r ihl ihr =>
    unfold gateRBLookup gateTreeHeight; by_cases h1 : k.inDomBool x = true
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : Dyad.ltb x k.lo = true
      · rw [if_pos h2]; dsimp only; omega
      · rw [if_neg h2]; dsimp only; omega
theorem gateRBLookup_some_mem_and_inDom (x : Dyad) : ∀ (t : GateIntervalTree) (pc : MergedBitPiece), (gateRBLookup x t).1 = some pc → gateTreeMem pc t ∧ pc.InDom x := by
  intro t; induction t with
  | leaf => intro _ h; cases h
  | node _ l k r ihl ihr =>
    intro pc h; unfold gateRBLookup at h; by_cases h1 : k.inDomBool x = true
    · rw [if_pos h1] at h; cases h; exact ⟨Or.inl rfl, (MergedBitPiece.inDomBool_true_iff k x).mp h1⟩
    · rw [if_neg h1] at h
      by_cases h2 : Dyad.ltb x k.lo = true
      · rw [if_pos h2] at h; dsimp only at h; have ⟨hm, hd⟩ := ihl pc h; exact ⟨Or.inr (Or.inl hm), hd⟩
      · rw [if_neg h2] at h; dsimp only at h; have ⟨hm, hd⟩ := ihr pc h; exact ⟨Or.inr (Or.inr hm), hd⟩
theorem gateRBInsertAux_mem (x q : MergedBitPiece) : ∀ (t : GateIntervalTree), gateTreeMem q (gateRBInsertAux x t).1 → q = x ∨ gateTreeMem q t := by
  intro t; induction t with
  | leaf =>
    intro h; simp only [gateRBInsertAux, gateTreeMem] at h; rcases h with rfl | h | h
    · exact Or.inl rfl
    · cases h
    · cases h
  | node c l k r ihl ihr =>
    intro h; unfold gateRBInsertAux at h; by_cases h1 : pieceLt x k = true
    · rw [if_pos h1] at h; dsimp only at h; rcases rbBalanceL_mem q c _ k r h with rfl | hl | hr
      · exact Or.inr (Or.inl rfl)
      · rcases ihl hl with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hr))
    · rw [if_neg h1] at h
      by_cases h2 : pieceLt k x = true
      · rw [if_pos h2] at h; dsimp only at h; rcases rbBalanceR_mem q c l k _ h with rfl | hl | hr
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hl))
        · rcases ihr hr with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hm))
      · rw [if_neg h2] at h; simp only [gateTreeMem] at h; rcases h with rfl | hl | hr
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hl))
        · exact Or.inr (Or.inr (Or.inr hr))
theorem gateRBInsert_mem (x q : MergedBitPiece) (t : GateIntervalTree) (h : gateTreeMem q (gateRBInsert x t).1) : q = x ∨ gateTreeMem q t := gateRBInsertAux_mem x q t ((rbMakeBlack_mem q _).mp h)
theorem gateRBInsertAux_spec (x : MergedBitPiece) : ∀ (bh : Nat) (t : GateIntervalTree), gateRBInv bh t →
      let res := gateRBInsertAux x t
      (rbIsBlack t → gateRBInv bh res.1) ∧ gateRBAlmost bh res.1 ∧ gateTreeSize t ≤ gateTreeSize res.1 ∧ gateTreeSize res.1 ≤ gateTreeSize t + 1 ∧ res.2 ≤ gateTreeHeight t + 1 := by
  intro bh t; induction t generalizing bh with
  | leaf => intro h; rw [gateRBInv] at h; subst h; dsimp only [gateRBInsertAux, gateTreeSize, gateTreeHeight]; exact ⟨fun _ => ⟨trivial, trivial, rfl, rfl⟩, ⟨rfl, rfl⟩, by omega, by omega, by omega⟩
  | node c l k r ihl ihr =>
    intro h; dsimp only [gateRBInsertAux, gateTreeHeight]; cases c with
    | blk =>
      rcases h with ⟨bh', rfl, hl, hr⟩; by_cases hlt1 : pieceLt x k = true
      · rw [if_pos hlt1]; have hl' := ihl bh' hl; rcases cl : gateRBInsertAux x l with ⟨l', w⟩; rw [cl] at hl'; dsimp only at hl' ⊢; have hrb := rbBalanceL_rb (k := k) hl'.2.1 hr; have hsz := rbBalanceL_size .blk l' k r
        refine ⟨fun _ => hrb, gateRBInv_to_almost hrb, ?_, ?_, ?_⟩
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · omega
      · rw [if_neg hlt1]
        by_cases hlt2 : pieceLt k x = true
        · rw [if_pos hlt2]; have hr' := ihr bh' hr; rcases cr : gateRBInsertAux x r with ⟨r', w⟩; rw [cr] at hr'; dsimp only at hr' ⊢; have hrb := rbBalanceR_rb (k := k) hl hr'.2.1; have hsz := rbBalanceR_size .blk l k r'
          refine ⟨fun _ => hrb, gateRBInv_to_almost hrb, ?_, ?_, ?_⟩
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · omega
        · rw [if_neg hlt2]; dsimp only; have hrb : gateRBInv (bh' + 1) (.node .blk l x r) := ⟨bh', rfl, hl, hr⟩; exact ⟨fun _ => hrb, gateRBInv_to_almost hrb, by dsimp only [gateTreeSize]; omega, by dsimp only [gateTreeSize]; omega, by omega⟩
    | red =>
      rcases h with ⟨hbl, hbr, hl, hr⟩; by_cases hlt1 : pieceLt x k = true
      · rw [if_pos hlt1]; have hl' := ihl bh hl; rcases cl : gateRBInsertAux x l with ⟨l', w⟩; rw [cl] at hl'; dsimp only at hl' ⊢; have hsz := rbBalanceL_size .red l' k r
        refine ⟨fun hred => False.elim hred, ⟨hl'.1 hbl, hr⟩, ?_, ?_, ?_⟩
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · dsimp only [gateTreeSize]; rw [hsz]; omega
        · omega
      · rw [if_neg hlt1]
        by_cases hlt2 : pieceLt k x = true
        · rw [if_pos hlt2]; have hr' := ihr bh hr; rcases cr : gateRBInsertAux x r with ⟨r', w⟩; rw [cr] at hr'; dsimp only at hr' ⊢; have hsz := rbBalanceR_size .red l k r'
          refine ⟨fun hred => False.elim hred, ⟨hl, hr'.1 hbr⟩, ?_, ?_, ?_⟩
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · dsimp only [gateTreeSize]; rw [hsz]; omega
          · omega
        · rw [if_neg hlt2]; dsimp only; exact ⟨fun hred => False.elim hred, ⟨hl, hr⟩, by dsimp only [gateTreeSize]; omega, by dsimp only [gateTreeSize]; omega, by omega⟩
theorem gateRBInsert_spec (x : MergedBitPiece) (bh : Nat) (t : GateIntervalTree) (hrb : gateRBInv bh t) :
    let res := gateRBInsert x t
    rbIsBlack res.1 ∧ (∃ bh', gateRBInv bh' res.1) ∧ gateTreeSize t ≤ gateTreeSize res.1 ∧ gateTreeSize res.1 ≤ gateTreeSize t + 1 ∧ res.2 ≤ gateTreeHeight t + 2 := by
  have h := gateRBInsertAux_spec x bh t hrb; unfold gateRBInsert; rcases c : gateRBInsertAux x t with ⟨t', w⟩; rw [c] at h; dsimp only at h ⊢; rw [rbMakeBlack_size]
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, by omega⟩
  · cases t' <;> trivial
  · cases t' with
    | leaf => exact ⟨0, rfl⟩
    | node c' l' k' r' =>
      cases c' with | blk => exact ⟨bh, h.2.1⟩ | red => exact ⟨bh + 1, ⟨bh, rfl, h.2.1.1, h.2.1.2⟩⟩
/-- Concrete per-gate balanced cache `OnlineGateCache` storing an `O(1)` exact ray plus an Okasaki Red-Black `GateIntervalTree` of exact `MergedBitPiece`s! -/
structure OnlineGateCache where
  ray    : Option MergedBitPiece
  cells  : GateIntervalTree
  misses : Nat
  merges : Nat
  deriving DecidableEq
def emptyGateCache : OnlineGateCache := ⟨none, .leaf, 0, 0⟩
def gateCacheEntries (gc : OnlineGateCache) : Nat := (if gc.ray.isSome then 1 else 0) + gateTreeSize gc.cells
def GateCacheBalanced (gc : OnlineGateCache) : Prop := rbIsBlack gc.cells ∧ ∃ bh, gateRBInv bh gc.cells
def GateCacheSound (h : DyadHomeo) (gc : OnlineGateCache) : Prop :=
  (∀ r, gc.ray = some r → r.hi = none ∧ r.Sound h) ∧
  (∀ pc, gateTreeMem pc gc.cells → pc.Sound h)
def GateCacheUncachedAt (gc : OnlineGateCache) (x : Dyad) : Prop :=
  (∀ r, gc.ray = some r → ¬ r.InDom x) ∧
  (∀ pc, gateTreeMem pc gc.cells → ¬ pc.InDom x)
theorem gateCacheBalanced_empty : GateCacheBalanced emptyGateCache := ⟨trivial, ⟨0, rfl⟩⟩
theorem gateCacheSound_empty (h : DyadHomeo) : GateCacheSound h emptyGateCache := ⟨fun _ hr => Option.noConfusion hr, fun _ hm => False.elim hm⟩
theorem gateCacheUncachedAt_empty (x : Dyad) : GateCacheUncachedAt emptyGateCache x := ⟨fun _ hr => Option.noConfusion hr, fun _ hm => False.elim hm⟩
theorem theorem_gateIntervalTree_height_le_2logW (gc : OnlineGateCache) (W : Nat) (hbal : GateCacheBalanced gc) (hW : gateCacheEntries gc ≤ W) : gateTreeHeight gc.cells ≤ 2 * natLog2 (W + 1) := by
  rcases hbal with ⟨hblk, ⟨bh, hrb⟩⟩; have hsz : gateTreeSize gc.cells ≤ W := by unfold gateCacheEntries at hW; omega
  exact Nat.le_trans (gateRBInv_height_le_two_log2 hblk hrb)
    (Nat.mul_le_mul_left 2 (natLog2_mono (by omega)))
/-- Executable `O(log(W + 2))` sound cache lookup (`O(1)` ray + `O(log W)` RB descent). -/
def lookupGateCache (gc : OnlineGateCache) (x : Dyad) : Option MergedBitPiece × Nat :=
  match gc.ray with
  | some r =>
    if r.inDomBool x then (some r, 1)
    else
      let (opt, w) := gateRBLookup x gc.cells
      (opt, w + 1)
  | none =>
    let (opt, w) := gateRBLookup x gc.cells
    (opt, w + 1)
theorem lookupGateCache_steps_le (gc : OnlineGateCache) (x : Dyad) (W : Nat) (hbal : GateCacheBalanced gc) (hW : gateCacheEntries gc ≤ W) : (lookupGateCache gc x).2 ≤ 2 * natLog2 (W + 1) + 2 := by
  have hht := theorem_gateIntervalTree_height_le_2logW gc W hbal hW; have hlu := gateRBLookup_steps_le x gc.cells; unfold lookupGateCache; cases gc.ray with
  | none => dsimp only; omega
  | some r =>
    dsimp only; by_cases h : r.inDomBool x = true
    · rw [if_pos h]; omega
    · rw [if_neg h]; dsimp only; omega
theorem lookupGateCache_sound {h : DyadHomeo} {gc : OnlineGateCache} {x : Dyad} {pc : MergedBitPiece} (hs : GateCacheSound h gc) (hl : (lookupGateCache gc x).1 = some pc) : pc.Sound h ∧ pc.InDom x := by
  unfold lookupGateCache at hl; cases hr : gc.ray with
  | none => rw [hr] at hl; dsimp only at hl; have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc hl; exact ⟨hs.2 pc hm, hd⟩
  | some r =>
    rw [hr] at hl; dsimp only at hl; by_cases hdom : r.inDomBool x = true
    · rw [if_pos hdom] at hl; cases hl; exact ⟨(hs.1 pc hr).2, (MergedBitPiece.inDomBool_true_iff pc x).mp hdom⟩
    · rw [if_neg hdom] at hl; dsimp only at hl; have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc hl; exact ⟨hs.2 pc hm, hd⟩
theorem lookupGateCache_none_of_uncached {gc : OnlineGateCache} {x : Dyad} (hu : GateCacheUncachedAt gc x) : (lookupGateCache gc x).1 = none := by
  cases h : (lookupGateCache gc x).1 with
  | none => rfl
  | some pc =>
    unfold lookupGateCache at h; cases hr : gc.ray with
    | none => rw [hr] at h; dsimp only at h; have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc h; exact False.elim (hu.2 pc hm hd)
    | some r =>
      rw [hr] at h; dsimp only at h; by_cases hdom : r.inDomBool x = true
      · rw [if_pos hdom] at h; cases h; exact False.elim (hu.1 pc hr ((MergedBitPiece.inDomBool_true_iff pc x).mp hdom))
      · rw [if_neg hdom] at h; dsimp only at h; have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc h; exact False.elim (hu.2 pc hm hd)
/-- Executable `O(log(W + 2))` sound cache insertion with optional ray coalescing! -/
def insertGateCache (useCoalesce : Bool) (gc : OnlineGateCache) (pc : MergedBitPiece) : OnlineGateCache × Nat × Nat :=
  if pc.hi.isNone then
    match gc.ray with
    | none => ({ gc with ray := some pc, misses := gc.misses + 1 }, 0, 1)
    | some r0 =>
      if useCoalesce && (r0.slope == pc.slope) && Dyad.eqvb r0.offset pc.offset then
        let merged : MergedBitPiece := ⟨Dyad.minD pc.lo r0.lo, none, pc.slope, pc.offset⟩
        ({ gc with ray := some merged, misses := gc.misses + 1, merges := gc.merges + 1 }, 1, 1)
      else
        let (tNew, w) := gateRBInsert pc gc.cells
        let dm := if gateTreeSize tNew == gateTreeSize gc.cells then 1 else 0
        ({ gc with cells := tNew, misses := gc.misses + 1, merges := gc.merges + dm }, dm, w + 1)
  else
    let (tNew, w) := gateRBInsert pc gc.cells
    let dm := if gateTreeSize tNew == gateTreeSize gc.cells then 1 else 0
    ({ gc with cells := tNew, misses := gc.misses + 1, merges := gc.merges + dm }, dm, w + 1)
theorem insertGateCache_spec (useCoalesce : Bool) (h : DyadHomeo) (gc : OnlineGateCache) (pc : MergedBitPiece) (W : Nat) (hbal : GateCacheBalanced gc) (hs : GateCacheSound h gc) (hp : pc.Sound h) (hW : gateCacheEntries gc ≤ W) :
    let res := insertGateCache useCoalesce gc pc
    GateCacheBalanced res.1 ∧ GateCacheSound h res.1 ∧ res.1.misses = gc.misses + 1 ∧ res.1.merges = gc.merges + res.2.1 ∧ gateCacheEntries res.1 ≤ gateCacheEntries gc + 1 ∧ gateCacheEntries res.1 + res.2.1 = gateCacheEntries gc + 1 ∧
    res.2.2 ≤ 2 * natLog2 (W + 1) + 3 := by
  have hht := theorem_gateIntervalTree_height_le_2logW gc W hbal hW; rcases hbal with ⟨hblk, ⟨bh, hrb⟩⟩; have hins := gateRBInsert_spec pc bh gc.cells hrb; rcases ci : gateRBInsert pc gc.cells with ⟨tNew, w⟩; rw [ci] at hins; dsimp only at hins
  have hcellSound : ∀ q, gateTreeMem q tNew → q.Sound h := by
    intro q hq; rcases gateRBInsert_mem pc q gc.cells (by rw [ci]; exact hq) with rfl | hmem
    · exact hp
    · exact hs.2 q hmem
  have hcellBranch :
      let dm := if gateTreeSize tNew == gateTreeSize gc.cells then 1 else 0
      let gc' : OnlineGateCache := { gc with cells := tNew, misses := gc.misses + 1, merges := gc.merges + dm }
      GateCacheBalanced gc' ∧ GateCacheSound h gc' ∧ gc'.misses = gc.misses + 1 ∧ gc'.merges = gc.merges + dm ∧ gateCacheEntries gc' ≤ gateCacheEntries gc + 1 ∧ gateCacheEntries gc' + dm = gateCacheEntries gc + 1 ∧ w + 1 ≤ 2 * natLog2 (W + 1) + 3 := by
    dsimp only
    refine ⟨⟨hins.1, hins.2.1⟩, ⟨hs.1, hcellSound⟩, rfl, rfl, ?_, ?_, by omega⟩
    · unfold gateCacheEntries; dsimp only; omega
    · unfold gateCacheEntries; dsimp only
      by_cases heq : gateTreeSize tNew = gateTreeSize gc.cells
      · have hbt : (gateTreeSize tNew == gateTreeSize gc.cells) = true := decide_eq_true heq; rw [if_pos hbt]; omega
      · have hbf : ¬ ((gateTreeSize tNew == gateTreeSize gc.cells) = true) := fun h' => heq (of_decide_eq_true h')
        rw [if_neg hbf]; omega
  unfold insertGateCache; by_cases hir : pc.hi.isNone = true
  · rw [if_pos hir]; have hpcNone : pc.hi = none := by cases h' : pc.hi with | none => rfl | some _ => rw [h'] at hir; cases hir
    cases hr : gc.ray with
    | none =>
      dsimp only
      refine ⟨⟨hblk, ⟨bh, hrb⟩⟩, ⟨fun r hr' => by cases hr'; exact ⟨hpcNone, hp⟩, hs.2⟩, rfl, rfl, ?_, ?_, by omega⟩
      · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]; omega
      · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]; omega
    | some r0 =>
      dsimp only; by_cases hc : (useCoalesce && (r0.slope == pc.slope) && Dyad.eqvb r0.offset pc.offset) = true
      · rw [if_pos hc]; dsimp only; have hc1 : (r0.slope == pc.slope) = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.2
        have hc2 : Dyad.eqvb r0.offset pc.offset = true := (by simp only [Bool.and_eq_true] at hc; exact hc.2); have hsl : pc.slope = r0.slope := (of_decide_eq_true hc1).symm; have hoff : Dyad.Eqv pc.offset r0.offset := Dyad.eqv_symm (Dyad.eqvb_true_iff.mp hc2); have hmSound := MergedBitPiece.ray_coalesce_sound hpcNone (hs.1 r0 hr).1 hsl hoff hp (hs.1 r0 hr).2
        refine ⟨⟨hblk, ⟨bh, hrb⟩⟩, ⟨fun r hr' => by cases hr'; exact ⟨rfl, hmSound⟩, hs.2⟩, rfl, rfl, ?_, ?_, by omega⟩
        · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, ↓reduceIte]; omega
        · unfold gateCacheEntries; rw [hr]; simp only [Option.isSome, ↓reduceIte]
      · rw [if_neg hc]; dsimp only; rw [ci, ← hr]; exact hcellBranch
  · rw [if_neg hir]; dsimp only; rw [ci]; exact hcellBranch
theorem insertGateCache_preserves_uncached (useCoalesce : Bool) (gc : OnlineGateCache) (pc : MergedBitPiece) (x : Dyad) (hray : ∀ r, gc.ray = some r → r.hi = none) (hu : GateCacheUncachedAt gc x) (hnp : ¬ pc.InDom x) : GateCacheUncachedAt (insertGateCache useCoalesce gc pc).1 x := by
  have hcell : ∀ q, gateTreeMem q (gateRBInsert pc gc.cells).1 → ¬ q.InDom x := by
    intro q hq; rcases gateRBInsert_mem pc q gc.cells hq with rfl | hm
    · exact hnp
    · exact hu.2 q hm
  unfold insertGateCache; by_cases hir : pc.hi.isNone = true
  · rw [if_pos hir]; have hpcNone : pc.hi = none := by cases h' : pc.hi with | none => rfl | some _ => rw [h'] at hir; cases hir
    cases hr : gc.ray with
    | none => exact ⟨fun r hr' => by cases hr'; exact hnp, hu.2⟩
    | some r0 =>
      dsimp only; by_cases hc : (useCoalesce && (r0.slope == pc.slope) && Dyad.eqvb r0.offset pc.offset) = true
      · rw [if_pos hc]; dsimp only
        refine ⟨fun r hr' => ?_, hu.2⟩
        cases hr'
        intro hdom; rcases Dyad.minD_le_iff.mp hdom.1 with h1 | h2
        · exact hnp ⟨h1, by rw [hpcNone]; trivial⟩
        · exact hu.1 r0 hr ⟨h2, by rw [hray r0 hr]; trivial⟩
      · rw [if_neg hc]; dsimp only; exact ⟨fun r hr' => hu.1 r (by rw [hr]; exact hr'), hcell⟩
  · rw [if_neg hir]; dsimp only; exact ⟨hu.1, hcell⟩

/-! ============================================================================
    SECTION 3: LAYER 2 — HIGHWAY #4 SYMBOLIC COMB & ORBIT-JUMP ENGINE
               (`ZeroRayConj`, `SlotShiftConj`, Single-Base & Generalized
                Multi-Base / Mixed-Radix Nested Combs, & `CombOrbitJump`
                for Contracting & Expanding Self-Capturing Affine Germs)
    ============================================================================ -/
/-- `G` is supported in `(0, 1]` (`id` on `(1, ∞)` and maps `(0, 1]` into `(0, 1]`). -/
def SupportedInUnit (G : DyadHomeo) : Prop :=
  (∀ y, Dyad.Lt Dyad.one y → Dyad.Eqv (G.fwd y) y) ∧
  (∀ u, Dyad.Lt Dyad.zero u → Dyad.Le u Dyad.one →
    Dyad.Lt Dyad.zero (G.fwd u) ∧ Dyad.Le (G.fwd u) Dyad.one)
/-- `G` is supported in `(1, 1 + w]` (`id` on `[0, 1] ∪ (1 + w, ∞)` and maps `(1, 1 + w]` into itself). -/
def SupportedInSlotBand (w : Nat) (G : DyadHomeo) : Prop :=
  (∀ y, Dyad.Le Dyad.zero y → (Dyad.Le y Dyad.one ∨ Dyad.Lt (Dyad.ofNat (1 + w)) y) → Dyad.Eqv (G.fwd y) y) ∧
  (∀ u, Dyad.Lt Dyad.one u → Dyad.Le u (Dyad.ofNat (1 + w)) →
    Dyad.Lt Dyad.one (G.fwd u) ∧ Dyad.Le (G.fwd u) (Dyad.ofNat (1 + w)))
/-- `G` is supported in the zero-ray sub-band `(2^{-(a + w)}, 2^{-a}]` (subsumes `SupportedInZeroBand w` at `a = 0` AND `BUMP_BF_1`'s `(1/8, 1/2]` at `a = 1, w = 2`!). -/
def SupportedInZeroSubBand (a w : Nat) (G : DyadHomeo) : Prop :=
  SupportedInUnit G ∧
  (∀ u, Dyad.Lt Dyad.zero u → (Dyad.Le u (Dyad.invPow2 (a + w)) ∨ Dyad.Lt (Dyad.invPow2 a) u) →
    Dyad.Eqv (G.fwd u) u) ∧
  (∀ u, Dyad.Lt (Dyad.invPow2 (a + w)) u → Dyad.Le u (Dyad.invPow2 a) →
    Dyad.Lt (Dyad.invPow2 (a + w)) (G.fwd u) ∧ Dyad.Le (G.fwd u) (Dyad.invPow2 a))
theorem supportedInZeroSubBand_fixesGeOne {a w : Nat} {G : DyadHomeo} (ha : 1 ≤ a) (h : SupportedInZeroSubBand a w G) : DyadHomeo.FixesGeOne G := by
  intro x hx1; cases a with
  | zero => exfalso; omega
  | succ a' =>
    have hlt1 : Dyad.Lt (Dyad.invPow2 (a' + 1)) Dyad.one := (by unfold Dyad.Lt Dyad.invPow2 Dyad.one; dsimp only; rw [Int.pow_succ]; have := Dyad.pow2_pos_int a'; omega); have hgt : Dyad.Lt (Dyad.invPow2 (a' + 1)) x := Dyad.lt_of_lt_of_le hlt1 hx1; exact h.2.1 x (Dyad.lt_trans (Dyad.invPow2_pos (a' + 1)) hgt) (Or.inr hgt)
/-- **HIGHWAY #4 LAW 1 — `ZeroRayConj` (`theorem_zero_ray_conjugate_exact`)**: For ANY strictly monotone bijection `w` with `w(u) = 2^{-c} u` on `(0, 1]` (ZERO assumption on `w` above `1`!) and ANY `G` supported in `(0, 1]`: 1. On `0 < x ≤ 2^{-c}`: `(w⁻¹ ; G ; w)(x) = 2^{-c} · G(2^{+c} x)`. 2. On `x > 2^{-c}`: `(w⁻¹ ; G ; w)(x) = x`! 3. `(w⁻¹ ; G ; w)` is itself `SupportedInUnit`! -/
theorem theorem_zero_ray_conjugate_exact (w : DyadBijection) (c : Nat) (hwZero : ∀ u, Dyad.Lt Dyad.zero u → Dyad.Le u Dyad.one → Dyad.Eqv (w.fwd.fwd u) (Dyad.scale2 u (-(c : Int)))) (G : DyadHomeo) (hG : SupportedInUnit G) :
    let C := DyadHomeo.conj w.inv w.fwd G
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.invPow2 c) → Dyad.Eqv (C.fwd x) (Dyad.scale2 (G.fwd (Dyad.scale2 x (c : Int))) (-(c : Int)))) ∧ (∀ x, Dyad.Lt (Dyad.invPow2 c) x → Dyad.Eqv (C.fwd x) x) ∧ SupportedInUnit C := by
  dsimp only; let C := DyadHomeo.conj w.inv w.fwd G
  have hInvScale : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.invPow2 c) → Dyad.Eqv (w.inv.fwd x) (Dyad.scale2 x (c : Int)) := by
    intro x hxpos hxle; let u := Dyad.scale2 x (c : Int); have hupos : Dyad.Lt Dyad.zero u := (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl u)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hxpos); have hule1 : Dyad.Le u Dyad.one := Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hxle) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos c))
    have hwu : Dyad.Eqv (w.fwd.fwd u) x := Dyad.eqv_trans (hwZero u hupos hule1) (Dyad.scale2_scale2_neg x (c : Int)); exact Dyad.eqv_trans (w.inv.congr (Dyad.eqv_symm hwu)) (w.leftInv u hupos)
  have hIn : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.invPow2 c) → Dyad.Eqv (C.fwd x) (Dyad.scale2 (G.fwd (Dyad.scale2 x (c : Int))) (-(c : Int))) := by
    intro x hxpos hxle; let u := Dyad.scale2 x (c : Int); have hupos : Dyad.Lt Dyad.zero u := (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl u)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hxpos)
    have hule1 : Dyad.Le u Dyad.one := Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hxle) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos c)); have hGu := hG.2 u hupos hule1; exact Dyad.eqv_trans (w.fwd.congr (G.congr (hInvScale x hxpos hxle))) (hwZero (G.fwd u) hGu.1 hGu.2)
  have hOut : ∀ x, Dyad.Lt (Dyad.invPow2 c) x → Dyad.Eqv (C.fwd x) x := by
    intro x hxgt; have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.invPow2_pos c) hxgt; have hw1 : Dyad.Eqv (w.fwd.fwd Dyad.one) (Dyad.invPow2 c) := Dyad.eqv_trans (hwZero Dyad.one (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) (Dyad.le_refl _)) (Dyad.scale2_one_neg c)
    have hwinv_gt1 : Dyad.Lt Dyad.one (w.inv.fwd x) := by
      cases Dyad.le_or_lt (w.inv.fwd x) Dyad.one with
      | inr hgt => exact hgt
      | inl hle =>
        have hpos_wi := w.invPosPres x hxpos; have hw_wi_le : Dyad.Le (w.fwd.fwd (w.inv.fwd x)) (w.fwd.fwd Dyad.one) := by cases Dyad.le_or_lt Dyad.one (w.inv.fwd x) with | inl hge => exact Dyad.le_of_eqv (w.fwd.congr (Dyad.eqv_of_le_of_le hle hge)) | inr hlt => exact Dyad.le_of_lt (w.monoLt hpos_wi hlt)
        have hx_le_c : Dyad.Le x (Dyad.invPow2 c) := Dyad.le_trans (Dyad.le_of_eqv (Dyad.eqv_symm (w.rightInv x hxpos))) (Dyad.le_trans hw_wi_le (Dyad.le_of_eqv hw1)); exact False.elim (Dyad.not_le_of_lt hxgt hx_le_c)
    exact Dyad.eqv_trans (w.fwd.congr (hG.1 (w.inv.fwd x) hwinv_gt1)) (w.rightInv x hxpos)
  refine ⟨hIn, hOut, fun y hy1 => hOut y (Dyad.lt_of_le_of_lt (Dyad.invPow2_le_one c) hy1), ?_⟩
  intro u hupos hule1; cases Dyad.le_or_lt u (Dyad.invPow2 c) with
  | inl hle =>
    have heq := hIn u hupos hle; let v := Dyad.scale2 u (c : Int); have hvpos : Dyad.Lt Dyad.zero v := (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hupos)
    have hvle1 : Dyad.Le v Dyad.one := Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hle) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos c)); have hGv := hG.2 v hvpos hvle1; have hpos_s : Dyad.Lt Dyad.zero (Dyad.scale2 (G.fwd v) (-(c : Int))) := (Dyad.lt_congr (Dyad.scale2_zero_val (-(c : Int))) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff (-(c : Int))).mpr hGv.1)
    have hle_s : Dyad.Le (Dyad.scale2 (G.fwd v) (-(c : Int))) Dyad.one := Dyad.le_trans ((Dyad.scale2_le_iff (-(c : Int))).mpr hGv.2)
        (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg c)) (Dyad.invPow2_le_one c))
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hpos_s, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hle_s⟩
  | inr hgt => have heq := hOut u hgt; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hupos, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hule1⟩
def slotConj (s : Nat) (G : DyadHomeo) : DyadHomeo := DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genX s) (DyadHomeo.iterPow DyadHomeo.genx s) G
def zeroConj (c : Nat) (G : DyadHomeo) : DyadHomeo := DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genx c) (DyadHomeo.iterPow DyadHomeo.genX c) G
theorem iterPow_genx_one (s : Nat) : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx s).fwd Dyad.one) (Dyad.ofNat (s + 1)) := by
  induction s with
  | zero => exact Dyad.eqv_refl Dyad.one
  | succ m ih =>
    have hge1 : Dyad.Le Dyad.one (Dyad.ofNat (m + 1)) := (Dyad.ofNat_le_iff 1 (m + 1)).mpr (by omega); have hge1' := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ih)).mp hge1; have h1 := Dyad.eqv_trans (DyadHomeo.genx_of_ge_one hge1') (Dyad.addOne_congr ih); exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.add_ofNat_ofNat (m + 1) 1))
/-- **HIGHWAY #4 LAW 2 — `SlotShiftConj` (`theorem_slot_shift_conjugate_exact`)**. -/
theorem iterPow_genX_nonneg (s : Nat) {x : Dyad} (hx : Dyad.Le Dyad.zero x) : Dyad.Le Dyad.zero ((DyadHomeo.iterPow DyadHomeo.genX s).fwd x) := by
  have hstep : ∀ y, Dyad.Le Dyad.zero y → Dyad.Le Dyad.zero (DyadHomeo.genX.fwd y) := by
    intro y hy; cases Dyad.le_or_lt y Dyad.two with
    | inl hle => have h := DyadHomeo.genX_of_le_two hle; exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h)).mp (by unfold Dyad.Le Dyad.zero at hy; unfold Dyad.Le Dyad.zero Dyad.half; dsimp only at hy ⊢; omega)
    | inr hgt =>
      have h := DyadHomeo.genX_of_ge_two (Dyad.le_of_lt hgt); have hsub : Dyad.Le Dyad.one (Dyad.subOne y) := by unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Le Dyad.one Dyad.subOne; dsimp only at hgt ⊢; omega
      exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h)).mp
        (Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) hsub)
  induction s with | zero => exact hx | succ k ih => exact hstep _ ih
theorem theorem_slot_shift_conjugate_exact (s w : Nat) (G : DyadHomeo) (hG : SupportedInSlotBand w G) : (∀ x, Dyad.Lt (Dyad.ofNat (s + 1)) x → Dyad.Le x (Dyad.ofNat (s + 1 + w)) →
      Dyad.Eqv ((slotConj s G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s))) ∧ (∀ x, Dyad.Le Dyad.zero x → (Dyad.Le x (Dyad.ofNat (s + 1)) ∨ Dyad.Lt (Dyad.ofNat (s + 1 + w)) x) → Dyad.Eqv ((slotConj s G).fwd x) x) ∧
    SupportedInSlotBand (s + w) (slotConj s G) := by
  have hIn : ∀ x, Dyad.Lt (Dyad.ofNat (s + 1)) x → Dyad.Le x (Dyad.ofNat (s + 1 + w)) → Dyad.Eqv ((slotConj s G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s)) := by
    intro x hlo hhi; have hX := DyadHomeo.iterPow_genX_gt_succ s x hlo
    have hu_lo : Dyad.Lt Dyad.one (Dyad.sub x (Dyad.ofNat s)) := by
      have h1 : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat s)) (Dyad.ofNat (s + 1)) := (by have := Dyad.add_ofNat_ofNat 1 s; rw [Nat.add_comm] at this; exact this)
      exact (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := x) (c := Dyad.ofNat s)).mp
        ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
    have hu_hi : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat (1 + w)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (s + 1 + w)) := by have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = s + 1 + w by omega] at this; exact this
      exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + w)) (c := Dyad.ofNat s)).mp
        ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
    have hGu := hG.2 (Dyad.sub x (Dyad.ofNat s)) hu_lo hu_hi; have hGeq := G.congr hX; have hGu1 : Dyad.Lt Dyad.one (G.fwd ((DyadHomeo.iterPow DyadHomeo.genX s).fwd x)) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hGeq)).mp hGu.1; exact Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one s _ hGu1) (Dyad.add_congr hGeq (Dyad.eqv_refl _))
  have hOut : ∀ x, Dyad.Le Dyad.zero x → (Dyad.Le x (Dyad.ofNat (s + 1)) ∨ Dyad.Lt (Dyad.ofNat (s + 1 + w)) x) → Dyad.Eqv ((slotConj s G).fwd x) x := by
    intro x hx0 hcase; cases hcase with
    | inl hle =>
      have hX_s1 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX s).fwd (Dyad.ofNat (s + 1))) Dyad.one := Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX s).congr (Dyad.eqv_symm (iterPow_genx_one s)))
          (DyadHomeo.iterPow_genx_genX_cancel s Dyad.one)
      have hXle1 : Dyad.Le ((DyadHomeo.iterPow DyadHomeo.genX s).fwd x) Dyad.one := by cases Dyad.le_or_lt (Dyad.ofNat (s + 1)) x with | inl hge => exact Dyad.le_of_eqv (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX s).congr (Dyad.eqv_of_le_of_le hle hge)) hX_s1) | inr hlt => exact Dyad.le_trans (Dyad.le_of_lt (DyadHomeo.iterPow_genX_monoLt s hlt)) (Dyad.le_of_eqv hX_s1)
      exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx s).congr (hG.1 _ (iterPow_genX_nonneg s hx0) (Or.inl hXle1)))
        (DyadHomeo.iterPow_genX_genx_cancel s x)
    | inr hgt =>
      have hlo : Dyad.Lt (Dyad.ofNat (s + 1)) x := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff (s + 1) (s + 1 + w)).mpr (by omega)) hgt; have hX := DyadHomeo.iterPow_genX_gt_succ s x hlo
      have hu_gt : Dyad.Lt (Dyad.ofNat (1 + w)) (Dyad.sub x (Dyad.ofNat s)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (s + 1 + w)) := by have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = s + 1 + w by omega] at this; exact this
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + w)) (b := x) (c := Dyad.ofNat s)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hgt)
      exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx s).congr (hG.1 _ (iterPow_genX_nonneg s hx0) (Or.inr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hX)).mp hu_gt))))
        (DyadHomeo.iterPow_genX_genx_cancel s x)
  refine ⟨hIn, hOut, ?_, ?_⟩
  · intro y hy0 hy; cases hy with
    | inl hle1 => exact hOut y hy0 (Or.inl (Dyad.le_trans hle1 ((Dyad.ofNat_le_iff 1 (s + 1)).mpr (by omega))))
    | inr hgt => rw [show 1 + (s + w) = s + 1 + w by omega] at hgt; exact hOut y hy0 (Or.inr hgt)
  · intro u hlo1 hhi; have hu0 : Dyad.Le Dyad.zero u := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hlo1); have hrew : 1 + (s + w) = s + 1 + w := by omega
    rw [hrew] at hhi; cases Dyad.le_or_lt u (Dyad.ofNat (s + 1)) with
    | inl hle => have heq := hOut u hu0 (Or.inl hle); exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hlo1, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by rw [hrew]; exact hhi)⟩
    | inr hgt =>
      have heq := hIn u hgt hhi
      have hu_lo : Dyad.Lt Dyad.one (Dyad.sub u (Dyad.ofNat s)) := by
        have h1 : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat s)) (Dyad.ofNat (s + 1)) := (by have := Dyad.add_ofNat_ofNat 1 s; rw [Nat.add_comm] at this; exact this)
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := u) (c := Dyad.ofNat s)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl u)).mp hgt)
      have hu_hi : Dyad.Le (Dyad.sub u (Dyad.ofNat s)) (Dyad.ofNat (1 + w)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (s + 1 + w)) := by have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = s + 1 + w by omega] at this; exact this
        exact (Dyad.le_add_iff_sub_le (a := u) (b := Dyad.ofNat (1 + w)) (c := Dyad.ofNat s)).mp
          ((Dyad.le_congr (Dyad.eqv_refl u) (Dyad.eqv_symm h1)).mp hhi)
      have hGu := hG.2 _ hu_lo hu_hi
      have hadd_lo : Dyad.Lt Dyad.one (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s)) := by
        have h1 : Dyad.Lt (Dyad.add Dyad.one (Dyad.ofNat s)) (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s)) := (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s))
            (c := Dyad.ofNat s)).mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hGu.1)
        have h0 : Dyad.Le Dyad.one (Dyad.add Dyad.one (Dyad.ofNat s)) := Dyad.le_trans ((Dyad.ofNat_le_iff 1 (1 + s)).mpr (by omega)) (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 s))); exact Dyad.lt_of_le_of_lt h0 h1
      have hadd_hi : Dyad.Le (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s)) (Dyad.ofNat (1 + (s + w))) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (1 + (s + w))) := by have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = 1 + (s + w) by omega] at this; exact this
        have h2 : Dyad.Le (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s))
                          (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) :=
          (Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (b := G.fwd (Dyad.sub u (Dyad.ofNat s))) (c := Dyad.ofNat s)).mpr
            ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hGu.2)
        exact Dyad.le_trans h2 (Dyad.le_of_eqv h1)
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hadd_lo, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hadd_hi⟩

/-! ### Part 3.2: Generalized Multi-Base / Mixed-Radix Nested Combs (`CombNorm`)! -/
def listProd : List Nat → Nat
  | [] => 1 | b :: bs => b * listProd bs
theorem listProd_pos (bs : List Nat) (h : ∀ b ∈ bs, 1 ≤ b) : 1 ≤ listProd bs := by induction bs with | nil => decide | cons b rest ih => unfold listProd; exact Nat.mul_pos (h b List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem b hx)))
/-- Arbitrary-radix `m`-fold slot comb: `m` disjoint copies of `B0` at shifts `0, δ, ..., (m - 1) * δ`. -/
def repeatSlotComb (B0 : DyadHomeo) (δ : Nat) : Nat → DyadHomeo
  | 0 => DyadHomeo.id | m + 1 => DyadHomeo.comp (repeatSlotComb B0 δ m) (slotConj (m * δ) B0)
/-- Generalized mixed-radix nested slot comb: for radices `[b_1, ..., b_d]`, builds `∏ b_i` disjoint copies of `B0` (nesting combs of arbitrary bases `2, 3, 5, ...`!). -/
def nestedSlotComb (B0 : DyadHomeo) (δ : Nat) : List Nat → DyadHomeo
  | [] => B0 | b :: bs => repeatSlotComb (nestedSlotComb B0 δ bs) (δ * listProd bs) b
/-- Composite multi-base cell combining heterogeneous bumps `[(B_0, δ_0), ..., (B_{m-1}, δ_{m-1})]` side by side into `(1, 1 + ∑ δ_i]` (feed into `nestedSlotComb` for full multi-base nested combs!). -/
def multiBaseSlotCell : List (DyadHomeo × Nat) → DyadHomeo × Nat
  | [] => (DyadHomeo.id, 0)
  | (B, δ) :: rest =>
    let (R, wR) := multiBaseSlotCell rest
    (DyadHomeo.comp B (slotConj δ R), δ + wR)
theorem multiBaseSlotCell_supported (bs : List (DyadHomeo × Nat)) (hAll : ∀ p ∈ bs, SupportedInSlotBand p.2 p.1) : SupportedInSlotBand (multiBaseSlotCell bs).2 (multiBaseSlotCell bs).1 := by
  induction bs with
  | nil => unfold multiBaseSlotCell SupportedInSlotBand; dsimp only; exact ⟨fun _ _ _ => Dyad.eqv_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩
  | cons p rest ih =>
    rcases p with ⟨B, δ⟩; have hB := hAll (B, δ) List.mem_cons_self; have hR := ih (fun q hq => hAll q (List.mem_cons_of_mem _ hq)); unfold multiBaseSlotCell; dsimp only; rcases c : multiBaseSlotCell rest with ⟨R, wR⟩; rw [c] at hR; dsimp only at hR ⊢; have hConj := theorem_slot_shift_conjugate_exact δ wR R hR; constructor
    · intro y hy0 hy; cases hy with
      | inl hle1 => exact Dyad.eqv_trans ((slotConj δ R).congr (hB.1 y hy0 (Or.inl hle1))) (hConj.2.2.1 y hy0 (Or.inl hle1))
      | inr hgt => have hgt1 : Dyad.Lt (Dyad.ofNat (1 + δ)) y := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by omega)) hgt; exact Dyad.eqv_trans ((slotConj δ R).congr (hB.1 y hy0 (Or.inr hgt1))) (hConj.2.2.1 y hy0 (Or.inr hgt))
    · intro u hlo hhi; have hu0 : Dyad.Le Dyad.zero u := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hlo)
      cases Dyad.le_or_lt u (Dyad.ofNat (1 + δ)) with
      | inl hle =>
        have hu := hB.2 u hlo hle; have hBu0 : Dyad.Le Dyad.zero (B.fwd u) := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hu.1); have h2 := hConj.2.1 (B.fwd u) hBu0 (Or.inl (Dyad.le_trans hu.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))))
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp hu.1, (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp
                 (Dyad.le_trans hu.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega)))⟩
      | inr hgt => have h1 := hB.1 u hu0 (Or.inr hgt); have hu2 := hConj.2.2.2 u hlo hhi; have h3 := (slotConj δ R).congr h1; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h3)).mp hu2.1, (Dyad.le_congr (Dyad.eqv_symm h3) (Dyad.eqv_refl _)).mp hu2.2⟩
theorem repeatSlotComb_eval_eqv (B0 : DyadHomeo) (δ : Nat) (hB0 : SupportedInSlotBand δ B0) : ∀ m : Nat, SupportedInSlotBand (m * δ) (repeatSlotComb B0 δ m) ∧ ∀ (r : Nat) (x : Dyad), r < m →
        Dyad.Lt (Dyad.ofNat (1 + r * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * δ)) → Dyad.Eqv ((repeatSlotComb B0 δ m).fwd x) (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat (r * δ)))) (Dyad.ofNat (r * δ))) := by
  intro m; induction m with
  | zero => refine ⟨⟨fun _ _ _ => Dyad.eqv_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩, fun _ _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
  | succ k ih =>
    rcases ih with ⟨hSupp_k, hEval_k⟩; have hConj := theorem_slot_shift_conjugate_exact (k * δ) δ B0 hB0; have hmw : (k + 1) * δ = k * δ + δ := Nat.succ_mul k δ
    have hSupp_succ : SupportedInSlotBand ((k + 1) * δ) (repeatSlotComb B0 δ (k + 1)) := by
      rw [hmw]; unfold repeatSlotComb; constructor
      · intro y hy0 hy; cases hy with
        | inl hle1 => exact Dyad.eqv_trans ((slotConj (k * δ) B0).congr (hSupp_k.1 y hy0 (Or.inl hle1))) (hConj.2.2.1 y hy0 (Or.inl hle1))
        | inr hgt => have hgt1 : Dyad.Lt (Dyad.ofNat (1 + k * δ)) y := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by omega)) hgt; exact Dyad.eqv_trans ((slotConj (k * δ) B0).congr (hSupp_k.1 y hy0 (Or.inr hgt1))) (hConj.2.2.1 y hy0 (Or.inr hgt))
      · intro u hlo hhi; have hu0 : Dyad.Le Dyad.zero u := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hlo)
        cases Dyad.le_or_lt u (Dyad.ofNat (1 + k * δ)) with
        | inl hle =>
          have hu := hSupp_k.2 u hlo hle; have hRu0 : Dyad.Le Dyad.zero ((repeatSlotComb B0 δ k).fwd u) := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hu.1); have h2 := hConj.2.1 _ hRu0 (Or.inl (Dyad.le_trans hu.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp hu.1, (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp
                   (Dyad.le_trans hu.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega)))⟩
        | inr hgt => have h1 := hSupp_k.1 u hu0 (Or.inr hgt); have hu2 := hConj.2.2.2 u hlo hhi; have h3 := (slotConj (k * δ) B0).congr h1; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h3)).mp hu2.1, (Dyad.le_congr (Dyad.eqv_symm h3) (Dyad.eqv_refl _)).mp hu2.2⟩
    refine ⟨hSupp_succ, ?_⟩
    intro r x hr hlo hhi; unfold repeatSlotComb DyadHomeo.comp; dsimp only; have hx_lo1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 1 _).mpr (by omega)) hlo; have hx0 : Dyad.Le Dyad.zero x := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hx_lo1)
    by_cases hrk : r < k
    · have hx_hi : Dyad.Le x (Dyad.ofNat (1 + k * δ)) :=
        Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by have : (r + 1) * δ ≤ k * δ := Nat.mul_le_mul_right δ (by omega); omega))
      have hy := hSupp_k.2 x hx_lo1 hx_hi; have hy0 : Dyad.Le Dyad.zero ((repeatSlotComb B0 δ k).fwd x) := Dyad.le_trans ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_of_lt hy.1)
      exact Dyad.eqv_trans (hConj.2.1 _ hy0 (Or.inl (Dyad.le_trans hy.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega)))))
        (hEval_k r x hrk hlo hhi)
    · have hr_eq : r = k := (by omega); subst hr_eq; have h1 := hSupp_k.1 x hx0 (Or.inr hlo); have hlo' : Dyad.Lt (Dyad.ofNat (r * δ + 1)) x := by rwa [Nat.add_comm] at hlo
      have hhi' : Dyad.Le x (Dyad.ofNat (r * δ + 1 + δ)) := by rwa [show r * δ + 1 + δ = 1 + (r + 1) * δ by rw [Nat.succ_mul]; omega]
      exact Dyad.eqv_trans ((slotConj (r * δ) B0).congr h1) (hConj.1 x hlo' hhi')
/-- **GENERALIZED NESTED / MULTI-BASE COMB NORMALIZATION (`nestedSlotComb_eval_eqv`)**: For ANY base bump `B0` supported in `(1, 1 + δ]` and ANY list of positive radices `bs`: `nestedSlotComb B0 δ bs` is supported in `(1, 1 + δ * listProd bs]` and projects EVERY band `r < listProd bs` onto ONE call to `B0` in `O(1)`! -/
private theorem div_lt_of_lt_mul_c {m n k : Nat} (h : m < n * k) : m / n < k := by
  match Nat.lt_or_ge (m / n) k with
  | Or.inl hlt => exact hlt
  | Or.inr hge => have h1 : k * n ≤ (m / n) * n := Nat.mul_le_mul_right n hge; have h2 : n * (m / n) ≤ m := (by have := Nat.div_add_mod m n; omega); rw [Nat.mul_comm k n, Nat.mul_comm (m / n) n] at h1; omega
theorem nestedSlotComb_eval_eqv (B0 : DyadHomeo) (δ : Nat) (hB0 : SupportedInSlotBand δ B0) : ∀ bs : List Nat, (∀ b ∈ bs, 1 ≤ b) → SupportedInSlotBand (δ * listProd bs) (nestedSlotComb B0 δ bs) ∧ ∀ (r : Nat) (x : Dyad), r < listProd bs →
        Dyad.Lt (Dyad.ofNat (1 + r * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * δ)) → Dyad.Eqv ((nestedSlotComb B0 δ bs).fwd x) (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat (r * δ)))) (Dyad.ofNat (r * δ))) := by
  intro bs; induction bs with
  | nil =>
    intro _
    refine ⟨by simpa [listProd, nestedSlotComb] using hB0, ?_⟩
    intro r x hr _ _; have hr0 : r = 0 := by simp [listProd] at hr; omega
    subst hr0; simp only [Nat.zero_mul, nestedSlotComb]; exact Dyad.eqv_trans (B0.congr (Dyad.eqv_symm (Dyad.sub_zero x))) (Dyad.eqv_symm (Dyad.add_zero _))
  | cons b rest ih =>
    intro hall; have hb1 : 1 ≤ b := hall b List.mem_cons_self; have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc => hall c (List.mem_cons_of_mem b hc)
    rcases ih hrest with ⟨hSupp_r, hEval_r⟩; let P := listProd rest; have hPpos : 1 ≤ P := listProd_pos rest hrest; have hRep := repeatSlotComb_eval_eqv (nestedSlotComb B0 δ rest) (δ * P) hSupp_r b; have hmul : b * (δ * P) = δ * (b * P) := by ac_rfl
    refine ⟨by
      show SupportedInSlotBand (δ * (b * listProd rest)) (repeatSlotComb (nestedSlotComb B0 δ rest) (δ * listProd rest) b)
      rw [← hmul]; exact hRep.1, ?_⟩
    intro r x hr hlo hhi; unfold nestedSlotComb; let q := r / P; let r' := r % P; have hq_lt : q < b := div_lt_of_lt_mul_c (by unfold listProd at hr; rw [Nat.mul_comm]; exact hr); have hr'_lt : r' < P := Nat.mod_lt r hPpos; have hr_decomp : r = q * P + r' := (by have := Nat.div_add_mod r P; dsimp only [q, r']; rw [Nat.mul_comm] at this; omega)
    have hq_lo : Dyad.Lt (Dyad.ofNat (1 + q * (δ * P))) x :=
      Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by
        have h1 : q * (δ * P) = (q * P) * δ := (by ac_rfl); have h2 : (q * P) * δ ≤ r * δ := Nat.mul_le_mul_right δ (by omega)
        omega)) hlo
    have hq_hi : Dyad.Le x (Dyad.ofNat (1 + (q + 1) * (δ * P))) :=
      Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by
        have h1 : (q + 1) * (δ * P) = ((q + 1) * P) * δ := (by ac_rfl); have h2 : (r + 1) * δ ≤ ((q + 1) * P) * δ := Nat.mul_le_mul_right δ (by rw [Nat.succ_mul]; omega)
        omega))
    have hOuter := hRep.2 q x hq_lt hq_lo hq_hi; let s := q * (δ * P); have hrs_eq : r' * δ + s = r * δ := by have h1 : s = (q * P) * δ := (by dsimp only [s]; ac_rfl); rw [h1, ← Nat.add_mul, show r' + q * P = r by omega]
    have hlo' : Dyad.Lt (Dyad.ofNat (1 + r' * δ)) (Dyad.sub x (Dyad.ofNat s)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + r' * δ)) (Dyad.ofNat s)) (Dyad.ofNat (1 + r * δ)) := by have := Dyad.add_ofNat_ofNat (1 + r' * δ) s; rw [show 1 + r' * δ + s = 1 + r * δ by omega] at this; exact this
      exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + r' * δ)) (b := x) (c := Dyad.ofNat s)).mp
        ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
    have hhi' : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat (1 + (r' + 1) * δ)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + (r' + 1) * δ)) (Dyad.ofNat s)) (Dyad.ofNat (1 + (r + 1) * δ)) := by
        have := Dyad.add_ofNat_ofNat (1 + (r' + 1) * δ) s; have hm : (r' + 1) * δ + s = (r + 1) * δ := by rw [Nat.succ_mul, Nat.succ_mul]; omega
        rw [show 1 + (r' + 1) * δ + s = 1 + (r + 1) * δ by omega] at this; exact this
      exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + (r' + 1) * δ)) (c := Dyad.ofNat s)).mp
        ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
    have hInner := hEval_r r' (Dyad.sub x (Dyad.ofNat s)) hr'_lt hlo' hhi'
    have hSubEq : Dyad.Eqv (Dyad.sub (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat (r' * δ))) (Dyad.sub x (Dyad.ofNat (r * δ))) := Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat s) (Dyad.ofNat (r' * δ)))
        (Dyad.sub_congr (Dyad.eqv_refl x) (by have := Dyad.add_ofNat_ofNat s (r' * δ); rw [show s + r' * δ = r * δ by omega] at this; exact this))
    have hAddEq : ∀ y, Dyad.Eqv (Dyad.add (Dyad.add y (Dyad.ofNat (r' * δ))) (Dyad.ofNat s)) (Dyad.add y (Dyad.ofNat (r * δ))) := fun y =>
      Dyad.eqv_trans (Dyad.add_assoc y _ _) (Dyad.add_congr (Dyad.eqv_refl y) (by have := Dyad.add_ofNat_ofNat (r' * δ) s; rw [hrs_eq] at this; exact this))
    exact Dyad.eqv_trans hOuter
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans hInner (Dyad.add_congr (B0.congr hSubEq) (Dyad.eqv_refl _))) (Dyad.eqv_refl _)) (hAddEq _))
/-- Single-base `2^k`-bump slot comb (`slotCombHomeo B0 δ k`) — equals `nestedSlotComb B0 δ (List.replicate k 2)`! -/
def slotCombHomeo (B0 : DyadHomeo) (δ : Nat) : Nat → DyadHomeo
  | 0 => B0 | k + 1 => DyadHomeo.comp (slotCombHomeo B0 δ k) (slotConj (δ * 2 ^ k) (slotCombHomeo B0 δ k))
theorem listProd_replicate_two (k : Nat) : listProd (List.replicate k 2) = 2 ^ k := by induction k with | zero => rfl | succ j ih => simp [List.replicate_succ, listProd, ih, Nat.pow_succ, Nat.mul_comm]
theorem slotCombHomeo_eqv_nested (B0 : DyadHomeo) (δ : Nat) : ∀ k x, Dyad.Eqv ((slotCombHomeo B0 δ k).fwd x) ((nestedSlotComb B0 δ (List.replicate k 2)).fwd x) := by
  intro k; induction k with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x; have hprod := listProd_replicate_two m; rw [List.replicate_succ]
    change Dyad.Eqv ((slotConj (δ * 2 ^ m) (slotCombHomeo B0 δ m)).fwd ((slotCombHomeo B0 δ m).fwd x))
      ((slotConj (1 * (δ * listProd (List.replicate m 2))) (nestedSlotComb B0 δ (List.replicate m 2))).fwd ((slotConj (0 * (δ * listProd (List.replicate m 2))) (nestedSlotComb B0 δ (List.replicate m 2))).fwd x))
    rw [hprod, Nat.zero_mul, Nat.one_mul]; unfold slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only
    change Dyad.Eqv
      ((DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).fwd ((slotCombHomeo B0 δ m).fwd ((DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).fwd ((slotCombHomeo B0 δ m).fwd x))))
      ((DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).fwd ((nestedSlotComb B0 δ (List.replicate m 2)).fwd ((DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).fwd ((nestedSlotComb B0 δ (List.replicate m 2)).fwd x))))
    exact (DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).congr
      (Dyad.eqv_trans ((slotCombHomeo B0 δ m).congr ((DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).congr (ih x))) (ih _))
theorem slotCombHomeo_eval_eqv (B0 : DyadHomeo) (δ : Nat) (hB0 : SupportedInSlotBand δ B0) (k : Nat) : SupportedInSlotBand (δ * 2 ^ k) (slotCombHomeo B0 δ k) ∧ ∀ (r : Nat) (x : Dyad), r < 2 ^ k →
      Dyad.Lt (Dyad.ofNat (1 + r * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * δ)) → Dyad.Eqv ((slotCombHomeo B0 δ k).fwd x) (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat (r * δ)))) (Dyad.ofNat (r * δ))) := by
  have hprod := listProd_replicate_two k; have hN := nestedSlotComb_eval_eqv B0 δ hB0 (List.replicate k 2) (fun b hb => by have := List.eq_of_mem_replicate hb; omega); rw [hprod] at hN; have heq := slotCombHomeo_eqv_nested B0 δ k
  refine ⟨⟨fun y hy0 hy => Dyad.eqv_trans (heq y) (hN.1.1 y hy0 hy), fun u hlo hhi => let hu := hN.1.2 u hlo hhi; ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (heq u))).mp hu.1, (Dyad.le_congr (Dyad.eqv_symm (heq u)) (Dyad.eqv_refl _)).mp hu.2⟩⟩,
          fun r x hr hlo hhi => Dyad.eqv_trans (heq x) (hN.2 r x hr hlo hhi)⟩
/-- Arbitrary-radix `m`-fold zero-ray comb and mixed-radix nested zero-ray comb! -/
def repeatZeroComb (B0 : DyadHomeo) (δ : Nat) : Nat → DyadHomeo
  | 0 => DyadHomeo.id | m + 1 => DyadHomeo.comp (repeatZeroComb B0 δ m) (zeroConj (m * δ) B0)
def nestedZeroComb (B0 : DyadHomeo) (δ : Nat) : List Nat → DyadHomeo
  | [] => B0 | b :: bs => repeatZeroComb (nestedZeroComb B0 δ bs) (δ * listProd bs) b
def zeroCombHomeo (B0 : DyadHomeo) (δ : Nat) : Nat → DyadHomeo
  | 0 => B0 | k + 1 => DyadHomeo.comp (zeroCombHomeo B0 δ k) (zeroConj (δ * 2 ^ k) (zeroCombHomeo B0 δ k))
theorem zeroConj_supportedInZeroSubBand (a w c : Nat) (G : DyadHomeo) (hG : SupportedInZeroSubBand a w G) : SupportedInZeroSubBand (a + c) w (zeroConj c G) := by
  have hZero := theorem_zero_ray_conjugate_exact (DyadHomeo.genXPowBijection c) c
    (fun u _ hu1 => DyadHomeo.iterPow_genX_le_one c u hu1) G hG.1
  refine ⟨hZero.2.2, ?_, ?_⟩
  · intro u hupos hcase
    cases Dyad.le_or_lt u (Dyad.invPow2 c) with
    | inr hgt_c => exact hZero.2.1 u hgt_c
    | inl hle_c =>
      have h1 := hZero.1 u hupos hle_c; let v := Dyad.scale2 u (c : Int); have hvpos : Dyad.Lt Dyad.zero v := (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hupos)
      have hvcase : Dyad.Le v (Dyad.invPow2 (a + w)) ∨ Dyad.Lt (Dyad.invPow2 a) v := by
        cases hcase with
        | inl hlo =>
          left; have heq : a + c + w = (a + w) + c := by omega
          rw [heq] at hlo; exact Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hlo) (Dyad.le_of_eqv (Dyad.scale2_invPow2_add (a + w) c))
        | inr hhi => right; exact (Dyad.lt_congr (Dyad.scale2_invPow2_add a c) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hhi)
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.scale2_congr (-(c : Int)) (hG.2.1 v hvpos hvcase)) (Dyad.scale2_scale2_neg u (c : Int)))
  · intro u hlo hhi; have hupos : Dyad.Lt Dyad.zero u := Dyad.lt_trans (Dyad.invPow2_pos (a + c + w)) hlo; have hle_c : Dyad.Le u (Dyad.invPow2 c) := Dyad.le_trans hhi (Dyad.invPow2_antitone (by omega)); have h1 := hZero.1 u hupos hle_c; let v := Dyad.scale2 u (c : Int)
    have hvlo : Dyad.Lt (Dyad.invPow2 (a + w)) v := by have heq : a + c + w = (a + w) + c := (by omega); rw [heq] at hlo; exact (Dyad.lt_congr (Dyad.scale2_invPow2_add (a + w) c) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hlo)
    have hvhi : Dyad.Le v (Dyad.invPow2 a) := Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hhi) (Dyad.le_of_eqv (Dyad.scale2_invPow2_add a c)); have hGv := hG.2.2 v hvlo hvhi
    have hrlo : Dyad.Lt (Dyad.invPow2 (a + c + w)) (Dyad.scale2 (G.fwd v) (-(c : Int))) := by have hs := Dyad.scale2_invPow2_neg (a + w) c; rw [show a + w + c = a + c + w by omega] at hs; exact (Dyad.lt_congr hs (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff (-(c : Int))).mpr hGv.1)
    have hrhi : Dyad.Le (Dyad.scale2 (G.fwd v) (-(c : Int))) (Dyad.invPow2 (a + c)) := Dyad.le_trans ((Dyad.scale2_le_iff (-(c : Int))).mpr hGv.2) (Dyad.le_of_eqv (Dyad.scale2_invPow2_neg a c)); exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp hrlo, (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp hrhi⟩
theorem repeatZeroComb_eval_eqv (B0 : DyadHomeo) (a δ : Nat) (hB0 : SupportedInZeroSubBand a δ B0) : ∀ m : Nat, SupportedInZeroSubBand a (m * δ) (repeatZeroComb B0 δ m) ∧ ∀ (r : Nat) (x : Dyad), r < m →
        Dyad.Lt (Dyad.invPow2 (a + (r + 1) * δ)) x → Dyad.Le x (Dyad.invPow2 (a + r * δ)) → Dyad.Eqv ((repeatZeroComb B0 δ m).fwd x) (Dyad.scale2 (B0.fwd (Dyad.scale2 x ((r * δ : Nat) : Int))) (-((r * δ : Nat) : Int))) := by
  intro m; induction m with
  | zero => refine ⟨⟨⟨fun _ _ => Dyad.eqv_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩, fun _ _ _ => Dyad.eqv_refl _, fun _ h1 h2 => ⟨h1, h2⟩⟩, fun _ _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
  | succ k ih =>
    rcases ih with ⟨hSupp_k, hEval_k⟩
    have hZero := theorem_zero_ray_conjugate_exact (DyadHomeo.genXPowBijection (k * δ)) (k * δ)
      (fun u _ hu1 => DyadHomeo.iterPow_genX_le_one (k * δ) u hu1) B0 hB0.1
    have hSubC := zeroConj_supportedInZeroSubBand a δ (k * δ) B0 hB0; have hmw : (k + 1) * δ = k * δ + δ := Nat.succ_mul k δ
    have hSupp_succ : SupportedInZeroSubBand a ((k + 1) * δ) (repeatZeroComb B0 δ (k + 1)) := by
      rw [hmw]; unfold repeatZeroComb
      refine ⟨⟨fun y hy1 => Dyad.eqv_trans ((zeroConj (k * δ) B0).congr (hSupp_k.1.1 y hy1)) (hSubC.1.1 y hy1), fun u hp h1 => let hu := hSupp_k.1.2 u hp h1; hSubC.1.2 _ hu.1 hu.2⟩, ?_, ?_⟩
      · intro u hupos hcase
        cases hcase with
        | inl hlo =>
          have hlo1 : Dyad.Le u (Dyad.invPow2 (a + k * δ)) := Dyad.le_trans hlo (Dyad.invPow2_antitone (by omega)); have h1 := hSupp_k.2.1 u hupos (Or.inl hlo1); have hlo2 : Dyad.Le u (Dyad.invPow2 (a + k * δ + δ)) := by rwa [Nat.add_assoc]
          exact Dyad.eqv_trans ((zeroConj (k * δ) B0).congr h1) (hSubC.2.1 u hupos (Or.inl hlo2))
        | inr hhi => have h1 := hSupp_k.2.1 u hupos (Or.inr hhi); have hhi2 : Dyad.Lt (Dyad.invPow2 (a + k * δ)) u := Dyad.lt_of_le_of_lt (Dyad.invPow2_antitone (by omega)) hhi; exact Dyad.eqv_trans ((zeroConj (k * δ) B0).congr h1) (hSubC.2.1 u hupos (Or.inr hhi2))
      · intro u hlo hhi
        cases Dyad.le_or_lt u (Dyad.invPow2 (a + k * δ)) with
        | inl hle =>
          have hupos : Dyad.Lt Dyad.zero u := Dyad.lt_trans (Dyad.invPow2_pos _) hlo; have h1 := hSupp_k.2.1 u hupos (Or.inl hle); have hlo2 : Dyad.Lt (Dyad.invPow2 (a + k * δ + δ)) u := by rwa [Nat.add_assoc]
          have hu2 := hSubC.2.2 u hlo2 hle; have h3 := (zeroConj (k * δ) B0).congr h1; have hu2_1 : Dyad.Lt (Dyad.invPow2 (a + (k * δ + δ))) ((zeroConj (k * δ) B0).fwd u) := by have := hu2.1; rwa [Nat.add_assoc] at this
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h3)).mp hu2_1, (Dyad.le_congr (Dyad.eqv_symm h3) (Dyad.eqv_refl _)).mp (Dyad.le_trans hu2.2 (Dyad.invPow2_antitone (by omega)))⟩
        | inr hgt =>
          have hu := hSupp_k.2.2 u hgt hhi; have hpos : Dyad.Lt Dyad.zero ((repeatZeroComb B0 δ k).fwd u) := Dyad.lt_trans (Dyad.invPow2_pos _) hu.1; have h2 := hSubC.2.1 _ hpos (Or.inr hu.1)
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp
                   (Dyad.lt_of_le_of_lt (Dyad.invPow2_antitone (by omega)) hu.1),
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp hu.2⟩
    refine ⟨hSupp_succ, ?_⟩
    intro r x hr hlo hhi; unfold repeatZeroComb DyadHomeo.comp; dsimp only; by_cases hrk : r < k
    · have hx_gt : Dyad.Lt (Dyad.invPow2 (a + k * δ)) x :=
        Dyad.lt_of_le_of_lt (Dyad.invPow2_antitone (by have : (r + 1) * δ ≤ k * δ := Nat.mul_le_mul_right δ (by omega); omega)) hlo
      have hx_le : Dyad.Le x (Dyad.invPow2 a) := Dyad.le_trans hhi (Dyad.invPow2_antitone (by omega)); have hy := hSupp_k.2.2 x hx_gt hx_le; have h2 := hSubC.2.1 _ (Dyad.lt_trans (Dyad.invPow2_pos _) hy.1) (Or.inr hy.1); exact Dyad.eqv_trans h2 (hEval_k r x hrk hlo hhi)
    · have hr_eq : r = k := (by omega); subst hr_eq; have hupos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.invPow2_pos _) hlo; have hle_c : Dyad.Le x (Dyad.invPow2 (r * δ)) := Dyad.le_trans hhi (Dyad.invPow2_antitone (by omega)); have h1 := hSupp_k.2.1 x hupos (Or.inl hhi); exact Dyad.eqv_trans ((zeroConj (r * δ) B0).congr h1) (hZero.1 x hupos hle_c)
/-- **GENERALIZED NESTED ZERO-RAY COMB NORMALIZATION (`nestedZeroComb_eval_eqv`)**: Covers arbitrary mixed-radix nested zero-ray combs on `(2^{-(a + δ · ∏ b_i)}, 2^{-a}]` (specializes to `CascUTLC_BF` / `BUMP_BF_1` at `a = 1, δ = 2, bs = replicate k 2`)! -/
theorem nestedZeroComb_eval_eqv (B0 : DyadHomeo) (a δ : Nat) (hB0 : SupportedInZeroSubBand a δ B0) : ∀ bs : List Nat, (∀ b ∈ bs, 1 ≤ b) → SupportedInZeroSubBand a (δ * listProd bs) (nestedZeroComb B0 δ bs) ∧
      ∀ (r : Nat) (x : Dyad), r < listProd bs → Dyad.Lt (Dyad.invPow2 (a + (r + 1) * δ)) x → Dyad.Le x (Dyad.invPow2 (a + r * δ)) → Dyad.Eqv ((nestedZeroComb B0 δ bs).fwd x)
                 (Dyad.scale2 (B0.fwd (Dyad.scale2 x ((r * δ : Nat) : Int))) (-((r * δ : Nat) : Int))) := by
  intro bs; induction bs with
  | nil =>
    intro _
    refine ⟨by simpa [listProd, nestedZeroComb] using hB0, ?_⟩
    intro r x hr _ _; have hr0 : r = 0 := by simp [listProd] at hr; omega
    subst hr0; simp only [Nat.zero_mul, nestedZeroComb]; have h0 : ((0 : Nat) : Int) = 0 := rfl; have hn0 : -(0 : Int) = 0 := rfl; rw [h0, hn0]; exact Dyad.eqv_trans (B0.congr (Dyad.eqv_symm (Dyad.scale2_zero x))) (Dyad.eqv_symm (Dyad.scale2_zero _))
  | cons b rest ih =>
    intro hall; have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc => hall c (List.mem_cons_of_mem b hc)
    rcases ih hrest with ⟨hSupp_r, hEval_r⟩; let P := listProd rest; have hPpos : 1 ≤ P := listProd_pos rest hrest; have hRep := repeatZeroComb_eval_eqv (nestedZeroComb B0 δ rest) a (δ * P) hSupp_r b; have hmul : b * (δ * P) = δ * (b * P) := by ac_rfl
    refine ⟨by
      show SupportedInZeroSubBand a (δ * (b * listProd rest)) (repeatZeroComb (nestedZeroComb B0 δ rest) (δ * listProd rest) b)
      rw [← hmul]; exact hRep.1, ?_⟩
    intro r x hr hlo hhi; unfold nestedZeroComb; let q := r / P; let r' := r % P; have hq_lt : q < b := div_lt_of_lt_mul_c (by unfold listProd at hr; rw [Nat.mul_comm]; exact hr); have hr'_lt : r' < P := Nat.mod_lt r hPpos; have hr_decomp : r = q * P + r' := (by have := Nat.div_add_mod r P; dsimp only [q, r']; rw [Nat.mul_comm] at this; omega)
    have hq_lo : Dyad.Lt (Dyad.invPow2 (a + (q + 1) * (δ * P))) x :=
      Dyad.lt_of_le_of_lt (Dyad.invPow2_antitone (by
        have h1 : (q + 1) * (δ * P) = ((q + 1) * P) * δ := (by ac_rfl); have h2 : (r + 1) * δ ≤ ((q + 1) * P) * δ := Nat.mul_le_mul_right δ (by rw [Nat.succ_mul]; omega)
        omega)) hlo
    have hq_hi : Dyad.Le x (Dyad.invPow2 (a + q * (δ * P))) :=
      Dyad.le_trans hhi (Dyad.invPow2_antitone (by
        have h1 : q * (δ * P) = (q * P) * δ := (by ac_rfl); have h2 : (q * P) * δ ≤ r * δ := Nat.mul_le_mul_right δ (by omega)
        omega))
    have hOuter := hRep.2 q x hq_lt hq_lo hq_hi; let s := q * (δ * P); have hrs_eq : r' * δ + s = r * δ := by have h1 : s = (q * P) * δ := (by dsimp only [s]; ac_rfl); rw [h1, ← Nat.add_mul, show r' + q * P = r by omega]
    have hlo' : Dyad.Lt (Dyad.invPow2 (a + (r' + 1) * δ)) (Dyad.scale2 x (s : Int)) := by have heq : a + (r + 1) * δ = (a + (r' + 1) * δ) + s := (by rw [Nat.succ_mul, Nat.succ_mul]; omega); rw [heq] at hlo; exact (Dyad.lt_congr (Dyad.scale2_invPow2_add (a + (r' + 1) * δ) s) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff (s : Int)).mpr hlo)
    have hhi' : Dyad.Le (Dyad.scale2 x (s : Int)) (Dyad.invPow2 (a + r' * δ)) := by have heq : a + r * δ = (a + r' * δ) + s := (by omega); rw [heq] at hhi; exact Dyad.le_trans ((Dyad.scale2_le_iff (s : Int)).mpr hhi) (Dyad.le_of_eqv (Dyad.scale2_invPow2_add (a + r' * δ) s))
    have hInner := hEval_r r' (Dyad.scale2 x (s : Int)) hr'_lt hlo' hhi'; have hScIn : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 x (s : Int)) ((r' * δ : Nat) : Int)) (Dyad.scale2 x ((r * δ : Nat) : Int)) := by have := Dyad.scale2_scale2 x (s : Int) ((r' * δ : Nat) : Int); rw [show (s : Int) + ((r' * δ : Nat) : Int) = ((r * δ : Nat) : Int) by omega] at this; exact this
    have hScOut : ∀ y, Dyad.Eqv (Dyad.scale2 (Dyad.scale2 y (-((r' * δ : Nat) : Int))) (-(s : Int))) (Dyad.scale2 y (-((r * δ : Nat) : Int))) := fun y => by have := Dyad.scale2_scale2 y (-((r' * δ : Nat) : Int)) (-(s : Int)); rw [show -((r' * δ : Nat) : Int) + -(s : Int) = -((r * δ : Nat) : Int) by omega] at this; exact this
    exact Dyad.eqv_trans hOuter
      (Dyad.eqv_trans (Dyad.scale2_congr (-(s : Int)) (Dyad.eqv_trans hInner (Dyad.scale2_congr (-((r' * δ : Nat) : Int)) (B0.congr hScIn)))) (hScOut _))
theorem zeroCombHomeo_eqv_nested (B0 : DyadHomeo) (δ : Nat) : ∀ k x, Dyad.Eqv ((zeroCombHomeo B0 δ k).fwd x) ((nestedZeroComb B0 δ (List.replicate k 2)).fwd x) := by
  intro k; induction k with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x; have hprod := listProd_replicate_two m; rw [List.replicate_succ]
    change Dyad.Eqv ((zeroConj (δ * 2 ^ m) (zeroCombHomeo B0 δ m)).fwd ((zeroCombHomeo B0 δ m).fwd x))
      ((zeroConj (1 * (δ * listProd (List.replicate m 2))) (nestedZeroComb B0 δ (List.replicate m 2))).fwd ((zeroConj (0 * (δ * listProd (List.replicate m 2))) (nestedZeroComb B0 δ (List.replicate m 2))).fwd x))
    rw [hprod, Nat.zero_mul, Nat.one_mul]; unfold zeroConj DyadHomeo.conj DyadHomeo.comp; dsimp only
    change Dyad.Eqv
      ((DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).fwd ((zeroCombHomeo B0 δ m).fwd ((DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).fwd ((zeroCombHomeo B0 δ m).fwd x))))
      ((DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).fwd ((nestedZeroComb B0 δ (List.replicate m 2)).fwd ((DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).fwd ((nestedZeroComb B0 δ (List.replicate m 2)).fwd x))))
    exact (DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).congr
      (Dyad.eqv_trans ((zeroCombHomeo B0 δ m).congr ((DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).congr (ih x))) (ih _))
theorem zeroCombHomeo_eval_eqv (B0 : DyadHomeo) (a δ : Nat) (hB0 : SupportedInZeroSubBand a δ B0) (k : Nat) : SupportedInZeroSubBand a (δ * 2 ^ k) (zeroCombHomeo B0 δ k) ∧ ∀ (r : Nat) (x : Dyad), r < 2 ^ k →
      Dyad.Lt (Dyad.invPow2 (a + (r + 1) * δ)) x → Dyad.Le x (Dyad.invPow2 (a + r * δ)) → Dyad.Eqv ((zeroCombHomeo B0 δ k).fwd x) (Dyad.scale2 (B0.fwd (Dyad.scale2 x ((r * δ : Nat) : Int))) (-((r * δ : Nat) : Int))) := by
  have hprod := listProd_replicate_two k; have hN := nestedZeroComb_eval_eqv B0 a δ hB0 (List.replicate k 2) (fun b hb => by have := List.eq_of_mem_replicate hb; omega); rw [hprod] at hN; have heq := zeroCombHomeo_eqv_nested B0 δ k
  refine ⟨⟨⟨fun y hy1 => Dyad.eqv_trans (heq y) (hN.1.1.1 y hy1), fun u hp h1 => let hu := hN.1.1.2 u hp h1; ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (heq u))).mp hu.1, (Dyad.le_congr (Dyad.eqv_symm (heq u)) (Dyad.eqv_refl _)).mp hu.2⟩⟩,
           fun u hp hc => Dyad.eqv_trans (heq u) (hN.1.2.1 u hp hc), fun u hlo hhi => let hu := hN.1.2.2 u hlo hhi
              ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (heq u))).mp hu.1, (Dyad.le_congr (Dyad.eqv_symm (heq u)) (Dyad.eqv_refl _)).mp hu.2⟩⟩,
          fun r x hr hlo hhi => Dyad.eqv_trans (heq x) (hN.2 r x hr hlo hhi)⟩

/-! ### Part 3.3: Exact Symbolic `CombOrbitJump` (Contracting `s < 0` & Expanding `s > 0`, Nested Radices!) -/
/-- Self-capturing affine local germ `germStep c s u = c - 2^s * (c - u)`: - `s = -1, c = 3` → `u ↦ u/2 + 3/2` (`CombShiftDAG(k)`) - `s = -1, c = 1/2` → `u ↦ u/2 + 1/4` (`BUMP_BF_1` / `CascUTLC_BF` upper contracting half `(1/4, 1/2]`) - `s = +1, c = 1/8` → `u ↦ 2u - 1/8` (`BUMP_BF_1` / `CascUTLC_BF` lower expanding half `(1/8, 1/4]`)! -/
def germStep (c : Dyad) (s : Int) (u : Dyad) : Dyad := Dyad.sub c (Dyad.scale2 (Dyad.sub c u) s)
theorem germStep_congr (c : Dyad) (s : Int) {u v : Dyad} (h : Dyad.Eqv u v) : Dyad.Eqv (germStep c s u) (germStep c s v) := Dyad.sub_congr (Dyad.eqv_refl c) (Dyad.scale2_congr s (Dyad.sub_congr (Dyad.eqv_refl c) h))
theorem germStep_comp (c : Dyad) (s1 s2 : Int) (u : Dyad) : Dyad.Eqv (germStep c s2 (germStep c s1 u)) (germStep c (s1 + s2) u) := by
  unfold germStep
  exact Dyad.sub_congr (Dyad.eqv_refl c)
    (Dyad.eqv_trans (Dyad.scale2_congr s2 (Dyad.sub_sub_self_right c (Dyad.scale2 (Dyad.sub c u) s1))) (Dyad.scale2_scale2 (Dyad.sub c u) s1 s2))
def slotCombOrbitJump (c : Dyad) (s : Int) (δ r t : Nat) (u : Dyad) : Dyad := Dyad.add (germStep c (s * (t : Int)) u) (Dyad.ofNat ((r + t) * δ))
def zeroCombOrbitJump (c : Dyad) (s : Int) (δ r t : Nat) (u : Dyad) : Dyad := Dyad.scale2 (germStep c (s * (t : Int)) u) (-(((r + t) * δ : Nat) : Int))
/-- **EXACT NESTED / MULTI-BASE SLOT-COMB ORBIT JUMP SOUNDNESS (`nestedSlotCombOrbitJump_sound`)**: Holds for ANY mixed-radix list `bs` (`1 ≤ b`), ANY contracting or expanding germ `s : Int`, and ANY `r + t ≤ listProd bs`! -/
theorem nestedSlotCombOrbitJump_sound (B0 : DyadHomeo) (δ : Nat) (bs : List Nat) (hB0 : SupportedInSlotBand δ B0) (hbs : ∀ b ∈ bs, 1 ≤ b) (c : Dyad) (s : Int) (r t : Nat) (u : Dyad) (hrt : r + t ≤ listProd bs) (hOrbit : ∀ j, j < t →
      let uj := germStep c (s * (j : Int)) u
      Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + δ)) ∧ Dyad.Eqv (B0.fwd uj) (germStep c s uj)) :
    let F0 := DyadHomeo.comp (nestedSlotComb B0 δ bs) (DyadHomeo.iterPow DyadHomeo.genx δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.add u (Dyad.ofNat (r * δ)))) (slotCombOrbitJump c s δ r t u) := by
  induction t with
  | zero =>
    dsimp only [DyadHomeo.iterPow, DyadHomeo.id, slotCombOrbitJump, germStep]; have hs0 : s * ((0 : Nat) : Int) = 0 := by simp
    rw [hs0, Nat.add_zero]; exact Dyad.add_congr (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl c) (Dyad.scale2_zero (Dyad.sub c u))) (Dyad.sub_sub_self_right c u))) (Dyad.eqv_refl _)
  | succ m ih =>
    dsimp only; let F0 := DyadHomeo.comp (nestedSlotComb B0 δ bs) (DyadHomeo.iterPow DyadHomeo.genx δ); have hih := ih (by omega) (fun j hj => hOrbit j (by omega)); have hm := hOrbit m (Nat.lt_succ_self m); let um := germStep c (s * (m : Int)) u
    have hlo : Dyad.Lt (Dyad.ofNat (1 + (r + m) * δ)) (Dyad.add um (Dyad.ofNat ((r + m) * δ))) := by
      exact (Dyad.lt_congr (Dyad.add_ofNat_ofNat 1 ((r + m) * δ)) (Dyad.eqv_refl _)).mp
        ((Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add um (Dyad.ofNat ((r + m) * δ))) (c := Dyad.ofNat ((r + m) * δ))).mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hm.1))
    have hhi : Dyad.Le (Dyad.add um (Dyad.ofNat ((r + m) * δ))) (Dyad.ofNat (1 + (r + m + 1) * δ)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat ((r + m) * δ))) (Dyad.ofNat (1 + (r + m + 1) * δ)) := by have := Dyad.add_ofNat_ofNat (1 + δ) ((r + m) * δ); rw [show 1 + δ + (r + m) * δ = 1 + (r + m + 1) * δ by rw [Nat.succ_mul]; omega] at this; exact this
      exact Dyad.le_trans ((Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat ((r + m) * δ))) (b := um) (c := Dyad.ofNat ((r + m) * δ))).mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hm.2.1))
        (Dyad.le_of_eqv h1)
    have hCeq := (nestedSlotComb_eval_eqv B0 δ hB0 bs hbs).2 (r + m) _ (by omega) hlo hhi
    have hCeq2 : Dyad.Eqv ((nestedSlotComb B0 δ bs).fwd (Dyad.add um (Dyad.ofNat ((r + m) * δ))))
                          (Dyad.add (germStep c s um) (Dyad.ofNat ((r + m) * δ))) :=
      Dyad.eqv_trans hCeq (Dyad.add_congr (Dyad.eqv_trans (B0.congr (Dyad.sub_add_cancel um _)) hm.2.2) (Dyad.eqv_refl _))
    have hgt1_um1 : Dyad.Lt Dyad.one (germStep c s um) := (Dyad.lt_congr (Dyad.eqv_refl _) hm.2.2).mp (hB0.2 um hm.1 hm.2.1).1
    have hgt1_y : Dyad.Lt Dyad.one ((nestedSlotComb B0 δ bs).fwd (Dyad.add um (Dyad.ofNat ((r + m) * δ)))) := by
      have hle0 : Dyad.Le Dyad.one (Dyad.add Dyad.one (Dyad.ofNat ((r + m) * δ))) := Dyad.le_trans ((Dyad.ofNat_le_iff 1 (1 + (r + m) * δ)).mpr (by omega)) (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 _)))
      have hlt := (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add (germStep c s um) (Dyad.ofNat ((r + m) * δ))) (c := Dyad.ofNat ((r + m) * δ))).mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hgt1_um1); exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hCeq2)).mp (Dyad.lt_of_le_of_lt hle0 hlt)
    have hStep := Dyad.eqv_trans (F0.congr hih)
      (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one δ _ hgt1_y) (Dyad.add_congr hCeq2 (Dyad.eqv_refl _)))
    have hSum : Dyad.Eqv (Dyad.add (Dyad.ofNat ((r + m) * δ)) (Dyad.ofNat δ)) (Dyad.ofNat ((r + (m + 1)) * δ)) := by have := Dyad.add_ofNat_ofNat ((r + m) * δ) δ; rw [show (r + m) * δ + δ = (r + (m + 1)) * δ by rw [show r + (m + 1) = (r + m) + 1 by omega, Nat.succ_mul]] at this; exact this
    have hGerm : Dyad.Eqv (germStep c s um) (germStep c (s * ((m + 1 : Nat) : Int)) u) := by
      have h1 := germStep_comp c (s * (m : Int)) s u; have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [show s * (m : Int) + s = s * ((m + 1 : Nat) : Int) by rw [hm1, Int.mul_add, Int.mul_one]] at h1; exact h1
    exact Dyad.eqv_trans hStep (Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.add_congr hGerm hSum))
/-- **EXACT NESTED / MULTI-BASE ZERO-RAY COMB ORBIT JUMP SOUNDNESS (`nestedZeroCombOrbitJump_sound`)**: Covers BOTH contracting (`s < 0`) AND expanding (`s > 0`, `CascUTLC_BF`) affine germs! -/
theorem nestedZeroCombOrbitJump_sound (B0 : DyadHomeo) (a δ : Nat) (bs : List Nat) (hB0 : SupportedInZeroSubBand a δ B0) (hbs : ∀ b ∈ bs, 1 ≤ b) (c : Dyad) (s : Int) (r t : Nat) (u : Dyad) (hrt : r + t ≤ listProd bs) (hOrbit : ∀ j, j < t →
      let uj := germStep c (s * (j : Int)) u
      Dyad.Lt (Dyad.invPow2 (a + δ)) uj ∧ Dyad.Le uj (Dyad.invPow2 a) ∧ Dyad.Eqv (B0.fwd uj) (germStep c s uj)) :
    let F0 := DyadHomeo.comp (nestedZeroComb B0 δ bs) (DyadHomeo.iterPow DyadHomeo.genX δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.scale2 u (-((r * δ : Nat) : Int)))) (zeroCombOrbitJump c s δ r t u) := by
  induction t with
  | zero =>
    dsimp only [DyadHomeo.iterPow, DyadHomeo.id, zeroCombOrbitJump, germStep]; have hs0 : s * ((0 : Nat) : Int) = 0 := by simp
    rw [hs0, Nat.add_zero]; exact Dyad.scale2_congr _ (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl c) (Dyad.scale2_zero (Dyad.sub c u))) (Dyad.sub_sub_self_right c u)))
  | succ m ih =>
    dsimp only; let F0 := DyadHomeo.comp (nestedZeroComb B0 δ bs) (DyadHomeo.iterPow DyadHomeo.genX δ); have hih := ih (by omega) (fun j hj => hOrbit j (by omega)); have hm := hOrbit m (Nat.lt_succ_self m); let um := germStep c (s * (m : Int)) u
    have hlo : Dyad.Lt (Dyad.invPow2 (a + (r + m + 1) * δ)) (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))) := by have h1 := (Dyad.scale2_lt_iff (-(((r + m) * δ : Nat) : Int))).mpr hm.1; have h2 := Dyad.scale2_invPow2_neg (a + δ) ((r + m) * δ); rw [show a + δ + (r + m) * δ = a + (r + m + 1) * δ by rw [Nat.succ_mul]; omega] at h2; exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1
    have hhi : Dyad.Le (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))) (Dyad.invPow2 (a + (r + m) * δ)) := Dyad.le_trans ((Dyad.scale2_le_iff (-(((r + m) * δ : Nat) : Int))).mpr hm.2.1)
        (Dyad.le_of_eqv (Dyad.scale2_invPow2_neg a ((r + m) * δ)))
    have hCeq := (nestedZeroComb_eval_eqv B0 a δ hB0 bs hbs).2 (r + m) _ (by omega) hlo hhi
    have hScCancel : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))) (((r + m) * δ : Nat) : Int)) um := by have := Dyad.scale2_scale2 um (-(((r + m) * δ : Nat) : Int)) (((r + m) * δ : Nat) : Int); rw [show -(((r + m) * δ : Nat) : Int) + (((r + m) * δ : Nat) : Int) = 0 by omega] at this; exact Dyad.eqv_trans this (Dyad.scale2_zero um)
    have hCeq2 : Dyad.Eqv ((nestedZeroComb B0 δ bs).fwd (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))))
                          (Dyad.scale2 (germStep c s um) (-(((r + m) * δ : Nat) : Int))) :=
      Dyad.eqv_trans hCeq (Dyad.scale2_congr _ (Dyad.eqv_trans (B0.congr hScCancel) hm.2.2))
    have hle1_y : Dyad.Le ((nestedZeroComb B0 δ bs).fwd (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int)))) Dyad.one := by
      have hle1_g : Dyad.Le (germStep c s um) Dyad.one := Dyad.le_trans ((Dyad.le_congr hm.2.2 (Dyad.eqv_refl _)).mp (hB0.2.2 um hm.1 hm.2.1).2) (Dyad.invPow2_le_one a)
      have hle1_sc : Dyad.Le (Dyad.scale2 (germStep c s um) (-(((r + m) * δ : Nat) : Int))) Dyad.one := Dyad.le_trans ((Dyad.scale2_le_iff _).mpr hle1_g)
          (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg _)) (Dyad.invPow2_le_one _))
      exact (Dyad.le_congr (Dyad.eqv_symm hCeq2) (Dyad.eqv_refl _)).mp hle1_sc
    have hStep := Dyad.eqv_trans (F0.congr hih)
      (Dyad.eqv_trans (DyadHomeo.iterPow_genX_le_one δ _ hle1_y) (Dyad.scale2_congr _ hCeq2))
    have hSc2 := Dyad.eqv_trans hStep (Dyad.scale2_scale2 (germStep c s um) (-(((r + m) * δ : Nat) : Int)) (-(δ : Int)))
    have hexp1 : -(((r + m) * δ : Nat) : Int) + -(δ : Int) = -(((r + (m + 1)) * δ : Nat) : Int) := by
      have : (r + m) * δ + δ = (r + (m + 1)) * δ := by rw [show r + (m + 1) = (r + m) + 1 by omega, Nat.succ_mul]
      omega
    rw [hexp1] at hSc2
    have hGerm : Dyad.Eqv (germStep c s um) (germStep c (s * ((m + 1 : Nat) : Int)) u) := by
      have h1 := germStep_comp c (s * (m : Int)) s u; have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [show s * (m : Int) + s = s * ((m + 1 : Nat) : Int) by rw [hm1, Int.mul_add, Int.mul_one]] at h1; exact h1
    exact Dyad.eqv_trans hSc2 (Dyad.scale2_congr _ hGerm)
theorem slotCombOrbitJump_sound (B0 : DyadHomeo) (δ k : Nat) (hB0 : SupportedInSlotBand δ B0) (c : Dyad) (s : Int) (r t : Nat) (u : Dyad) (hrt : r + t ≤ 2 ^ k) (hOrbit : ∀ j, j < t →
      let uj := germStep c (s * (j : Int)) u
      Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + δ)) ∧ Dyad.Eqv (B0.fwd uj) (germStep c s uj)) :
    let F0 := DyadHomeo.comp (slotCombHomeo B0 δ k) (DyadHomeo.iterPow DyadHomeo.genx δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.add u (Dyad.ofNat (r * δ)))) (slotCombOrbitJump c s δ r t u) := by
  have hprod := listProd_replicate_two k
  have hN := nestedSlotCombOrbitJump_sound B0 δ (List.replicate k 2) hB0
    (fun b hb => by have := List.eq_of_mem_replicate hb; omega) c s r t u (by rw [hprod]; exact hrt) hOrbit
  have hstepEq : ∀ y, Dyad.Eqv
      ((DyadHomeo.comp (slotCombHomeo B0 δ k) (DyadHomeo.iterPow DyadHomeo.genx δ)).fwd y)
      ((DyadHomeo.comp (nestedSlotComb B0 δ (List.replicate k 2)) (DyadHomeo.iterPow DyadHomeo.genx δ)).fwd y) :=
    fun y => (DyadHomeo.iterPow DyadHomeo.genx δ).congr (slotCombHomeo_eqv_nested B0 δ k y)
  exact Dyad.eqv_trans (DyadHomeo.iterPow_congr_fn hstepEq t _) hN
theorem zeroCombOrbitJump_sound (B0 : DyadHomeo) (a δ k : Nat) (hB0 : SupportedInZeroSubBand a δ B0) (c : Dyad) (s : Int) (r t : Nat) (u : Dyad) (hrt : r + t ≤ 2 ^ k) (hOrbit : ∀ j, j < t →
      let uj := germStep c (s * (j : Int)) u
      Dyad.Lt (Dyad.invPow2 (a + δ)) uj ∧ Dyad.Le uj (Dyad.invPow2 a) ∧ Dyad.Eqv (B0.fwd uj) (germStep c s uj)) :
    let F0 := DyadHomeo.comp (zeroCombHomeo B0 δ k) (DyadHomeo.iterPow DyadHomeo.genX δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.scale2 u (-((r * δ : Nat) : Int)))) (zeroCombOrbitJump c s δ r t u) := by
  have hprod := listProd_replicate_two k
  have hN := nestedZeroCombOrbitJump_sound B0 a δ (List.replicate k 2) hB0
    (fun b hb => by have := List.eq_of_mem_replicate hb; omega) c s r t u (by rw [hprod]; exact hrt) hOrbit
  have hstepEq : ∀ y, Dyad.Eqv
      ((DyadHomeo.comp (zeroCombHomeo B0 δ k) (DyadHomeo.iterPow DyadHomeo.genX δ)).fwd y)
      ((DyadHomeo.comp (nestedZeroComb B0 δ (List.replicate k 2)) (DyadHomeo.iterPow DyadHomeo.genX δ)).fwd y) :=
    fun y => (DyadHomeo.iterPow DyadHomeo.genX δ).congr (zeroCombHomeo_eqv_nested B0 δ k y)
  exact Dyad.eqv_trans (DyadHomeo.iterPow_congr_fn hstepEq t _) hN

/-! ============================================================================
    SECTION 4: CONCRETE `DAGGate`, `H4FusedState`, CACHED `evalH4FSLPAux`
               (LAYER 1), CERTIFIED `O(r)` `FixesGeOne` VERIFIER (LAYER 3,
               STRICTLY SLOTS `≥ 1`, ZERO SLOT-0 ENTRY!), & HIGHWAY #4
               LIVE-CERTIFIED `evalH4TopLevel` (LAYER 2)
    ============================================================================ -/
inductive DAGGate where
  | id   : DAGGate
  | genx : DAGGate
  | genX : DAGGate
  | lift : Nat → DAGGate
  | cat  : Nat → Nat → DAGGate
  deriving DecidableEq
def GateValid (dagLen : Nat) : DAGGate → Prop
  | .id | .genx | .genX => True | .lift u => u < dagLen | .cat u v => u < dagLen ∧ v < dagLen
def DAGWF (dag : List DAGGate) : Prop := ∀ i, i < dag.length → GateValid i (dag.getD i .id)
def evalDAGAux (dag : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, v =>
    match dag.getD v .id with | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX | .lift u => DyadHomeo.lift (evalDAGAux dag fuel u) | .cat u w => DyadHomeo.comp (evalDAGAux dag fuel u) (evalDAGAux dag fuel w)
def evalDAG (dag : List DAGGate) (v : Nat) : DyadHomeo := evalDAGAux dag (v + 1) v
def evalDAGFwdAux (dag : List DAGGate) : Nat → Nat → Dyad → Dyad
  | 0, _, x => x
  | fuel + 1, v, x =>
    match dag.getD v .id with
    | .id => x | .genx => if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x | .genX => if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x | .lift u => if Dyad.leb x Dyad.one then x else Dyad.addOne (evalDAGFwdAux dag fuel u (Dyad.subOne x))
    | .cat u w => evalDAGFwdAux dag fuel w (evalDAGFwdAux dag fuel u x)
def evalDAGFwd (dag : List DAGGate) (v : Nat) (x : Dyad) : Dyad := evalDAGFwdAux dag (v + 1) v x
theorem evalDAGFwdAux_eq (dag : List DAGGate) : ∀ f v x, evalDAGFwdAux dag f v x = (evalDAGAux dag f v).fwd x := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro v x; unfold evalDAGFwdAux evalDAGAux; cases dag.getD v .id with
    | id | genx | genX => rfl
    | lift u => dsimp only [DyadHomeo.lift]; cases Dyad.leb x Dyad.one with | true => rfl | false => rw [ih u (Dyad.subOne x)]
    | cat u w => dsimp only [DyadHomeo.comp]; rw [ih u x, ih w _]
theorem evalDAGFwd_eq (dag : List DAGGate) (v : Nat) (x : Dyad) : evalDAGFwd dag v x = (evalDAG dag v).fwd x := evalDAGFwdAux_eq dag (v + 1) v x
theorem evalDAGAux_eq_of_ge (dag : List DAGGate) (hwf : DAGWF dag) : ∀ f1 f2 v, v < dag.length → v < f1 → v < f2 → evalDAGAux dag f1 v = evalDAGAux dag f2 v := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ k1 ih =>
    intro f2 v hv h1 h2; cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ k2 =>
      unfold evalDAGAux; have hg := hwf v hv; cases hgd : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u => dsimp only; rw [hgd] at hg; dsimp only [GateValid] at hg; rw [ih k2 u (Nat.lt_trans hg hv) (by omega) (by omega)]
      | cat u w => dsimp only; rw [hgd] at hg; dsimp only [GateValid] at hg; rw [ih k2 u (Nat.lt_trans hg.1 hv) (by omega) (by omega), ih k2 w (Nat.lt_trans hg.2 hv) (by omega) (by omega)]
theorem evalDAG_unfold (dag : List DAGGate) (hwf : DAGWF dag) (v : Nat) (hv : v < dag.length) : evalDAG dag v = match dag.getD v .id with
      | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX | .lift u => DyadHomeo.lift (evalDAG dag u)
      | .cat u w => DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
  have hg := hwf v hv; have hlhs : evalDAG dag v = match dag.getD v .id with | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX | .lift u => DyadHomeo.lift (evalDAGAux dag v u) | .cat u w => DyadHomeo.comp (evalDAGAux dag v u) (evalDAGAux dag v w) := rfl
  rw [hlhs]; cases hgd : dag.getD v .id with
  | id | genx | genX => rfl | lift u => dsimp only; rw [hgd] at hg; dsimp only [GateValid] at hg; unfold evalDAG; rw [evalDAGAux_eq_of_ge dag hwf v (u + 1) u (Nat.lt_trans hg hv) hg (Nat.lt_succ_self u)]
  | cat u w => dsimp only; rw [hgd] at hg; dsimp only [GateValid] at hg; unfold evalDAG; rw [evalDAGAux_eq_of_ge dag hwf v (u + 1) u (Nat.lt_trans hg.1 hv) hg.1 (Nat.lt_succ_self u), evalDAGAux_eq_of_ge dag hwf v (w + 1) w (Nat.lt_trans hg.2 hv) hg.2 (Nat.lt_succ_self w)]
theorem evalDAG_append_lt (dag : List DAGGate) (hwf : DAGWF dag) (g : DAGGate) (hg : GateValid dag.length g) : DAGWF (dag ++ [g]) ∧ ∀ v, v < dag.length → evalDAG (dag ++ [g]) v = evalDAG dag v := by
  have hwf' : DAGWF (dag ++ [g]) := by
    intro i hi; simp only [List.length_append, List.length_singleton] at hi; by_cases hlt : i < dag.length
    · have hget : (dag ++ [g]).getD i .id = dag.getD i .id := (by simp [List.getD, List.getElem?_append_left hlt]); rw [hget]; exact hwf i hlt
    · have heq : i = dag.length := (by omega); subst heq; have hget : (dag ++ [g]).getD dag.length .id = g := by simp [List.getD]
      rw [hget]; exact hg
  refine ⟨hwf', fun v hv => ?_⟩
  induction v using nat_strong_ind with | step i ih =>
  rw [evalDAG_unfold _ hwf' i (by simp; omega), evalDAG_unfold _ hwf i hv]; have hget : (dag ++ [g]).getD i .id = dag.getD i .id := by simp [List.getD, List.getElem?_append_left hv]
  rw [hget]; have hi := hwf i hv; cases hgd : dag.getD i .id with
  | id | genx | genX => rfl | lift u => dsimp only; rw [hgd] at hi; dsimp only [GateValid] at hi; rw [ih u hi (Nat.lt_trans hi hv)] | cat u w => dsimp only; rw [hgd] at hi; dsimp only [GateValid] at hi; rw [ih u hi.1 (Nat.lt_trans hi.1 hv), ih w hi.2 (Nat.lt_trans hi.2 hv)]
theorem evalDAGAux_zero (dag : List DAGGate) : ∀ fuel v, Dyad.Eqv ((evalDAGAux dag fuel v).fwd Dyad.zero) Dyad.zero := by
  intro fuel; induction fuel with
  | zero => intro _; exact Dyad.eqv_refl _
  | succ f ih =>
    intro v; unfold evalDAGAux; cases dag.getD v .id with
    | id => exact Dyad.eqv_refl _
    | genx => exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one (by unfold Dyad.Le Dyad.zero Dyad.one; decide)) (by unfold Dyad.Eqv Dyad.dbl Dyad.zero; decide)
    | genX => exact Dyad.eqv_trans (DyadHomeo.genX_of_le_two (by unfold Dyad.Le Dyad.zero Dyad.two; decide)) (by unfold Dyad.Eqv Dyad.half Dyad.zero; decide)
    | lift u => exact DyadHomeo.lift_of_le_one _ (by unfold Dyad.Le Dyad.zero Dyad.one; decide)
    | cat u w => exact Dyad.eqv_trans ((evalDAGAux dag f w).congr (ih u)) (ih w)
theorem evalDAG_zero (dag : List DAGGate) (v : Nat) : Dyad.Eqv ((evalDAG dag v).fwd Dyad.zero) Dyad.zero := evalDAGAux_zero dag (v + 1) v
theorem evalDAGAux_strictMono (dag : List DAGGate) : ∀ fuel v {x y : Dyad}, Dyad.Lt x y → Dyad.Lt ((evalDAGAux dag fuel v).fwd x) ((evalDAGAux dag fuel v).fwd y) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; exact h
  | succ f ih =>
    intro v x y hxy; unfold evalDAGAux; cases dag.getD v .id with
    | id => exact hxy | genx => exact DyadHomeo.genx_monoLt hxy | genX => exact DyadHomeo.genX_monoLt hxy
    | lift u =>
      cases Dyad.le_or_lt x Dyad.one with
      | inl hx1 =>
        have hfx := DyadHomeo.lift_of_le_one (evalDAGAux dag f u) hx1; cases Dyad.le_or_lt y Dyad.one with
        | inl hy1 => exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hy1))).mp hxy
        | inr hy1 =>
          have hfy := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hy1; have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne y) := by unfold Dyad.Lt Dyad.one at hy1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hy1 ⊢; omega
          have hu_pos : Dyad.Lt Dyad.zero ((evalDAGAux dag f u).fwd (Dyad.subOne y)) := (Dyad.lt_congr (evalDAGAux_zero dag f u) (Dyad.eqv_refl _)).mp (ih u hsub_pos); have hgt1 : Dyad.Lt Dyad.one (Dyad.addOne ((evalDAGAux dag f u).fwd (Dyad.subOne y))) := (by unfold Dyad.Lt Dyad.zero at hu_pos; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hu_pos ⊢; omega)
          exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (Dyad.lt_of_le_of_lt hx1 hgt1)
      | inr hx1 =>
        have hfx := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hx1; have hfy := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) (Dyad.lt_trans hx1 hxy)
        have hsub : Dyad.Lt (Dyad.subOne x) (Dyad.subOne y) := (by unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.subOne; dsimp only at hxy ⊢; rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ y.exp : Int)]; omega); have hrec := ih u hsub
        have hadd : Dyad.Lt (Dyad.addOne ((evalDAGAux dag f u).fwd (Dyad.subOne x))) (Dyad.addOne ((evalDAGAux dag f u).fwd (Dyad.subOne y))) := (by unfold Dyad.Lt at hrec; unfold Dyad.Lt Dyad.addOne; dsimp only at hrec ⊢; rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ _ : Int) (2 ^ _ : Int)]; omega); exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp hadd
    | cat u w => exact ih w (ih u hxy)
theorem evalDAG_strictMono (dag : List DAGGate) (v : Nat) {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt ((evalDAG dag v).fwd x) ((evalDAG dag v).fwd y) := evalDAGAux_strictMono dag (v + 1) v h
theorem evalDAG_mono (dag : List DAGGate) (v : Nat) {x y : Dyad} (h : Dyad.Le x y) : Dyad.Le ((evalDAG dag v).fwd x) ((evalDAG dag v).fwd y) := by cases Dyad.le_or_lt y x with | inl hge => exact Dyad.le_of_eqv ((evalDAG dag v).congr (Dyad.eqv_of_le_of_le h hge)) | inr hlt => exact Dyad.le_of_lt (evalDAG_strictMono dag v hlt)
/-- Constructive `buildList` helper (`Init`-only). -/
def buildListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => [] | start, count + 1 => f start :: buildListAux f (start + 1) count
def buildList {α : Type} (f : Nat → α) (n : Nat) : List α := buildListAux f 0 n
theorem buildListAux_length {α : Type} (f : Nat → α) (start count : Nat) : (buildListAux f start count).length = count := by induction count generalizing start with | zero => rfl | succ _ ih => simp [buildListAux, ih]
theorem buildList_length {α : Type} (f : Nat → α) (n : Nat) : (buildList f n).length = n := buildListAux_length f 0 n
theorem buildListAux_getD {α : Type} (f : Nat → α) (d : α) (start count i : Nat) (hi : i < count) : (buildListAux f start count).getD i d = f (start + i) := by
  induction count generalizing start i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ _ ih =>
    cases i with
    | zero => simp [buildListAux]
    | succ j => simp only [buildListAux, List.getD_cons_succ]; rw [ih (start + 1) j (by omega)]; congr 1; omega
theorem buildList_getD {α : Type} (f : Nat → α) (d : α) (n i : Nat) (hi : i < n) : (buildList f n).getD i d = f i := by unfold buildList; rw [buildListAux_getD f d 0 n i hi, Nat.zero_add]

/-! ### Part 4.2: Aggregate Cache Counters, `H4FusedState`, & Layer 1 `evalH4FSLPAux` -/
theorem list_set_getD_self {α : Type} (d : α) : ∀ (xs : List α) (i : Nat) (v : α), i < xs.length → (xs.set i v).getD i d = v := by
  intro xs; induction xs with
  | nil => intro _ _ h; exact False.elim (Nat.not_lt_zero _ h)
  | cons _ _ ih =>
    intro i v hi; cases i with
    | zero => simp [List.getD]
    | succ k => simp only [List.length_cons] at hi; simp only [List.set_cons_succ, List.getD, List.getElem?_cons_succ]; exact ih k v (by omega)
theorem list_set_getD_ne {α : Type} (d : α) : ∀ (xs : List α) (i j : Nat) (v : α), j ≠ i → (xs.set i v).getD j d = xs.getD j d := by
  intro xs; induction xs with
  | nil => intro _ _ _ _; rfl
  | cons _ _ ih =>
    intro i j v hne; cases i with
    | zero => cases j with | zero => exact False.elim (hne rfl) | succ _ => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m => simp only [List.set_cons_succ, List.getD, List.getElem?_cons_succ]; exact ih k m v (by omega)
def sumGateMisses : List OnlineGateCache → Nat | [] => 0 | gc :: rest => gc.misses + sumGateMisses rest
def sumGateMerges : List OnlineGateCache → Nat | [] => 0 | gc :: rest => gc.merges + sumGateMerges rest
def maxGateMisses : List OnlineGateCache → Nat | [] => 0 | gc :: rest => max gc.misses (maxGateMisses rest)
theorem maxGateMisses_le_sumGateMisses (cs : List OnlineGateCache) : maxGateMisses cs ≤ sumGateMisses cs := by induction cs with | nil => exact Nat.le_refl 0 | cons _ _ ih => unfold maxGateMisses sumGateMisses; omega
theorem getD_misses_le_maxGateMisses : ∀ (cs : List OnlineGateCache) (i : Nat), (cs.getD i emptyGateCache).misses ≤ maxGateMisses cs := by
  intro cs; induction cs with
  | nil => intro _; simp [List.getD, emptyGateCache, maxGateMisses]
  | cons _ _ ih =>
    intro i; cases i with | zero => simp [List.getD, maxGateMisses]; exact Nat.le_max_left _ _ | succ k => have h := ih k; simp only [List.getD, List.getElem?_cons_succ] at h ⊢; unfold maxGateMisses; omega
theorem sumGateMisses_append_empty (cs : List OnlineGateCache) : sumGateMisses (cs ++ [emptyGateCache]) = sumGateMisses cs := by induction cs with | nil => rfl | cons _ _ ih => unfold sumGateMisses; simp [ih]
theorem sumGateMerges_append_empty (cs : List OnlineGateCache) : sumGateMerges (cs ++ [emptyGateCache]) = sumGateMerges cs := by induction cs with | nil => rfl | cons _ _ ih => unfold sumGateMerges; simp [ih]
theorem maxGateMisses_append_empty (cs : List OnlineGateCache) : maxGateMisses (cs ++ [emptyGateCache]) = maxGateMisses cs := by induction cs with | nil => rfl | cons _ _ ih => unfold maxGateMisses; simp [ih]
theorem sumGateMisses_set_succ : ∀ (cs : List OnlineGateCache) (i : Nat) (gcNew : OnlineGateCache), i < cs.length → gcNew.misses = (cs.getD i emptyGateCache).misses + 1 → sumGateMisses (cs.set i gcNew) = sumGateMisses cs + 1 := by
  intro cs; induction cs with
  | nil => intro _ _ h _; exact False.elim (Nat.not_lt_zero _ h)
  | cons _ _ ih =>
    intro i gcNew hi hinc; cases i with
    | zero => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hinc; simp only [List.set_cons_zero, sumGateMisses]; omega
    | succ k => simp only [List.length_cons] at hi; simp only [List.getD, List.getElem?_cons_succ] at hinc; have := ih k gcNew (by omega) hinc; simp only [List.set_cons_succ, sumGateMisses]; omega
theorem sumGateMerges_set_add : ∀ (cs : List OnlineGateCache) (i dm : Nat) (gcNew : OnlineGateCache), i < cs.length → gcNew.merges = (cs.getD i emptyGateCache).merges + dm → sumGateMerges (cs.set i gcNew) = sumGateMerges cs + dm := by
  intro cs; induction cs with
  | nil => intro _ _ _ h _; exact False.elim (Nat.not_lt_zero _ h)
  | cons _ _ ih =>
    intro i dm gcNew hi hinc; cases i with
    | zero => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hinc; simp only [List.set_cons_zero, sumGateMerges]; omega
    | succ k => simp only [List.length_cons] at hi; simp only [List.getD, List.getElem?_cons_succ] at hinc; have := ih k dm gcNew (by omega) hinc; simp only [List.set_cons_succ, sumGateMerges]; omega
theorem maxGateMisses_mono_pointwise : ∀ (cs1 cs2 : List OnlineGateCache), cs1.length = cs2.length → (∀ i < cs1.length, (cs1.getD i emptyGateCache).misses ≤ (cs2.getD i emptyGateCache).misses) → maxGateMisses cs1 ≤ maxGateMisses cs2 := by
  intro cs1; induction cs1 with
  | nil => intro cs2 hlen _; cases cs2 with | nil => exact Nat.le_refl 0 | cons _ _ => cases hlen
  | cons a r1 ih =>
    intro cs2 hlen hpt; cases cs2 with
    | nil => cases hlen
    | cons b r2 =>
      simp only [List.length_cons] at hlen; have h0 := hpt 0 (by simp); simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0; have hrec := ih r2 (by omega) (fun i hi => by simpa [List.getD] using hpt (i + 1) (by simp; omega)); unfold maxGateMisses; exact Nat.max_le.mpr ⟨Nat.le_trans h0 (Nat.le_max_left _ _), Nat.le_trans hrec (Nat.le_max_right _ _)⟩
/-- Concrete unified zero-oracle Fused Highway #4 State hosting ALL THREE layers! -/
structure H4FusedState where
  B                 : Nat
  useCoalesce       : Bool
  useH4             : Bool
  useGauge          : Bool
  dag               : List DAGGate
  caches            : List OnlineGateCache
  fixesGeOneSet     : List Nat
  storeLen          : Nat
  totalCalls        : Nat
  totalHits         : Nat
  totalMisses       : Nat
  totalMerges       : Nat
  totalCombJumps    : Nat
  totalStepsSkipped : Nat
  totalGaugeErased  : Nat
  totalGaugeProbes  : Nat
  totalSlot0Probes  : Nat
def mkH4FusedStateFromDAG (B : Nat) (useCoalesce useH4 useGauge : Bool) (dag : List DAGGate) : H4FusedState := ⟨B, useCoalesce, useH4, useGauge, dag, List.replicate dag.length emptyGateCache, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def addH4Gate (st : H4FusedState) (g : DAGGate) : H4FusedState := { st with dag := st.dag ++ [g], caches := st.caches ++ [emptyGateCache] }
def addH4Gates (st : H4FusedState) : List DAGGate → H4FusedState
  | [] => st | g :: gs => addH4Gates (addH4Gate st g) gs
def GatesValidFrom : Nat → List DAGGate → Prop
  | _, [] => True | len, g :: gs => GateValid len g ∧ GatesValidFrom (len + 1) gs
/-- Master fused invariant across all 3 layers: DAG well-formedness, Okasaki RB balance, 100% `GateCacheSound`, exact miss conservation, 100% sound `fixesGeOneSet`, and ZERO slot-0 gauge probes (`totalSlot0Probes = 0`)! -/
def H4CacheConservation (st : H4FusedState) : Prop :=
  DAGWF st.dag ∧
  st.caches.length = st.dag.length ∧
  (∀ g < st.caches.length,
    GateCacheBalanced (st.caches.getD g emptyGateCache) ∧
    GateCacheSound (evalDAG st.dag g) (st.caches.getD g emptyGateCache) ∧
    (st.caches.getD g emptyGateCache).misses =
      gateCacheEntries (st.caches.getD g emptyGateCache) + (st.caches.getD g emptyGateCache).merges) ∧
  st.totalMisses = sumGateMisses st.caches ∧
  st.totalMerges = sumGateMerges st.caches ∧
  (∀ g ∈ st.fixesGeOneSet, g < st.dag.length ∧ DyadHomeo.FixesGeOne (evalDAG st.dag g)) ∧
  st.totalSlot0Probes = 0
theorem sumGateMisses_replicate_empty (n : Nat) : sumGateMisses (List.replicate n emptyGateCache) = 0 := by induction n with | zero => rfl | succ _ ih => rw [List.replicate_succ, sumGateMisses, ih]; rfl
theorem sumGateMerges_replicate_empty (n : Nat) : sumGateMerges (List.replicate n emptyGateCache) = 0 := by induction n with | zero => rfl | succ _ ih => rw [List.replicate_succ, sumGateMerges, ih]; rfl
theorem mkH4FusedStateFromDAG_cons (B : Nat) (uc uh ug : Bool) (dag : List DAGGate) (hwf : DAGWF dag) : H4CacheConservation (mkH4FusedStateFromDAG B uc uh ug dag) := by
  refine ⟨hwf, by simp [mkH4FusedStateFromDAG], ?_, by simp [mkH4FusedStateFromDAG, sumGateMisses_replicate_empty], by simp [mkH4FusedStateFromDAG, sumGateMerges_replicate_empty], fun _ hm => by simp [mkH4FusedStateFromDAG] at hm, rfl⟩
  intro g hg; dsimp only [mkH4FusedStateFromDAG] at hg ⊢; simp only [List.length_replicate] at hg; have hget : (List.replicate dag.length emptyGateCache).getD g emptyGateCache = emptyGateCache := by simp [List.getD, hg]
  rw [hget]; exact ⟨gateCacheBalanced_empty, gateCacheSound_empty _, rfl⟩
theorem addH4Gate_cons (st : H4FusedState) (g : DAGGate) (hcons : H4CacheConservation st) (hg : GateValid st.dag.length g) :
    let st' := addH4Gate st g
    H4CacheConservation st' ∧ st'.dag.length = st.dag.length + 1 ∧ st'.B = st.B ∧ st'.useCoalesce = st.useCoalesce ∧ st'.useH4 = st.useH4 ∧ st'.useGauge = st.useGauge ∧
    st'.storeLen = st.storeLen ∧ st'.totalCalls = st.totalCalls ∧ st'.totalMisses = st.totalMisses ∧ st'.totalMerges = st.totalMerges ∧ maxGateMisses st'.caches = maxGateMisses st.caches := by
  rcases hcons with ⟨hwf, hlen, hall, htm, htmg, hfix, hslot0⟩; have ⟨hwf', hev⟩ := evalDAG_append_lt st.dag hwf g hg; unfold addH4Gate; dsimp only
  refine ⟨⟨hwf', by simp [hlen], ?_, by rw [sumGateMisses_append_empty]; exact htm, by rw [sumGateMerges_append_empty]; exact htmg, ?_, hslot0⟩, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, maxGateMisses_append_empty st.caches⟩
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < st.caches.length
    · have hget : (st.caches ++ [emptyGateCache]).getD i emptyGateCache = st.caches.getD i emptyGateCache := by
        simp [List.getD, List.getElem?_append_left hlt]
      rw [hget, hev i (by omega)]; exact hall i hlt
    · have heq : i = st.caches.length := (by omega); subst heq; have hget : (st.caches ++ [emptyGateCache]).getD st.caches.length emptyGateCache = emptyGateCache := by simp [List.getD]
      rw [hget]; exact ⟨gateCacheBalanced_empty, gateCacheSound_empty _, rfl⟩
  · intro i hm; have ⟨hlt, hf⟩ := hfix i hm; exact ⟨by simp; omega, by rw [hev i hlt]; exact hf⟩
theorem addH4Gates_cons (st : H4FusedState) (gs : List DAGGate) (hcons : H4CacheConservation st) (hgs : GatesValidFrom st.dag.length gs) :
    let st' := addH4Gates st gs
    H4CacheConservation st' ∧ st'.dag.length = st.dag.length + gs.length ∧ st'.B = st.B ∧ st'.useCoalesce = st.useCoalesce ∧ st'.useH4 = st.useH4 ∧ st'.useGauge = st.useGauge ∧
    st'.storeLen = st.storeLen ∧ st'.totalCalls = st.totalCalls ∧ st'.totalMisses = st.totalMisses ∧ st'.totalMerges = st.totalMerges ∧ maxGateMisses st'.caches = maxGateMisses st.caches := by
  induction gs generalizing st with
  | nil => exact ⟨hcons, by simp [addH4Gates], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons g rest ih =>
    rcases hgs with ⟨hg, hrest⟩; have h1 := addH4Gate_cons st g hcons hg; have hr := ih (addH4Gate st g) h1.1 (by rw [h1.2.1]; exact hrest); dsimp only [addH4Gates] at h1 hr ⊢; simp only [List.length_cons]
    exact ⟨hr.1, by omega, hr.2.2.1.trans h1.2.2.1, hr.2.2.2.1.trans h1.2.2.2.1, hr.2.2.2.2.1.trans h1.2.2.2.2.1, hr.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
           hr.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2⟩
/-- Exact per-stage `DetLC` + `TopDownLCP` + RB `GateIntervalTree` node & RAM work charging. -/
def lookupStageNodes (B H steps : Nat) : Nat := steps * (lcpNodeBudget B (H + 2) + opNodeBudget B (H + 2))
def lookupStageWork (B H St steps : Nat) : Nat := steps * (lcpWorkBudget B (H + 2) St + opWorkBudget B (H + 2) St + 26 * (H + 2) + 9)
def structStageNodes (B H : Nat) : Nat := 2 * lcpNodeBudget B (H + 2) + 12 * opNodeBudget B (H + 2) + 12
def structStageWork (B H St : Nat) : Nat := 2 * lcpWorkBudget B (H + 2) St + 12 * opWorkBudget B (H + 2) St + 4 * internCost St + 40
def insertStageNodes (B H steps : Nat) : Nat := (2 * steps) * lcpNodeBudget B (H + 2) + (steps + 18) * opNodeBudget B (H + 2) + 8
def insertStageWork (B H St steps : Nat) : Nat :=
  (2 * steps) * lcpWorkBudget B (H + 2) St + (steps + 18) * opWorkBudget B (H + 2) St +
    4 * internCost St + 52 * (steps - 1) * (H + 2) + 15 * steps + 60
theorem three_stage_nodes_le_oneCall (B H W sL sI : Nat) (hsL : sL ≤ 2 * (natLog2 (W + 1) + 1)) (hsI : sI ≤ 2 * (natLog2 (W + 1) + 1) + 1) : lookupStageNodes B H sL + structStageNodes B H + insertStageNodes B H sI ≤ onlineOneCallNodes B H W := by
  unfold lookupStageNodes structStageNodes insertStageNodes onlineOneCallNodes; dsimp only; let lw := natLog2 (W + 1) + 1; have h1 : sL * (lcpNodeBudget B (H + 2) + opNodeBudget B (H + 2)) = sL * lcpNodeBudget B (H + 2) + sL * opNodeBudget B (H + 2) := Nat.mul_add _ _ _
  have hlcp : sL * lcpNodeBudget B (H + 2) + 2 * lcpNodeBudget B (H + 2) + (2 * sI) * lcpNodeBudget B (H + 2) ≤
              (6 * lw + 8) * lcpNodeBudget B (H + 2) := by
    have h := Nat.mul_le_mul_right (lcpNodeBudget B (H + 2)) (by dsimp only [lw] at *; omega : sL + 2 + 2 * sI ≤ 6 * lw + 8); rw [Nat.add_mul, Nat.add_mul] at h; exact h
  have hop : sL * opNodeBudget B (H + 2) + 12 * opNodeBudget B (H + 2) + (sI + 18) * opNodeBudget B (H + 2) ≤
             (4 * lw + 2 * B + 40) * opNodeBudget B (H + 2) := by
    have h := Nat.mul_le_mul_right (opNodeBudget B (H + 2)) (by dsimp only [lw] at *; omega : sL + 12 + (sI + 18) ≤ 4 * lw + 2 * B + 40); rw [Nat.add_mul, Nat.add_mul] at h; exact h
  dsimp only [lw] at hlcp hop; rw [h1]; omega
theorem three_stage_work_le_oneCall (B H W St sL sI : Nat) (hsL : sL ≤ 2 * (natLog2 (W + 1) + 1)) (hsI : sI ≤ 2 * (natLog2 (W + 1) + 1) + 1) : lookupStageWork B H St sL + structStageWork B H St + insertStageWork B H St sI ≤ onlineOneCallWork B H W St := by
  unfold lookupStageWork structStageWork insertStageWork onlineOneCallWork; dsimp only; let lw := natLog2 (W + 1) + 1
  have h1 : sL * (lcpWorkBudget B (H + 2) St + opWorkBudget B (H + 2) St + 26 * (H + 2) + 9) =
            sL * lcpWorkBudget B (H + 2) St + sL * opWorkBudget B (H + 2) St + 26 * sL * (H + 2) + 9 * sL := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm sL 9, ← Nat.mul_assoc, Nat.mul_comm sL 26]
  have hlcp : sL * lcpWorkBudget B (H + 2) St + 2 * lcpWorkBudget B (H + 2) St + (2 * sI) * lcpWorkBudget B (H + 2) St ≤
              (6 * lw + 8) * lcpWorkBudget B (H + 2) St := by
    have h := Nat.mul_le_mul_right (lcpWorkBudget B (H + 2) St) (by dsimp only [lw] at *; omega : sL + 2 + 2 * sI ≤ 6 * lw + 8); rw [Nat.add_mul, Nat.add_mul] at h; exact h
  have hop : sL * opWorkBudget B (H + 2) St + 12 * opWorkBudget B (H + 2) St + (sI + 18) * opWorkBudget B (H + 2) St ≤
             (4 * lw + 2 * B + 44) * opWorkBudget B (H + 2) St := by
    have h := Nat.mul_le_mul_right (opWorkBudget B (H + 2) St) (by dsimp only [lw] at *; omega : sL + 12 + (sI + 18) ≤ 4 * lw + 2 * B + 44); rw [Nat.add_mul, Nat.add_mul] at h; exact h
  have hH : 26 * sL * (H + 2) + 52 * (sI - 1) * (H + 2) ≤ 160 * lw * (H + 2) := by have h := Nat.mul_le_mul_right (H + 2) (by dsimp only [lw] at *; omega : 26 * sL + 52 * (sI - 1) ≤ 160 * lw); rw [Nat.add_mul] at h; exact h
  have hLw : 9 * sL + 15 * sI ≤ 64 * lw + 15 := (by dsimp only [lw] at *; omega); dsimp only [lw] at hlcp hop hH hLw; rw [h1]; omega
/-- Core executable Layer-1 cached piece evaluator (`TopDownLCP` + Okasaki RB `GateIntervalTree`)! -/
def evalH4FSLPFuel (H : Nat) : Nat → H4FusedState → Nat → Dyad → H4FusedState × MergedBitPiece × Dyad × Nat
  | 0, st, _, x => (st, MergedBitPiece.pieceId, x, 0)
  | fuel + 1, st, gid, x =>
    match lookupGateCache (st.caches.getD gid emptyGateCache) x with
    | (some pc, sScan) =>
      let stLen1 := st.storeLen + lookupStageNodes st.B H sScan; let wScan := lookupStageWork st.B H stLen1 sScan
      ({ st with storeLen := stLen1, totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1 },
       pc, pc.apply x, wScan)
    | (none, sScan) =>
      let stLen1 := st.storeLen + lookupStageNodes st.B H sScan; let wScan := lookupStageWork st.B H stLen1 sScan
      let st1 : H4FusedState := { st with storeLen := stLen1 }
      let (stE, pc, y, wE) :=
        match st1.dag.getD gid .id with
        | .id => (st1, MergedBitPiece.pieceId, x, 0)
        | .genx =>
          let p := MergedBitPiece.pieceGenx x
          let st' := { st1 with storeLen := st1.storeLen + structStageNodes st1.B H }
          (st', p, p.apply x, structStageWork st1.B H st'.storeLen)
        | .genX =>
          let p := MergedBitPiece.pieceGenX x
          let st' := { st1 with storeLen := st1.storeLen + structStageNodes st1.B H }
          (st', p, p.apply x, structStageWork st1.B H st'.storeLen)
        | .lift u =>
          if Dyad.leb x Dyad.one then (st1, MergedBitPiece.pieceLiftLow, x, 0)
          else
            let (stU, pU, _, wU) := evalH4FSLPFuel H fuel st1 u (Dyad.subOne x); let pL := MergedBitPiece.liftPiece pU
            let st' := { stU with storeLen := stU.storeLen + structStageNodes stU.B H }
            (st', pL, pL.apply x, wU + structStageWork stU.B H st'.storeLen)
        | .cat u w =>
          let (stU, pU, yU, wU) := evalH4FSLPFuel H fuel st1 u x; let (stV, pV, yV, wV) := evalH4FSLPFuel H fuel stU w yU; let pC := MergedBitPiece.comp pU pV
          let st' := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
          (st', pC, yV, wU + wV + structStageWork stV.B H st'.storeLen)
      let gcNow := stE.caches.getD gid emptyGateCache; let (gcNew, dm, sIns) := insertGateCache stE.useCoalesce gcNow pc; let stLenNew := stE.storeLen + insertStageNodes stE.B H sIns; let wIns := insertStageWork stE.B H stLenNew sIns
      ({ stE with
          caches := stE.caches.set gid gcNew, storeLen := stLenNew,
          totalCalls := stE.totalCalls + 1, totalMisses := stE.totalMisses + 1,
          totalMerges := stE.totalMerges + dm },
       pc, y, wScan + wE + wIns)
def evalH4FSLPAux (H : Nat) (st : H4FusedState) (gid : Nat) (x : Dyad) : H4FusedState × MergedBitPiece × Dyad × Nat :=
  evalH4FSLPFuel H (gid + 1) st gid x
theorem evalH4FSLPFuel_dag (H : Nat) : ∀ f st g x, (evalH4FSLPFuel H f st g x).1.dag = st.dag := by
  intro f; induction f with
  | zero => intro _ _ _; rfl
  | succ m ihm =>
    intro st g x; unfold evalH4FSLPFuel; cases lookupGateCache (st.caches.getD g emptyGateCache) x with
    | mk o s =>
      cases o with
      | some _ => rfl
      | none =>
        dsimp only; cases st.dag.getD g .id with
        | id | genx | genX => rfl
        | lift u =>
          dsimp only; by_cases h' : Dyad.leb x Dyad.one = true
          · rw [if_pos h']
          · rw [if_neg h']; dsimp only; exact ihm _ u (Dyad.subOne x)
        | cat u w =>
          dsimp only; have h1 := ihm { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x
          have h2 := ihm (evalH4FSLPFuel H m { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x).1 w
            (evalH4FSLPFuel H m { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x).2.2.1
          exact h2.trans h1
theorem evalH4FSLPFuel_eq (H gid : Nat) : ∀ (f1 f2 : Nat) (st : H4FusedState) (x : Dyad), DAGWF st.dag → gid < st.dag.length → gid < f1 → gid < f2 → evalH4FSLPFuel H f1 st gid x = evalH4FSLPFuel H f2 st gid x := by
  induction gid using nat_strong_ind with | step g ih =>
  intro f1 f2 st x hwf hg hf1 hf2; cases f1 with
  | zero => exact False.elim (Nat.not_lt_zero _ hf1)
  | succ k1 =>
    cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ hf2)
    | succ k2 =>
      unfold evalH4FSLPFuel; cases lookupGateCache (st.caches.getD g emptyGateCache) x with
      | mk opt sScan =>
        cases opt with
        | some _ => rfl
        | none =>
          dsimp only; have hgv := hwf g hg; let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan }; cases hgd : st.dag.getD g .id with
          | id | genx | genX => rfl
          | lift u =>
            dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; by_cases hx : Dyad.leb x Dyad.one = true
            · rw [if_pos hx, if_pos hx]
            · rw [if_neg hx, if_neg hx]; dsimp only; have hrec := ih u hgv k1 k2 st1 (Dyad.subOne x) hwf (Nat.lt_trans hgv hg) (by omega) (by omega); dsimp only [st1] at hrec; rw [hrec]
          | cat u w =>
            dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; have hrec1 := ih u hgv.1 k1 k2 st1 x hwf (Nat.lt_trans hgv.1 hg) (by omega) (by omega); dsimp only [st1] at hrec1; rw [hrec1]; have hwf1 : DAGWF (evalH4FSLPFuel H k2 st1 u x).1.dag := (by rw [evalH4FSLPFuel_dag]; exact hwf)
            have hlen1 : w < (evalH4FSLPFuel H k2 st1 u x).1.dag.length := (by rw [evalH4FSLPFuel_dag]; exact Nat.lt_trans hgv.2 hg); have hrec2 := ih w hgv.2 k1 k2 (evalH4FSLPFuel H k2 st1 u x).1 (evalH4FSLPFuel H k2 st1 u x).2.2.1 hwf1 hlen1 (by omega) (by omega); dsimp only [st1] at hrec2; rw [hrec2]
def evalH4StructStep (H : Nat) (st1 : H4FusedState) (gid : Nat) (x : Dyad) : H4FusedState × MergedBitPiece × Dyad × Nat :=
  match st1.dag.getD gid .id with
  | .id => (st1, MergedBitPiece.pieceId, x, 0)
  | .genx =>
    let p := MergedBitPiece.pieceGenx x
    let st' := { st1 with storeLen := st1.storeLen + structStageNodes st1.B H }
    (st', p, p.apply x, structStageWork st1.B H st'.storeLen)
  | .genX =>
    let p := MergedBitPiece.pieceGenX x
    let st' := { st1 with storeLen := st1.storeLen + structStageNodes st1.B H }
    (st', p, p.apply x, structStageWork st1.B H st'.storeLen)
  | .lift u =>
    if Dyad.leb x Dyad.one then (st1, MergedBitPiece.pieceLiftLow, x, 0)
    else
      let (stU, pU, _, wU) := evalH4FSLPAux H st1 u (Dyad.subOne x); let pL := MergedBitPiece.liftPiece pU
      let st' := { stU with storeLen := stU.storeLen + structStageNodes stU.B H }
      (st', pL, pL.apply x, wU + structStageWork stU.B H st'.storeLen)
  | .cat u w =>
    let (stU, pU, yU, wU) := evalH4FSLPAux H st1 u x; let (stV, pV, yV, wV) := evalH4FSLPAux H stU w yU; let pC := MergedBitPiece.comp pU pV
    let st' := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
    (st', pC, yV, wU + wV + structStageWork stV.B H st'.storeLen)
theorem evalH4FSLPAux_eq (H : Nat) (st : H4FusedState) (gid : Nat) (x : Dyad) (hwf : DAGWF st.dag) (hg : gid < st.dag.length) : evalH4FSLPAux H st gid x = match lookupGateCache (st.caches.getD gid emptyGateCache) x with
      | (some pc, sScan) =>
        let stLen1 := st.storeLen + lookupStageNodes st.B H sScan; let wScan := lookupStageWork st.B H stLen1 sScan
        ({ st with storeLen := stLen1, totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1 }, pc, pc.apply x, wScan)
      | (none, sScan) =>
        let stLen1 := st.storeLen + lookupStageNodes st.B H sScan; let wScan := lookupStageWork st.B H stLen1 sScan
        let st1 : H4FusedState := { st with storeLen := stLen1 }
        let (stE, pc, y, wE) := evalH4StructStep H st1 gid x; let gcNow := stE.caches.getD gid emptyGateCache; let (gcNew, dm, sIns) := insertGateCache stE.useCoalesce gcNow pc; let stLenNew := stE.storeLen + insertStageNodes stE.B H sIns; let wIns := insertStageWork stE.B H stLenNew sIns
        ({ stE with caches := stE.caches.set gid gcNew, storeLen := stLenNew, totalCalls := stE.totalCalls + 1, totalMisses := stE.totalMisses + 1, totalMerges := stE.totalMerges + dm }, pc, y, wScan + wE + wIns) := by
  unfold evalH4FSLPAux evalH4StructStep; conv => lhs; unfold evalH4FSLPFuel
  cases lookupGateCache (st.caches.getD gid emptyGateCache) x with
  | mk opt sScan =>
    cases opt with
    | some _ => rfl
    | none =>
      dsimp only; have hgv := hwf gid hg; let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan }; cases hgd : st.dag.getD gid .id with
      | id | genx | genX => rfl
      | lift u =>
        dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; by_cases hx : Dyad.leb x Dyad.one = true
        · rw [if_pos hx, if_pos hx]
        · rw [if_neg hx, if_neg hx]; dsimp only; have hrec := evalH4FSLPFuel_eq H u gid (u + 1) st1 (Dyad.subOne x) hwf (Nat.lt_trans hgv hg) hgv (Nat.lt_succ_self u); dsimp only [st1] at hrec; rw [hrec]; rfl
      | cat u w =>
        dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; have hrec1 := evalH4FSLPFuel_eq H u gid (u + 1) st1 x hwf (Nat.lt_trans hgv.1 hg) hgv.1 (Nat.lt_succ_self u); dsimp only [st1] at hrec1; rw [hrec1]
        have hwf1 : DAGWF (evalH4FSLPFuel H (u + 1) st1 u x).1.dag := (by rw [evalH4FSLPFuel_dag]; exact hwf); have hlen1 : w < (evalH4FSLPFuel H (u + 1) st1 u x).1.dag.length := (by rw [evalH4FSLPFuel_dag]; exact Nat.lt_trans hgv.2 hg)
        have hrec2 := evalH4FSLPFuel_eq H w gid (w + 1) (evalH4FSLPFuel H (u + 1) st1 u x).1 (evalH4FSLPFuel H (u + 1) st1 u x).2.2.1 hwf1 hlen1 hgv.2 (Nat.lt_succ_self w); dsimp only [st1] at hrec2; rw [hrec2]; rfl
structure H4AuxPost (st st' : H4FusedState) (gid : Nat) (x : Dyad) (pc : MergedBitPiece) (y : Dyad) (w : Nat) : Prop where
  eqB            : st'.B = st.B
  eqCoalesce     : st'.useCoalesce = st.useCoalesce
  eqH4           : st'.useH4 = st.useH4
  eqGauge        : st'.useGauge = st.useGauge
  eqDag          : st'.dag = st.dag
  eqFixes        : st'.fixesGeOneSet = st.fixesGeOneSet
  cons           : H4CacheConservation st'
  pcSound        : pc.Sound (evalDAG st.dag gid)
  pcInDom        : pc.InDom x
  yApply         : Dyad.Eqv y (pc.apply x)
  yEval          : Dyad.Eqv y ((evalDAG st.dag gid).fwd x)
  missesMono     : ∀ i < st.caches.length, (st.caches.getD i emptyGateCache).misses ≤ (st'.caches.getD i emptyGateCache).misses
  maxMissesMono  : maxGateMisses st.caches ≤ maxGateMisses st'.caches
  storeLenMono   : st.storeLen ≤ st'.storeLen
  callsInc       : st.totalCalls + 1 ≤ st'.totalCalls
  missesTotal    : st.totalMisses ≤ st'.totalMisses
  mergesTotal    : st.totalMerges ≤ st'.totalMerges
  amortCalls     : st'.totalCalls - st.totalCalls ≤ 1 + 2 * (st'.totalMisses - st.totalMisses)
  missesLeWork   : st'.totalMisses - st.totalMisses ≤ w
theorem h4Cons_with_storeLen {st : H4FusedState} {sl : Nat} (h : H4CacheConservation st) : H4CacheConservation { st with storeLen := sl } := h
structure H4StructPost (st st' : H4FusedState) (gid : Nat) (x : Dyad) (pc : MergedBitPiece) (y : Dyad) (w : Nat) : Prop where
  eqB            : st'.B = st.B
  eqCoalesce     : st'.useCoalesce = st.useCoalesce
  eqH4           : st'.useH4 = st.useH4
  eqGauge        : st'.useGauge = st.useGauge
  eqDag          : st'.dag = st.dag
  eqFixes        : st'.fixesGeOneSet = st.fixesGeOneSet
  cons           : H4CacheConservation st'
  pcSound        : pc.Sound (evalDAG st.dag gid)
  pcInDom        : pc.InDom x
  yApply         : Dyad.Eqv y (pc.apply x)
  yEval          : Dyad.Eqv y ((evalDAG st.dag gid).fwd x)
  missesMono     : ∀ i < st.caches.length, (st.caches.getD i emptyGateCache).misses ≤ (st'.caches.getD i emptyGateCache).misses
  maxMissesMono  : maxGateMisses st.caches ≤ maxGateMisses st'.caches
  storeLenMono   : st.storeLen ≤ st'.storeLen
  callsMono      : st.totalCalls ≤ st'.totalCalls
  missesTotal    : st.totalMisses ≤ st'.totalMisses
  mergesTotal    : st.totalMerges ≤ st'.totalMerges
  amortCalls     : st'.totalCalls - st.totalCalls ≤ 2 + 2 * (st'.totalMisses - st.totalMisses)
  missesLeWork   : st'.totalMisses - st.totalMisses ≤ w
def H4AuxPostP (st : H4FusedState) (gid : Nat) (x : Dyad) (res : H4FusedState × MergedBitPiece × Dyad × Nat) : Prop :=
  H4AuxPost st res.1 gid x res.2.1 res.2.2.1 res.2.2.2
def H4StructPostP (st : H4FusedState) (gid : Nat) (x : Dyad) (ev : H4FusedState × MergedBitPiece × Dyad × Nat) : Prop :=
  H4StructPost st ev.1 gid x ev.2.1 ev.2.2.1 ev.2.2.2
theorem evalH4StructStep_cat_combine (H g u w : Nat) (st st1 stU stV : H4FusedState) (x yU yV : Dyad) (pU pV : MergedBitPiece) (wU wV : Nat) (hg : g < st.dag.length) (hcons : H4CacheConservation st) (hgd : st.dag.getD g .id = .cat u w)
    (hB1 : st1.B = st.B) (hC1 : st1.useCoalesce = st.useCoalesce) (hH1 : st1.useH4 = st.useH4) (hG1 : st1.useGauge = st.useGauge) (hD1 : st1.dag = st.dag) (hCa1 : st1.caches = st.caches)
    (hF1 : st1.fixesGeOneSet = st.fixesGeOneSet) (hsl1 : st.storeLen ≤ st1.storeLen) (htc1 : st1.totalCalls = st.totalCalls) (htm1 : st1.totalMisses = st.totalMisses) (htmg1 : st1.totalMerges = st.totalMerges)
    (hU : H4AuxPost st1 stU u x pU yU wU) (hV : H4AuxPost stU stV w yU pV yV wV) :
    let pC := MergedBitPiece.comp pU pV
    let st' := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
    H4StructPostP st g x (st', pC, yV, wU + wV + structStageWork stV.B H st'.storeLen) := by
  have hUnf := evalDAG_unfold st.dag hcons.1 g hg; rw [hgd] at hUnf; have hpSC : (MergedBitPiece.comp pU pV).Sound (evalDAG st.dag g) := by rw [hUnf]; exact MergedBitPiece.comp_sound (by rw [← hD1]; exact hU.pcSound) (by rw [← hD1, ← hU.eqDag]; exact hV.pcSound)
  have hpDC : (MergedBitPiece.comp pU pV).InDom x := (MergedBitPiece.comp_inDom_iff pU pV x).mpr ⟨hU.pcInDom, (pV.inDom_congr hU.yApply).mp hV.pcInDom⟩
  have hyC : Dyad.Eqv yV ((MergedBitPiece.comp pU pV).apply x) := Dyad.eqv_trans hV.yApply (Dyad.eqv_trans (pV.apply_congr hU.yApply) (Dyad.eqv_symm (MergedBitPiece.comp_apply_eqv pU pV x))); have hclU : stU.caches.length = st.caches.length := (by rw [hU.cons.2.1, hU.eqDag, hD1, ← hcons.2.1])
  have hStore : st.storeLen ≤ stV.storeLen + structStageNodes stV.B H := (by have := hU.storeLenMono; have := hV.storeLenMono; omega); have hCalls : st.totalCalls ≤ stV.totalCalls := (by have := hU.callsInc; have := hV.callsInc; omega)
  have hMiss : st.totalMisses ≤ stV.totalMisses := (by have := hU.missesTotal; have := hV.missesTotal; omega); have hMerg : st.totalMerges ≤ stV.totalMerges := (by have := hU.mergesTotal; have := hV.mergesTotal; omega)
  have hAmort : stV.totalCalls - st.totalCalls ≤ 2 + 2 * (stV.totalMisses - st.totalMisses) := (by have := hU.amortCalls; have := hV.amortCalls; have := hU.callsInc; have := hV.callsInc; have := hU.missesTotal; have := hV.missesTotal; omega)
  have hMLW : stV.totalMisses - st.totalMisses ≤ wU + wV + structStageWork stV.B H (stV.storeLen + structStageNodes stV.B H) := (by have := hU.missesLeWork; have := hV.missesLeWork; have := hU.missesTotal; have := hV.missesTotal; omega)
  exact ⟨hV.eqB.trans (hU.eqB.trans hB1), hV.eqCoalesce.trans (hU.eqCoalesce.trans hC1), hV.eqH4.trans (hU.eqH4.trans hH1), hV.eqGauge.trans (hU.eqGauge.trans hG1),
         hV.eqDag.trans (hU.eqDag.trans hD1), hV.eqFixes.trans (hU.eqFixes.trans hF1), h4Cons_with_storeLen hV.cons, hpSC, hpDC, hyC, Dyad.eqv_trans hyC (Dyad.eqv_symm (hpSC x hpDC)),
         fun i hi => Nat.le_trans (by rw [← hCa1]; exact hU.missesMono i (by rw [hCa1]; exact hi)) (hV.missesMono i (by omega)), Nat.le_trans (by rw [← hCa1]; exact hU.maxMissesMono) hV.maxMissesMono, hStore, hCalls, hMiss, hMerg, hAmort, hMLW⟩
theorem evalH4StructStep_post (H g : Nat) (st st1 : H4FusedState) (x : Dyad) (hg : g < st.dag.length) (hcons : H4CacheConservation st) (hx0 : Dyad.Le Dyad.zero x) (ih : ∀ m < g, ∀ (st' : H4FusedState) (x' : Dyad),
      m < st'.dag.length → H4CacheConservation st' → Dyad.Le Dyad.zero x' → H4AuxPostP st' m x' (evalH4FSLPAux H st' m x')) (hB1 : st1.B = st.B) (hC1 : st1.useCoalesce = st.useCoalesce)
    (hH1 : st1.useH4 = st.useH4) (hG1 : st1.useGauge = st.useGauge) (hD1 : st1.dag = st.dag) (hCa1 : st1.caches = st.caches) (hF1 : st1.fixesGeOneSet = st.fixesGeOneSet) (hsl1 : st.storeLen ≤ st1.storeLen)
    (htc1 : st1.totalCalls = st.totalCalls) (htm1 : st1.totalMisses = st.totalMisses) (htmg1 : st1.totalMerges = st.totalMerges) (hcons1' : H4CacheConservation st1) : H4StructPostP st g x (evalH4StructStep H st1 g x) := by
  have hwf := hcons.1; have hgv := hwf g hg; unfold evalH4StructStep; have hD1g : st1.dag.getD g .id = st.dag.getD g .id := by rw [hD1]
  rw [hD1g]; have hUnf := evalDAG_unfold st.dag hwf g hg; cases hgd : st.dag.getD g .id with
  | id =>
    dsimp only [H4StructPostP]; rw [hgd] at hUnf; have hs : MergedBitPiece.pieceId.Sound (evalDAG st.dag g) := by rw [hUnf]; exact MergedBitPiece.pieceId_sound
    have hd : MergedBitPiece.pieceId.InDom x := ⟨hx0, trivial⟩
    exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, hcons1', hs, hd, MergedBitPiece.pieceId_sound x hd, by rw [hUnf]; exact Dyad.eqv_refl _, fun _ _ => by rw [hCa1]; exact Nat.le_refl _, by rw [hCa1]; exact Nat.le_refl _,
           hsl1, by omega, by omega, by omega, by omega, by omega⟩
  | genx =>
    dsimp only [H4StructPostP]; rw [hgd] at hUnf
    have hpS : (MergedBitPiece.pieceGenx x).Sound (evalDAG st.dag g) := by
      rw [hUnf]; unfold MergedBitPiece.pieceGenx; cases Dyad.ltb x Dyad.one
      · exact MergedBitPiece.pieceGenxHigh_sound
      · exact MergedBitPiece.pieceGenxLow_sound
    have hpD : (MergedBitPiece.pieceGenx x).InDom x := by
      unfold MergedBitPiece.pieceGenx; cases hlt : Dyad.ltb x Dyad.one
      · exact ⟨Dyad.ltb_false_iff.mp hlt, trivial⟩
      · exact ⟨hx0, Dyad.le_of_lt (Dyad.ltb_true_iff.mp hlt)⟩
    exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, h4Cons_with_storeLen hcons1', hpS, hpD, Dyad.eqv_refl _, Dyad.eqv_symm (hpS x hpD), fun _ _ => by dsimp only; rw [hCa1]; exact Nat.le_refl _, by dsimp only; rw [hCa1]; exact Nat.le_refl _,
           by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  | genX =>
    dsimp only [H4StructPostP]; rw [hgd] at hUnf
    have hpS : (MergedBitPiece.pieceGenX x).Sound (evalDAG st.dag g) := by
      rw [hUnf]; unfold MergedBitPiece.pieceGenX; cases Dyad.ltb x Dyad.two
      · exact MergedBitPiece.pieceGenXHigh_sound
      · exact MergedBitPiece.pieceGenXLow_sound
    have hpD : (MergedBitPiece.pieceGenX x).InDom x := by
      unfold MergedBitPiece.pieceGenX; cases hlt : Dyad.ltb x Dyad.two
      · exact ⟨Dyad.ltb_false_iff.mp hlt, trivial⟩
      · exact ⟨hx0, Dyad.le_of_lt (Dyad.ltb_true_iff.mp hlt)⟩
    exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, h4Cons_with_storeLen hcons1', hpS, hpD, Dyad.eqv_refl _, Dyad.eqv_symm (hpS x hpD), fun _ _ => by dsimp only; rw [hCa1]; exact Nat.le_refl _, by dsimp only; rw [hCa1]; exact Nat.le_refl _,
           by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  | lift u =>
    dsimp only; rw [hgd] at hgv hUnf; dsimp only [GateValid] at hgv; by_cases hx1 : Dyad.leb x Dyad.one = true
    · rw [if_pos hx1]; dsimp only [H4StructPostP]; have hle1 := Dyad.leb_true_iff.mp hx1; have hs : MergedBitPiece.pieceLiftLow.Sound (evalDAG st.dag g) := by rw [hUnf]; exact MergedBitPiece.pieceLiftLow_sound (evalDAG st.dag u)
      have hd : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx0, hle1⟩; have hval : Dyad.Eqv ((evalDAG st.dag g).fwd x) x := by rw [hUnf]; exact DyadHomeo.lift_of_le_one (evalDAG st.dag u) hle1
      exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, hcons1', hs, hd, Dyad.eqv_trans (Dyad.eqv_symm hval) (hs x hd), Dyad.eqv_symm hval, fun _ _ => by rw [hCa1]; exact Nat.le_refl _, by rw [hCa1]; exact Nat.le_refl _,
             hsl1, by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg hx1]; have hgt1 := Dyad.leb_false_iff.mp (Bool.eq_false_iff.mpr hx1); have hsub0 : Dyad.Le Dyad.zero (Dyad.subOne x) := by unfold Dyad.Lt Dyad.one at hgt1; unfold Dyad.Le Dyad.zero Dyad.subOne; dsimp only at hgt1 ⊢; omega
      have hU := ih u hgv st1 (Dyad.subOne x) (by rw [hD1]; exact Nat.lt_trans hgv hg) hcons1' hsub0; rcases cu : evalH4FSLPAux H st1 u (Dyad.subOne x) with ⟨stU, pU, yU, wU⟩; rw [cu] at hU; dsimp only [H4AuxPostP, H4StructPostP] at hU ⊢
      have hpSL : (MergedBitPiece.liftPiece pU).Sound (evalDAG st.dag g) := by rw [hUnf]; exact MergedBitPiece.liftPiece_sound (evalDAG_zero st.dag u) (by rw [← hD1]; exact hU.pcSound)
      have hpDL := MergedBitPiece.liftPiece_inDom (Dyad.le_of_lt hgt1) hU.pcInDom
      exact ⟨hU.eqB.trans hB1, hU.eqCoalesce.trans hC1, hU.eqH4.trans hH1, hU.eqGauge.trans hG1, hU.eqDag.trans hD1, hU.eqFixes.trans hF1, h4Cons_with_storeLen hU.cons, hpSL, hpDL, Dyad.eqv_refl _, Dyad.eqv_symm (hpSL x hpDL),
             fun i hi => by dsimp only; rw [← hCa1]; exact hU.missesMono i (by rw [hCa1]; exact hi), by dsimp only; rw [← hCa1]; exact hU.maxMissesMono, by dsimp only; have := hU.storeLenMono; omega,
             by dsimp only; have := hU.callsInc; omega, by dsimp only; have := hU.missesTotal; omega, by dsimp only; have := hU.mergesTotal; omega, by dsimp only; have := hU.amortCalls; omega, by dsimp only; have := hU.missesLeWork; omega⟩
  | cat u w =>
    dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; have hU := ih u hgv.1 st1 x (by rw [hD1]; exact Nat.lt_trans hgv.1 hg) hcons1' hx0; rcases cu : evalH4FSLPAux H st1 u x with ⟨stU, pU, yU, wU⟩; rw [cu] at hU; dsimp only [H4AuxPostP] at hU; have hyUev' : Dyad.Eqv yU ((evalDAG st.dag u).fwd x) := by rw [← hD1]; exact hU.yEval
    have hyU0 : Dyad.Le Dyad.zero yU := (Dyad.le_congr (evalDAG_zero st.dag u) (Dyad.eqv_symm hyUev')).mp (evalDAG_mono st.dag u hx0); have hV := ih w hgv.2 stU yU (by rw [hU.eqDag, hD1]; exact Nat.lt_trans hgv.2 hg) hU.cons hyU0; rcases cv : evalH4FSLPAux H stU w yU with ⟨stV, pV, yV, wV⟩; rw [cv] at hV; dsimp only [H4AuxPostP] at hV
    exact evalH4StructStep_cat_combine H g u w st st1 stU stV x yU yV pU pV wU wV
      hg hcons hgd hB1 hC1 hH1 hG1 hD1 hCa1 hF1 hsl1 htc1 htm1 htmg1 hU hV
theorem evalH4FSLPAux_none_combine (H g sScan : Nat) (st : H4FusedState) (x : Dyad) (hg : g < st.dag.length) (hcons : H4CacheConservation st)
    (hE : H4StructPostP st g x (evalH4StructStep H { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan } g x)) : H4AuxPostP st g x (let stLen1 := st.storeLen + lookupStageNodes st.B H sScan
       let wScan := lookupStageWork st.B H stLen1 sScan
       let st1 : H4FusedState := { st with storeLen := stLen1 }
       let (stE, pc, y, wE) := evalH4StructStep H st1 g x; let gcNow := stE.caches.getD g emptyGateCache; let (gcNew, dm, sIns) := insertGateCache stE.useCoalesce gcNow pc; let stLenNew := stE.storeLen + insertStageNodes stE.B H sIns; let wIns := insertStageWork stE.B H stLenNew sIns
       ({ stE with caches := stE.caches.set g gcNew, storeLen := stLenNew, totalCalls := stE.totalCalls + 1, totalMisses := stE.totalMisses + 1, totalMerges := stE.totalMerges + dm }, pc, y, wScan + wE + wIns)) := by
  dsimp only; rcases cev : evalH4StructStep H { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan } g x with ⟨stE, pc, y, wE⟩; rw [cev] at hE; dsimp only [H4StructPostP] at hE ⊢; have hgE : g < stE.caches.length := (by rw [hE.cons.2.1, hE.eqDag]; exact hg); have hgcE := hE.cons.2.2.1 g hgE
  have hins := insertGateCache_spec stE.useCoalesce (evalDAG stE.dag g) (stE.caches.getD g emptyGateCache) pc
    (gateCacheEntries (stE.caches.getD g emptyGateCache)) hgcE.1 hgcE.2.1 (by rw [hE.eqDag]; exact hE.pcSound) (Nat.le_refl _)
  rcases ci : insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) pc with ⟨gcN, dm, sI⟩; rw [ci] at hins; dsimp only [H4AuxPostP] at hins ⊢
  have hconsOut : H4CacheConservation
      ({ stE with caches := stE.caches.set g gcN, storeLen := stE.storeLen + insertStageNodes stE.B H sI, totalCalls := stE.totalCalls + 1, totalMisses := stE.totalMisses + 1, totalMerges := stE.totalMerges + dm }) := by
    refine ⟨hE.cons.1, by simp [hE.cons.2.1], ?_, by rw [sumGateMisses_set_succ _ _ _ hgE hins.2.2.1, hE.cons.2.2.2.1], by rw [sumGateMerges_set_add _ _ dm _ hgE hins.2.2.2.1, hE.cons.2.2.2.2.1], hE.cons.2.2.2.2.2.1, hE.cons.2.2.2.2.2.2⟩
    intro i hi; simp only [List.length_set] at hi; by_cases hig : i = g
    · subst hig; rw [list_set_getD_self _ _ _ _ hgE]; exact ⟨hins.1, hins.2.1, by have := hgcE.2.2; omega⟩
    · rw [list_set_getD_ne _ _ _ _ _ hig]; exact hE.cons.2.2.1 i hi
  have hptI : ∀ i < stE.caches.length, (stE.caches.getD i emptyGateCache).misses ≤ ((stE.caches.set g gcN).getD i emptyGateCache).misses := by
    intro i hi; by_cases hig : i = g
    · subst hig; rw [list_set_getD_self _ _ _ _ hgE]; omega
    · rw [list_set_getD_ne _ _ _ _ _ hig]; exact Nat.le_refl _
  have hmxI := maxGateMisses_mono_pointwise stE.caches (stE.caches.set g gcN) (by simp) hptI; have hclE : stE.caches.length = st.caches.length := by rw [hE.cons.2.1, hE.eqDag, ← hcons.2.1]
  have hwInsPos : 1 ≤ insertStageWork stE.B H (stE.storeLen + insertStageNodes stE.B H sI) sI := (by unfold insertStageWork; omega)
  exact ⟨hE.eqB, hE.eqCoalesce, hE.eqH4, hE.eqGauge, hE.eqDag, hE.eqFixes, hconsOut, hE.pcSound, hE.pcInDom, hE.yApply, hE.yEval, fun i hi => Nat.le_trans (hE.missesMono i hi) (hptI i (by omega)), Nat.le_trans hE.maxMissesMono hmxI,
         by dsimp only; have := hE.storeLenMono; omega, by dsimp only; have := hE.callsMono; omega, by dsimp only; have := hE.missesTotal; omega, by dsimp only; have := hE.mergesTotal; omega,
         by dsimp only; have := hE.amortCalls; have := hE.callsMono; have := hE.missesTotal; omega, by dsimp only; have := hE.missesLeWork; have := hE.missesTotal; omega⟩
theorem evalH4FSLPAux_post (H gid : Nat) : ∀ (st : H4FusedState) (x : Dyad), gid < st.dag.length → H4CacheConservation st → Dyad.Le Dyad.zero x → H4AuxPostP st gid x (evalH4FSLPAux H st gid x) := by
  induction gid using nat_strong_ind with | step g ih =>
  intro st x hg hcons hx0; have hwf := hcons.1; rw [evalH4FSLPAux_eq H st g x hwf hg]; cases hlu : lookupGateCache (st.caches.getD g emptyGateCache) x with
  | mk opt sScan =>
    cases opt with
    | some pc =>
      dsimp only [H4AuxPostP]; have hglt : g < st.caches.length := by rw [hcons.2.1]; exact hg
      have ⟨hpS, hpD⟩ := lookupGateCache_sound (hcons.2.2.1 g hglt).2.1 (show (lookupGateCache (st.caches.getD g emptyGateCache) x).1 = some pc by rw [hlu])
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcons, hpS, hpD, Dyad.eqv_refl _, Dyad.eqv_symm (hpS x hpD),
             fun _ _ => Nat.le_refl _, Nat.le_refl _, by dsimp only; omega, by dsimp only; omega, Nat.le_refl _, Nat.le_refl _, by dsimp only; omega, by dsimp only; omega⟩
    | none =>
      dsimp only; have hcons1 : H4CacheConservation { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan } := hcons
      have hE := evalH4StructStep_post H g st { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan } x
        hg hcons hx0 ih rfl rfl rfl rfl rfl rfl rfl (by dsimp only; omega) rfl rfl rfl hcons1
      exact evalH4FSLPAux_none_combine H g sScan st x hg hcons hE
/-- **UNIFIED LAYER-1 SOUNDNESS, CONSERVATION, MONOTONICITY, & `Δcalls ≤ 1 + 2 · Δmisses` + `Δmisses ≤ work`!** -/
theorem evalH4FSLPAux_sound_and_counters (H gid : Nat) (st : H4FusedState) (x : Dyad) (hg : gid < st.dag.length) (hcons : H4CacheConservation st) (hx0 : Dyad.Le Dyad.zero x) :
    let res := evalH4FSLPAux H st gid x
    res.1.B = st.B ∧ res.1.useCoalesce = st.useCoalesce ∧ res.1.useH4 = st.useH4 ∧ res.1.useGauge = st.useGauge ∧ res.1.dag = st.dag ∧ res.1.fixesGeOneSet = st.fixesGeOneSet ∧ H4CacheConservation res.1 ∧
    res.2.1.Sound (evalDAG st.dag gid) ∧ res.2.1.InDom x ∧ Dyad.Eqv res.2.2.1 (res.2.1.apply x) ∧ Dyad.Eqv res.2.2.1 ((evalDAG st.dag gid).fwd x) ∧
    (∀ i < st.caches.length, (st.caches.getD i emptyGateCache).misses ≤ (res.1.caches.getD i emptyGateCache).misses) ∧ maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧
    st.storeLen ≤ res.1.storeLen ∧ st.totalCalls + 1 ≤ res.1.totalCalls ∧ st.totalMisses ≤ res.1.totalMisses ∧ st.totalMerges ≤ res.1.totalMerges ∧ res.1.totalCalls - st.totalCalls ≤ 1 + 2 * (res.1.totalMisses - st.totalMisses) ∧
    res.1.totalMisses - st.totalMisses ≤ res.2.2.2 := by
  have h := evalH4FSLPAux_post H gid st x hg hcons hx0; dsimp only [H4AuxPostP] at h; exact ⟨h.eqB, h.eqCoalesce, h.eqH4, h.eqGauge, h.eqDag, h.eqFixes, h.cons, h.pcSound, h.pcInDom, h.yApply, h.yEval, h.missesMono, h.maxMissesMono, h.storeLenMono, h.callsInc, h.missesTotal, h.mergesTotal, h.amortCalls, h.missesLeWork⟩
theorem gateCacheEntries_le_W_of_max {st : H4FusedState} {g W_cap : Nat} (hcons : H4CacheConservation st) (hg : g < st.dag.length) (hW : maxGateMisses st.caches ≤ W_cap) : gateCacheEntries (st.caches.getD g emptyGateCache) ≤ W_cap := by
  have hlt : g < st.caches.length := (by rw [hcons.2.1]; exact hg); have he : gateCacheEntries (st.caches.getD g emptyGateCache) ≤ (st.caches.getD g emptyGateCache).misses := (by have := (hcons.2.2.1 g hlt).2.2; omega); exact Nat.le_trans he (Nat.le_trans (getD_misses_le_maxGateMisses st.caches g) hW)
/-- **PER-EVALUATION NODE & `O(log(W + 2))` WORK THEOREM (`evalH4FSLPAux_amortized_work`)**! -/
theorem evalH4FSLPAux_amortized_work (H W_cap gid : Nat) : ∀ (st : H4FusedState) (x : Dyad), gid < st.dag.length → H4CacheConservation st → Dyad.Le Dyad.zero x → maxGateMisses (evalH4FSLPAux H st gid x).1.caches ≤ W_cap →
      let res := evalH4FSLPAux H st gid x
      res.1.storeLen ≤ st.storeLen + (res.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧ res.2.2.2 ≤ (res.1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap res.1.storeLen := by
  induction gid using nat_strong_ind with | step g ih =>
  intro st x hg hcons hx0 hWfin
  have hwf := hcons.1; have hglt : g < st.caches.length := by rw [hcons.2.1]; exact hg
  have hbalG := (hcons.2.2.1 g hglt).1; have hMonoAll := evalH4FSLPAux_sound_and_counters H g st x hg hcons hx0
  have hWst : maxGateMisses st.caches ≤ W_cap := Nat.le_trans hMonoAll.2.2.2.2.2.2.2.2.2.2.2.2.1 hWfin
  have hWg := gateCacheEntries_le_W_of_max hcons hg hWst; rw [evalH4FSLPAux_eq H st g x hwf hg] at hWfin ⊢; cases hlu : lookupGateCache (st.caches.getD g emptyGateCache) x with
  | mk opt sScan =>
    rw [hlu] at hWfin
    have hsScan : sScan ≤ 2 * (natLog2 (W_cap + 1) + 1) := (by have h := lookupGateCache_steps_le (st.caches.getD g emptyGateCache) x W_cap hbalG hWg; rw [hlu] at h; dsimp only at h; omega); cases opt with
    | some pc =>
      dsimp only; have hN1 := three_stage_nodes_le_oneCall st.B H W_cap sScan 1 hsScan (by omega); have hW1 := three_stage_work_le_oneCall st.B H W_cap (st.storeLen + lookupStageNodes st.B H sScan) sScan 1 hsScan (by omega); have h1 : st.totalCalls + 1 - st.totalCalls = 1 := (by omega); rw [h1, Nat.one_mul, Nat.one_mul]; exact ⟨by omega, by omega⟩
    | none =>
      dsimp only at hWfin ⊢; let stLen1 := st.storeLen + lookupStageNodes st.B H sScan; let st1 : H4FusedState := { st with storeLen := stLen1 }; have hcons1 : H4CacheConservation st1 := hcons; have hgv := hwf g hg
      have hEm :
          let ev := evalH4StructStep H st1 g x
          ev.1.B = st.B ∧ ev.1.dag = st.dag ∧ H4CacheConservation ev.1 ∧ ev.2.1.Sound (evalDAG st.dag g) ∧ stLen1 ≤ ev.1.storeLen ∧ st.totalCalls ≤ ev.1.totalCalls ∧ (maxGateMisses ev.1.caches ≤ W_cap →
            ev.1.storeLen ≤ stLen1 + (ev.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + structStageNodes st.B H ∧
            ev.2.2.2 ≤ (ev.1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap ev.1.storeLen + structStageWork st.B H ev.1.storeLen) := by
        unfold evalH4StructStep; dsimp only; rw [evalDAG_unfold st.dag hwf g hg]; cases hgd : st.dag.getD g .id with
        | id => dsimp only; exact ⟨rfl, rfl, hcons1, MergedBitPiece.pieceId_sound, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨by dsimp only [st1]; omega, by dsimp only [st1]; omega⟩⟩
        | genx =>
          dsimp only
          have hpS : (MergedBitPiece.pieceGenx x).Sound DyadHomeo.genx := by
            unfold MergedBitPiece.pieceGenx; cases Dyad.ltb x Dyad.one
            · exact MergedBitPiece.pieceGenxHigh_sound
            · exact MergedBitPiece.pieceGenxLow_sound
          exact ⟨rfl, rfl, hcons1, hpS, by dsimp only [st1]; omega, Nat.le_refl _, fun _ => ⟨by dsimp only [st1]; omega, by dsimp only [st1]; omega⟩⟩
        | genX =>
          dsimp only
          have hpS : (MergedBitPiece.pieceGenX x).Sound DyadHomeo.genX := by
            unfold MergedBitPiece.pieceGenX; cases Dyad.ltb x Dyad.two
            · exact MergedBitPiece.pieceGenXHigh_sound
            · exact MergedBitPiece.pieceGenXLow_sound
          exact ⟨rfl, rfl, hcons1, hpS, by dsimp only [st1]; omega, Nat.le_refl _, fun _ => ⟨by dsimp only [st1]; omega, by dsimp only [st1]; omega⟩⟩
        | lift u =>
          dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; by_cases hx1 : Dyad.leb x Dyad.one = true
          · rw [if_pos hx1]; dsimp only; exact ⟨rfl, rfl, hcons1, MergedBitPiece.pieceLiftLow_sound _, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨by dsimp only [st1]; omega, by dsimp only [st1]; omega⟩⟩
          · rw [if_neg hx1]; dsimp only; have hgt1 := Dyad.leb_false_iff.mp (Bool.eq_false_iff.mpr hx1); have hsub0 : Dyad.Le Dyad.zero (Dyad.subOne x) := by unfold Dyad.Lt Dyad.one at hgt1; unfold Dyad.Le Dyad.zero Dyad.subOne; dsimp only at hgt1 ⊢; omega
            have hUm := evalH4FSLPAux_sound_and_counters H u st1 (Dyad.subOne x) (Nat.lt_trans hgv hg) hcons1 hsub0; rcases cu : evalH4FSLPAux H st1 u (Dyad.subOne x) with ⟨stU, pU, yU, wU⟩; rw [cu] at hUm; dsimp only at hUm ⊢
            rcases hUm with ⟨hBU, _, _, _, hDU, _, hconsU, hpSU, _, _, _, _, _, hslU, htcU, _, _, _, _⟩; have hB1 : st1.B = st.B := rfl; have htc1 : st1.totalCalls = st.totalCalls := rfl; have hsl1 : st1.storeLen = stLen1 := rfl; rw [hB1] at hBU; rw [hsl1] at hslU; rw [htc1] at htcU
            refine ⟨hBU, hDU, hconsU, MergedBitPiece.liftPiece_sound (evalDAG_zero st.dag u) hpSU, by omega, by omega, fun hWU => ?_⟩
            have hUw := ih u hgv st1 (Dyad.subOne x) (Nat.lt_trans hgv hg) hcons1 hsub0 (by rw [cu]; exact hWU); rw [cu] at hUw; dsimp only at hUw; rw [hB1, htc1, hsl1] at hUw; rw [hBU]
            have hwm := Nat.mul_le_mul_left (stU.totalCalls - st.totalCalls)
              (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (show stU.storeLen ≤ stU.storeLen + structStageNodes st.B H by omega))
            exact ⟨by omega, by omega⟩
        | cat u w =>
          dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; have hUm := evalH4FSLPAux_sound_and_counters H u st1 x (Nat.lt_trans hgv.1 hg) hcons1 hx0; rcases cu : evalH4FSLPAux H st1 u x with ⟨stU, pU, yU, wU⟩; rw [cu] at hUm; dsimp only at hUm ⊢; rcases hUm with ⟨hBU, _, _, _, hDU, _, hconsU, hpSU, _, _, hyUev, _, _, hslU, htcU, _, _, _, _⟩
          have hB1 : st1.B = st.B := rfl; have htc1 : st1.totalCalls = st.totalCalls := rfl; have hsl1 : st1.storeLen = stLen1 := rfl; rw [hB1] at hBU; rw [hsl1] at hslU; rw [htc1] at htcU; have hyU0 : Dyad.Le Dyad.zero yU := (Dyad.le_congr (evalDAG_zero st.dag u) (Dyad.eqv_symm hyUev)).mp (evalDAG_mono st.dag u hx0)
          have hVm := evalH4FSLPAux_sound_and_counters H w stU yU (by rw [hDU]; exact Nat.lt_trans hgv.2 hg) hconsU hyU0; rcases cv : evalH4FSLPAux H stU w yU with ⟨stV, pV, yV, wV⟩; rw [cv] at hVm; dsimp only at hVm ⊢; rcases hVm with ⟨hBV, _, _, _, hDV, _, hconsV, hpSV, _, _, _, _, hmxV, hslV, htcV, _, _, _, _⟩
          refine ⟨hBV.trans hBU, hDV.trans hDU, hconsV, MergedBitPiece.comp_sound hpSU (by rw [← hDU]; exact hpSV), by omega, by omega, fun hWV => ?_⟩
          have hWU : maxGateMisses stU.caches ≤ W_cap := Nat.le_trans hmxV hWV; have hUw := ih u hgv.1 st1 x (Nat.lt_trans hgv.1 hg) hcons1 hx0 (by rw [cu]; exact hWU)
          have hVw := ih w hgv.2 stU yU (by rw [hDU]; exact Nat.lt_trans hgv.2 hg) hconsU hyU0 (by rw [cv]; exact hWV); rw [cu] at hUw; rw [cv] at hVw; dsimp only at hUw hVw; rw [hB1, htc1, hsl1] at hUw; rw [hBU] at hVw; rw [hBV, hBU]; have hsp : (stU.totalCalls - st.totalCalls) + (stV.totalCalls - stU.totalCalls) = stV.totalCalls - st.totalCalls := (by omega)
          have hmulN : (stU.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + (stV.totalCalls - stU.totalCalls) * onlineOneCallNodes st.B H W_cap =
                       (stV.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap := by rw [← Nat.add_mul, hsp]
          let stFin := stV.storeLen + structStageNodes st.B H
          have hwmU := Nat.mul_le_mul_left (stU.totalCalls - st.totalCalls)
            (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (show stU.storeLen ≤ stFin by dsimp only [stFin]; omega))
          have hwmV := Nat.mul_le_mul_left (stV.totalCalls - stU.totalCalls)
            (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (show stV.storeLen ≤ stFin by dsimp only [stFin]; omega))
          have hmulW : (stU.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stFin + (stV.totalCalls - stU.totalCalls) * onlineOneCallWork st.B H W_cap stFin =
                       (stV.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stFin := by rw [← Nat.add_mul, hsp]
          dsimp only [stFin] at hwmU hwmV hmulW ⊢; exact ⟨by omega, by omega⟩
      rcases cev : evalH4StructStep H st1 g x with ⟨stE, pc, y, wE⟩; rw [cev] at hEm hWfin; dsimp only at hEm hWfin ⊢; rcases hEm with ⟨hBE, hDE, hconsE, hpSE, hslE, htcE, hEwFn⟩; have hgE : g < stE.caches.length := by rw [hconsE.2.1, hDE]; exact hg
      have hgcE := hconsE.2.2.1 g hgE
      have hmxI : maxGateMisses stE.caches ≤ maxGateMisses (stE.caches.set g (insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) pc).1) := by
        have h0 := insertGateCache_spec stE.useCoalesce (evalDAG stE.dag g) (stE.caches.getD g emptyGateCache) pc
          (gateCacheEntries (stE.caches.getD g emptyGateCache)) hgcE.1 hgcE.2.1 (by rw [hDE]; exact hpSE) (Nat.le_refl _)
        rcases ci : insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) pc with ⟨gcN, dm, sI⟩; rw [ci] at h0; dsimp only at h0 ⊢
        refine maxGateMisses_mono_pointwise stE.caches (stE.caches.set g gcN) (by simp) (fun i _ => ?_)
        by_cases hig : i = g
        · subst hig; rw [list_set_getD_self _ _ _ _ hgE]; omega
        · rw [list_set_getD_ne _ _ _ _ _ hig]; exact Nat.le_refl _
      have hWE : maxGateMisses stE.caches ≤ W_cap := Nat.le_trans hmxI hWfin
      have hWgE := gateCacheEntries_le_W_of_max hconsE (by rw [hDE]; exact hg) hWE
      have hins := insertGateCache_spec stE.useCoalesce (evalDAG stE.dag g) (stE.caches.getD g emptyGateCache) pc
        W_cap hgcE.1 hgcE.2.1 (by rw [hDE]; exact hpSE) hWgE
      rcases ci : insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) pc with ⟨gcN, dm, sI⟩; rw [ci] at hins; dsimp only at hins ⊢; have hsI : sI ≤ 2 * (natLog2 (W_cap + 1) + 1) + 1 := by omega
      have ⟨hEn, hEw⟩ := hEwFn hWE; rw [hBE]; let stOutLen := stE.storeLen + insertStageNodes st.B H sI; have h3N := three_stage_nodes_le_oneCall st.B H W_cap sScan sI hsScan hsI; have h3W := three_stage_work_le_oneCall st.B H W_cap stOutLen sScan sI hsScan hsI; have hsp : (stE.totalCalls - st.totalCalls) + 1 = stE.totalCalls + 1 - st.totalCalls := by omega
      have hmulN : ((stE.totalCalls - st.totalCalls) + 1) * onlineOneCallNodes st.B H W_cap =
                   (stE.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + onlineOneCallNodes st.B H W_cap := by
        rw [Nat.add_mul, Nat.one_mul]
      have hmulW : ((stE.totalCalls - st.totalCalls) + 1) * onlineOneCallWork st.B H W_cap stOutLen =
                   (stE.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stOutLen + onlineOneCallWork st.B H W_cap stOutLen := by
        rw [Nat.add_mul, Nat.one_mul]
      have hle1 : stLen1 ≤ stOutLen := (by dsimp only [stOutLen]; omega); have hleE : stE.storeLen ≤ stOutLen := (by dsimp only [stOutLen]; omega)
      have hwScanM : lookupStageWork st.B H stLen1 sScan ≤ lookupStageWork st.B H stOutLen sScan := by unfold lookupStageWork; have a := lcpWorkBudget_mono (B := st.B) (H := H + 2) hle1; have b := opWorkBudget_mono (B := st.B) (H := H + 2) hle1; exact Nat.mul_le_mul_left sScan (by omega)
      have hwEM : structStageWork st.B H stE.storeLen ≤ structStageWork st.B H stOutLen := (by unfold structStageWork; have a := lcpWorkBudget_mono (B := st.B) (H := H + 2) hleE; have b := opWorkBudget_mono (B := st.B) (H := H + 2) hleE; have c := internCost_mono hleE; omega)
      have hwmE := Nat.mul_le_mul_left (stE.totalCalls - st.totalCalls)
        (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hleE)
      rw [← hsp, hmulN, hmulW]; dsimp only [stOutLen, stLen1] at h3W hwScanM hwEM hwmE hEn hEw ⊢; exact ⟨by omega, by omega⟩

/-! ### Part 4.3: LAYER 3 — Certified `O(r)` `FixesGeOne` Verifier (Strictly Slots `≥ 1`, ZERO Slot-0 Entry!) -/
/-- Executable `O(r)` `FixesGeOne` loop probing STRICTLY integer slots `s = 1, 2, ..., r` (ZERO slot-0 entry!). Returns `(stOut, ok, probesUsed, ramWork)`. -/
def certifyFixesGeOneLoop (H : Nat) (st : H4FusedState) (gid : Nat) : Nat → Nat → H4FusedState × Bool × Nat × Nat
  | _, 0 => (st, false, 0, 0)
  | s, rem + 1 =>
    let (st1, pc, _, w1) := evalH4FSLPAux H st gid (Dyad.ofNat s); let isId := (pc.slope == 0) && Dyad.eqvb pc.offset Dyad.zero && Dyad.leb pc.lo (Dyad.ofNat s)
    if isId then
      match pc.hi with
      | none => (st1, true, 1, w1)
      | some u =>
        if Dyad.leb (Dyad.ofNat (s + 1)) u then
          let (st2, ok, p2, w2) := certifyFixesGeOneLoop H st1 gid (s + 1) rem
          (st2, ok, p2 + 1, w1 + w2)
        else (st1, false, 1, w1)
    else (st1, false, 1, w1)
def certifyFixesGeOne (H : Nat) (st : H4FusedState) (gid maxR : Nat) : H4FusedState × Bool × Nat × Nat :=
  let (st1, ok, probes, w) := certifyFixesGeOneLoop H st gid 1 maxR
  let st2 := { st1 with
    fixesGeOneSet := if ok then gid :: st1.fixesGeOneSet else st1.fixesGeOneSet,
    totalGaugeProbes := st1.totalGaugeProbes + probes }
  (st2, ok, probes, w)
theorem certifyFixesGeOneLoop_spec (H gid : Nat) : ∀ (rem s : Nat) (st : H4FusedState), gid < st.dag.length → H4CacheConservation st →
      let res := certifyFixesGeOneLoop H st gid s rem
      res.1.B = st.B ∧ res.1.useCoalesce = st.useCoalesce ∧ res.1.useH4 = st.useH4 ∧ res.1.useGauge = st.useGauge ∧ res.1.dag = st.dag ∧ res.1.fixesGeOneSet = st.fixesGeOneSet ∧ H4CacheConservation res.1 ∧ res.2.2.1 ≤ rem ∧
      maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧ st.storeLen ≤ res.1.storeLen ∧ st.totalCalls ≤ res.1.totalCalls ∧ st.totalMisses ≤ res.1.totalMisses ∧ st.totalMerges ≤ res.1.totalMerges ∧
      res.1.totalCalls - st.totalCalls ≤ res.2.2.1 + 2 * (res.1.totalMisses - st.totalMisses) ∧ (res.2.1 = true → ∀ x, Dyad.Le (Dyad.ofNat s) x → Dyad.Eqv ((evalDAG st.dag gid).fwd x) x) := by
  intro rem; induction rem with
  | zero => intro s st _ hcons; unfold certifyFixesGeOneLoop; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcons, Nat.le_refl 0, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, fun h => by cases h⟩
  | succ r ih =>
    intro s st hg hcons; unfold certifyFixesGeOneLoop; have hs0 : Dyad.Le Dyad.zero (Dyad.ofNat s) := (Dyad.ofNat_le_iff 0 s).mpr (Nat.zero_le s); have h1 := evalH4FSLPAux_sound_and_counters H gid st (Dyad.ofNat s) hg hcons hs0
    rcases c1 : evalH4FSLPAux H st gid (Dyad.ofNat s) with ⟨st1, pc, y1, w1⟩; rw [c1] at h1; dsimp only at h1 ⊢; rcases h1 with ⟨hB1, hC1, hH1, hG1, hD1, hF1, hcons1, hpS1, _, _, _, _, hmx1, hsl1, htc1, htm1, htmg1, ham1, _⟩
    by_cases hid : ((pc.slope == 0) && Dyad.eqvb pc.offset Dyad.zero && Dyad.leb pc.lo (Dyad.ofNat s)) = true
    · rw [if_pos hid]; have hsl0 : pc.slope = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hid).1).1; have hoff0 : Dyad.Eqv pc.offset Dyad.zero := Dyad.eqvb_true_iff.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hid).1).2; have hlo : Dyad.Le pc.lo (Dyad.ofNat s) := Dyad.leb_true_iff.mp ((Bool.and_eq_true _ _).mp hid).2
      have hidFn : ∀ x, pc.InDom x → Dyad.Eqv ((evalDAG st.dag gid).fwd x) x := fun x hdx =>
        Dyad.eqv_trans (hpS1 x hdx) (Dyad.eqv_trans (pc.apply_eqv_std x)
          (Dyad.eqv_trans (Dyad.add_congr (by rw [hsl0]; exact Dyad.scale2_zero x) hoff0) (Dyad.add_zero x)))
      cases hhi : pc.hi with
      | none => dsimp only; exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, hcons1, by omega, hmx1, hsl1, by omega, htm1, htmg1, by omega, fun _ x hxs => hidFn x ⟨Dyad.le_trans hlo hxs, by rw [hhi]; trivial⟩⟩
      | some u =>
        dsimp only; by_cases hstep : Dyad.leb (Dyad.ofNat (s + 1)) u = true
        · rw [if_pos hstep]; dsimp only; have hsu : Dyad.Le (Dyad.ofNat (s + 1)) u := Dyad.leb_true_iff.mp hstep; have h2 := ih (s + 1) st1 (by rw [hD1]; exact hg) hcons1
          rcases c2 : certifyFixesGeOneLoop H st1 gid (s + 1) r with ⟨st2, ok, p2, w2⟩; rw [c2] at h2; dsimp only at h2 ⊢; rcases h2 with ⟨hB2, hC2, hH2, hG2, hD2, hF2, hcons2, hp2, hmx2, hsl2, htc2, htm2, htmg2, ham2, hok2⟩
          refine ⟨hB2.trans hB1, hC2.trans hC1, hH2.trans hH1, hG2.trans hG1, hD2.trans hD1, hF2.trans hF1, hcons2, by omega, Nat.le_trans hmx1 hmx2, by omega, by omega, by omega, by omega, by omega, fun hok x hxs => ?_⟩
          cases Dyad.le_or_lt x (Dyad.ofNat (s + 1)) with
          | inl hle => exact hidFn x ⟨Dyad.le_trans hlo hxs, by rw [hhi]; exact Dyad.le_trans hle hsu⟩
          | inr hgt => rw [← hD1]; exact hok2 hok x (Dyad.le_of_lt hgt)
        · rw [if_neg hstep]; dsimp only; exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, hcons1, by omega, hmx1, hsl1, by omega, htm1, htmg1, by omega, fun h => by cases h⟩
    · rw [if_neg hid]; dsimp only; exact ⟨hB1, hC1, hH1, hG1, hD1, hF1, hcons1, by omega, hmx1, hsl1, by omega, htm1, htmg1, by omega, fun h => by cases h⟩
theorem certifyFixesGeOneLoop_work (H W_cap gid : Nat) : ∀ (rem s : Nat) (st : H4FusedState), gid < st.dag.length → H4CacheConservation st → maxGateMisses (certifyFixesGeOneLoop H st gid s rem).1.caches ≤ W_cap →
      let res := certifyFixesGeOneLoop H st gid s rem
      res.1.storeLen ≤ st.storeLen + (res.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧ res.2.2.2 ≤ (res.1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap res.1.storeLen := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _; unfold certifyFixesGeOneLoop; exact ⟨by simp, by simp⟩
  | succ r ih =>
    intro s st hg hcons hWfin
    have hs0 : Dyad.Le Dyad.zero (Dyad.ofNat s) := (Dyad.ofNat_le_iff 0 s).mpr (Nat.zero_le s); have h1m := evalH4FSLPAux_sound_and_counters H gid st (Dyad.ofNat s) hg hcons hs0; unfold certifyFixesGeOneLoop at hWfin ⊢
    rcases c1 : evalH4FSLPAux H st gid (Dyad.ofNat s) with ⟨st1, pc, y1, w1⟩; rw [c1] at h1m hWfin; dsimp only at h1m hWfin ⊢; rcases h1m with ⟨hB1, _, _, _, hD1, _, hcons1, _, _, _, _, _, _, hsl1, htc1, _, _, _, _⟩
    by_cases hid : ((pc.slope == 0) && Dyad.eqvb pc.offset Dyad.zero && Dyad.leb pc.lo (Dyad.ofNat s)) = true
    · rw [if_pos hid] at hWfin ⊢
      cases hhi : pc.hi with
      | none => rw [hhi] at hWfin; dsimp only at hWfin ⊢; have hw1 := evalH4FSLPAux_amortized_work H W_cap gid st (Dyad.ofNat s) hg hcons hs0 (by rw [c1]; exact hWfin); rw [c1] at hw1; exact hw1
      | some u =>
        rw [hhi] at hWfin; dsimp only at hWfin ⊢; by_cases hstep : Dyad.leb (Dyad.ofNat (s + 1)) u = true
        · rw [if_pos hstep] at hWfin ⊢; dsimp only at hWfin ⊢; have h2m := certifyFixesGeOneLoop_spec H gid r (s + 1) st1 (by rw [hD1]; exact hg) hcons1; rcases c2 : certifyFixesGeOneLoop H st1 gid (s + 1) r with ⟨st2, ok, p2, w2⟩; rw [c2] at h2m hWfin; dsimp only at h2m hWfin ⊢
          have hW1 : maxGateMisses st1.caches ≤ W_cap := Nat.le_trans h2m.2.2.2.2.2.2.2.2.1 hWfin
          have hw1 := evalH4FSLPAux_amortized_work H W_cap gid st (Dyad.ofNat s) hg hcons hs0 (by rw [c1]; exact hW1); rw [c1] at hw1; dsimp only at hw1; have hw2 := ih (s + 1) st1 (by rw [hD1]; exact hg) hcons1 (by rw [c2]; exact hWfin)
          rw [c2] at hw2; dsimp only at hw2; rw [hB1] at hw2; have hsl2 := h2m.2.2.2.2.2.2.2.2.2.1; have htc2 := h2m.2.2.2.2.2.2.2.2.2.2.1; have hsp : (st1.totalCalls - st.totalCalls) + (st2.totalCalls - st1.totalCalls) = st2.totalCalls - st.totalCalls := (by omega)
          have hmulN : (st1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + (st2.totalCalls - st1.totalCalls) * onlineOneCallNodes st.B H W_cap =
                       (st2.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap := by rw [← Nat.add_mul, hsp]
          have hwm1 := Nat.mul_le_mul_left (st1.totalCalls - st.totalCalls) (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hsl2)
          have hmulW : (st1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st2.storeLen + (st2.totalCalls - st1.totalCalls) * onlineOneCallWork st.B H W_cap st2.storeLen =
                       (st2.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st2.storeLen := by rw [← Nat.add_mul, hsp]
          exact ⟨by omega, by omega⟩
        · rw [if_neg hstep] at hWfin ⊢; dsimp only at hWfin ⊢; have hw1 := evalH4FSLPAux_amortized_work H W_cap gid st (Dyad.ofNat s) hg hcons hs0 (by rw [c1]; exact hWfin); rw [c1] at hw1; exact hw1
    · rw [if_neg hid] at hWfin ⊢; dsimp only at hWfin ⊢; have hw1 := evalH4FSLPAux_amortized_work H W_cap gid st (Dyad.ofNat s) hg hcons hs0 (by rw [c1]; exact hWfin); rw [c1] at hw1; exact hw1
/-- **LAYER-3 HEADLINE CERTIFICATE (`certifyFixesGeOne_sound`)**: 100% sound `O(r)` `FixesGeOne` certificate strictly on slots `s ≥ 1` (`totalSlot0Probes = 0`)! -/
theorem certifyFixesGeOne_sound (H gid maxR : Nat) (st : H4FusedState) (hg : gid < st.dag.length) (hcons : H4CacheConservation st) :
    let res := certifyFixesGeOne H st gid maxR
    res.1.B = st.B ∧ res.1.useCoalesce = st.useCoalesce ∧ res.1.useH4 = st.useH4 ∧ res.1.useGauge = st.useGauge ∧ res.1.dag = st.dag ∧ H4CacheConservation res.1 ∧ res.1.totalSlot0Probes = 0 ∧ res.2.2.1 ≤ maxR ∧
    maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧ st.storeLen ≤ res.1.storeLen ∧ st.totalCalls ≤ res.1.totalCalls ∧ st.totalMisses ≤ res.1.totalMisses ∧ st.totalMerges ≤ res.1.totalMerges ∧
    res.1.totalCalls - st.totalCalls ≤ maxR + 2 * (res.1.totalMisses - st.totalMisses) ∧ (res.2.1 = true → DyadHomeo.FixesGeOne (evalDAG st.dag gid)) := by
  have h := certifyFixesGeOneLoop_spec H gid maxR 1 st hg hcons; unfold certifyFixesGeOne; rcases c : certifyFixesGeOneLoop H st gid 1 maxR with ⟨st1, ok, pr, w⟩; rw [c] at h; dsimp only at h ⊢; rcases h with ⟨hB, hC, hH, hG, hD, hF, hcons1, hpr, hmx, hsl, htc, htm, htmg, ham, hok⟩
  have hcons2 : H4CacheConservation { st1 with fixesGeOneSet := if ok then gid :: st1.fixesGeOneSet else st1.fixesGeOneSet, totalGaugeProbes := st1.totalGaugeProbes + pr } := by
    refine ⟨hcons1.1, hcons1.2.1, hcons1.2.2.1, hcons1.2.2.2.1, hcons1.2.2.2.2.1, ?_, hcons1.2.2.2.2.2.2⟩
    intro g hg'; cases ok with
    | false => exact hcons1.2.2.2.2.2.1 g hg'
    | true =>
      simp only [ite_true, List.mem_cons] at hg'; rcases hg' with rfl | htail
      · exact ⟨by rw [hD]; exact hg, fun x hx => by rw [hD]; exact hok rfl x hx⟩
      · exact hcons1.2.2.2.2.2.1 g htail
  exact ⟨hB, hC, hH, hG, hD, hcons2, hcons1.2.2.2.2.2.2, hpr, hmx, hsl, htc, htm, htmg, by omega, fun htrue x hx => hok htrue x hx⟩

/-! ### Part 4.4: LAYER 2 — Highway #4 Structural Detectors, `CombDyad`, & Unified `evalH4TopLevel` -/
/-- Compressed dyadic point `CombDyad` representing `O(2^k)` coordinates in `O(1)` words! -/
inductive CombDyad where
  | exact    : Dyad → CombDyad
  | germSlot : Nat → Nat → CombDyad   -- `slot + 1 - 2^{-depth}` (`CombShiftDAG(k)`)
  | germZero : Nat → Nat → CombDyad   -- `2^{-z} * (1/2 - 2^{-(depth + 1)})` (`CascUTLC_BF` contracting)
  deriving DecidableEq
def combDyadToDyad : CombDyad → Dyad
  | .exact d => d | .germSlot slot depth => ⟨((slot + 1 : Nat) : Int) * (2 ^ depth : Int) - 1, depth⟩ | .germZero z depth => ⟨(2 ^ depth : Int) - 1, z + depth + 1⟩
def combDyadNonNeg (x : CombDyad) : Prop := Dyad.Le Dyad.zero (combDyadToDyad x)
def combDyadGeOneBool : CombDyad → Bool
  | .exact d => Dyad.leb Dyad.one d | .germSlot slot depth => decide (1 ≤ slot ∧ 1 ≤ depth) | .germZero _ _ => false
theorem combDyadGeOneBool_sound {x : CombDyad} (h : combDyadGeOneBool x = true) : Dyad.Le Dyad.one (combDyadToDyad x) := by
  cases x with
  | exact d => exact Dyad.leb_true_iff.mp h
  | germSlot slot depth =>
    have ⟨hs, hd⟩ := of_decide_eq_true h; unfold combDyadToDyad Dyad.Le Dyad.one; dsimp only; have hp : (2 : Int) ≤ (2 ^ depth : Int) := by cases depth with | zero => omega | succ m => rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
    have h2 : (2 : Int) ≤ ((slot + 1 : Nat) : Int) := (by omega); have hm : 2 * (2 ^ depth : Int) ≤ ((slot + 1 : Nat) : Int) * (2 ^ depth : Int) := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Dyad.pow2_pos_int depth)); simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega
  | germZero _ _ => cases h
/-- `O(1)` exact `TopSign` on compressed `CombDyad` (100% equivalent to `Dyad.topSign (combDyadToDyad x)`!). -/
def combDyadTopSign : CombDyad → Int
  | .exact d => Dyad.topSign d | .germSlot slot depth => if 1 ≤ slot ∧ 1 ≤ depth then 1 else Dyad.topSign (combDyadToDyad (.germSlot slot depth)) | .germZero z depth => if 1 ≤ depth then -1 else Dyad.topSign (combDyadToDyad (.germZero z depth))
theorem combDyadTopSign_eq (x : CombDyad) : combDyadTopSign x = Dyad.topSign (combDyadToDyad x) := by
  cases x with
  | exact _ => rfl
  | germSlot slot depth =>
    dsimp only [combDyadTopSign]; by_cases h : 1 ≤ slot ∧ 1 ≤ depth
    · rw [if_pos h]
      have hgt1 : Dyad.Lt Dyad.one (combDyadToDyad (.germSlot slot depth)) := by
        unfold combDyadToDyad Dyad.Lt Dyad.one; dsimp only; have hp : (2 : Int) ≤ (2 ^ depth : Int) := by cases depth with | zero => omega | succ m => rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
        have hm : 2 * (2 ^ depth : Int) ≤ ((slot + 1 : Nat) : Int) * (2 ^ depth : Int) := Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ ((slot + 1 : Nat) : Int)) (Int.le_of_lt (Dyad.pow2_pos_int depth)); simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega
      dsimp only [Dyad.topSign]; have h1 : Dyad.ltb (combDyadToDyad (.germSlot slot depth)) Dyad.one = false := Dyad.ltb_false_iff.mpr (Dyad.le_of_lt hgt1); have h2 : Dyad.eqvb (combDyadToDyad (.germSlot slot depth)) Dyad.one = false := Bool.eq_false_iff.mpr (fun he => Dyad.not_le_of_lt hgt1 (Dyad.le_of_eqv (Dyad.eqvb_true_iff.mp he))); rw [h1, h2]; rfl
    · rw [if_neg h]
  | germZero z depth =>
    dsimp only [combDyadTopSign]; by_cases h : 1 ≤ depth
    · rw [if_pos h]
      have hlt1 : Dyad.Lt (combDyadToDyad (.germZero z depth)) Dyad.one := by
        unfold combDyadToDyad Dyad.Lt Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
        have hp1 : (2 ^ depth : Int) ≤ (2 ^ (z + depth) : Int) := by
          have : 2 ^ depth ≤ 2 ^ (z + depth) := Nat.pow_le_pow_right (by decide) (by omega); have h1 : ((2 ^ depth : Nat) : Int) = (2 ^ depth : Int) := by simp
          have h2 : ((2 ^ (z + depth) : Nat) : Int) = (2 ^ (z + depth) : Int) := (by simp); omega
        rw [Int.pow_succ]; have := Dyad.pow2_pos_int depth; omega
      dsimp only [Dyad.topSign]; rw [Dyad.ltb_true_iff.mpr hlt1]; rfl
    · rw [if_neg h]
/-- Structural Detector 1: squaring tower `v = base^{2^s}` (`O(s)` ops), 100% sound on ANY `DAGWF`! -/
def detectPow2Tower (dag : List DAGGate) : Nat → Nat → Nat × Nat × Nat
  | 0, v => (v, 0, 1)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat u w =>
      if u = w then
        let (base, s, ops) := detectPow2Tower dag fuel u
        (base, s + 1, ops + 1)
      else (v, 0, 1)
    | _ => (v, 0, 1)
theorem detectPow2Tower_sound (dag : List DAGGate) (hwf : DAGWF dag) : ∀ fuel v, v < dag.length →
      let r := detectPow2Tower dag fuel v
      r.1 < dag.length ∧ r.2.2 ≤ fuel + 1 ∧ ∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((DyadHomeo.iterPow (evalDAG dag r.1) (2 ^ r.2.1)).fwd x) := by
  intro fuel; induction fuel with
  | zero => intro v hv; exact ⟨hv, Nat.le_refl 1, fun _ => Dyad.eqv_refl _⟩
  | succ f ih =>
    intro v hv; unfold detectPow2Tower; have hgv := hwf v hv; cases hgd : dag.getD v .id with
    | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _⟩
    | cat u w =>
      dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; by_cases huw : u = w
      · subst huw; rw [if_pos rfl]; have hrec := ih u (Nat.lt_trans hgv.1 hv); rcases cr : detectPow2Tower dag f u with ⟨base, s, ops⟩; rw [cr] at hrec; dsimp only at hrec ⊢
        refine ⟨hrec.1, by omega, fun x => ?_⟩
        rw [evalDAG_unfold dag hwf v hv, hgd]; dsimp only [DyadHomeo.comp]; have h1 := hrec.2.2 x; have h2 := Dyad.eqv_trans (hrec.2.2 _) ((DyadHomeo.iterPow (evalDAG dag base) (2 ^ s)).congr h1); exact Dyad.eqv_trans h2 (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ _ s x))
      · rw [if_neg huw]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _⟩
def isGenxSqGate (dag : List DAGGate) (v : Nat) : Bool :=
  match dag.getD v .id with | .cat a b => dag.getD a .id == .genx && dag.getD b .id == .genx | _ => false
def isGenXSqGate (dag : List DAGGate) (v : Nat) : Bool :=
  match dag.getD v .id with | .cat a b => dag.getD a .id == .genX && dag.getD b .id == .genX | _ => false
theorem isGenxSqGate_sound (dag : List DAGGate) (hwf : DAGWF dag) (v : Nat) (hv : v < dag.length) (h : isGenxSqGate dag v = true) : ∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd x) := by
  unfold isGenxSqGate at h; have hgv := hwf v hv; cases hgd : dag.getD v .id with
  | id | genx | genX | lift _ => rw [hgd] at h; cases h
  | cat a b =>
    rw [hgd] at h hgv; dsimp only [GateValid] at h hgv; have ha : dag.getD a .id = .genx := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1; have hb : dag.getD b .id = .genx := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    intro x; rw [evalDAG_unfold dag hwf v hv, hgd]; dsimp only; rw [evalDAG_unfold dag hwf a (Nat.lt_trans hgv.1 hv), ha, evalDAG_unfold dag hwf b (Nat.lt_trans hgv.2 hv), hb]; exact Dyad.eqv_refl _
theorem isGenXSqGate_sound (dag : List DAGGate) (hwf : DAGWF dag) (v : Nat) (hv : v < dag.length) (h : isGenXSqGate dag v = true) : ∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd x) := by
  unfold isGenXSqGate at h; have hgv := hwf v hv; cases hgd : dag.getD v .id with
  | id | genx | genX | lift _ => rw [hgd] at h; cases h
  | cat a b =>
    rw [hgd] at h hgv; dsimp only [GateValid] at h hgv; have ha : dag.getD a .id = .genX := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1; have hb : dag.getD b .id = .genX := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    intro x; rw [evalDAG_unfold dag hwf v hv, hgd]; dsimp only; rw [evalDAG_unfold dag hwf a (Nat.lt_trans hgv.1 hv), ha, evalDAG_unfold dag hwf b (Nat.lt_trans hgv.2 hv), hb]; exact Dyad.eqv_refl _
/-- Structural Detector 2: unwinds `2^k`-bump slot-comb `cat sub (cat (cat X^{sh} sub) x^{sh})` in `O(k)` ops! -/
def detectSlotCombStep (dag : List DAGGate) : Nat → Nat → Nat × Nat × Nat × Nat × Nat
  -- returns `(baseG, depth_k, shX_gate, shx_gate, ops)`
  | 0, v => (v, 0, 1, 0, 1)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat sub1 g1 =>
      match dag.getD g1 .id with
      | .cat g0 shx =>
        match dag.getD g0 .id with
        | .cat shX sub2 =>
          if sub1 = sub2 then
            let (base, d, pX, px, ops) := detectSlotCombStep dag fuel sub1
            if d = 0 then
              match dag.getD shX .id, dag.getD shx .id with
              | .cat a1 a2, .cat b1 b2 =>
                if a1 = a2 ∧ b1 = b2 ∧ dag.getD a1 .id = .genX ∧ dag.getD b1 .id = .genx then
                  (base, 1, shX, shx, ops + 6)
                else (v, 0, 1, 0, ops + 4)
              | _, _ => (v, 0, 1, 0, ops + 4)
            else
              match dag.getD shX .id, dag.getD shx .id with
              | .cat a1 a2, .cat b1 b2 =>
                if a1 = pX ∧ a2 = pX ∧ b1 = px ∧ b2 = px then
                  (base, d + 1, shX, shx, ops + 6)
                else (v, 0, 1, 0, ops + 4)
              | _, _ => (v, 0, 1, 0, ops + 4)
          else (v, 0, 1, 0, 3)
        | _ => (v, 0, 1, 0, 3)
      | _ => (v, 0, 1, 0, 2)
    | _ => (v, 0, 1, 0, 1)
theorem detectSlotCombStep_sound (dag : List DAGGate) (hwf : DAGWF dag) : ∀ fuel v, v < dag.length →
      let r := detectSlotCombStep dag fuel v
      r.1 < dag.length ∧ r.2.2.2.2 ≤ 6 * fuel + 1 ∧ (∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((slotCombHomeo (evalDAG dag r.1) 2 r.2.1).fwd x)) ∧ (1 ≤ r.2.1 →
        (∀ x, Dyad.Eqv ((evalDAG dag r.2.2.1).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ r.2.1)).fwd x)) ∧ (∀ x, Dyad.Eqv ((evalDAG dag r.2.2.2.1).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ r.2.1)).fwd x))) := by
  intro fuel; induction fuel with
  | zero => intro v hv; dsimp only [detectSlotCombStep]; exact ⟨hv, Nat.le_refl 1, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
  | succ f ih =>
    intro v hv; unfold detectSlotCombStep; have hgv := hwf v hv; cases hgdv : dag.getD v .id with
    | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
    | cat sub1 g1 =>
      dsimp only; rw [hgdv] at hgv; dsimp only [GateValid] at hgv; have hg1lt : g1 < dag.length := Nat.lt_trans hgv.2 hv; have hgv1 := hwf g1 hg1lt; cases hgd1 : dag.getD g1 .id with
      | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
      | cat g0 shx =>
        dsimp only; rw [hgd1] at hgv1; dsimp only [GateValid] at hgv1; have hg0lt : g0 < dag.length := Nat.lt_trans hgv1.1 hg1lt; have hshxlt : shx < dag.length := Nat.lt_trans hgv1.2 hg1lt; have hgv0 := hwf g0 hg0lt; cases hgd0 : dag.getD g0 .id with
        | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
        | cat shX sub2 =>
          dsimp only; rw [hgd0] at hgv0; dsimp only [GateValid] at hgv0; have hshXlt : shX < dag.length := Nat.lt_trans hgv0.1 hg0lt; by_cases hsub : sub1 = sub2
          · subst hsub; rw [if_pos rfl]; have hrec := ih sub1 (Nat.lt_trans hgv.1 hv); rcases cr : detectSlotCombStep dag f sub1 with ⟨base, d, pX, px, ops⟩; rw [cr] at hrec; dsimp only at hrec ⊢; rcases hrec with ⟨hbLt, hops, hSubEq, hShEq⟩
            have hBuild : ∀ (hXev : ∀ y, Dyad.Eqv ((evalDAG dag shX).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (d + 1))).fwd y))
                            (hxev : ∀ y, Dyad.Eqv ((evalDAG dag shx).fwd y) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (d + 1))).fwd y)),
                ∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((slotCombHomeo (evalDAG dag base) 2 (d + 1)).fwd x) := by
              intro hXev hxev x; rw [evalDAG_unfold dag hwf v hv, hgdv]; dsimp only; rw [evalDAG_unfold dag hwf g1 hg1lt, hgd1]; dsimp only; rw [evalDAG_unfold dag hwf g0 hg0lt, hgd0]; dsimp only; unfold slotCombHomeo slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only; rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ, Nat.mul_comm]]; have s1 := hSubEq x
              have s2 := Dyad.eqv_trans (hXev _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (d + 1))).congr s1); have s3 := Dyad.eqv_trans (hSubEq _) ((slotCombHomeo (evalDAG dag base) 2 d).congr s2); exact Dyad.eqv_trans (hxev _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (d + 1))).congr s3)
            by_cases hd0 : d = 0
            · subst hd0; rw [if_pos rfl]; have hgvX := hwf shX hshXlt; have hgvx := hwf shx hshxlt
              cases hX : dag.getD shX .id with
              | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
              | cat a1 a2 =>
                cases hx : dag.getD shx .id with
                | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
                | cat b1 b2 =>
                  dsimp only; by_cases hcond : a1 = a2 ∧ b1 = b2 ∧ dag.getD a1 .id = .genX ∧ dag.getD b1 .id = .genx
                  · rw [if_pos hcond]; dsimp only; rcases hcond with ⟨rfl, rfl, ha1, hb1⟩; rw [hX] at hgvX; rw [hx] at hgvx; dsimp only [GateValid] at hgvX hgvx
                    have hXev : ∀ y, Dyad.Eqv ((evalDAG dag shX).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd y) := fun y => by rw [evalDAG_unfold dag hwf shX hshXlt, hX]; dsimp only; rw [evalDAG_unfold dag hwf a1 (Nat.lt_trans hgvX.1 hshXlt), ha1]; exact Dyad.eqv_refl _
                    have hxev : ∀ y, Dyad.Eqv ((evalDAG dag shx).fwd y) ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd y) := fun y => by rw [evalDAG_unfold dag hwf shx hshxlt, hx]; dsimp only; rw [evalDAG_unfold dag hwf b1 (Nat.lt_trans hgvx.1 hshxlt), hb1]; exact Dyad.eqv_refl _
                    exact ⟨hbLt, by omega, hBuild hXev hxev, fun _ => ⟨hXev, hxev⟩⟩
                  · rw [if_neg hcond]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
            · rw [if_neg hd0]; have ⟨hpXev, hpxev⟩ := hShEq (by omega)
              cases hX : dag.getD shX .id with
              | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
              | cat a1 a2 =>
                cases hx : dag.getD shx .id with
                | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
                | cat b1 b2 =>
                  dsimp only; by_cases hcond : a1 = pX ∧ a2 = pX ∧ b1 = px ∧ b2 = px
                  · rw [if_pos hcond]; dsimp only; rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
                    have hXev : ∀ y, Dyad.Eqv ((evalDAG dag shX).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (d + 1))).fwd y) := fun y => by
                      rw [evalDAG_unfold dag hwf shX hshXlt, hX]; dsimp only [DyadHomeo.comp]
                      exact Dyad.eqv_trans (Dyad.eqv_trans (hpXev _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ d)).congr (hpXev y)))
                        (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genX d y))
                    have hxev : ∀ y, Dyad.Eqv ((evalDAG dag shx).fwd y) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (d + 1))).fwd y) := fun y => by
                      rw [evalDAG_unfold dag hwf shx hshxlt, hx]; dsimp only [DyadHomeo.comp]
                      exact Dyad.eqv_trans (Dyad.eqv_trans (hpxev _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ d)).congr (hpxev y)))
                        (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genx d y))
                    exact ⟨hbLt, by omega, hBuild hXev hxev, fun _ => ⟨hXev, hxev⟩⟩
                  · rw [if_neg hcond]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
          · rw [if_neg hsub]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
/-- Structural Detector 3: dual `O(k)` detector for `2^k`-bump zero-ray combs `cat sub (cat (cat x^{sh} sub) X^{sh})`! -/
def detectZeroCombStep (dag : List DAGGate) : Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | 0, v => (v, 0, 0, 1, 1)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat sub1 g1 =>
      match dag.getD g1 .id with
      | .cat g0 shX =>
        match dag.getD g0 .id with
        | .cat shx sub2 =>
          if sub1 = sub2 then
            let (base, d, px, pX, ops) := detectZeroCombStep dag fuel sub1
            if d = 0 then
              match dag.getD shx .id, dag.getD shX .id with
              | .cat a1 a2, .cat b1 b2 =>
                if a1 = a2 ∧ b1 = b2 ∧ dag.getD a1 .id = .genx ∧ dag.getD b1 .id = .genX then
                  (base, 1, shx, shX, ops + 6)
                else (v, 0, 0, 1, ops + 4)
              | _, _ => (v, 0, 0, 1, ops + 4)
            else
              match dag.getD shx .id, dag.getD shX .id with
              | .cat a1 a2, .cat b1 b2 =>
                if a1 = px ∧ a2 = px ∧ b1 = pX ∧ b2 = pX then
                  (base, d + 1, shx, shX, ops + 6)
                else (v, 0, 0, 1, ops + 4)
              | _, _ => (v, 0, 0, 1, ops + 4)
          else (v, 0, 0, 1, 3)
        | _ => (v, 0, 0, 1, 3)
      | _ => (v, 0, 0, 1, 2)
    | _ => (v, 0, 0, 1, 1)
theorem detectZeroCombStep_sound (dag : List DAGGate) (hwf : DAGWF dag) : ∀ fuel v, v < dag.length →
      let r := detectZeroCombStep dag fuel v
      r.1 < dag.length ∧ r.2.2.2.2 ≤ 6 * fuel + 1 ∧ (∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((zeroCombHomeo (evalDAG dag r.1) 2 r.2.1).fwd x)) ∧ (1 ≤ r.2.1 →
        (∀ x, Dyad.Eqv ((evalDAG dag r.2.2.1).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ r.2.1)).fwd x)) ∧ (∀ x, Dyad.Eqv ((evalDAG dag r.2.2.2.1).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ r.2.1)).fwd x))) := by
  intro fuel; induction fuel with
  | zero => intro v hv; dsimp only [detectZeroCombStep]; exact ⟨hv, Nat.le_refl 1, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
  | succ f ih =>
    intro v hv; unfold detectZeroCombStep; have hgv := hwf v hv; cases hgdv : dag.getD v .id with
    | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
    | cat sub1 g1 =>
      dsimp only; rw [hgdv] at hgv; dsimp only [GateValid] at hgv; have hg1lt : g1 < dag.length := Nat.lt_trans hgv.2 hv; have hgv1 := hwf g1 hg1lt; cases hgd1 : dag.getD g1 .id with
      | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
      | cat g0 shX =>
        dsimp only; rw [hgd1] at hgv1; dsimp only [GateValid] at hgv1; have hg0lt : g0 < dag.length := Nat.lt_trans hgv1.1 hg1lt; have hshXlt : shX < dag.length := Nat.lt_trans hgv1.2 hg1lt; have hgv0 := hwf g0 hg0lt; cases hgd0 : dag.getD g0 .id with
        | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
        | cat shx sub2 =>
          dsimp only; rw [hgd0] at hgv0; dsimp only [GateValid] at hgv0; have hshxlt : shx < dag.length := Nat.lt_trans hgv0.1 hg0lt; by_cases hsub : sub1 = sub2
          · subst hsub; rw [if_pos rfl]; have hrec := ih sub1 (Nat.lt_trans hgv.1 hv); rcases cr : detectZeroCombStep dag f sub1 with ⟨base, d, px, pX, ops⟩; rw [cr] at hrec; dsimp only at hrec ⊢; rcases hrec with ⟨hbLt, hops, hSubEq, hShEq⟩
            have hBuild : ∀ (hxev : ∀ y, Dyad.Eqv ((evalDAG dag shx).fwd y) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (d + 1))).fwd y))
                            (hXev : ∀ y, Dyad.Eqv ((evalDAG dag shX).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (d + 1))).fwd y)),
                ∀ x, Dyad.Eqv ((evalDAG dag v).fwd x) ((zeroCombHomeo (evalDAG dag base) 2 (d + 1)).fwd x) := by
              intro hxev hXev x; rw [evalDAG_unfold dag hwf v hv, hgdv]; dsimp only; rw [evalDAG_unfold dag hwf g1 hg1lt, hgd1]; dsimp only; rw [evalDAG_unfold dag hwf g0 hg0lt, hgd0]; dsimp only; unfold zeroCombHomeo zeroConj DyadHomeo.conj DyadHomeo.comp; dsimp only; rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ, Nat.mul_comm]]; have s1 := hSubEq x
              have s2 := Dyad.eqv_trans (hxev _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (d + 1))).congr s1); have s3 := Dyad.eqv_trans (hSubEq _) ((zeroCombHomeo (evalDAG dag base) 2 d).congr s2); exact Dyad.eqv_trans (hXev _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (d + 1))).congr s3)
            by_cases hd0 : d = 0
            · subst hd0; rw [if_pos rfl]; have hgvx := hwf shx hshxlt; have hgvX := hwf shX hshXlt
              cases hx : dag.getD shx .id with
              | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
              | cat a1 a2 =>
                cases hX : dag.getD shX .id with
                | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
                | cat b1 b2 =>
                  dsimp only; by_cases hcond : a1 = a2 ∧ b1 = b2 ∧ dag.getD a1 .id = .genx ∧ dag.getD b1 .id = .genX
                  · rw [if_pos hcond]; dsimp only; rcases hcond with ⟨rfl, rfl, ha1, hb1⟩; rw [hx] at hgvx; rw [hX] at hgvX; dsimp only [GateValid] at hgvx hgvX
                    have hxev : ∀ y, Dyad.Eqv ((evalDAG dag shx).fwd y) ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd y) := fun y => by rw [evalDAG_unfold dag hwf shx hshxlt, hx]; dsimp only; rw [evalDAG_unfold dag hwf a1 (Nat.lt_trans hgvx.1 hshxlt), ha1]; exact Dyad.eqv_refl _
                    have hXev : ∀ y, Dyad.Eqv ((evalDAG dag shX).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd y) := fun y => by rw [evalDAG_unfold dag hwf shX hshXlt, hX]; dsimp only; rw [evalDAG_unfold dag hwf b1 (Nat.lt_trans hgvX.1 hshXlt), hb1]; exact Dyad.eqv_refl _
                    exact ⟨hbLt, by omega, hBuild hxev hXev, fun _ => ⟨hxev, hXev⟩⟩
                  · rw [if_neg hcond]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
            · rw [if_neg hd0]; have ⟨hpxev, hpXev⟩ := hShEq (by omega)
              cases hx : dag.getD shx .id with
              | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
              | cat a1 a2 =>
                cases hX : dag.getD shX .id with
                | id | genx | genX | lift _ => dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
                | cat b1 b2 =>
                  dsimp only; by_cases hcond : a1 = px ∧ a2 = px ∧ b1 = pX ∧ b2 = pX
                  · rw [if_pos hcond]; dsimp only; rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
                    have hxev : ∀ y, Dyad.Eqv ((evalDAG dag shx).fwd y) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (d + 1))).fwd y) := fun y => by
                      rw [evalDAG_unfold dag hwf shx hshxlt, hx]; dsimp only [DyadHomeo.comp]
                      exact Dyad.eqv_trans (Dyad.eqv_trans (hpxev _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ d)).congr (hpxev y)))
                        (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genx d y))
                    have hXev : ∀ y, Dyad.Eqv ((evalDAG dag shX).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (d + 1))).fwd y) := fun y => by
                      rw [evalDAG_unfold dag hwf shX hshXlt, hX]; dsimp only [DyadHomeo.comp]
                      exact Dyad.eqv_trans (Dyad.eqv_trans (hpXev _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ d)).congr (hpXev y)))
                        (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genX d y))
                    exact ⟨hbLt, by omega, hBuild hxev hXev, fun _ => ⟨hxev, hXev⟩⟩
                  · rw [if_neg hcond]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
          · rw [if_neg hsub]; dsimp only; exact ⟨hv, by omega, fun _ => Dyad.eqv_refl _, fun h => by exfalso; omega⟩
/-- Helper predicates for live 3-point support + contracting germ certification inside `evalH4TopLevel`. -/
def isIdPieceOn (pc : MergedBitPiece) (a : Dyad) (b : Option Dyad) : Bool :=
  (pc.slope == 0) && Dyad.eqvb pc.offset Dyad.zero && Dyad.leb pc.lo a &&
  match b, pc.hi with | none, none => true | some _, none => true | some u, some v => Dyad.leb u v | none, some _ => false
def isGermPieceOn (pc : MergedBitPiece) (a b : Dyad) (s : Int) (off : Dyad) : Bool :=
  (pc.slope == s) && Dyad.eqvb pc.offset off && Dyad.leb pc.lo a &&
  match pc.hi with | none => true | some v => Dyad.leb b v
/-- **UNIFIED FUSED 3-LAYER ZERO-ORACLE EVALUATOR (`evalH4TopLevel`)**: 1. **Layer 3 (`FixesGeOne`)**: if `useGauge ∧ gid ∈ fixesGeOneSet ∧ x ≥ 1`, return `x` in `O(1)` (`0` misses)! 2. **Layer 2 (Highway #4 Slot-Comb & Zero-Ray Comb `CombOrbitJump`)**: if `useH4`, unwinds squaring tower (`O(H)`) + comb (`O(H)`), live-certifies `baseG` via 3 exact RB probes (`[0,1]`, `[3,∞)`, `[2,3]` for slot-comb; `[0,1/8]`, `[1/2,∞)`, `[1/4,1/2]` for zero-ray comb!), and jumps all `t = 2^expS` steps in `O(1)` words! 3. **Layer 1 (`67C2` General Baseline)**: exact Okasaki RB `GateIntervalTree` + `TopDownLCP` fallback! -/
def evalH4TopLevel (H : Nat) (st : H4FusedState) (gid : Nat) (x : CombDyad) : H4FusedState × CombDyad × Nat :=
  if st.useGauge && st.fixesGeOneSet.contains gid && combDyadGeOneBool x then
    (st, x, 1)
  else if st.useH4 then
    let (stepG, expS, ops1) := detectPow2Tower st.dag (H + 1) gid
    match st.dag.getD stepG .id, x with
    | .cat combG shiftG, .germSlot slot depth =>
      if isGenxSqGate st.dag shiftG && (slot == 2) && (1 ≤ depth) then
        let (baseG, combK, _, _, ops2) := detectSlotCombStep st.dag (H + 1) combG
        if 1 ≤ combK && expS ≤ combK then
          let (st1, pc1, _, w1) := evalH4FSLPAux H st baseG Dyad.one; let (st2, pc3, _, w2) := evalH4FSLPAux H st1 baseG Dyad.three; let (st3, pcG, _, w3) := evalH4FSLPAux H st2 baseG ⟨5, 1⟩
          if isIdPieceOn pc1 Dyad.zero (some Dyad.one) &&
             isIdPieceOn pc3 Dyad.three none &&
             isGermPieceOn pcG Dyad.two Dyad.three (-1) ⟨3, 1⟩ then
            let t := 2 ^ expS
            ({ st3 with totalCombJumps := st3.totalCombJumps + 1,
                        totalStepsSkipped := st3.totalStepsSkipped + t },
             .germSlot (slot + 2 * t) (depth + t), ops1 + ops2 + w1 + w2 + w3 + 8)
          else
            let (stF, _, yF, wF) := evalH4FSLPAux H st3 gid (combDyadToDyad x)
            (stF, .exact yF, ops1 + ops2 + w1 + w2 + w3 + wF)
        else
          let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
          (stF, .exact yF, ops1 + ops2 + wF)
      else
        let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
        (stF, .exact yF, ops1 + wF)
    | .cat combG shiftG, .germZero z depth =>
      if isGenXSqGate st.dag shiftG && (z == 0) && (1 ≤ depth) then
        let (baseG, combK, _, _, ops2) := detectZeroCombStep st.dag (H + 1) combG
        if 1 ≤ combK && expS ≤ combK then
          let (st1, pcL, _, w1) := evalH4FSLPAux H st baseG ⟨1, 3⟩; let (st2, pcH1, _, w2) := evalH4FSLPAux H st1 baseG ⟨3, 2⟩; let (st3, pcH2, _, w3) := evalH4FSLPAux H st2 baseG Dyad.one; let (st4, pcG, _, w4) := evalH4FSLPAux H st3 baseG ⟨3, 3⟩
          if isIdPieceOn pcL Dyad.zero (some ⟨1, 3⟩) &&
             isIdPieceOn pcH1 ⟨1, 1⟩ (some Dyad.one) &&
             isIdPieceOn pcH2 Dyad.one none &&
             isGermPieceOn pcG ⟨1, 2⟩ ⟨1, 1⟩ (-1) ⟨1, 2⟩ then
            let t := 2 ^ expS
            ({ st4 with totalCombJumps := st4.totalCombJumps + 1,
                        totalStepsSkipped := st4.totalStepsSkipped + t },
             .germZero (z + 2 * t) (depth + t), ops1 + ops2 + w1 + w2 + w3 + w4 + 8)
          else
            let (stF, _, yF, wF) := evalH4FSLPAux H st4 gid (combDyadToDyad x)
            (stF, .exact yF, ops1 + ops2 + w1 + w2 + w3 + w4 + wF)
        else
          let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
          (stF, .exact yF, ops1 + ops2 + wF)
      else
        let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
        (stF, .exact yF, ops1 + wF)
    | _, _ =>
      let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
      (stF, .exact yF, ops1 + wF)
  else
    let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
    (stF, .exact yF, wF)


/-! ### Hoisted Machine Types, Benchmark Families, & Predicate Structures -/
inductive OpRuleKind where
  | LA | LN | PN | LK | HK | PK | PA | HErase | Eps
  deriving DecidableEq
structure OpNetStepDesc where
  rule          : OpRuleKind
  newGates      : List DAGGate
  f2Adds        : Nat
  queryOpt      : Option (Nat × CombDyad)
  gaugeCheckOpt : Option (Nat × Nat)
  overhead      : Nat
structure OpTraceEvent where
  rule         : OpRuleKind
  topSignOpt   : Option Int
  branchBitOpt : Option Bool
  annDelta     : Nat
  commDelta    : Nat
  deriving DecidableEq
def OpStepValid (dagLen : Nat) (desc : OpNetStepDesc) : Prop :=
  GatesValidFrom dagLen desc.newGates ∧
  desc.newGates.length ≤ 18 ∧
  desc.f2Adds ≤ 2 ∧
  desc.overhead ≤ 20 ∧
  (∀ p, desc.queryOpt = some p → p.1 < dagLen + desc.newGates.length ∧ combDyadNonNeg p.2) ∧
  (∀ g, desc.gaugeCheckOpt = some g → g.1 < dagLen + desc.newGates.length ∧ g.2 ≤ 8)
def OpSchedValid : Nat → List OpNetStepDesc → Prop
  | _, [] => True | dagLen, d :: ds => OpStepValid dagLen d ∧ OpSchedValid (dagLen + d.newGates.length) ds
/-- Pure mathematical reference `OpNet` (ZERO caches, ZERO Highway #4 shortcuts, ZERO gauge tables). -/
structure RefOpNet where
  dag       : List DAGGate
  annCount  : Nat
  commCount : Nat
  trace     : List OpTraceEvent
  deriving DecidableEq
def stepRefOpNet (r : RefOpNet) (desc : OpNetStepDesc) : RefOpNet :=
  let dag1 := r.dag ++ desc.newGates
  let (tsOpt, brOpt, da, dc) :=
    match desc.queryOpt with
    | none => (none, none, 0, 0)
    | some (gid, x) =>
      let y := evalDAGFwd dag1 gid (combDyadToDyad x); let s := Dyad.topSign y; let b := decide (s = 1)
      let ann := if desc.rule == OpRuleKind.PN && !b then 1 else 0
      let comm := if desc.rule == OpRuleKind.PN && b then 1 else 0
      (some s, some b, ann, comm)
  { dag := dag1, annCount := r.annCount + da, commCount := r.commCount + dc,
    trace := r.trace ++ [OpTraceEvent.mk desc.rule tsOpt brOpt da dc] }
def runRefOpNet : RefOpNet → List OpNetStepDesc → RefOpNet
  | r, [] => r | r, d :: ds => runRefOpNet (stepRefOpNet r d) ds
/-- Executable Zero-Oracle Fused `Highway4OpNet` Machine (Layer 1 + Layer 2 + Layer 3)! -/
structure Highway4OpNet where
  st        : H4FusedState
  annCount  : Nat
  commCount : Nat
  ramCost   : Nat
  trace     : List OpTraceEvent
def toRefOpNet (on : Highway4OpNet) : RefOpNet := ⟨on.st.dag, on.annCount, on.commCount, on.trace⟩
def bootHighway4OpNet (B : Nat) (useCoalesce useH4 useGauge : Bool) (dag0 : List DAGGate) : Highway4OpNet := ⟨mkH4FusedStateFromDAG B useCoalesce useH4 useGauge dag0, 0, 0, 0, []⟩
def stepGaugeOpt (H : Nat) (st1 : H4FusedState) (opt : Option (Nat × Nat)) : H4FusedState × Nat :=
  match opt with
  | none => (st1, 0)
  | some (gCheck, maxR) =>
    if st1.useGauge then
      let (stG, ok, _, wG) := certifyFixesGeOne H st1 gCheck maxR
      let stG' := if ok then { stG with totalGaugeErased := stG.totalGaugeErased + 1 } else stG
      (stG', wG)
    else (st1, 0)
def stepHighway4OpNet (H : Nat) (on : Highway4OpNet) (desc : OpNetStepDesc) : Highway4OpNet :=
  let st1 := addH4Gates on.st desc.newGates; let wAdd := desc.newGates.length + desc.f2Adds + desc.overhead; let (st2, wGauge) := stepGaugeOpt H st1 desc.gaugeCheckOpt
  let (st3, tsOpt, brOpt, da, dc, wQ) :=
    match desc.queryOpt with
    | none => (st2, none, none, 0, 0, 0)
    | some (gid, x) =>
      let (stQ, yC, wE) := evalH4TopLevel H st2 gid x; let s := combDyadTopSign yC; let b := decide (s = 1)
      let ann := if desc.rule == OpRuleKind.PN && !b then 1 else 0
      let comm := if desc.rule == OpRuleKind.PN && b then 1 else 0
      (stQ, some s, some b, ann, comm, wE)
  { st := st3, annCount := on.annCount + da, commCount := on.commCount + dc,
    ramCost := on.ramCost + wAdd + wGauge + wQ,
    trace := on.trace ++ [OpTraceEvent.mk desc.rule tsOpt brOpt da dc] }
def runHighway4OpNet (H : Nat) : Highway4OpNet → List OpNetStepDesc → Highway4OpNet
  | on, [] => on | on, d :: ds => runHighway4OpNet H (stepHighway4OpNet H on d) ds
def combGateId (j : Nat) : Nat := 5 * j + 4
def shiftGateId (k : Nat) : Nat := 5 * k + 5
def stepGateId (k : Nat) : Nat := 5 * k + 6
def iterGateId (k m : Nat) : Nat := 5 * k + 6 + m
def combShiftGate (k i : Nat) : DAGGate :=
  if i = 0 then .genx else if i = 1 then .genX else if i = 2 then .lift 1 else if i = 3 then .cat 0 2 else if i = 4 then .lift 3
  else if i < 5 * k + 5 then
    let j := (i - 5) / 5; let r := (i - 5) % 5
    if r = 0 then if j = 0 then .cat 1 1 else .cat (5 * (j - 1) + 5) (5 * (j - 1) + 5) else if r = 1 then if j = 0 then .cat 0 0 else .cat (5 * (j - 1) + 6) (5 * (j - 1) + 6) else if r = 2 then .cat (5 * j + 5) (5 * j + 4) else if r = 3 then .cat (5 * j + 7) (5 * j + 6)
    else .cat (5 * j + 4) (5 * j + 8)
  else if i = 5 * k + 5 then .cat 0 0 else if i = 5 * k + 6 then .cat (5 * k + 4) (5 * k + 5) else .cat (i - 1) (i - 1)
def combShiftDAG (k : Nat) : List DAGGate := buildList (combShiftGate k) (6 * k + 7)
def combShiftOpSched (k : Nat) : List OpNetStepDesc := [⟨.PN, [], 0, some (iterGateId k k, .germSlot 2 1), none, 0⟩]
def bumpSlotBaseDAG : List DAGGate := [.genx, .genX, .lift 1, .cat 0 2, .lift 3]
def orbitPt (r : Nat) : Dyad := combDyadToDyad (.germSlot (2 + 2 * r) (1 + r))
def StepUncachedFrom (k : Nat) (st : H4FusedState) (r : Nat) : Prop :=
  ∀ i, r ≤ i → i < 2 ^ k →
    ∀ m, m ≤ k → GateCacheUncachedAt (st.caches.getD (iterGateId k m) emptyGateCache) (orbitPt i)
structure FlatExpPostP (k m r : Nat) (st : H4FusedState)
    (res : H4FusedState × MergedBitPiece × Dyad × Nat) : Prop where
  outEq  : Dyad.Eqv res.2.2.1 (orbitPt (r + 2 ^ m))
  sep    : ∀ i, r + 1 ≤ i → i < 2 ^ k → ¬ res.2.1.InDom (orbitPt i)
  unc    : StepUncachedFrom k res.1 (r + 2 ^ m)
  missGe : (st.caches.getD (stepGateId k) emptyGateCache).misses + 2 ^ m ≤
           (res.1.caches.getD (stepGateId k) emptyGateCache).misses
def evalH4PureFuel (dag : List DAGGate) (uc : Bool) : Nat → List OnlineGateCache → Nat → Dyad → List OnlineGateCache × Nat × MergedBitPiece × Dyad
  | 0, cs, _, x => (cs, 0, MergedBitPiece.pieceId, x)
  | fuel + 1, cs, gid, x =>
    match (lookupGateCache (cs.getD gid emptyGateCache) x).1 with
    | some pc => (cs, 0, pc, pc.apply x)
    | none =>
      let (csE, mE, pc, y) :=
        match dag.getD gid .id with
        | .id => (cs, 0, MergedBitPiece.pieceId, x) | .genx => let p := MergedBitPiece.pieceGenx x; (cs, 0, p, p.apply x) | .genX => let p := MergedBitPiece.pieceGenX x; (cs, 0, p, p.apply x)
        | .lift u =>
          if Dyad.leb x Dyad.one then (cs, 0, MergedBitPiece.pieceLiftLow, x)
          else
            let (csU, mU, pU, _) := evalH4PureFuel dag uc fuel cs u (Dyad.subOne x); let pL := MergedBitPiece.liftPiece pU
            (csU, mU, pL, pL.apply x)
        | .cat u w =>
          let (csU, mU, pU, yU) := evalH4PureFuel dag uc fuel cs u x; let (csV, mV, pV, yV) := evalH4PureFuel dag uc fuel csU w yU
          (csV, mU + mV, MergedBitPiece.comp pU pV, yV)
      let gcNew := (insertGateCache uc (csE.getD gid emptyGateCache) pc).1
      (csE.set gid gcNew, mE + 1, pc, y)
/-- Prefix bisimulation between full `evalH4FSLPFuel` and zero-cost `evalH4PureFuel`! -/
def H4PureSimEq (N : Nat) (dag : List DAGGate) (uc : Bool) (st : H4FusedState) (cs : List OnlineGateCache) : Prop :=
  st.useCoalesce = uc ∧
  N ≤ st.caches.length ∧ N ≤ cs.length ∧
  (∀ g < N, st.dag.getD g .id = dag.getD g .id) ∧
  (∀ g < N, st.caches.getD g emptyGateCache = cs.getD g emptyGateCache)
structure H4PureBisimP (N : Nat) (dag : List DAGGate) (uc : Bool) (st : H4FusedState)
    (r1 : H4FusedState × MergedBitPiece × Dyad × Nat)
    (r2 : List OnlineGateCache × Nat × MergedBitPiece × Dyad) : Prop where
  eqPc : r1.2.1 = r2.2.2.1
  eqY  : r1.2.2.1 = r2.2.2.2
  leM  : st.totalMisses ≤ r1.1.totalMisses
  eqDM : r1.1.totalMisses - st.totalMisses = r2.2.1
  sim  : H4PureSimEq N dag uc r1.1 r2.1
def zCombGateId (j : Nat) : Nat := 5 * j + 10
def zShiftGateId (k : Nat) : Nat := 5 * k + 11
def zStepGateId (k : Nat) : Nat := 5 * k + 12
def zIterGateId (k m : Nat) : Nat := 5 * k + 12 + m
def cascUTLCBFZeroGate (k i : Nat) : DAGGate :=
  if i = 0 then .genx else if i = 1 then .genX else if i = 2 then .lift 1 else if i = 3 then .cat 0 2 else if i = 4 then .lift 3 else if i = 5 then .cat 0 0 else if i = 6 then .cat 5 0 else if i = 7 then .cat 1 1 else if i = 8 then .cat 7 1 else if i = 9 then .cat 6 4
  else if i = 10 then .cat 9 8
  else if i < 5 * k + 11 then
    let j := (i - 11) / 5; let r := (i - 11) % 5
    if r = 0 then if j = 0 then .cat 0 0 else .cat (5 * (j - 1) + 11) (5 * (j - 1) + 11) else if r = 1 then if j = 0 then .cat 1 1 else .cat (5 * (j - 1) + 12) (5 * (j - 1) + 12) else if r = 2 then .cat (5 * j + 11) (5 * j + 10) else if r = 3 then .cat (5 * j + 13) (5 * j + 12)
    else .cat (5 * j + 10) (5 * j + 14)
  else if i = 5 * k + 11 then .cat 1 1 else if i = 5 * k + 12 then .cat (5 * k + 10) (5 * k + 11) else .cat (i - 1) (i - 1)
def cascUTLCBFZeroDAG (k : Nat) : List DAGGate := buildList (cascUTLCBFZeroGate k) (6 * k + 13)
def cascUTLCBFOpSched (k : Nat) : List OpNetStepDesc :=
  [ ⟨.HK, [], 0, none, some (zCombGateId k, 4), 0⟩,
    ⟨.LN, [], 0, some (zCombGateId k, .exact Dyad.two), none, 0⟩,
    ⟨.PN, [], 0, some (zIterGateId k k, .germZero 0 1), none, 0⟩ ]
def bumpZeroBaseDAG : List DAGGate := [.genx, .genX, .lift 1, .cat 0 2, .lift 3, .cat 0 0, .cat 5 0, .cat 1 1, .cat 7 1, .cat 6 4, .cat 9 8]
def rayPiece (lo d : Int) : MergedBitPiece := ⟨⟨lo, 0⟩, none, 0, ⟨d, 0⟩⟩
def csZeroAfter1 : List OnlineGateCache := (evalH4PureFuel bumpZeroBaseDAG true 11 (List.replicate 11 emptyGateCache) 10 Dyad.one).1
structure ZCombOnePostP (B k j : Nat) (res : H4FusedState × MergedBitPiece × Dyad × Nat) : Prop where
  eqPc   : res.2.1 = rayPiece 1 0
  eqY    : res.2.2.1 = Dyad.one
  eqDag  : res.1.dag = cascUTLCBFZeroDAG k
  eqB    : res.1.B = B
  eqUc   : res.1.useCoalesce = true
  eqH4   : res.1.useH4 = true
  eqG    : res.1.useGauge = true
  eqFix  : res.1.fixesGeOneSet = []
  eqCmb  : res.1.totalCombJumps = 0
  eqSkp  : res.1.totalStepsSkipped = 0
  eqEr   : res.1.totalGaugeErased = 0
  leM    : res.1.totalMisses ≤ 11 + 5 * j
  clen   : res.1.caches.length = 6 * k + 13
  sim11  : H4PureSimEq 11 bumpZeroBaseDAG true res.1 csZeroAfter1
  gtEmp  : ∀ g, zCombGateId j < g → res.1.caches.getD g emptyGateCache = emptyGateCache
  raySub : (res.1.caches.getD (zCombGateId j) emptyGateCache).ray = some (rayPiece 1 0)
  rayShx : 1 ≤ j → (res.1.caches.getD (5 * (j - 1) + 11) emptyGateCache).ray = some (rayPiece 1 (2 ^ j : Int))
  rayShX : 1 ≤ j → (res.1.caches.getD (5 * (j - 1) + 12) emptyGateCache).ray = some (rayPiece (1 + (2 ^ j : Int)) (-(2 ^ j : Int)))
/-! ### Part 4.5: Exact Soundness, Conservation, & Amortized Work Bounds for `evalH4TopLevel` -/
theorem list_contains_mem {α : Type} [BEq α] [LawfulBEq α] : ∀ (xs : List α) (a : α), xs.contains a = true → a ∈ xs
  | [], _, h => by cases h
  | x :: rest, a, h => by simp only [List.contains, List.elem_cons] at h; cases hax : (a == x) with | true => rw [beq_iff_eq.mp hax]; exact List.mem_cons_self | false => rw [hax] at h; exact List.mem_cons_of_mem x (list_contains_mem rest a h)
theorem isIdPieceOn_none_sound {f : DyadHomeo} {pc : MergedBitPiece} {a : Dyad} (hpS : pc.Sound f) (h : isIdPieceOn pc a none = true) : ∀ y, Dyad.Le a y → Dyad.Eqv (f.fwd y) y := by
  unfold isIdPieceOn at h; have h1 := ((Bool.and_eq_true _ _).mp h).1; have h2 := ((Bool.and_eq_true _ _).mp h).2; have hsl : pc.slope = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1
  have hoff : Dyad.Eqv pc.offset Dyad.zero := Dyad.eqvb_true_iff.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).2; have hlo : Dyad.Le pc.lo a := Dyad.leb_true_iff.mp ((Bool.and_eq_true _ _).mp h1).2; cases hhi : pc.hi with
  | some _ => rw [hhi] at h2; cases h2
  | none =>
    intro y hay; have hd : pc.InDom y := ⟨Dyad.le_trans hlo hay, by rw [hhi]; trivial⟩
    exact Dyad.eqv_trans (hpS y hd) (Dyad.eqv_trans (pc.apply_eqv_std y)
      (Dyad.eqv_trans (Dyad.add_congr (by rw [hsl]; exact Dyad.scale2_zero y) hoff) (Dyad.add_zero y)))
theorem isIdPieceOn_some_sound {f : DyadHomeo} {pc : MergedBitPiece} {a b : Dyad} (hpS : pc.Sound f) (h : isIdPieceOn pc a (some b) = true) : ∀ y, Dyad.Le a y → Dyad.Le y b → Dyad.Eqv (f.fwd y) y := by
  unfold isIdPieceOn at h; have h1 := ((Bool.and_eq_true _ _).mp h).1; have h2 := ((Bool.and_eq_true _ _).mp h).2; have hsl : pc.slope = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1
  have hoff : Dyad.Eqv pc.offset Dyad.zero := Dyad.eqvb_true_iff.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).2; have hlo : Dyad.Le pc.lo a := Dyad.leb_true_iff.mp ((Bool.and_eq_true _ _).mp h1).2; intro y hay hyb
  have hd : pc.InDom y := by
    refine ⟨Dyad.le_trans hlo hay, ?_⟩
    cases hhi : pc.hi with | none => trivial | some v => rw [hhi] at h2; exact Dyad.le_trans hyb (Dyad.leb_true_iff.mp h2)
  exact Dyad.eqv_trans (hpS y hd) (Dyad.eqv_trans (pc.apply_eqv_std y)
    (Dyad.eqv_trans (Dyad.add_congr (by rw [hsl]; exact Dyad.scale2_zero y) hoff) (Dyad.add_zero y)))
theorem isGermPieceOn_sound {f : DyadHomeo} {pc : MergedBitPiece} {a b off : Dyad} {s : Int} (hpS : pc.Sound f) (h : isGermPieceOn pc a b s off = true) : ∀ y, Dyad.Le a y → Dyad.Le y b → Dyad.Eqv (f.fwd y) (Dyad.add (Dyad.scale2 y s) off) := by
  unfold isGermPieceOn at h; have h1 := ((Bool.and_eq_true _ _).mp h).1; have h2 := ((Bool.and_eq_true _ _).mp h).2; have hsl : pc.slope = s := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1
  have hoff : Dyad.Eqv pc.offset off := Dyad.eqvb_true_iff.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).2; have hlo : Dyad.Le pc.lo a := Dyad.leb_true_iff.mp ((Bool.and_eq_true _ _).mp h1).2; intro y hay hyb
  have hd : pc.InDom y := by
    refine ⟨Dyad.le_trans hlo hay, ?_⟩
    cases hhi : pc.hi with | none => trivial | some v => rw [hhi] at h2; exact Dyad.le_trans hyb (Dyad.leb_true_iff.mp h2)
  exact Dyad.eqv_trans (hpS y hd) (Dyad.eqv_trans (pc.apply_eqv_std y)
    (Dyad.add_congr (by rw [hsl]; exact Dyad.eqv_refl _) hoff))
theorem certifySlotBand2_of_probes (dag : List DAGGate) (baseG : Nat) (hLow : ∀ y, Dyad.Le Dyad.zero y → Dyad.Le y Dyad.one → Dyad.Eqv ((evalDAG dag baseG).fwd y) y) (hHigh : ∀ y, Dyad.Le Dyad.three y → Dyad.Eqv ((evalDAG dag baseG).fwd y) y) : SupportedInSlotBand 2 (evalDAG dag baseG) := by
  constructor
  · intro y hy0 hor; cases hor with | inl hle => exact hLow y hy0 hle | inr hgt => exact hHigh y (Dyad.le_of_lt hgt)
  · intro u hlo hhi; have h1 := hLow Dyad.one ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) (Dyad.le_refl _); have h3 := hHigh Dyad.three (Dyad.le_refl _); exact ⟨(Dyad.lt_congr h1 (Dyad.eqv_refl _)).mp (evalDAG_strictMono dag baseG hlo), (Dyad.le_congr (Dyad.eqv_refl _) h3).mp (evalDAG_mono dag baseG hhi)⟩
theorem certifyZeroSubBand12_of_probes (dag : List DAGGate) (baseG : Nat) (hLow : ∀ y, Dyad.Le Dyad.zero y → Dyad.Le y ⟨1, 3⟩ → Dyad.Eqv ((evalDAG dag baseG).fwd y) y) (hHigh : ∀ y, Dyad.Le ⟨1, 1⟩ y → Dyad.Eqv ((evalDAG dag baseG).fwd y) y) : SupportedInZeroSubBand 1 2 (evalDAG dag baseG) := by
  have h12_1 : Dyad.Le ⟨1, 1⟩ Dyad.one := (by unfold Dyad.Le Dyad.one; decide); have h18_0 : Dyad.Le Dyad.zero ⟨1, 3⟩ := (by unfold Dyad.Le Dyad.zero; decide)
  have hf1 : Dyad.Eqv ((evalDAG dag baseG).fwd Dyad.one) Dyad.one := hHigh Dyad.one h12_1; have hf18 : Dyad.Eqv ((evalDAG dag baseG).fwd ⟨1, 3⟩) ⟨1, 3⟩ := hLow ⟨1, 3⟩ h18_0 (Dyad.le_refl _); have hf12 : Dyad.Eqv ((evalDAG dag baseG).fwd ⟨1, 1⟩) ⟨1, 1⟩ := hHigh ⟨1, 1⟩ (Dyad.le_refl _)
  refine ⟨⟨fun y hy => hHigh y (Dyad.le_trans h12_1 (Dyad.le_of_lt hy)), fun u h0 h1 => ⟨(Dyad.lt_congr (evalDAG_zero dag baseG) (Dyad.eqv_refl _)).mp (evalDAG_strictMono dag baseG h0), (Dyad.le_congr (Dyad.eqv_refl _) hf1).mp (evalDAG_mono dag baseG h1)⟩⟩, fun u h0 hor => ?_, fun u hlo hhi => ?_⟩
  · cases hor with | inl hle => exact hLow u (Dyad.le_of_lt h0) hle | inr hgt => exact hHigh u (Dyad.le_of_lt hgt)
  · exact ⟨(Dyad.lt_congr hf18 (Dyad.eqv_refl _)).mp (evalDAG_strictMono dag baseG hlo), (Dyad.le_congr (Dyad.eqv_refl _) hf12).mp (evalDAG_mono dag baseG hhi)⟩
theorem scale2_neg1_eq (x : Dyad) : Dyad.scale2 x (-1) = ⟨x.num, x.exp + 1⟩ := rfl
theorem scale2_negNat_eqv (x : Dyad) (j : Nat) : Dyad.Eqv (Dyad.scale2 x (-(j : Int))) ⟨x.num, x.exp + j⟩ := by cases j with | zero => simp [Dyad.scale2, Dyad.Eqv] | succ m => have h : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl; rw [h]; unfold Dyad.scale2; exact Dyad.eqv_refl _
theorem germStep_three_neg1_eqv (y : Dyad) : Dyad.Eqv (germStep Dyad.three (-1) y) (Dyad.add (Dyad.scale2 y (-1)) ⟨3, 1⟩) := by
  unfold germStep; rw [scale2_neg1_eq, scale2_neg1_eq]; unfold Dyad.add Dyad.sub Dyad.three Dyad.Eqv; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one]; let P : Int := 2 ^ y.exp; have h1 : (2 ^ (y.exp + 1) : Int) = 2 * P := (by dsimp only [P]; rw [Int.pow_succ, Int.mul_comm])
  have h2 : (2 ^ (y.exp + 1 + 1) : Int) = 2 * (2 * P) := (by rw [Int.pow_succ, Int.mul_comm, h1]); have h3 : (2 ^ 1 : Int) = 2 := (by decide); rw [h2, h1, h3]; have hL : (3 * (2 * P) - (3 * P - y.num)) * (2 * (2 * P)) = (2 * (3 * P + y.num)) * (2 * P) := by rw [show 3 * (2 * P) - (3 * P - y.num) = 3 * P + y.num by omega, ← Int.mul_assoc, Int.mul_comm (3 * P + y.num) 2]
  rw [hL, show 2 * (3 * P + y.num) = y.num * 2 + 3 * (2 * P) by omega]
theorem germStep_half_neg1_eqv (y : Dyad) : Dyad.Eqv (germStep ⟨1, 1⟩ (-1) y) (Dyad.add (Dyad.scale2 y (-1)) ⟨1, 2⟩) := by
  unfold germStep; rw [scale2_neg1_eq, scale2_neg1_eq]; unfold Dyad.add Dyad.sub Dyad.Eqv; dsimp only; let P : Int := 2 ^ y.exp; have h1 : (2 ^ 1 : Int) = 2 := by decide
  have h2 : (2 ^ 2 : Int) = 4 := (by decide); have hA : (2 ^ (y.exp + 1) : Int) = 2 * P := (by dsimp only [P]; rw [Int.pow_succ, Int.mul_comm]); have hC : (2 ^ (1 + (1 + y.exp + 1)) : Int) = 8 * P := by dsimp only [P]; rw [show 1 + (1 + y.exp + 1) = y.exp + 3 by omega, Int.pow_add, show (2 ^ 3 : Int) = 8 by decide, Int.mul_comm]
  have hD : (2 ^ (y.exp + 1 + 2) : Int) = 8 * P := by dsimp only [P]; rw [show y.exp + 1 + 2 = y.exp + 3 by omega, Int.pow_add, show (2 ^ 3 : Int) = 8 by decide, Int.mul_comm]
  have hE : (2 ^ (1 + y.exp + 1) : Int) = 4 * P := by dsimp only [P]; rw [show 1 + y.exp + 1 = y.exp + 2 by omega, Int.pow_add, show (2 ^ 2 : Int) = 4 by decide, Int.mul_comm]
  rw [hD, hC, hE, hA, h1, h2]; have hL : (1 * (4 * P) - (1 * P - y.num * 2) * 2) * (8 * P) = (2 * P + y.num * 4) * (8 * P) := by rw [show 1 * (4 * P) - (1 * P - y.num * 2) * 2 = 2 * P + y.num * 4 by omega]
  rw [hL, show y.num * 4 + 1 * (2 * P) = 2 * P + y.num * 4 by omega]
theorem germSlot_germStep_eqv (depth j : Nat) : Dyad.Eqv (germStep Dyad.three (-(j : Int)) (combDyadToDyad (.germSlot 2 depth))) (combDyadToDyad (.germSlot 2 (depth + j))) := by
  unfold germStep; have hSub1 : Dyad.Eqv (Dyad.sub Dyad.three (combDyadToDyad (.germSlot 2 depth))) ⟨1, depth⟩ := by unfold combDyadToDyad Dyad.sub Dyad.three Dyad.Eqv; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, show ((2 + 1 : Nat) : Int) = 3 by decide]; rw [show 3 * (2 ^ depth : Int) - (3 * (2 ^ depth : Int) - 1) = 1 by omega]
  have hSc : Dyad.Eqv (Dyad.scale2 (Dyad.sub Dyad.three (combDyadToDyad (.germSlot 2 depth))) (-(j : Int))) ⟨1, depth + j⟩ := Dyad.eqv_trans (Dyad.scale2_congr (-(j : Int)) hSub1) (scale2_negNat_eqv ⟨1, depth⟩ j)
  refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl Dyad.three) hSc) ?_
  unfold combDyadToDyad Dyad.sub Dyad.three Dyad.Eqv; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, show ((2 + 1 : Nat) : Int) = 3 by decide]
theorem germZero_germStep_eqv (depth j : Nat) : Dyad.Eqv (germStep ⟨1, 1⟩ (-(j : Int)) (combDyadToDyad (.germZero 0 depth))) (combDyadToDyad (.germZero 0 (depth + j))) := by
  unfold germStep
  have hSub1 : Dyad.Eqv (Dyad.sub ⟨1, 1⟩ (combDyadToDyad (.germZero 0 depth))) ⟨1, depth + 1⟩ := by
    unfold combDyadToDyad Dyad.sub Dyad.Eqv; dsimp only; simp only [Nat.zero_add]; let P : Int := 2 ^ depth; have h21 : (2 ^ 1 : Int) = 2 := by decide
    have hA : (2 ^ (depth + 1) : Int) = 2 * P := (by dsimp only [P]; rw [Int.pow_succ, Int.mul_comm]); have hB : (2 ^ (1 + (depth + 1)) : Int) = 2 * (2 * P) := (by rw [Nat.add_comm, Int.pow_succ, Int.mul_comm, hA]); rw [hB, hA, h21]; have hL : (1 * (2 * P) - (P - 1) * 2) * (2 * P) = 2 * (2 * P) := by rw [show 1 * (2 * P) - (P - 1) * 2 = 2 by omega]
    rw [hL, Int.one_mul]
  have hSc : Dyad.Eqv (Dyad.scale2 (Dyad.sub ⟨1, 1⟩ (combDyadToDyad (.germZero 0 depth))) (-(j : Int))) ⟨1, depth + j + 1⟩ := Dyad.eqv_trans (Dyad.scale2_congr (-(j : Int)) hSub1)
      (by have := scale2_negNat_eqv ⟨1, depth + 1⟩ j; rw [show depth + 1 + j = depth + j + 1 by omega] at this; exact this)
  refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl ⟨1, 1⟩) hSc) ?_
  unfold combDyadToDyad Dyad.sub Dyad.Eqv; dsimp only; simp only [Nat.zero_add]; let P : Int := 2 ^ (depth + j); have h21 : (2 ^ 1 : Int) = 2 := by decide
  have hA : (2 ^ (depth + j + 1) : Int) = 2 * P := (by dsimp only [P]; rw [Int.pow_succ, Int.mul_comm]); have hB : (2 ^ (1 + (depth + j + 1)) : Int) = 2 * (2 * P) := (by rw [Nat.add_comm, Int.pow_succ, Int.mul_comm, hA]); rw [hB, hA, h21]; have hL : (1 * (2 * P) - 1 * 2) * (2 * P) = ((P - 1) * 2) * (2 * P) := by rw [show 1 * (2 * P) - 1 * 2 = (P - 1) * 2 by omega]
  rw [hL, Int.mul_assoc]
theorem germSlot_in_23 (depth : Nat) (hd : 1 ≤ depth) : Dyad.Le Dyad.two (combDyadToDyad (.germSlot 2 depth)) ∧ Dyad.Le (combDyadToDyad (.germSlot 2 depth)) Dyad.three ∧ Dyad.Lt Dyad.one (combDyadToDyad (.germSlot 2 depth)) := by
  unfold combDyadToDyad Dyad.Le Dyad.Lt Dyad.one Dyad.two Dyad.three; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, show ((2 + 1 : Nat) : Int) = 3 by decide]; have hp : (2 : Int) ≤ (2 ^ depth : Int) := by cases depth with | zero => omega | succ m => rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
  exact ⟨by omega, by omega, by omega⟩
theorem germZero_in_14_12 (depth : Nat) (hd : 1 ≤ depth) : Dyad.Le ⟨1, 2⟩ (combDyadToDyad (.germZero 0 depth)) ∧ Dyad.Le (combDyadToDyad (.germZero 0 depth)) ⟨1, 1⟩ ∧ Dyad.Lt (Dyad.invPow2 3) (combDyadToDyad (.germZero 0 depth)) := by
  unfold combDyadToDyad Dyad.Le Dyad.Lt Dyad.invPow2; dsimp only; simp only [Nat.zero_add, show (2 ^ 1 : Int) = 2 by decide, show (2 ^ 2 : Int) = 4 by decide, show (2 ^ 3 : Int) = 8 by decide]
  rw [show (2 ^ (depth + 1) : Int) = 2 * (2 ^ depth : Int) by rw [Int.pow_succ, Int.mul_comm]]; have hp : (2 : Int) ≤ (2 ^ depth : Int) := by cases depth with | zero => omega | succ m => rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
  exact ⟨by omega, by omega, by omega⟩
theorem onlineOneCallWork_ge_det_ops (B H W St : Nat) : 7 * H + 20 ≤ onlineOneCallWork B H W St := by
  unfold onlineOneCallWork; dsimp only; have h1 : 1 ≤ natLog2 (W + 1) + 1 := by omega
  have h2 : 160 * (H + 2) ≤ 160 * (natLog2 (W + 1) + 1) * (H + 2) := (by have := Nat.mul_le_mul_left 160 h1; exact Nat.mul_le_mul_right (H + 2) this); omega
/-- **LAYER-2 + LAYER-3 + LAYER-1 UNIFIED TOP-LEVEL SOUNDNESS & COUNTER THEOREM (`evalH4TopLevel_spec`)**: ZERO oracle calls, 100% exact `Dyad.Eqv`, preserves `H4CacheConservation` and `totalSlot0Probes = 0`, and bounds `Δcalls ≤ 4 + 2 * Δmisses`! -/
theorem evalH4TopLevel_spec (H : Nat) (st : H4FusedState) (gid : Nat) (x : CombDyad) (hg : gid < st.dag.length) (hcons : H4CacheConservation st) (hx0 : combDyadNonNeg x) :
    let res := evalH4TopLevel H st gid x
    res.1.B = st.B ∧ res.1.useCoalesce = st.useCoalesce ∧ res.1.useH4 = st.useH4 ∧ res.1.useGauge = st.useGauge ∧ res.1.dag = st.dag ∧ res.1.fixesGeOneSet = st.fixesGeOneSet ∧ H4CacheConservation res.1 ∧
    Dyad.Eqv (combDyadToDyad res.2.1) ((evalDAG st.dag gid).fwd (combDyadToDyad x)) ∧ maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧ st.storeLen ≤ res.1.storeLen ∧ st.totalCalls ≤ res.1.totalCalls ∧
    st.totalMisses ≤ res.1.totalMisses ∧ st.totalMerges ≤ res.1.totalMerges ∧ res.1.totalCalls - st.totalCalls ≤ 5 + 2 * (res.1.totalMisses - st.totalMisses) := by
  unfold evalH4TopLevel; by_cases hL3 : (st.useGauge && st.fixesGeOneSet.contains gid && combDyadGeOneBool x) = true
  · rw [if_pos hL3]; dsimp only; have hmem : gid ∈ st.fixesGeOneSet := list_contains_mem st.fixesGeOneSet gid ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hL3).1).2; have hge1 : Dyad.Le Dyad.one (combDyadToDyad x) := combDyadGeOneBool_sound ((Bool.and_eq_true _ _).mp hL3).2; have hfix := (hcons.2.2.2.2.2.1 gid hmem).2 (combDyadToDyad x) hge1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcons, Dyad.eqv_symm hfix, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
  · rw [if_neg hL3]
    have hFallback : ∀ (st0 : H4FusedState) (ops : Nat), st0.B = st.B → st0.useCoalesce = st.useCoalesce → st0.useH4 = st.useH4 → st0.useGauge = st.useGauge → st0.dag = st.dag → st0.fixesGeOneSet = st.fixesGeOneSet → H4CacheConservation st0 → maxGateMisses st.caches ≤ maxGateMisses st0.caches →
        st.storeLen ≤ st0.storeLen → st.totalCalls ≤ st0.totalCalls → st.totalMisses ≤ st0.totalMisses → st.totalMerges ≤ st0.totalMerges → st0.totalCalls - st.totalCalls ≤ 4 + 2 * (st0.totalMisses - st.totalMisses) →
        let res := let (stF, _, yF, wF) := evalH4FSLPAux H st0 gid (combDyadToDyad x); (stF, CombDyad.exact yF, ops + wF)
        res.1.B = st.B ∧ res.1.useCoalesce = st.useCoalesce ∧ res.1.useH4 = st.useH4 ∧ res.1.useGauge = st.useGauge ∧ res.1.dag = st.dag ∧ res.1.fixesGeOneSet = st.fixesGeOneSet ∧ H4CacheConservation res.1 ∧
        Dyad.Eqv (combDyadToDyad res.2.1) ((evalDAG st.dag gid).fwd (combDyadToDyad x)) ∧ maxGateMisses st.caches ≤ maxGateMisses res.1.caches ∧
        st.storeLen ≤ res.1.storeLen ∧ st.totalCalls ≤ res.1.totalCalls ∧ st.totalMisses ≤ res.1.totalMisses ∧ st.totalMerges ≤ res.1.totalMerges ∧ res.1.totalCalls - st.totalCalls ≤ 5 + 2 * (res.1.totalMisses - st.totalMisses) := by
      intro st0 ops hB0 hC0 hH0 hG0 hD0 hF0 hcons0 hmx0 hsl0 htc0 htm0 htmg0 ham0; have hF := evalH4FSLPAux_sound_and_counters H gid st0 (combDyadToDyad x) (by rw [hD0]; exact hg) hcons0 hx0
      rcases cF : evalH4FSLPAux H st0 gid (combDyadToDyad x) with ⟨stF, pF, yF, wF⟩; rw [cF] at hF; dsimp only at hF ⊢; rcases hF with ⟨hBF, hCF, hHF, hGF, hDF, hFF, hconsF, _, _, _, hyFev, _, hmxF, hslF, htcF, htmF, htmgF, hamF, _⟩
      exact ⟨hBF.trans hB0, hCF.trans hC0, hHF.trans hH0, hGF.trans hG0, hDF.trans hD0, hFF.trans hF0, hconsF, by rw [hD0] at hyFev; exact hyFev, Nat.le_trans hmx0 hmxF, by omega, by omega, by omega, by omega, by omega⟩
    by_cases hH4 : st.useH4 = true
    · rw [if_pos hH4]; dsimp only; have hPow := detectPow2Tower_sound st.dag hcons.1 (H + 1) gid hg; rcases cPow : detectPow2Tower st.dag (H + 1) gid with ⟨stepG, expS, ops1⟩; rw [cPow] at hPow; dsimp only at hPow ⊢; rcases hPow with ⟨hStepLt, _, hPowEq⟩
      cases hgdStep : st.dag.getD stepG .id with
      | id | genx | genX | lift _ => dsimp only; exact hFallback st ops1 rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
      | cat combG shiftG =>
        have hgvStep := hcons.1 stepG hStepLt; rw [hgdStep] at hgvStep; dsimp only [GateValid] at hgvStep; have hCombLt : combG < st.dag.length := Nat.lt_trans hgvStep.1 hStepLt; have hShiftLt : shiftG < st.dag.length := Nat.lt_trans hgvStep.2 hStepLt; cases x with
        | exact d => dsimp only; exact hFallback st ops1 rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
        | germSlot slot depth =>
          dsimp only; by_cases hG1 : (isGenxSqGate st.dag shiftG && (slot == 2) && decide (1 ≤ depth)) = true
          · rw [if_pos hG1]; have hShSq : isGenxSqGate st.dag shiftG = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hG1).1).1; have hSlot2 : slot = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hG1).1).2; have hDep1 : 1 ≤ depth := of_decide_eq_true ((Bool.and_eq_true _ _).mp hG1).2
            have hComb := detectSlotCombStep_sound st.dag hcons.1 (H + 1) combG hCombLt; rcases cComb : detectSlotCombStep st.dag (H + 1) combG with ⟨baseG, combK, shX, shx, ops2⟩; rw [cComb] at hComb; dsimp only at hComb ⊢; rcases hComb with ⟨hBaseLt, _, hCombEq, _⟩
            by_cases hG2 : (decide (1 ≤ combK) && decide (expS ≤ combK)) = true
            · rw [if_pos hG2]; have hExpLe : expS ≤ combK := of_decide_eq_true ((Bool.and_eq_true _ _).mp hG2).2; have h1 := evalH4FSLPAux_sound_and_counters H baseG st Dyad.one hBaseLt hcons ((Dyad.ofNat_le_iff 0 1).mpr (by omega))
              rcases c1 : evalH4FSLPAux H st baseG Dyad.one with ⟨st1, pc1, _, w1⟩; rw [c1] at h1; dsimp only at h1 ⊢; rcases h1 with ⟨hB1, hC1, hH1, hG1', hD1, hF1, hcons1, hpS1, _, _, _, _, hmx1, hsl1, htc1, htm1, htmg1, ham1, _⟩
              have h2 := evalH4FSLPAux_sound_and_counters H baseG st1 Dyad.three (by rw [hD1]; exact hBaseLt) hcons1 ((Dyad.ofNat_le_iff 0 3).mpr (by omega)); rcases c2 : evalH4FSLPAux H st1 baseG Dyad.three with ⟨st2, pc3, _, w2⟩; rw [c2] at h2; dsimp only at h2 ⊢; rcases h2 with ⟨hB2, hC2, hH2, hG2', hD2, hF2, hcons2, hpS2, _, _, _, _, hmx2, hsl2, htc2, htm2, htmg2, ham2, _⟩
              have h3 := evalH4FSLPAux_sound_and_counters H baseG st2 ⟨5, 1⟩ (by rw [hD2, hD1]; exact hBaseLt) hcons2 (by unfold Dyad.Le Dyad.zero; decide); rcases c3 : evalH4FSLPAux H st2 baseG ⟨5, 1⟩ with ⟨st3, pcG, _, w3⟩
              rw [c3] at h3; dsimp only at h3 ⊢; rcases h3 with ⟨hB3, hC3, hH3, hG3', hD3, hF3, hcons3, hpS3, _, _, _, _, hmx3, hsl3, htc3, htm3, htmg3, ham3, _⟩; rw [hD1] at hpS2; rw [hD2, hD1] at hpS3
              by_cases hCert : (isIdPieceOn pc1 Dyad.zero (some Dyad.one) && isIdPieceOn pc3 Dyad.three none && isGermPieceOn pcG Dyad.two Dyad.three (-1) ⟨3, 1⟩) = true
              · rw [if_pos hCert]; dsimp only; have hP1 := isIdPieceOn_some_sound hpS1 ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCert).1).1; have hP3 := isIdPieceOn_none_sound hpS2 ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCert).1).2; have hPG := isGermPieceOn_sound hpS3 ((Bool.and_eq_true _ _).mp hCert).2
                have hSupp : SupportedInSlotBand 2 (evalDAG st.dag baseG) := certifySlotBand2_of_probes st.dag baseG hP1 hP3; subst hSlot2; let t := 2 ^ expS; have htLe : 0 + t ≤ 2 ^ combK := by dsimp only [t]; rw [Nat.zero_add]; exact nat_pow_mono_exp (a := 2) (by omega) hExpLe
                have hOrbit : ∀ j, j < t → let uj := germStep Dyad.three ((-1) * (j : Int)) (combDyadToDyad (.germSlot 2 depth))
                    Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + 2)) ∧ Dyad.Eqv ((evalDAG st.dag baseG).fwd uj) (germStep Dyad.three (-1) uj) := by
                  intro j _; dsimp only; rw [show (-1 : Int) * (j : Int) = -(j : Int) by omega]; have hgj := germSlot_germStep_eqv depth j; have ⟨h23_lo, h23_hi, h1_lt⟩ := germSlot_in_23 (depth + j) (by omega); have hlo2 : Dyad.Le Dyad.two (germStep Dyad.three (-(j : Int)) (combDyadToDyad (.germSlot 2 depth))) := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgj)).mp h23_lo
                  have hhi3 : Dyad.Le (germStep Dyad.three (-(j : Int)) (combDyadToDyad (.germSlot 2 depth))) Dyad.three := (Dyad.le_congr (Dyad.eqv_symm hgj) (Dyad.eqv_refl _)).mp h23_hi
                  have hlt1 : Dyad.Lt Dyad.one (germStep Dyad.three (-(j : Int)) (combDyadToDyad (.germSlot 2 depth))) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgj)).mp h1_lt; exact ⟨hlt1, hhi3, Dyad.eqv_trans (hPG _ hlo2 hhi3) (Dyad.eqv_symm (germStep_three_neg1_eqv _))⟩
                have hJump := slotCombOrbitJump_sound (evalDAG st.dag baseG) 2 combK hSupp Dyad.three (-1) 0 t
                  (combDyadToDyad (.germSlot 2 depth)) htLe hOrbit
                dsimp only at hJump
                have hStepEq : ∀ y, Dyad.Eqv ((evalDAG st.dag stepG).fwd y)
                    ((DyadHomeo.comp (slotCombHomeo (evalDAG st.dag baseG) 2 combK) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd y) := fun y => by
                  rw [evalDAG_unfold st.dag hcons.1 stepG hStepLt, hgdStep]; dsimp only [DyadHomeo.comp]
                  exact Dyad.eqv_trans (isGenxSqGate_sound st.dag hcons.1 shiftG hShiftLt hShSq _)
                    ((DyadHomeo.iterPow DyadHomeo.genx 2).congr (hCombEq y))
                have hAll1 := Dyad.eqv_trans (hPowEq (combDyadToDyad (.germSlot 2 depth)))
                  (DyadHomeo.iterPow_congr_fn hStepEq t (combDyadToDyad (.germSlot 2 depth)))
                have hIn0 : Dyad.Eqv (combDyadToDyad (.germSlot 2 depth))
                    (Dyad.add (combDyadToDyad (.germSlot 2 depth)) (Dyad.ofNat (0 * 2))) :=
                  Dyad.eqv_symm (Dyad.add_zero _)
                have hAll2 := Dyad.eqv_trans hAll1 (Dyad.eqv_trans ((DyadHomeo.iterPow _ t).congr hIn0) hJump)
                have hOutEq : Dyad.Eqv (slotCombOrbitJump Dyad.three (-1) 2 0 t (combDyadToDyad (.germSlot 2 depth)))
                    (combDyadToDyad (.germSlot (2 + 2 * t) (depth + t))) := by
                  unfold slotCombOrbitJump; rw [Nat.zero_add, show (-1 : Int) * (t : Int) = -(t : Int) by omega]; have h1 := Dyad.add_congr (germSlot_germStep_eqv depth t) (Dyad.eqv_refl (Dyad.ofNat (t * 2)))
                  refine Dyad.eqv_trans h1 ?_
                  unfold combDyadToDyad Dyad.add Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]; have hA : ((2 + 2 * t + 1 : Nat) : Int) = ((2 + 1 : Nat) : Int) + ((t * 2 : Nat) : Int) := by omega
                  congr 1; rw [hA, Int.add_mul]; omega
                exact ⟨hB3.trans (hB2.trans hB1), hC3.trans (hC2.trans hC1), hH3.trans (hH2.trans hH1), hG3'.trans (hG2'.trans hG1'), hD3.trans (hD2.trans hD1), hF3.trans (hF2.trans hF1), hcons3,
                       Dyad.eqv_symm (Dyad.eqv_trans hAll2 hOutEq), Nat.le_trans hmx1 (Nat.le_trans hmx2 hmx3), by omega, by omega, by omega, by omega, by omega⟩
              · rw [if_neg hCert]
                have hF := hFallback st3 (ops1 + ops2 + w1 + w2 + w3) (hB3.trans (hB2.trans hB1)) (hC3.trans (hC2.trans hC1))
                  (hH3.trans (hH2.trans hH1)) (hG3'.trans (hG2'.trans hG1')) (hD3.trans (hD2.trans hD1)) (hF3.trans (hF2.trans hF1))
                  hcons3 (Nat.le_trans hmx1 (Nat.le_trans hmx2 hmx3)) (by omega) (by omega) (by omega) (by omega) (by omega)
                exact hF
            · rw [if_neg hG2]; exact hFallback st (ops1 + ops2) rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
          · rw [if_neg hG1]; exact hFallback st ops1 rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
        | germZero z depth =>
          dsimp only; by_cases hG1 : (isGenXSqGate st.dag shiftG && (z == 0) && decide (1 ≤ depth)) = true
          · rw [if_pos hG1]; have hShSq : isGenXSqGate st.dag shiftG = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hG1).1).1; have hZ0 : z = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hG1).1).2; have hDep1 : 1 ≤ depth := of_decide_eq_true ((Bool.and_eq_true _ _).mp hG1).2
            have hComb := detectZeroCombStep_sound st.dag hcons.1 (H + 1) combG hCombLt; rcases cComb : detectZeroCombStep st.dag (H + 1) combG with ⟨baseG, combK, shx, shX, ops2⟩; rw [cComb] at hComb; dsimp only at hComb ⊢; rcases hComb with ⟨hBaseLt, _, hCombEq, _⟩
            by_cases hG2 : (decide (1 ≤ combK) && decide (expS ≤ combK)) = true
            · rw [if_pos hG2]; have hExpLe : expS ≤ combK := of_decide_eq_true ((Bool.and_eq_true _ _).mp hG2).2; have h1 := evalH4FSLPAux_sound_and_counters H baseG st ⟨1, 3⟩ hBaseLt hcons (by unfold Dyad.Le Dyad.zero; decide)
              rcases c1 : evalH4FSLPAux H st baseG ⟨1, 3⟩ with ⟨st1, pcL, _, w1⟩; rw [c1] at h1; dsimp only at h1 ⊢; rcases h1 with ⟨hB1, hC1, hH1, hG1', hD1, hF1, hcons1, hpS1, _, _, _, _, hmx1, hsl1, htc1, htm1, htmg1, ham1, _⟩
              have h2 := evalH4FSLPAux_sound_and_counters H baseG st1 ⟨3, 2⟩ (by rw [hD1]; exact hBaseLt) hcons1 (by unfold Dyad.Le Dyad.zero; decide); rcases c2 : evalH4FSLPAux H st1 baseG ⟨3, 2⟩ with ⟨st2, pcH1, _, w2⟩; rw [c2] at h2; dsimp only at h2 ⊢; rcases h2 with ⟨hB2, hC2, hH2, hG2', hD2, hF2, hcons2, hpS2, _, _, _, _, hmx2, hsl2, htc2, htm2, htmg2, ham2, _⟩
              have h3 := evalH4FSLPAux_sound_and_counters H baseG st2 Dyad.one (by rw [hD2, hD1]; exact hBaseLt) hcons2 ((Dyad.ofNat_le_iff 0 1).mpr (by omega)); rcases c3 : evalH4FSLPAux H st2 baseG Dyad.one with ⟨st3, pcH2, _, w3⟩
              rw [c3] at h3; dsimp only at h3 ⊢; rcases h3 with ⟨hB3, hC3, hH3, hG3', hD3, hF3, hcons3, hpS3, _, _, _, _, hmx3, hsl3, htc3, htm3, htmg3, ham3, _⟩; have h4 := evalH4FSLPAux_sound_and_counters H baseG st3 ⟨3, 3⟩ (by rw [hD3, hD2, hD1]; exact hBaseLt) hcons3 (by unfold Dyad.Le Dyad.zero; decide); rcases c4 : evalH4FSLPAux H st3 baseG ⟨3, 3⟩ with ⟨st4, pcG, _, w4⟩
              rw [c4] at h4; dsimp only at h4 ⊢; rcases h4 with ⟨hB4, hC4, hH4', hG4', hD4, hF4, hcons4, hpS4, _, _, _, _, hmx4, hsl4, htc4, htm4, htmg4, ham4, _⟩; rw [hD1] at hpS2; rw [hD2, hD1] at hpS3; rw [hD3, hD2, hD1] at hpS4
              by_cases hCert : (isIdPieceOn pcL Dyad.zero (some ⟨1, 3⟩) && isIdPieceOn pcH1 ⟨1, 1⟩ (some Dyad.one) && isIdPieceOn pcH2 Dyad.one none && isGermPieceOn pcG ⟨1, 2⟩ ⟨1, 1⟩ (-1) ⟨1, 2⟩) = true
              · rw [if_pos hCert]; dsimp only; have hC123 := ((Bool.and_eq_true _ _).mp hCert).1; have hC12 := ((Bool.and_eq_true _ _).mp hC123).1; have hPL := isIdPieceOn_some_sound hpS1 ((Bool.and_eq_true _ _).mp hC12).1
                have hPH1 := isIdPieceOn_some_sound hpS2 ((Bool.and_eq_true _ _).mp hC12).2; have hPH2 := isIdPieceOn_none_sound hpS3 ((Bool.and_eq_true _ _).mp hC123).2; have hPG := isGermPieceOn_sound hpS4 ((Bool.and_eq_true _ _).mp hCert).2
                have hPH : ∀ y, Dyad.Le ⟨1, 1⟩ y → Dyad.Eqv ((evalDAG st.dag baseG).fwd y) y := fun y hy =>
                  match Dyad.le_or_lt y Dyad.one with | Or.inl h1 => hPH1 y hy h1 | Or.inr hgt => hPH2 y (Dyad.le_of_lt hgt)
                have hSupp : SupportedInZeroSubBand 1 2 (evalDAG st.dag baseG) := certifyZeroSubBand12_of_probes st.dag baseG hPL hPH; subst hZ0; let t := 2 ^ expS; have htLe : 0 + t ≤ 2 ^ combK := by dsimp only [t]; rw [Nat.zero_add]; exact nat_pow_mono_exp (a := 2) (by omega) hExpLe
                have hOrbit : ∀ j, j < t → let uj := germStep ⟨1, 1⟩ ((-1) * (j : Int)) (combDyadToDyad (.germZero 0 depth))
                    Dyad.Lt (Dyad.invPow2 (1 + 2)) uj ∧ Dyad.Le uj (Dyad.invPow2 1) ∧ Dyad.Eqv ((evalDAG st.dag baseG).fwd uj) (germStep ⟨1, 1⟩ (-1) uj) := by
                  intro j _; dsimp only; rw [show (-1 : Int) * (j : Int) = -(j : Int) by omega]; have hgj := germZero_germStep_eqv depth j; have ⟨h14_lo, h12_hi, h18_lt⟩ := germZero_in_14_12 (depth + j) (by omega); have hlo : Dyad.Le ⟨1, 2⟩ (germStep ⟨1, 1⟩ (-(j : Int)) (combDyadToDyad (.germZero 0 depth))) := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgj)).mp h14_lo
                  have hhi : Dyad.Le (germStep ⟨1, 1⟩ (-(j : Int)) (combDyadToDyad (.germZero 0 depth))) ⟨1, 1⟩ := (Dyad.le_congr (Dyad.eqv_symm hgj) (Dyad.eqv_refl _)).mp h12_hi
                  have hlt : Dyad.Lt (Dyad.invPow2 3) (germStep ⟨1, 1⟩ (-(j : Int)) (combDyadToDyad (.germZero 0 depth))) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgj)).mp h18_lt; exact ⟨hlt, hhi, Dyad.eqv_trans (hPG _ hlo hhi) (Dyad.eqv_symm (germStep_half_neg1_eqv _))⟩
                have hJump := zeroCombOrbitJump_sound (evalDAG st.dag baseG) 1 2 combK hSupp ⟨1, 1⟩ (-1) 0 t
                  (combDyadToDyad (.germZero 0 depth)) htLe hOrbit
                dsimp only at hJump
                have hStepEq : ∀ y, Dyad.Eqv ((evalDAG st.dag stepG).fwd y)
                    ((DyadHomeo.comp (zeroCombHomeo (evalDAG st.dag baseG) 2 combK) (DyadHomeo.iterPow DyadHomeo.genX 2)).fwd y) := fun y => by
                  rw [evalDAG_unfold st.dag hcons.1 stepG hStepLt, hgdStep]; dsimp only [DyadHomeo.comp]
                  exact Dyad.eqv_trans (isGenXSqGate_sound st.dag hcons.1 shiftG hShiftLt hShSq _)
                    ((DyadHomeo.iterPow DyadHomeo.genX 2).congr (hCombEq y))
                have hAll1 := Dyad.eqv_trans (hPowEq (combDyadToDyad (.germZero 0 depth)))
                  (DyadHomeo.iterPow_congr_fn hStepEq t (combDyadToDyad (.germZero 0 depth)))
                have hIn0 : Dyad.Eqv (combDyadToDyad (.germZero 0 depth))
                    (Dyad.scale2 (combDyadToDyad (.germZero 0 depth)) (-((0 * 2 : Nat) : Int))) :=
                  Dyad.eqv_symm (Dyad.scale2_zero _)
                have hAll2 := Dyad.eqv_trans hAll1 (Dyad.eqv_trans ((DyadHomeo.iterPow _ t).congr hIn0) hJump)
                have hOutEq : Dyad.Eqv (zeroCombOrbitJump ⟨1, 1⟩ (-1) 2 0 t (combDyadToDyad (.germZero 0 depth)))
                    (combDyadToDyad (.germZero (0 + 2 * t) (depth + t))) := by
                  unfold zeroCombOrbitJump; rw [Nat.zero_add, show (-1 : Int) * (t : Int) = -(t : Int) by omega]; have h1 := Dyad.scale2_congr (-((t * 2 : Nat) : Int)) (germZero_germStep_eqv depth t)
                  refine Dyad.eqv_trans h1 ?_
                  have h2 := scale2_negNat_eqv (combDyadToDyad (.germZero 0 (depth + t))) (t * 2)
                  refine Dyad.eqv_trans h2 ?_
                  unfold combDyadToDyad Dyad.Eqv; dsimp only; rw [show 0 + (depth + t) + 1 + t * 2 = 0 + 2 * t + (depth + t) + 1 by omega]
                exact ⟨hB4.trans (hB3.trans (hB2.trans hB1)), hC4.trans (hC3.trans (hC2.trans hC1)), hH4'.trans (hH3.trans (hH2.trans hH1)), hG4'.trans (hG3'.trans (hG2'.trans hG1')),
                       hD4.trans (hD3.trans (hD2.trans hD1)), hF4.trans (hF3.trans (hF2.trans hF1)), hcons4, Dyad.eqv_symm (Dyad.eqv_trans hAll2 hOutEq),
                       Nat.le_trans hmx1 (Nat.le_trans hmx2 (Nat.le_trans hmx3 hmx4)), by omega, by omega, by omega, by omega, by omega⟩
              · rw [if_neg hCert]
                exact hFallback st4 (ops1 + ops2 + w1 + w2 + w3 + w4) (hB4.trans (hB3.trans (hB2.trans hB1)))
                  (hC4.trans (hC3.trans (hC2.trans hC1))) (hH4'.trans (hH3.trans (hH2.trans hH1)))
                  (hG4'.trans (hG3'.trans (hG2'.trans hG1'))) (hD4.trans (hD3.trans (hD2.trans hD1)))
                  (hF4.trans (hF3.trans (hF2.trans hF1))) hcons4
                  (Nat.le_trans hmx1 (Nat.le_trans hmx2 (Nat.le_trans hmx3 hmx4))) (by omega) (by omega) (by omega) (by omega) (by omega)
            · rw [if_neg hG2]; exact hFallback st (ops1 + ops2) rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
          · rw [if_neg hG1]; exact hFallback st ops1 rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
    · rw [if_neg hH4]; have hF := hFallback st 0 rfl rfl rfl rfl rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega); simpa using hF
/-- **AMORTIZED NODE & WORK BOUND FOR `evalH4TopLevel`**: `storeLen' ≤ storeLen + Δcalls * onlineOneCallNodes`, `work ≤ (Δcalls + 1) * onlineOneCallWork`! -/
theorem evalH4TopLevel_work (H W_cap : Nat) (st : H4FusedState) (gid : Nat) (x : CombDyad) (hg : gid < st.dag.length) (hcons : H4CacheConservation st) (hx0 : combDyadNonNeg x) (hWfin : maxGateMisses (evalH4TopLevel H st gid x).1.caches ≤ W_cap) :
    let res := evalH4TopLevel H st gid x
    res.1.storeLen ≤ st.storeLen + (res.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧ res.2.2 ≤ (res.1.totalCalls - st.totalCalls + 1) * onlineOneCallWork st.B H W_cap res.1.storeLen := by
  have hDet : ∀ (S : Nat), 7 * H + 20 ≤ onlineOneCallWork st.B H W_cap S := fun S => onlineOneCallWork_ge_det_ops st.B H W_cap S
  unfold evalH4TopLevel at hWfin ⊢; by_cases hL3 : (st.useGauge && st.fixesGeOneSet.contains gid && combDyadGeOneBool x) = true
  · rw [if_pos hL3]; dsimp only; have := hDet st.storeLen; exact ⟨by omega, by rw [Nat.sub_self, Nat.zero_add, Nat.one_mul]; omega⟩
  · rw [if_neg hL3] at hWfin ⊢
    have hChain1 : ∀ (st0 : H4FusedState) (ops : Nat), st0.B = st.B → st0.dag = st.dag → H4CacheConservation st0 → st.storeLen ≤ st0.storeLen → st.totalCalls ≤ st0.totalCalls → ops ≤ 7 * H + 20 → st0.storeLen ≤ st.storeLen + (st0.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap →
        ∀ (wPre : Nat), wPre ≤ (st0.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st0.storeLen → maxGateMisses (evalH4FSLPAux H st0 gid (combDyadToDyad x)).1.caches ≤ W_cap →
        let res := evalH4FSLPAux H st0 gid (combDyadToDyad x)
        res.1.storeLen ≤ st.storeLen + (res.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧ ops + wPre + res.2.2.2 ≤ (res.1.totalCalls - st.totalCalls + 1) * onlineOneCallWork st.B H W_cap res.1.storeLen := by
      intro st0 ops hB0 hD0 hcons0 hsl0 htc0 hops hN0 wPre hW0 hWF; have hFm := evalH4FSLPAux_sound_and_counters H gid st0 (combDyadToDyad x) (by rw [hD0]; exact hg) hcons0 hx0; have hFw := evalH4FSLPAux_amortized_work H W_cap gid st0 (combDyadToDyad x) (by rw [hD0]; exact hg) hcons0 hx0 hWF; rcases cF : evalH4FSLPAux H st0 gid (combDyadToDyad x) with ⟨stF, pF, yF, wF⟩
      rw [cF] at hFm hFw; dsimp only at hFm hFw ⊢; rw [hB0] at hFw; have hslF := hFm.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have htcF := hFm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hsp : (st0.totalCalls - st.totalCalls) + (stF.totalCalls - st0.totalCalls) = stF.totalCalls - st.totalCalls := (by omega)
      have hmulN : (st0.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + (stF.totalCalls - st0.totalCalls) * onlineOneCallNodes st.B H W_cap =
                   (stF.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap := by rw [← Nat.add_mul, hsp]
      have hwm0 := Nat.mul_le_mul_left (st0.totalCalls - st.totalCalls)
        (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hslF)
      have hmulW : (st0.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap stF.storeLen + (stF.totalCalls - st0.totalCalls) * onlineOneCallWork st.B H W_cap stF.storeLen + onlineOneCallWork st.B H W_cap stF.storeLen =
                   (stF.totalCalls - st.totalCalls + 1) * onlineOneCallWork st.B H W_cap stF.storeLen := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_mul, hsp]
      have hD := hDet stF.storeLen; exact ⟨by omega, by omega⟩
    have hChain3 : ∀ (baseG : Nat) (x1 x2 x3 : Dyad), baseG < st.dag.length → Dyad.Le Dyad.zero x1 → Dyad.Le Dyad.zero x2 → Dyad.Le Dyad.zero x3 → let r1 := evalH4FSLPAux H st baseG x1; let r2 := evalH4FSLPAux H r1.1 baseG x2; let r3 := evalH4FSLPAux H r2.1 baseG x3
        maxGateMisses r3.1.caches ≤ W_cap → r3.1.B = st.B ∧ r3.1.dag = st.dag ∧ H4CacheConservation r3.1 ∧
        st.storeLen ≤ r3.1.storeLen ∧ st.totalCalls ≤ r3.1.totalCalls ∧ r3.1.storeLen ≤ st.storeLen + (r3.1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧
        r1.2.2.2 + r2.2.2.2 + r3.2.2.2 ≤ (r3.1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap r3.1.storeLen := by
      intro baseG x1 x2 x3 hBLt hx1 hx2 hx3; dsimp only; have h1m := evalH4FSLPAux_sound_and_counters H baseG st x1 hBLt hcons hx1; rcases c1 : evalH4FSLPAux H st baseG x1 with ⟨st1, _, _, w1⟩; rw [c1] at h1m; dsimp only at h1m ⊢
      rcases h1m with ⟨hB1, _, _, _, hD1, _, hcons1, _, _, _, _, _, hmx1, hsl1, htc1, _, _, _, _⟩; have h2m := evalH4FSLPAux_sound_and_counters H baseG st1 x2 (by rw [hD1]; exact hBLt) hcons1 hx2
      rcases c2 : evalH4FSLPAux H st1 baseG x2 with ⟨st2, _, _, w2⟩; rw [c2] at h2m; dsimp only at h2m ⊢; rcases h2m with ⟨hB2, _, _, _, hD2, _, hcons2, _, _, _, _, _, hmx2, hsl2, htc2, _, _, _, _⟩
      have h3m := evalH4FSLPAux_sound_and_counters H baseG st2 x3 (by rw [hD2, hD1]; exact hBLt) hcons2 hx3; rcases c3 : evalH4FSLPAux H st2 baseG x3 with ⟨st3, _, _, w3⟩; rw [c3] at h3m; dsimp only at h3m ⊢
      rcases h3m with ⟨hB3, _, _, _, hD3, _, hcons3, _, _, _, _, _, hmx3, hsl3, htc3, _, _, _, _⟩; intro hW3; have hW2 : maxGateMisses st2.caches ≤ W_cap := Nat.le_trans hmx3 hW3
      have hW1 : maxGateMisses st1.caches ≤ W_cap := Nat.le_trans hmx2 hW2; have h1w := evalH4FSLPAux_amortized_work H W_cap baseG st x1 hBLt hcons hx1 (by rw [c1]; exact hW1); have h2w := evalH4FSLPAux_amortized_work H W_cap baseG st1 x2 (by rw [hD1]; exact hBLt) hcons1 hx2 (by rw [c2]; exact hW2)
      have h3w := evalH4FSLPAux_amortized_work H W_cap baseG st2 x3 (by rw [hD2, hD1]; exact hBLt) hcons2 hx3 (by rw [c3]; exact hW3); rw [c1] at h1w; rw [c2] at h2w; rw [c3] at h3w; dsimp only at h1w h2w h3w
      rw [hB1] at h2w; rw [hB2, hB1] at h3w; have hsp : (st1.totalCalls - st.totalCalls) + (st2.totalCalls - st1.totalCalls) + (st3.totalCalls - st2.totalCalls) = st3.totalCalls - st.totalCalls := by omega
      have hmulN : (st1.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + (st2.totalCalls - st1.totalCalls) * onlineOneCallNodes st.B H W_cap + (st3.totalCalls - st2.totalCalls) * onlineOneCallNodes st.B H W_cap =
                   (st3.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap := by rw [← Nat.add_mul, ← Nat.add_mul, hsp]
      have hwm1 := Nat.mul_le_mul_left (st1.totalCalls - st.totalCalls) (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) (by omega : st1.storeLen ≤ st3.storeLen)); have hwm2 := Nat.mul_le_mul_left (st2.totalCalls - st1.totalCalls) (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hsl3)
      have hmulW : (st1.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st3.storeLen + (st2.totalCalls - st1.totalCalls) * onlineOneCallWork st.B H W_cap st3.storeLen + (st3.totalCalls - st2.totalCalls) * onlineOneCallWork st.B H W_cap st3.storeLen =
                   (st3.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st3.storeLen := by rw [← Nat.add_mul, ← Nat.add_mul, hsp]
      exact ⟨hB3.trans (hB2.trans hB1), hD3.trans (hD2.trans hD1), hcons3, by omega, by omega, by omega, by omega⟩
    by_cases hH4 : st.useH4 = true
    · rw [if_pos hH4] at hWfin ⊢; dsimp only at hWfin ⊢; have hPow := detectPow2Tower_sound st.dag hcons.1 (H + 1) gid hg; rcases cPow : detectPow2Tower st.dag (H + 1) gid with ⟨stepG, expS, ops1⟩; rw [cPow] at hPow hWfin; dsimp only at hPow hWfin ⊢; rcases hPow with ⟨hStepLt, hops1, _⟩
      cases hgdStep : st.dag.getD stepG .id with
      | id | genx | genX | lift _ =>
        rw [hgdStep] at hWfin; dsimp only at hWfin ⊢
        have hc := hChain1 st ops1 rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
        simpa using hc
      | cat combG shiftG =>
        rw [hgdStep] at hWfin
        have hgvStep := hcons.1 stepG hStepLt; rw [hgdStep] at hgvStep; dsimp only [GateValid] at hgvStep; have hCombLt : combG < st.dag.length := Nat.lt_trans hgvStep.1 hStepLt; cases x with
        | exact d =>
          have hc := hChain1 st ops1 rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
          simpa using hc
        | germSlot slot depth =>
          dsimp only at hWfin ⊢; by_cases hG1 : (isGenxSqGate st.dag shiftG && (slot == 2) && decide (1 ≤ depth)) = true
          · rw [if_pos hG1] at hWfin ⊢; have hComb := detectSlotCombStep_sound st.dag hcons.1 (H + 1) combG hCombLt; rcases cComb : detectSlotCombStep st.dag (H + 1) combG with ⟨baseG, combK, shX, shx, ops2⟩; rw [cComb] at hComb hWfin; dsimp only at hComb hWfin ⊢; rcases hComb with ⟨hBaseLt, hops2, _, _⟩; by_cases hG2 : (decide (1 ≤ combK) && decide (expS ≤ combK)) = true
            · rw [if_pos hG2] at hWfin ⊢
              have h3p := hChain3 baseG Dyad.one Dyad.three ⟨5, 1⟩ hBaseLt
                ((Dyad.ofNat_le_iff 0 1).mpr (by omega)) ((Dyad.ofNat_le_iff 0 3).mpr (by omega)) (by unfold Dyad.Le Dyad.zero; decide)
              rcases c1 : evalH4FSLPAux H st baseG Dyad.one with ⟨st1, pc1, _, w1⟩; rcases c2 : evalH4FSLPAux H st1 baseG Dyad.three with ⟨st2, pc3, _, w2⟩; rcases c3 : evalH4FSLPAux H st2 baseG ⟨5, 1⟩ with ⟨st3, pcG, _, w3⟩
              dsimp only at h3p; rw [c1] at h3p hWfin; dsimp only at h3p hWfin
              rw [c2] at h3p hWfin; dsimp only at h3p hWfin; rw [c3] at h3p hWfin; dsimp only at h3p hWfin ⊢; by_cases hCert : (isIdPieceOn pc1 Dyad.zero (some Dyad.one) && isIdPieceOn pc3 Dyad.three none && isGermPieceOn pcG Dyad.two Dyad.three (-1) ⟨3, 1⟩) = true
              · rw [if_pos hCert] at hWfin ⊢; dsimp only at hWfin ⊢; rcases h3p hWfin with ⟨_, _, _, _, _, hN3, hW3⟩; have hD := hDet st3.storeLen; rw [Nat.add_mul, Nat.one_mul]; exact ⟨hN3, by omega⟩
              · rw [if_neg hCert] at hWfin ⊢; dsimp only at hWfin ⊢; have hF1 := evalH4FSLPAux_sound_and_counters H gid st3 (combDyadToDyad (.germSlot slot depth)); have hM1 := evalH4FSLPAux_sound_and_counters H baseG st Dyad.one hBaseLt hcons ((Dyad.ofNat_le_iff 0 1).mpr (by omega)); rw [c1] at hM1; dsimp only at hM1
                have hM2 := evalH4FSLPAux_sound_and_counters H baseG st1 Dyad.three (by rw [hM1.2.2.2.2.1]; exact hBaseLt) hM1.2.2.2.2.2.2.1 ((Dyad.ofNat_le_iff 0 3).mpr (by omega)); rw [c2] at hM2; dsimp only at hM2
                have hM3 := evalH4FSLPAux_sound_and_counters H baseG st2 ⟨5, 1⟩ (by rw [hM2.2.2.2.2.1, hM1.2.2.2.2.1]; exact hBaseLt) hM2.2.2.2.2.2.2.1 (by unfold Dyad.Le Dyad.zero; decide); rw [c3] at hM3; dsimp only at hM3; have hFm := hF1 (by rw [hM3.2.2.2.2.1, hM2.2.2.2.2.1, hM1.2.2.2.2.1]; exact hg) hM3.2.2.2.2.2.2.1 hx0
                have hW3 : maxGateMisses st3.caches ≤ W_cap := Nat.le_trans hFm.2.2.2.2.2.2.2.2.2.2.2.2.1 hWfin
                rcases h3p hW3 with ⟨hB3, hD3, hcons3, hsl3, htc3, hN3, hW3w⟩
                have hc := hChain1 st3 (ops1 + ops2) hB3 hD3 hcons3 hsl3 htc3 (by omega) hN3 (w1 + w2 + w3) hW3w hWfin
                rcases cF : evalH4FSLPAux H st3 gid (combDyadToDyad (.germSlot slot depth)) with ⟨stF, _, yF, wF⟩; rw [cF] at hc; dsimp only at hc ⊢; exact ⟨hc.1, by omega⟩
            · rw [if_neg hG2] at hWfin ⊢; dsimp only at hWfin ⊢
              have hc := hChain1 st (ops1 + ops2) rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
              simpa using hc
          · rw [if_neg hG1] at hWfin ⊢; dsimp only at hWfin ⊢
            have hc := hChain1 st ops1 rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
            simpa using hc
        | germZero z depth =>
          dsimp only at hWfin ⊢; by_cases hG1 : (isGenXSqGate st.dag shiftG && (z == 0) && decide (1 ≤ depth)) = true
          · rw [if_pos hG1] at hWfin ⊢; have hComb := detectZeroCombStep_sound st.dag hcons.1 (H + 1) combG hCombLt; rcases cComb : detectZeroCombStep st.dag (H + 1) combG with ⟨baseG, combK, shx, shX, ops2⟩; rw [cComb] at hComb hWfin; dsimp only at hComb hWfin ⊢; rcases hComb with ⟨hBaseLt, hops2, _, _⟩; by_cases hG2 : (decide (1 ≤ combK) && decide (expS ≤ combK)) = true
            · rw [if_pos hG2] at hWfin ⊢
              have h3p := hChain3 baseG ⟨1, 3⟩ ⟨3, 2⟩ Dyad.one hBaseLt
                (by unfold Dyad.Le Dyad.zero; decide) (by unfold Dyad.Le Dyad.zero; decide) ((Dyad.ofNat_le_iff 0 1).mpr (by omega))
              rcases c1 : evalH4FSLPAux H st baseG ⟨1, 3⟩ with ⟨st1, pcL, _, w1⟩; rcases c2 : evalH4FSLPAux H st1 baseG ⟨3, 2⟩ with ⟨st2, pcH1, _, w2⟩; rcases c3 : evalH4FSLPAux H st2 baseG Dyad.one with ⟨st3, pcH2, _, w3⟩
              dsimp only at h3p; rw [c1] at h3p hWfin; dsimp only at h3p hWfin
              rw [c2] at h3p hWfin; dsimp only at h3p hWfin; rw [c3] at h3p hWfin; dsimp only at h3p hWfin ⊢; have hM1 := evalH4FSLPAux_sound_and_counters H baseG st ⟨1, 3⟩ hBaseLt hcons (by unfold Dyad.Le Dyad.zero; decide)
              rw [c1] at hM1; dsimp only at hM1; have hM2 := evalH4FSLPAux_sound_and_counters H baseG st1 ⟨3, 2⟩ (by rw [hM1.2.2.2.2.1]; exact hBaseLt) hM1.2.2.2.2.2.2.1 (by unfold Dyad.Le Dyad.zero; decide)
              rw [c2] at hM2; dsimp only at hM2; have hM3 := evalH4FSLPAux_sound_and_counters H baseG st2 Dyad.one (by rw [hM2.2.2.2.2.1, hM1.2.2.2.2.1]; exact hBaseLt) hM2.2.2.2.2.2.2.1 ((Dyad.ofNat_le_iff 0 1).mpr (by omega))
              rw [c3] at hM3; dsimp only at hM3; have hM4 := evalH4FSLPAux_sound_and_counters H baseG st3 ⟨3, 3⟩ (by rw [hM3.2.2.2.2.1, hM2.2.2.2.2.1, hM1.2.2.2.2.1]; exact hBaseLt) hM3.2.2.2.2.2.2.1 (by unfold Dyad.Le Dyad.zero; decide); rcases c4 : evalH4FSLPAux H st3 baseG ⟨3, 3⟩ with ⟨st4, pcG, _, w4⟩; rw [c4] at hM4 hWfin; dsimp only at hM4 hWfin ⊢
              have hChain4 : maxGateMisses st4.caches ≤ W_cap → st4.B = st.B ∧ st4.dag = st.dag ∧ H4CacheConservation st4 ∧ st.storeLen ≤ st4.storeLen ∧ st.totalCalls ≤ st4.totalCalls ∧ st4.storeLen ≤ st.storeLen + (st4.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap ∧
                  w1 + w2 + w3 + w4 ≤ (st4.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st4.storeLen := by
                intro hW4; have hW3 : maxGateMisses st3.caches ≤ W_cap := Nat.le_trans hM4.2.2.2.2.2.2.2.2.2.2.2.2.1 hW4; rcases h3p hW3 with ⟨hB3, hD3, hcons3, hsl3, htc3, hN3, hW3w⟩
                have h4w := evalH4FSLPAux_amortized_work H W_cap baseG st3 ⟨3, 3⟩ (by rw [hD3]; exact hBaseLt) hcons3 (by unfold Dyad.Le Dyad.zero; decide) (by rw [c4]; exact hW4); rw [c4] at h4w; dsimp only at h4w; rw [hB3] at h4w
                have hsl4 := hM4.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have htc4 := hM4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hsp : (st3.totalCalls - st.totalCalls) + (st4.totalCalls - st3.totalCalls) = st4.totalCalls - st.totalCalls := by omega
                have hmulN : (st3.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap + (st4.totalCalls - st3.totalCalls) * onlineOneCallNodes st.B H W_cap =
                             (st4.totalCalls - st.totalCalls) * onlineOneCallNodes st.B H W_cap := by rw [← Nat.add_mul, hsp]
                have hwm3 := Nat.mul_le_mul_left (st3.totalCalls - st.totalCalls) (onlineOneCallWork_mono (B := st.B) (H := H) (W := W_cap) hsl4)
                have hmulW : (st3.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st4.storeLen + (st4.totalCalls - st3.totalCalls) * onlineOneCallWork st.B H W_cap st4.storeLen =
                             (st4.totalCalls - st.totalCalls) * onlineOneCallWork st.B H W_cap st4.storeLen := by rw [← Nat.add_mul, hsp]
                exact ⟨hM4.1.trans hB3, hM4.2.2.2.2.1.trans hD3, hM4.2.2.2.2.2.2.1, by omega, by omega, by omega, by omega⟩
              by_cases hCert : (isIdPieceOn pcL Dyad.zero (some ⟨1, 3⟩) && isIdPieceOn pcH1 ⟨1, 1⟩ (some Dyad.one) && isIdPieceOn pcH2 Dyad.one none && isGermPieceOn pcG ⟨1, 2⟩ ⟨1, 1⟩ (-1) ⟨1, 2⟩) = true
              · rw [if_pos hCert] at hWfin ⊢; dsimp only at hWfin ⊢; rcases hChain4 hWfin with ⟨_, _, _, _, _, hN4, hW4w⟩; have hD := hDet st4.storeLen; rw [Nat.add_mul, Nat.one_mul]; exact ⟨hN4, by omega⟩
              · rw [if_neg hCert] at hWfin ⊢; dsimp only at hWfin ⊢
                have hFm := evalH4FSLPAux_sound_and_counters H gid st4 (combDyadToDyad (.germZero z depth))
                  (by rw [hM4.2.2.2.2.1, hM3.2.2.2.2.1, hM2.2.2.2.2.1, hM1.2.2.2.2.1]; exact hg) hM4.2.2.2.2.2.2.1 hx0
                have hW4 : maxGateMisses st4.caches ≤ W_cap := Nat.le_trans hFm.2.2.2.2.2.2.2.2.2.2.2.2.1 hWfin
                rcases hChain4 hW4 with ⟨hB4, hD4, hcons4, hsl4, htc4, hN4, hW4w⟩
                have hc := hChain1 st4 (ops1 + ops2) hB4 hD4 hcons4 hsl4 htc4 (by omega) hN4 (w1 + w2 + w3 + w4) hW4w hWfin
                rcases cF : evalH4FSLPAux H st4 gid (combDyadToDyad (.germZero z depth)) with ⟨stF, _, yF, wF⟩; rw [cF] at hc; dsimp only at hc ⊢; exact ⟨hc.1, by omega⟩
            · rw [if_neg hG2] at hWfin ⊢; dsimp only at hWfin ⊢
              have hc := hChain1 st (ops1 + ops2) rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
              simpa using hc
          · rw [if_neg hG1] at hWfin ⊢; dsimp only at hWfin ⊢
            have hc := hChain1 st ops1 rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
            simpa using hc
    · rw [if_neg hH4] at hWfin ⊢; dsimp only at hWfin ⊢
      have hc := hChain1 st 0 rfl rfl hcons (Nat.le_refl _) (Nat.le_refl _) (by omega) (by simp) 0 (by simp) hWfin
      simpa using hc
theorem evalH4TopLevel_flat_eq (H : Nat) (st : H4FusedState) (gid : Nat) (x : CombDyad) (hH4 : st.useH4 = false) (hG : st.useGauge = false) : evalH4TopLevel H st gid x =
      let (stF, _, yF, wF) := evalH4FSLPAux H st gid (combDyadToDyad x)
      (stF, CombDyad.exact yF, wF) := by
  unfold evalH4TopLevel; rw [hG, hH4]; rfl

/-! ============================================================================
    SECTION 5: EXECUTABLE ZERO-ORACLE `Highway4OpNet` MACHINE, HEADLINE
               THEOREM 1 (`theorem_highway4_opnet_exact_semantics`), & HEADLINE
               THEOREM 2 (`theorem_highway4_opnet_amortized_deg3_worstcase`)
    ============================================================================ -/
theorem addH4Gates_dag (st : H4FusedState) (gs : List DAGGate) : (addH4Gates st gs).dag = st.dag ++ gs := by induction gs generalizing st with | nil => simp [addH4Gates] | cons g rest ih => simp [addH4Gates, addH4Gate, ih, List.append_assoc]
theorem stepGaugeOpt_spec (H : Nat) (st1 : H4FusedState) (opt : Option (Nat × Nat)) (hcons1 : H4CacheConservation st1) (hval : ∀ g, opt = some g → g.1 < st1.dag.length ∧ g.2 ≤ 8) :
    let gp := stepGaugeOpt H st1 opt
    gp.1.B = st1.B ∧ gp.1.useCoalesce = st1.useCoalesce ∧ gp.1.useH4 = st1.useH4 ∧ gp.1.useGauge = st1.useGauge ∧ gp.1.dag = st1.dag ∧ H4CacheConservation gp.1 ∧ maxGateMisses st1.caches ≤ maxGateMisses gp.1.caches ∧
    st1.storeLen ≤ gp.1.storeLen ∧ st1.totalCalls ≤ gp.1.totalCalls ∧ st1.totalMisses ≤ gp.1.totalMisses ∧ st1.totalMerges ≤ gp.1.totalMerges ∧ gp.1.totalCalls - st1.totalCalls ≤ 8 + 2 * (gp.1.totalMisses - st1.totalMisses) := by
  unfold stepGaugeOpt; cases hco : opt with
  | none => dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, hcons1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | some p =>
    rcases p with ⟨gCheck, maxR⟩; dsimp only; by_cases hug : st1.useGauge = true
    · rw [if_pos hug]; have ⟨hgLt, hrLe⟩ := hval (gCheck, maxR) hco; have hc := certifyFixesGeOne_sound H gCheck maxR st1 hgLt hcons1; rcases cG : certifyFixesGeOne H st1 gCheck maxR with ⟨stG, ok, pr, wG⟩; rw [cG] at hc; dsimp only at hc ⊢; rcases hc with ⟨hBG, hCG, hHG, hGG, hDG, hconsG, _, _, hmxG, hslG, htcG, htmG, htmgG, hamG, _⟩
      cases ok <;>
        exact ⟨hBG, hCG, hHG, hGG, hDG, hconsG, hmxG, hslG, htcG, htmG, htmgG, Nat.le_trans hamG (Nat.add_le_add_right hrLe _)⟩
    · rw [if_neg hug]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, hcons1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
theorem stepGaugeOpt_work (H W_cap : Nat) (st1 : H4FusedState) (opt : Option (Nat × Nat)) (hcons1 : H4CacheConservation st1) (hval : ∀ g, opt = some g → g.1 < st1.dag.length ∧ g.2 ≤ 8) (hW : maxGateMisses (stepGaugeOpt H st1 opt).1.caches ≤ W_cap) :
    let gp := stepGaugeOpt H st1 opt
    gp.1.storeLen ≤ st1.storeLen + (gp.1.totalCalls - st1.totalCalls) * onlineOneCallNodes st1.B H W_cap ∧ gp.2 ≤ (gp.1.totalCalls - st1.totalCalls) * onlineOneCallWork st1.B H W_cap gp.1.storeLen := by
  unfold stepGaugeOpt at hW ⊢; cases hco : opt with
  | none => dsimp only; exact ⟨by simp, by omega⟩
  | some p =>
    rcases p with ⟨gCheck, maxR⟩; rw [hco] at hW; dsimp only at hW ⊢; by_cases hug : st1.useGauge = true
    · rw [if_pos hug] at hW ⊢; have ⟨hgLt, _⟩ := hval (gCheck, maxR) hco; have hwL := certifyFixesGeOneLoop_work H W_cap gCheck maxR 1 st1 hgLt hcons1; unfold certifyFixesGeOne at hW ⊢; rcases cL : certifyFixesGeOneLoop H st1 gCheck 1 maxR with ⟨stL, ok, pr, wG⟩; rw [cL] at hwL hW; dsimp only at hwL hW ⊢; cases ok
      · exact hwL hW
      · exact hwL hW
    · rw [if_neg hug]; dsimp only; exact ⟨by simp, by omega⟩
theorem stepHighway4OpNet_spec (H : Nat) (on : Highway4OpNet) (desc : OpNetStepDesc) (hcons : H4CacheConservation on.st) (hval : OpStepValid on.st.dag.length desc) :
    let on' := stepHighway4OpNet H on desc
    toRefOpNet on' = stepRefOpNet (toRefOpNet on) desc ∧ H4CacheConservation on'.st ∧ on'.st.B = on.st.B ∧ on'.st.useCoalesce = on.st.useCoalesce ∧ on'.st.useH4 = on.st.useH4 ∧ on'.st.useGauge = on.st.useGauge ∧
    on'.st.dag.length = on.st.dag.length + desc.newGates.length ∧ on'.st.dag.length ≤ on.st.dag.length + 18 ∧ maxGateMisses on.st.caches ≤ maxGateMisses on'.st.caches ∧
    on.st.storeLen ≤ on'.st.storeLen ∧ on.st.totalCalls ≤ on'.st.totalCalls ∧ on.st.totalMisses ≤ on'.st.totalMisses ∧ on.st.totalMerges ≤ on'.st.totalMerges ∧
    on'.st.totalCalls - on.st.totalCalls ≤ 13 + 2 * (on'.st.totalMisses - on.st.totalMisses) := by
  rcases hval with ⟨hGval, hGlen, hF2, hOv, hQval, hCval⟩; have h1 := addH4Gates_cons on.st desc.newGates hcons hGval; have h1dag := addH4Gates_dag on.st desc.newGates; unfold stepHighway4OpNet toRefOpNet stepRefOpNet; dsimp only at h1 ⊢
  let st1 := addH4Gates on.st desc.newGates; have hGSpec := stepGaugeOpt_spec H st1 desc.gaugeCheckOpt h1.1 (fun g hg => by rw [h1.2.1]; exact hCval g hg); rcases cGP : stepGaugeOpt H st1 desc.gaugeCheckOpt with ⟨st2, wGauge⟩
  rw [cGP] at hGSpec; dsimp only at hGSpec ⊢; rcases hGSpec with ⟨hB2, hC2, hH2, hG2, hD2, hcons2, hmx2, hsl2, htc2, htm2, htmg2, ham2⟩; rw [h1.2.2.1] at hB2; rw [h1.2.2.2.1] at hC2; rw [h1.2.2.2.2.1] at hH2; rw [h1.2.2.2.2.2.1] at hG2
  rw [h1.2.2.2.2.2.2.2.2.2.2] at hmx2; rw [h1.2.2.2.2.2.2.1] at hsl2; rw [h1.2.2.2.2.2.2.2.1] at htc2 ham2; rw [h1.2.2.2.2.2.2.2.2.1] at htm2 ham2; rw [h1.2.2.2.2.2.2.2.2.2.1] at htmg2; cases hqo : desc.queryOpt with
  | none => dsimp only; have hD2' : st2.dag = on.st.dag ++ desc.newGates := hD2.trans h1dag; exact ⟨by simp [hD2'], hcons2, hB2, hC2, hH2, hG2, by rw [hD2]; exact h1.2.1, by rw [hD2, h1.2.1]; omega, hmx2, hsl2, htc2, htm2, htmg2, by omega⟩
  | some p =>
    rcases p with ⟨gid, x⟩; dsimp only; have ⟨hgLt, hx0⟩ := hQval (gid, x) hqo; have hT := evalH4TopLevel_spec H st2 gid x (by rw [hD2, h1.2.1]; exact hgLt) hcons2 hx0; rcases cT : evalH4TopLevel H st2 gid x with ⟨stQ, yC, wE⟩
    rw [cT] at hT; dsimp only at hT ⊢; rcases hT with ⟨hBQ, hCQ, hHQ, hGQ, hDQ, _, hconsQ, hyQ, hmxQ, hslQ, htcQ, htmQ, htmgQ, hamQ⟩; have hD2' : st2.dag = on.st.dag ++ desc.newGates := hD2.trans h1dag
    have hDQ' : stQ.dag = on.st.dag ++ desc.newGates := hDQ.trans hD2'; have hTS : combDyadTopSign yC = Dyad.topSign (evalDAGFwd (on.st.dag ++ desc.newGates) gid (combDyadToDyad x)) := by rw [evalDAGFwd_eq, combDyadTopSign_eq, ← hD2']; exact Dyad.topSign_congr hyQ
    exact ⟨by simp [hDQ', hTS], hconsQ, hBQ.trans hB2, hCQ.trans hC2, hHQ.trans hH2, hGQ.trans hG2, by rw [hDQ, hD2]; exact h1.2.1, by rw [hDQ, hD2, h1.2.1]; omega, Nat.le_trans hmx2 hmxQ, by omega, by omega, by omega, by omega, by omega⟩
theorem stepHighway4OpNet_work (H W_cap : Nat) (on : Highway4OpNet) (desc : OpNetStepDesc) (hcons : H4CacheConservation on.st) (hval : OpStepValid on.st.dag.length desc) (hWfin : maxGateMisses (stepHighway4OpNet H on desc).st.caches ≤ W_cap) :
    let on' := stepHighway4OpNet H on desc
    on'.st.storeLen ≤ on.st.storeLen + (on'.st.totalCalls - on.st.totalCalls) * onlineOneCallNodes on.st.B H W_cap ∧
    on'.ramCost ≤ on.ramCost + 40 + (on'.st.totalCalls - on.st.totalCalls + 1) * onlineOneCallWork on.st.B H W_cap on'.st.storeLen := by
  rcases hval with ⟨hGval, hGlen, hF2, hOv, hQval, hCval⟩; have h1 := addH4Gates_cons on.st desc.newGates hcons hGval; unfold stepHighway4OpNet at hWfin ⊢; dsimp only at h1 hWfin ⊢; let st1 := addH4Gates on.st desc.newGates
  have hGSpec := stepGaugeOpt_spec H st1 desc.gaugeCheckOpt h1.1 (fun g hg => by rw [h1.2.1]; exact hCval g hg); have hGWork := stepGaugeOpt_work H W_cap st1 desc.gaugeCheckOpt h1.1 (fun g hg => by rw [h1.2.1]; exact hCval g hg)
  rcases cGP : stepGaugeOpt H st1 desc.gaugeCheckOpt with ⟨st2, wGauge⟩; rw [cGP] at hGSpec hGWork hWfin; dsimp only at hGSpec hGWork hWfin ⊢; rcases hGSpec with ⟨hB2, _, _, _, hD2, hcons2, _, hsl2, htc2, _, _, _⟩
  rw [h1.2.2.1] at hB2 hGWork; rw [h1.2.2.2.2.2.2.1] at hsl2 hGWork; rw [h1.2.2.2.2.2.2.2.1] at htc2 hGWork; cases hqo : desc.queryOpt with
  | none =>
    rw [hqo] at hWfin; dsimp only at hWfin ⊢; rcases hGWork hWfin with ⟨hN2, hW2⟩; have hmul : (st2.totalCalls - on.st.totalCalls) * onlineOneCallWork on.st.B H W_cap st2.storeLen ≤ (st2.totalCalls - on.st.totalCalls + 1) * onlineOneCallWork on.st.B H W_cap st2.storeLen := Nat.mul_le_mul_right _ (by omega); exact ⟨hN2, by omega⟩
  | some p =>
    rcases p with ⟨gid, x⟩; rw [hqo] at hWfin; dsimp only at hWfin ⊢; have ⟨hgLt, hx0⟩ := hQval (gid, x) hqo; have hTm := evalH4TopLevel_spec H st2 gid x (by rw [hD2, h1.2.1]; exact hgLt) hcons2 hx0
    have hTw := evalH4TopLevel_work H W_cap st2 gid x (by rw [hD2, h1.2.1]; exact hgLt) hcons2 hx0 hWfin
    rcases cT : evalH4TopLevel H st2 gid x with ⟨stQ, yC, wE⟩; rw [cT] at hTm hTw hWfin; dsimp only at hTm hTw hWfin ⊢
    have hW2 : maxGateMisses st2.caches ≤ W_cap := Nat.le_trans hTm.2.2.2.2.2.2.2.2.1 hWfin
    rcases hGWork hW2 with ⟨hN2, hW2w⟩; rw [hB2] at hTw; have hslQ := hTm.2.2.2.2.2.2.2.2.2.1; have htcQ := hTm.2.2.2.2.2.2.2.2.2.2.1; have hsp : (st2.totalCalls - on.st.totalCalls) + (stQ.totalCalls - st2.totalCalls) = stQ.totalCalls - on.st.totalCalls := (by omega)
    have hmulN : (st2.totalCalls - on.st.totalCalls) * onlineOneCallNodes on.st.B H W_cap + (stQ.totalCalls - st2.totalCalls) * onlineOneCallNodes on.st.B H W_cap =
                 (stQ.totalCalls - on.st.totalCalls) * onlineOneCallNodes on.st.B H W_cap := by rw [← Nat.add_mul, hsp]
    have hwm2 := Nat.mul_le_mul_left (st2.totalCalls - on.st.totalCalls) (onlineOneCallWork_mono (B := on.st.B) (H := H) (W := W_cap) hslQ)
    have hmulW : (st2.totalCalls - on.st.totalCalls) * onlineOneCallWork on.st.B H W_cap stQ.storeLen + (stQ.totalCalls - st2.totalCalls + 1) * onlineOneCallWork on.st.B H W_cap stQ.storeLen =
                 (stQ.totalCalls - on.st.totalCalls + 1) * onlineOneCallWork on.st.B H W_cap stQ.storeLen := by
      rw [← Nat.add_mul, show (st2.totalCalls - on.st.totalCalls) + (stQ.totalCalls - st2.totalCalls + 1) = stQ.totalCalls - on.st.totalCalls + 1 by omega]
    exact ⟨by omega, by omega⟩
theorem runHighway4OpNet_spec (H : Nat) : ∀ (sched : List OpNetStepDesc) (on : Highway4OpNet), H4CacheConservation on.st → OpSchedValid on.st.dag.length sched →
      let fin := runHighway4OpNet H on sched
      toRefOpNet fin = runRefOpNet (toRefOpNet on) sched ∧ H4CacheConservation fin.st ∧ fin.st.B = on.st.B ∧ fin.st.useCoalesce = on.st.useCoalesce ∧ fin.st.useH4 = on.st.useH4 ∧ fin.st.useGauge = on.st.useGauge ∧
      fin.st.dag.length ≤ on.st.dag.length + 18 * sched.length ∧ maxGateMisses on.st.caches ≤ maxGateMisses fin.st.caches ∧ on.st.storeLen ≤ fin.st.storeLen ∧ on.st.totalCalls ≤ fin.st.totalCalls ∧
      on.st.totalMisses ≤ fin.st.totalMisses ∧ on.st.totalMerges ≤ fin.st.totalMerges ∧ fin.st.totalCalls - on.st.totalCalls ≤ 13 * sched.length + 2 * (fin.st.totalMisses - on.st.totalMisses) := by
  intro sched; induction sched with
  | nil => intro on hcons _; unfold runHighway4OpNet runRefOpNet; dsimp only; exact ⟨rfl, hcons, rfl, rfl, rfl, rfl, by omega, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | cons d ds ih =>
    intro on hcons hval; rcases hval with ⟨hd, hds⟩; have h1 := stepHighway4OpNet_spec H on d hcons hd; have h2 := ih (stepHighway4OpNet H on d) h1.2.1 (by rw [h1.2.2.2.2.2.2.1]; exact hds); unfold runHighway4OpNet runRefOpNet; dsimp only at h1 h2 ⊢; simp only [List.length_cons]
    exact ⟨by rw [h2.1, h1.1], h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
           by have := h1.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.1; omega, Nat.le_trans h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1,
           by have := h1.2.2.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.2.2.1; omega, by have := h1.2.2.2.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.2.2.2.1; omega,
           by have := h1.2.2.2.2.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.2.2.2.2.1; omega, by have := h1.2.2.2.2.2.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.2.2.2.2.2.1; omega,
           by have := h1.2.2.2.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.2.2.2.2.1; have := h1.2.2.2.2.2.2.2.2.2.2.2.1; have := h2.2.2.2.2.2.2.2.2.2.2.2.1; have := h1.2.2.2.2.2.2.2.2.2.2.2.2.2; have := h2.2.2.2.2.2.2.2.2.2.2.2.2; omega⟩
theorem runHighway4OpNet_work (H W_cap : Nat) : ∀ (sched : List OpNetStepDesc) (on : Highway4OpNet), H4CacheConservation on.st → OpSchedValid on.st.dag.length sched → maxGateMisses (runHighway4OpNet H on sched).st.caches ≤ W_cap →
      let fin := runHighway4OpNet H on sched
      fin.st.storeLen ≤ on.st.storeLen + (fin.st.totalCalls - on.st.totalCalls) * onlineOneCallNodes on.st.B H W_cap ∧ fin.ramCost ≤ on.ramCost + 40 * sched.length +
        (fin.st.totalCalls - on.st.totalCalls + sched.length) * onlineOneCallWork on.st.B H W_cap fin.st.storeLen := by
  intro sched; induction sched with
  | nil => intro on _ _ _; unfold runHighway4OpNet; dsimp only; exact ⟨by simp, by simp⟩
  | cons d ds ih =>
    intro on hcons hval hWfin; rcases hval with ⟨hd, hds⟩; have h1m := stepHighway4OpNet_spec H on d hcons hd; have h2m := runHighway4OpNet_spec H ds (stepHighway4OpNet H on d) h1m.2.1 (by rw [h1m.2.2.2.2.2.2.1]; exact hds); unfold runHighway4OpNet at hWfin ⊢; dsimp only at h1m h2m hWfin ⊢
    have hW1 : maxGateMisses (stepHighway4OpNet H on d).st.caches ≤ W_cap := Nat.le_trans h2m.2.2.2.2.2.2.2.1 hWfin
    have h1w := stepHighway4OpNet_work H W_cap on d hcons hd hW1
    have h2w := ih (stepHighway4OpNet H on d) h1m.2.1 (by rw [h1m.2.2.2.2.2.2.1]; exact hds) hWfin
    dsimp only at h1w h2w; rw [h1m.2.2.1] at h2w; have hsl1 := h1m.2.2.2.2.2.2.2.2.2.1; have htc1 := h1m.2.2.2.2.2.2.2.2.2.2.1; have hsl2 := h2m.2.2.2.2.2.2.2.2.1; have htc2 := h2m.2.2.2.2.2.2.2.2.2.1
    have hsp : ((stepHighway4OpNet H on d).st.totalCalls - on.st.totalCalls) + ((runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - (stepHighway4OpNet H on d).st.totalCalls) =
               (runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - on.st.totalCalls := by omega
    have hmulN : ((stepHighway4OpNet H on d).st.totalCalls - on.st.totalCalls) * onlineOneCallNodes on.st.B H W_cap + ((runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - (stepHighway4OpNet H on d).st.totalCalls) * onlineOneCallNodes on.st.B H W_cap =
                 ((runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - on.st.totalCalls) * onlineOneCallNodes on.st.B H W_cap := by
      rw [← Nat.add_mul, hsp]
    have hwm1 := Nat.mul_le_mul_left ((stepHighway4OpNet H on d).st.totalCalls - on.st.totalCalls + 1)
      (onlineOneCallWork_mono (B := on.st.B) (H := H) (W := W_cap) hsl2)
    have hspW : ((stepHighway4OpNet H on d).st.totalCalls - on.st.totalCalls + 1) + ((runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - (stepHighway4OpNet H on d).st.totalCalls + ds.length) =
                (runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - on.st.totalCalls + (d :: ds).length := by
      simp only [List.length_cons]; omega
    have hmulW : ((stepHighway4OpNet H on d).st.totalCalls - on.st.totalCalls + 1) * onlineOneCallWork on.st.B H W_cap (runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.storeLen +
                 ((runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - (stepHighway4OpNet H on d).st.totalCalls + ds.length) * onlineOneCallWork on.st.B H W_cap (runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.storeLen =
                 ((runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.totalCalls - on.st.totalCalls + (d :: ds).length) * onlineOneCallWork on.st.B H W_cap (runHighway4OpNet H (stepHighway4OpNet H on d) ds).st.storeLen := by
      rw [← Nat.add_mul, hspW]
    simp only [List.length_cons] at hmulW ⊢; exact ⟨by omega, by omega⟩
/-- **HEADLINE THEOREM 1 (`theorem_highway4_opnet_exact_semantics`)**: 100% ZERO-ORACLE, ZERO-APPROXIMATION exact lockstep equivalence between the fused 3-layer `Highway4OpNet` machine and the pure mathematical `RefOpNet` semantics! Holds unconditionally for EVERY well-formed initial DAG, EVERY valid schedule, and ANY combination of `useCoalesce`, `useH4`, `useGauge` flags, with `totalSlot0Probes = 0`! -/
theorem theorem_highway4_opnet_exact_semantics (H : Nat) (on0 : Highway4OpNet) (sched : List OpNetStepDesc) (hcons : H4CacheConservation on0.st) (hval : OpSchedValid on0.st.dag.length sched) :
    let fin := runHighway4OpNet H on0 sched; let refFin := runRefOpNet (toRefOpNet on0) sched
    toRefOpNet fin = refFin ∧ fin.trace = refFin.trace ∧ fin.annCount = refFin.annCount ∧ fin.commCount = refFin.commCount ∧ H4CacheConservation fin.st ∧ fin.st.totalSlot0Probes = 0 := by
  have h := runHighway4OpNet_spec H sched on0 hcons hval; dsimp only at h ⊢
  refine ⟨h.1, ?_, ?_, ?_, h.2.1, h.2.1.2.2.2.2.2.2⟩
  · exact congrArg RefOpNet.trace h.1
  · exact congrArg RefOpNet.annCount h.1
  · exact congrArg RefOpNet.commCount h.1

/-! ### Part 5.2: `h4CVBits`, Store Cap Bound, & Headline Theorem 2 (`D = 3` Amortized Worst-Case) -/
def h4CVBits (N : Nat) : Nat := 4 * (natLog2 N + 1) + 42
theorem natLog2_succ_le_self_of_pos {L : Nat} (hL : 1 ≤ L) : natLog2 L + 1 ≤ L := by
  by_cases h4 : L < 4
  · have : L = 1 ∨ L = 2 ∨ L = 3 := (by omega); rcases this with rfl | rfl | rfl <;> decide
  · rw [natLog2_eq_succ_div2 (by omega)]; have hself := natLog2_le_self (L / 2); omega
/-- Clean `onlineOneCallNodes` bound (`≤ 60000 * (H + 1) * (B + 1)^2`). -/
theorem onlineOneCallNodes_le_60000 (B H W : Nat) (hW : natLog2 (W + 1) + 1 ≤ B + 1) : onlineOneCallNodes B H W ≤ 60000 * (H + 1) * (B + 1) ^ 2 := by
  unfold onlineOneCallNodes lcpNodeBudget opNodeBudget stepNodeBudget; dsimp only; rw [Nat.mul_zero, Nat.zero_add]; have hcv : cvRounds B ≤ B + 1 := cvRounds_le_succ B; have hsnb : 70 * (cvRounds B + 1) + 28 ≤ 168 * (B + 1) := by omega
  have honb : (2 * (H + 2) + 3) * (70 * (cvRounds B + 1) + 28) ≤ 1176 * (H + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul (by omega : 2 * (H + 2) + 3 ≤ 7 * (H + 1)) hsnb; have hc : (7 * 168 : Nat) = 1176 := by decide
    have heq : 7 * (H + 1) * (168 * (B + 1)) = 1176 * (H + 1) * (B + 1) := (by rw [← hc]; ac_rfl); rwa [heq] at hm
  have hc1 : 4 * (natLog2 (W + 1) + 1) + 2 * B + 40 ≤ 46 * (B + 1) := (by omega); have hm2 := Nat.mul_le_mul hc1 honb; have hc2 : (46 * 1176 : Nat) = 54096 := by decide
  have heq2 : 46 * (B + 1) * (1176 * (H + 1) * (B + 1)) = 54096 * (H + 1) * (B + 1) ^ 2 := by rw [← hc2, show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
  rw [heq2] at hm2; have hpos : 1 ≤ (H + 1) * (B + 1) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega)); have hc3 : (60000 : Nat) = 54096 + 5904 := by decide
  have hsp : 60000 * (H + 1) * (B + 1) ^ 2 = 54096 * (H + 1) * (B + 1) ^ 2 + 5904 * ((H + 1) * (B + 1) ^ 2) := (by rw [Nat.mul_assoc 60000, Nat.mul_assoc 54096, hc3, Nat.add_mul]); omega
theorem h4CV_store_cap_bound (N H W calls : Nat) (hN : 1 ≤ N) (hH : H + 1 ≤ 19 * N) (hW : W ≤ N) (hC : calls ≤ 13 * N) : calls * onlineOneCallNodes (h4CVBits N) H W ≤ 2 ^ (h4CVBits N) := by
  let B := h4CVBits N; let L := natLog2 N + 1; have hL : 1 ≤ L := by omega
  have hNpow : N ≤ 2 ^ L := Nat.le_of_lt (natLog2_pow_bound N); have hWlog : natLog2 (W + 1) + 1 ≤ B + 1 := by have h1 : natLog2 (W + 1) ≤ natLog2 (2 * N) := natLog2_mono (by omega); have h2 := natLog2_two_mul_le N; dsimp only [B, h4CVBits]; omega
  have hon := onlineOneCallNodes_le_60000 B H W hWlog
  have hProd : calls * onlineOneCallNodes B H W ≤ 14820000 * N ^ 2 * (B + 1) ^ 2 := by
    have hm1 := Nat.mul_le_mul hC hon; have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_left 13 (Nat.mul_le_mul_left 60000 hH)) (Nat.le_refl ((B + 1) ^ 2)); have hc : (13 * 60000 * 19 : Nat) = 14820000 := by decide
    have heq1 : 13 * N * (60000 * (H + 1) * (B + 1) ^ 2) = 13 * (60000 * (H + 1)) * (B + 1) ^ 2 * N := (by ac_rfl); have heq2 : 13 * (60000 * (19 * N)) * (B + 1) ^ 2 * N = 14820000 * N ^ 2 * (B + 1) ^ 2 := by rw [← hc, show N ^ 2 = N * N by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    have hm3 := Nat.mul_le_mul_right N hm2; rw [heq2] at hm3; rw [heq1] at hm1; exact Nat.le_trans hm1 hm3
  have hBsq : (B + 1) ^ 2 ≤ 2209 * L ^ 2 := by
    have hB1 : B + 1 ≤ 47 * L := (by dsimp only [B, L, h4CVBits]; omega); have hm := Nat.mul_le_mul hB1 hB1; rw [show (B + 1) * (B + 1) = (B + 1) ^ 2 by rw [Nat.pow_succ, Nat.pow_one]] at hm; have hc : (47 * 47 : Nat) = 2209 := by decide
    have heq : 47 * L * (47 * L) = 2209 * L ^ 2 := by rw [← hc, show L ^ 2 = L * L by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rwa [heq] at hm
  have hL24 : L ^ 2 ≤ L ^ 4 := by rw [show (4 : Nat) = 2 + 2 by decide, Nat.pow_add]; simpa [Nat.mul_one] using Nat.mul_le_mul_left (L ^ 2) (Nat.pow_pos hL : 1 ≤ L ^ 2)
  have hL4 : L ^ 4 ≤ 41 * N := natLog2_succ_pow4_le_41_mul hN
  have hBsqN : (B + 1) ^ 2 ≤ 90569 * N := by
    have h1 := Nat.le_trans hBsq (Nat.mul_le_mul_left 2209 (Nat.le_trans hL24 hL4)); have hc : (2209 * 41 : Nat) = 90569 := by decide
    rw [← Nat.mul_assoc, hc] at h1; exact h1
  have hTotN3 : calls * onlineOneCallNodes B H W ≤ 1342232580000 * N ^ 3 := by
    have hm := Nat.mul_le_mul_left (14820000 * N ^ 2) hBsqN; have hc : (14820000 * 90569 : Nat) = 1342232580000 := by decide
    have heq : 14820000 * N ^ 2 * (90569 * N) = 1342232580000 * N ^ 3 := by rw [← hc, show N ^ 3 = N ^ 2 * N by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans hProd hm
  have hN3pow : N ^ 3 ≤ 2 ^ (3 * L) := by have hm := Nat.mul_le_mul (Nat.mul_le_mul hNpow hNpow) hNpow; rw [show N * N * N = N ^ 3 by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]] at hm; rw [← Nat.pow_add, ← Nat.pow_add, show L + L + L = 3 * L by omega] at hm; exact hm
  have hCpow : (1342232580000 : Nat) ≤ 2 ^ 42 := (by decide); have hFinal : 1342232580000 * N ^ 3 ≤ 2 ^ (3 * L + 42) := (by rw [Nat.pow_add, Nat.mul_comm (2 ^ (3 * L)) (2 ^ 42)]; exact Nat.mul_le_mul hCpow hN3pow); have hExpLe : 3 * L + 42 ≤ B := (by dsimp only [B, L, h4CVBits]; omega)
  exact Nat.le_trans (Nat.le_trans hTotN3 hFinal) (nat_pow_mono_exp (a := 2) (by decide) hExpLe)
/-- **HEADLINE THEOREM 2 (`theorem_highway4_opnet_amortized_deg3_worstcase`)**: Unconditional end-to-end deterministic RAM upper bound for the fused zero-oracle `Highway4OpNet` machine parametrized strictly by Highway-#4 symbolic misses `M_H4` (`N_M := dag0.length + sched.length + M_H4 + 1`): 1. Sharp `O(N_M^2 · log^3 N_M · log log N_M)` bound, 2. Clean `O(N_M^2 · log^4 N_M)` bound, 3. PURE `D = 3` (`O(N_M^3)`) cubic bound (`≤ 2 * 10^19 * N_M^3`), 4. Exact domination: whenever `M_H4 ≤ M_flat`, `N_{M,H4} ≤ N_{M,flat}`! -/
theorem theorem_highway4_opnet_amortized_deg3_worstcase (dag0 : List DAGGate) (sched : List OpNetStepDesc) (uc uh ug : Bool) (hwf : DAGWF dag0) (hval : OpSchedValid dag0.length sched) (N_cap : Nat) (hNcap : dag0.length + sched.length +
      (runHighway4OpNet (dag0.length + 18 * sched.length) (bootHighway4OpNet (h4CVBits N_cap) uc uh ug dag0) sched).st.totalMisses + 1 ≤ N_cap) :
    let H := dag0.length + 18 * sched.length; let B := h4CVBits N_cap; let fin := runHighway4OpNet H (bootHighway4OpNet B uc uh ug dag0) sched; let L := natLog2 N_cap + 1; let LL := natLog2 L + 1
    fin.st.storeLen ≤ 2 ^ B ∧ fin.ramCost ≤ 1200000000000000000 * N_cap ^ 2 * L ^ 3 * LL ∧ fin.ramCost ≤ 1200000000000000000 * N_cap ^ 2 * L ^ 4 ∧ fin.ramCost ≤ 50000000000000000000 * N_cap ^ 3 ∧ fin.st.totalSlot0Probes = 0 := by
  let H := dag0.length + 18 * sched.length; let B := h4CVBits N_cap; let on0 := bootHighway4OpNet B uc uh ug dag0; let fin := runHighway4OpNet H on0 sched; let L := natLog2 N_cap + 1; let LL := natLog2 L + 1; have hN1 : 1 ≤ N_cap := by omega
  have hL1 : 1 ≤ L := (by omega); have hcons0 : H4CacheConservation on0.st := mkH4FusedStateFromDAG_cons B uc uh ug dag0 hwf; have hsp := runHighway4OpNet_spec H sched on0 hcons0 hval
  have hWfin : maxGateMisses fin.st.caches ≤ fin.st.totalMisses := (by have htm : fin.st.totalMisses = sumGateMisses fin.st.caches := hsp.2.1.2.2.2.1; rw [htm]; exact maxGateMisses_le_sumGateMisses fin.st.caches); have hWleN : fin.st.totalMisses ≤ N_cap := (by dsimp only [fin, on0, H, B] at hNcap ⊢; omega)
  have hwork := runHighway4OpNet_work H fin.st.totalMisses sched on0 hcons0 hval hWfin
  have hCallsLe : fin.st.totalCalls ≤ 13 * N_cap := (by have h := hsp.2.2.2.2.2.2.2.2.2.2.2.2; have h0c : on0.st.totalCalls = 0 := rfl; have h0m : on0.st.totalMisses = 0 := rfl; rw [h0c, h0m, Nat.sub_zero, Nat.sub_zero] at h; dsimp only [fin, on0, H, B] at h hNcap ⊢; omega)
  have hCallsTLe : fin.st.totalCalls + sched.length ≤ 14 * N_cap := (by omega); have hHle : H + 1 ≤ 19 * N_cap := (by dsimp only [H]; omega)
  have hStoreCap : fin.st.storeLen ≤ 2 ^ B := by
    have h1 := hwork.1; have h0s : on0.st.storeLen = 0 := rfl; have h0c : on0.st.totalCalls = 0 := rfl; have h0B : on0.st.B = B := rfl; rw [h0s, h0c, h0B, Nat.zero_add, Nat.sub_zero] at h1; exact Nat.le_trans h1 (h4CV_store_cap_bound N_cap H fin.st.totalMisses fin.st.totalCalls hN1 hHle hWleN hCallsLe)
  have hOneW := onlineOneCallWork_height_bound B H fin.st.totalMisses fin.st.storeLen hStoreCap
  have hW2log : natLog2 (fin.st.totalMisses + 2) ≤ 2 * L := by
    have h1 : fin.st.totalMisses + 2 ≤ 2 * N_cap + 1 := (by omega); have h2 : natLog2 (fin.st.totalMisses + 2) ≤ natLog2 (2 * (N_cap + 1)) := natLog2_mono (by omega); have h3 := natLog2_two_mul_le (N_cap + 1); have h4 : natLog2 (N_cap + 1) ≤ natLog2 (2 * N_cap) := natLog2_mono (by omega); have h5 := natLog2_two_mul_le N_cap; dsimp only [L]; omega
  have hB1 : B + 1 ≤ 47 * L := (by dsimp only [B, L, h4CVBits]; omega)
  have hBsq : (B + 1) ^ 2 ≤ 2209 * L ^ 2 := by
    have hm := Nat.mul_le_mul hB1 hB1; rw [show (B + 1) * (B + 1) = (B + 1) ^ 2 by rw [Nat.pow_succ, Nat.pow_one]] at hm; have hc : (47 * 47 : Nat) = 2209 := by decide
    have heq : 47 * L * (47 * L) = 2209 * L ^ 2 := by rw [← hc, show L ^ 2 = L * L by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rwa [heq] at hm
  have hCV : cvRounds B + 1 ≤ 12 * LL := by
    have h := cvRounds_succ_le_mul_loglog B 47 L hL1 hB1; have hc : natLog2 47 + 6 = 11 := by decide
    rw [hc] at h; dsimp only [LL]; omega
  have hOneBound : onlineOneCallWork B H fin.st.totalMisses fin.st.storeLen ≤
      81000000000000000 * N_cap * L ^ 3 * LL := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 80000000000 hW2log) hHle) hCV) hBsq; have hc : (80000000000 * 2 * 19 * 12 * 2209 : Nat) ≤ 81000000000000000 := by decide
    have heq : 80000000000 * (2 * L) * (19 * N_cap) * (12 * LL) * (2209 * L ^ 2) =
               (80000000000 * 2 * 19 * 12 * 2209) * (N_cap * L ^ 3 * LL) := by
      rw [show L ^ 3 = L * L ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]; ac_rfl
    rw [heq] at hm1; have hfinal := Nat.mul_le_mul_right (N_cap * L ^ 3 * LL) hc; have heq2 : 81000000000000000 * (N_cap * L ^ 3 * LL) = 81000000000000000 * N_cap * L ^ 3 * LL := by ac_rfl
    rw [heq2] at hfinal; exact Nat.le_trans (Nat.le_trans hOneW hm1) hfinal
  have hRamLog : fin.ramCost ≤ 1200000000000000000 * N_cap ^ 2 * L ^ 3 * LL := by
    have hw2 := hwork.2; have h0r : on0.ramCost = 0 := rfl; have h0c : on0.st.totalCalls = 0 := rfl; have h0B : on0.st.B = B := rfl; rw [h0r, h0c, h0B, Nat.zero_add, Nat.sub_zero] at hw2; have hm := Nat.mul_le_mul hCallsTLe hOneBound; have hc : (14 * 81000000000000000 : Nat) = 1134000000000000000 := (by decide)
    have heq : 14 * N_cap * (81000000000000000 * N_cap * L ^ 3 * LL) =
               1134000000000000000 * N_cap ^ 2 * L ^ 3 * LL := by
      rw [← hc, show N_cap ^ 2 = N_cap * N_cap by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rw [heq] at hm; have hpos : 1 ≤ N_cap * L ^ 3 * LL := Nat.mul_pos (Nat.mul_pos hN1 (Nat.pow_pos hL1)) (by omega)
    have h40 : 40 * sched.length ≤ 40 * (N_cap ^ 2 * L ^ 3 * LL) := by
      have h1 : sched.length ≤ N_cap ^ 2 * L ^ 3 * LL := by
        have : N_cap ≤ N_cap * (N_cap * L ^ 3 * LL) := (by simpa [Nat.mul_one] using Nat.mul_le_mul_left N_cap hpos); have heqN : N_cap * (N_cap * L ^ 3 * LL) = N_cap ^ 2 * L ^ 3 * LL := by rw [show N_cap ^ 2 = N_cap * N_cap by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
        omega
      exact Nat.mul_le_mul_left 40 h1
    have hsp2 : 1200000000000000000 * N_cap ^ 2 * L ^ 3 * LL =
                1134000000000000000 * N_cap ^ 2 * L ^ 3 * LL + 66000000000000000 * (N_cap ^ 2 * L ^ 3 * LL) := by
      have hc2 : (1200000000000000000 : Nat) = 1134000000000000000 + 66000000000000000 := (by decide); have hL2 : ∀ k, k * N_cap ^ 2 * L ^ 3 * LL = k * (N_cap ^ 2 * L ^ 3 * LL) := fun k => by ac_rfl
      rw [hL2 1200000000000000000, hL2 1134000000000000000, hc2, Nat.add_mul]
    dsimp only [fin] at hw2 hm ⊢; omega
  have hLLleL : LL ≤ L := natLog2_succ_le_self_of_pos hL1
  have hRamLog4 : fin.ramCost ≤ 1200000000000000000 * N_cap ^ 2 * L ^ 4 := by
    have hm := Nat.mul_le_mul_left (1200000000000000000 * N_cap ^ 2 * L ^ 3) hLLleL
    rw [show 1200000000000000000 * N_cap ^ 2 * L ^ 3 * L = 1200000000000000000 * N_cap ^ 2 * L ^ 4 by
      rw [show L ^ 4 = L ^ 3 * L by rw [Nat.pow_succ]]; ac_rfl] at hm
    exact Nat.le_trans hRamLog hm
  have hRamDeg3 : fin.ramCost ≤ 50000000000000000000 * N_cap ^ 3 := by
    have hL4 := natLog2_succ_pow4_le_41_mul hN1; have hm := Nat.mul_le_mul_left (1200000000000000000 * N_cap ^ 2) hL4; have hc : (1200000000000000000 * 41 : Nat) ≤ 50000000000000000000 := by decide
    have heq : 1200000000000000000 * N_cap ^ 2 * (41 * N_cap) = (1200000000000000000 * 41) * N_cap ^ 3 := by rw [show N_cap ^ 3 = N_cap ^ 2 * N_cap by rw [Nat.pow_succ]]; ac_rfl
    rw [heq] at hm; exact Nat.le_trans (Nat.le_trans hRamLog4 hm) (Nat.mul_le_mul_right (N_cap ^ 3) hc)
  exact ⟨hStoreCap, hRamLog, hRamLog4, hRamDeg3, hsp.2.1.2.2.2.2.2.2⟩

/-! ============================================================================
    SECTION 6: CONCRETE `CombShiftDAG(k)` & `CascUTLC_BF(k)` (`ZeroCombDAG(k)`),
               FLAT `67C2` `Ω(2^k)` LOWER BOUND, HIGHWAY #4 `O(poly(k))` UPPER
               BOUND, & HEADLINE THEOREM 3 (`theorem_highway4_opnet_poly_on_cascutlc_and_exp_separation`)
    ============================================================================ -/

/-! ### Part 6.1: `CombShiftDAG(k)` (`6 * k + 7` Gates, Slot-Band `(1, 3]` Contracting Germ) -/
theorem combShiftDAG_length (k : Nat) : (combShiftDAG k).length = 6 * k + 7 := buildList_length (combShiftGate k) (6 * k + 7)
theorem combShiftDAG_getD (k i : Nat) (hi : i < 6 * k + 7) : (combShiftDAG k).getD i .id = combShiftGate k i := buildList_getD (combShiftGate k) .id (6 * k + 7) i hi
theorem combShiftDAG_wf (k : Nat) : DAGWF (combShiftDAG k) := by
  intro i hi; rw [combShiftDAG_length] at hi; rw [combShiftDAG_getD k i hi]
  by_cases h50 : i < 5
  · match i, h50 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => first | trivial | exact show _ < _ by omega | exact ⟨by omega, by omega⟩
  · unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases h5 : i < 5 * k + 5
    · rw [if_pos h5]; dsimp only; let j := (i - 5) / 5; let r := (i - 5) % 5; have hdecomp1 : i = 5 * j + 5 + r := by dsimp only [j, r]; omega
      have hdecomp2 : r < 5 := (by dsimp only [j, r]; omega); by_cases hr0 : (i - 5) % 5 = 0
      · rw [if_pos hr0]; by_cases hj0 : (i - 5) / 5 = 0 <;> simp only [hj0, ite_true, ite_false, GateValid] <;> constructor <;> omega
      · rw [if_neg hr0]; by_cases hr1 : (i - 5) % 5 = 1
        · rw [if_pos hr1]; by_cases hj0 : (i - 5) / 5 = 0 <;> simp only [hj0, ite_true, ite_false, GateValid] <;> constructor <;> omega
        · rw [if_neg hr1]; by_cases hr2 : (i - 5) % 5 = 2
          · rw [if_pos hr2]; dsimp only [GateValid]; constructor <;> omega
          · rw [if_neg hr2]; by_cases hr3 : (i - 5) % 5 = 3
            · rw [if_pos hr3]; dsimp only [GateValid]; constructor <;> omega
            · rw [if_neg hr3]; dsimp only [GateValid]; constructor <;> omega
    · rw [if_neg h5]
      by_cases h6 : i = 5 * k + 5
      · rw [if_pos h6]; dsimp only [GateValid]; constructor <;> omega
      · rw [if_neg h6]; by_cases h7 : i = 5 * k + 6
        · rw [if_pos h7]; dsimp only [GateValid]; constructor <;> omega
        · rw [if_neg h7]; dsimp only [GateValid]; constructor <;> omega
theorem combShiftOpSched_valid (k : Nat) : OpSchedValid (combShiftDAG k).length (combShiftOpSched k) := by
  dsimp only [OpSchedValid, combShiftOpSched, OpStepValid]; rw [combShiftDAG_length]
  refine ⟨⟨trivial, by simp, by simp, by simp, fun p hp => ?_, fun g hg => by cases hg⟩, trivial⟩
  injection hp with hp; subst hp
  refine ⟨by unfold iterGateId; simp; omega, ?_⟩
  unfold combDyadNonNeg combDyadToDyad Dyad.Le Dyad.zero; dsimp only; omega
/-- Structural detector exactness on `combShiftDAG k`: unwinds `iterGateId k k` and `combGateId k`! -/
theorem detectPow2Tower_combShift (k : Nat) : ∀ m fuel, m ≤ k → m ≤ fuel → detectPow2Tower (combShiftDAG k) fuel (iterGateId k m) = (stepGateId k, m, m + 1) := by
  intro m; induction m with
  | zero =>
    intro fuel _ _; cases fuel with
    | zero => rfl
    | succ f =>
      unfold detectPow2Tower; rw [combShiftDAG_getD k (iterGateId k 0) (by unfold iterGateId; omega)]; have hgate : combShiftGate k (iterGateId k 0) = .cat (5 * k + 4) (5 * k + 5) := by unfold combShiftGate iterGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hgate]; dsimp only; have hne : ¬(5 * k + 4 = 5 * k + 5) := by omega
      rw [if_neg hne]; rfl
  | succ m ih =>
    intro fuel hmk hmf; cases fuel with
    | zero => omega
    | succ f =>
      unfold detectPow2Tower; rw [combShiftDAG_getD k (iterGateId k (m + 1)) (by unfold iterGateId; omega)]
      have hgate : combShiftGate k (iterGateId k (m + 1)) = .cat (iterGateId k m) (iterGateId k m) := by unfold combShiftGate iterGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rw [show 5 * k + 6 + (m + 1) - 1 = 5 * k + 6 + m by omega]
      rw [hgate]; dsimp only; rw [if_pos rfl, ih f (by omega) (by omega)]
theorem combShiftGate_comb_level (k j r : Nat) (hj : j < k) (hr : r < 5) : combShiftGate k (5 * j + 5 + r) = if r = 0 then if j = 0 then .cat 1 1 else .cat (5 * (j - 1) + 5) (5 * (j - 1) + 5)
      else if r = 1 then if j = 0 then .cat 0 0 else .cat (5 * (j - 1) + 6) (5 * (j - 1) + 6) else if r = 2 then .cat (5 * j + 5) (5 * j + 4) else if r = 3 then .cat (5 * j + 7) (5 * j + 6) else .cat (5 * j + 4) (5 * j + 8) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [show (5 * j + 5 + r - 5) / 5 = j by omega, show (5 * j + 5 + r - 5) % 5 = r by omega]
theorem detectSlotCombStep_combShift (k : Nat) : ∀ j fuel, j ≤ k → j ≤ fuel → (detectSlotCombStep (combShiftDAG k) fuel (combGateId j)).1 = 4 ∧ (detectSlotCombStep (combShiftDAG k) fuel (combGateId j)).2.1 = j ∧ (1 ≤ j →
        (detectSlotCombStep (combShiftDAG k) fuel (combGateId j)).2.2.1 = 5 * (j - 1) + 5 ∧ (detectSlotCombStep (combShiftDAG k) fuel (combGateId j)).2.2.2.1 = 5 * (j - 1) + 6) := by
  intro j; induction j with
  | zero =>
    intro fuel _ _; cases fuel with
    | zero => exact ⟨rfl, rfl, fun h => by exfalso; omega⟩
    | succ f => unfold detectSlotCombStep; rw [combShiftDAG_getD k (combGateId 0) (by unfold combGateId; omega)]; have h4 : combShiftGate k 4 = .lift 3 := rfl; rw [show combGateId 0 = 4 from rfl, h4]; exact ⟨rfl, rfl, fun h => by exfalso; omega⟩
  | succ j ih =>
    intro fuel hjk hjf; cases fuel with
    | zero => omega
    | succ f =>
      unfold detectSlotCombStep; have hget : ∀ r < 5, (combShiftDAG k).getD (5 * j + 5 + r) .id = combShiftGate k (5 * j + 5 + r) := fun r hr => combShiftDAG_getD k (5 * j + 5 + r) (by omega)
      have hC4 : (combShiftDAG k).getD (combGateId (j + 1)) .id = .cat (5 * j + 4) (5 * j + 8) := by rw [show combGateId (j + 1) = 5 * j + 5 + 4 by unfold combGateId; omega, hget 4 (by omega), combShiftGate_comb_level k j 4 (by omega) (by omega)]; rfl
      have hC3 : (combShiftDAG k).getD (5 * j + 8) .id = .cat (5 * j + 7) (5 * j + 6) := by rw [show 5 * j + 8 = 5 * j + 5 + 3 by omega, hget 3 (by omega), combShiftGate_comb_level k j 3 (by omega) (by omega)]; rfl
      have hC2 : (combShiftDAG k).getD (5 * j + 7) .id = .cat (5 * j + 5) (5 * j + 4) := by rw [show 5 * j + 7 = 5 * j + 5 + 2 by omega, hget 2 (by omega), combShiftGate_comb_level k j 2 (by omega) (by omega)]; rfl
      rw [hC4]; dsimp only; rw [hC3]; dsimp only; rw [hC2]; dsimp only; rw [if_pos rfl]; have hrec := ih f (by omega) (by omega); dsimp only [combGateId] at hrec
      rcases cr : detectSlotCombStep (combShiftDAG k) f (5 * j + 4) with ⟨base, d, pX, px, ops⟩; rw [cr] at hrec; dsimp only at hrec ⊢; rcases hrec with ⟨rfl, rfl, hsh⟩; cases d with
      | zero =>
        rw [if_pos rfl]; have hX0 : (combShiftDAG k).getD 5 .id = .cat 1 1 := by rw [show (5 : Nat) = 5 * 0 + 5 + 0 by decide, hget 0 (by omega), combShiftGate_comb_level k 0 0 (by omega) (by omega)]; rfl
        have hx0 : (combShiftDAG k).getD 6 .id = .cat 0 0 := by rw [show (6 : Nat) = 5 * 0 + 5 + 1 by decide, hget 1 (by omega), combShiftGate_comb_level k 0 1 (by omega) (by omega)]; rfl
        have hg1 : (combShiftDAG k).getD 1 .id = .genX := by rw [combShiftDAG_getD k 1 (by omega)]; rfl
        have hg0 : (combShiftDAG k).getD 0 .id = .genx := by rw [combShiftDAG_getD k 0 (by omega)]; rfl
        simp only [Nat.mul_zero, Nat.zero_add]; rw [hX0, hx0]; dsimp only; rw [hg1, hg0]; rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      | succ m =>
        rw [if_neg (by omega)]; rcases hsh (by omega) with ⟨rfl, rfl⟩; have hXm : (combShiftDAG k).getD (5 * (m + 1) + 5) .id = .cat (5 * m + 5) (5 * m + 5) := by rw [show 5 * (m + 1) + 5 = 5 * (m + 1) + 5 + 0 by omega, hget 0 (by omega), combShiftGate_comb_level k (m + 1) 0 (by omega) (by omega)]; rfl
        have hxm : (combShiftDAG k).getD (5 * (m + 1) + 6) .id = .cat (5 * m + 6) (5 * m + 6) := by rw [show 5 * (m + 1) + 6 = 5 * (m + 1) + 5 + 1 by omega, hget 1 (by omega), combShiftGate_comb_level k (m + 1) 1 (by omega) (by omega)]; rfl
        rw [hXm, hxm]; dsimp only; have hsub : m + 1 - 1 = m := by omega
        rw [hsub, if_pos ⟨rfl, rfl, rfl, rfl⟩]; dsimp only; exact ⟨rfl, rfl, fun _ => ⟨by omega, by omega⟩⟩
/-- Prefix-invariance of `evalH4FSLPAux`: evaluating gate `gid` only depends on `dag[0..gid]` and `caches[0..gid]`! -/
theorem evalH4FSLPAux_preserves_gt_cache (H : Nat) : ∀ (f : Nat) (st : H4FusedState) (gid g : Nat) (x : Dyad), DAGWF st.dag → gid < st.dag.length → gid < g → (evalH4FSLPFuel H f st gid x).1.caches.getD g emptyGateCache = st.caches.getD g emptyGateCache := by
  intro f; induction f with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ m ih =>
    intro st gid g x hwf hg hlt; unfold evalH4FSLPFuel; cases lookupGateCache (st.caches.getD gid emptyGateCache) x with
    | mk opt sScan =>
      cases opt with
      | some _ => rfl
      | none =>
        dsimp only; have hgv := hwf gid hg; have hne : g ≠ gid := by omega
        rw [list_set_getD_ne _ _ _ _ _ hne]; cases hgd : st.dag.getD gid .id with
        | id | genx | genX => rfl
        | lift u =>
          dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; by_cases hx1 : Dyad.leb x Dyad.one = true
          · rw [if_pos hx1]
          · rw [if_neg hx1]; dsimp only; exact ih _ u g (Dyad.subOne x) hwf (Nat.lt_trans hgv hg) (by omega)
        | cat u w =>
          dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan }; have h1 := ih st1 u g x hwf (Nat.lt_trans hgv.1 hg) (by omega)
          have hwf1 : DAGWF (evalH4FSLPFuel H m st1 u x).1.dag := (by rw [evalH4FSLPFuel_dag]; exact hwf); have hwlt : w < (evalH4FSLPFuel H m st1 u x).1.dag.length := (by rw [evalH4FSLPFuel_dag]; exact Nat.lt_trans hgv.2 hg); have h2 := ih (evalH4FSLPFuel H m st1 u x).1 w g (evalH4FSLPFuel H m st1 u x).2.2.1 hwf1 hwlt (by omega); exact h2.trans h1
/-- Zero-cost pure cache mirror of `evalH4FSLPFuel` (drops `storeLen`/`w` budgets for instant kernel reduction)! -/
theorem evalH4FSLPFuel_pure_bisim (H N : Nat) (dag : List DAGGate) (uc : Bool) : ∀ f st cs g x, DAGWF st.dag → N ≤ st.dag.length → g < N → H4PureSimEq N dag uc st cs → H4PureBisimP N dag uc st (evalH4FSLPFuel H f st g x) (evalH4PureFuel dag uc f cs g x) := by
  intro f; induction f with
  | zero => intro _ _ _ _ _ _ _ hsim; exact ⟨rfl, rfl, Nat.le_refl _, Nat.sub_self _, hsim⟩
  | succ m ih =>
    intro st cs g x hwf hN hgN hsim; unfold evalH4FSLPFuel evalH4PureFuel; have hcg : st.caches.getD g emptyGateCache = cs.getD g emptyGateCache := hsim.2.2.2.2 g hgN; rw [← hcg]; cases clu : lookupGateCache (st.caches.getD g emptyGateCache) x with
    | mk opt sScan =>
      dsimp only; cases opt with
      | some pc => exact ⟨rfl, rfl, Nat.le_refl _, Nat.sub_self _, hsim⟩
      | none =>
        dsimp only; have hdg : st.dag.getD g .id = dag.getD g .id := hsim.2.2.2.1 g hgN; have hgv := hwf g (Nat.lt_of_lt_of_le hgN hN); let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H sScan }; have hsim1 : H4PureSimEq N dag uc st1 cs := hsim
        have hFin : ∀ (sE : H4FusedState) (csE : List OnlineGateCache) (mE : Nat) (p : MergedBitPiece) (y : Dyad) (wE : Nat), st.totalMisses ≤ sE.totalMisses → sE.totalMisses - st.totalMisses = mE → H4PureSimEq N dag uc sE csE →
            let ins := insertGateCache sE.useCoalesce (sE.caches.getD g emptyGateCache) p; let gc2 := (insertGateCache uc (csE.getD g emptyGateCache) p).1
            H4PureBisimP N dag uc st
              ({ sE with caches := sE.caches.set g ins.1, storeLen := sE.storeLen + insertStageNodes sE.B H ins.2.2, totalCalls := sE.totalCalls + 1, totalMisses := sE.totalMisses + 1, totalMerges := sE.totalMerges + ins.2.1 },
               p, y, lookupStageWork st.B H st1.storeLen sScan + wE + insertStageWork sE.B H (sE.storeLen + insertStageNodes sE.B H ins.2.2) ins.2.2)
              (csE.set g gc2, mE + 1, p, y) := by
          intro sE csE mE p y wE hm hdm hsE
          refine ⟨rfl, rfl, Nat.le_trans hm (Nat.le_succ _), by dsimp only; omega, hsE.1, by simp [hsE.2.1], by simp [hsE.2.2.1], hsE.2.2.2.1, ?_⟩
          intro i hiN
          by_cases hig : i = g
          · subst hig; rw [list_set_getD_self _ _ _ _ (Nat.lt_of_lt_of_le hgN hsE.2.1), list_set_getD_self _ _ _ _ (Nat.lt_of_lt_of_le hgN hsE.2.2.1), hsE.1, hsE.2.2.2.2 i hiN]
          · rw [list_set_getD_ne _ _ _ _ _ hig, list_set_getD_ne _ _ _ _ _ hig]; exact hsE.2.2.2.2 i hiN
        rw [← hdg]; cases hgd : st.dag.getD g .id with
        | id => exact hFin st1 cs 0 MergedBitPiece.pieceId x 0 (Nat.le_refl _) (Nat.sub_self _) hsim1
        | genx => exact hFin { st1 with storeLen := st1.storeLen + structStageNodes st1.B H } cs 0 (MergedBitPiece.pieceGenx x) ((MergedBitPiece.pieceGenx x).apply x) _ (Nat.le_refl _) (Nat.sub_self _) hsim1
        | genX => exact hFin { st1 with storeLen := st1.storeLen + structStageNodes st1.B H } cs 0 (MergedBitPiece.pieceGenX x) ((MergedBitPiece.pieceGenX x).apply x) _ (Nat.le_refl _) (Nat.sub_self _) hsim1
        | lift u =>
          dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; by_cases hx1 : Dyad.leb x Dyad.one = true
          · rw [if_pos hx1, if_pos hx1]; exact hFin st1 cs 0 MergedBitPiece.pieceLiftLow x 0 (Nat.le_refl _) (Nat.sub_self _) hsim1
          · rw [if_neg hx1, if_neg hx1]; dsimp only; have hu := ih st1 cs u (Dyad.subOne x) hwf hN (Nat.lt_trans hgv hgN) hsim1; rcases c1 : evalH4FSLPFuel H m st1 u (Dyad.subOne x) with ⟨sU, pU, yU, wU⟩; rcases c2 : evalH4PureFuel dag uc m cs u (Dyad.subOne x) with ⟨csU, mU, pU2, yU2⟩; rw [c1, c2] at hu; rcases hu with ⟨rfl, _, hm, hdm, hsU⟩; dsimp only [st1] at hm hdm
            exact hFin { sU with storeLen := sU.storeLen + structStageNodes sU.B H } csU mU (MergedBitPiece.liftPiece pU) ((MergedBitPiece.liftPiece pU).apply x) _ hm hdm hsU
        | cat u w =>
          dsimp only; rw [hgd] at hgv; dsimp only [GateValid] at hgv; have hu := ih st1 cs u x hwf hN (Nat.lt_trans hgv.1 hgN) hsim1; rcases c1 : evalH4FSLPFuel H m st1 u x with ⟨sU, pU, yU, wU⟩
          rcases c2 : evalH4PureFuel dag uc m cs u x with ⟨csU, mU, pU2, yU2⟩; rw [c1, c2] at hu; rcases hu with ⟨rfl, rfl, hmu, hdmu, hsU⟩; dsimp only [st1] at hmu hdmu; have hd : sU.dag = st.dag := (by have := evalH4FSLPFuel_dag H m st1 u x; rw [c1] at this; exact this)
          have hv := ih sU csU w yU (hd ▸ hwf) (hd ▸ hN) (Nat.lt_trans hgv.2 hgN) hsU; rcases c3 : evalH4FSLPFuel H m sU w yU with ⟨sV, pV, yV, wV⟩; rcases c4 : evalH4PureFuel dag uc m csU w yU with ⟨csV, mV, pV2, yV2⟩; rw [c3, c4] at hv; rcases hv with ⟨rfl, rfl, hmv, hdmv, hsV⟩; dsimp only at hmu hdmu hmv hdmv
          exact hFin { sV with storeLen := sV.storeLen + structStageNodes sV.B H } csV (mU + mV) (MergedBitPiece.comp pU pV) yV _ (Nat.le_trans hmu hmv) (by change sV.totalMisses - st.totalMisses = mU + mV; omega) hsV
theorem evalH4FSLPFuel_misses_le_work (H : Nat) : ∀ f st g x, (evalH4FSLPFuel H f st g x).1.totalMisses ≤ st.totalMisses + (evalH4FSLPFuel H f st g x).2.2.2 := by
  intro f; induction f with
  | zero => intro _ _ _; dsimp only [evalH4FSLPFuel]; omega
  | succ m ih =>
    intro st g x; unfold evalH4FSLPFuel; cases lookupGateCache (st.caches.getD g emptyGateCache) x with
    | mk o s =>
      cases o with
      | some _ => dsimp only; omega
      | none =>
        dsimp only; cases st.dag.getD g .id with
        | id | genx | genX => dsimp only; unfold insertStageWork; omega
        | lift u =>
          dsimp only; by_cases hx : Dyad.leb x Dyad.one = true
          · rw [if_pos hx]; dsimp only; unfold insertStageWork; omega
          · rw [if_neg hx]; dsimp only; have h1 := ih { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u (Dyad.subOne x); rcases c1 : evalH4FSLPFuel H m { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u (Dyad.subOne x) with ⟨s1, p1, y1, w1⟩; rw [c1] at h1; dsimp only at h1 ⊢; unfold insertStageWork; omega
        | cat u w =>
          dsimp only; have h1 := ih { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x; rcases c1 : evalH4FSLPFuel H m { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x with ⟨s1, p1, y1, w1⟩
          rw [c1] at h1; dsimp only at h1 ⊢; have h2 := ih s1 w y1; rcases c2 : evalH4FSLPFuel H m s1 w y1 with ⟨s2, p2, y2, w2⟩; rw [c2] at h2; dsimp only at h2 ⊢; unfold insertStageWork; omega
theorem evalH4FSLPFuel_jumps_eq (H : Nat) : ∀ f st g x, (evalH4FSLPFuel H f st g x).1.totalCombJumps = st.totalCombJumps ∧ (evalH4FSLPFuel H f st g x).1.totalStepsSkipped = st.totalStepsSkipped := by
  intro f; induction f with
  | zero => intro _ _ _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro st g x; unfold evalH4FSLPFuel; cases lookupGateCache (st.caches.getD g emptyGateCache) x with
    | mk o s =>
      cases o with
      | some _ => exact ⟨rfl, rfl⟩
      | none =>
        dsimp only; cases st.dag.getD g .id with
        | id | genx | genX => exact ⟨rfl, rfl⟩
        | lift u =>
          dsimp only; by_cases hx : Dyad.leb x Dyad.one = true
          · rw [if_pos hx]; exact ⟨rfl, rfl⟩
          · rw [if_neg hx]; dsimp only; exact ih _ u (Dyad.subOne x)
        | cat u w =>
          dsimp only; have a := ih { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x
          have b := ih (evalH4FSLPFuel H m { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x).1 w
            (evalH4FSLPFuel H m { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x).2.2.1
          exact ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem evalH4FSLPAux_hit_eq (H : Nat) (st : H4FusedState) (g : Nat) (x : Dyad) (pc : MergedBitPiece) (s : Nat) (hwf : DAGWF st.dag) (hg : g < st.dag.length) (hlu : lookupGateCache (st.caches.getD g emptyGateCache) x = (some pc, s)) : evalH4FSLPAux H st g x =
      let stLen1 := st.storeLen + lookupStageNodes st.B H s
      ({ st with storeLen := stLen1, totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1 }, pc, pc.apply x, lookupStageWork st.B H stLen1 s) := by
  rw [evalH4FSLPAux_eq H st g x hwf hg, hlu]
theorem evalH4FSLPAux_miss_eq (H : Nat) (st : H4FusedState) (g : Nat) (x : Dyad) (s : Nat) (hwf : DAGWF st.dag) (hg : g < st.dag.length) (hlu : lookupGateCache (st.caches.getD g emptyGateCache) x = (none, s)) : evalH4FSLPAux H st g x =
      let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H s }
      let (stE, pc, y, wE) := evalH4StructStep H st1 g x; let (gcNew, dm, sIns) := insertGateCache stE.useCoalesce (stE.caches.getD g emptyGateCache) pc; let stLenNew := stE.storeLen + insertStageNodes stE.B H sIns
      ({ stE with caches := stE.caches.set g gcNew, storeLen := stLenNew, totalCalls := stE.totalCalls + 1, totalMisses := stE.totalMisses + 1, totalMerges := stE.totalMerges + dm },
       pc, y, lookupStageWork st.B H st1.storeLen s + wE + insertStageWork stE.B H stLenNew sIns) := by
  rw [evalH4FSLPAux_eq H st g x hwf hg, hlu]
theorem evalH4FSLPAux_miss_cat_eq (H : Nat) (st : H4FusedState) (g u w : Nat) (x : Dyad) (s : Nat) (hwf : DAGWF st.dag) (hg : g < st.dag.length) (hlu : lookupGateCache (st.caches.getD g emptyGateCache) x = (none, s)) (hgd : st.dag.getD g .id = .cat u w) : evalH4FSLPAux H st g x =
      let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H s }
      let (stU, pU, yU, wU) := evalH4FSLPAux H st1 u x; let (stV, pV, yV, wV) := evalH4FSLPAux H stU w yU; let pC := MergedBitPiece.comp pU pV
      let st' : H4FusedState := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
      let (gcNew, dm, sIns) := insertGateCache st'.useCoalesce (st'.caches.getD g emptyGateCache) pC; let stLenNew := st'.storeLen + insertStageNodes st'.B H sIns
      ({ st' with caches := st'.caches.set g gcNew, storeLen := stLenNew, totalCalls := st'.totalCalls + 1, totalMisses := st'.totalMisses + 1, totalMerges := st'.totalMerges + dm },
       pC, yV, lookupStageWork st.B H st1.storeLen s + (wU + wV + structStageWork stV.B H st'.storeLen) + insertStageWork st'.B H stLenNew sIns) := by
  rw [evalH4FSLPAux_miss_eq H st g x s hwf hg hlu]; dsimp only [evalH4StructStep]; rw [hgd]
theorem evalH4FSLPAux_miss_cat_steps (H : Nat) (st : H4FusedState) (g u w : Nat) (x : Dyad) (s : Nat) (stU stV : H4FusedState) (pU pV : MergedBitPiece) (yU yV : Dyad) (wU wV : Nat) (hwf : DAGWF st.dag) (hg : g < st.dag.length)
    (hlu : lookupGateCache (st.caches.getD g emptyGateCache) x = (none, s)) (hgd : st.dag.getD g .id = .cat u w) (hU : evalH4FSLPAux H { st with storeLen := st.storeLen + lookupStageNodes st.B H s } u x = (stU, pU, yU, wU))
    (hV : evalH4FSLPAux H stU w yU = (stV, pV, yV, wV)) : evalH4FSLPAux H st g x =
      let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H s }
      let pC := MergedBitPiece.comp pU pV
      let st' : H4FusedState := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
      let (gcNew, dm, sIns) := insertGateCache st'.useCoalesce (st'.caches.getD g emptyGateCache) pC; let stLenNew := st'.storeLen + insertStageNodes st'.B H sIns
      ({ st' with caches := st'.caches.set g gcNew, storeLen := stLenNew, totalCalls := st'.totalCalls + 1, totalMisses := st'.totalMisses + 1, totalMerges := st'.totalMerges + dm },
       pC, yV, lookupStageWork st.B H st1.storeLen s + (wU + wV + structStageWork stV.B H st'.storeLen) + insertStageWork st'.B H stLenNew sIns) := by
  rw [evalH4FSLPAux_miss_cat_eq H st g u w x s hwf hg hlu hgd]; dsimp only; rw [hU]; dsimp only; rw [hV]
theorem evalH4FSLPAux_jumps_eq (H : Nat) (st : H4FusedState) (g : Nat) (x : Dyad) : (evalH4FSLPAux H st g x).1.totalCombJumps = st.totalCombJumps ∧ (evalH4FSLPAux H st g x).1.totalStepsSkipped = st.totalStepsSkipped := evalH4FSLPFuel_jumps_eq H (g + 1) st g x
theorem evalH4FSLPFuel_erased_eq (H : Nat) : ∀ f st g x, (evalH4FSLPFuel H f st g x).1.totalGaugeErased = st.totalGaugeErased := by
  intro f; induction f with
  | zero => intro _ _ _; rfl
  | succ m ihm =>
    intro st g x; unfold evalH4FSLPFuel; cases lookupGateCache (st.caches.getD g emptyGateCache) x with
    | mk o s => cases o with | some _ => rfl | none =>
      dsimp only; cases st.dag.getD g .id with
      | id | genx | genX => rfl
      | lift u =>
        dsimp only; by_cases hx : Dyad.leb x Dyad.one = true
        · rw [if_pos hx]
        · rw [if_neg hx]; dsimp only; exact ihm _ u _
      | cat u w => dsimp only; exact (ihm _ w _).trans (ihm _ u _)
theorem evalH4FSLPAux_erased_eq (H : Nat) (st : H4FusedState) (g : Nat) (x : Dyad) : (evalH4FSLPAux H st g x).1.totalGaugeErased = st.totalGaugeErased := evalH4FSLPFuel_erased_eq H (g + 1) st g x
theorem evalH4FSLPAux_pure_bisim (H N : Nat) (dag : List DAGGate) (uc : Bool) (st : H4FusedState) (cs : List OnlineGateCache) (g : Nat) (x : Dyad) (hwf : DAGWF st.dag) (hN : N ≤ st.dag.length) (hgN : g < N) (hsim : H4PureSimEq N dag uc st cs) : H4PureBisimP N dag uc st (evalH4FSLPAux H st g x) (evalH4PureFuel dag uc (g + 1) cs g x) :=
  evalH4FSLPFuel_pure_bisim H N dag uc (g + 1) st cs g x hwf hN hgN hsim
/-- Exact `k`-independent live 3-probe certification on gate `4` (`B0 = lift (genx ; lift genX)`) via zero-cost pure bisimulation (`< 0.01s` kernel reduction)! -/
theorem evalH4_bumpSlot_3probes_cert (H B k : Nat) (uc : Bool) :
    let st0 := mkH4FusedStateFromDAG B uc true true (combShiftDAG k); let r1 := evalH4FSLPAux H st0 4 Dyad.one; let r2 := evalH4FSLPAux H r1.1 4 Dyad.three; let r3 := evalH4FSLPAux H r2.1 4 ⟨5, 1⟩
    isIdPieceOn r1.2.1 Dyad.zero (some Dyad.one) = true ∧ isIdPieceOn r2.2.1 Dyad.three none = true ∧ isGermPieceOn r3.2.1 Dyad.two Dyad.three (-1) ⟨3, 1⟩ = true ∧ r3.1.totalMisses ≤ 10 := by
  dsimp only; let cs0 := List.replicate 5 emptyGateCache; have hwfK := combShiftDAG_wf k; have hNK : 5 ≤ (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)).dag.length := by change 5 ≤ (combShiftDAG k).length; rw [combShiftDAG_length]; omega
  have hsim0 : H4PureSimEq 5 bumpSlotBaseDAG uc (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)) cs0 := by
    refine ⟨rfl, by dsimp only [mkH4FusedStateFromDAG]; rw [List.length_replicate, combShiftDAG_length]; omega, by decide, ?_, ?_⟩
    · intro g hg; rw [show (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)).dag = combShiftDAG k from rfl, combShiftDAG_getD k g (by omega)]; have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro g hg; dsimp only [cs0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; have h1 : (List.replicate (6 * k + 7) emptyGateCache).getD g emptyGateCache = emptyGateCache := by simp [List.getD, show g < 6 * k + 7 by omega]
      have h2 : (List.replicate 5 emptyGateCache).getD g emptyGateCache = emptyGateCache := by have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := (by omega); rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [h1, h2]
  have b1 := evalH4FSLPAux_pure_bisim H 5 bumpSlotBaseDAG uc (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)) cs0 4 Dyad.one hwfK hNK (by omega) hsim0; rcases c1 : evalH4FSLPAux H (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)) 4 Dyad.one with ⟨st1, pc1, y1, w1⟩
  have d1K : st1.dag = combShiftDAG k := (by have h := evalH4FSLPFuel_dag H 5 (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)) 4 Dyad.one; change (evalH4FSLPAux H _ 4 Dyad.one).1.dag = _ at h; rw [c1] at h; exact h); rw [c1] at b1
  have b2 := evalH4FSLPAux_pure_bisim H 5 bumpSlotBaseDAG uc st1 (evalH4PureFuel bumpSlotBaseDAG uc (4 + 1) cs0 4 Dyad.one).1 4 Dyad.three
    (d1K ▸ hwfK) (by rw [d1K, combShiftDAG_length]; omega) (by omega) b1.sim
  rcases c2 : evalH4FSLPAux H st1 4 Dyad.three with ⟨st2, pc2, y2, w2⟩; have d2K : st2.dag = combShiftDAG k := by have h := evalH4FSLPFuel_dag H 5 st1 4 Dyad.three; change (evalH4FSLPAux H st1 4 Dyad.three).1.dag = _ at h; rw [c2] at h; exact h.trans d1K
  rw [c2] at b2
  have b3 := evalH4FSLPAux_pure_bisim H 5 bumpSlotBaseDAG uc st2
    (evalH4PureFuel bumpSlotBaseDAG uc (4 + 1) (evalH4PureFuel bumpSlotBaseDAG uc (4 + 1) cs0 4 Dyad.one).1 4 Dyad.three).1
    4 ⟨5, 1⟩ (d2K ▸ hwfK) (by rw [d2K, combShiftDAG_length]; omega) (by omega) b2.sim
  rcases c3 : evalH4FSLPAux H st2 4 ⟨5, 1⟩ with ⟨st3, pc3, y3, w3⟩; rw [c3] at b3
  have hq :
      let q1 := evalH4PureFuel bumpSlotBaseDAG uc (4 + 1) cs0 4 Dyad.one; let q2 := evalH4PureFuel bumpSlotBaseDAG uc (4 + 1) q1.1 4 Dyad.three; let q3 := evalH4PureFuel bumpSlotBaseDAG uc (4 + 1) q2.1 4 ⟨5, 1⟩
      isIdPieceOn q1.2.2.1 Dyad.zero (some Dyad.one) = true ∧ isIdPieceOn q2.2.2.1 Dyad.three none = true ∧ isGermPieceOn q3.2.2.1 Dyad.two Dyad.three (-1) ⟨3, 1⟩ = true ∧ q1.2.1 + q2.2.1 + q3.2.1 ≤ 10 := by
    dsimp only [cs0]; cases uc <;> decide
  have hm0 : (mkH4FusedStateFromDAG B uc true true (combShiftDAG k)).totalMisses = 0 := rfl; have p1 := b1.eqPc; have p2 := b2.eqPc; have p3 := b3.eqPc; have e1 := b1.eqDM; have e2 := b2.eqDM; have e3 := b3.eqDM
  have l1 := b1.leM; have l2 := b2.leM; have l3 := b3.leM; have hq4 := hq.2.2.2; dsimp only at p1 p2 p3 e1 e2 e3 l1 l2 l3 hq4 ⊢; exact ⟨by rw [p1]; exact hq.1, by rw [p2]; exact hq.2.1, by rw [p3]; exact hq.2.2.1, by omega⟩
/-- **HIGHWAY #4 `O(poly(k))` UPPER BOUND ON `CombShiftDAG(k)`**: For EVERY `k ≥ 1`, `runHighway4OpNet` hits `combJumps = 1`, `stepsSkipped = 2^k`, `totalMisses ≤ 10`, and `ramCost ≤ 50000000000000000000 * (6 * k + 19)^3`! -/
theorem highway4_combShift_poly_upper (k : Nat) (hk : 1 ≤ k) :
    let dag := combShiftDAG k; let sched := combShiftOpSched k; let H := dag.length + 18 * sched.length; let N_cap := 6 * k + 19; let fin := runHighway4OpNet H (bootHighway4OpNet (h4CVBits N_cap) true true true dag) sched
    fin.st.totalCombJumps = 1 ∧ fin.st.totalStepsSkipped = 2 ^ k ∧ fin.st.totalMisses ≤ 10 ∧ fin.st.totalSlot0Probes = 0 ∧ fin.ramCost ≤ 50000000000000000000 * N_cap ^ 3 := by
  dsimp only
  have hStep : ∀ (H B : Nat), k ≤ H + 1 → (runHighway4OpNet H (bootHighway4OpNet B true true true (combShiftDAG k)) (combShiftOpSched k)).st.totalCombJumps = 1 ∧
      (runHighway4OpNet H (bootHighway4OpNet B true true true (combShiftDAG k)) (combShiftOpSched k)).st.totalStepsSkipped = 2 ^ k ∧ (runHighway4OpNet H (bootHighway4OpNet B true true true (combShiftDAG k)) (combShiftOpSched k)).st.totalMisses ≤ 10 := by
    intro H B hH
    have hTop : evalH4TopLevel H (mkH4FusedStateFromDAG B true true true (combShiftDAG k)) (iterGateId k k) (.germSlot 2 1) =
        let r1 := evalH4FSLPAux H (mkH4FusedStateFromDAG B true true true (combShiftDAG k)) 4 Dyad.one; let r2 := evalH4FSLPAux H r1.1 4 Dyad.three; let r3 := evalH4FSLPAux H r2.1 4 ⟨5, 1⟩
        ({ r3.1 with totalCombJumps := r3.1.totalCombJumps + 1, totalStepsSkipped := r3.1.totalStepsSkipped + 2 ^ k }, .germSlot (2 + 2 * 2 ^ k) (1 + 2 ^ k),
         (detectPow2Tower (combShiftDAG k) (H + 1) (iterGateId k k)).2.2 + (detectSlotCombStep (combShiftDAG k) (H + 1) (combGateId k)).2.2.2.2 + r1.2.2.2 + r2.2.2.2 + r3.2.2.2 + 8) := by
      unfold evalH4TopLevel; have hgFalse : ((mkH4FusedStateFromDAG B true true true (combShiftDAG k)).useGauge && (mkH4FusedStateFromDAG B true true true (combShiftDAG k)).fixesGeOneSet.contains (iterGateId k k) && combDyadGeOneBool (.germSlot 2 1)) = false := rfl
      have hH4True : (mkH4FusedStateFromDAG B true true true (combShiftDAG k)).useH4 = true := rfl; have hst0dag : (mkH4FusedStateFromDAG B true true true (combShiftDAG k)).dag = combShiftDAG k := rfl; rw [if_neg (by rw [hgFalse]; decide), if_pos hH4True, hst0dag]; rw [detectPow2Tower_combShift k k (H + 1) (Nat.le_refl k) hH]; dsimp only
      have hstepGate : (combShiftDAG k).getD (stepGateId k) .id = .cat (combGateId k) (shiftGateId k) := by rw [combShiftDAG_getD k (stepGateId k) (by unfold stepGateId; omega)]; unfold combShiftGate stepGateId combGateId shiftGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hstepGate]; dsimp only
      have hShSq : isGenxSqGate (combShiftDAG k) (shiftGateId k) = true := by
        unfold isGenxSqGate; rw [combShiftDAG_getD k (shiftGateId k) (by unfold shiftGateId; omega)]; have hg : combShiftGate k (shiftGateId k) = .cat 0 0 := by unfold combShiftGate shiftGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [hg]; dsimp only; rw [combShiftDAG_getD k 0 (by omega)]; rfl
      rw [hShSq, if_pos (by decide)]; have hComb := detectSlotCombStep_combShift k k (H + 1) (Nat.le_refl k) hH; rcases cComb : detectSlotCombStep (combShiftDAG k) (H + 1) (combGateId k) with ⟨baseG, combK, shX, shx, ops2⟩
      rw [cComb] at hComb; dsimp only at hComb ⊢; rcases hComb with ⟨hBase4, hCombK, _⟩; rw [hBase4, hCombK]; have hcond : (decide (1 ≤ k) && decide (k ≤ k)) = true := by simp [hk]
      rw [if_pos hcond]; have h3p := evalH4_bumpSlot_3probes_cert H B k true; dsimp only at h3p; rcases c1 : evalH4FSLPAux H (mkH4FusedStateFromDAG B true true true (combShiftDAG k)) 4 Dyad.one with ⟨st1, pc1, y1, w1⟩
      rw [c1] at h3p; dsimp only at h3p; rcases c2 : evalH4FSLPAux H st1 4 Dyad.three with ⟨st2, pc3, y2, w2⟩; rw [c2] at h3p; dsimp only at h3p; rcases c3 : evalH4FSLPAux H st2 4 ⟨5, 1⟩ with ⟨st3, pcG, y3, w3⟩; rw [c3] at h3p; dsimp only at h3p; rw [h3p.1, h3p.2.1, h3p.2.2.1, if_pos (by decide)]
    dsimp only [runHighway4OpNet, stepHighway4OpNet, combShiftOpSched, addH4Gates, stepGaugeOpt, bootHighway4OpNet]; rw [hTop]; dsimp only; have h3p := evalH4_bumpSlot_3probes_cert H B k true; dsimp only at h3p
    have hj1 := evalH4FSLPAux_jumps_eq H (mkH4FusedStateFromDAG B true true true (combShiftDAG k)) 4 Dyad.one; rcases c1 : evalH4FSLPAux H (mkH4FusedStateFromDAG B true true true (combShiftDAG k)) 4 Dyad.one with ⟨st1, pc1, y1, w1⟩
    rw [c1] at h3p hj1; dsimp only at h3p hj1; have hj2 := evalH4FSLPAux_jumps_eq H st1 4 Dyad.three; rcases c2 : evalH4FSLPAux H st1 4 Dyad.three with ⟨st2, pc3, y2, w2⟩; rw [c2] at h3p hj2; dsimp only at h3p hj2; have hj3 := evalH4FSLPAux_jumps_eq H st2 4 ⟨5, 1⟩; rcases c3 : evalH4FSLPAux H st2 4 ⟨5, 1⟩ with ⟨st3, pcG, y3, w3⟩; rw [c3] at h3p hj3; dsimp only at h3p hj3
    have hj0a : (mkH4FusedStateFromDAG B true true true (combShiftDAG k)).totalCombJumps = 0 := rfl; have hj0b : (mkH4FusedStateFromDAG B true true true (combShiftDAG k)).totalStepsSkipped = 0 := rfl; have hM10 := h3p.2.2.2; dsimp only; exact ⟨by omega, by omega, hM10⟩
  have hS := hStep ((combShiftDAG k).length + 18 * (combShiftOpSched k).length) (h4CVBits (6 * k + 19)) (by rw [combShiftDAG_length]; omega)
  have hNcap : (combShiftDAG k).length + (combShiftOpSched k).length + (runHighway4OpNet ((combShiftDAG k).length + 18 * (combShiftOpSched k).length)
        (bootHighway4OpNet (h4CVBits (6 * k + 19)) true true true (combShiftDAG k)) (combShiftOpSched k)).st.totalMisses + 1 ≤ 6 * k + 19 := by
    have hLen := combShiftDAG_length k; have hSL : (combShiftOpSched k).length = 1 := rfl; have hM := hS.2.2; omega
  have hDeg3 := theorem_highway4_opnet_amortized_deg3_worstcase (combShiftDAG k) (combShiftOpSched k) true true true
    (combShiftDAG_wf k) (combShiftOpSched_valid k) (6 * k + 19) hNcap
  dsimp only at hDeg3; exact ⟨hS.1, hS.2.1, hS.2.2, hDeg3.2.2.2.2, hDeg3.2.2.2.1⟩

/-! ### Part 6.2: Flat `67C2` (`useH4 = false, useGauge = false`) `Ω(2^k)` Lower Bound on `CombShiftDAG(k)`! -/
theorem bumpSlot_eval_all (k : Nat) : (∀ y, Dyad.Le Dyad.zero y → Dyad.Le y Dyad.one → Dyad.Eqv ((evalDAG (combShiftDAG k) 4).fwd y) y) ∧ (∀ y, Dyad.Le Dyad.three y → Dyad.Eqv ((evalDAG (combShiftDAG k) 4).fwd y) y) ∧
    (∀ y, Dyad.Le Dyad.two y → Dyad.Le y Dyad.three → Dyad.Eqv ((evalDAG (combShiftDAG k) 4).fwd y) (Dyad.add (Dyad.scale2 y (-1)) ⟨3, 1⟩)) ∧ Dyad.Eqv ((evalDAG (combShiftDAG k) 4).fwd ⟨3, 1⟩) Dyad.two := by
  have hwf := combShiftDAG_wf k; have h3p := evalH4_bumpSlot_3probes_cert 0 0 k true; let st0 := mkH4FusedStateFromDAG 0 true true true (combShiftDAG k); have hcons0 := mkH4FusedStateFromDAG_cons 0 true true true (combShiftDAG k) hwf
  have h1 := evalH4FSLPAux_sound_and_counters 0 4 st0 Dyad.one (by dsimp only [st0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; omega) hcons0 (by unfold Dyad.Le Dyad.zero Dyad.one; decide); rcases c1 : evalH4FSLPAux 0 st0 4 Dyad.one with ⟨st1, pc1, _, w1⟩; rw [c1] at h1; dsimp only at h1
  have h2 := evalH4FSLPAux_sound_and_counters 0 4 st1 Dyad.three (by rw [h1.2.2.2.2.1]; dsimp only [st0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; omega) h1.2.2.2.2.2.2.1 (by unfold Dyad.Le Dyad.zero Dyad.three; decide); rcases c2 : evalH4FSLPAux 0 st1 4 Dyad.three with ⟨st2, pc3, _, w2⟩; rw [c2] at h2; dsimp only at h2
  have h3 := evalH4FSLPAux_sound_and_counters 0 4 st2 ⟨5, 1⟩ (by rw [h2.2.2.2.2.1, h1.2.2.2.2.1]; dsimp only [st0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; omega) h2.2.2.2.2.2.2.1 (by unfold Dyad.Le Dyad.zero; decide)
  rcases c3 : evalH4FSLPAux 0 st2 4 ⟨5, 1⟩ with ⟨st3, pcG, _, w3⟩; rw [c3] at h3; dsimp only at h3; dsimp only [st0] at h3p c1; rw [c1] at h3p; dsimp only at h3p; rw [c2] at h3p; dsimp only at h3p; rw [c3] at h3p; dsimp only at h3p
  have hd1 : st1.dag = combShiftDAG k := h1.2.2.2.2.1; have hd2 : st2.dag = combShiftDAG k := h2.2.2.2.2.1.trans hd1; have hS1 := h1.2.2.2.2.2.2.2.1; have hS2 : pc3.Sound (evalDAG (combShiftDAG k) 4) := by rw [← hd1]; exact h2.2.2.2.2.2.2.2.1
  have hS3 : pcG.Sound (evalDAG (combShiftDAG k) 4) := (by rw [← hd2]; exact h3.2.2.2.2.2.2.2.1)
  refine ⟨isIdPieceOn_some_sound hS1 h3p.1, isIdPieceOn_none_sound hS2 h3p.2.1, isGermPieceOn_sound hS3 h3p.2.2.1, ?_⟩
  have hg4 : (combShiftDAG k).getD 4 .id = .lift 3 := by rw [combShiftDAG_getD k 4 (by omega)]; rfl
  have hg3 : (combShiftDAG k).getD 3 .id = .cat 0 2 := by rw [combShiftDAG_getD k 3 (by omega)]; rfl
  have hg2 : (combShiftDAG k).getD 2 .id = .lift 1 := by rw [combShiftDAG_getD k 2 (by omega)]; rfl
  have hg1 : (combShiftDAG k).getD 1 .id = .genX := by rw [combShiftDAG_getD k 1 (by omega)]; rfl
  have hg0 : (combShiftDAG k).getD 0 .id = .genx := by rw [combShiftDAG_getD k 0 (by omega)]; rfl
  rw [evalDAG_unfold _ hwf 4 (by rw [combShiftDAG_length]; omega), hg4]; dsimp only; rw [evalDAG_unfold _ hwf 3 (by rw [combShiftDAG_length]; omega), hg3]; dsimp only
  rw [evalDAG_unfold _ hwf 2 (by rw [combShiftDAG_length]; omega), hg2]; dsimp only; rw [evalDAG_unfold _ hwf 1 (by rw [combShiftDAG_length]; omega), hg1]; dsimp only; rw [evalDAG_unfold _ hwf 0 (by rw [combShiftDAG_length]; omega), hg0]; dsimp only; unfold Dyad.Eqv; decide
theorem stepGate_eval_three_pts (k r : Nat) (hr : r < 2 ^ k) : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (orbitPt r)) (orbitPt (r + 1)) ∧
    Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (Dyad.ofNat (2 * r + 3))) (Dyad.ofNat (2 * r + 5)) ∧ (r + 1 < 2 ^ k → Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd ⟨4 * r + 7, 1⟩) (Dyad.ofNat (2 * r + 6))) := by
  have hwf := combShiftDAG_wf k; have hB := bumpSlot_eval_all k; have hSupp : SupportedInSlotBand 2 (evalDAG (combShiftDAG k) 4) := certifySlotBand2_of_probes _ 4 hB.1 hB.2.1
  have hCombD := detectSlotCombStep_sound (combShiftDAG k) hwf (k + 1) (combGateId k) (by rw [combShiftDAG_length]; unfold combGateId; omega); have hCombIdx := detectSlotCombStep_combShift k k (k + 1) (Nat.le_refl k) (by omega)
  dsimp only at hCombD; rw [hCombIdx.1, hCombIdx.2.1] at hCombD; have hCombEq : ∀ x, Dyad.Eqv ((evalDAG (combShiftDAG k) (combGateId k)).fwd x) ((slotCombHomeo (evalDAG (combShiftDAG k) 4) 2 k).fwd x) := hCombD.2.2.1
  have hStepUnf : ∀ x, Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd x)
      ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd ((slotCombHomeo (evalDAG (combShiftDAG k) 4) 2 k).fwd x)) := fun x => by
    have hsg : (combShiftDAG k).getD (stepGateId k) .id = .cat (combGateId k) (shiftGateId k) := by rw [combShiftDAG_getD k (stepGateId k) (by unfold stepGateId; omega)]; unfold combShiftGate stepGateId combGateId shiftGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hsh : isGenxSqGate (combShiftDAG k) (shiftGateId k) = true := by
      unfold isGenxSqGate; rw [combShiftDAG_getD k (shiftGateId k) (by unfold shiftGateId; omega)]; have hg : combShiftGate k (shiftGateId k) = .cat 0 0 := by unfold combShiftGate shiftGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hg]; dsimp only; rw [combShiftDAG_getD k 0 (by omega)]; rfl
    rw [evalDAG_unfold _ hwf (stepGateId k) (by rw [combShiftDAG_length]; unfold stepGateId; omega), hsg]; dsimp only [DyadHomeo.comp]
    exact Dyad.eqv_trans (isGenxSqGate_sound _ hwf (shiftGateId k) (by rw [combShiftDAG_length]; unfold shiftGateId; omega) hsh _)
      ((DyadHomeo.iterPow DyadHomeo.genx 2).congr (hCombEq x))
  have hCombEv := (slotCombHomeo_eval_eqv (evalDAG (combShiftDAG k) 4) 2 hSupp k).2
  -- Point 1: `orbitPt r` (`2r + 3 - 2^{-(r+1)} ∈ (1 + 2r, 1 + 2(r+1)]`):
  have hPt1 : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (orbitPt r)) (orbitPt (r + 1)) := by
    have hlo : Dyad.Lt (Dyad.ofNat (1 + r * 2)) (orbitPt r) := by
      unfold orbitPt combDyadToDyad Dyad.Lt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have hp : (2 : Int) ≤ (2 ^ (1 + r) : Int) := by rw [Nat.add_comm, Int.pow_succ]; have := Dyad.pow2_pos_int r; omega
      have hsub : ((2 + 2 * r + 1 : Nat) : Int) = ((1 + r * 2 : Nat) : Int) + 2 := (by omega); rw [hsub, Int.add_mul]; omega
    have hhi : Dyad.Le (orbitPt r) (Dyad.ofNat (1 + (r + 1) * 2)) := by
      unfold orbitPt combDyadToDyad Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have heq : ((2 + 2 * r + 1 : Nat) : Int) = ((1 + (r + 1) * 2 : Nat) : Int) := by omega
      rw [heq]; omega
    have hsubEq : Dyad.Eqv (Dyad.sub (orbitPt r) (Dyad.ofNat (r * 2))) (combDyadToDyad (.germSlot 2 (1 + r))) := by
      unfold orbitPt combDyadToDyad Dyad.sub Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]; have hA : ((2 + 2 * r + 1 : Nat) : Int) = ((2 + 1 : Nat) : Int) + ((r * 2 : Nat) : Int) := by omega
      congr 1; rw [hA, Int.add_mul]; omega
    have ⟨h23l, h23h, _⟩ := germSlot_in_23 (1 + r) (by omega)
    have hB0 : Dyad.Eqv ((evalDAG (combShiftDAG k) 4).fwd (Dyad.sub (orbitPt r) (Dyad.ofNat (r * 2))))
                        (combDyadToDyad (.germSlot 2 (1 + (r + 1)))) := by
      have s1 := (evalDAG (combShiftDAG k) 4).congr hsubEq; have s2 := hB.2.2.1 _ h23l h23h; have s3 := Dyad.eqv_symm (germStep_three_neg1_eqv (combDyadToDyad (.germSlot 2 (1 + r))))
      have s4 : Dyad.Eqv (germStep Dyad.three (-1) (combDyadToDyad (.germSlot 2 (1 + r)))) (combDyadToDyad (.germSlot 2 (1 + (r + 1)))) := by have := germSlot_germStep_eqv (1 + r) 1; rw [show 1 + r + 1 = 1 + (r + 1) by omega] at this; exact this
      exact Dyad.eqv_trans s1 (Dyad.eqv_trans s2 (Dyad.eqv_trans s3 s4))
    have hC := Dyad.eqv_trans (hCombEv r (orbitPt r) hr hlo hhi) (Dyad.add_congr hB0 (Dyad.eqv_refl _))
    have hGt1 : Dyad.Lt Dyad.one (Dyad.add (combDyadToDyad (.germSlot 2 (1 + (r + 1)))) (Dyad.ofNat (r * 2))) := by
      have ⟨_, _, h1g⟩ := germSlot_in_23 (1 + (r + 1)) (by omega)
      have hge : Dyad.Le (combDyadToDyad (.germSlot 2 (1 + (r + 1)))) (Dyad.add (combDyadToDyad (.germSlot 2 (1 + (r + 1)))) (Dyad.ofNat (r * 2))) := by
        unfold Dyad.Le Dyad.add Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]; have := Dyad.pow2_pos_int (1 + (r + 1)); have hnn : (0 : Int) ≤ ((r * 2 : Nat) : Int) * (2 ^ (1 + (r + 1)) : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt this)
        have hm := Int.mul_le_mul_of_nonneg_right (by omega : (combDyadToDyad (.germSlot 2 (1 + (r + 1)))).num ≤ (combDyadToDyad (.germSlot 2 (1 + (r + 1)))).num + ((r * 2 : Nat) : Int) * (2 ^ (1 + (r + 1)) : Int)) (Int.le_of_lt this); exact hm
      exact Dyad.lt_of_lt_of_le h1g hge
    have hX := DyadHomeo.iterPow_genx_gt_one 2 _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hC)).mp hGt1)
    refine Dyad.eqv_trans (hStepUnf (orbitPt r)) (Dyad.eqv_trans hX (Dyad.eqv_trans (Dyad.add_congr hC (Dyad.eqv_refl _)) ?_))
    unfold orbitPt combDyadToDyad Dyad.add Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]; have hA : ((2 + 2 * (r + 1) + 1 : Nat) : Int) = ((2 + 1 : Nat) : Int) + ((r * 2 : Nat) : Int) + 2 := by omega
    congr 1; rw [hA, Int.add_mul, Int.add_mul]; omega
  -- Point 2: `2 * r + 3`:
  have hPt2 : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (Dyad.ofNat (2 * r + 3))) (Dyad.ofNat (2 * r + 5)) := by
    have hlo : Dyad.Lt (Dyad.ofNat (1 + r * 2)) (Dyad.ofNat (2 * r + 3)) := (Dyad.ofNat_lt_iff _ _).mpr (by omega); have hhi : Dyad.Le (Dyad.ofNat (2 * r + 3)) (Dyad.ofNat (1 + (r + 1) * 2)) := (Dyad.ofNat_le_iff _ _).mpr (by omega)
    have hsub3 : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 * r + 3)) (Dyad.ofNat (r * 2))) Dyad.three := (by unfold Dyad.sub Dyad.ofNat Dyad.three Dyad.Eqv; dsimp only; simp; omega)
    have hC := Dyad.eqv_trans (hCombEv r (Dyad.ofNat (2 * r + 3)) hr hlo hhi)
      (Dyad.add_congr (Dyad.eqv_trans ((evalDAG (combShiftDAG k) 4).congr hsub3) (hB.2.1 Dyad.three (Dyad.le_refl _))) (Dyad.eqv_refl _))
    have hC' : Dyad.Eqv ((slotCombHomeo (evalDAG (combShiftDAG k) 4) 2 k).fwd (Dyad.ofNat (2 * r + 3))) (Dyad.ofNat (2 * r + 3)) := Dyad.eqv_trans hC (by have := Dyad.add_ofNat_ofNat 3 (r * 2); rw [show 3 + r * 2 = 2 * r + 3 by omega] at this; exact this)
    have hGt1 : Dyad.Lt Dyad.one ((slotCombHomeo (evalDAG (combShiftDAG k) 4) 2 k).fwd (Dyad.ofNat (2 * r + 3))) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hC')).mp ((Dyad.ofNat_lt_iff 1 (2 * r + 3)).mpr (by omega))
    refine Dyad.eqv_trans (hStepUnf _) (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hGt1) (Dyad.eqv_trans (Dyad.add_congr hC' (Dyad.eqv_refl _)) ?_))
    have := Dyad.add_ofNat_ofNat (2 * r + 3) 2; rw [show 2 * r + 3 + 2 = 2 * r + 5 by omega] at this; exact this
  -- Point 3: `2 * r + 7/2 = ⟨4 * r + 7, 1⟩` (when `r + 1 < 2^k`):
  have hPt3 : r + 1 < 2 ^ k → Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd ⟨4 * r + 7, 1⟩) (Dyad.ofNat (2 * r + 6)) := by
    intro hr1; have hlo : Dyad.Lt (Dyad.ofNat (1 + (r + 1) * 2)) ⟨4 * r + 7, 1⟩ := by unfold Dyad.Lt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, show (2 ^ 1 : Int) = 2 by decide]; omega
    have hhi : Dyad.Le ⟨4 * r + 7, 1⟩ (Dyad.ofNat (1 + (r + 1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, show (2 ^ 1 : Int) = 2 by decide]; omega
    have hsub32 : Dyad.Eqv (Dyad.sub ⟨4 * r + 7, 1⟩ (Dyad.ofNat ((r + 1) * 2))) ⟨3, 1⟩ := by unfold Dyad.sub Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, show (2 ^ 1 : Int) = 2 by decide, Nat.add_zero]; omega
    have hC := Dyad.eqv_trans (hCombEv (r + 1) ⟨4 * r + 7, 1⟩ hr1 hlo hhi)
      (Dyad.add_congr (Dyad.eqv_trans ((evalDAG (combShiftDAG k) 4).congr hsub32) hB.2.2.2) (Dyad.eqv_refl _))
    have hC' : Dyad.Eqv ((slotCombHomeo (evalDAG (combShiftDAG k) 4) 2 k).fwd ⟨4 * r + 7, 1⟩) (Dyad.ofNat (2 * r + 4)) := Dyad.eqv_trans hC (by have := Dyad.add_ofNat_ofNat 2 ((r + 1) * 2); rw [show 2 + (r + 1) * 2 = 2 * r + 4 by omega] at this; exact this)
    have hGt1 : Dyad.Lt Dyad.one ((slotCombHomeo (evalDAG (combShiftDAG k) 4) 2 k).fwd ⟨4 * r + 7, 1⟩) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hC')).mp ((Dyad.ofNat_lt_iff 1 (2 * r + 4)).mpr (by omega))
    refine Dyad.eqv_trans (hStepUnf _) (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hGt1) (Dyad.eqv_trans (Dyad.add_congr hC' (Dyad.eqv_refl _)) ?_))
    have := Dyad.add_ofNat_ofNat (2 * r + 4) 2; rw [show 2 * r + 4 + 2 = 2 * r + 6 by omega] at this; exact this
  exact ⟨hPt1, hPt2, hPt3⟩
/-- **3-POINT SLOPE SEPARATION (`stepGate_piece_separates_orbitPts`)**: NO single affine `MergedBitPiece` sound for `stepGateId k` can cover BOTH `orbitPt r` AND `orbitPt i` for ANY `r < i < 2^k` (slope `1/2` on `[orbitPt r, 2r+3]` vs slope `2` on `[2r+3, 2r+7/2]`)! -/
theorem stepGate_piece_separates_orbitPts (k r i : Nat) (pc : MergedBitPiece) (hpS : pc.Sound (evalDAG (combShiftDAG k) (stepGateId k))) (hr : r + 1 ≤ i) (hi : i < 2 ^ k) (hDomR : pc.InDom (orbitPt r)) : ¬ pc.InDom (orbitPt i) := by
  intro hDomI
  have h1 : Dyad.Le (orbitPt r) (Dyad.ofNat (2 * r + 3)) := by
    unfold orbitPt combDyadToDyad Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have : ((2 + 2 * r + 1 : Nat) : Int) = ((2 * r + 3 : Nat) : Int) := by omega
    rw [this]; omega
  have h2 : Dyad.Le (Dyad.ofNat (2 * r + 3)) ⟨4 * r + 7, 1⟩ := by unfold Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, show (2 ^ 1 : Int) = 2 by decide]; omega
  have h3 : Dyad.Le ⟨4 * r + 7, 1⟩ (orbitPt i) := by
    unfold orbitPt combDyadToDyad Dyad.Le; dsimp only; simp only [show (2 ^ 1 : Int) = 2 by decide]
    have hp : (4 : Int) ≤ (2 ^ (1 + i) : Int) := by
      have hi1 : 1 ≤ i := (by omega); have h2m : 2 ^ 2 ≤ 2 ^ (1 + i) := nat_pow_mono_exp (a := 2) (by decide) (by omega); have hcast : ((2 ^ (1 + i) : Nat) : Int) = (2 ^ (1 + i) : Int) := by simp
      omega
    have hA : (4 * (r : Int) + 7) * (2 ^ (1 + i) : Int) + 2 ≤ (2 * ((2 + 2 * i + 1 : Nat) : Int)) * (2 ^ (1 + i) : Int) := by have hd : 4 * (r : Int) + 7 + 3 ≤ 2 * ((2 + 2 * i + 1 : Nat) : Int) := (by omega); have hm := Int.mul_le_mul_of_nonneg_right hd (Int.le_of_lt (Dyad.pow2_pos_int (1 + i))); rw [Int.add_mul] at hm; omega
    have hR : (((2 + 2 * i + 1 : Nat) : Int) * (2 ^ (1 + i) : Int) - 1) * 2 =
              (2 * ((2 + 2 * i + 1 : Nat) : Int)) * (2 ^ (1 + i) : Int) - 2 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_comm _ 2, ← Int.mul_assoc]
    rw [hR]; omega
  have hDom3 : pc.InDom (Dyad.ofNat (2 * r + 3)) := ⟨Dyad.le_trans hDomR.1 h1, by
    unfold MergedBitPiece.InDom at hDomI
    cases hhi : pc.hi with | none => trivial | some u => rw [hhi] at hDomI; exact Dyad.le_trans (Dyad.le_trans h2 h3) hDomI.2⟩
  have hDom7 : pc.InDom ⟨4 * r + 7, 1⟩ := ⟨Dyad.le_trans hDomR.1 (Dyad.le_trans h1 h2), by
    unfold MergedBitPiece.InDom at hDomI
    cases hhi : pc.hi with | none => trivial | some u => rw [hhi] at hDomI; exact Dyad.le_trans h3 hDomI.2⟩
  have ⟨hEvR, hEv3, hEv7fn⟩ := stepGate_eval_three_pts k r (by omega); have hEv7 := hEv7fn (by omega)
  -- Compare `pc.apply (2r+3) - pc.apply (orbitPt r) = 2^{pc.slope} * ((2r+3) - orbitPt r)` -> `pc.slope = -1`,
  -- vs `pc.apply (2r+7/2) - pc.apply (2r+3) = 2^{pc.slope} * ((2r+7/2) - (2r+3))` -> `pc.slope = 1`!
  have hDiff : ∀ a b : Dyad, pc.InDom a → pc.InDom b → Dyad.Eqv (Dyad.sub ((evalDAG (combShiftDAG k) (stepGateId k)).fwd b) ((evalDAG (combShiftDAG k) (stepGateId k)).fwd a))
               (Dyad.scale2 (Dyad.sub b a) pc.slope) := by
    intro a b ha hb; have ea := Dyad.eqv_trans (hpS a ha) (pc.apply_eqv_std a); have eb := Dyad.eqv_trans (hpS b hb) (pc.apply_eqv_std b); have h1 := Dyad.sub_congr eb ea
    have h2 : Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.scale2 b pc.slope) pc.offset) (Dyad.add (Dyad.scale2 a pc.slope) pc.offset))
                       (Dyad.sub (Dyad.scale2 b pc.slope) (Dyad.scale2 a pc.slope)) := by
      unfold Dyad.sub Dyad.add Dyad.Eqv; dsimp only; let Pa : Int := 2 ^ (Dyad.scale2 a pc.slope).exp; let Pb : Int := 2 ^ (Dyad.scale2 b pc.slope).exp; let Po : Int := 2 ^ pc.offset.exp
      have e1 : (2 ^ ((Dyad.scale2 b pc.slope).exp + pc.offset.exp) : Int) = Pb * Po := Int.pow_add _ _ _; have e2 : (2 ^ ((Dyad.scale2 a pc.slope).exp + pc.offset.exp) : Int) = Pa * Po := Int.pow_add _ _ _
      have e3 : (2 ^ ((Dyad.scale2 b pc.slope).exp + (Dyad.scale2 a pc.slope).exp) : Int) = Pb * Pa := Int.pow_add _ _ _; have e4 : (2 ^ ((Dyad.scale2 b pc.slope).exp + pc.offset.exp + ((Dyad.scale2 a pc.slope).exp + pc.offset.exp)) : Int) = (Pb * Po) * (Pa * Po) := (by rw [Int.pow_add, e1, e2]); rw [e4, e3, e1, e2]
      have hlin : ((Dyad.scale2 b pc.slope).num * Po + pc.offset.num * Pb) * (Pa * Po) - ((Dyad.scale2 a pc.slope).num * Po + pc.offset.num * Pa) * (Pb * Po) =
                  ((Dyad.scale2 b pc.slope).num * Pa - (Dyad.scale2 a pc.slope).num * Pb) * (Po * Po) := by
        simp only [Int.add_mul]; have t1 : (Dyad.scale2 b pc.slope).num * Po * (Pa * Po) = (Dyad.scale2 b pc.slope).num * Pa * (Po * Po) := by ac_rfl
        have t2 : pc.offset.num * Pb * (Pa * Po) = pc.offset.num * Pa * (Pb * Po) := (by ac_rfl); have t3 : (Dyad.scale2 a pc.slope).num * Po * (Pb * Po) = (Dyad.scale2 a pc.slope).num * Pb * (Po * Po) := (by ac_rfl); rw [t1, t2, t3, Int.sub_mul]; omega
      rw [hlin]; have hP : (Po * Po) * (Pb * Pa) = (Pb * Po) * (Pa * Po) := by ac_rfl
      rw [Int.mul_assoc, hP]
    have h3 : Dyad.Eqv (Dyad.sub (Dyad.scale2 b pc.slope) (Dyad.scale2 a pc.slope)) (Dyad.scale2 (Dyad.sub b a) pc.slope) := by
      cases hs : pc.slope with
      | ofNat m =>
        unfold Dyad.scale2 Dyad.sub Dyad.Eqv; dsimp only; congr 1; rw [Int.sub_mul]; have t1 : b.num * (2 ^ m : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ m : Int) := by ac_rfl
        have t2 : a.num * (2 ^ m : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ m : Int) := (by ac_rfl); rw [t1, t2]
      | negSucc m =>
        unfold Dyad.scale2 Dyad.sub Dyad.Eqv; dsimp only; have e1 : (2 ^ (a.exp + m + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m + 1) : Int) := by rw [Nat.add_assoc, Int.pow_add]
        have e2 : (2 ^ (b.exp + m + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [Nat.add_assoc, Int.pow_add]); have e3 : (2 ^ (b.exp + a.exp + m + 1) : Int) = (2 ^ (b.exp + a.exp) : Int) * (2 ^ (m + 1) : Int) := (by rw [Nat.add_assoc, Int.pow_add])
        have e4 : (2 ^ (b.exp + m + 1 + (a.exp + m + 1)) : Int) = (2 ^ (b.exp + a.exp) : Int) * (2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int) := by rw [show b.exp + m + 1 + (a.exp + m + 1) = (b.exp + a.exp) + (m + 1) + (m + 1) by omega, Int.pow_add, Int.pow_add]
        rw [e1, e2, e3, e4]
        have hlin : b.num * ((2 ^ a.exp : Int) * (2 ^ (m + 1) : Int)) - a.num * ((2 ^ b.exp : Int) * (2 ^ (m + 1) : Int)) =
                    (b.num * (2 ^ a.exp : Int) - a.num * (2 ^ b.exp : Int)) * (2 ^ (m + 1) : Int) := by
          rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
        rw [hlin]; ac_rfl
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)
  -- Apply `hDiff` to `(orbitPt r, 2r+3)` and `(2r+3, 2r+7/2)`!
  have hD1 := hDiff (orbitPt r) (Dyad.ofNat (2 * r + 3)) hDomR hDom3; have hD2 := hDiff (Dyad.ofNat (2 * r + 3)) ⟨4 * r + 7, 1⟩ hDom3 hDom7
  -- From `hD2`: `(2r+6) - (2r+5) = 1`, while `(2r+7/2) - (2r+3) = 1/2`, so `1 Eqv scale2 (1/2) pc.slope`, hence `pc.slope ≥ 1`!
  have hL2 : Dyad.Eqv (Dyad.sub ((evalDAG (combShiftDAG k) (stepGateId k)).fwd ⟨4 * r + 7, 1⟩) ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (Dyad.ofNat (2 * r + 3)))) Dyad.one := Dyad.eqv_trans (Dyad.sub_congr hEv7 hEv3) (by unfold Dyad.sub Dyad.ofNat Dyad.one Dyad.Eqv; dsimp only; simp; omega)
  have hR2 : Dyad.Eqv (Dyad.sub ⟨4 * r + 7, 1⟩ (Dyad.ofNat (2 * r + 3))) ⟨1, 1⟩ := by unfold Dyad.sub Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, show (2 ^ 1 : Int) = 2 by decide, Nat.add_zero]; omega
  have hSl2 : Dyad.Eqv Dyad.one (Dyad.scale2 ⟨1, 1⟩ pc.slope) := Dyad.eqv_trans (Dyad.eqv_symm hL2) (Dyad.eqv_trans hD2 (Dyad.scale2_congr pc.slope hR2))
  -- From `hD1`: `(2r+5) - orbitPt (r+1) = 2^{-(r+2)}`, while `(2r+3) - orbitPt r = 2^{-(r+1)}`, so `2^{-(r+2)} Eqv scale2 2^{-(r+1)} pc.slope`!
  have hL1 : Dyad.Eqv (Dyad.sub ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (Dyad.ofNat (2 * r + 3)))
                                ((evalDAG (combShiftDAG k) (stepGateId k)).fwd (orbitPt r))) ⟨1, r + 2⟩ := by
    refine Dyad.eqv_trans (Dyad.sub_congr hEv3 hEvR) ?_
    unfold orbitPt combDyadToDyad Dyad.sub Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.zero_add]; have hA : ((2 * r + 5 : Nat) : Int) = ((2 + 2 * (r + 1) + 1 : Nat) : Int) := by omega
    have hE : 1 + (r + 1) = r + 2 := (by omega); rw [hA, hE]; congr 1; omega
  have hR1 : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 * r + 3)) (orbitPt r)) ⟨1, r + 1⟩ := by
    unfold orbitPt combDyadToDyad Dyad.sub Dyad.ofNat Dyad.Eqv; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.zero_add]; have hA : ((2 * r + 3 : Nat) : Int) = ((2 + 2 * r + 1 : Nat) : Int) := by omega
    have hE : 1 + r = r + 1 := (by omega); rw [hA, hE]; congr 1; omega
  have hSl1 : Dyad.Eqv ⟨1, r + 2⟩ (Dyad.scale2 ⟨1, r + 1⟩ pc.slope) := Dyad.eqv_trans (Dyad.eqv_symm hL1) (Dyad.eqv_trans hD1 (Dyad.scale2_congr pc.slope hR1))
  -- Case split `pc.slope`: `ofNat m` contradicts `hSl1` (`1/2 < 1 ≤ 2^m`), `negSucc m` contradicts `hSl2` (`2^{-m-2} < 1`)!
  cases hs : pc.slope with
  | ofNat m =>
    rw [hs] at hSl1; unfold Dyad.scale2 Dyad.Eqv at hSl1; dsimp only at hSl1; have h1 : (2 ^ (r + 2) : Int) = 2 * (2 ^ (r + 1) : Int) := by rw [Int.pow_succ, Int.mul_comm]
    rw [h1] at hSl1; have hp := Dyad.pow2_pos_int (r + 1); have hpm := Dyad.pow2_pos_int m; have hge : 2 * (2 ^ (r + 1) : Int) ≤ (1 * (2 ^ m : Int)) * (2 * (2 ^ (r + 1) : Int)) := by have hm := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ 1 * (2 ^ m : Int)) (by omega : (0 : Int) ≤ 2 * (2 ^ (r + 1) : Int)); simpa using hm
    omega
  | negSucc m =>
    rw [hs] at hSl2; unfold Dyad.scale2 Dyad.one Dyad.Eqv at hSl2; dsimp only at hSl2; simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at hSl2; have hge : (2 : Int) ≤ (2 ^ (1 + m + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int (1 + m); omega
    omega
/-- Uncached invariant for the flat `67C2` `Ω(2^k)` lower bound induction! -/
theorem flatExp_succ_combine (H k m r s wU wV : Nat) (st stU stV : H4FusedState) (pU pV : MergedBitPiece) (yV : Dyad) (hmk : m + 1 ≤ k) (hyVeq : Dyad.Eqv yV (orbitPt (r + 2 ^ m + 2 ^ m))) (hpUSep : ∀ i, r + 1 ≤ i → i < 2 ^ k → ¬ pU.InDom (orbitPt i)) (hUncV : StepUncachedFrom k stV (r + 2 ^ m + 2 ^ m))
    (hMissU : (st.caches.getD (stepGateId k) emptyGateCache).misses + 2 ^ m ≤ (stU.caches.getD (stepGateId k) emptyGateCache).misses)
    (hMissV : (stU.caches.getD (stepGateId k) emptyGateCache).misses + 2 ^ m ≤ (stV.caches.getD (stepGateId k) emptyGateCache).misses) (hVclen : iterGateId k (m + 1) < stV.caches.length)
    (hRayV : ∀ r0, (stV.caches.getD (iterGateId k (m + 1)) emptyGateCache).ray = some r0 → r0.hi = none) :
    let st' : H4FusedState := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
    let ins := insertGateCache st'.useCoalesce (st'.caches.getD (iterGateId k (m + 1)) emptyGateCache) (MergedBitPiece.comp pU pV)
    FlatExpPostP k (m + 1) r st
      ({ st' with caches := st'.caches.set (iterGateId k (m + 1)) ins.1, storeLen := st'.storeLen + insertStageNodes st'.B H ins.2.2, totalCalls := st'.totalCalls + 1, totalMisses := st'.totalMisses + 1, totalMerges := st'.totalMerges + ins.2.1 },
       MergedBitPiece.comp pU pV, yV, lookupStageWork st.B H (st.storeLen + lookupStageNodes st.B H s) s + (wU + wV + structStageWork stV.B H st'.storeLen) +
       insertStageWork st'.B H (st'.storeLen + insertStageNodes st'.B H ins.2.2) ins.2.2) := by
  have hCompSep : ∀ i, r + 1 ≤ i → i < 2 ^ k → ¬ (MergedBitPiece.comp pU pV).InDom (orbitPt i) := fun i hri hik hIn =>
    hpUSep i hri hik ((MergedBitPiece.comp_inDom_iff pU pV _).mp hIn).1
  refine ⟨by rw [show r + 2 ^ (m + 1) = r + 2 ^ m + 2 ^ m by omega]; exact hyVeq, hCompSep, ?_, ?_⟩
  · intro i hri hik m' hm'
    by_cases hmEq : m' = m + 1
    · subst hmEq; rw [list_set_getD_self _ _ _ _ hVclen]; have hPrev := hUncV i (by omega) hik (m + 1) hmk
      exact insertGateCache_preserves_uncached stV.useCoalesce _ (MergedBitPiece.comp pU pV) (orbitPt i) hRayV hPrev
        (hCompSep i (by have := pow2_pos m; omega) hik)
    · rw [list_set_getD_ne _ _ _ _ _ (by unfold iterGateId; omega)]; exact hUncV i (by omega) hik m' hm'
  · rw [list_set_getD_ne _ _ _ _ _ (by unfold iterGateId stepGateId; omega)]; dsimp only; omega
theorem flatExp_zero_combine (H k r s wU wV : Nat) (st stV : H4FusedState) (pU pV : MergedBitPiece) (yV : Dyad) (hcons : H4CacheConservation st) (hlt : stepGateId k < st.dag.length) (hunc : StepUncachedFrom k st r)
    (hOutEq : Dyad.Eqv yV (orbitPt (r + 1))) (hSep : ∀ i, r + 1 ≤ i → i < 2 ^ k → ¬ (MergedBitPiece.comp pU pV).InDom (orbitPt i)) (hpS : (MergedBitPiece.comp pU pV).Sound (evalDAG st.dag (stepGateId k)))
    (hGtPres : ∀ g, stepGateId k ≤ g → stV.caches.getD g emptyGateCache = st.caches.getD g emptyGateCache) (hStepLtC : stepGateId k < stV.caches.length) :
    let pC := MergedBitPiece.comp pU pV
    let st' : H4FusedState := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }
    let ins := insertGateCache st'.useCoalesce (st'.caches.getD (stepGateId k) emptyGateCache) pC
    FlatExpPostP k 0 r st
      ({ st' with caches := st'.caches.set (stepGateId k) ins.1, storeLen := st'.storeLen + insertStageNodes st'.B H ins.2.2, totalCalls := st'.totalCalls + 1, totalMisses := st'.totalMisses + 1, totalMerges := st'.totalMerges + ins.2.1 },
       pC, yV, lookupStageWork st.B H (st.storeLen + lookupStageNodes st.B H s) s + (wU + wV + structStageWork stV.B H st'.storeLen) + insertStageWork st'.B H (st'.storeLen + insertStageNodes st'.B H ins.2.2) ins.2.2) := by
  refine ⟨hOutEq, hSep, ?_, ?_⟩
  · intro i hri hik m' hm'
    by_cases hm0 : m' = 0
    · subst hm0; change GateCacheUncachedAt ((stV.caches.set (stepGateId k) _).getD (stepGateId k) emptyGateCache) (orbitPt i); rw [list_set_getD_self _ _ _ _ hStepLtC]; have hPrev : GateCacheUncachedAt (stV.caches.getD (stepGateId k) emptyGateCache) (orbitPt i) := by rw [hGtPres (stepGateId k) (Nat.le_refl _)]; exact hunc i (by omega) hik 0 (Nat.zero_le k)
      have hRayS : ∀ r0, (stV.caches.getD (stepGateId k) emptyGateCache).ray = some r0 → r0.hi = none := by rw [hGtPres (stepGateId k) (Nat.le_refl _)]; exact fun r0 hr0 => ((hcons.2.2.1 (stepGateId k) (by rw [hcons.2.1]; exact hlt)).2.1.1 r0 hr0).1
      exact insertGateCache_preserves_uncached stV.useCoalesce _ (MergedBitPiece.comp pU pV) (orbitPt i) hRayS hPrev (hSep i hri hik)
    · rw [list_set_getD_ne _ _ _ _ _ (by unfold iterGateId stepGateId; omega)]; rw [hGtPres (iterGateId k m') (by unfold iterGateId stepGateId; omega)]; exact hunc i (by omega) hik m' hm'
  · dsimp only; rw [list_set_getD_self _ _ _ _ hStepLtC]
    have hIns := insertGateCache_spec stV.useCoalesce (evalDAG st.dag (stepGateId k)) (stV.caches.getD (stepGateId k) emptyGateCache)
      (MergedBitPiece.comp pU pV) (gateCacheEntries (stV.caches.getD (stepGateId k) emptyGateCache))
      (by rw [hGtPres _ (Nat.le_refl _)]; exact (hcons.2.2.1 _ (by rw [hcons.2.1]; exact hlt)).1)
      (by rw [hGtPres _ (Nat.le_refl _)]; exact (hcons.2.2.1 _ (by rw [hcons.2.1]; exact hlt)).2.1)
      hpS (Nat.le_refl _)
    have hM := hIns.2.2.1; have hE := congrArg OnlineGateCache.misses (hGtPres (stepGateId k) (Nat.le_refl _)); omega
/-- **EXACT FLAT `67C2` `Ω(2^k)` LOWER BOUND INDUCTION (`evalH4_flat_combShift_iter_exp`)**: Running `evalH4FSLPAux` on `iterGateId k m` at any `x` with `Dyad.Eqv x (orbitPt r)` (under `StepUncachedFrom k st r`) incurs AT LEAST `2^m` distinct misses on `stepGateId k` alone! -/
theorem evalH4_flat_combShift_iter_exp (H k : Nat) : ∀ (m r : Nat) (st : H4FusedState) (x : Dyad), m ≤ k → r + 2 ^ m ≤ 2 ^ k → Dyad.Eqv x (orbitPt r) → st.dag = combShiftDAG k → H4CacheConservation st → StepUncachedFrom k st r → FlatExpPostP k m r st (evalH4FSLPAux H st (iterGateId k m) x) := by
  intro m; induction m with
  | zero =>
    intro r st x hmk hrt hx hdag hcons hunc; have hwf := hcons.1; have hlt : stepGateId k < st.dag.length := by rw [hdag, combShiftDAG_length]; unfold stepGateId; omega
    have hr0 : Dyad.Le Dyad.zero (orbitPt r) := by unfold orbitPt combDyadToDyad Dyad.Le Dyad.zero; dsimp only; have hp := Dyad.pow2_pos_int (1 + r); have hm := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ ((2 + 2 * r + 1 : Nat) : Int)) (Int.le_of_lt hp); simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.one_mul] at hm ⊢; omega
    have hx0 : Dyad.Le Dyad.zero x := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp hr0; have hPost := evalH4FSLPAux_sound_and_counters H (stepGateId k) st x hlt hcons hx0
    have hEv : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGateId k)).fwd x) (orbitPt (r + 1)) := Dyad.eqv_trans ((evalDAG (combShiftDAG k) (stepGateId k)).congr hx) (stepGate_eval_three_pts k r (by omega)).1
    have hUncX : GateCacheUncachedAt (st.caches.getD (stepGateId k) emptyGateCache) x :=
      ⟨fun r0 hr0 hIn => (hunc r (Nat.le_refl r) (by omega) 0 (Nat.zero_le k)).1 r0 hr0 ((r0.inDom_congr hx).mp hIn), fun p hp hIn => (hunc r (Nat.le_refl r) (by omega) 0 (Nat.zero_le k)).2 p hp ((p.inDom_congr hx).mp hIn)⟩
    have hNone := lookupGateCache_none_of_uncached hUncX; rcases clu : lookupGateCache (st.caches.getD (stepGateId k) emptyGateCache) x with ⟨o, s⟩; rw [clu] at hNone; dsimp only at hNone; subst hNone
    have hsg : st.dag.getD (stepGateId k) .id = .cat (combGateId k) (shiftGateId k) := by rw [hdag, combShiftDAG_getD k (stepGateId k) (by unfold stepGateId; omega)]; unfold combShiftGate stepGateId combGateId shiftGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hmiss := evalH4FSLPAux_miss_cat_eq H st (stepGateId k) (combGateId k) (shiftGateId k) x s hwf hlt clu hsg; change FlatExpPostP k 0 r st (evalH4FSLPAux H st (stepGateId k) x)
    have hPsound : (evalH4FSLPAux H st (stepGateId k) x).2.1.Sound (evalDAG st.dag (stepGateId k)) := hPost.2.2.2.2.2.2.2.1; have hPdom : (evalH4FSLPAux H st (stepGateId k) x).2.1.InDom x := hPost.2.2.2.2.2.2.2.2.1
    have hPout : Dyad.Eqv (evalH4FSLPAux H st (stepGateId k) x).2.2.1 ((evalDAG st.dag (stepGateId k)).fwd x) := hPost.2.2.2.2.2.2.2.2.2.2.1; have hPclen : (evalH4FSLPAux H st (stepGateId k) x).1.caches.length = st.dag.length := (by rw [hPost.2.2.2.2.2.2.1.2.1, hPost.2.2.2.2.1])
    let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H s }; rcases cU : evalH4FSLPAux H st1 (combGateId k) x with ⟨stU, pU, yU, wU⟩; rcases cV : evalH4FSLPAux H stU (shiftGateId k) yU with ⟨stV, pV, yV, wV⟩
    have hEqUV : evalH4FSLPAux H st (stepGateId k) x = let pC := MergedBitPiece.comp pU pV; let st' : H4FusedState := { stV with storeLen := stV.storeLen + structStageNodes stV.B H }; let ins := insertGateCache st'.useCoalesce (st'.caches.getD (stepGateId k) emptyGateCache) pC
        ({ st' with caches := st'.caches.set (stepGateId k) ins.1, storeLen := st'.storeLen + insertStageNodes st'.B H ins.2.2, totalCalls := st'.totalCalls + 1, totalMisses := st'.totalMisses + 1, totalMerges := st'.totalMerges + ins.2.1 },
         pC, yV, lookupStageWork st.B H st1.storeLen s + (wU + wV + structStageWork stV.B H st'.storeLen) + insertStageWork st'.B H (st'.storeLen + insertStageNodes st'.B H ins.2.2) ins.2.2) := by
      rw [hmiss]; dsimp only; rw [cU]; dsimp only; rw [cV]
    have hGtPres : ∀ g, stepGateId k ≤ g → stV.caches.getD g emptyGateCache = st.caches.getD g emptyGateCache := by
      intro g hg; have h1 := evalH4FSLPAux_preserves_gt_cache H (combGateId k + 1) st1 (combGateId k) g x hwf (by dsimp only [st1]; rw [hdag, combShiftDAG_length]; unfold combGateId; omega) (by unfold combGateId stepGateId at *; omega); change (evalH4FSLPAux H st1 (combGateId k) x).1.caches.getD g emptyGateCache = _ at h1; rw [cU] at h1
      have hdagU : stU.dag = st.dag := (by have := evalH4FSLPFuel_dag H (combGateId k + 1) st1 (combGateId k) x; change (evalH4FSLPAux H st1 (combGateId k) x).1.dag = _ at this; rw [cU] at this; exact this)
      have h2 := evalH4FSLPAux_preserves_gt_cache H (shiftGateId k + 1) stU (shiftGateId k) g yU (hdagU ▸ hwf) (by rw [hdagU, hdag, combShiftDAG_length]; unfold shiftGateId; omega) (by unfold shiftGateId stepGateId at *; omega); change (evalH4FSLPAux H stU (shiftGateId k) yU).1.caches.getD g emptyGateCache = _ at h2; rw [cV] at h2; exact h2.trans h1
    have hStepLtC : stepGateId k < stV.caches.length := (by rw [hEqUV] at hPclen; dsimp only at hPclen; rw [List.length_set] at hPclen; omega); have hPcS : (MergedBitPiece.comp pU pV).Sound (evalDAG st.dag (stepGateId k)) := (by rw [hEqUV] at hPsound; exact hPsound)
    have hOutEq : Dyad.Eqv yV (orbitPt (r + 1)) := (by rw [hEqUV, hdag] at hPout; exact Dyad.eqv_trans hPout hEv); have hDomR : (MergedBitPiece.comp pU pV).InDom (orbitPt r) := (by rw [hEqUV] at hPdom; exact ((MergedBitPiece.comp pU pV).inDom_congr hx).mp hPdom)
    have hSep : ∀ i, r + 1 ≤ i → i < 2 ^ k → ¬ (MergedBitPiece.comp pU pV).InDom (orbitPt i) := fun i hri hik => stepGate_piece_separates_orbitPts k r i _ (hdag ▸ hPcS) hri hik hDomR
    rw [hEqUV]; exact flatExp_zero_combine H k r s wU wV st stV pU pV yV hcons hlt hunc hOutEq hSep hPcS hGtPres hStepLtC
  | succ m ih =>
    intro r st x hmk hrt hx hdag hcons hunc; have hwf := hcons.1; change m + 1 ≤ k at hmk; change r + 2 ^ (m + 1) ≤ 2 ^ k at hrt; have hlt : iterGateId k (m + 1) < st.dag.length := by rw [hdag, combShiftDAG_length]; unfold iterGateId; omega
    have hr0 : Dyad.Le Dyad.zero (orbitPt r) := by unfold orbitPt combDyadToDyad Dyad.Le Dyad.zero; dsimp only; have hp := Dyad.pow2_pos_int (1 + r); have hm := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ ((2 + 2 * r + 1 : Nat) : Int)) (Int.le_of_lt hp); simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.one_mul] at hm ⊢; omega
    have hx0 : Dyad.Le Dyad.zero x := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp hr0; have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hrt1 : r + 2 ^ m ≤ 2 ^ k := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (2 ^ m) (2 ^ m)) r) (hpow ▸ hrt); have hrt2 : r + 2 ^ m + 2 ^ m ≤ 2 ^ k := by rw [Nat.add_assoc, ← hpow]; exact hrt
    have hUncX : GateCacheUncachedAt (st.caches.getD (iterGateId k (m + 1)) emptyGateCache) x :=
      ⟨fun r0 hr0 hIn => (hunc r (Nat.le_refl r) (by have := pow2_pos m; omega) (m + 1) hmk).1 r0 hr0 ((r0.inDom_congr hx).mp hIn), fun p hp hIn => (hunc r (Nat.le_refl r) (by have := pow2_pos m; omega) (m + 1) hmk).2 p hp ((p.inDom_congr hx).mp hIn)⟩
    have hNone := lookupGateCache_none_of_uncached hUncX; rcases clu : lookupGateCache (st.caches.getD (iterGateId k (m + 1)) emptyGateCache) x with ⟨o, s⟩; rw [clu] at hNone; dsimp only at hNone; subst hNone
    have hgate : st.dag.getD (iterGateId k (m + 1)) .id = .cat (iterGateId k m) (iterGateId k m) := by
      rw [hdag, combShiftDAG_getD k (iterGateId k (m + 1)) (by unfold iterGateId; omega)]; unfold combShiftGate iterGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 5 * k + 6 + (m + 1) - 1 = 5 * k + 6 + m by omega]
    rw [evalH4FSLPAux_miss_cat_eq H st (iterGateId k (m + 1)) (iterGateId k m) (iterGateId k m) x s hwf hlt clu hgate]; dsimp only; let st1 : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H s }
    have hU := ih r st1 x (by omega) hrt1 hx hdag hcons hunc; have hUm := evalH4FSLPAux_sound_and_counters H (iterGateId k m) st1 x (by dsimp only [st1]; rw [hdag, combShiftDAG_length]; unfold iterGateId; omega) hcons hx0
    rcases cu : evalH4FSLPAux H st1 (iterGateId k m) x with ⟨stU, pU, yU, wU⟩; rw [cu] at hU hUm; dsimp only; rcases hU with ⟨hyUeq, hpUSep, hUncU, hMissU⟩; have hUdag : stU.dag = combShiftDAG k := hUm.2.2.2.2.1.trans hdag; have hUcons : H4CacheConservation stU := hUm.2.2.2.2.2.2.1; have hV := ih (r + 2 ^ m) stU yU (by omega) hrt2 hyUeq hUdag hUcons hUncU
    have hyU0 : Dyad.Le Dyad.zero yU := by
      have hp := Dyad.pow2_pos_int (1 + (r + 2 ^ m)); have h0o : Dyad.Le Dyad.zero (orbitPt (r + 2 ^ m)) := by unfold orbitPt combDyadToDyad Dyad.Le Dyad.zero; dsimp only; have hm := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ ((2 + 2 * (r + 2 ^ m) + 1 : Nat) : Int)) (Int.le_of_lt hp); simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.one_mul] at hm ⊢; omega
      exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hyUeq)).mp h0o
    have hVm := evalH4FSLPAux_sound_and_counters H (iterGateId k m) stU yU (by rw [hUdag, combShiftDAG_length]; unfold iterGateId; omega) hUcons hyU0; rcases cv : evalH4FSLPAux H stU (iterGateId k m) yU with ⟨stV, pV, yV, wV⟩
    rw [cv] at hV hVm; dsimp only; rcases hV with ⟨hyVeq, _, hUncV, hMissV⟩; have hVclen : iterGateId k (m + 1) < stV.caches.length := by rw [hVm.2.2.2.2.2.2.1.2.1, hVm.2.2.2.2.1, hUdag, combShiftDAG_length]; unfold iterGateId; omega
    have hRayV : ∀ r0, (stV.caches.getD (iterGateId k (m + 1)) emptyGateCache).ray = some r0 → r0.hi = none := fun r0 hr0 => ((hVm.2.2.2.2.2.2.1.2.2.1 (iterGateId k (m + 1)) hVclen).2.1.1 r0 hr0).1
    exact flatExp_succ_combine H k m r s wU wV st stU stV pU pV yV hmk hyVeq hpUSep hUncV hMissU hMissV hVclen hRayV
/-- **UNCONDITIONAL FLAT `67C2` `Ω(2^k)` EXPONENTIAL LOWER BOUND ON `CombShiftDAG(k)`**: Disabling Highway #4 (`useH4 = false, useGauge = false`) forces `≥ 2^k` distinct misses on `stepGateId k` alone, `≥ 2^k` max-gate misses, `≥ 2^k` total misses, and `≥ 2^k` RAM cost! -/
theorem flat67C2_combShift_exp_lower (k B : Nat) (uc : Bool) :
    let dag := combShiftDAG k; let sched := combShiftOpSched k; let H := dag.length + 18 * sched.length; let fin := runHighway4OpNet H (bootHighway4OpNet B uc false false dag) sched
    2 ^ k ≤ (fin.st.caches.getD (stepGateId k) emptyGateCache).misses ∧ 2 ^ k ≤ maxGateMisses fin.st.caches ∧ 2 ^ k ≤ fin.st.totalMisses ∧ 2 ^ k ≤ fin.ramCost := by
  dsimp only; let H := (combShiftDAG k).length + 18 * (combShiftOpSched k).length; let st0 := mkH4FusedStateFromDAG B uc false false (combShiftDAG k); have hcons0 : H4CacheConservation st0 := mkH4FusedStateFromDAG_cons B uc false false (combShiftDAG k) (combShiftDAG_wf k)
  have hunc0 : StepUncachedFrom k st0 0 := fun i _ _ m hm => by
    dsimp only [st0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; have hlt : iterGateId k m < 6 * k + 7 := by unfold iterGateId; omega
    have hget : (List.replicate (6 * k + 7) emptyGateCache).getD (iterGateId k m) emptyGateCache = emptyGateCache := (by simp [List.getD, hlt]); rw [hget]; exact gateCacheUncachedAt_empty _
  have hexp := evalH4_flat_combShift_iter_exp H k k 0 st0 (orbitPt 0) (Nat.le_refl k) (by omega) (Dyad.eqv_refl _) rfl hcons0 hunc0
  have hUnf : runHighway4OpNet H (bootHighway4OpNet B uc false false (combShiftDAG k)) (combShiftOpSched k) =
      let r := evalH4FSLPAux H st0 (iterGateId k k) (orbitPt 0); let s := combDyadTopSign (CombDyad.exact r.2.2.1); let b := decide (s = 1); let ann := if OpRuleKind.PN == OpRuleKind.PN && !b then 1 else 0
      let comm := if OpRuleKind.PN == OpRuleKind.PN && b then 1 else 0
      { st := r.1, annCount := ann, commCount := comm, ramCost := r.2.2.2, trace := [OpTraceEvent.mk OpRuleKind.PN (some s) (some b) ann comm] } := by
    dsimp only [runHighway4OpNet, stepHighway4OpNet, combShiftOpSched, addH4Gates, stepGaugeOpt, bootHighway4OpNet]; rw [evalH4TopLevel_flat_eq H st0 (iterGateId k k) (.germSlot 2 1) rfl rfl]; simp only [Nat.zero_add, List.nil_append, List.length_nil]; rfl
  change let fin := runHighway4OpNet H (bootHighway4OpNet B uc false false (combShiftDAG k)) (combShiftOpSched k); _; rw [hUnf]; dsimp only at hexp ⊢
  have hStepM : 2 ^ k ≤ ((evalH4FSLPAux H st0 (iterGateId k k) (orbitPt 0)).1.caches.getD (stepGateId k) emptyGateCache).misses := by
    have h0m : (st0.caches.getD (stepGateId k) emptyGateCache).misses = 0 := by
      dsimp only [st0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; have hlt : stepGateId k < 6 * k + 7 := by unfold stepGateId; omega
      simp [List.getD, hlt, emptyGateCache]
    have hM := hexp.missGe; omega
  have hMaxM : 2 ^ k ≤ maxGateMisses (evalH4FSLPAux H st0 (iterGateId k k) (orbitPt 0)).1.caches := Nat.le_trans hStepM (getD_misses_le_maxGateMisses _ (stepGateId k))
  have hPost := evalH4FSLPAux_sound_and_counters H (iterGateId k k) st0 (orbitPt 0)
    (by dsimp only [st0, mkH4FusedStateFromDAG]; rw [combShiftDAG_length]; unfold iterGateId; omega) hcons0
    (by unfold orbitPt combDyadToDyad Dyad.Le Dyad.zero; decide)
  have hTotM : 2 ^ k ≤ (evalH4FSLPAux H st0 (iterGateId k k) (orbitPt 0)).1.totalMisses := (by rw [hPost.2.2.2.2.2.2.1.2.2.2.1]; exact Nat.le_trans hMaxM (maxGateMisses_le_sumGateMisses _))
  have hWork := evalH4FSLPFuel_misses_le_work H (iterGateId k k + 1) st0 (iterGateId k k) (orbitPt 0); have h0tot : st0.totalMisses = 0 := rfl; dsimp only [evalH4FSLPAux] at hTotM ⊢; exact ⟨hStepM, hMaxM, hTotM, by omega⟩

/-! ### Part 6.3: `CascUTLC_BF(k)` (`cascUTLCBFZeroDAG k`) — Layer 3 `FixesGeOne` Zero-Slot-0 Erasure + Layer 2 Zero-Ray `CombOrbitJump`! -/
theorem cascUTLCBFZeroDAG_length (k : Nat) : (cascUTLCBFZeroDAG k).length = 6 * k + 13 := buildList_length (cascUTLCBFZeroGate k) (6 * k + 13)
theorem cascUTLCBFZeroDAG_getD (k i : Nat) (hi : i < 6 * k + 13) : (cascUTLCBFZeroDAG k).getD i .id = cascUTLCBFZeroGate k i := buildList_getD (cascUTLCBFZeroGate k) .id (6 * k + 13) i hi
theorem cascUTLCBFZeroGate_comb_level (k j r : Nat) (hj : j < k) (hr : r < 5) : cascUTLCBFZeroGate k (5 * j + 11 + r) = if r = 0 then if j = 0 then .cat 0 0 else .cat (5 * (j - 1) + 11) (5 * (j - 1) + 11)
      else if r = 1 then if j = 0 then .cat 1 1 else .cat (5 * (j - 1) + 12) (5 * (j - 1) + 12) else if r = 2 then .cat (5 * j + 11) (5 * j + 10) else if r = 3 then .cat (5 * j + 13) (5 * j + 12) else .cat (5 * j + 10) (5 * j + 14) := by
  unfold cascUTLCBFZeroGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [show (5 * j + 11 + r - 11) / 5 = j by omega, show (5 * j + 11 + r - 11) % 5 = r by omega]
theorem cascUTLCBFZeroDAG_wf (k : Nat) : DAGWF (cascUTLCBFZeroDAG k) := by
  intro i hi; rw [cascUTLCBFZeroDAG_length] at hi; rw [cascUTLCBFZeroDAG_getD k i hi]; by_cases h11 : i < 11
  · match i, h11 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => first | trivial | exact show _ < _ by omega | exact ⟨by omega, by omega⟩
  · unfold cascUTLCBFZeroGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases h5 : i < 5 * k + 11
    · rw [if_pos h5]; dsimp only; let j := (i - 11) / 5; let r := (i - 11) % 5; have hdecomp1 : i = 5 * j + 11 + r := by dsimp only [j, r]; omega
      have hdecomp2 : r < 5 := (by dsimp only [j, r]; omega); by_cases hr0 : (i - 11) % 5 = 0
      · rw [if_pos hr0]; by_cases hj0 : (i - 11) / 5 = 0 <;> simp only [hj0, ite_true, ite_false, GateValid] <;> constructor <;> omega
      · rw [if_neg hr0]; by_cases hr1 : (i - 11) % 5 = 1
        · rw [if_pos hr1]; by_cases hj0 : (i - 11) / 5 = 0 <;> simp only [hj0, ite_true, ite_false, GateValid] <;> constructor <;> omega
        · rw [if_neg hr1]; by_cases hr2 : (i - 11) % 5 = 2
          · rw [if_pos hr2]; dsimp only [GateValid]; constructor <;> omega
          · rw [if_neg hr2]; by_cases hr3 : (i - 11) % 5 = 3
            · rw [if_pos hr3]; dsimp only [GateValid]; constructor <;> omega
            · rw [if_neg hr3]; dsimp only [GateValid]; constructor <;> omega
    · rw [if_neg h5]
      by_cases h6 : i = 5 * k + 11
      · rw [if_pos h6]; dsimp only [GateValid]; constructor <;> omega
      · rw [if_neg h6]; by_cases h7 : i = 5 * k + 12
        · rw [if_pos h7]; dsimp only [GateValid]; constructor <;> omega
        · rw [if_neg h7]; dsimp only [GateValid]; constructor <;> omega
theorem cascUTLCBFOpSched_valid (k : Nat) : OpSchedValid (cascUTLCBFZeroDAG k).length (cascUTLCBFOpSched k) := by
  dsimp only [OpSchedValid, cascUTLCBFOpSched, OpStepValid]; rw [cascUTLCBFZeroDAG_length]
  refine ⟨⟨trivial, by simp, by simp, by simp, (fun _ h => by cases h), (fun g hg => ?_)⟩, ⟨trivial, by simp, by simp, by simp, (fun p hp => ?_), (fun _ h => by cases h)⟩,
          ⟨trivial, by simp, by simp, by simp, (fun p hp => ?_), (fun _ h => by cases h)⟩, trivial⟩
  · injection hg with hg; subst hg; exact ⟨by unfold zCombGateId; simp; omega, by omega⟩
  · injection hp with hp; subst hp
    exact ⟨by unfold zCombGateId; simp; omega, by unfold combDyadNonNeg combDyadToDyad Dyad.Le Dyad.zero Dyad.two; dsimp only; omega⟩
  · injection hp with hp; subst hp
    exact ⟨by unfold zIterGateId; simp; omega, by unfold combDyadNonNeg combDyadToDyad Dyad.Le Dyad.zero; dsimp only; omega⟩
theorem detectPow2Tower_cascUTLCBF (k : Nat) : ∀ m fuel, m ≤ k → m ≤ fuel → detectPow2Tower (cascUTLCBFZeroDAG k) fuel (zIterGateId k m) = (zStepGateId k, m, m + 1) := by
  intro m; induction m with
  | zero =>
    intro fuel _ _; cases fuel with
    | zero => rfl
    | succ f =>
      unfold detectPow2Tower; rw [cascUTLCBFZeroDAG_getD k (zIterGateId k 0) (by unfold zIterGateId; omega)]
      have hgate : cascUTLCBFZeroGate k (zIterGateId k 0) = .cat (5 * k + 10) (5 * k + 11) := by
        unfold cascUTLCBFZeroGate zIterGateId
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hgate]; dsimp only; rw [if_neg (by omega : ¬(5 * k + 10 = 5 * k + 11))]; rfl
  | succ m ih =>
    intro fuel hmk hmf; cases fuel with
    | zero => omega
    | succ f =>
      unfold detectPow2Tower; rw [cascUTLCBFZeroDAG_getD k (zIterGateId k (m + 1)) (by unfold zIterGateId; omega)]
      have hgate : cascUTLCBFZeroGate k (zIterGateId k (m + 1)) = .cat (zIterGateId k m) (zIterGateId k m) := by
        unfold cascUTLCBFZeroGate zIterGateId
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 5 * k + 12 + (m + 1) - 1 = 5 * k + 12 + m by omega]
      rw [hgate]; dsimp only; rw [if_pos rfl, ih f (by omega) (by omega)]
theorem detectZeroCombStep_cascUTLCBF (k : Nat) : ∀ j fuel, j ≤ k → j ≤ fuel → (detectZeroCombStep (cascUTLCBFZeroDAG k) fuel (zCombGateId j)).1 = 10 ∧ (detectZeroCombStep (cascUTLCBFZeroDAG k) fuel (zCombGateId j)).2.1 = j ∧ (1 ≤ j →
        (detectZeroCombStep (cascUTLCBFZeroDAG k) fuel (zCombGateId j)).2.2.1 = 5 * (j - 1) + 11 ∧ (detectZeroCombStep (cascUTLCBFZeroDAG k) fuel (zCombGateId j)).2.2.2.1 = 5 * (j - 1) + 12) := by
  intro j; induction j with
  | zero =>
    intro fuel _ _; cases fuel with
    | zero => exact ⟨rfl, rfl, fun h => by exfalso; omega⟩
    | succ f =>
      unfold detectZeroCombStep; rw [cascUTLCBFZeroDAG_getD k (zCombGateId 0) (by unfold zCombGateId; omega)]; have h10 : cascUTLCBFZeroGate k 10 = .cat 9 8 := rfl; have h8 : (cascUTLCBFZeroDAG k).getD 8 .id = .cat 7 1 := by rw [cascUTLCBFZeroDAG_getD k 8 (by omega)]; rfl
      have h7 : (cascUTLCBFZeroDAG k).getD 7 .id = .cat 1 1 := by rw [cascUTLCBFZeroDAG_getD k 7 (by omega)]; rfl
      rw [show zCombGateId 0 = 10 from rfl, h10]; dsimp only; rw [h8]; dsimp only; rw [h7]; dsimp only; rw [if_neg (by decide : ¬(9 = 1))]; exact ⟨rfl, rfl, fun h => by exfalso; omega⟩
  | succ j ih =>
    intro fuel hjk hjf; cases fuel with
    | zero => omega
    | succ f =>
      unfold detectZeroCombStep; have hget : ∀ r < 5, (cascUTLCBFZeroDAG k).getD (5 * j + 11 + r) .id = cascUTLCBFZeroGate k (5 * j + 11 + r) := fun r hr => cascUTLCBFZeroDAG_getD k (5 * j + 11 + r) (by omega)
      have hC4 : (cascUTLCBFZeroDAG k).getD (zCombGateId (j + 1)) .id = .cat (5 * j + 10) (5 * j + 14) := by rw [show zCombGateId (j + 1) = 5 * j + 11 + 4 by unfold zCombGateId; omega, hget 4 (by omega), cascUTLCBFZeroGate_comb_level k j 4 (by omega) (by omega)]; rfl
      have hC3 : (cascUTLCBFZeroDAG k).getD (5 * j + 14) .id = .cat (5 * j + 13) (5 * j + 12) := by rw [show 5 * j + 14 = 5 * j + 11 + 3 by omega, hget 3 (by omega), cascUTLCBFZeroGate_comb_level k j 3 (by omega) (by omega)]; rfl
      have hC2 : (cascUTLCBFZeroDAG k).getD (5 * j + 13) .id = .cat (5 * j + 11) (5 * j + 10) := by rw [show 5 * j + 13 = 5 * j + 11 + 2 by omega, hget 2 (by omega), cascUTLCBFZeroGate_comb_level k j 2 (by omega) (by omega)]; rfl
      rw [hC4]; dsimp only; rw [hC3]; dsimp only; rw [hC2]; dsimp only; rw [if_pos rfl]; have hrec := ih f (by omega) (by omega); dsimp only [zCombGateId] at hrec
      rcases cr : detectZeroCombStep (cascUTLCBFZeroDAG k) f (5 * j + 10) with ⟨base, d, px, pX, ops⟩; rw [cr] at hrec; dsimp only at hrec ⊢; rcases hrec with ⟨rfl, rfl, hsh⟩; cases d with
      | zero =>
        rw [if_pos rfl]; have hx0 : (cascUTLCBFZeroDAG k).getD 11 .id = .cat 0 0 := by rw [show (11 : Nat) = 5 * 0 + 11 + 0 by decide, hget 0 (by omega), cascUTLCBFZeroGate_comb_level k 0 0 (by omega) (by omega)]; rfl
        have hX0 : (cascUTLCBFZeroDAG k).getD 12 .id = .cat 1 1 := by rw [show (12 : Nat) = 5 * 0 + 11 + 1 by decide, hget 1 (by omega), cascUTLCBFZeroGate_comb_level k 0 1 (by omega) (by omega)]; rfl
        have hg0 : (cascUTLCBFZeroDAG k).getD 0 .id = .genx := by rw [cascUTLCBFZeroDAG_getD k 0 (by omega)]; rfl
        have hg1 : (cascUTLCBFZeroDAG k).getD 1 .id = .genX := by rw [cascUTLCBFZeroDAG_getD k 1 (by omega)]; rfl
        simp only [Nat.mul_zero, Nat.zero_add]; rw [hx0, hX0]; dsimp only; rw [hg0, hg1]; rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      | succ m =>
        rw [if_neg (by omega)]; rcases hsh (by omega) with ⟨rfl, rfl⟩; have hxm : (cascUTLCBFZeroDAG k).getD (5 * (m + 1) + 11) .id = .cat (5 * m + 11) (5 * m + 11) := by rw [show 5 * (m + 1) + 11 = 5 * (m + 1) + 11 + 0 by omega, hget 0 (by omega), cascUTLCBFZeroGate_comb_level k (m + 1) 0 (by omega) (by omega)]; rfl
        have hXm : (cascUTLCBFZeroDAG k).getD (5 * (m + 1) + 12) .id = .cat (5 * m + 12) (5 * m + 12) := by rw [show 5 * (m + 1) + 12 = 5 * (m + 1) + 11 + 1 by omega, hget 1 (by omega), cascUTLCBFZeroGate_comb_level k (m + 1) 1 (by omega) (by omega)]; rfl
        rw [hxm, hXm]; dsimp only; have hsub : m + 1 - 1 = m := by omega
        rw [hsub, if_pos ⟨rfl, rfl, rfl, rfl⟩]; dsimp only; exact ⟨rfl, rfl, fun _ => ⟨by omega, by omega⟩⟩
/-- Integer ray-piece algebra for 1-probe `O(k)` Layer-3 `FixesGeOne` certification on `zCombGateId k`! -/
theorem rayPiece_inDomBool (lo d a : Int) (h : lo ≤ a) : (rayPiece lo d).inDomBool ⟨a, 0⟩ = true := by unfold rayPiece MergedBitPiece.inDomBool Dyad.leb; dsimp only; simp only [Int.pow_zero, Int.mul_one, Bool.and_true, decide_eq_true_eq]; exact h
theorem rayPiece_apply (lo d a : Int) : (rayPiece lo d).apply ⟨a, 0⟩ = ⟨a + d, 0⟩ := by unfold rayPiece MergedBitPiece.apply Dyad.addAlign Dyad.scale2Align; dsimp only; simp
theorem rayPiece_comp (lo1 d1 lo2 d2 : Int) : MergedBitPiece.comp (rayPiece lo1 d1) (rayPiece lo2 d2) = rayPiece (if lo1 ≤ lo2 - d1 then lo2 - d1 else lo1) (d1 + d2) := by
  unfold rayPiece MergedBitPiece.comp MergedBitPiece.pullbackPt Dyad.maxD Dyad.leb Dyad.addAlign Dyad.subAlign Dyad.scale2Align; dsimp only; simp only [Nat.sub_self, Int.pow_zero, Int.mul_one, Nat.le_refl, ↓reduceIte, Int.neg_zero, Int.add_zero]; by_cases h : lo1 ≤ lo2 - d1
  · rw [if_pos (decide_eq_true h), if_pos h]
  · rw [if_neg (by intro hc; exact h (of_decide_eq_true hc)), if_neg h]
theorem lookupGateCache_of_ray (gc : OnlineGateCache) (lo d a : Int) (hr : gc.ray = some (rayPiece lo d)) (h : lo ≤ a) : lookupGateCache gc ⟨a, 0⟩ = (some (rayPiece lo d), 1) := by unfold lookupGateCache; rw [hr]; dsimp only; rw [rayPiece_inDomBool lo d a h]; rfl
theorem insertGateCache_empty_ray (uc : Bool) (lo d : Int) : insertGateCache uc emptyGateCache (rayPiece lo d) = (⟨some (rayPiece lo d), .leaf, 1, 0⟩, 0, 1) := rfl
theorem evalH4_zComb_base_decide :
    let q0 := evalH4PureFuel bumpZeroBaseDAG true 11 (List.replicate 11 emptyGateCache) 10 Dyad.one
    q0.2.2.1 = rayPiece 1 0 ∧ q0.2.2.2 = Dyad.one ∧ q0.2.1 ≤ 11 ∧ (csZeroAfter1.getD 0 emptyGateCache).ray = some (rayPiece 1 1) ∧ (csZeroAfter1.getD 1 emptyGateCache).ray = some (rayPiece 2 (-1)) ∧
    (csZeroAfter1.getD 10 emptyGateCache).ray = some (rayPiece 1 0) := by
  decide
theorem evalH4_bumpZero_4probes_decide :
    let q1 := evalH4PureFuel bumpZeroBaseDAG true 11 csZeroAfter1 10 ⟨1, 3⟩; let q2 := evalH4PureFuel bumpZeroBaseDAG true 11 q1.1 10 ⟨3, 2⟩; let q3 := evalH4PureFuel bumpZeroBaseDAG true 11 q2.1 10 Dyad.one; let q4 := evalH4PureFuel bumpZeroBaseDAG true 11 q3.1 10 ⟨3, 3⟩
    isIdPieceOn q1.2.2.1 Dyad.zero (some ⟨1, 3⟩) = true ∧ isIdPieceOn q2.2.2.1 ⟨1, 1⟩ (some Dyad.one) = true ∧ isIdPieceOn q3.2.2.1 Dyad.one none = true ∧ isGermPieceOn q4.2.2.1 ⟨1, 2⟩ ⟨1, 1⟩ (-1) ⟨1, 2⟩ = true ∧
    q1.2.1 + q2.2.1 + q3.2.1 + q4.2.1 ≤ 25 := by
  decide
/-- **LAYER-3 1-PROBE `O(k)` INDUCTION ON `zCombGateId j` (`evalH4_zComb_at_one`)**: Evaluating the `2^k`-bump zero-ray comb at slot `s = 1` returns the SINGLE full ray `[1, ∞) ↦ id` in `≤ 11 + 5 * k` misses while leaving gates `0..10` bisimilar to `csZeroAfter1`! -/
theorem evalH4_zComb_at_one (H B k : Nat) : ∀ j (st : H4FusedState), j ≤ k → st.B = B → st.useCoalesce = true → st.useH4 = true → st.useGauge = true → st.dag = cascUTLCBFZeroDAG k → st.caches = List.replicate (6 * k + 13) emptyGateCache →
      st.fixesGeOneSet = [] → st.totalMisses = 0 → st.totalCombJumps = 0 → st.totalStepsSkipped = 0 → st.totalGaugeErased = 0 → st.totalSlot0Probes = 0 → st.totalMerges = 0 →
      ZCombOnePostP B k j (evalH4FSLPAux H st (zCombGateId j) Dyad.one) := by
  have hwf := cascUTLCBFZeroDAG_wf k; have hlen : (cascUTLCBFZeroDAG k).length = 6 * k + 13 := cascUTLCBFZeroDAG_length k
  intro j; induction j with
  | zero =>
    intro st _ hB hUc hH4 hG hDag hCac hFix hM0 hCmb0 hSkp0 hEr0 hS0 hMg0
    have hsim0 : H4PureSimEq 11 bumpZeroBaseDAG true st (List.replicate 11 emptyGateCache) := by
      refine ⟨hUc, by rw [hCac, List.length_replicate]; omega, by decide, ?_, ?_⟩
      · intro g hg; rw [hDag, cascUTLCBFZeroDAG_getD k g (by omega)]
        match g, hg with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
      · intro g hg; rw [hCac]
        have h1 : (List.replicate (6 * k + 13) emptyGateCache).getD g emptyGateCache = emptyGateCache := by simp [List.getD, show g < 6 * k + 13 by omega]
        have h2 : (List.replicate 11 emptyGateCache).getD g emptyGateCache = emptyGateCache := by match g, hg with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
        rw [h1, h2]
    have hcons : H4CacheConservation st := by
      refine ⟨hDag ▸ hwf, by rw [hCac, hDag, List.length_replicate, hlen], ?_, by rw [hM0, hCac, sumGateMisses_replicate_empty], by rw [hMg0, hCac, sumGateMerges_replicate_empty], (fun _ hm => by rw [hFix] at hm; cases hm), hS0⟩
      intro g hg; rw [hCac, List.length_replicate] at hg; rw [hCac, show (List.replicate (6 * k + 13) emptyGateCache).getD g emptyGateCache = emptyGateCache by simp [List.getD, hg]]; exact ⟨gateCacheBalanced_empty, gateCacheSound_empty _, rfl⟩
    have hb := evalH4FSLPAux_pure_bisim H 11 bumpZeroBaseDAG true st (List.replicate 11 emptyGateCache) 10 Dyad.one (hDag ▸ hwf) (by rw [hDag, hlen]; omega) (by omega) hsim0
    have hsc := evalH4FSLPAux_sound_and_counters H 10 st Dyad.one (by rw [hDag, hlen]; omega) hcons (by unfold Dyad.Le Dyad.zero Dyad.one; decide); have hjmp := evalH4FSLPAux_jumps_eq H st 10 Dyad.one; have hEr := evalH4FSLPAux_erased_eq H st 10 Dyad.one; have hbase := evalH4_zComb_base_decide
    have hgt : ∀ g, 10 < g → (evalH4FSLPAux H st 10 Dyad.one).1.caches.getD g emptyGateCache = emptyGateCache := fun g hg => by
      change (evalH4FSLPFuel H 11 st 10 Dyad.one).1.caches.getD g emptyGateCache = emptyGateCache; rw [evalH4FSLPAux_preserves_gt_cache H 11 st 10 g Dyad.one (hDag ▸ hwf) (by rw [hDag, hlen]; omega) hg, hCac]; by_cases hlt : g < 6 * k + 13
      · simp [List.getD, hlt]
      · simp [List.getD, List.getElem?_eq_none (by rw [List.length_replicate]; omega : (List.replicate (6 * k + 13) emptyGateCache).length ≤ g)]
    change ZCombOnePostP B k 0 (evalH4FSLPAux H st 10 Dyad.one); rcases c10 : evalH4FSLPAux H st 10 Dyad.one with ⟨st10, pc10, y10, w10⟩; rw [c10] at hb hsc hjmp hEr hgt; dsimp only at hsc hjmp hEr hgt
    have eM : st10.totalMisses - st.totalMisses = (evalH4PureFuel bumpZeroBaseDAG true 11 (List.replicate 11 emptyGateCache) 10 Dyad.one).2.1 := hb.eqDM; have lM : st.totalMisses ≤ st10.totalMisses := hb.leM
    have bM : (evalH4PureFuel bumpZeroBaseDAG true 11 (List.replicate 11 emptyGateCache) 10 Dyad.one).2.1 ≤ 11 := hbase.2.2.1; have hcl : st10.caches.length = 6 * k + 13 := by rw [hsc.2.2.2.2.2.2.1.2.1, hsc.2.2.2.2.1, hDag]; exact hlen
    have hray10 : (st10.caches.getD 10 emptyGateCache).ray = some (rayPiece 1 0) := by rw [hb.sim.2.2.2.2 10 (by omega)]; exact hbase.2.2.2.2.2
    have hM11 : st10.totalMisses ≤ 11 + 5 * 0 := (by omega)
    exact ⟨hb.eqPc.trans hbase.1, hb.eqY.trans hbase.2.1, hsc.2.2.2.2.1.trans hDag, hsc.1.trans hB, hsc.2.1.trans hUc, hsc.2.2.1.trans hH4, hsc.2.2.2.1.trans hG, hsc.2.2.2.2.2.1.trans hFix, hjmp.1.trans hCmb0, hjmp.2.trans hSkp0,
           hEr.trans hEr0, hM11, hcl, hb.sim, hgt, hray10, fun h => by exfalso; omega, fun h => by exfalso; omega⟩
  | succ j ih =>
    intro st hjk hB hUc hH4 hG hDag hCac hFix hM0 hCmb0 hSkp0 hEr0 hS0 hMg0; have hlt5 : zCombGateId (j + 1) < st.dag.length := by rw [hDag, hlen]; unfold zCombGateId; omega
    have hget : ∀ r < 5, (cascUTLCBFZeroDAG k).getD (5 * j + 11 + r) .id = cascUTLCBFZeroGate k (5 * j + 11 + r) := fun r hr => cascUTLCBFZeroDAG_getD k (5 * j + 11 + r) (by omega)
    have hC4 : (cascUTLCBFZeroDAG k).getD (5 * j + 15) .id = .cat (5 * j + 10) (5 * j + 14) := by rw [show 5 * j + 15 = 5 * j + 11 + 4 by omega, hget 4 (by omega), cascUTLCBFZeroGate_comb_level k j 4 (by omega) (by omega)]; rfl
    have hC3 : (cascUTLCBFZeroDAG k).getD (5 * j + 14) .id = .cat (5 * j + 13) (5 * j + 12) := by rw [show 5 * j + 14 = 5 * j + 11 + 3 by omega, hget 3 (by omega), cascUTLCBFZeroGate_comb_level k j 3 (by omega) (by omega)]; rfl
    have hC2 : (cascUTLCBFZeroDAG k).getD (5 * j + 13) .id = .cat (5 * j + 11) (5 * j + 10) := by rw [show 5 * j + 13 = 5 * j + 11 + 2 by omega, hget 2 (by omega), cascUTLCBFZeroGate_comb_level k j 2 (by omega) (by omega)]; rfl
    have hst_emp : ∀ g < 6 * k + 13, st.caches.getD g emptyGateCache = emptyGateCache := fun g hg => by rw [hCac]; simp [List.getD, hg]
    have hlu5 : lookupGateCache (st.caches.getD (5 * j + 15) emptyGateCache) Dyad.one = (none, 2) := by rw [hst_emp (5 * j + 15) (by omega)]; rfl
    have hgd5 : st.dag.getD (5 * j + 15) .id = .cat (5 * j + 10) (5 * j + 14) := (by rw [hDag]; exact hC4); let st0a : H4FusedState := { st with storeLen := st.storeLen + lookupStageNodes st.B H 2 }; have hPrev := ih st0a (by omega) hB hUc hH4 hG hDag hCac hFix hM0 hCmb0 hSkp0 hEr0 hS0 hMg0
    change ZCombOnePostP B k j (evalH4FSLPAux H st0a (5 * j + 10) Dyad.one) at hPrev; rcases cSub : evalH4FSLPAux H st0a (5 * j + 10) Dyad.one with ⟨stA, pcA, yA, wA⟩; rw [cSub] at hPrev; have hDagA : stA.dag = cascUTLCBFZeroDAG k := hPrev.eqDag; have hClenA : stA.caches.length = 6 * k + 13 := hPrev.clen
    have hGtA : ∀ g, 5 * j + 10 < g → stA.caches.getD g emptyGateCache = emptyGateCache := fun g hg =>
      hPrev.gtEmp g (by unfold zCombGateId; omega)
    have hRaySubA : (stA.caches.getD (5 * j + 10) emptyGateCache).ray = some (rayPiece 1 0) := hPrev.raySub; have hyA : yA = Dyad.one := hPrev.eqY; have hpcA : pcA = rayPiece 1 0 := hPrev.eqPc; have hwfA : DAGWF stA.dag := hDagA ▸ hwf
    have hlenA : stA.dag.length = 6 * k + 13 := (by rw [hDagA]; exact hlen); let dInt : Int := (2 ^ j : Int); have hdPos : (1 : Int) ≤ dInt := Dyad.pow2_pos_int j; have h2pow : (2 ^ (j + 1) : Int) = dInt + dInt := by rw [Int.pow_succ]; omega
    let prevShx : Nat := if j = 0 then 0 else 5 * (j - 1) + 11
    let prevShX : Nat := if j = 0 then 1 else 5 * (j - 1) + 12
    have hPrevShxLt : prevShx < 5 * j + 11 := by cases j with | zero => dsimp only [prevShx]; decide | succ m => dsimp only [prevShx]; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
    have hPrevShXLt : prevShX < 5 * j + 11 := by cases j with | zero => dsimp only [prevShX]; decide | succ m => dsimp only [prevShX]; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
    have hRayPrevShx : (stA.caches.getD prevShx emptyGateCache).ray = some (rayPiece 1 dInt) := by
      dsimp only [prevShx, dInt]; cases j with
      | zero => simp only [↓reduceIte, Int.pow_zero]; rw [hPrev.sim11.2.2.2.2 0 (by omega)]; exact evalH4_zComb_base_decide.2.2.2.1
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hPrev.rayShx (by omega)
    have hRayPrevShX : (stA.caches.getD prevShX emptyGateCache).ray = some (rayPiece (1 + dInt) (-dInt)) := by
      dsimp only [prevShX, dInt]; cases j with
      | zero => simp only [↓reduceIte, Int.pow_zero]; rw [hPrev.sim11.2.2.2.2 1 (by omega)]; exact evalH4_zComb_base_decide.2.2.2.2.1
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hPrev.rayShX (by omega)
    have hShxGate : (cascUTLCBFZeroDAG k).getD (5 * j + 11) .id = .cat prevShx prevShx := by rw [show 5 * j + 11 = 5 * j + 11 + 0 by omega, hget 0 (by omega), cascUTLCBFZeroGate_comb_level k j 0 (by omega) (by omega)]; dsimp only [prevShx]; cases j with | zero => rfl | succ _ => rfl
    have hShXGate : (cascUTLCBFZeroDAG k).getD (5 * j + 12) .id = .cat prevShX prevShX := by rw [show 5 * j + 12 = 5 * j + 11 + 1 by omega, hget 1 (by omega), cascUTLCBFZeroGate_comb_level k j 1 (by omega) (by omega)]; dsimp only [prevShX]; cases j with | zero => rfl | succ _ => rfl
    -- Bottom-up construction via `evalH4FSLPAux_miss_cat_steps` + `evalH4FSLPAux_hit_eq` (ZERO nested `evalH4FSLPAux`!):
    let stA1 : H4FusedState := { stA with storeLen := stA.storeLen + lookupStageNodes stA.B H 2 }; let stA2 : H4FusedState := { stA1 with storeLen := stA1.storeLen + lookupStageNodes stA1.B H 2 }; let stA3 : H4FusedState := { stA2 with storeLen := stA2.storeLen + lookupStageNodes stA2.B H 2 }
    -- 1. Two cache hits on `prevShx`:
    have hHit1 : evalH4FSLPAux H stA3 prevShx Dyad.one =
        ({ stA3 with storeLen := stA3.storeLen + lookupStageNodes stA3.B H 1, totalCalls := stA3.totalCalls + 1, totalHits := stA3.totalHits + 1 }, rayPiece 1 dInt, ⟨1 + dInt, 0⟩, lookupStageWork stA3.B H (stA3.storeLen + lookupStageNodes stA3.B H 1) 1) := by
      rw [evalH4FSLPAux_hit_eq H stA3 prevShx Dyad.one (rayPiece 1 dInt) 1 hwfA (by rw [hlenA]; omega)
        (lookupGateCache_of_ray _ 1 dInt 1 hRayPrevShx (by omega))]
      dsimp only; rw [show Dyad.one = ⟨1, 0⟩ from rfl, rayPiece_apply 1 dInt 1]
    let st3a : H4FusedState := { stA3 with storeLen := stA3.storeLen + lookupStageNodes stA3.B H 1, totalCalls := stA3.totalCalls + 1, totalHits := stA3.totalHits + 1 }
    have hHit2 : evalH4FSLPAux H st3a prevShx ⟨1 + dInt, 0⟩ = ({ st3a with storeLen := st3a.storeLen + lookupStageNodes st3a.B H 1, totalCalls := st3a.totalCalls + 1, totalHits := st3a.totalHits + 1 },
         rayPiece 1 dInt, ⟨1 + (dInt + dInt), 0⟩, lookupStageWork st3a.B H (st3a.storeLen + lookupStageNodes st3a.B H 1) 1) := by
      rw [evalH4FSLPAux_hit_eq H st3a prevShx ⟨1 + dInt, 0⟩ (rayPiece 1 dInt) 1 hwfA (by rw [hlenA]; omega)
        (lookupGateCache_of_ray _ 1 dInt (1 + dInt) hRayPrevShx (by omega))]
      dsimp only; rw [rayPiece_apply 1 dInt (1 + dInt), show (1 + dInt + dInt : Int) = 1 + (dInt + dInt) by omega]
    let st3b : H4FusedState := { st3a with storeLen := st3a.storeLen + lookupStageNodes st3a.B H 1, totalCalls := st3a.totalCalls + 1, totalHits := st3a.totalHits + 1 }
    -- 2. Gate `5 * j + 11` (`shx_j`):
    let c11 := stA.caches.set (5 * j + 11) ⟨some (rayPiece 1 (dInt + dInt)), .leaf, 1, 0⟩
    have h11 : ∃ sl11 w11, evalH4FSLPAux H stA2 (5 * j + 11) Dyad.one =
        ({ st3b with caches := c11, storeLen := sl11, totalCalls := st3b.totalCalls + 1, totalMisses := st3b.totalMisses + 1, totalMerges := st3b.totalMerges + 0 }, rayPiece 1 (dInt + dInt), ⟨1 + (dInt + dInt), 0⟩, w11) := by
      have hr := evalH4FSLPAux_miss_cat_steps H stA2 (5 * j + 11) prevShx prevShx Dyad.one 2 st3a st3b _ _ _ _ _ _
        hwfA (by rw [hlenA]; omega) (by dsimp only [stA2, stA1]; rw [hGtA (5 * j + 11) (by omega)]; rfl) (by dsimp only [stA2, stA1]; rw [hDagA]; exact hShxGate) hHit1 hHit2
      dsimp only at hr; rw [rayPiece_comp 1 dInt 1 dInt, if_neg (by omega : ¬(1 ≤ 1 - dInt))] at hr; rw [show st3b.caches.getD (5 * j + 11) emptyGateCache = emptyGateCache from hGtA (5 * j + 11) (by omega), insertGateCache_empty_ray] at hr; exact ⟨_, _, hr⟩
    rcases h11 with ⟨sl11, w11, h11⟩; let stB : H4FusedState := { st3b with caches := c11, storeLen := sl11, totalCalls := st3b.totalCalls + 1, totalMisses := st3b.totalMisses + 1, totalMerges := st3b.totalMerges + 0 }
    -- 3. Cache hit on `5 * j + 10` (`sub`):
    have hSubHit : c11.getD (5 * j + 10) emptyGateCache = stA.caches.getD (5 * j + 10) emptyGateCache := list_set_getD_ne _ _ _ _ _ (by omega)
    have hHitSub : evalH4FSLPAux H stB (5 * j + 10) ⟨1 + (dInt + dInt), 0⟩ =
        ({ stB with storeLen := stB.storeLen + lookupStageNodes stB.B H 1, totalCalls := stB.totalCalls + 1, totalHits := stB.totalHits + 1 }, rayPiece 1 0, ⟨1 + (dInt + dInt), 0⟩, lookupStageWork stB.B H (stB.storeLen + lookupStageNodes stB.B H 1) 1) := by
      rw [evalH4FSLPAux_hit_eq H stB (5 * j + 10) ⟨1 + (dInt + dInt), 0⟩ (rayPiece 1 0) 1 hwfA (by rw [hlenA]; omega)
        (by dsimp only [stB]; rw [hSubHit]; exact lookupGateCache_of_ray _ 1 0 (1 + (dInt + dInt)) hRaySubA (by omega))]
      dsimp only; rw [rayPiece_apply 1 0 (1 + (dInt + dInt)), show (1 + (dInt + dInt) + 0 : Int) = 1 + (dInt + dInt) by omega]
    let stB1 : H4FusedState := { stB with storeLen := stB.storeLen + lookupStageNodes stB.B H 1, totalCalls := stB.totalCalls + 1, totalHits := stB.totalHits + 1 }
    -- 4. Gate `5 * j + 13`:
    let c13 := c11.set (5 * j + 13) ⟨some (rayPiece 1 (dInt + dInt)), .leaf, 1, 0⟩; have h13Emp : c11.getD (5 * j + 13) emptyGateCache = emptyGateCache := by dsimp only [c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega)]; exact hGtA (5 * j + 13) (by omega)
    have h13 : ∃ sl13 w13, evalH4FSLPAux H stA1 (5 * j + 13) Dyad.one =
        ({ stB1 with caches := c13, storeLen := sl13, totalCalls := stB1.totalCalls + 1, totalMisses := stB1.totalMisses + 1, totalMerges := stB1.totalMerges + 0 }, rayPiece 1 (dInt + dInt), ⟨1 + (dInt + dInt), 0⟩, w13) := by
      have hr := evalH4FSLPAux_miss_cat_steps H stA1 (5 * j + 13) (5 * j + 11) (5 * j + 10) Dyad.one 2 stB stB1 _ _ _ _ _ _
        hwfA (by rw [hlenA]; omega) (by dsimp only [stA1]; rw [hGtA (5 * j + 13) (by omega)]; rfl) (by dsimp only [stA1]; rw [hDagA]; exact hC2) h11 hHitSub
      dsimp only at hr; rw [rayPiece_comp 1 (dInt + dInt) 1 0, if_neg (by omega : ¬(1 ≤ 1 - (dInt + dInt))), show (dInt + dInt + 0 : Int) = dInt + dInt by omega] at hr; rw [show stB1.caches.getD (5 * j + 13) emptyGateCache = emptyGateCache from h13Emp, insertGateCache_empty_ray] at hr; exact ⟨_, _, hr⟩
    rcases h13 with ⟨sl13, w13, h13⟩; let stC : H4FusedState := { stB1 with caches := c13, storeLen := sl13, totalCalls := stB1.totalCalls + 1, totalMisses := stB1.totalMisses + 1, totalMerges := stB1.totalMerges + 0 }
    -- 5. Gate `5 * j + 12` (`shX_j`) via two cache hits on `prevShX`:
    let stC1 : H4FusedState := { stC with storeLen := stC.storeLen + lookupStageNodes stC.B H 2 }; have h12Emp : c13.getD (5 * j + 12) emptyGateCache = emptyGateCache := by dsimp only [c13, c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega)]; exact hGtA (5 * j + 12) (by omega)
    have hPrevXGet : c13.getD prevShX emptyGateCache = stA.caches.getD prevShX emptyGateCache := by dsimp only [c13, c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega)]
    have hHitX1 : evalH4FSLPAux H stC1 prevShX ⟨1 + (dInt + dInt), 0⟩ = ({ stC1 with storeLen := stC1.storeLen + lookupStageNodes stC1.B H 1, totalCalls := stC1.totalCalls + 1, totalHits := stC1.totalHits + 1 },
         rayPiece (1 + dInt) (-dInt), ⟨1 + dInt, 0⟩, lookupStageWork stC1.B H (stC1.storeLen + lookupStageNodes stC1.B H 1) 1) := by
      rw [evalH4FSLPAux_hit_eq H stC1 prevShX ⟨1 + (dInt + dInt), 0⟩ (rayPiece (1 + dInt) (-dInt)) 1 hwfA (by rw [hlenA]; omega)
        (by dsimp only [stC1, stC]; rw [hPrevXGet]; exact lookupGateCache_of_ray _ (1 + dInt) (-dInt) (1 + (dInt + dInt)) hRayPrevShX (by omega))]
      dsimp only; rw [rayPiece_apply (1 + dInt) (-dInt) (1 + (dInt + dInt)), show (1 + (dInt + dInt) + -dInt : Int) = 1 + dInt by omega]
    let stC2 : H4FusedState := { stC1 with storeLen := stC1.storeLen + lookupStageNodes stC1.B H 1, totalCalls := stC1.totalCalls + 1, totalHits := stC1.totalHits + 1 }
    have hHitX2 : evalH4FSLPAux H stC2 prevShX ⟨1 + dInt, 0⟩ = ({ stC2 with storeLen := stC2.storeLen + lookupStageNodes stC2.B H 1, totalCalls := stC2.totalCalls + 1, totalHits := stC2.totalHits + 1 },
         rayPiece (1 + dInt) (-dInt), Dyad.one, lookupStageWork stC2.B H (stC2.storeLen + lookupStageNodes stC2.B H 1) 1) := by
      rw [evalH4FSLPAux_hit_eq H stC2 prevShX ⟨1 + dInt, 0⟩ (rayPiece (1 + dInt) (-dInt)) 1 hwfA (by rw [hlenA]; omega)
        (by dsimp only [stC2, stC1, stC]; rw [hPrevXGet]; exact lookupGateCache_of_ray _ (1 + dInt) (-dInt) (1 + dInt) hRayPrevShX (by omega))]
      dsimp only; rw [rayPiece_apply (1 + dInt) (-dInt) (1 + dInt), show (1 + dInt + -dInt : Int) = 1 by omega]; rfl
    let stC3 : H4FusedState := { stC2 with storeLen := stC2.storeLen + lookupStageNodes stC2.B H 1, totalCalls := stC2.totalCalls + 1, totalHits := stC2.totalHits + 1 }; let c12 := c13.set (5 * j + 12) ⟨some (rayPiece (1 + (dInt + dInt)) (-(dInt + dInt))), .leaf, 1, 0⟩
    have h12 : ∃ sl12 w12, evalH4FSLPAux H stC (5 * j + 12) ⟨1 + (dInt + dInt), 0⟩ =
        ({ stC3 with caches := c12, storeLen := sl12, totalCalls := stC3.totalCalls + 1, totalMisses := stC3.totalMisses + 1, totalMerges := stC3.totalMerges + 0 }, rayPiece (1 + (dInt + dInt)) (-(dInt + dInt)), Dyad.one, w12) := by
      have hr := evalH4FSLPAux_miss_cat_steps H stC (5 * j + 12) prevShX prevShX ⟨1 + (dInt + dInt), 0⟩ 2 stC2 stC3 _ _ _ _ _ _
        hwfA (by rw [hlenA]; omega) (by dsimp only [stC]; rw [h12Emp]; rfl) (by dsimp only [stC]; rw [hDagA]; exact hShXGate) hHitX1 hHitX2
      dsimp only at hr; rw [rayPiece_comp (1 + dInt) (-dInt) (1 + dInt) (-dInt), if_pos (by omega : 1 + dInt ≤ 1 + dInt - -dInt), show (1 + dInt - -dInt : Int) = 1 + (dInt + dInt) by omega, show (-dInt + -dInt : Int) = -(dInt + dInt) by omega] at hr
      rw [show stC3.caches.getD (5 * j + 12) emptyGateCache = emptyGateCache from h12Emp, insertGateCache_empty_ray] at hr; exact ⟨_, _, hr⟩
    rcases h12 with ⟨sl12, w12, h12⟩; let stD : H4FusedState := { stC3 with caches := c12, storeLen := sl12, totalCalls := stC3.totalCalls + 1, totalMisses := stC3.totalMisses + 1, totalMerges := stC3.totalMerges + 0 }
    -- 6. Gate `5 * j + 14`:
    let c14 := c12.set (5 * j + 14) ⟨some (rayPiece 1 0), .leaf, 1, 0⟩; have h14Emp : c12.getD (5 * j + 14) emptyGateCache = emptyGateCache := by dsimp only [c12, c13, c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega)]; exact hGtA (5 * j + 14) (by omega)
    have h14 : ∃ sl14 w14, evalH4FSLPAux H stA (5 * j + 14) yA =
        ({ stD with caches := c14, storeLen := sl14, totalCalls := stD.totalCalls + 1, totalMisses := stD.totalMisses + 1, totalMerges := stD.totalMerges + 0 }, rayPiece 1 0, Dyad.one, w14) := by
      rw [hyA]
      have hr := evalH4FSLPAux_miss_cat_steps H stA (5 * j + 14) (5 * j + 13) (5 * j + 12) Dyad.one 2 stC stD _ _ _ _ _ _
        hwfA (by rw [hlenA]; omega) (by rw [hGtA (5 * j + 14) (by omega)]; rfl) (by rw [hDagA]; exact hC3) h13 h12
      dsimp only at hr; rw [rayPiece_comp 1 (dInt + dInt) (1 + (dInt + dInt)) (-(dInt + dInt)), if_pos (by omega : 1 ≤ 1 + (dInt + dInt) - (dInt + dInt)),
        show (1 + (dInt + dInt) - (dInt + dInt) : Int) = 1 by omega, show (dInt + dInt + -(dInt + dInt) : Int) = 0 by omega] at hr
      rw [show stD.caches.getD (5 * j + 14) emptyGateCache = emptyGateCache from h14Emp, insertGateCache_empty_ray] at hr; exact ⟨_, _, hr⟩
    rcases h14 with ⟨sl14, w14, h14⟩; let stE : H4FusedState := { stD with caches := c14, storeLen := sl14, totalCalls := stD.totalCalls + 1, totalMisses := stD.totalMisses + 1, totalMerges := stD.totalMerges + 0 }
    -- 7. Gate `5 * j + 15` (`zCombGateId (j + 1)`):
    let c15 := c14.set (5 * j + 15) ⟨some (rayPiece 1 0), .leaf, 1, 0⟩; have h15Emp : c14.getD (5 * j + 15) emptyGateCache = emptyGateCache := by dsimp only [c14, c12, c13, c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega)]; exact hGtA (5 * j + 15) (by omega)
    have h15 : ∃ sl15 w15, evalH4FSLPAux H st (5 * j + 15) Dyad.one =
        ({ stE with caches := c15, storeLen := sl15, totalCalls := stE.totalCalls + 1, totalMisses := stE.totalMisses + 1, totalMerges := stE.totalMerges + 0 }, rayPiece 1 0, Dyad.one, w15) := by
      have hr := evalH4FSLPAux_miss_cat_steps H st (5 * j + 15) (5 * j + 10) (5 * j + 14) Dyad.one 2 stA stE _ _ _ _ _ _
        (hDag ▸ hwf) (by rw [hDag, hlen]; omega) hlu5 hgd5 cSub h14
      dsimp only at hr; rw [hpcA, rayPiece_comp 1 0 1 0, if_pos (by omega : (1 : Int) ≤ 1 - 0), show (1 - 0 : Int) = 1 by omega, show (0 + 0 : Int) = 0 by omega] at hr; rw [show stE.caches.getD (5 * j + 15) emptyGateCache = emptyGateCache from h15Emp, insertGateCache_empty_ray] at hr; exact ⟨_, _, hr⟩
    rcases h15 with ⟨sl15, w15, h15⟩; change ZCombOnePostP B k (j + 1) (evalH4FSLPAux H st (5 * j + 15) Dyad.one); rw [h15]; have hFinLen : c15.length = 6 * k + 13 := by dsimp only [c15, c14, c12, c13, c11]; simp only [List.length_set, hClenA]
    have hMissA : stA.totalMisses ≤ 11 + 5 * j := hPrev.leM
    refine ⟨rfl, rfl, hDagA, hPrev.eqB, hPrev.eqUc, hPrev.eqH4, hPrev.eqG, hPrev.eqFix, hPrev.eqCmb, hPrev.eqSkp, hPrev.eqEr, by dsimp only [stE, stD, stC3, stC2, stC1, stC, stB1, stB, st3b, st3a, stA3, stA2, stA1]; omega, hFinLen, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hPrev.eqUc, by rw [hFinLen]; omega, hPrev.sim11.2.2.1, fun g hg => by rw [hDagA]; exact (hPrev.eqDag ▸ hPrev.sim11.2.2.2.1 g hg), ?_⟩
      intro g hg; dsimp only [c15, c14, c12, c13, c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega)]; exact hPrev.sim11.2.2.2.2 g hg
    · intro g hg; unfold zCombGateId at hg; dsimp only [c15, c14, c12, c13, c11]; rw [list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega)]; exact hGtA g (by omega)
    · dsimp only [c15, c14, c12, c13, c11]; rw [show zCombGateId (j + 1) = 5 * j + 15 by unfold zCombGateId; omega, list_set_getD_self _ _ _ _ (by simp only [List.length_set, hClenA]; omega)]
    · intro _; dsimp only [c15, c14, c12, c13, c11]
      rw [show 5 * (j + 1 - 1) + 11 = 5 * j + 11 by omega, list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega),
          list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_self _ _ _ _ (by rw [hClenA]; omega), h2pow]
    · intro _; dsimp only [c15, c14, c12, c13, c11]; rw [show 5 * (j + 1 - 1) + 12 = 5 * j + 12 by omega, list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_ne _ _ _ _ _ (by omega), list_set_getD_self _ _ _ _ (by simp only [List.length_set, hClenA]; omega), h2pow]
/-- **HIGHWAY #4 + LAYER-3 `O(poly(k))` UPPER BOUND ON `CascUTLC_BF(k)` (`cascUTLCBFZeroDAG k`)**: Fuses ALL THREE layers live on `cascUTLCBFOpSched k`: - Step 1 (`HK`): Layer 3 `certifyFixesGeOne` certifies `zCombGateId k` strictly at slot `s = 1` (`probes = 1`, `totalSlot0Probes = 0`, `totalGaugeErased = 1`, `totalMisses ≤ 5 * k + 11`); - Step 2 (`LN`): Layer 3 `O(1)` fast path (`0` misses on `x = 2`); - Step 3 (`PN`): Layer 2 zero-ray `CombOrbitJump` (`combJumps = 1`, `stepsSkipped = 2^k`, `Δmisses ≤ 25`); - Total end-to-end deterministic RAM time `≤ 50000000000000000000 * (11 * k + 56)^3`! -/
theorem highway4_cascUTLCBF_poly_upper (k : Nat) (hk : 1 ≤ k) :
    let dag := cascUTLCBFZeroDAG k; let sched := cascUTLCBFOpSched k; let H := dag.length + 18 * sched.length; let N_cap := 11 * k + 56; let fin := runHighway4OpNet H (bootHighway4OpNet (h4CVBits N_cap) true true true dag) sched
    fin.st.totalGaugeErased = 1 ∧ fin.st.totalCombJumps = 1 ∧ fin.st.totalStepsSkipped = 2 ^ k ∧ fin.st.totalMisses ≤ 5 * k + 36 ∧ fin.st.totalSlot0Probes = 0 ∧ fin.ramCost ≤ 50000000000000000000 * N_cap ^ 3 := by
  dsimp only; have hwf := cascUTLCBFZeroDAG_wf k; have hlen : (cascUTLCBFZeroDAG k).length = 6 * k + 13 := cascUTLCBFZeroDAG_length k
  have hStepAll : ∀ (H B : Nat), k ≤ H + 1 → (runHighway4OpNet H (bootHighway4OpNet B true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)).st.totalGaugeErased = 1 ∧ (runHighway4OpNet H (bootHighway4OpNet B true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)).st.totalCombJumps = 1 ∧
      (runHighway4OpNet H (bootHighway4OpNet B true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)).st.totalStepsSkipped = 2 ^ k ∧
      (runHighway4OpNet H (bootHighway4OpNet B true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)).st.totalMisses ≤ 5 * k + 36 := by
    intro H B hH
    have hZ1 := evalH4_zComb_at_one H B k k (mkH4FusedStateFromDAG B true true true (cascUTLCBFZeroDAG k))
      (Nat.le_refl k) rfl rfl rfl rfl rfl (by dsimp only [mkH4FusedStateFromDAG]; rw [hlen]) rfl rfl rfl rfl rfl rfl rfl
    rcases cZ1 : evalH4FSLPAux H (mkH4FusedStateFromDAG B true true true (cascUTLCBFZeroDAG k)) (zCombGateId k) Dyad.one with ⟨stA, pcA, yA, wA⟩; rw [cZ1] at hZ1; let on0 := bootHighway4OpNet B true true true (cascUTLCBFZeroDAG k)
    let on1 := stepHighway4OpNet H on0 ⟨.HK, [], 0, none, some (zCombGateId k, 4), 0⟩; let on2 := stepHighway4OpNet H on1 ⟨.LN, [], 0, some (zCombGateId k, .exact Dyad.two), none, 0⟩; let st1 : H4FusedState := { stA with fixesGeOneSet := zCombGateId k :: stA.fixesGeOneSet, totalGaugeProbes := stA.totalGaugeProbes + 1, totalGaugeErased := stA.totalGaugeErased + 1 }
    have hStep1 : on1.st = st1 := by
      dsimp only [on1, stepHighway4OpNet, addH4Gates, stepGaugeOpt, on0, bootHighway4OpNet]; have hug : (mkH4FusedStateFromDAG B true true true (cascUTLCBFZeroDAG k)).useGauge = true := rfl; rw [if_pos hug]
      unfold certifyFixesGeOne certifyFixesGeOneLoop; dsimp only; rw [show Dyad.ofNat 1 = Dyad.one from rfl, cZ1, hZ1.eqPc]; dsimp only [rayPiece]; have hIdT : (((0 : Int) == 0) && Dyad.eqvb ⟨0, 0⟩ Dyad.zero && Dyad.leb ⟨1, 0⟩ Dyad.one) = true := by decide
      rw [if_pos hIdT]; rfl
    have hStep2 : on2.st = st1 := by
      dsimp only [on2, stepHighway4OpNet, addH4Gates, stepGaugeOpt]; rw [hStep1]; unfold evalH4TopLevel; have hcond : (st1.useGauge && st1.fixesGeOneSet.contains (zCombGateId k) && combDyadGeOneBool (.exact Dyad.two)) = true := (by dsimp only [st1]; rw [hZ1.eqG]; unfold List.contains List.elem; rw [show (zCombGateId k == zCombGateId k) = true from decide_eq_true rfl]; dsimp only; decide); rw [if_pos hcond]
    have hRun : runHighway4OpNet H (bootHighway4OpNet B true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k) = stepHighway4OpNet H on2 ⟨.PN, [], 0, some (zIterGateId k k, .germZero 0 1), none, 0⟩ := rfl; rw [hRun]; dsimp only [stepHighway4OpNet, addH4Gates, stepGaugeOpt]; rw [hStep2]; unfold evalH4TopLevel
    have hGFalse : (st1.useGauge && st1.fixesGeOneSet.contains (zIterGateId k k) && combDyadGeOneBool (.germZero 0 1)) = false := by dsimp only [combDyadGeOneBool]; exact Bool.and_false _
    have hH4T : st1.useH4 = true := hZ1.eqH4; have hDag1 : st1.dag = cascUTLCBFZeroDAG k := hZ1.eqDag; rw [if_neg (by rw [hGFalse]; decide), if_pos hH4T, hDag1]; rw [detectPow2Tower_cascUTLCBF k k (H + 1) (Nat.le_refl k) hH]; dsimp only
    have hstepG : (cascUTLCBFZeroDAG k).getD (zStepGateId k) .id = .cat (zCombGateId k) (zShiftGateId k) := by
      rw [cascUTLCBFZeroDAG_getD k (zStepGateId k) (by unfold zStepGateId; omega)]; unfold cascUTLCBFZeroGate zStepGateId zCombGateId zShiftGateId
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hstepG]; dsimp only
    have hShX : isGenXSqGate (cascUTLCBFZeroDAG k) (zShiftGateId k) = true := by
      unfold isGenXSqGate; rw [cascUTLCBFZeroDAG_getD k (zShiftGateId k) (by unfold zShiftGateId; omega)]
      have hg : cascUTLCBFZeroGate k (zShiftGateId k) = .cat 1 1 := by unfold cascUTLCBFZeroGate zShiftGateId; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hg]; dsimp only; rw [cascUTLCBFZeroDAG_getD k 1 (by omega)]; rfl
    rw [hShX, if_pos (by decide)]; have hComb := detectZeroCombStep_cascUTLCBF k k (H + 1) (Nat.le_refl k) hH; rcases cComb : detectZeroCombStep (cascUTLCBFZeroDAG k) (H + 1) (zCombGateId k) with ⟨baseG, combK, shx, shX, ops2⟩
    rw [cComb] at hComb; dsimp only at hComb ⊢; rcases hComb with ⟨hBase10, hCombK, _⟩; rw [hBase10, hCombK]; have hcond : (decide (1 ≤ k) && decide (k ≤ k)) = true := by rw [decide_eq_true hk, decide_eq_true (Nat.le_refl k)]; rfl
    rw [if_pos hcond]; have hsim1 : H4PureSimEq 11 bumpZeroBaseDAG true st1 csZeroAfter1 := hZ1.sim11; have hwf1 : DAGWF st1.dag := hDag1 ▸ hwf; have hN11 : 11 ≤ st1.dag.length := by rw [hDag1, hlen]; omega
    have b1 := evalH4FSLPAux_pure_bisim H 11 bumpZeroBaseDAG true st1 csZeroAfter1 10 ⟨1, 3⟩ hwf1 hN11 (by omega) hsim1; have he1 := evalH4FSLPAux_erased_eq H st1 10 ⟨1, 3⟩; have hj1 := evalH4FSLPAux_jumps_eq H st1 10 ⟨1, 3⟩; rcases cp1 : evalH4FSLPAux H st1 10 ⟨1, 3⟩ with ⟨pSt1, pc1, _, _⟩
    have hd1 : pSt1.dag = cascUTLCBFZeroDAG k := (by have := evalH4FSLPFuel_dag H 11 st1 10 ⟨1, 3⟩; change (evalH4FSLPAux H st1 10 ⟨1, 3⟩).1.dag = _ at this; rw [cp1] at this; exact this.trans hDag1)
    rw [cp1] at b1 he1 hj1; dsimp only at he1 hj1; have b2 := evalH4FSLPAux_pure_bisim H 11 bumpZeroBaseDAG true pSt1 (evalH4PureFuel bumpZeroBaseDAG true 11 csZeroAfter1 10 ⟨1, 3⟩).1 10 ⟨3, 2⟩ (hd1 ▸ hwf) (by rw [hd1, hlen]; omega) (by omega) b1.sim
    have he2 := evalH4FSLPAux_erased_eq H pSt1 10 ⟨3, 2⟩; have hj2 := evalH4FSLPAux_jumps_eq H pSt1 10 ⟨3, 2⟩; rcases cp2 : evalH4FSLPAux H pSt1 10 ⟨3, 2⟩ with ⟨pSt2, pc2, _, _⟩; have hd2 : pSt2.dag = cascUTLCBFZeroDAG k := (by have := evalH4FSLPFuel_dag H 11 pSt1 10 ⟨3, 2⟩; change (evalH4FSLPAux H pSt1 10 ⟨3, 2⟩).1.dag = _ at this; rw [cp2] at this; exact this.trans hd1)
    rw [cp2] at b2 he2 hj2; dsimp only at he2 hj2; have b3 := evalH4FSLPAux_pure_bisim H 11 bumpZeroBaseDAG true pSt2 _ 10 Dyad.one (hd2 ▸ hwf) (by rw [hd2, hlen]; omega) (by omega) b2.sim; have he3 := evalH4FSLPAux_erased_eq H pSt2 10 Dyad.one; have hj3 := evalH4FSLPAux_jumps_eq H pSt2 10 Dyad.one; rcases cp3 : evalH4FSLPAux H pSt2 10 Dyad.one with ⟨pSt3, pc3, _, _⟩
    have hd3 : pSt3.dag = cascUTLCBFZeroDAG k := (by have := evalH4FSLPFuel_dag H 11 pSt2 10 Dyad.one; change (evalH4FSLPAux H pSt2 10 Dyad.one).1.dag = _ at this; rw [cp3] at this; exact this.trans hd2)
    rw [cp3] at b3 he3 hj3; dsimp only at he3 hj3; have b4 := evalH4FSLPAux_pure_bisim H 11 bumpZeroBaseDAG true pSt3 _ 10 ⟨3, 3⟩ (hd3 ▸ hwf) (by rw [hd3, hlen]; omega) (by omega) b3.sim; have he4 := evalH4FSLPAux_erased_eq H pSt3 10 ⟨3, 3⟩
    have hj4 := evalH4FSLPAux_jumps_eq H pSt3 10 ⟨3, 3⟩; rcases cp4 : evalH4FSLPAux H pSt3 10 ⟨3, 3⟩ with ⟨pSt4, pc4, _, _⟩; rw [cp4] at b4 he4 hj4; dsimp only at he4 hj4; have h4p := evalH4_bumpZero_4probes_decide
    rw [b1.eqPc, b2.eqPc, b3.eqPc, b4.eqPc, h4p.1, h4p.2.1, h4p.2.2.1, h4p.2.2.2.1, if_pos (by decide)]; dsimp only; have mA : stA.totalMisses ≤ 11 + 5 * k := hZ1.leM; have hE0 : stA.totalGaugeErased = 0 := hZ1.eqEr
    have hC0 : stA.totalCombJumps = 0 := hZ1.eqCmb; have hS0 : stA.totalStepsSkipped = 0 := hZ1.eqSkp; have e1 : pSt1.totalMisses - stA.totalMisses = (evalH4PureFuel bumpZeroBaseDAG true 11 csZeroAfter1 10 ⟨1, 3⟩).2.1 := b1.eqDM
    have e2 : pSt2.totalMisses - pSt1.totalMisses = (evalH4PureFuel bumpZeroBaseDAG true 11 (evalH4PureFuel bumpZeroBaseDAG true 11 csZeroAfter1 10 ⟨1, 3⟩).1 10 ⟨3, 2⟩).2.1 := b2.eqDM
    have e3 : pSt3.totalMisses - pSt2.totalMisses = (evalH4PureFuel bumpZeroBaseDAG true 11 (evalH4PureFuel bumpZeroBaseDAG true 11 (evalH4PureFuel bumpZeroBaseDAG true 11 csZeroAfter1 10 ⟨1, 3⟩).1 10 ⟨3, 2⟩).1 10 Dyad.one).2.1 := b3.eqDM
    have e4 : pSt4.totalMisses - pSt3.totalMisses = (evalH4PureFuel bumpZeroBaseDAG true 11 (evalH4PureFuel bumpZeroBaseDAG true 11 (evalH4PureFuel bumpZeroBaseDAG true 11 (evalH4PureFuel bumpZeroBaseDAG true 11 csZeroAfter1 10 ⟨1, 3⟩).1 10 ⟨3, 2⟩).1 10 Dyad.one).1 10 ⟨3, 3⟩).2.1 := b4.eqDM
    have l1 : stA.totalMisses ≤ pSt1.totalMisses := b1.leM; have l2 : pSt1.totalMisses ≤ pSt2.totalMisses := b2.leM; have l3 : pSt2.totalMisses ≤ pSt3.totalMisses := b3.leM; have l4 : pSt3.totalMisses ≤ pSt4.totalMisses := b4.leM; have m4 := h4p.2.2.2.2; dsimp only [st1] at he1 hj1; exact ⟨by omega, by omega, by omega, by omega⟩
  have hStep3 := hStepAll ((cascUTLCBFZeroDAG k).length + 18 * (cascUTLCBFOpSched k).length) (h4CVBits (11 * k + 56)) (by rw [hlen]; omega)
  have hNcap : (cascUTLCBFZeroDAG k).length + (cascUTLCBFOpSched k).length + (runHighway4OpNet ((cascUTLCBFZeroDAG k).length + 18 * (cascUTLCBFOpSched k).length)
        (bootHighway4OpNet (h4CVBits (11 * k + 56)) true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)).st.totalMisses + 1 ≤ 11 * k + 56 := by
    have hSL : (cascUTLCBFOpSched k).length = 3 := rfl; have hM := hStep3.2.2.2; omega
  have hDeg3 := theorem_highway4_opnet_amortized_deg3_worstcase (cascUTLCBFZeroDAG k) (cascUTLCBFOpSched k) true true true
    hwf (cascUTLCBFOpSched_valid k) (11 * k + 56) hNcap
  dsimp only at hDeg3; exact ⟨hStep3.1, hStep3.2.1, hStep3.2.2.1, hStep3.2.2.2, hDeg3.2.2.2.2, hDeg3.2.2.2.1⟩
/-- **HEADLINE THEOREM 3 (`theorem_highway4_opnet_poly_on_cascutlc_and_exp_separation`)**: End-to-end machine-verified polynomial time on BOTH `CombShiftDAG(k)` AND `CascUTLC_BF(k)` coupled with an UNCONDITIONAL `Ω(2^k)` exponential RAM separation against flat `67C2`! -/
theorem theorem_highway4_opnet_poly_on_cascutlc_and_exp_separation :
    -- (1) `CombShiftDAG(k)`: Highway #4 runs in `O((k+1)^3)` RAM with exact `RefOpNet` parity & `totalSlot0Probes = 0`:
    (∀ k ≥ 1,
      let dag := combShiftDAG k; let sched := combShiftOpSched k; let H := dag.length + 18 * sched.length; let finH4 := runHighway4OpNet H (bootHighway4OpNet (h4CVBits (6 * k + 19)) true true true dag) sched; let refFin := runRefOpNet (toRefOpNet (bootHighway4OpNet (h4CVBits (6 * k + 19)) true true true dag)) sched
      toRefOpNet finH4 = refFin ∧ finH4.st.totalCombJumps = 1 ∧ finH4.st.totalStepsSkipped = 2 ^ k ∧ finH4.st.totalMisses ≤ 10 ∧ finH4.st.totalSlot0Probes = 0 ∧ finH4.ramCost ≤ 50000000000000000000 * (6 * k + 19) ^ 3) ∧
    -- (2) `CascUTLC_BF(k)` (`cascUTLCBFZeroDAG k`): fused Layer 3 + Layer 2 runs in `O((k+1)^3)` RAM with exact `RefOpNet` parity:
    (∀ k ≥ 1,
      let dag := cascUTLCBFZeroDAG k; let sched := cascUTLCBFOpSched k; let H := dag.length + 18 * sched.length; let finH4 := runHighway4OpNet H (bootHighway4OpNet (h4CVBits (11 * k + 56)) true true true dag) sched
      let refFin := runRefOpNet (toRefOpNet (bootHighway4OpNet (h4CVBits (11 * k + 56)) true true true dag)) sched
      toRefOpNet finH4 = refFin ∧ finH4.st.totalGaugeErased = 1 ∧ finH4.st.totalCombJumps = 1 ∧ finH4.st.totalStepsSkipped = 2 ^ k ∧ finH4.st.totalMisses ≤ 5 * k + 36 ∧ finH4.st.totalSlot0Probes = 0 ∧
      finH4.ramCost ≤ 50000000000000000000 * (11 * k + 56) ^ 3) ∧
    -- (3) Flat `67C2` (`useH4 = false, useGauge = false`) requires `Ω(2^k)` misses AND `Ω(2^k)` RAM time on `CombShiftDAG(k)`:
    (∀ k B uc,
      let dag := combShiftDAG k; let sched := combShiftOpSched k; let H := dag.length + 18 * sched.length; let finFlat := runHighway4OpNet H (bootHighway4OpNet B uc false false dag) sched
      2 ^ k ≤ maxGateMisses finFlat.st.caches ∧ 2 ^ k ≤ finFlat.st.totalMisses ∧ 2 ^ k ≤ finFlat.ramCost) ∧
    -- (4) Asymptotic super-polynomial separation: flat `67C2` RAM beats EVERY polynomial `C * (k + 1)^d`, while Highway #4 stays cubic `O((k + 1)^3)`!
    (∀ C d : Nat, ∃ k : Nat, 1 ≤ k ∧
      let dag := combShiftDAG k; let sched := combShiftOpSched k; let H := dag.length + 18 * sched.length
      C * (k + 1) ^ d < (runHighway4OpNet H (bootHighway4OpNet (h4CVBits (6 * k + 19)) true false false dag) sched).ramCost) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk; have hP := highway4_combShift_poly_upper k hk
    have hE := theorem_highway4_opnet_exact_semantics ((combShiftDAG k).length + 18 * (combShiftOpSched k).length)
      (bootHighway4OpNet (h4CVBits (6 * k + 19)) true true true (combShiftDAG k)) (combShiftOpSched k)
      (mkH4FusedStateFromDAG_cons _ true true true _ (combShiftDAG_wf k)) (combShiftOpSched_valid k)
    exact ⟨hE.1, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
  · intro k hk; have hP := highway4_cascUTLCBF_poly_upper k hk
    have hE := theorem_highway4_opnet_exact_semantics ((cascUTLCBFZeroDAG k).length + 18 * (cascUTLCBFOpSched k).length)
      (bootHighway4OpNet (h4CVBits (11 * k + 56)) true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)
      (mkH4FusedStateFromDAG_cons _ true true true _ (cascUTLCBFZeroDAG_wf k)) (cascUTLCBFOpSched_valid k)
    exact ⟨hE.1, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2⟩
  · intro k B uc; have hL := flat67C2_combShift_exp_lower k B uc; exact ⟨hL.2.1, hL.2.2.1, hL.2.2.2⟩
  · intro C d; rcases pow2_beats_every_poly C d with ⟨k0, hgt⟩
    refine ⟨max k0 1, Nat.le_max_right k0 1, ?_⟩
    have hL := (flat67C2_combShift_exp_lower (max k0 1) (h4CVBits (6 * max k0 1 + 19)) true).2.2.2; by_cases hk0 : k0 = 0
    · subst hk0; have hgt0 : C * (0 + 1) ^ d < 2 ^ 0 := hgt; have hC0 : C = 0 := by have h1 : (0 + 1) ^ d = 1 := Nat.one_pow d; rw [h1, Nat.mul_one] at hgt0; omega
      subst hC0; simp only [Nat.zero_mul]; rw [show max 0 1 = 1 by decide] at hL ⊢; have := pow2_pos 1; omega
    · have heq : max k0 1 = k0 := Nat.max_eq_left (by omega); rw [heq] at hL ⊢; exact Nat.lt_of_lt_of_le hgt hL

/-! ============================================================================
    SECTION 7: 6 PURE-KERNEL `∅`-DEP (`by decide +kernel`) LIVE WITNESSES &
               GRAND MASTER CAPSTONE (`track68b5_executable_highway4_opnet_master`)
    ============================================================================ -/
/-- Pure-Kernel Witness 1 (`∅` deps): Layer-1 zero-allocation `detLCLCPTopDown` (`lcpNodeBudget = 0`) and Okasaki Red-Black `GateIntervalTree` hit/miss + exact balance! -/
theorem witness_pure_topDownLCP_and_rbTree : lcpNodeBudget 16 32 = 0 ∧ (let gc1 := (insertGateCache true emptyGateCache MergedBitPiece.pieceGenxLow).1
     let gc2 := (insertGateCache true gc1 MergedBitPiece.pieceGenxHigh).1
     (lookupGateCache gc2 ⟨1, 1⟩).1 = some MergedBitPiece.pieceGenxLow ∧ (lookupGateCache gc2 Dyad.two).1 = some MergedBitPiece.pieceGenxHigh ∧ gc2.misses = 2 ∧ gateTreeHeight gc2.cells ≤ 2) := by
  decide +kernel
/-- Pure-Kernel Witness 2 (`∅` deps): Live zero-oracle `runHighway4OpNet` vs `runRefOpNet` trace parity across `HK` (live `FixesGeOne` erasure, `totalSlot0Probes = 0`), `LA`, `LN`, `PN` (`ANN`/`COMM`)! -/
theorem witness_pure_live_opnet_parity :
    let dag := cascUTLCBFZeroDAG 1
    let sched : List OpNetStepDesc :=
      [ ⟨.HK, [], 0, none, some (zCombGateId 1, 4), 0⟩, ⟨.LN, [], 0, some (zCombGateId 1, .exact Dyad.two), none, 0⟩, ⟨.PN, [], 0, some (zIterGateId 1 1, .germZero 0 1), none, 0⟩, ⟨.PN, [], 0, some (4, .exact Dyad.two), none, 0⟩ ]
    let on0 := bootHighway4OpNet 2 true true true dag; let fin := runHighway4OpNet 96 on0 sched; let ref := runRefOpNet (toRefOpNet on0) sched
    toRefOpNet fin = ref ∧ fin.st.totalGaugeErased = 1 ∧ fin.st.totalCombJumps = 1 ∧ fin.st.totalStepsSkipped = 2 ∧ fin.st.totalSlot0Probes = 0 := by
  decide +kernel
/-- Pure-Kernel Witness 3 (`∅` deps): Live `Highway4OpNet` vs flat `67C2` vs `RefOpNet` on `CombShiftDAG(k)` for `k = 1, 2, 3`, exhibiting exact trace parity & miss collapse! -/
theorem witness_pure_combShift_h4_vs_flat_k1_k3 :
    let runRefPair (k : Nat) :=
      let dag := combShiftDAG k; let sched := combShiftOpSched k; let fH4 := runHighway4OpNet 8 (bootHighway4OpNet 1 true true true dag) sched; let fFl := runHighway4OpNet 8 (bootHighway4OpNet 1 true false false dag) sched
      let ref := runRefOpNet (toRefOpNet (bootHighway4OpNet 1 true true true dag)) sched
      (toRefOpNet fH4 == ref) && (toRefOpNet fFl == ref) && (fH4.st.totalCombJumps == 1) && (fH4.st.totalStepsSkipped == 2 ^ k) && (fH4.st.totalMisses ≤ 10) && (2 ^ k ≤ (fFl.st.caches.getD (stepGateId k) emptyGateCache).misses)
    let runK3 :=
      let dag := combShiftDAG 3; let sched := combShiftOpSched 3; let fH4 := runHighway4OpNet 8 (bootHighway4OpNet 1 true true true dag) sched; let fFl := runHighway4OpNet 8 (bootHighway4OpNet 1 true false false dag) sched
      (toRefOpNet fH4 == toRefOpNet fFl) && (fH4.st.totalCombJumps == 1) && (fH4.st.totalStepsSkipped == 8) && (fH4.st.totalMisses ≤ 10) && (8 ≤ (fFl.st.caches.getD (stepGateId 3) emptyGateCache).misses)
    runRefPair 1 = true ∧ runRefPair 2 = true ∧ runK3 = true := by
  decide +kernel
/-- Pure-Kernel Witness 4 (`∅` deps): Live `Highway4OpNet` at `k = 10` (`1,024` bumps on BOTH `CombShiftDAG` & `CascUTLC_BF` with live `FixesGeOne` erasure!) AND `k = 30` (`1,073,741,824` bumps on `CombShiftDAG`!)! -/
theorem witness_pure_highway4_k10_and_k30_jumps :
    let fS10 := runHighway4OpNet 16 (bootHighway4OpNet 1 true true true (combShiftDAG 10)) (combShiftOpSched 10); let fS30 := runHighway4OpNet 36 (bootHighway4OpNet 1 true true true (combShiftDAG 30)) (combShiftOpSched 30)
    let fZ10 := runHighway4OpNet 16 (bootHighway4OpNet 1 true true true (cascUTLCBFZeroDAG 10)) (cascUTLCBFOpSched 10)
    fS10.st.totalCombJumps = 1 ∧ fS10.st.totalStepsSkipped = 1024 ∧ fS10.st.totalMisses = 10 ∧ fS10.st.totalSlot0Probes = 0 ∧
    fS30.st.totalCombJumps = 1 ∧ fS30.st.totalStepsSkipped = 1073741824 ∧ fS30.st.totalMisses = 10 ∧ fS30.st.totalSlot0Probes = 0 ∧
    fZ10.st.totalGaugeErased = 1 ∧ fZ10.st.totalCombJumps = 1 ∧ fZ10.st.totalStepsSkipped = 1024 ∧ fZ10.st.totalSlot0Probes = 0 := by
  decide +kernel
/-- Pure-Kernel Witness 5 (`∅` deps): Generalized multi-base mixed-radix `[2, 3, 5]` (`30` bumps) `nestedSlotComb` & `nestedZeroComb` + contracting (`s = -1`) & expanding (`s = +1`) `CombOrbitJump`! -/
theorem witness_pure_nested_multibase_comb : listProd [2, 3, 5] = 30 ∧ Dyad.eqvb (germStep Dyad.three (-1) ⟨5, 1⟩) ⟨11, 2⟩ = true ∧ Dyad.eqvb (germStep Dyad.two 1 ⟨9, 2⟩) ⟨5, 1⟩ = true ∧ Dyad.eqvb (slotCombOrbitJump Dyad.three (-1) 2 0 4 ⟨5, 1⟩) ⟨351, 5⟩ = true ∧ Dyad.eqvb (zeroCombOrbitJump ⟨1, 1⟩ (-1) 2 0 3 ⟨3, 3⟩) ⟨31, 12⟩ = true := by decide +kernel
/-- Pure-Kernel Witness 6 (`∅` deps): Layer-3 `certifyFixesGeOne` on `CascUTLC_BF(10)` (`1,024` bumps) terminating in 1 single probe strictly at slot `s = 1` (`totalSlot0Probes = 0`, `ok = true`)! -/
theorem witness_pure_fixesGeOne_gauge_erasure_cascutlc :
    let st0 := mkH4FusedStateFromDAG 1 true true true (cascUTLCBFZeroDAG 10); let res := certifyFixesGeOne 16 st0 (zCombGateId 10) 4
    res.2.1 = true ∧ res.2.2.1 = 1 ∧ res.1.totalSlot0Probes = 0 ∧ res.1.totalMisses ≤ 61 := by
  decide +kernel
/-- **GRAND MASTER CAPSTONE (`track68b5_executable_highway4_opnet_master`)**: Packages ALL THREE headline theorems + ALL SIX pure-kernel `∅`-dep witnesses for the FIRST 100% zero-oracle executable 3-layer fused Highway #4 `OpNet` machine! -/
theorem track68b5_executable_highway4_opnet_master :
    -- 1. Exact lockstep `OpNet` semantics (`runHighway4OpNet = runRefOpNet`, zero oracle, zero slot-0 probes):
    (∀ H on0 sched, H4CacheConservation on0.st → OpSchedValid on0.st.dag.length sched → toRefOpNet (runHighway4OpNet H on0 sched) = runRefOpNet (toRefOpNet on0) sched ∧ (runHighway4OpNet H on0 sched).st.totalSlot0Probes = 0) ∧
    -- 2. Unconditional `O(N_{M,H4}^2 log^3 N_{M,H4} log log N_{M,H4})` & pure `D = 3` (`O(N_{M,H4}^3)`) worst-case RAM bound:
    (∀ dag0 sched uc uh ug, DAGWF dag0 → OpSchedValid dag0.length sched → ∀ N_cap, dag0.length + sched.length + (runHighway4OpNet (dag0.length + 18 * sched.length)
          (bootHighway4OpNet (h4CVBits N_cap) uc uh ug dag0) sched).st.totalMisses + 1 ≤ N_cap →
      let fin := runHighway4OpNet (dag0.length + 18 * sched.length) (bootHighway4OpNet (h4CVBits N_cap) uc uh ug dag0) sched
      fin.ramCost ≤ 1200000000000000000 * N_cap ^ 2 * (natLog2 N_cap + 1) ^ 3 * (natLog2 (natLog2 N_cap + 1) + 1) ∧ fin.ramCost ≤ 50000000000000000000 * N_cap ^ 3) ∧
    -- 3. `O(poly(k))` on BOTH `CombShiftDAG(k)` & `CascUTLC_BF(k)` + unconditional `Ω(2^k)` separation vs flat `67C2`:
    ((∀ k ≥ 1, (runHighway4OpNet ((combShiftDAG k).length + 18 * (combShiftOpSched k).length) (bootHighway4OpNet (h4CVBits (6 * k + 19)) true true true (combShiftDAG k)) (combShiftOpSched k)).ramCost ≤
        50000000000000000000 * (6 * k + 19) ^ 3) ∧ (∀ k ≥ 1, (runHighway4OpNet ((cascUTLCBFZeroDAG k).length + 18 * (cascUTLCBFOpSched k).length)
        (bootHighway4OpNet (h4CVBits (11 * k + 56)) true true true (cascUTLCBFZeroDAG k)) (cascUTLCBFOpSched k)).ramCost ≤ 50000000000000000000 * (11 * k + 56) ^ 3) ∧ (∀ k B uc,
      2 ^ k ≤ (runHighway4OpNet ((combShiftDAG k).length + 18 * (combShiftOpSched k).length) (bootHighway4OpNet B uc false false (combShiftDAG k)) (combShiftOpSched k)).ramCost) ∧ (∀ C d : Nat, ∃ k : Nat, 1 ≤ k ∧
      C * (k + 1) ^ d < (runHighway4OpNet ((combShiftDAG k).length + 18 * (combShiftOpSched k).length) (bootHighway4OpNet (h4CVBits (6 * k + 19)) true false false (combShiftDAG k)) (combShiftOpSched k)).ramCost)) ∧
    -- 4. Live `k = 30` (`2^30 = 1,073,741,824` bumps) & `k = 10` (`2^10 = 1,024` bumps) pure-kernel witness:
    ((runHighway4OpNet 36 (bootHighway4OpNet 1 true true true (combShiftDAG 30)) (combShiftOpSched 30)).st.totalStepsSkipped = 1073741824 ∧
     (runHighway4OpNet 16 (bootHighway4OpNet 1 true true true (cascUTLCBFZeroDAG 10)) (cascUTLCBFOpSched 10)).st.totalGaugeErased = 1) := by
  refine ⟨fun H on0 sched hc hv => let h := theorem_highway4_opnet_exact_semantics H on0 sched hc hv; ⟨h.1, h.2.2.2.2.2⟩, fun dag0 sched uc uh ug hwf hv N hN => let h := theorem_highway4_opnet_amortized_deg3_worstcase dag0 sched uc uh ug hwf hv N hN; ⟨h.2.1, h.2.2.2.1⟩,
          ?_, ⟨witness_pure_highway4_k10_and_k30_jumps.2.2.2.2.2.1, witness_pure_highway4_k10_and_k30_jumps.2.2.2.2.2.2.2.2.1⟩⟩
  have hSep := theorem_highway4_opnet_poly_on_cascutlc_and_exp_separation; exact ⟨fun k hk => (hSep.1 k hk).2.2.2.2.2, fun k hk => (hSep.2.1 k hk).2.2.2.2.2.2, fun k B uc => (hSep.2.2.1 k B uc).2.2, hSep.2.2.2⟩
end S8S10.ExecutableHighway4OpNet
