/-!
# Sprint 70 — Track 70A1 (`s8s10-cdd101`):
# EXECUTABLE ZERO-ORACLE HIGHWAY #6+ (`BandSLP` + `X^m`-Conjugate `BandForm`)
# + UNIFIED `JumpPowDetLC` DEGREE-2 `OpNet` MACHINE
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive and choice-free across EVERY declaration in the entire module
  (whole-module dependence union strictly inside `{propext, Quot.sound}`, plus 7 pure-kernel `by decide +kernel` witnesses with ZERO dependences `∅`!)
## Four Fused Zero-Oracle Layers in ONE Concrete Executable `OpNet` Machine:
1. **Layer 1 (`68C2` Unified `JumpPowDetLC` + Okasaki Red-Black `GateIntervalTree`)**:
   - Concrete `JumpPowStore` (`.leaf`, `.cat`, `.pow`) + 4-way binary-lifting jump tables
     (`O(|D| log |D|)` exact entry count `|D| * (4 * natLog2 |D| + 9)`),
   - Unconditional `O(log |D|)` boundary ops (`jpLeftSpine`, `jpRightSpine`, `jpStripTrailingOnes`
     collapsing `1^{2^64}` in `O(1)` hops) + `O(1)` same-base `Pow` LCP (`jpSameBasePowLCP`),
   - Okasaki Red-Black `GateIntervalTree` (`gateTreeHeight ≤ 2 * natLog2 (W + 1)`) storing
     closed-interval `MergedBitPiece`s with exact `M_total = ∑_g M_g` conservation,
   - Collapses unconditional worst-case deterministic RAM exponent from `68B5`'s **`D = 3`** all the way down to **`D = 2`** (`O(N_M log^4 N_M log log N_M) ≤ O(N_M^2)`)!
2. **Layer 2 (`Highway #6+`: `BandSLP` + `X^m`-Conjugate `BandForm` + Multi-Nonterminal `PieceSLP`
     + Exact Free-Group Cancellation)**:
   - General `BandSupported R Δ` (`R ≥ 1`) & `MultiBandSupported lo R` with `lift^s` open-residual
     conjugation (`OpenBoxLiftTowerDAG(k)`),
   - Exact `X^m`-conjugate seam-straddling `BandForm` (`seamConj m = X_0^m ; G ; x_0^m`) over
     `(1/2, 2]` bumps crossing the `slot 0 / slot 1` seam (`SeamStraddlingBandDAG(k)`, curing
     Track `69G2` Breakers 1-3!),
   - Multi-nonterminal disjoint-band `PieceSLP` routing (`ThueMorseCombDAG(k)`) & exact free-group
     cancellation (`fgReduce`),
   - `O(1)`-per-gate incremental zero-oracle structural metadata `GateH6Meta` (ZERO `O(H)` query
     rescans!).
3. **Layer 3 (Certified `FixesGeOne` Gauge Erasure)**:
   - Executable `O(r)` verifier `certifyFixesGeOne` probing STRICTLY integer slots `s = 1..r`
     with guaranteed **`totalSlot0Probes = 0`**!
4. **Headline Machine-Verified Theorems**:
   - `theorem_h6_jumppow_opnet_exact_semantics`: 100% exact zero-oracle lockstep parity
     `toRefOpNet (runH6JumpPowOpNet ...) = runRefOpNet ...`!
   - `theorem_h6_jumppow_opnet_unconditional_deg2_worstcase`: unconditional **`D = 2`** deterministic RAM bound `O(N_{M,H6} log^4 N_{M,H6} log log N_{M,H6}) ≤ O(N_{M,H6}^2)`!
   - `theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families`: simultaneous
     `O(k * log^4 k * log log k) ≤ O(k^2) ≤ O(k^2 log^4 k)` deterministic RAM across ALL FOUR
     exponential-separator families (`CascUTLC_BF(k)` / `CombShiftDAG(k)`, `ThueMorseCombDAG(k)`, `OpenBoxLiftTowerDAG(k)`, `SeamStraddlingBandDAG(k)`), paired with strict `Ω(2^k)` lower
     bounds for `.flat`, `.h4SingleComb`, `.h5UnitPieceSLP`, and `.h6PlainBandSLP`!
-/

namespace S8S10.ExecutableHighway6JumpPowDeg2OpNet

-- =============================================================================
-- SECTION 1: Constructive Arithmetic (`natLog2`, `cvRounds`, `pow5` Domination),
--            Exact Dyadic Thompson-`F` (`Dyad`, `DyadHomeo`), `BandSupported`,
--            `iterLift`, Exact Free-Group Cancellation, & `X^m`-Conjugate `BandForm`
-- =============================================================================
/-- Self-contained constructive strong induction on `Nat` (`Init`-only). -/
theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hall : ∀ k m, m < k → P m := by
    intro k; induction k with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ r ih =>
      intro m hm
      match Nat.lt_or_ge m r with
      | Or.inl hlt => exact ih m hlt | Or.inr _ => have heq : m = r := (by omega); subst heq; exact step m ih
  exact hall (n + 1) n (Nat.lt_succ_self n)
/-- Fast proof-free structural list indexing `listGet?` & builder `listOfFn` (zero proof terms in kernel!). -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none | a :: _, 0 => some a | _ :: t, i + 1 => listGet? t i
theorem listGet?_eq_getElem? {α : Type} (xs : List α) (i : Nat) : listGet? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j
def listOfFnAux {α : Type} (f : Nat → α) : Nat → Nat → List α → List α
  | 0, _, acc => acc.reverse | rem + 1, idx, acc => listOfFnAux f rem (idx + 1) (f idx :: acc)
def listOfFn {α : Type} (n : Nat) (f : Nat → α) : List α := listOfFnAux f n 0 []
theorem nat_beq_zero_zero : (0 == 0) = true := rfl
theorem nat_beq_succ_zero (n : Nat) : (n + 1 == 0) = false := rfl
theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl
theorem nat_beq_iff_eq (a b : Nat) : (a == b) = true ↔ a = b := ⟨of_decide_eq_true, decide_eq_true⟩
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
    · rw [if_neg h1]; have hsub := ih (n / 2) (by omega); have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 ^ (natLog2Aux f (n / 2) + 1) * 2 := (by rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]); rw [hpow]; omega
theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) := natLog2Aux_pow_bound n n (Nat.le_refl n)
private theorem natLog2Aux_pow_lower : ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n → 2 ^ (natLog2Aux fuel n) ≤ n := by
  intro fuel; induction fuel with
  | zero => intro n hn h1; omega
  | succ f ih =>
    intro n hn h1; unfold natLog2Aux; by_cases hle1 : n ≤ 1
    · rw [if_pos hle1]; simp; omega
    · rw [if_neg hle1]; have hsub := ih (n / 2) (by omega) (by omega); have hpow : 2 ^ (1 + natLog2Aux f (n / 2)) = 2 ^ (natLog2Aux f (n / 2)) * 2 := (by rw [Nat.add_comm, Nat.pow_succ]); rw [hpow]; omega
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
      · have hb1 : ¬ (b ≤ 1) := by omega
        rw [if_neg ha1, if_neg hb1]; have hsub := ih f2 (a / 2) (b / 2) (by omega) (by omega) (by omega); omega
theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b := natLog2Aux_mono a b a b (Nat.le_refl a) (Nat.le_refl b) h
private theorem natLog2Aux_eq_of_ge : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → natLog2Aux f1 n = natLog2Aux f2 n := fun f1 f2 n h1 h2 => Nat.le_antisymm (natLog2Aux_mono f1 f2 n n h1 h2 (Nat.le_refl n)) (natLog2Aux_mono f2 f1 n n h2 h1 (Nat.le_refl n))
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
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [natLog2_eq_succ_div2 (by omega)]; have := ih (k / 2) (by omega); omega
theorem natLog2_ge_one_of_two_le {n : Nat} (h : 2 ≤ n) : 1 ≤ natLog2 n := Nat.le_trans (by decide : 1 ≤ natLog2 2) (natLog2_mono h)
theorem natLog2_pow2 (k : Nat) : natLog2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h2 : 2 ≤ 2 ^ (m + 1) := by have := pow2_pos m; rw [Nat.pow_succ]; omega
    rw [natLog2_eq_succ_div2 h2, show 2 ^ (m + 1) / 2 = 2 ^ m by rw [Nat.pow_succ]; omega, ih]; omega
theorem natLog2_succ_add_one_le_two_mul_add_two (W : Nat) : natLog2 (W + 1) + 1 ≤ 2 * natLog2 (W + 2) := by have h1 : natLog2 (W + 1) ≤ natLog2 (W + 2) := natLog2_mono (by omega); have h2 : 1 ≤ natLog2 (W + 2) := natLog2_ge_one_of_two_le (by omega); omega
/-- Cole-Vishkin iterated bitwidth contraction (`B -> natLog2 B + 2`). -/
def cvStep (B : Nat) : Nat := natLog2 B + 2
def cvRoundsAux : Nat → Nat → Nat
  | 0, _ => 0 | fuel + 1, B => if B ≤ 4 then 0 else 1 + cvRoundsAux fuel (cvStep B)
def cvRounds (B : Nat) : Nat := cvRoundsAux B B
private theorem cvStep_lt {B : Nat} (h : 5 ≤ B) : cvStep B < B := by
  unfold cvStep; by_cases h8 : B < 8
  · have : B = 5 ∨ B = 6 ∨ B = 7 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have hdiv := natLog2_eq_succ_div2 (by omega : 2 ≤ B); have := natLog2_le_self (B / 2); omega
private theorem cvRoundsAux_le_sub : ∀ (fuel B : Nat), cvRoundsAux fuel B ≤ B := by
  intro fuel; induction fuel with
  | zero => intro B; exact Nat.zero_le B
  | succ f ih =>
    intro B; unfold cvRoundsAux; by_cases h4 : B ≤ 4
    · rw [if_pos h4]; exact Nat.zero_le B
    · rw [if_neg h4]; have := cvStep_lt (by omega : 5 ≤ B); have := ih (cvStep B); omega
theorem cvRounds_le_succ (B : Nat) : cvRounds B ≤ B + 1 := Nat.le_trans (cvRoundsAux_le_sub B B) (Nat.le_succ B)
/-- Sharp degree-2 domination `(k + 1)^5 ≤ 263 * 2^k` (tight at `k = 6`: `16807 ≤ 16832`). -/
theorem pow5_succ_le_263_mul_pow2 (k : Nat) : (k + 1) ^ 5 ≤ 263 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    by_cases hm : m < 7
    · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hge7 : 7 ≤ m := by omega
      have hratio : (m + 2) ^ 5 ≤ 2 * (m + 1) ^ 5 := by
        let q := m * m; let c := q * m; let f := c * m; let p := f * m; have hsq2 : (m + 2) * (m + 2) = q + 4 * m + 4 := (by dsimp only [q]; simp only [Nat.add_mul, Nat.mul_add]; omega)
        have hcu2 : (m + 2) * (m + 2) * (m + 2) = c + 6 * q + 12 * m + 8 := by rw [hsq2]; dsimp only [c, q]; simp only [Nat.add_mul, Nat.mul_add]; have t1 : 4 * m * m = 4 * (m * m) := (by ac_rfl); have t2 : m * m * 2 = 2 * (m * m) := (by ac_rfl); rw [t1, t2]; omega
        have h42 : (m + 2) * (m + 2) * (m + 2) * (m + 2) = f + 8 * c + 24 * q + 32 * m + 16 := by
          rw [hcu2]; dsimp only [f, c, q]; simp only [Nat.add_mul, Nat.mul_add]; have t1 : 6 * (m * m) * m = 6 * (m * m * m) := (by ac_rfl); have t2 : 12 * m * m = 12 * (m * m) := (by ac_rfl); have t3 : m * m * m * 2 = 2 * (m * m * m) := (by ac_rfl)
          have t4 : 6 * (m * m) * 2 = 12 * (m * m) := (by ac_rfl); rw [t1, t2, t3, t4]; omega
        have hL : (m + 2) ^ 5 = p + 10 * f + 40 * c + 80 * q + 80 * m + 32 := by
          rw [show (m + 2) ^ 5 = (m + 2) * (m + 2) * (m + 2) * (m + 2) * (m + 2) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul], h42]; dsimp only [p, f, c, q]; simp only [Nat.add_mul, Nat.mul_add]
          have t1 : 8 * (m * m * m) * m = 8 * (m * m * m * m) := (by ac_rfl); have t2 : 24 * (m * m) * m = 24 * (m * m * m) := (by ac_rfl); have t3 : 32 * m * m = 32 * (m * m) := (by ac_rfl); have t4 : m * m * m * m * 2 = 2 * (m * m * m * m) := (by ac_rfl)
          have t5 : 8 * (m * m * m) * 2 = 16 * (m * m * m) := (by ac_rfl); have t6 : 24 * (m * m) * 2 = 48 * (m * m) := (by ac_rfl); rw [t1, t2, t3, t4, t5, t6]; omega
        have hsq1 : (m + 1) * (m + 1) = q + 2 * m + 1 := (by dsimp only [q]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
        have hcu1 : (m + 1) * (m + 1) * (m + 1) = c + 3 * q + 3 * m + 1 := by rw [hsq1]; dsimp only [c, q]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; have t1 : 2 * m * m = 2 * (m * m) := (by ac_rfl); rw [t1]; omega
        have h41 : (m + 1) * (m + 1) * (m + 1) * (m + 1) = f + 4 * c + 6 * q + 4 * m + 1 := by
          rw [hcu1]; dsimp only [f, c, q]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; have t1 : 3 * (m * m) * m = 3 * (m * m * m) := (by ac_rfl); have t2 : 3 * m * m = 3 * (m * m) := (by ac_rfl); rw [t1, t2]; omega
        have hR : 2 * (m + 1) ^ 5 = 2 * p + 10 * f + 20 * c + 20 * q + 10 * m + 2 := by
          rw [show (m + 1) ^ 5 = (m + 1) * (m + 1) * (m + 1) * (m + 1) * (m + 1) by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul], h41]; dsimp only [p, f, c, q]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have t1 : 4 * (m * m * m) * m = 4 * (m * m * m * m) := (by ac_rfl); have t2 : 6 * (m * m) * m = 6 * (m * m * m) := (by ac_rfl); have t3 : 4 * m * m = 4 * (m * m) := (by ac_rfl); rw [t1, t2, t3]; omega
        have hm2 : 7 * m ≤ q := Nat.mul_le_mul_right m hge7; have hm3 : 7 * q ≤ c := (by rw [Nat.mul_comm 7 q]; exact Nat.mul_le_mul_left q hge7); have hm4 : 7 * c ≤ f := (by rw [Nat.mul_comm 7 c]; exact Nat.mul_le_mul_left c hge7)
        have hm5 : 7 * f ≤ p := (by rw [Nat.mul_comm 7 f]; exact Nat.mul_le_mul_left f hge7); rw [hL, hR]; omega
      have h2 : 263 * 2 ^ (m + 1) = 2 * (263 * 2 ^ m) := (by rw [Nat.pow_succ]; omega); rw [h2]; exact Nat.le_trans hratio (Nat.mul_le_mul_left 2 ih)
theorem natLog2_succ_pow5_le_263_mul {N : Nat} (hN : 1 ≤ N) : (natLog2 N + 1) ^ 5 ≤ 263 * N := Nat.le_trans (pow5_succ_le_263_mul_pow2 (natLog2 N)) (Nat.mul_le_mul_left 263 (natLog2_pow_lower hN))
/-- Elementary `2^k` domination over every polynomial `C * (k + 1)^d` (`Init`-only). -/
theorem pow2_beats_every_poly (C d : Nat) : ∃ k0 : Nat, ∀ n : Nat, n ≥ k0 → C * (n + 1) ^ d < 2 ^ n := by
  have hLinear : ∀ m : Nat, m < 2 ^ m := by intro m; induction m with | zero => decide | succ r ih => rw [Nat.pow_succ]; omega
  induction d generalizing C with
  | zero =>
    refine ⟨C + 1, fun n hn => ?_⟩; simp only [Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_trans (by omega : C < n) (hLinear n)
  | succ r ih =>
    rcases ih (C * 2 ^ (r + 1)) with ⟨m, hm⟩
    refine ⟨2 * m, fun n hn => ?_⟩
    let t := n / 2; have htm : t ≥ m := (by dsimp only [t]; omega); have h1 : n + 1 ≤ 2 * (t + 1) := (by dsimp only [t]; omega); have h2 : (n + 1) ^ (r + 1) ≤ (2 * (t + 1)) ^ (r + 1) := Nat.pow_le_pow_left h1 (r + 1)
    have h3 : (2 * (t + 1)) ^ (r + 1) = 2 ^ (r + 1) * (t + 1) ^ (r + 1) := Nat.mul_pow 2 (t + 1) (r + 1)
    have h4 : C * (n + 1) ^ (r + 1) ≤ (C * 2 ^ (r + 1)) * (t + 1) ^ r * (t + 1) := by
      have hle := Nat.mul_le_mul_left C h2; rw [h3] at hle; have hpow : (t + 1) ^ (r + 1) = (t + 1) ^ r * (t + 1) := Nat.pow_succ (t + 1) r; rw [hpow] at hle
      have heq : C * (2 ^ (r + 1) * ((t + 1) ^ r * (t + 1))) = (C * 2 ^ (r + 1)) * (t + 1) ^ r * (t + 1) := (by ac_rfl); rwa [heq] at hle
    have h5 : t + 1 ≤ 2 ^ t := hLinear t
    have h6 : (C * 2 ^ (r + 1)) * (t + 1) ^ r * (t + 1) < 2 ^ t * 2 ^ t := by
      have hp := pow2_pos t; have ha : (C * 2 ^ (r + 1)) * (t + 1) ^ r * (t + 1) ≤ (C * 2 ^ (r + 1)) * (t + 1) ^ r * 2 ^ t := Nat.mul_le_mul_left _ h5; have hb : (C * 2 ^ (r + 1)) * (t + 1) ^ r * 2 ^ t < 2 ^ t * 2 ^ t := Nat.mul_lt_mul_of_pos_right (hm t htm) hp
      exact Nat.lt_of_le_of_lt ha hb
    have h7 : 2 ^ t * 2 ^ t = 2 ^ (2 * t) := (by rw [← Nat.pow_add, show t + t = 2 * t by omega]); have h8 : 2 ^ (2 * t) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by dsimp only [t]; omega); rw [h7] at h6; exact Nat.lt_of_le_of_lt h4 (Nat.lt_of_lt_of_le h6 h8)
/-- Constructive `buildList` helper (`Init`-only). -/
def buildListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => [] | start, count + 1 => f start :: buildListAux f (start + 1) count
def buildList {α : Type} (f : Nat → α) (n : Nat) : List α := buildListAux f 0 n

/-! ### Part 1.2: Exact Constructive Dyadic Rationals `Dyad` -/
/-- Exact signed dyadic rational `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad
def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def three : Dyad := ⟨3, 0⟩
def four : Dyad := ⟨4, 0⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def ofInt (z : Int) : Dyad := ⟨z, 0⟩
def Eqv (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)
def Le (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)
def Lt (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)
theorem ofNat_pow2_eq (e : Nat) : ((2 ^ e : Nat) : Int) = (2 ^ e : Int) := by
  induction e with
  | zero => rfl | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
theorem int_pow2_one : (2 ^ 1 : Int) = 2 := rfl
def eqvb (a b : Dyad) : Bool := decide (a.num * ((2 ^ b.exp : Nat) : Int) = b.num * ((2 ^ a.exp : Nat) : Int))
def leb (a b : Dyad) : Bool := decide (a.num * ((2 ^ b.exp : Nat) : Int) ≤ b.num * ((2 ^ a.exp : Nat) : Int))
def ltb (a b : Dyad) : Bool := decide (a.num * ((2 ^ b.exp : Nat) : Int) < b.num * ((2 ^ a.exp : Nat) : Int))
theorem eqvb_true_iff {a b : Dyad} : eqvb a b = true ↔ Eqv a b := by unfold eqvb Eqv; rw [ofNat_pow2_eq, ofNat_pow2_eq]; exact decide_eq_true_iff
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by unfold leb Le; rw [ofNat_pow2_eq, ofNat_pow2_eq]; exact decide_eq_true_iff
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by unfold ltb Lt; rw [ofNat_pow2_eq, ofNat_pow2_eq]; exact decide_eq_true_iff
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by unfold leb Lt; rw [ofNat_pow2_eq, ofNat_pow2_eq, decide_eq_false_iff_not, Int.not_le]
theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by induction e with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := (by rw [Int.sub_mul, h, Int.sub_self])
  cases Int.mul_eq_zero.mp h1 <;> omega
theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega
theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega
private theorem int_mul_swap (x y z : Int) : x * y * z = x * z * y := by rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm
theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by simp only [Eqv] at h1 h2 ⊢; apply int_mul_cancel_right_pos (pow2_pos_int b.exp); rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]
theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem eqv_of_le_of_le {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega
theorem not_le_of_lt {a b : Dyad} (h : Lt a b) : ¬ Le b a := by unfold Lt at h; unfold Le; omega
theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a :=
  if h : a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int) then Or.inl h else Or.inr (Int.lt_of_not_ge h)
theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢; apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp)); rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.le_trans h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_le_of_lt h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp)); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_lt_of_le h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := lt_of_lt_of_le h1 (le_of_lt h2)
theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Le a1 b1 ↔ Le a2 b2 := ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)), fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Lt a1 b1 ↔ Lt a2 b2 := ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)), fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩
theorem ofNat_le_iff (a b : Nat) : Le (ofNat a) (ofNat b) ↔ a ≤ b := by unfold Le ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; constructor <;> (intro h; omega)
theorem ofNat_lt_iff (a b : Nat) : Lt (ofNat a) (ofNat b) ↔ a < b := by unfold Lt ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; constructor <;> (intro h; omega)
def add (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def sub (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat m => ⟨a.num * (2 ^ m : Int), a.exp⟩ | Int.negSucc m => ⟨a.num, a.exp + m + 1⟩
def addAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * ((2 ^ (b.exp - a.exp) : Nat) : Int) + b.num, b.exp⟩
  else ⟨a.num + b.num * ((2 ^ (a.exp - b.exp) : Nat) : Int), a.exp⟩
def subAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * ((2 ^ (b.exp - a.exp) : Nat) : Int) - b.num, b.exp⟩
  else ⟨a.num - b.num * ((2 ^ (a.exp - b.exp) : Nat) : Int), a.exp⟩
def scale2Align (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat m =>
    if m ≤ a.exp then ⟨a.num, a.exp - m⟩
    else ⟨a.num * ((2 ^ (m - a.exp) : Nat) : Int), 0⟩
  | Int.negSucc m => ⟨a.num, a.exp + m + 1⟩
def minD (a b : Dyad) : Dyad := if leb a b then a else b
def maxD (a b : Dyad) : Dyad := if leb a b then b else a
theorem addAlign_eqv_add (a b : Dyad) : Eqv (addAlign a b) (add a b) := by
  unfold addAlign add Eqv; by_cases h : a.exp ≤ b.exp
  · rw [if_pos h]; dsimp only; rw [ofNat_pow2_eq, Int.add_mul, Int.add_mul, Int.pow_add]
    have h1 : (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := (by rw [← Int.mul_assoc, ← Int.pow_add, show b.exp - a.exp + a.exp = b.exp by omega]); rw [Int.mul_assoc a.num, h1]; ac_rfl
  · rw [if_neg h]; dsimp only; rw [ofNat_pow2_eq, Int.add_mul, Int.add_mul, Int.pow_add]
    have h1 : (2 ^ (a.exp - b.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = (2 ^ a.exp : Int) * (2 ^ a.exp : Int) := (by rw [Int.mul_comm (2 ^ a.exp : Int), ← Int.mul_assoc, ← Int.pow_add, show a.exp - b.exp + b.exp = a.exp by omega])
    rw [Int.mul_assoc b.num, h1]; ac_rfl
theorem scale2Align_eqv_scale2 (a : Dyad) (s : Int) : Eqv (scale2Align a s) (scale2 a s) := by
  cases s with
  | negSucc m => exact eqv_refl _
  | ofNat m =>
    unfold scale2Align scale2 Eqv; dsimp only; by_cases h : m ≤ a.exp
    · rw [if_pos h]; dsimp only; have : (2 ^ a.exp : Int) = (2 ^ m : Int) * (2 ^ (a.exp - m) : Int) := (by rw [← Int.pow_add, show m + (a.exp - m) = a.exp by omega]); rw [this]; ac_rfl
    · rw [if_neg h]; dsimp only; rw [ofNat_pow2_eq, Int.pow_zero, Int.mul_one]; have : (2 ^ m : Int) = (2 ^ (m - a.exp) : Int) * (2 ^ a.exp : Int) := (by rw [← Int.pow_add, show m - a.exp + a.exp = m by omega]); rw [this]; ac_rfl
theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at ha hb ⊢; unfold add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (a1.num * (2 ^ a2.exp : Int)) * (2 ^ b1.exp : Int) * (2 ^ b2.exp : Int) := (by ac_rfl)
  have t2 : a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (a2.num * (2 ^ a1.exp : Int)) * (2 ^ b1.exp : Int) * (2 ^ b2.exp : Int) := (by ac_rfl)
  have t3 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (b1.num * (2 ^ b2.exp : Int)) * (2 ^ a1.exp : Int) * (2 ^ a2.exp : Int) := (by ac_rfl)
  have t4 : b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (b2.num * (2 ^ b1.exp : Int)) * (2 ^ a1.exp : Int) * (2 ^ a2.exp : Int) := (by ac_rfl); rw [t1, t2, t3, t4, ha, hb]
theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (sub a1 b1) (sub a2 b2) := by
  unfold Eqv at ha hb ⊢; unfold sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (a1.num * (2 ^ a2.exp : Int)) * (2 ^ b1.exp : Int) * (2 ^ b2.exp : Int) := (by ac_rfl)
  have t2 : a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (a2.num * (2 ^ a1.exp : Int)) * (2 ^ b1.exp : Int) * (2 ^ b2.exp : Int) := (by ac_rfl)
  have t3 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (b1.num * (2 ^ b2.exp : Int)) * (2 ^ a1.exp : Int) * (2 ^ a2.exp : Int) := (by ac_rfl)
  have t4 : b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (b2.num * (2 ^ b1.exp : Int)) * (2 ^ a1.exp : Int) * (2 ^ a2.exp : Int) := (by ac_rfl); rw [t1, t2, t3, t4, ha, hb]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by unfold Eqv at h ⊢; unfold dbl; dsimp only; rw [Int.mul_assoc, h, ← Int.mul_assoc]
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by unfold Eqv at h ⊢; unfold half; dsimp only; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, h, Int.mul_assoc]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by unfold Eqv at h ⊢; unfold addOne; dsimp only; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by unfold Eqv at h ⊢; unfold subOne; dsimp only; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int)]
theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat m => unfold Eqv at h ⊢; unfold scale2; dsimp only; rw [int_mul_swap, h, int_mul_swap]
  | negSucc m => unfold Eqv at h ⊢; unfold scale2; dsimp only; rw [show b.exp + m + 1 = b.exp + (m + 1) by omega, show a.exp + m + 1 = a.exp + (m + 1) by omega, Int.pow_add 2 b.exp (m + 1), Int.pow_add 2 a.exp (m + 1), ← Int.mul_assoc, h, Int.mul_assoc]
theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]
theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc]; congr 1; simp only [Int.pow_add, Int.add_mul]; have t1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl)
  have t2 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl); have t3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := (by ac_rfl)
  rw [t1, t2, t3, Int.add_assoc]
theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp
theorem sub_zero (a : Dyad) : Eqv (sub a zero) a := by unfold Eqv sub zero; dsimp only; simp
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by unfold Eqv subOne sub one; dsimp only; simp
theorem dbl_eqv_scale2_pos1 (a : Dyad) : Eqv (dbl a) (scale2 a 1) := by unfold Eqv dbl scale2; dsimp only; rw [int_pow2_one, Int.mul_comm 2 a.num]
theorem half_eqv_scale2_neg1 (a : Dyad) : Eqv (half a) (scale2 a (-1)) := rfl
theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold Eqv scale2; dsimp only; simp
theorem add_ofNat_ofNat (a b : Nat) : Eqv (add (ofNat a) (ofNat b)) (ofNat (a + b)) := by unfold Eqv add ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega
theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv sub add; dsimp only; simp only [Int.pow_add, Int.sub_mul, Int.add_mul]; have t1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := (by ac_rfl)
  have t2 : a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = a.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ b.exp : Int)) := (by ac_rfl); rw [t1, t2]; omega
theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv add sub; dsimp only; simp only [Int.pow_add, Int.add_mul, Int.sub_mul]; have t1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := (by ac_rfl)
  have t2 : a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = a.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ b.exp : Int)) := (by ac_rfl); rw [t1, t2]; omega
theorem sub_sub_eq_sub_add (a b c : Dyad) : Eqv (sub (sub a b) c) (sub a (add b c)) := by
  unfold Eqv sub add; dsimp only; rw [Nat.add_assoc]; congr 1; simp only [Int.pow_add, Int.sub_mul, Int.add_mul]; have t1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl)
  have t2 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl); have t3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := (by ac_rfl); rw [t1, t2, t3]; omega
theorem scale2_scale2 (a : Dyad) (s1 s2 : Int) : Eqv (scale2 (scale2 a s1) s2) (scale2 a (s1 + s2)) := by
  cases s1 with
  | ofNat m1 =>
    cases s2 with
    | ofNat m2 => have hs : Int.ofNat m1 + Int.ofNat m2 = Int.ofNat (m1 + m2) := rfl; rw [hs]; unfold scale2 Eqv; dsimp only; rw [Int.pow_add]; ac_rfl
    | negSucc m2 =>
      by_cases h : m1 < m2 + 1
      · have hs : Int.ofNat m1 + Int.negSucc m2 = Int.negSucc (m2 - m1) := by
          simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
        rw [hs]; unfold scale2 Eqv; dsimp only; have : (2 ^ (a.exp + m2 + 1) : Int) = (2 ^ (a.exp + (m2 - m1) + 1) : Int) * (2 ^ m1 : Int) := (by rw [← Int.pow_add]; congr 1; omega); rw [this]; ac_rfl
      · have hs : Int.ofNat m1 + Int.negSucc m2 = Int.ofNat (m1 - (m2 + 1)) := by
          simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
        rw [hs]; unfold scale2 Eqv; dsimp only; have h1 : (2 ^ m1 : Int) = (2 ^ (m1 - (m2 + 1)) : Int) * (2 ^ (m2 + 1) : Int) := (by rw [← Int.pow_add]; congr 1; omega)
        have h2 : (2 ^ (a.exp + m2 + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m2 + 1) : Int) := (by rw [show a.exp + m2 + 1 = a.exp + (m2 + 1) by omega, Int.pow_add]); rw [h1, h2]; ac_rfl
  | negSucc m1 =>
    cases s2 with
    | ofNat m2 =>
      by_cases h : m2 < m1 + 1
      · have hs : Int.negSucc m1 + Int.ofNat m2 = Int.negSucc (m1 - m2) := by
          simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
        rw [hs]; unfold scale2 Eqv; dsimp only; have : (2 ^ (a.exp + m1 + 1) : Int) = (2 ^ (a.exp + (m1 - m2) + 1) : Int) * (2 ^ m2 : Int) := (by rw [← Int.pow_add]; congr 1; omega); rw [this]; ac_rfl
      · have hs : Int.negSucc m1 + Int.ofNat m2 = Int.ofNat (m2 - (m1 + 1)) := by
          simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
        rw [hs]; unfold scale2 Eqv; dsimp only; have h1 : (2 ^ m2 : Int) = (2 ^ (m2 - (m1 + 1)) : Int) * (2 ^ (m1 + 1) : Int) := (by rw [← Int.pow_add]; congr 1; omega)
        have h2 : (2 ^ (a.exp + m1 + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m1 + 1) : Int) := (by rw [show a.exp + m1 + 1 = a.exp + (m1 + 1) by omega, Int.pow_add]); rw [h1, h2]; ac_rfl
    | negSucc m2 => have hs : Int.negSucc m1 + Int.negSucc m2 = Int.negSucc (m1 + m2 + 1) := (by simp only [Int.negSucc_eq]; omega); rw [hs]; unfold scale2 Eqv; dsimp only; congr 2; omega
theorem scale2_scale2_neg (a : Dyad) (s : Int) : Eqv (scale2 (scale2 a s) (-s)) a := by have h1 := scale2_scale2 a s (-s); rw [Int.add_right_neg] at h1; exact eqv_trans h1 (scale2_zero a)
theorem scale2_sub (a b : Dyad) (s : Int) : Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat m =>
    unfold scale2 sub Eqv; dsimp only; congr 1; rw [Int.sub_mul]; have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ m : Int) = a.num * (2 ^ m : Int) * (2 ^ b.exp : Int) := (by ac_rfl)
    have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ m : Int) = b.num * (2 ^ m : Int) * (2 ^ a.exp : Int) := (by ac_rfl); rw [t1, t2]
  | negSucc m =>
    unfold scale2 sub Eqv; dsimp only; have e1 : (2 ^ (a.exp + m + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [show a.exp + m + 1 = a.exp + (m + 1) by omega, Int.pow_add])
    have e2 : (2 ^ (b.exp + m + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [show b.exp + m + 1 = b.exp + (m + 1) by omega, Int.pow_add])
    have e3 : (2 ^ (a.exp + b.exp + m + 1) : Int) = (2 ^ (a.exp + b.exp) : Int) * (2 ^ (m + 1) : Int) := (by rw [show a.exp + b.exp + m + 1 = (a.exp + b.exp) + (m + 1) by omega, Int.pow_add])
    have e4 : (2 ^ (a.exp + m + 1 + (b.exp + m + 1)) : Int) = (2 ^ (a.exp + b.exp) : Int) * (2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int) := (by rw [show a.exp + m + 1 + (b.exp + m + 1) = (a.exp + b.exp) + (m + 1) + (m + 1) by omega, Int.pow_add, Int.pow_add])
    rw [e1, e2, e3, e4]; simp only [Int.sub_mul]
    have t1 : a.num * (2 ^ b.exp : Int) * ((2 ^ (a.exp + b.exp) : Int) * (2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int)) = a.num * ((2 ^ b.exp : Int) * (2 ^ (m + 1) : Int)) * ((2 ^ (a.exp + b.exp) : Int) * (2 ^ (m + 1) : Int)) := (by ac_rfl)
    have t2 : b.num * (2 ^ a.exp : Int) * ((2 ^ (a.exp + b.exp) : Int) * (2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int)) = b.num * ((2 ^ a.exp : Int) * (2 ^ (m + 1) : Int)) * ((2 ^ (a.exp + b.exp) : Int) * (2 ^ (m + 1) : Int)) := (by ac_rfl); rw [t1, t2]
theorem scale2_inj {a : Dyad} {s1 s2 : Int} (ha : Lt zero a) (h : Eqv (scale2 a s1) (scale2 a s2)) : s1 = s2 := by
  have han : 0 < a.num := (by unfold Lt zero at ha; dsimp only at ha; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at ha; exact ha)
  have h0 : Eqv (scale2 a (s1 - s2)) a := by have h1 := eqv_trans (eqv_symm (scale2_scale2 a s1 (-s2))) (scale2_congr (-s2) h); rw [show s1 + -s2 = s1 - s2 by omega] at h1; exact eqv_trans h1 (scale2_scale2_neg a s2)
  cases hd : s1 - s2 with
  | ofNat m =>
    rw [hd] at h0; unfold scale2 Eqv at h0; dsimp only at h0; have hc := int_mul_cancel_right_pos (pow2_pos_int a.exp) h0
    have h2 : (2 ^ m : Int) = 1 := by have : (2 ^ m : Int) * a.num = 1 * a.num := (by rw [Int.one_mul, Int.mul_comm]; exact hc); exact int_mul_cancel_right_pos han this
    cases m with
    | zero => simp only [Int.ofNat_eq_coe, Int.natCast_zero] at hd; omega | succ r => rw [Int.pow_succ] at h2; have := pow2_pos_int r; omega
  | negSucc m =>
    rw [hd] at h0; unfold scale2 Eqv at h0; dsimp only at h0; have e1 : (2 ^ (a.exp + m + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [show a.exp + m + 1 = a.exp + (m + 1) by omega, Int.pow_add]); rw [e1, ← Int.mul_assoc] at h0
    have h1 : a.num * (2 ^ a.exp : Int) * 1 = a.num * (2 ^ a.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [Int.mul_one]; exact h0); have hpos : 0 < a.num * (2 ^ a.exp : Int) := Int.mul_pos han (pow2_pos_int a.exp)
    rw [Int.mul_comm _ 1, Int.mul_comm _ (2 ^ (m + 1) : Int)] at h1; have h2 := int_mul_cancel_right_pos hpos h1; rw [Int.pow_succ] at h2; have := pow2_pos_int m; omega
theorem le_add_iff_sub_le {a b c : Dyad} : Le a (add b c) ↔ Le (sub a c) b := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have t1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := (by ac_rfl)
  have t2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by ac_rfl); have t3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl)
  rw [t1, t2, t3]; constructor <;> (intro h; omega)
theorem add_le_iff_le_sub {a b c : Dyad} : Le (add b c) a ↔ Le b (sub a c) := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have t1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := (by ac_rfl)
  have t2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by ac_rfl); have t3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl)
  rw [t1, t2, t3]; constructor <;> (intro h; omega)
theorem add_lt_iff_lt_sub {a b c : Dyad} : Lt (add b c) a ↔ Lt b (sub a c) := by
  unfold Lt add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have t1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := (by ac_rfl)
  have t2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by ac_rfl); have t3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl)
  rw [t1, t2, t3]; constructor <;> (intro h; omega)
theorem minD_le_iff (a b x : Dyad) : Le (minD a b) x ↔ Le a x ∨ Le b x := by
  unfold minD; cases h : leb a b with
  | true => have hab := leb_true_iff.mp h; exact ⟨fun hax => Or.inl hax, fun hor => hor.elim id (fun hbx => le_trans hab hbx)⟩
  | false => have hba := le_of_lt (leb_false_iff.mp h); exact ⟨fun hbx => Or.inr hbx, fun hor => hor.elim (fun hax => le_trans hba hax) id⟩

end Dyad

/-! ### Part 1.3: Exact Thompson's Group `F` Homeomorphisms (`DyadHomeo`), `BandSupported`,
    `iterLift`, Exact Free-Group Cancellation, & `X^m`-Conjugate Seam-Straddling Algebra -/
structure DyadHomeo where
  fwd   : Dyad → Dyad
  congr : ∀ {a b : Dyad}, Dyad.Eqv a b → Dyad.Eqv (fwd a) (fwd b)

namespace DyadHomeo
def id : DyadHomeo := ⟨fun x => x, fun h => h⟩
def comp (f g : DyadHomeo) : DyadHomeo := ⟨fun x => g.fwd (f.fwd x), fun h => g.congr (f.congr h)⟩
def conj (wInv wFwd G : DyadHomeo) : DyadHomeo := comp (comp wInv G) wFwd
def genx : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
  congr {a b} h := by
    cases ha : Dyad.leb a Dyad.one with
    | true => have ha' := Dyad.leb_true_iff.mp ha; have hb : Dyad.leb b Dyad.one = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr h (Dyad.eqv_refl _)).mp ha'); rw [hb]; exact Dyad.dbl_congr h
    | false => have ha' := Dyad.leb_false_iff.mp ha; have hb : Dyad.leb b Dyad.one = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) h).mp ha'); rw [hb]; exact Dyad.addOne_congr h
def genX : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
  congr {a b} h := by
    cases ha : Dyad.leb a Dyad.two with
    | true => have ha' := Dyad.leb_true_iff.mp ha; have hb : Dyad.leb b Dyad.two = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr h (Dyad.eqv_refl _)).mp ha'); rw [hb]; exact Dyad.half_congr h
    | false => have ha' := Dyad.leb_false_iff.mp ha; have hb : Dyad.leb b Dyad.two = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) h).mp ha'); rw [hb]; exact Dyad.subOne_congr h
def lift (f : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (f.fwd (Dyad.subOne x))
  congr {a b} h := by
    cases ha : Dyad.leb a Dyad.one with
    | true => have hb : Dyad.leb b Dyad.one = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp ha)); rw [hb]; exact h
    | false => have hb : Dyad.leb b Dyad.one = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) h).mp (Dyad.leb_false_iff.mp ha)); rw [hb]; exact Dyad.addOne_congr (f.congr (Dyad.subOne_congr h))
def iterPow (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id | n + 1 => comp (iterPow f n) f
def iterLift : Nat → DyadHomeo → DyadHomeo
  | 0, f => f | n + 1, f => lift (iterLift n f)
theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_ge_one {x : Dyad} (h : Dyad.Le Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle => have he := Dyad.eqv_of_le_of_le hle h; exact Dyad.eqv_trans (genx_of_le_one hle) (Dyad.eqv_trans (Dyad.dbl_congr he) (Dyad.eqv_trans (by unfold Dyad.Eqv Dyad.dbl Dyad.addOne Dyad.one; decide) (Dyad.addOne_congr (Dyad.eqv_symm he))))
  | inr hgt => exact genx_of_gt_one hgt
theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_ge_two {x : Dyad} (h : Dyad.Le Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle => have he := Dyad.eqv_of_le_of_le hle h; exact Dyad.eqv_trans (genX_of_le_two hle) (Dyad.eqv_trans (Dyad.half_congr he) (Dyad.eqv_trans (by unfold Dyad.Eqv Dyad.half Dyad.subOne Dyad.two; decide) (Dyad.subOne_congr (Dyad.eqv_symm he))))
  | inr hgt => exact genX_of_gt_two hgt
theorem lift_of_le_one (f : DyadHomeo) {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv ((lift f).fwd x) x := by unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem lift_of_gt_one (f : DyadHomeo) {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv ((lift f).fwd x) (Dyad.addOne (f.fwd (Dyad.subOne x))) := by unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genX.fwd (genx.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have h1 := genx_of_le_one hle; have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := (by unfold Dyad.Le Dyad.one at hle; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle ⊢; omega); have h3 := Dyad.eqv_trans (genX.congr h1) (genX_of_le_two h2); refine Dyad.eqv_trans h3 ?_
    unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl
  | inr hgt =>
    have h1 := genx_of_gt_one hgt; have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := (by unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at hgt ⊢; omega); have h3 := Dyad.eqv_trans (genX.congr h1) (genX_of_gt_two h2)
    refine Dyad.eqv_trans h3 ?_
    unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; congr 1; omega
theorem genX_genx_cancel (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    have h1 := genX_of_le_two hle; have h2 : Dyad.Le (Dyad.half x) Dyad.one := (by unfold Dyad.Le Dyad.two at hle; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hle ⊢; rw [Int.pow_succ]; omega); have h3 := Dyad.eqv_trans (genx.congr h1) (genx_of_le_one h2)
    refine Dyad.eqv_trans h3 ?_
    unfold Dyad.Eqv Dyad.dbl Dyad.half; dsimp only; rw [Int.pow_succ]; ac_rfl
  | inr hgt =>
    have h1 := genX_of_gt_two hgt; have h2 : Dyad.Lt Dyad.one (Dyad.subOne x) := (by unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hgt ⊢; omega); have h3 := Dyad.eqv_trans (genx.congr h1) (genx_of_gt_one h2)
    refine Dyad.eqv_trans h3 ?_
    unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega
theorem genx_monoLt {a b : Dyad} (h : Dyad.Lt a b) : Dyad.Lt (genx.fwd a) (genx.fwd b) := by
  cases Dyad.le_or_lt a Dyad.one with
  | inl ha1 =>
    have hfa := genx_of_le_one ha1
    cases Dyad.le_or_lt b Dyad.one with
    | inl hb1 =>
      have hfb := genx_of_le_one hb1
      exact (Dyad.lt_congr (Dyad.eqv_symm hfa) (Dyad.eqv_symm hfb)).mp (by
        unfold Dyad.Lt at h; unfold Dyad.Lt Dyad.dbl; dsimp only at h ⊢; rw [Int.mul_assoc, Int.mul_assoc]; omega)
    | inr hb1 =>
      have hfb := genx_of_gt_one hb1; have h1 : Dyad.Le (Dyad.dbl a) Dyad.two := (by unfold Dyad.Le Dyad.one at ha1; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at ha1 ⊢; omega)
      have h2 : Dyad.Lt Dyad.two (Dyad.addOne b) := (by unfold Dyad.Lt Dyad.one at hb1; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at hb1 ⊢; omega); exact (Dyad.lt_congr (Dyad.eqv_symm hfa) (Dyad.eqv_symm hfb)).mp (Dyad.lt_of_le_of_lt h1 h2)
  | inr ha1 =>
    have hfa := genx_of_gt_one ha1; have hfb := genx_of_gt_one (Dyad.lt_trans ha1 h)
    exact (Dyad.lt_congr (Dyad.eqv_symm hfa) (Dyad.eqv_symm hfb)).mp (by
      unfold Dyad.Lt at h; unfold Dyad.Lt Dyad.addOne; dsimp only at h ⊢
      rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ a.exp : Int)]; omega)
theorem genX_monoLt {a b : Dyad} (h : Dyad.Lt a b) : Dyad.Lt (genX.fwd a) (genX.fwd b) := by
  cases Dyad.le_or_lt a Dyad.two with
  | inl ha2 =>
    have hfa := genX_of_le_two ha2
    cases Dyad.le_or_lt b Dyad.two with
    | inl hb2 =>
      have hfb := genX_of_le_two hb2
      exact (Dyad.lt_congr (Dyad.eqv_symm hfa) (Dyad.eqv_symm hfb)).mp (by
        unfold Dyad.Lt at h; unfold Dyad.Lt Dyad.half; dsimp only at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]; omega)
    | inr hb2 =>
      have hfb := genX_of_gt_two hb2; have h1 : Dyad.Le (Dyad.half a) Dyad.one := (by unfold Dyad.Le Dyad.two at ha2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at ha2 ⊢; rw [Int.pow_succ]; omega)
      have h2 : Dyad.Lt Dyad.one (Dyad.subOne b) := (by unfold Dyad.Lt Dyad.two at hb2; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hb2 ⊢; omega); exact (Dyad.lt_congr (Dyad.eqv_symm hfa) (Dyad.eqv_symm hfb)).mp (Dyad.lt_of_le_of_lt h1 h2)
  | inr ha2 =>
    have hfa := genX_of_gt_two ha2; have hfb := genX_of_gt_two (Dyad.lt_trans ha2 h)
    exact (Dyad.lt_congr (Dyad.eqv_symm hfa) (Dyad.eqv_symm hfb)).mp (by
      unfold Dyad.Lt at h; unfold Dyad.Lt Dyad.subOne; dsimp only at h ⊢
      rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ a.exp : Int)]; omega)
theorem iterPow_add (f : DyadHomeo) (a b : Nat) (x : Dyad) : Dyad.Eqv ((iterPow f (a + b)).fwd x) ((iterPow f b).fwd ((iterPow f a).fwd x)) := by
  induction b with
  | zero => exact Dyad.eqv_refl _ | succ m ih => exact f.congr ih
theorem iterPow_genx_genX_cancel : ∀ n x, Dyad.Eqv ((iterPow genX n).fwd ((iterPow genx n).fwd x)) x
  | 0, _ => Dyad.eqv_refl _
  | n + 1, x => by
    have h1 := Dyad.eqv_trans (iterPow_add genX 1 n (genx.fwd ((iterPow genx n).fwd x))) ((iterPow genX n).congr (genx_genX_cancel ((iterPow genx n).fwd x)))
    have h2 : iterPow genX (1 + n) = iterPow genX (n + 1) := (by rw [Nat.add_comm]); rw [h2] at h1; exact Dyad.eqv_trans h1 (iterPow_genx_genX_cancel n x)
theorem iterPow_genX_genx_cancel : ∀ n x, Dyad.Eqv ((iterPow genx n).fwd ((iterPow genX n).fwd x)) x
  | 0, _ => Dyad.eqv_refl _
  | n + 1, x => by
    have h1 := Dyad.eqv_trans (iterPow_add genx 1 n (genX.fwd ((iterPow genX n).fwd x))) ((iterPow genx n).congr (genX_genx_cancel ((iterPow genX n).fwd x)))
    have h2 : iterPow genx (1 + n) = iterPow genx (n + 1) := (by rw [Nat.add_comm]); rw [h2] at h1; exact Dyad.eqv_trans h1 (iterPow_genX_genx_cancel n x)
theorem iterPow_genx_monoLt : ∀ n {a b}, Dyad.Lt a b → Dyad.Lt ((iterPow genx n).fwd a) ((iterPow genx n).fwd b)
  | 0, _, _, h => h | n + 1, _, _, h => genx_monoLt (iterPow_genx_monoLt n h)
theorem iterPow_genX_monoLt : ∀ n {a b}, Dyad.Lt a b → Dyad.Lt ((iterPow genX n).fwd a) ((iterPow genX n).fwd b)
  | 0, _, _, h => h | n + 1, _, _, h => genX_monoLt (iterPow_genX_monoLt n h)
theorem iterPow_genx_gt_one : ∀ n x, Dyad.Lt Dyad.one x → Dyad.Eqv ((iterPow genx n).fwd x) (Dyad.add x (Dyad.ofNat n))
  | 0, x, _ => Dyad.eqv_symm (Dyad.add_zero x)
  | n + 1, x, hx => by
    have ih := iterPow_genx_gt_one n x hx
    have hgt1 : Dyad.Lt Dyad.one (Dyad.add x (Dyad.ofNat n)) := by
      unfold Dyad.Lt Dyad.one at hx; unfold Dyad.Lt Dyad.one Dyad.add Dyad.ofNat; dsimp only at hx ⊢; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul] at hx ⊢
      have := Dyad.pow2_pos_int x.exp; have : (0 : Int) ≤ (n : Int) * (2 ^ x.exp : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt this); omega
    have h1 := Dyad.eqv_trans (genx_of_gt_one ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ih)).mp hgt1)) (Dyad.eqv_trans (Dyad.addOne_congr ih) (Dyad.addOne_eqv_add_one _))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_assoc x (Dyad.ofNat n) Dyad.one) (Dyad.add_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat n 1)))
theorem iterPow_genx_one : ∀ n, Dyad.Eqv ((iterPow genx n).fwd Dyad.one) (Dyad.ofNat (n + 1))
  | 0 => Dyad.eqv_refl _
  | n + 1 => by
    have ih := iterPow_genx_one n; have hge1 : Dyad.Le Dyad.one (Dyad.ofNat (n + 1)) := (Dyad.ofNat_le_iff 1 (n + 1)).mpr (by omega)
    exact Dyad.eqv_trans (genx.congr ih) (Dyad.eqv_trans (genx_of_ge_one hge1) (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.add_ofNat_ofNat (n + 1) 1)))
theorem iterPow_genX_gt_succ : ∀ n x, Dyad.Lt (Dyad.ofNat (n + 1)) x → Dyad.Eqv ((iterPow genX n).fwd x) (Dyad.sub x (Dyad.ofNat n))
  | 0, x, _ => Dyad.eqv_symm (Dyad.sub_zero x)
  | n + 1, x, hx => by
    have ih := iterPow_genX_gt_succ n x (Dyad.lt_trans ((Dyad.ofNat_lt_iff (n + 1) (n + 2)).mpr (by omega)) hx)
    have hgt2 : Dyad.Lt Dyad.two (Dyad.sub x (Dyad.ofNat n)) := (Dyad.add_lt_iff_lt_sub (a := x) (b := Dyad.two) (c := Dyad.ofNat n)).mp ((Dyad.lt_congr (Dyad.eqv_symm (by have := Dyad.add_ofNat_ofNat 2 n; rw [show 2 + n = n + 1 + 1 by omega] at this; exact this))
          (Dyad.eqv_refl x)).mp hx)
    have h1 := Dyad.eqv_trans (genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ih)).mp hgt2)) (Dyad.eqv_trans (Dyad.subOne_congr ih) (Dyad.subOne_eqv_sub_one _))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat n) Dyad.one) (Dyad.sub_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat n 1)))
theorem iterPow_genX_le_two : ∀ c x, Dyad.Le x Dyad.two → Dyad.Eqv ((iterPow genX c).fwd x) (Dyad.scale2 x (-(c : Int)))
  | 0, x, _ => Dyad.eqv_symm (Dyad.scale2_zero x)
  | c + 1, x, hx => by
    have ih := iterPow_genX_le_two c x hx
    have hle2 : Dyad.Le (Dyad.scale2 x (-(c : Int))) Dyad.two := by
      cases c with
      | zero => exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.scale2_zero x)) (Dyad.eqv_refl _)).mp hx
      | succ m =>
        have hn : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl; rw [hn]; unfold Dyad.Le Dyad.two at hx; unfold Dyad.Le Dyad.scale2 Dyad.two; dsimp only at hx ⊢; simp only [Int.pow_zero, Int.mul_one] at hx ⊢
        have hpow : (2 ^ (x.exp + m + 1) : Int) = (2 ^ x.exp : Int) * (2 ^ (m + 1) : Int) := (by rw [show x.exp + m + 1 = x.exp + (m + 1) by omega, Int.pow_add]); have hpx := Dyad.pow2_pos_int x.exp
        have hp : (2 : Int) ≤ (2 ^ (m + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
        have hm := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ 2 * (2 ^ x.exp : Int)); rw [hpow, ← Int.mul_assoc]; omega
    have h1 := Dyad.eqv_trans (genX.congr ih) (Dyad.eqv_trans (genX_of_le_two hle2) (Dyad.half_eqv_scale2_neg1 _)); have h2 := Dyad.scale2_scale2 x (-(c : Int)) (-1); rw [show -(c : Int) + -1 = -((c + 1 : Nat) : Int) by omega] at h2; exact Dyad.eqv_trans h1 h2
/-- Commutativity of powers of `x_0` and `X_0` (`x_0^a ; X_0^b ≈ X_0^b ; x_0^a`)! -/
theorem iterPow_genx_genX_comm : ∀ (a b : Nat) (x : Dyad), Dyad.Eqv ((iterPow genX b).fwd ((iterPow genx a).fwd x)) ((iterPow genx a).fwd ((iterPow genX b).fwd x)) := by
  intro a; induction a with
  | zero => intro _ _; exact Dyad.eqv_refl _
  | succ m ih =>
    intro b; induction b with
    | zero => intro _; exact Dyad.eqv_refl _
    | succ n ihn =>
      intro x
      -- LHS = X^{n+1}(x^{m+1}(x)) = X^n(X(x(x^m(x)))) ≈ X^n(x^m(x))
      -- RHS = x^{m+1}(X^{n+1}(x)) = x^m(x(X(X^n(x)))) ≈ x^m(X^n(x))
      have hL : Dyad.Eqv ((iterPow genX (n + 1)).fwd ((iterPow genx (m + 1)).fwd x)) ((iterPow genX n).fwd ((iterPow genx m).fwd x)) := by
        have h1 : iterPow genX (n + 1) = iterPow genX (1 + n) := (by rw [Nat.add_comm]); rw [h1]; exact Dyad.eqv_trans (iterPow_add genX 1 n _) ((iterPow genX n).congr (genx_genX_cancel _))
      have hR : Dyad.Eqv ((iterPow genx (m + 1)).fwd ((iterPow genX (n + 1)).fwd x)) ((iterPow genx m).fwd ((iterPow genX n).fwd x)) := by
        have h1 : iterPow genx (m + 1) = iterPow genx (1 + m) := (by rw [Nat.add_comm]); rw [h1]; exact Dyad.eqv_trans (iterPow_add genx 1 m _) ((iterPow genx m).congr (genX_genx_cancel _))
      exact Dyad.eqv_trans hL (Dyad.eqv_trans (ih n x) (Dyad.eqv_symm hR))
/-- High-ray affine shift support `BandSupported R Δ f`: `∀ x ≥ R, f(x) = x + Δ`. -/
def BandSupported (R : Nat) (Δ : Int) (f : DyadHomeo) : Prop := ∀ x : Dyad, Dyad.Le (Dyad.ofNat R) x → Dyad.Eqv (f.fwd x) (Dyad.add x (Dyad.ofInt Δ))
/-- Unit-band `FixesGeOne` (`BandSupported 1 0`). -/
def FixesGeOne (f : DyadHomeo) : Prop := BandSupported 1 0 f
/-- Two-sided multi-band support `MultiBandSupported lo R f` on `(lo, R]`. -/
def MultiBandSupported (lo R : Nat) (f : DyadHomeo) : Prop :=
  (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.ofNat lo) → Dyad.Eqv (f.fwd x) x) ∧ BandSupported R 0 f ∧ (∀ x : Dyad, Dyad.Lt (Dyad.ofNat lo) x → Dyad.Le x (Dyad.ofNat R) → Dyad.Lt (Dyad.ofNat lo) (f.fwd x) ∧ Dyad.Le (f.fwd x) (Dyad.ofNat R))
theorem bandSupported_zero_eq_id {R : Nat} {f : DyadHomeo} (h : BandSupported R 0 f) {x : Dyad} (hx : Dyad.Le (Dyad.ofNat R) x) : Dyad.Eqv (f.fwd x) x := Dyad.eqv_trans (h x hx) (Dyad.add_zero x)
theorem bandSupported_comp {R1 R2 R3 : Nat} {Δ1 Δ2 : Int} {f g : DyadHomeo} (hf : BandSupported R1 Δ1 f) (hg : BandSupported R2 Δ2 g) (h1 : R1 ≤ R3) (h2 : (R2 : Int) ≤ (R3 : Int) + Δ1) : BandSupported R3 (Δ1 + Δ2) (comp f g) := by
  intro x hx; have hx1 : Dyad.Le (Dyad.ofNat R1) x := Dyad.le_trans ((Dyad.ofNat_le_iff R1 R3).mpr h1) hx; have hfx := hf x hx1
  have hR2 : Dyad.Le (Dyad.ofNat R2) (Dyad.add x (Dyad.ofInt Δ1)) := by
    unfold Dyad.Le Dyad.ofNat at hx; unfold Dyad.Le Dyad.ofNat Dyad.add Dyad.ofInt; dsimp only at hx ⊢; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hx ⊢; have hm := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Dyad.pow2_pos_int x.exp))
    rw [Int.add_mul] at hm; omega
  have hgfx := hg (f.fwd x) ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp hR2); refine Dyad.eqv_trans hgfx (Dyad.eqv_trans (Dyad.add_congr hfx (Dyad.eqv_refl _)) (Dyad.eqv_trans (Dyad.add_assoc x _ _) (Dyad.add_congr (Dyad.eqv_refl x) ?_)))
  unfold Dyad.Eqv Dyad.add Dyad.ofInt; dsimp only; simp
/-- **EXACT `iterLift` SHIFT LAW (`theorem_lift_bandSupported_shift_exact`)**:
    For ANY `s : Nat` and `f : DyadHomeo`:
    1. `iterLift s f` fixes `(0, s]`, 2. For `x > s`: `(iterLift s f)(x) ≈ f(x - s) + s`, 3. `BandSupported R Δ f → BandSupported (R + s) Δ (iterLift s f)` (`R ≥ 1`), 4. `MultiBandSupported lo R f → MultiBandSupported (lo + s) (R + s) (iterLift s f)`! -/
theorem theorem_lift_bandSupported_shift_exact (s : Nat) (f : DyadHomeo) : (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.ofNat s) → Dyad.Eqv ((iterLift s f).fwd x) x) ∧ (∀ x : Dyad, Dyad.Lt (Dyad.ofNat s) x →
      Dyad.Eqv ((iterLift s f).fwd x) (Dyad.add (f.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s))) ∧
    (∀ (R : Nat) (Δ : Int), 1 ≤ R → BandSupported R Δ f → BandSupported (R + s) Δ (iterLift s f)) ∧ (∀ (lo R : Nat), 1 ≤ R → MultiBandSupported lo R f → MultiBandSupported (lo + s) (R + s) (iterLift s f)) := by
  have h12 : (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.ofNat s) → Dyad.Eqv ((iterLift s f).fwd x) x) ∧ (∀ x, Dyad.Lt (Dyad.ofNat s) x → Dyad.Eqv ((iterLift s f).fwd x) (Dyad.add (f.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s))) := by
    induction s with
    | zero => exact ⟨fun _ hx0 hxle => False.elim (Dyad.not_le_of_lt hx0 hxle), fun x _ => Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_zero _) (f.congr (Dyad.sub_zero x)))⟩
    | succ m ih =>
      constructor
      · intro x hx0 hxle
        cases Dyad.le_or_lt x Dyad.one with
        | inl h1 => exact lift_of_le_one (iterLift m f) h1
        | inr h1 =>
          have hsub0 : Dyad.Lt Dyad.zero (Dyad.subOne x) := (by unfold Dyad.Lt Dyad.one at h1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at h1 ⊢; omega)
          have hsubm : Dyad.Le (Dyad.subOne x) (Dyad.ofNat m) := by
            unfold Dyad.Le Dyad.ofNat at hxle; unfold Dyad.Le Dyad.subOne Dyad.ofNat; dsimp only at hxle ⊢; simp only [Int.pow_zero, Int.mul_one] at hxle ⊢; rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul] at hxle; omega
          have hL := Dyad.eqv_trans (lift_of_gt_one (iterLift m f) h1) (Dyad.addOne_congr (ih.1 _ hsub0 hsubm)); refine Dyad.eqv_trans hL ?_; unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega
      · intro x hgt; have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 1 (m + 1)).mpr (by omega)) hgt
        have hsubm : Dyad.Lt (Dyad.ofNat m) (Dyad.subOne x) := by
          unfold Dyad.Lt Dyad.ofNat at hgt; unfold Dyad.Lt Dyad.ofNat Dyad.subOne; dsimp only at hgt ⊢; simp only [Int.pow_zero, Int.mul_one] at hgt ⊢; rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul] at hgt; omega
        have hL := Dyad.eqv_trans (lift_of_gt_one (iterLift m f) hgt1) (Dyad.addOne_congr (ih.2 _ hsubm))
        have hsubEq : Dyad.Eqv (Dyad.sub (Dyad.subOne x) (Dyad.ofNat m)) (Dyad.sub x (Dyad.ofNat (m + 1))) := Dyad.eqv_trans (Dyad.sub_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl _)) (Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x Dyad.one (Dyad.ofNat m))
              (Dyad.sub_congr (Dyad.eqv_refl x) (by have := Dyad.add_ofNat_ofNat 1 m; rw [Nat.add_comm] at this; exact this)))
        exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.eqv_trans (Dyad.add_assoc _ (Dyad.ofNat m) Dyad.one) (Dyad.add_congr (f.congr hsubEq) (Dyad.add_ofNat_ofNat m 1))))
  have hBand : ∀ (R : Nat) (Δ : Int), 1 ≤ R → BandSupported R Δ f → BandSupported (R + s) Δ (iterLift s f) := by
    intro R Δ hR hB x hx; have hxs : Dyad.Lt (Dyad.ofNat s) x := Dyad.lt_of_lt_of_le ((Dyad.ofNat_lt_iff s (R + s)).mpr (by omega)) hx
    have hsubR : Dyad.Le (Dyad.ofNat R) (Dyad.sub x (Dyad.ofNat s)) := (Dyad.add_le_iff_le_sub (a := x) (b := Dyad.ofNat R) (c := Dyad.ofNat s)).mp ((Dyad.le_congr (Dyad.eqv_symm (Dyad.add_ofNat_ofNat R s)) (Dyad.eqv_refl x)).mp hx)
    have h1 := Dyad.eqv_trans (h12.2 x hxs) (Dyad.add_congr (hB _ hsubR) (Dyad.eqv_refl _))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _)) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _)) (Dyad.add_congr (Dyad.add_sub_cancel x _) (Dyad.eqv_refl _)))))
  refine ⟨h12.1, h12.2, hBand, fun lo R hR hMB => ⟨?_, hBand R 0 hR hMB.2.1, ?_⟩⟩
  · intro x hx0 hxle
    cases Dyad.le_or_lt x (Dyad.ofNat s) with
    | inl hxs => exact h12.1 x hx0 hxs
    | inr hxs =>
      have hsub0 : Dyad.Lt Dyad.zero (Dyad.sub x (Dyad.ofNat s)) := (Dyad.add_lt_iff_lt_sub (a := x) (b := Dyad.zero) (c := Dyad.ofNat s)).mp ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_comm Dyad.zero _) (Dyad.add_zero _))) (Dyad.eqv_refl x)).mp hxs)
      have hsublo : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat lo) := (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat lo) (c := Dyad.ofNat s)).mp ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.add_ofNat_ofNat lo s))).mp hxle)
      exact Dyad.eqv_trans (h12.2 x hxs) (Dyad.eqv_trans (Dyad.add_congr (hMB.1 _ hsub0 hsublo) (Dyad.eqv_refl _)) (Dyad.add_sub_cancel x _))
  · intro x hxlo hxhi; have hxs : Dyad.Lt (Dyad.ofNat s) x := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff s (lo + s)).mpr (by omega)) hxlo; have hL := h12.2 x hxs
    have hsublo : Dyad.Lt (Dyad.ofNat lo) (Dyad.sub x (Dyad.ofNat s)) := (Dyad.add_lt_iff_lt_sub (a := x) (b := Dyad.ofNat lo) (c := Dyad.ofNat s)).mp ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_ofNat_ofNat lo s)) (Dyad.eqv_refl x)).mp hxlo)
    have hsubhi : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat R) := (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat R) (c := Dyad.ofNat s)).mp ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.add_ofNat_ofNat R s))).mp hxhi)
    have hf := hMB.2.2 _ hsublo hsubhi
    have h1 : Dyad.Lt (Dyad.ofNat (lo + s)) (Dyad.add (f.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s)) := (Dyad.lt_congr (Dyad.add_ofNat_ofNat lo s) (Dyad.eqv_refl _)).mp
        ((Dyad.add_lt_iff_lt_sub (a := Dyad.add _ (Dyad.ofNat s)) (b := Dyad.ofNat lo) (c := Dyad.ofNat s)).mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hf.1))
    have h2 : Dyad.Le (Dyad.add (f.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s)) (Dyad.ofNat (R + s)) := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_ofNat_ofNat R s)).mp
        ((Dyad.le_add_iff_sub_le (a := Dyad.add _ (Dyad.ofNat s)) (b := Dyad.ofNat R) (c := Dyad.ofNat s)).mpr ((Dyad.le_congr (Dyad.eqv_symm (Dyad.sub_add_cancel _ _)) (Dyad.eqv_refl _)).mp hf.2))
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hL)).mp h1, (Dyad.le_congr (Dyad.eqv_symm hL) (Dyad.eqv_refl _)).mp h2⟩

end DyadHomeo
/-- Slot-shift / seam conjugation `slotConj δ G = X_0^δ ; G ; x_0^δ` and zero-band conjugation `zeroConj c G = x_0^c ; G ; X_0^c`. -/
def slotConj (δ : Nat) (G : DyadHomeo) : DyadHomeo := DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genX δ) (DyadHomeo.iterPow DyadHomeo.genx δ) G
def zeroConj (c : Nat) (G : DyadHomeo) : DyadHomeo := DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genx c) (DyadHomeo.iterPow DyadHomeo.genX c) G
/-- **EXACT `X^m`-CONJUGATE SEAM-STRADDLING ALGEBRA (`seamConj`)**:
    `seamConj m G := X_0^m ; G ; x_0^m` commutes identically with BOTH `zeroConj c` AND `comp`, resolving Track `69G2` Breakers 1-3 (`Strad2_OpenBox`, `Strad3_Casc`, `Strad3_Dbl_C3`)! -/
abbrev seamConj (m : Nat) (G : DyadHomeo) : DyadHomeo := slotConj m G
theorem seamConj_comp (m : Nat) (A B : DyadHomeo) (x : Dyad) : Dyad.Eqv ((DyadHomeo.comp (seamConj m A) (seamConj m B)).fwd x) ((seamConj m (DyadHomeo.comp A B)).fwd x) := by
  unfold seamConj slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only; exact (DyadHomeo.iterPow DyadHomeo.genx m).congr (B.congr (DyadHomeo.iterPow_genx_genX_cancel m (A.fwd ((DyadHomeo.iterPow DyadHomeo.genX m).fwd x))))
theorem zeroConj_seamConj_comm (c m : Nat) (G : DyadHomeo) (x : Dyad) : Dyad.Eqv ((zeroConj c (seamConj m G)).fwd x) ((seamConj m (zeroConj c G)).fwd x) := by
  unfold zeroConj seamConj slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only; have hIn := DyadHomeo.iterPow_genx_genX_comm c m x; have hMid := G.congr hIn
  have hOut := DyadHomeo.iterPow_genx_genX_comm m c (G.fwd ((DyadHomeo.iterPow DyadHomeo.genx c).fwd ((DyadHomeo.iterPow DyadHomeo.genX m).fwd x))); exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX c).congr ((DyadHomeo.iterPow DyadHomeo.genx m).congr hMid)) hOut
theorem slotConj_eq_iterLift_of_lo_ge_one (lo R δ : Nat) (hlo1 : 1 ≤ lo) (hloR : lo ≤ R) (G : DyadHomeo) (hG : DyadHomeo.MultiBandSupported lo R G) : ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Eqv ((slotConj δ G).fwd x) ((DyadHomeo.iterLift δ G).fwd x) := by
  intro x hx0; have hLift := DyadHomeo.theorem_lift_bandSupported_shift_exact δ G
  cases Dyad.le_or_lt x (Dyad.ofNat (δ + 1)) with
  | inl hxd1 =>
    have hX_d1 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX δ).fwd (Dyad.ofNat (δ + 1))) Dyad.one := Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX δ).congr (Dyad.eqv_symm (DyadHomeo.iterPow_genx_one δ))) (DyadHomeo.iterPow_genx_genX_cancel δ Dyad.one)
    have hXle1 : Dyad.Le ((DyadHomeo.iterPow DyadHomeo.genX δ).fwd x) Dyad.one := by
      cases Dyad.le_or_lt (Dyad.ofNat (δ + 1)) x with
      | inl hge => exact Dyad.le_of_eqv (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX δ).congr (Dyad.eqv_of_le_of_le hxd1 hge)) hX_d1)
      | inr hlt => exact Dyad.le_trans (Dyad.le_of_lt (DyadHomeo.iterPow_genX_monoLt δ hlt)) (Dyad.le_of_eqv hX_d1)
    have hXgt0 : Dyad.Lt Dyad.zero ((DyadHomeo.iterPow DyadHomeo.genX δ).fwd x) := by
      have hX0 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX δ).fwd Dyad.zero) Dyad.zero := Dyad.eqv_trans (DyadHomeo.iterPow_genX_le_two δ Dyad.zero (by unfold Dyad.Le Dyad.zero Dyad.two; decide))
          (by cases h : (-(δ : Int)) <;> (unfold Dyad.Eqv Dyad.scale2 Dyad.zero; simp))
      exact (Dyad.lt_congr hX0 (Dyad.eqv_refl _)).mp (DyadHomeo.iterPow_genX_monoLt δ hx0)
    have hGid := hG.1 _ hXgt0 (Dyad.le_trans hXle1 ((Dyad.ofNat_le_iff 1 lo).mpr hlo1)); have hLHS : Dyad.Eqv ((slotConj δ G).fwd x) x := Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx δ).congr hGid) (DyadHomeo.iterPow_genX_genx_cancel δ x)
    have hMB := hLift.2.2.2 lo R (by omega) hG; exact Dyad.eqv_trans hLHS (Dyad.eqv_symm (hMB.1 x hx0 (Dyad.le_trans hxd1 ((Dyad.ofNat_le_iff (δ + 1) (lo + δ)).mpr (by omega)))))
  | inr hxd1 =>
    have hX := DyadHomeo.iterPow_genX_gt_succ δ x hxd1
    have hsub1 : Dyad.Lt Dyad.one (Dyad.sub x (Dyad.ofNat δ)) := (Dyad.add_lt_iff_lt_sub (a := x) (b := Dyad.one) (c := Dyad.ofNat δ)).mp
        ((Dyad.lt_congr (Dyad.eqv_symm (by have := Dyad.add_ofNat_ofNat 1 δ; rw [Nat.add_comm] at this; exact this)) (Dyad.eqv_refl x)).mp hxd1)
    have hGgt1 : Dyad.Lt Dyad.one (G.fwd (Dyad.sub x (Dyad.ofNat δ))) := by
      cases Dyad.le_or_lt (Dyad.sub x (Dyad.ofNat δ)) (Dyad.ofNat lo) with
      | inl hlelo => have h0 : Dyad.Lt Dyad.zero (Dyad.sub x (Dyad.ofNat δ)) := Dyad.lt_trans (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) hsub1; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hG.1 _ h0 hlelo))).mp hsub1
      | inr hgtlo =>
        cases Dyad.le_or_lt (Dyad.sub x (Dyad.ofNat δ)) (Dyad.ofNat R) with
        | inl hleR => exact Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 1 lo).mpr hlo1) (hG.2.2 _ hgtlo hleR).1
        | inr hgtR => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.bandSupported_zero_eq_id hG.2.1 (Dyad.le_of_lt hgtR)))).mp hsub1
    have hGeq := G.congr hX
    have hLHS : Dyad.Eqv ((slotConj δ G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat δ))) (Dyad.ofNat δ)) := Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one δ _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hGeq)).mp hGgt1)) (Dyad.add_congr hGeq (Dyad.eqv_refl _))
    exact Dyad.eqv_trans hLHS (Dyad.eqv_symm (hLift.2.1 x (Dyad.lt_trans ((Dyad.ofNat_lt_iff δ (δ + 1)).mpr (by omega)) hxd1)))
theorem disjMultiBand_routing_exact (loA RA loB RB : Nat) (hAord : loA ≤ RA) (hDisj : RA ≤ loB) (hBord : loB ≤ RB) (A B : DyadHomeo) (hA : DyadHomeo.MultiBandSupported loA RA A) (hB : DyadHomeo.MultiBandSupported loB RB B) :
    let C := DyadHomeo.comp A B
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.ofNat loA) → Dyad.Eqv (C.fwd x) x) ∧ (∀ x, Dyad.Lt (Dyad.ofNat loA) x → Dyad.Le x (Dyad.ofNat RA) → Dyad.Eqv (C.fwd x) (A.fwd x)) ∧ (∀ x, Dyad.Lt (Dyad.ofNat RA) x → Dyad.Le x (Dyad.ofNat loB) → Dyad.Eqv (C.fwd x) x) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat loB) x → Dyad.Le x (Dyad.ofNat RB) → Dyad.Eqv (C.fwd x) (B.fwd x)) ∧ DyadHomeo.BandSupported RB 0 C ∧ DyadHomeo.MultiBandSupported loA RB C := by
  dsimp only
  have hL0 : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.ofNat loA) → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) x := by
    intro x hx0 hxle; have hAx := hA.1 x hx0 hxle; exact Dyad.eqv_trans (hB.1 _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hAx)).mp hx0) (Dyad.le_trans (Dyad.le_of_eqv hAx) (Dyad.le_trans hxle ((Dyad.ofNat_le_iff loA loB).mpr (by omega))))) hAx
  have hInA : ∀ x, Dyad.Lt (Dyad.ofNat loA) x → Dyad.Le x (Dyad.ofNat RA) → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) (A.fwd x) := by
    intro x hlo hhi; have hAx := hA.2.2 x hlo hhi; exact hB.1 (A.fwd x) (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 0 loA).mpr (Nat.zero_le _)) hAx.1) (Dyad.le_trans hAx.2 ((Dyad.ofNat_le_iff RA loB).mpr hDisj))
  have hGap : ∀ x, Dyad.Lt (Dyad.ofNat RA) x → Dyad.Le x (Dyad.ofNat loB) → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) x := by
    intro x hlo hhi; have hAx := DyadHomeo.bandSupported_zero_eq_id hA.2.1 (Dyad.le_of_lt hlo); have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 0 RA).mpr (Nat.zero_le _)) hlo
    exact Dyad.eqv_trans (hB.1 _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hAx)).mp hx0) (Dyad.le_trans (Dyad.le_of_eqv hAx) hhi)) hAx
  have hInB : ∀ x, Dyad.Lt (Dyad.ofNat loB) x → Dyad.Le x (Dyad.ofNat RB) → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) (B.fwd x) := by
    intro x hlo _; exact B.congr (DyadHomeo.bandSupported_zero_eq_id hA.2.1 (Dyad.le_trans ((Dyad.ofNat_le_iff RA loB).mpr hDisj) (Dyad.le_of_lt hlo)))
  have hBand : DyadHomeo.BandSupported RB 0 (DyadHomeo.comp A B) := by have h := DyadHomeo.bandSupported_comp (R3 := RB) hA.2.1 hB.2.1 (by omega) (by omega); simpa using h
  refine ⟨hL0, hInA, hGap, hInB, hBand, hL0, hBand, fun x hlo hhi => ?_⟩
  cases Dyad.le_or_lt x (Dyad.ofNat RA) with
  | inl hleA => have heq := hInA x hlo hleA; have hAx := hA.2.2 x hlo hleA; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hAx.1, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (Dyad.le_trans hAx.2 ((Dyad.ofNat_le_iff RA RB).mpr (by omega)))⟩
  | inr hgtA =>
    cases Dyad.le_or_lt x (Dyad.ofNat loB) with
    | inl hleB => have heq := hGap x hgtA hleB; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hlo, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hhi⟩
    | inr hgtB =>
      have heq := hInB x hgtB hhi; have hBx := hB.2.2 x hgtB hhi; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff loA loB).mpr (by omega)) hBx.1), (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hBx.2⟩

/-! ### Part 1.4: Exact Free-Group Word Cancellation Engine (`fgReduce`) -/
/-- Free-group generator token (`true` = `x_0`, `false` = `X_0`). -/
abbrev FGWord := List Bool
def evalFG : FGWord → DyadHomeo
  | [] => DyadHomeo.id | b :: rest => DyadHomeo.comp (if b then DyadHomeo.genx else DyadHomeo.genX) (evalFG rest)
def fgPush (b : Bool) : FGWord → FGWord
  | [] => [b] | c :: rest => if b != c then rest else b :: c :: rest
def fgReduceAux : FGWord → FGWord → FGWord
  | [], acc => acc.reverse | b :: rest, acc => fgReduceAux rest (fgPush b acc)
def fgReduce (w : FGWord) : FGWord := fgReduceAux w []
theorem evalFG_append (w1 w2 : FGWord) (x : Dyad) : Dyad.Eqv ((evalFG (w1 ++ w2)).fwd x) ((evalFG w2).fwd ((evalFG w1).fwd x)) := by
  induction w1 generalizing x with
  | nil => exact Dyad.eqv_refl _ | cons b rest ih => exact ih _
theorem evalFG_fgPush_rev (b : Bool) (acc : FGWord) (x : Dyad) : Dyad.Eqv ((evalFG (fgPush b acc).reverse).fwd x) ((evalFG (acc.reverse ++ [b])).fwd x) := by
  cases acc with
  | nil => exact Dyad.eqv_refl _
  | cons c rest =>
    unfold fgPush
    cases b <;> cases c <;> simp only [bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, Bool.true_eq_false, ↓reduceIte, List.reverse_cons, List.append_assoc]
    · exact Dyad.eqv_refl _
    · have h1 := evalFG_append rest.reverse [true, false] x; have h2 : Dyad.Eqv ((evalFG [true, false]).fwd ((evalFG rest.reverse).fwd x)) ((evalFG rest.reverse).fwd x) := DyadHomeo.genx_genX_cancel _; exact Dyad.eqv_symm (Dyad.eqv_trans h1 h2)
    · have h1 := evalFG_append rest.reverse [false, true] x; have h2 : Dyad.Eqv ((evalFG [false, true]).fwd ((evalFG rest.reverse).fwd x)) ((evalFG rest.reverse).fwd x) := DyadHomeo.genX_genx_cancel _; exact Dyad.eqv_symm (Dyad.eqv_trans h1 h2)
    · exact Dyad.eqv_refl _
theorem fgReduceAux_sound : ∀ (w acc : FGWord) (x : Dyad), Dyad.Eqv ((evalFG (fgReduceAux w acc)).fwd x) ((evalFG (acc.reverse ++ w)).fwd x)
  | [], acc, _ => by simp [fgReduceAux]; exact Dyad.eqv_refl _
  | b :: rest, acc, x => by
    unfold fgReduceAux; have h1 := fgReduceAux_sound rest (fgPush b acc) x; have h2 := evalFG_append (fgPush b acc).reverse rest x; have h3 := (evalFG rest).congr (evalFG_fgPush_rev b acc x); have h4 := Dyad.eqv_symm (evalFG_append (acc.reverse ++ [b]) rest x)
    have h5 : (acc.reverse ++ [b]) ++ rest = acc.reverse ++ (b :: rest) := (by simp [List.append_assoc]); rw [h5] at h4; exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4))
/-- **EXACT FREE-GROUP CANCELLATION SOUNDNESS**: `evalFG (fgReduce w) ≈ evalFG w` unconditionally! -/
theorem fgReduce_sound (w : FGWord) (x : Dyad) : Dyad.Eqv ((evalFG (fgReduce w)).fwd x) ((evalFG w).fwd x) := fgReduceAux_sound w [] x
theorem fgReduce_cancel_pow (n : Nat) : fgReduce (List.replicate n true ++ List.replicate n false) = [] := by
  have hPushT : ∀ m k rest, fgReduceAux (List.replicate m true ++ rest) (List.replicate k true) = fgReduceAux rest (List.replicate (m + k) true) := by
    intro m; induction m with
    | zero => intro k rest; simp
    | succ r ih =>
      intro k rest; have hcons : List.replicate (r + 1) true ++ rest = true :: (List.replicate r true ++ rest) := rfl; rw [hcons]; conv => lhs; unfold fgReduceAux
      have hp : fgPush true (List.replicate k true) = List.replicate (k + 1) true := by cases k with | zero => rfl | succ _ => rfl
      rw [hp, ih (k + 1) rest, show r + (k + 1) = r + 1 + k by omega]
  have hPopF : ∀ m k, fgReduceAux (List.replicate m false) (List.replicate (m + k) true) = List.replicate k true := by
    intro m; induction m with
    | zero => intro k; simp [fgReduceAux, List.reverse_replicate] | succ r ih => intro k; rw [show r + 1 + k = (r + k) + 1 by omega, List.replicate_succ, List.replicate_succ]; unfold fgReduceAux fgPush; dsimp only; exact ih k
  unfold fgReduce; have h1 := hPushT n 0 (List.replicate n false); have h2 := hPopF n 0; simp only [Nat.add_zero] at h1 h2; exact h1.trans h2

/-! ### Part 1.5: Concrete Base Bumps from ONE Primitive (`bumpPos`):
    `unitBump0` (`(1/8, 1/2]`), `unitBump1` (`(1/4, 1]`), `unitBump2`, `openBoxGate` (`(2, 4]`), AND Seam-Straddling `seamBump2 = X_0^2 ; unitBump0 ; x_0^2` (`(1/2, 2]`, crosses `x = 1`!) -/
def germStep (c : Dyad) (s : Int) (u : Dyad) : Dyad := Dyad.sub c (Dyad.scale2 (Dyad.sub c u) s)
theorem germStep_congr (c : Dyad) (s : Int) {u v : Dyad} (h : Dyad.Eqv u v) : Dyad.Eqv (germStep c s u) (germStep c s v) := Dyad.sub_congr (Dyad.eqv_refl c) (Dyad.scale2_congr s (Dyad.sub_congr (Dyad.eqv_refl c) h))
/-- Primitive base bump `bumpPos = lift (genx ; lift genX)`, supported in `(1, 3]`. -/
def bumpPos : DyadHomeo := DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX))
/-- `CascUTLC_BF` unit-band bump `unitBump0 = x_0^3 ; bumpPos ; X_0^3`, supported in `(1/8, 1/2]`. -/
def unitBump0 : DyadHomeo := zeroConj 3 bumpPos
/-- `ThueMorse` unit-band bump #1 `unitBump1 = x_0^2 ; bumpPos ; X_0^2`, supported in `(1/4, 1]`. -/
def unitBump1 : DyadHomeo := zeroConj 2 bumpPos
/-- `ThueMorse` unit-band bump #2 `unitBump2 = unitBump1 ; unitBump1`, supported in `(1/4, 1]`. -/
def unitBump2 : DyadHomeo := DyadHomeo.comp unitBump1 unitBump1
/-- `OpenBoxLiftTower` non-unit `R = 4` bump `openBoxGate = lift bumpPos`, supported in `(2, 4]`, `¬ FixesGeOne`. -/
def openBoxGate : DyadHomeo := DyadHomeo.lift bumpPos
/-- **`69G2` Seam-Straddling Bump `seamBump2 = X_0^2 ; unitBump0 ; x_0^2`**, supported in `(1/2, 2]`:
    crosses the `slot 0 / slot 1` seam (`seamBump2(7/8) = 5/4`, `seamBump2(3/2) = 7/4`), provably `¬ FixesGeOne` AND `∀ R, ¬ MultiBandSupported 1 R seamBump2`! -/
def seamBump2 : DyadHomeo := seamConj 2 unitBump0
/-- Pure proof-free computational forward maps (definitionally equal to `.fwd`, zero proof fields in kernel!). -/
def genxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def genXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))
def iterFwd (f : Dyad → Dyad) : Nat → Dyad → Dyad | 0, x => x | n + 1, x => f (iterFwd f n x)
def bumpPosFwd (x : Dyad) : Dyad := liftFwd (fun u => liftFwd genXFwd (genxFwd u)) x
def unitBump0Fwd (x : Dyad) : Dyad := iterFwd genXFwd 3 (bumpPosFwd (iterFwd genxFwd 3 x))
def unitBump1Fwd (x : Dyad) : Dyad := iterFwd genXFwd 2 (bumpPosFwd (iterFwd genxFwd 2 x))
def unitBump2Fwd (x : Dyad) : Dyad := unitBump1Fwd (unitBump1Fwd x)
def openBoxGateFwd (x : Dyad) : Dyad := liftFwd bumpPosFwd x
def seamBump2Fwd (x : Dyad) : Dyad := iterFwd genxFwd 2 (unitBump0Fwd (iterFwd genXFwd 2 x))
theorem iterFwd_eq_iterPow (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ x, f x = h.fwd x) : ∀ n x, iterFwd f n x = (DyadHomeo.iterPow h n).fwd x
  | 0, _ => rfl
  | n + 1, x => by unfold iterFwd DyadHomeo.iterPow DyadHomeo.comp; dsimp only; rw [hf, iterFwd_eq_iterPow h f hf n x]
theorem seamBump2Fwd_eq (x : Dyad) : seamBump2Fwd x = seamBump2.fwd x := by
  unfold seamBump2Fwd unitBump0Fwd seamBump2 unitBump0 seamConj slotConj zeroConj DyadHomeo.conj DyadHomeo.comp; dsimp only; have hx := iterFwd_eq_iterPow DyadHomeo.genx genxFwd (fun _ => rfl); have hX := iterFwd_eq_iterPow DyadHomeo.genX genXFwd (fun _ => rfl)
  rw [hx 2, hX 3, hx 3, hX 2]; rfl
theorem bumpPos_on_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (bumpPos.fwd x) x := DyadHomeo.lift_of_le_one _ h
theorem bumpPos_on_1_to_3half {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x ⟨3, 1⟩) : Dyad.Eqv (bumpPos.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.one) := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hlo
  have hsub_le_half : Dyad.Le (Dyad.subOne x) ⟨1, 1⟩ := (by unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.subOne; dsimp only at hhi ⊢; rw [Int.sub_mul, Dyad.int_pow2_one]; rw [Dyad.int_pow2_one] at hhi; omega)
  have hgx := DyadHomeo.genx_of_le_one (Dyad.le_trans hsub_le_half (by unfold Dyad.Le Dyad.one; decide))
  have hdbl_le1 : Dyad.Le (DyadHomeo.genx.fwd (Dyad.subOne x)) Dyad.one := Dyad.le_trans (Dyad.le_of_eqv hgx) (by
      unfold Dyad.Le at hsub_le_half; unfold Dyad.Le Dyad.dbl Dyad.one; dsimp only at hsub_le_half ⊢
      rw [Dyad.int_pow2_one] at hsub_le_half; omega)
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.lift_of_le_one _ hdbl_le1) hgx)); refine Dyad.eqv_trans h2 ?_
  unfold Dyad.Eqv Dyad.addOne Dyad.dbl Dyad.subOne Dyad.sub Dyad.one; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; congr 1; omega
theorem bumpPos_on_3half_to_2 {x : Dyad} (hlo : Dyad.Lt ⟨3, 1⟩ x) (hhi : Dyad.Le x Dyad.two) : Dyad.Eqv (bumpPos.fwd x) (Dyad.add x ⟨1, 1⟩) := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hlo)
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one := (by unfold Dyad.Le Dyad.two at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega); have hgx := DyadHomeo.genx_of_le_one hsub_le1
  have hdbl_gt1 : Dyad.Lt Dyad.one (Dyad.dbl (Dyad.subOne x)) := (by unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.one Dyad.dbl Dyad.subOne; dsimp only at hlo ⊢; rw [Dyad.int_pow2_one] at hlo; omega)
  have hdbl_le2 : Dyad.Le (Dyad.dbl (Dyad.subOne x)) Dyad.two := (by unfold Dyad.Le Dyad.one at hsub_le1; unfold Dyad.Le Dyad.two Dyad.dbl; dsimp only at hsub_le1 ⊢; omega)
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx)).mp hdbl_gt1)
  have hsub_le2' : Dyad.Le (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) Dyad.two := by
    have hle2 := (Dyad.le_congr (Dyad.eqv_symm hgx) (Dyad.eqv_refl _)).mp hdbl_le2; let z := DyadHomeo.genx.fwd (Dyad.subOne x); change Dyad.Le z Dyad.two at hle2; change Dyad.Le (Dyad.subOne z) Dyad.two
    unfold Dyad.Le Dyad.two at hle2; unfold Dyad.Le Dyad.subOne Dyad.two; dsimp only at hle2 ⊢; have := Dyad.pow2_pos_int z.exp; omega
  have hgX := DyadHomeo.genX_of_le_two hsub_le2'; have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.half_congr (Dyad.subOne_congr hgx)))))); refine Dyad.eqv_trans h2 ?_
  unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.dbl Dyad.add; dsimp only; rw [Nat.add_comm x.exp 1, Int.pow_add, Dyad.int_pow2_one]; congr 1; omega
theorem bumpPos_on_2_to_3 {x : Dyad} (hlo : Dyad.Lt Dyad.two x) (hhi : Dyad.Le x Dyad.three) : Dyad.Eqv (bumpPos.fwd x) (germStep Dyad.three (-1) x) := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hlo)
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := (by unfold Dyad.Lt Dyad.two at hlo; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hlo ⊢; omega)
  have hsub_le2 : Dyad.Le (Dyad.subOne x) Dyad.two := (by unfold Dyad.Le Dyad.three at hhi; unfold Dyad.Le Dyad.subOne Dyad.two; dsimp only at hhi ⊢; omega); have hgx := DyadHomeo.genx_of_gt_one hsub_gt1
  have hgx_gt1 : Dyad.Lt Dyad.one (DyadHomeo.genx.fwd (Dyad.subOne x)) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx)).mp (by
      unfold Dyad.Lt Dyad.one at hsub_gt1; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hsub_gt1 ⊢
      have := Dyad.pow2_pos_int (Dyad.subOne x).exp; omega)
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX hgx_gt1
  have hcancel : Dyad.Eqv (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) (Dyad.subOne x) := Dyad.eqv_trans (Dyad.subOne_congr hgx) (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel])
  have hgX := DyadHomeo.genX_of_le_two ((Dyad.le_congr (Dyad.eqv_symm hcancel) (Dyad.eqv_refl _)).mp hsub_le2); have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.half_congr (Dyad.subOne_congr hgx))))))
  refine Dyad.eqv_trans h2 ?_
  have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega
theorem bumpPos_on_ge_3 {x : Dyad} (hlo : Dyad.Le Dyad.three x) : Dyad.Eqv (bumpPos.fwd x) x := by
  cases Dyad.le_or_lt x Dyad.three with
  | inl hle3 =>
    have heq3 := Dyad.eqv_of_le_of_le hle3 hlo; have h1 := bumpPos_on_2_to_3 ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq3)).mp (by unfold Dyad.Lt Dyad.two Dyad.three; decide)) hle3
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (germStep_congr _ _ heq3) (Dyad.eqv_trans (by unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2; decide) (Dyad.eqv_symm heq3)))
  | inr hgt3 =>
    unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.three; decide) hgt3)
    have hsub_gt2 : Dyad.Lt Dyad.two (Dyad.subOne x) := (by unfold Dyad.Lt Dyad.three at hgt3; unfold Dyad.Lt Dyad.subOne Dyad.two; dsimp only at hgt3 ⊢; omega)
    have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hsub_gt2; have hgx := DyadHomeo.genx_of_gt_one hsub_gt1
    have hgx_gt1 : Dyad.Lt Dyad.one (DyadHomeo.genx.fwd (Dyad.subOne x)) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx)).mp (by
        unfold Dyad.Lt Dyad.one at hsub_gt1; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hsub_gt1 ⊢
        have := Dyad.pow2_pos_int (Dyad.subOne x).exp; omega)
    have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX hgx_gt1
    have hcancel : Dyad.Eqv (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) (Dyad.subOne x) := Dyad.eqv_trans (Dyad.subOne_congr hgx) (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel])
    have hgX := DyadHomeo.genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hcancel)).mp hsub_gt2); have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.subOne_congr hcancel)))))
    refine Dyad.eqv_trans h2 ?_; unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega
theorem bumpPos_multiBand : DyadHomeo.MultiBandSupported 1 3 bumpPos := by
  refine ⟨fun _ _ hle => bumpPos_on_le_one hle, fun y hy => Dyad.eqv_trans (bumpPos_on_ge_3 hy) (Dyad.eqv_symm (Dyad.add_zero y)), fun u hlo hhi => ?_⟩
  have hpos := Dyad.pow2_pos_int u.exp
  cases Dyad.le_or_lt u ⟨3, 1⟩ with
  | inl h32 =>
    have heq := bumpPos_on_1_to_3half hlo h32
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by
             unfold Dyad.Lt Dyad.ofNat at hlo; unfold Dyad.Lt Dyad.ofNat Dyad.sub Dyad.dbl Dyad.one; dsimp only at hlo ⊢; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul] at hlo ⊢; omega),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by
             unfold Dyad.Le at h32; unfold Dyad.Le Dyad.ofNat Dyad.sub Dyad.dbl Dyad.one; dsimp only at h32 ⊢; rw [Dyad.int_pow2_one] at h32; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul] at h32 ⊢; omega)⟩
  | inr h32 =>
    cases Dyad.le_or_lt u Dyad.two with
    | inl h2 =>
      have heq := bumpPos_on_3half_to_2 h32 h2
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by
               unfold Dyad.Lt Dyad.ofNat at hlo; unfold Dyad.Lt Dyad.ofNat Dyad.add; dsimp only at hlo ⊢; rw [Int.pow_add, Dyad.int_pow2_one]; simp only [Int.pow_zero, Int.mul_one] at hlo ⊢; omega),
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by
               unfold Dyad.Le Dyad.two at h2; unfold Dyad.Le Dyad.ofNat Dyad.add; dsimp only at h2 ⊢; rw [Int.pow_add, Dyad.int_pow2_one]; simp only [Int.pow_zero, Int.mul_one] at h2 ⊢; omega)⟩
    | inr h2 =>
      have heq := bumpPos_on_2_to_3 h2 hhi; have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by
               rw [hn1]; unfold Dyad.Lt Dyad.two at h2; unfold Dyad.Lt Dyad.ofNat germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at h2 ⊢; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ] at h2 ⊢; omega),
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by
               rw [hn1]; unfold Dyad.Le Dyad.ofNat at hhi; unfold Dyad.Le Dyad.ofNat germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at hhi ⊢; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ] at hhi ⊢; omega)⟩
theorem openBoxGate_multiBand : DyadHomeo.MultiBandSupported 2 4 openBoxGate := (DyadHomeo.theorem_lift_bandSupported_shift_exact 1 bumpPos).2.2.2 1 3 (by omega) bumpPos_multiBand
theorem openBoxGate_on_3_to_4 {x : Dyad} (hlo : Dyad.Lt Dyad.three x) (hhi : Dyad.Le x Dyad.four) : Dyad.Eqv (openBoxGate.fwd x) (germStep Dyad.four (-1) x) := by
  have hL := DyadHomeo.lift_of_gt_one bumpPos (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.three; decide) hlo); have hsub2 : Dyad.Lt Dyad.two (Dyad.subOne x) := (by unfold Dyad.Lt Dyad.three at hlo; unfold Dyad.Lt Dyad.two Dyad.subOne; dsimp only at hlo ⊢; omega)
  have hsub3 : Dyad.Le (Dyad.subOne x) Dyad.three := (by unfold Dyad.Le Dyad.four at hhi; unfold Dyad.Le Dyad.three Dyad.subOne; dsimp only at hhi ⊢; omega); refine Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.addOne_congr (bumpPos_on_2_to_3 hsub2 hsub3)) ?_)
  have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; unfold Dyad.Eqv Dyad.addOne germStep Dyad.three Dyad.four Dyad.subOne Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega
theorem openBoxGate_not_fixesGeOne : ¬ DyadHomeo.FixesGeOne openBoxGate := by
  intro hfix; have h1 := DyadHomeo.bandSupported_zero_eq_id hfix (x := ⟨7, 1⟩) (by unfold Dyad.Le Dyad.ofNat; decide); have h2 := openBoxGate_on_3_to_4 (x := ⟨7, 1⟩) (by unfold Dyad.Lt Dyad.three; decide) (by unfold Dyad.Le Dyad.four; decide)
  have h3 := Dyad.eqv_trans (Dyad.eqv_symm h2) h1; unfold Dyad.Eqv germStep Dyad.four Dyad.sub Dyad.scale2 at h3; exact absurd h3 (by decide)
theorem seamBump2_eqv_zeroConj1 (x : Dyad) : Dyad.Eqv (seamBump2.fwd x) ((zeroConj 1 bumpPos).fwd x) := by
  unfold seamBump2 unitBump0 seamConj slotConj zeroConj DyadHomeo.conj DyadHomeo.comp; dsimp only
  have hIn : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 3).fwd ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd x)) (DyadHomeo.genx.fwd x) := by
    have h1 := DyadHomeo.iterPow_add DyadHomeo.genx 2 1 ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd x); exact Dyad.eqv_trans h1 (DyadHomeo.genx.congr (DyadHomeo.iterPow_genX_genx_cancel 2 x))
  have hOut : ∀ y, Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd ((DyadHomeo.iterPow DyadHomeo.genX 3).fwd y)) (DyadHomeo.genX.fwd y) := fun y => by
    have h1 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX 3).fwd y) ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd (DyadHomeo.genX.fwd y)) := by have := DyadHomeo.iterPow_add DyadHomeo.genX 1 2 y; exact this
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx 2).congr h1) (DyadHomeo.iterPow_genX_genx_cancel 2 (DyadHomeo.genX.fwd y))
  exact Dyad.eqv_trans (hOut _) (DyadHomeo.genX.congr (bumpPos.congr hIn))
/-- **`seamBump2` LITERALLY CROSSES THE `slot 0 / slot 1` SEAM**: `7/8 ↦ 5/4` AND `3/2 ↦ 7/4`,
    so `¬ FixesGeOne seamBump2` AND `∀ R, ¬ MultiBandSupported 1 R seamBump2` (breaking plain Highway #6)! -/
theorem seamBump2_crosses_slot0_slot1_seam : Dyad.Eqv (seamBump2.fwd ⟨7, 3⟩) ⟨5, 2⟩ ∧ Dyad.Eqv (seamBump2.fwd ⟨3, 1⟩) ⟨7, 2⟩ ∧ ¬ DyadHomeo.FixesGeOne seamBump2 ∧ (∀ R, ¬ DyadHomeo.MultiBandSupported 1 R seamBump2) := by
  have h78 : Dyad.Eqv (seamBump2.fwd ⟨7, 3⟩) ⟨5, 2⟩ := Dyad.eqv_trans (seamBump2_eqv_zeroConj1 ⟨7, 3⟩) (by unfold zeroConj DyadHomeo.conj DyadHomeo.comp DyadHomeo.iterPow bumpPos DyadHomeo.lift DyadHomeo.genx DyadHomeo.genX Dyad.Eqv; decide)
  have h32 : Dyad.Eqv (seamBump2.fwd ⟨3, 1⟩) ⟨7, 2⟩ := Dyad.eqv_trans (seamBump2_eqv_zeroConj1 ⟨3, 1⟩) (by unfold zeroConj DyadHomeo.conj DyadHomeo.comp DyadHomeo.iterPow bumpPos DyadHomeo.lift DyadHomeo.genx DyadHomeo.genX Dyad.Eqv; decide); refine ⟨h78, h32, ?_, ?_⟩
  · intro hfix; have h1 := DyadHomeo.bandSupported_zero_eq_id hfix (x := ⟨3, 1⟩) (by unfold Dyad.Le Dyad.ofNat; decide); have hc := Dyad.eqv_trans (Dyad.eqv_symm h32) h1; unfold Dyad.Eqv at hc; exact absurd hc (by decide)
  · intro R hMB; have h1 := hMB.1 ⟨7, 3⟩ (by unfold Dyad.Lt Dyad.zero; decide) (by unfold Dyad.Le Dyad.ofNat; decide); have hc := Dyad.eqv_trans (Dyad.eqv_symm h78) h1; unfold Dyad.Eqv at hc; exact absurd hc (by decide)

-- =============================================================================
-- SECTION 2: LAYER 1A — UNIFIED `JumpPowDetLC` (`O(log |D|)` Boundary Ops,
--            `O(1)` Same-Base `Pow` LCP, `O(|D| log |D|)` Jump Tables, &
--            Degree-2 `JumpPow` RAM Budgets)
-- =============================================================================
/-- Repeat symbol `b` `n` times and repeat list `s` `n` times. -/
def repeatSym (b : Bool) : Nat → List Bool
  | 0 => [] | n + 1 => b :: repeatSym b n
def repeatList : Nat → List Bool → List Bool
  | 0, _ => [] | n + 1, s => s ++ repeatList n s
theorem repeatSym_append (b : Bool) : ∀ a c, repeatSym b (a + c) = repeatSym b a ++ repeatSym b c
  | 0, _ => by simp [repeatSym]
  | a + 1, c => by rw [Nat.succ_add]; simp [repeatSym, repeatSym_append b a c]
theorem repeatList_length (s : List Bool) : ∀ n, (repeatList n s).length = n * s.length
  | 0 => by simp [repeatList]
  | n + 1 => by simp only [repeatList, List.length_append, repeatList_length s n, Nat.succ_mul]; omega
theorem repeatList_add (s : List Bool) : ∀ a b, repeatList (a + b) s = repeatList a s ++ repeatList b s
  | 0, _ => by simp [repeatList]
  | a + 1, b => by rw [Nat.succ_add]; simp [repeatList, repeatList_add s a b, List.append_assoc]
theorem repeatList_one (s : List Bool) : repeatList 1 s = s := List.append_nil s
theorem repeatList_repeatSym (b : Bool) : ∀ e k, repeatList e (repeatSym b k) = repeatSym b (e * k)
  | 0, _ => by simp [repeatList, repeatSym]
  | e + 1, k => by
    simp only [repeatList, repeatList_repeatSym b e k, Nat.succ_mul, Nat.add_comm (e * k) k, repeatSym_append]
def listLCPBool : List Bool → List Bool → Nat
  | [], _ => 0 | _, [] => 0 | a :: xs, b :: ys => if a == b then 1 + listLCPBool xs ys else 0
theorem listLCPBool_append_self (p xs ys : List Bool) : listLCPBool (p ++ xs) (p ++ ys) = p.length + listLCPBool xs ys := by
  induction p with
  | nil => simp | cons c cs ih => simp [listLCPBool, ih]; omega
theorem listLCPBool_repeatList_sameBase (s : List Bool) : ∀ e1 e2, listLCPBool (repeatList e1 s) (repeatList e2 s) = min e1 e2 * s.length := by
  intro e1; induction e1 with
  | zero => intro e2; simp [repeatList, listLCPBool]
  | succ m1 ih =>
    intro e2; cases e2 with
    | zero => simp only [repeatList, Nat.min_zero, Nat.zero_mul]; have h0 : ∀ xs, listLCPBool xs [] = 0 := (fun xs => by cases xs <;> rfl); exact h0 _
    | succ m2 => simp only [repeatList, listLCPBool_append_self, ih m2, Nat.succ_min_succ, Nat.succ_mul]; omega
/-- Declarative trailing-ones count on a bitstring. -/
def specTrailingOnesGo : List Bool → Nat
  | [] => 0 | true :: rest => 1 + specTrailingOnesGo rest | false :: _ => 0
def specTrailingOnes (xs : List Bool) : Nat := specTrailingOnesGo xs.reverse
theorem specTrailingOnesGo_append_true (xs : List Bool) : ∀ n, specTrailingOnesGo (repeatSym true n ++ xs) = n + specTrailingOnesGo xs
  | 0 => by simp [repeatSym]
  | n + 1 => by simp [repeatSym, specTrailingOnesGo, specTrailingOnesGo_append_true xs n]; omega
theorem repeatSym_reverse (b : Bool) : ∀ n, (repeatSym b n).reverse = repeatSym b n
  | 0 => rfl
  | n + 1 => by
    simp only [repeatSym, List.reverse_cons, repeatSym_reverse b n]; have h1 : repeatSym b n ++ [b] = repeatSym b n ++ repeatSym b 1 := rfl; rw [h1, ← repeatSym_append]; rfl
theorem specTrailingOnes_eq_of_decomp (pref : List Bool) (n : Nat) : specTrailingOnes (pref ++ [false] ++ repeatSym true n) = n := by
  unfold specTrailingOnes; rw [List.reverse_append, List.reverse_append, repeatSym_reverse]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append]; rw [specTrailingOnesGo_append_true]; simp [specTrailingOnesGo]
theorem specTrailingOnes_allTrue (n : Nat) : specTrailingOnes (repeatSym true n) = n := by unfold specTrailingOnes; rw [repeatSym_reverse]; have h := specTrailingOnesGo_append_true [] n; simp [specTrailingOnesGo] at h; exact h
/-- Unified `JumpPowDetLC` DAG gate: `.leaf b`, `.cat l r`, AND `.pow base exp` (`2 ≤ exp`). -/
inductive JPGate where
  | leaf (b : Bool) : JPGate
  | cat (l r : Nat) : JPGate
  | pow (base exp : Nat) : JPGate
  deriving Repr, DecidableEq
abbrev JPDAG := List JPGate
def WFJPGate (u : Nat) : JPGate → Prop
  | .leaf _ => True | .cat l r => l < u ∧ r < u | .pow b e => b < u ∧ 2 ≤ e
def WFJPDAG (d : JPDAG) : Prop := ∀ (u : Nat) (g : JPGate), d[u]? = some g → WFJPGate u g
def jpRecAux {α : Type} (d : JPDAG) (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) : Nat → Nat → α
  | 0, u => match d[u]? with | some (.leaf b) => fLeaf b | _ => fDef
  | fuel + 1, u =>
    match d[u]? with
    | some (.leaf b) => fLeaf b | some (.cat l r) => fCat l r (jpRecAux d fLeaf fCat fPow fDef fuel l) (jpRecAux d fLeaf fCat fPow fDef fuel r) | some (.pow b e) => fPow b e (jpRecAux d fLeaf fCat fPow fDef fuel b) | none => fDef
def jpRec {α : Type} (d : JPDAG) (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) (u : Nat) : α := jpRecAux d fLeaf fCat fPow fDef u u
theorem jpRecAux_indep {α : Type} {d : JPDAG} (hwf : WFJPDAG d) (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) : ∀ (f1 f2 u : Nat), u ≤ f1 → u ≤ f2 → jpRecAux d fLeaf fCat fPow fDef f1 u = jpRecAux d fLeaf fCat fPow fDef f2 u
  | 0, f2, u, h1, _ => by
    have hu : u = 0 := (by omega); subst hu; cases f2 with
    | zero => rfl
    | succ _ =>
      simp only [jpRecAux]; cases hg : d[0]? with
      | none => rfl
      | some g => cases g with
        | leaf _ => rfl | cat l r => have h := hwf 0 (.cat l r) hg; simp [WFJPGate] at h | pow b e => have h := hwf 0 (.pow b e) hg; simp [WFJPGate] at h
  | f1 + 1, 0, u, _, h2 => by
    have hu : u = 0 := (by omega); subst hu; simp only [jpRecAux]
    cases hg : d[0]? with
    | none => rfl
    | some g => cases g with
      | leaf _ => rfl | cat l r => have h := hwf 0 (.cat l r) hg; simp [WFJPGate] at h | pow b e => have h := hwf 0 (.pow b e) hg; simp [WFJPGate] at h
  | f1 + 1, f2 + 1, u, h1, h2 => by
    simp only [jpRecAux]; cases hg : d[u]? with
    | none => rfl
    | some g => cases g with
      | leaf _ => rfl
      | cat l r => have h := hwf u (.cat l r) hg; simp only [WFJPGate] at h; dsimp only; rw [jpRecAux_indep hwf fLeaf fCat fPow fDef f1 f2 l (by omega) (by omega), jpRecAux_indep hwf fLeaf fCat fPow fDef f1 f2 r (by omega) (by omega)]
      | pow b e => have h := hwf u (.pow b e) hg; simp only [WFJPGate] at h; dsimp only; rw [jpRecAux_indep hwf fLeaf fCat fPow fDef f1 f2 b (by omega) (by omega)]
theorem jpRec_leaf {α : Type} {d : JPDAG} (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) {u : Nat} {b : Bool} (hg : d[u]? = some (.leaf b)) : jpRec d fLeaf fCat fPow fDef u = fLeaf b := by cases u <;> simp [jpRec, jpRecAux, hg]
theorem jpRec_none {α : Type} {d : JPDAG} (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) {u : Nat} (hg : d[u]? = none) : jpRec d fLeaf fCat fPow fDef u = fDef := by cases u <;> simp [jpRec, jpRecAux, hg]
theorem jpRec_cat {α : Type} {d : JPDAG} (hwf : WFJPDAG d) (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) {u l r : Nat} (hg : d[u]? = some (.cat l r)) :
    jpRec d fLeaf fCat fPow fDef u = fCat l r (jpRec d fLeaf fCat fPow fDef l) (jpRec d fLeaf fCat fPow fDef r) := by
  have h := hwf u (.cat l r) hg; simp only [WFJPGate] at h
  cases u with | zero => exact False.elim (by omega) | succ m =>
    unfold jpRec; simp only [jpRecAux, hg]; rw [jpRecAux_indep hwf fLeaf fCat fPow fDef m l l (by omega) (Nat.le_refl _), jpRecAux_indep hwf fLeaf fCat fPow fDef m r r (by omega) (Nat.le_refl _)]
theorem jpRec_pow {α : Type} {d : JPDAG} (hwf : WFJPDAG d) (fLeaf : Bool → α) (fCat : Nat → Nat → α → α → α) (fPow : Nat → Nat → α → α) (fDef : α) {u b e : Nat} (hg : d[u]? = some (.pow b e)) :
    jpRec d fLeaf fCat fPow fDef u = fPow b e (jpRec d fLeaf fCat fPow fDef b) := by
  have h := hwf u (.pow b e) hg; simp only [WFJPGate] at h
  cases u with | zero => exact False.elim (by omega) | succ m =>
    unfold jpRec; simp only [jpRecAux, hg]; rw [jpRecAux_indep hwf fLeaf fCat fPow fDef m b b (by omega) (Nat.le_refl _)]
def jpEval (d : JPDAG) (u : Nat) : List Bool := jpRec d (fun b => [b]) (fun _ _ xl xr => xl ++ xr) (fun _ e xb => repeatList e xb) [false] u
def jpLen (d : JPDAG) (u : Nat) : Nat := jpRec d (fun _ => 1) (fun _ _ xl xr => xl + xr) (fun _ e xb => e * xb) 1 u
def jpHeight (d : JPDAG) (u : Nat) : Nat := jpRec d (fun _ => 0) (fun _ _ xl xr => max xl xr + 1) (fun _ _ xb => xb + 1) 0 u
def jpAllOnes (d : JPDAG) (u : Nat) : Bool := jpRec d (fun b => b) (fun _ _ xl xr => xl && xr) (fun _ _ xb => xb) false u
theorem jpEval_leaf {d : JPDAG} {u : Nat} {b : Bool} (hg : d[u]? = some (.leaf b)) : jpEval d u = [b] := jpRec_leaf _ _ _ _ hg
theorem jpEval_cat {d : JPDAG} (hwf : WFJPDAG d) {u l r : Nat} (hg : d[u]? = some (.cat l r)) : jpEval d u = jpEval d l ++ jpEval d r := jpRec_cat hwf _ _ _ _ hg
theorem jpEval_pow {d : JPDAG} (hwf : WFJPDAG d) {u b e : Nat} (hg : d[u]? = some (.pow b e)) : jpEval d u = repeatList e (jpEval d b) := jpRec_pow hwf _ _ _ _ hg
theorem jpLen_leaf {d : JPDAG} {u : Nat} {b : Bool} (hg : d[u]? = some (.leaf b)) : jpLen d u = 1 := jpRec_leaf _ _ _ _ hg
theorem jpLen_cat {d : JPDAG} (hwf : WFJPDAG d) {u l r : Nat} (hg : d[u]? = some (.cat l r)) : jpLen d u = jpLen d l + jpLen d r := jpRec_cat hwf _ _ _ _ hg
theorem jpLen_pow {d : JPDAG} (hwf : WFJPDAG d) {u b e : Nat} (hg : d[u]? = some (.pow b e)) : jpLen d u = e * jpLen d b := jpRec_pow hwf _ _ _ _ hg
theorem jpHeight_leaf {d : JPDAG} {u : Nat} {b : Bool} (hg : d[u]? = some (.leaf b)) : jpHeight d u = 0 := jpRec_leaf _ _ _ _ hg
theorem jpHeight_cat {d : JPDAG} (hwf : WFJPDAG d) {u l r : Nat} (hg : d[u]? = some (.cat l r)) : jpHeight d u = max (jpHeight d l) (jpHeight d r) + 1 := jpRec_cat hwf _ _ _ _ hg
theorem jpHeight_pow {d : JPDAG} (hwf : WFJPDAG d) {u b e : Nat} (hg : d[u]? = some (.pow b e)) : jpHeight d u = jpHeight d b + 1 := jpRec_pow hwf _ _ _ _ hg
theorem jpAllOnes_leaf {d : JPDAG} {u : Nat} {b : Bool} (hg : d[u]? = some (.leaf b)) : jpAllOnes d u = b := jpRec_leaf _ _ _ _ hg
theorem jpAllOnes_cat {d : JPDAG} (hwf : WFJPDAG d) {u l r : Nat} (hg : d[u]? = some (.cat l r)) : jpAllOnes d u = (jpAllOnes d l && jpAllOnes d r) := jpRec_cat hwf _ _ _ _ hg
theorem jpAllOnes_pow {d : JPDAG} (hwf : WFJPDAG d) {u b e : Nat} (hg : d[u]? = some (.pow b e)) : jpAllOnes d u = jpAllOnes d b := jpRec_pow hwf _ _ _ _ hg
theorem jpEval_none {d : JPDAG} {u : Nat} (hg : d[u]? = none) : jpEval d u = [false] := jpRec_none _ _ _ _ hg
theorem jpLen_none {d : JPDAG} {u : Nat} (hg : d[u]? = none) : jpLen d u = 1 := jpRec_none _ _ _ _ hg
theorem jpHeight_none {d : JPDAG} {u : Nat} (hg : d[u]? = none) : jpHeight d u = 0 := jpRec_none _ _ _ _ hg
theorem jpAllOnes_none {d : JPDAG} {u : Nat} (hg : d[u]? = none) : jpAllOnes d u = false := jpRec_none _ _ _ _ hg
theorem jpEval_length {d : JPDAG} (hwf : WFJPDAG d) (u : Nat) : (jpEval d u).length = jpLen d u := by
  induction u using nat_strong_ind with
  | step k ih =>
    cases hg : d[k]? with
    | none => rw [jpEval_none hg, jpLen_none hg]; rfl
    | some g => cases g with
      | leaf b => rw [jpEval_leaf hg, jpLen_leaf hg]; rfl | cat l r => have h := hwf k (.cat l r) hg; simp only [WFJPGate] at h; rw [jpEval_cat hwf hg, jpLen_cat hwf hg, List.length_append, ih l h.1, ih r h.2]
      | pow b e => have h := hwf k (.pow b e) hg; simp only [WFJPGate] at h; rw [jpEval_pow hwf hg, jpLen_pow hwf hg, repeatList_length, ih b h.1]
theorem jpHeight_le_id {d : JPDAG} (hwf : WFJPDAG d) (u : Nat) : jpHeight d u ≤ u := by
  induction u using nat_strong_ind with
  | step k ih =>
    cases hg : d[k]? with
    | none => rw [jpHeight_none hg]; exact Nat.zero_le _
    | some g => cases g with
      | leaf _ => rw [jpHeight_leaf hg]; exact Nat.zero_le _ | cat l r => have h := hwf k (.cat l r) hg; simp only [WFJPGate] at h; rw [jpHeight_cat hwf hg]; have := ih l h.1; have := ih r h.2; omega
      | pow b e => have h := hwf k (.pow b e) hg; simp only [WFJPGate] at h; rw [jpHeight_pow hwf hg]; have := ih b h.1; omega
theorem jpAllOnes_sound {d : JPDAG} (hwf : WFJPDAG d) (u : Nat) : jpAllOnes d u = true → jpEval d u = repeatSym true (jpLen d u) := by
  induction u using nat_strong_ind with
  | step k ih =>
    cases hg : d[k]? with
    | none => intro h; rw [jpAllOnes_none hg] at h; cases h
    | some g => cases g with
      | leaf b => intro h; rw [jpAllOnes_leaf hg] at h; subst h; rw [jpEval_leaf hg, jpLen_leaf hg]; rfl
      | cat l r => intro h; have hw := hwf k (.cat l r) hg; simp only [WFJPGate] at hw; rw [jpAllOnes_cat hwf hg, Bool.and_eq_true] at h; rw [jpEval_cat hwf hg, jpLen_cat hwf hg, ih l hw.1 h.1, ih r hw.2 h.2, repeatSym_append]
      | pow b e => intro h; have hw := hwf k (.pow b e) hg; simp only [WFJPGate] at hw; rw [jpAllOnes_pow hwf hg] at h; rw [jpEval_pow hwf hg, jpLen_pow hwf hg, ih b hw.1 h, repeatList_repeatSym]
/-- Compressed `JPRope` supporting `O(1)` power repeats (`rep u count`). -/
inductive JPRope where
  | empty : JPRope
  | gate (u : Nat) : JPRope
  | rep (u count : Nat) : JPRope
  | cat (l r : JPRope) : JPRope
  deriving Repr, DecidableEq
def jpRopeCat (a b : JPRope) : JPRope :=
  match a, b with | .empty, y => y | x, .empty => x | x, y => .cat x y
def jpRopeRep (u c : Nat) : JPRope :=
  match c with | 0 => .empty | 1 => .gate u | n => .rep u n
def evalJPRope (d : JPDAG) : JPRope → List Bool
  | .empty => [] | .gate u => jpEval d u | .rep u c => repeatList c (jpEval d u) | .cat l r => evalJPRope d l ++ evalJPRope d r
theorem evalJPRope_jpRopeCat (d : JPDAG) (a b : JPRope) : evalJPRope d (jpRopeCat a b) = evalJPRope d a ++ evalJPRope d b := by cases a <;> cases b <;> simp [jpRopeCat, evalJPRope]
theorem evalJPRope_jpRopeRep (d : JPDAG) (u c : Nat) : evalJPRope d (jpRopeRep u c) = repeatList c (jpEval d u) := by cases c with | zero => rfl | succ m => cases m with | zero => simp [jpRopeRep, evalJPRope, repeatList_one] | succ _ => rfl
/-- Binary-lifting jump-table entries for left-spine, right-spine, and trailing-ones (`lastZero`) paths! -/
structure JPLeftEntry where
  target   : Nat
  rightSuf : JPRope
  steps    : Nat
  deriving Repr, DecidableEq
structure JPRightEntry where
  target   : Nat
  leftPref : JPRope
  steps    : Nat
  deriving Repr, DecidableEq
structure JPLastZeroEntry where
  target      : Nat
  prefRope    : JPRope
  droppedOnes : Nat
  steps       : Nat
  deriving Repr, DecidableEq
def composeJPLeft (e1 e2 : JPLeftEntry) : JPLeftEntry := ⟨e2.target, jpRopeCat e2.rightSuf e1.rightSuf, e1.steps + e2.steps⟩
def composeJPRight (e1 e2 : JPRightEntry) : JPRightEntry := ⟨e2.target, jpRopeCat e1.leftPref e2.leftPref, e1.steps + e2.steps⟩
def composeJPLastZero (e1 e2 : JPLastZeroEntry) : JPLastZeroEntry := ⟨e2.target, jpRopeCat e1.prefRope e2.prefRope, e1.droppedOnes + e2.droppedOnes, e1.steps + e2.steps⟩
def jpBoundaryEffHeight (S : Nat) : Nat := 21 * (natLog2 S + 2)
/-- Cached `JPMeta` table built bottom-up in `O(|D|)` time (fast pure-kernel execution!). -/
structure JPMeta where
  isLeaf  : Bool
  isPow   : Bool
  symVal  : Bool
  leftId  : Nat
  rightId : Nat
  powExp  : Nat
  len     : Nat
  height  : Nat
  allOnes : Bool
  deriving Repr, DecidableEq
def defaultJPMeta : JPMeta := ⟨true, false, false, 0, 0, 1, 1, 0, false⟩
def buildJPMetaTable (d : JPDAG) : List JPMeta :=
  let rec go (acc : List JPMeta) : List JPGate → List JPMeta
    | [] => acc
    | g :: rest =>
      let m : JPMeta :=
        match g with
        | .leaf b => ⟨true, false, b, 0, 0, 1, 1, 0, b⟩
        | .cat l r =>
          let ml := (listGet? acc l).getD defaultJPMeta; let mr := (listGet? acc r).getD defaultJPMeta
          ⟨false, false, false, l, r, 1, ml.len + mr.len, max ml.height mr.height + 1, ml.allOnes && mr.allOnes⟩
        | .pow b e =>
          let mb := (listGet? acc b).getD defaultJPMeta
          ⟨false, true, false, b, 0, e, e * mb.len, mb.height + 1, mb.allOnes⟩
      go (acc ++ [m]) rest
  go [] d
/-- Binary-lifting jump-table query engine `JumpPowStore` built directly from a `JPDAG` (pure proof-free `List`!). -/
structure JumpPowStore where
  dag       : JPDAG
  metas     : List JPMeta
  numLevels : Nat
  leftTbl   : List (List JPLeftEntry)
  rightTbl  : List (List JPRightEntry)
  lastZTbl  : List (List JPLastZeroEntry)
def buildJumpPowStore (d : JPDAG) : JumpPowStore :=
  let n := d.length; let metas := buildJPMetaTable d; let K := natLog2 n + 1
  let l0 := listOfFn n fun u =>
    let m := (listGet? metas u).getD defaultJPMeta
    if m.isLeaf then ⟨u, .empty, 0⟩
    else if m.isPow then ⟨m.leftId, jpRopeRep m.leftId (m.powExp - 1), 1⟩
    else ⟨m.leftId, .gate m.rightId, 1⟩
  let r0 := listOfFn n fun u =>
    let m := (listGet? metas u).getD defaultJPMeta
    if m.isLeaf then ⟨u, .empty, 0⟩
    else if m.isPow then ⟨m.leftId, jpRopeRep m.leftId (m.powExp - 1), 1⟩
    else ⟨m.rightId, .gate m.leftId, 1⟩
  let z0 := listOfFn n fun u =>
    let m := (listGet? metas u).getD defaultJPMeta
    if m.isLeaf then ⟨u, .empty, 0, 0⟩
    else if m.isPow then ⟨m.leftId, jpRopeRep m.leftId (m.powExp - 1), 0, 1⟩
    else
      let mr := (listGet? metas m.rightId).getD defaultJPMeta
      if mr.allOnes then ⟨m.leftId, .empty, mr.len, 1⟩
      else ⟨m.rightId, .gate m.leftId, 0, 1⟩
  let rec buildLvls (rem : Nat) (lPrev : List JPLeftEntry) (rPrev : List JPRightEntry) (zPrev : List JPLastZeroEntry)
      (lAcc : List (List JPLeftEntry)) (rAcc : List (List JPRightEntry)) (zAcc : List (List JPLastZeroEntry)) :
      List (List JPLeftEntry) × List (List JPRightEntry) × List (List JPLastZeroEntry) :=
    match rem with
    | 0 => (lAcc.reverse, rAcc.reverse, zAcc.reverse)
    | rem' + 1 =>
      let lNext := listOfFn n fun u =>
        let e1 := (listGet? lPrev u).getD ⟨u, .empty, 0⟩
        composeJPLeft e1 ((listGet? lPrev e1.target).getD ⟨e1.target, .empty, 0⟩)
      let rNext := listOfFn n fun u =>
        let e1 := (listGet? rPrev u).getD ⟨u, .empty, 0⟩
        composeJPRight e1 ((listGet? rPrev e1.target).getD ⟨e1.target, .empty, 0⟩)
      let zNext := listOfFn n fun u =>
        let e1 := (listGet? zPrev u).getD ⟨u, .empty, 0, 0⟩
        composeJPLastZero e1 ((listGet? zPrev e1.target).getD ⟨e1.target, .empty, 0, 0⟩)
      buildLvls rem' lNext rNext zNext (lNext :: lAcc) (rNext :: rAcc) (zNext :: zAcc)
  let (lTbl, rTbl, zTbl) := buildLvls K l0 r0 z0 [l0] [r0] [z0]
  ⟨d, metas, K + 1, lTbl, rTbl, zTbl⟩
/-- Declarative binary-lifting jump specification for clean constructive soundness proofs! -/
def jpLeftJumpSpec (d : JPDAG) (u : Nat) : Nat → JPLeftEntry
  | 0 =>
    match d[u]? with
    | some (.cat l r) => ⟨l, .gate r, 1⟩ | some (.pow b e) => ⟨b, jpRopeRep b (e - 1), 1⟩ | _ => ⟨u, .empty, 0⟩
  | j + 1 => let e1 := jpLeftJumpSpec d u j; composeJPLeft e1 (jpLeftJumpSpec d e1.target j)
def jpLastZeroJumpSpec (d : JPDAG) (u : Nat) : Nat → JPLastZeroEntry
  | 0 =>
    match d[u]? with
    | some (.cat l r) => if jpAllOnes d r then ⟨l, .empty, jpLen d r, 1⟩ else ⟨r, .gate l, 0, 1⟩ | some (.pow b e) => ⟨b, jpRopeRep b (e - 1), 0, 1⟩ | _ => ⟨u, .empty, 0, 0⟩
  | j + 1 => let e1 := jpLastZeroJumpSpec d u j; composeJPLastZero e1 (jpLastZeroJumpSpec d e1.target j)
/-- Exact `O(log |D|)` trailing-ones stripping using binary-lifting jump tables (`jpStripTrailingOnes`)! -/
structure JPStripRes where
  strippedRope : JPRope
  droppedOnes  : Nat
  takenHops    : Nat
  deriving Repr, DecidableEq
def jpStripTrailingOnesStore (st : JumpPowStore) (u : Nat) : JPStripRes :=
  let m := (listGet? st.metas u).getD defaultJPMeta
  if m.allOnes then ⟨.empty, m.len, 1⟩
  else
    let rec descend : Nat → Nat → JPRope → Nat → Nat → JPStripRes
      | 0, cur, pref, drop, hops =>
        let mc := (listGet? st.metas cur).getD defaultJPMeta
        if mc.isLeaf then ⟨jpRopeCat pref (.gate cur), drop, hops + 1⟩
        else
          let e := (listGet? ((listGet? st.lastZTbl 0).getD []) cur).getD ⟨cur, .empty, 0, 0⟩
          ⟨jpRopeCat (jpRopeCat pref e.prefRope) (.gate e.target), drop + e.droppedOnes, hops + 1⟩
      | lvl + 1, cur, pref, drop, hops =>
        let e := (listGet? ((listGet? st.lastZTbl lvl).getD []) cur).getD ⟨cur, .empty, 0, 0⟩; let mt := (listGet? st.metas e.target).getD defaultJPMeta
        if mt.isLeaf then ⟨jpRopeCat (jpRopeCat pref e.prefRope) (.gate e.target), drop + e.droppedOnes, hops + 1⟩
        else descend lvl e.target (jpRopeCat pref e.prefRope) (drop + e.droppedOnes) (hops + 1)
    descend st.numLevels u .empty 0 0
/-- Declarative `O(log |D|)` `jpStripTrailingOnesSpec` with exact proof `≤ natLog2 |D| + 2` hops! -/
def jpStripTrailingOnesSpec (d : JPDAG) (u : Nat) : JPStripRes :=
  if jpAllOnes d u then ⟨.empty, jpLen d u, 1⟩
  else
    let rec descend : Nat → Nat → JPRope → Nat → Nat → JPStripRes
      | 0, cur, pref, drop, hops =>
        match d[cur]? with
        | some (.leaf _) => ⟨jpRopeCat pref (.gate cur), drop, hops + 1⟩
        | _ =>
          let e := jpLastZeroJumpSpec d cur 0
          ⟨jpRopeCat (jpRopeCat pref e.prefRope) (.gate e.target), drop + e.droppedOnes, hops + 1⟩
      | lvl + 1, cur, pref, drop, hops =>
        let e := jpLastZeroJumpSpec d cur lvl
        match d[e.target]? with
        | some (.leaf _) => ⟨jpRopeCat (jpRopeCat pref e.prefRope) (.gate e.target), drop + e.droppedOnes, hops + 1⟩ | _ => descend lvl e.target (jpRopeCat pref e.prefRope) (drop + e.droppedOnes) (hops + 1)
    descend (natLog2 d.length + 1) u .empty 0 0
theorem jpLastZeroJumpSpec_sound {d : JPDAG} (hwf : WFJPDAG d) : ∀ j u, u < d.length → jpAllOnes d u = false →
      let e := jpLastZeroJumpSpec d u j
      e.target < d.length ∧ jpAllOnes d e.target = false ∧ jpEval d u = evalJPRope d e.prefRope ++ jpEval d e.target ++ repeatSym true e.droppedOnes ∧ (jpHeight d e.target = 0 ∨ jpHeight d e.target + 2 ^ j ≤ jpHeight d u) := by
  intro j; induction j with
  | zero =>
    intro u hu hno; unfold jpLastZeroJumpSpec
    cases hg : d[u]? with
    | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
    | some g => cases g with
      | leaf b => dsimp only; rw [jpHeight_leaf hg]; exact ⟨hu, hno, by simp [evalJPRope, repeatSym], Or.inl rfl⟩
      | cat l r =>
        dsimp only; have hw := hwf u (.cat l r) hg; simp only [WFJPGate] at hw; have ha := jpAllOnes_cat hwf hg; rw [hno] at ha
        cases hr1 : jpAllOnes d r with
        | true => rw [hr1, Bool.and_true] at ha; rw [if_pos rfl]; dsimp only; have hh := jpHeight_cat hwf hg; exact ⟨by omega, ha.symm, by rw [jpEval_cat hwf hg, jpAllOnes_sound hwf r hr1]; simp [evalJPRope], Or.inr (by omega)⟩
        | false => rw [if_neg (by decide)]; dsimp only; have hh := jpHeight_cat hwf hg; exact ⟨by omega, hr1, by rw [jpEval_cat hwf hg]; simp [evalJPRope, repeatSym], Or.inr (by omega)⟩
      | pow b e =>
        have hw := hwf u (.pow b e) hg; simp only [WFJPGate] at hw; have ha := jpAllOnes_pow hwf hg; rw [hno] at ha; have hh := jpHeight_pow hwf hg; dsimp only; refine ⟨by omega, ha.symm, ?_, Or.inr (by omega)⟩
        rw [jpEval_pow hwf hg, evalJPRope_jpRopeRep]; simp only [repeatSym, List.append_nil]; have he1 : e = (e - 1) + 1 := (by omega); conv => lhs; rw [he1]
        rw [repeatList_add, repeatList_one]
  | succ m ih =>
    intro u hu hno; unfold jpLastZeroJumpSpec; dsimp only; have h1 := ih u hu hno; let e1 := jpLastZeroJumpSpec d u m; have h2 := ih e1.target h1.1 h1.2.1; dsimp only [composeJPLastZero]; refine ⟨h2.1, h2.2.1, ?_, ?_⟩
    · dsimp only [e1] at h2 ⊢; rw [h1.2.2.1, h2.2.2.1, evalJPRope_jpRopeCat, repeatSym_append]; simp only [List.append_assoc]; congr 2; congr 1; rw [← repeatSym_append, ← repeatSym_append, Nat.add_comm]
    · dsimp only [e1] at h1 h2 ⊢
      rcases h2.2.2.2 with hz | hdec2
      · exact Or.inl hz
      · rcases h1.2.2.2 with hz1 | hdec1
        · have hpm := pow2_pos m; exact Or.inl (by omega)
        · exact Or.inr (by rw [Nat.pow_succ]; omega)
/-- **`O(log |D|)` TRAILING-ONES STRIPPING THEOREM (`jpStripTrailingOnesSpec_sound`)**:
    Unconditionally exact in `≤ natLog2 |D| + 2` hops on EVERY well-formed `JPDAG`! -/
theorem jpStripTrailingOnesSpec_sound {d : JPDAG} (hwf : WFJPDAG d) {u : Nat} (hu : u < d.length) :
    let res := jpStripTrailingOnesSpec d u
    jpEval d u = evalJPRope d res.strippedRope ++ repeatSym true res.droppedOnes ∧ res.droppedOnes = specTrailingOnes (jpEval d u) ∧ res.takenHops ≤ natLog2 d.length + 2 := by
  unfold jpStripTrailingOnesSpec
  cases ha : jpAllOnes d u with
  | true => rw [if_pos rfl]; dsimp only; have he := jpAllOnes_sound hwf u ha; exact ⟨by simp [evalJPRope, he], by rw [he, specTrailingOnes_allTrue], by omega⟩
  | false =>
    rw [if_neg (by decide)]; dsimp only
    have hLoop : ∀ lvl cur pref drop hops, cur < d.length → jpAllOnes d cur = false → jpHeight d cur ≤ 2 ^ lvl →
        let r := jpStripTrailingOnesSpec.descend d lvl cur pref drop hops
        evalJPRope d pref ++ jpEval d cur ++ repeatSym true drop = evalJPRope d r.strippedRope ++ repeatSym true r.droppedOnes ∧ r.droppedOnes = specTrailingOnes (evalJPRope d r.strippedRope ++ repeatSym true r.droppedOnes) ∧ r.takenHops ≤ hops + lvl + 1 := by
      intro lvl; induction lvl with
      | zero =>
        intro cur pref drop hops hcur hno hht; unfold jpStripTrailingOnesSpec.descend
        cases hg : d[cur]? with
        | none => rw [List.getElem?_eq_getElem hcur] at hg; cases hg
        | some g => cases g with
          | leaf b =>
            have hb : b = false := (by rw [jpAllOnes_leaf hg] at hno; exact hno); subst hb; dsimp only; refine ⟨by rw [evalJPRope_jpRopeCat]; rfl, ?_, by omega⟩
            rw [evalJPRope_jpRopeCat]; simp only [evalJPRope, jpEval_leaf hg]; exact Eq.symm (specTrailingOnes_eq_of_decomp (evalJPRope d pref) drop)
          | cat _ _ | pow _ _ =>
            dsimp only; have hj0 := jpLastZeroJumpSpec_sound hwf 0 cur hcur hno; let e := jpLastZeroJumpSpec d cur 0
            have hhe0 : jpHeight d e.target = 0 := by dsimp only [e] at *; rcases hj0.2.2.2 with hz | hd; exact hz; simp at hht hd; omega
            cases hgt : d[e.target]? with
            | none => rw [List.getElem?_eq_getElem hj0.1] at hgt; cases hgt
            | some gt => cases gt with
              | leaf b =>
                have hb : b = false := by have := hj0.2.1; rw [jpAllOnes_leaf hgt] at this; exact this
                subst hb; refine ⟨?_, ?_, by omega⟩
                · dsimp only [e] at *; rw [evalJPRope_jpRopeCat, evalJPRope_jpRopeCat, repeatSym_append, hj0.2.2.1]; simp only [evalJPRope, List.append_assoc]; congr 2; congr 1; rw [← repeatSym_append, ← repeatSym_append, Nat.add_comm]
                · rw [evalJPRope_jpRopeCat, evalJPRope_jpRopeCat]; dsimp only [evalJPRope, e] at hgt ⊢; rw [jpEval_leaf hgt]
                  exact Eq.symm (specTrailingOnes_eq_of_decomp (evalJPRope d pref ++ evalJPRope d (jpLastZeroJumpSpec d cur 0).prefRope) (drop + (jpLastZeroJumpSpec d cur 0).droppedOnes))
              | cat _ _ => have := jpHeight_cat hwf hgt; omega | pow _ _ => have := jpHeight_pow hwf hgt; omega
      | succ m ih =>
        intro cur pref drop hops hcur hno hht; unfold jpStripTrailingOnesSpec.descend; dsimp only; have hjm := jpLastZeroJumpSpec_sound hwf m cur hcur hno; let e := jpLastZeroJumpSpec d cur m
        cases hgt : d[e.target]? with
        | none => rw [List.getElem?_eq_getElem hjm.1] at hgt; cases hgt
        | some gt => cases gt with
          | leaf b =>
            have hb : b = false := by have := hjm.2.1; rw [jpAllOnes_leaf hgt] at this; exact this
            subst hb; dsimp only; refine ⟨?_, ?_, by omega⟩
            · dsimp only [e] at *; rw [evalJPRope_jpRopeCat, evalJPRope_jpRopeCat, repeatSym_append, hjm.2.2.1]; simp only [evalJPRope, List.append_assoc]; congr 2; congr 1; rw [← repeatSym_append, ← repeatSym_append, Nat.add_comm]
            · rw [evalJPRope_jpRopeCat, evalJPRope_jpRopeCat]; dsimp only [evalJPRope, e] at hgt ⊢; rw [jpEval_leaf hgt]
              exact Eq.symm (specTrailingOnes_eq_of_decomp (evalJPRope d pref ++ evalJPRope d (jpLastZeroJumpSpec d cur m).prefRope) (drop + (jpLastZeroJumpSpec d cur m).droppedOnes))
          | cat _ _ =>
            dsimp only
            have hnz : jpHeight d e.target ≠ 0 := by have := jpHeight_cat hwf hgt; omega
            have hle : jpHeight d e.target ≤ 2 ^ m := by
              dsimp only [e] at hnz hjm ⊢
              rcases hjm.2.2.2 with hz | hdec
              · exact False.elim (hnz hz)
              · rw [Nat.pow_succ] at hht; omega
            have hrec := ih e.target (jpRopeCat pref e.prefRope) (drop + e.droppedOnes) (hops + 1) hjm.1 hjm.2.1 hle; dsimp only [e] at hrec ⊢; refine ⟨?_, hrec.2.1, by omega⟩
            rw [← hrec.1, evalJPRope_jpRopeCat, repeatSym_append, hjm.2.2.1]; simp only [List.append_assoc]; congr 2; congr 1; rw [← repeatSym_append, ← repeatSym_append, Nat.add_comm]
          | pow _ _ =>
            dsimp only
            have hnz : jpHeight d e.target ≠ 0 := by have := jpHeight_pow hwf hgt; omega
            have hle : jpHeight d e.target ≤ 2 ^ m := by
              dsimp only [e] at hnz hjm ⊢
              rcases hjm.2.2.2 with hz | hdec
              · exact False.elim (hnz hz)
              · rw [Nat.pow_succ] at hht; omega
            have hrec := ih e.target (jpRopeCat pref e.prefRope) (drop + e.droppedOnes) (hops + 1) hjm.1 hjm.2.1 hle; dsimp only [e] at hrec ⊢; refine ⟨?_, hrec.2.1, by omega⟩
            rw [← hrec.1, evalJPRope_jpRopeCat, repeatSym_append, hjm.2.2.1]; simp only [List.append_assoc]; congr 2; congr 1; rw [← repeatSym_append, ← repeatSym_append, Nat.add_comm]
    have hht : jpHeight d u ≤ 2 ^ (natLog2 d.length + 1) := Nat.le_of_lt (Nat.lt_of_le_of_lt (jpHeight_le_id hwf u) (Nat.lt_trans hu (natLog2_pow_bound d.length))); have hres := hLoop (natLog2 d.length + 1) u .empty 0 0 hu ha hht
    simp only [evalJPRope, repeatSym, List.nil_append, List.append_nil, Nat.zero_add] at hres; exact ⟨hres.1, by rw [hres.1]; exact hres.2.1, hres.2.2⟩
/-- Exact `O(1)` same-base `Pow` LCP (`jpSameBasePowLCP`): `2` steps even for `e = 2^64`! -/
def jpSameBasePowLCP (st : JumpPowStore) (u1 u2 : Nat) : Option (Nat × Nat) :=
  let m1 := (listGet? st.metas u1).getD defaultJPMeta; let m2 := (listGet? st.metas u2).getD defaultJPMeta
  if m1.isPow && m2.isPow && (m1.leftId == m2.leftId) then
    let mb := (listGet? st.metas m1.leftId).getD defaultJPMeta
    some (min m1.powExp m2.powExp * mb.len, 2)
  else none
theorem jpSameBasePowLCP_spec_exact {d : JPDAG} (hwf : WFJPDAG d) {u1 u2 b e1 e2 : Nat} (h1 : d[u1]? = some (.pow b e1)) (h2 : d[u2]? = some (.pow b e2)) : listLCPBool (jpEval d u1) (jpEval d u2) = min e1 e2 * jpLen d b := by
  rw [jpEval_pow hwf h1, jpEval_pow hwf h2, listLCPBool_repeatList_sameBase, jpEval_length hwf]
/-- Concrete Fibonacci `JPDAG` (`fibJPDAG k`) + hybrid `Fib(100) ++ 0 ++ 1^{2^64}` + `Pow(01, 2^64)`! -/
def fibJPDAG : Nat → JPDAG
  | 0 => [.leaf false, .leaf true] | k + 1 => fibJPDAG k ++ [.cat (k + 1) k]
def fibZeroPowOnesHybridJPDAG (k expOnes : Nat) : JPDAG :=
  let base := fibJPDAG k   -- length `k + 2`, root = `k + 1`, leaf `false` = `0`, leaf `true` = `1`
  base ++ [.cat (k + 1) 0, .pow 1 expOnes, .cat (k + 2) (k + 3)]
def sameBasePowPairJPDAG (e1 e2 : Nat) : JPDAG := [.leaf false, .leaf true, .cat 0 1, .pow 2 e1, .pow 2 e2]

/-! ### Part 2.2: Layer 1A `JumpPow` RAM Budgets (`D = 2` Unconditional Collapse!) -/
def internCost (St : Nat) : Nat := 2 * natLog2 (St + 1) + 4
theorem internCost_mono {St1 St2 : Nat} (h : St1 ≤ St2) : internCost St1 ≤ internCost St2 := by unfold internCost; have := natLog2_mono (show St1 + 1 ≤ St2 + 1 by omega); omega
theorem internCost_le_of_le_pow2 {B St : Nat} (hSt : St ≤ 2 ^ B) : internCost St ≤ 2 * B + 6 := by
  unfold internCost; have hp := pow2_pos B; have hle : St + 1 ≤ 2 ^ (B + 1) := (by rw [Nat.pow_succ]; omega); have h1 : natLog2 (St + 1) ≤ B + 1 := (by rw [← natLog2_pow2 (B + 1)]; exact natLog2_mono hle); omega
/-- Zero-allocation top-down `JumpPowDetLC` LCP node budget (`= 0`) & `O(log S)` boundary-height budgets! -/
def jpLcpNodeBudget (_B _Hjp : Nat) : Nat := 0
def jpLcpWorkBudget (B Hjp _St : Nat) : Nat := 25000 * (Hjp + 1) * (cvRounds B + 1) + 1
def jpStepNodeBudget (B : Nat) : Nat := 70 * (cvRounds B + 1) + 28
def jpOpNodeBudget (B Hjp : Nat) : Nat := (2 * Hjp + 3) * jpStepNodeBudget B
def jpStepWorkBudget (B St : Nat) : Nat := 14000000 * (cvRounds B + 1) * (internCost St + 1) + 100
def jpOpWorkBudget (B Hjp St : Nat) : Nat := (2 * Hjp + 3) * jpStepWorkBudget B St + 100
/-- Exact `JumpPowTables` maintenance work (`4 * B + 9` per allocated `JumpPowStore` node). -/
def jpTableMaintWork (B nodes : Nat) : Nat := nodes * (4 * B + 9)
theorem jpLcpWorkBudget_mono {B Hjp St1 St2 : Nat} (_h : St1 ≤ St2) : jpLcpWorkBudget B Hjp St1 ≤ jpLcpWorkBudget B Hjp St2 := Nat.le_refl _
theorem jpLcpWorkBudget_bound (B Hjp St : Nat) : jpLcpWorkBudget B Hjp St ≤ 25001 * (Hjp + 1) * (cvRounds B + 1) := by
  unfold jpLcpWorkBudget; have hpos : 1 ≤ (Hjp + 1) * (cvRounds B + 1) := Nat.mul_pos (by omega) (by omega)
  have hsp : 25001 * (Hjp + 1) * (cvRounds B + 1) = 25000 * (Hjp + 1) * (cvRounds B + 1) + 1 * ((Hjp + 1) * (cvRounds B + 1)) := (by rw [Nat.mul_assoc 25001, Nat.mul_assoc 25000, ← Nat.add_mul]); rw [Nat.one_mul] at hsp; omega
theorem jpOpWorkBudget_mono {B Hjp St1 St2 : Nat} (h : St1 ≤ St2) : jpOpWorkBudget B Hjp St1 ≤ jpOpWorkBudget B Hjp St2 := by
  unfold jpOpWorkBudget jpStepWorkBudget; have hi := internCost_mono h; have hm := Nat.mul_le_mul_left (14000000 * (cvRounds B + 1)) (show internCost St1 + 1 ≤ internCost St2 + 1 by omega)
  have hm2 := Nat.mul_le_mul_left (2 * Hjp + 3) (show 14000000 * (cvRounds B + 1) * (internCost St1 + 1) + 100 ≤
    14000000 * (cvRounds B + 1) * (internCost St2 + 1) + 100 by omega)
  omega
theorem jpOpWorkBudget_bound (B Hjp St : Nat) (hSt : St ≤ 2 ^ B) : jpOpWorkBudget B Hjp St ≤ 440000000 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) := by
  unfold jpOpWorkBudget jpStepWorkBudget; have hi := internCost_le_of_le_pow2 hSt
  have hS : 14000000 * (cvRounds B + 1) * (internCost St + 1) + 100 ≤ 98000100 * (cvRounds B + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul_left (14000000 * (cvRounds B + 1)) (by omega : internCost St + 1 ≤ 7 * (B + 1)); have hc : (14000000 * 7 : Nat) = 98000000 := (by decide)
    have heq : 14000000 * (cvRounds B + 1) * (7 * (B + 1)) = 98000000 * (cvRounds B + 1) * (B + 1) := (by rw [← hc]; ac_rfl); rw [heq] at hm; have hpos : 1 ≤ (cvRounds B + 1) * (B + 1) := Nat.mul_pos (by omega) (by omega)
    have hsp : 98000100 * (cvRounds B + 1) * (B + 1) = 98000000 * (cvRounds B + 1) * (B + 1) + 100 * ((cvRounds B + 1) * (B + 1)) := (by rw [Nat.mul_assoc 98000100, Nat.mul_assoc 98000000, show (98000100 : Nat) = 98000000 + 100 by decide, Nat.add_mul]); omega
  have hm2 := Nat.mul_le_mul (by omega : 2 * Hjp + 3 ≤ 3 * (Hjp + 1)) hS; have heq2 : 3 * (Hjp + 1) * (98000100 * (cvRounds B + 1) * (B + 1)) = 294000300 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) := (by rw [show (294000300 : Nat) = 3 * 98000100 by decide]; ac_rfl)
  rw [heq2] at hm2; have hpos2 : 1 ≤ (Hjp + 1) * (cvRounds B + 1) * (B + 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hsp2 : 440000000 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) = 294000300 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) + 145999700 * ((Hjp + 1) * (cvRounds B + 1) * (B + 1)) := by
    have hL : ∀ k, k * (Hjp + 1) * (cvRounds B + 1) * (B + 1) = k * ((Hjp + 1) * (cvRounds B + 1) * (B + 1)) := fun k => by ac_rfl
    rw [hL 440000000, hL 294000300, show (440000000 : Nat) = 294000300 + 145999700 by decide, Nat.add_mul]
  omega
def jpOneCallNodes (B Hjp W : Nat) : Nat :=
  let lw := natLog2 (W + 1) + 1
  (6 * lw + 8) * jpLcpNodeBudget B (Hjp + 2) + (4 * lw + 2 * B + 40) * jpOpNodeBudget B (Hjp + 2) + 24
def jpOneCallWork (B Hjp W St : Nat) : Nat :=
  let lw := natLog2 (W + 1) + 1
  (6 * lw + 8) * jpLcpWorkBudget B (Hjp + 2) St + (4 * lw + 2 * B + 44) * jpOpWorkBudget B (Hjp + 2) St + jpTableMaintWork B (jpOneCallNodes B Hjp W) + 12 * internCost St + 160 * lw * (Hjp + 2) + 64 * lw + B + 200
theorem jpOneCallWork_mono {B Hjp W St1 St2 : Nat} (h : St1 ≤ St2) : jpOneCallWork B Hjp W St1 ≤ jpOneCallWork B Hjp W St2 := by
  unfold jpOneCallWork; dsimp only; have a := jpLcpWorkBudget_mono (B := B) (Hjp := Hjp + 2) h; have b := jpOpWorkBudget_mono (B := B) (Hjp := Hjp + 2) h; have c := Nat.mul_le_mul_left (6 * (natLog2 (W + 1) + 1) + 8) a
  have d := Nat.mul_le_mul_left (4 * (natLog2 (W + 1) + 1) + 2 * B + 44) b; have e := internCost_mono h; omega
theorem jpOneCallNodes_le_60000 (B Hjp W : Nat) (hW : natLog2 (W + 1) + 1 ≤ B + 1) : jpOneCallNodes B Hjp W ≤ 60000 * (Hjp + 1) * (B + 1) ^ 2 := by
  unfold jpOneCallNodes jpLcpNodeBudget jpOpNodeBudget jpStepNodeBudget; dsimp only; rw [Nat.mul_zero, Nat.zero_add]; have hcv := cvRounds_le_succ B; have hsnb : 70 * (cvRounds B + 1) + 28 ≤ 168 * (B + 1) := (by omega)
  have honb : (2 * (Hjp + 2) + 3) * (70 * (cvRounds B + 1) + 28) ≤ 1176 * (Hjp + 1) * (B + 1) := by
    have hm := Nat.mul_le_mul (by omega : 2 * (Hjp + 2) + 3 ≤ 7 * (Hjp + 1)) hsnb; have heq : 7 * (Hjp + 1) * (168 * (B + 1)) = 1176 * (Hjp + 1) * (B + 1) := (by rw [show (1176 : Nat) = 7 * 168 by decide]; ac_rfl); rwa [heq] at hm
  have hc1 : 4 * (natLog2 (W + 1) + 1) + 2 * B + 40 ≤ 46 * (B + 1) := (by omega); have hm2 := Nat.mul_le_mul hc1 honb
  have heq2 : 46 * (B + 1) * (1176 * (Hjp + 1) * (B + 1)) = 54096 * (Hjp + 1) * (B + 1) ^ 2 := (by rw [show (54096 : Nat) = 46 * 1176 by decide, show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl); rw [heq2] at hm2
  have hpos : 1 ≤ (Hjp + 1) * (B + 1) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hsp : 60000 * (Hjp + 1) * (B + 1) ^ 2 = 54096 * (Hjp + 1) * (B + 1) ^ 2 + 5904 * ((Hjp + 1) * (B + 1) ^ 2) := (by rw [Nat.mul_assoc 60000, Nat.mul_assoc 54096, show (60000 : Nat) = 54096 + 5904 by decide, Nat.add_mul]); omega
theorem jpOneCallWork_height_bound (B Hjp W St : Nat) (hSt : St ≤ 2 ^ B) : jpOneCallWork B Hjp W St ≤ 90000000000 * natLog2 (W + 2) * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
  unfold jpOneCallWork; dsimp only; let lw := natLog2 (W + 1) + 1; let L2 := natLog2 (W + 2); have hL2_1 : 1 ≤ L2 := natLog2_ge_one_of_two_le (by omega); have hlw_le : lw ≤ 2 * L2 := natLog2_succ_add_one_le_two_mul_add_two W
  have hlcp := jpLcpWorkBudget_bound B (Hjp + 2) St; have hop := jpOpWorkBudget_bound B (Hjp + 2) St hSt; have hic := internCost_le_of_le_pow2 hSt; have hH3 : Hjp + 2 + 1 ≤ 3 * (Hjp + 1) := (by omega)
  have hBsq : B + 1 ≤ (B + 1) ^ 2 := (by rw [show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; simpa [Nat.mul_one] using Nat.mul_le_mul_left (B + 1) (by omega : 1 ≤ B + 1))
  have hLcpQ : jpLcpWorkBudget B (Hjp + 2) St ≤ 75003 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 25001 hH3) (Nat.le_refl (cvRounds B + 1))) hBsq; rw [← Nat.mul_assoc 25001 3 (Hjp + 1)] at hm1
    have h0 : jpLcpWorkBudget B (Hjp + 2) St ≤ 25001 * (Hjp + 2 + 1) * (cvRounds B + 1) * (B + 1) := by have hm := Nat.mul_le_mul_left (25001 * (Hjp + 2 + 1) * (cvRounds B + 1)) (by omega : 1 ≤ B + 1); rw [Nat.mul_one] at hm; exact Nat.le_trans hlcp hm
    exact Nat.le_trans h0 hm1
  have hOpQ : jpOpWorkBudget B (Hjp + 2) St ≤ 1320000000 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) := by
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 440000000 hH3) (Nat.le_refl (cvRounds B + 1))) (Nat.le_refl (B + 1)); rw [← Nat.mul_assoc 440000000 3 (Hjp + 1)] at hm1; exact Nat.le_trans hop hm1
  have hTerm1 : (6 * lw + 8) * jpLcpWorkBudget B (Hjp + 2) St ≤ 1500060 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hm := Nat.mul_le_mul (by omega : 6 * lw + 8 ≤ 20 * L2) hLcpQ; have heq : 20 * L2 * (75003 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2) = 1500060 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := (by rw [show (1500060 : Nat) = 20 * 75003 by decide]; ac_rfl)
    rwa [heq] at hm
  have hTerm2 : (4 * lw + 2 * B + 44) * jpOpWorkBudget B (Hjp + 2) St ≤ 71280000000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hcoeff : 4 * lw + 2 * B + 44 ≤ 54 * L2 * (B + 1) := by have h1 : 54 * L2 * (B + 1) = 54 * L2 * B + 54 * L2 := (by rw [Nat.mul_add, Nat.mul_one]); have h2 : 2 * B ≤ 54 * L2 * B := Nat.mul_le_mul_right B (by omega); omega
    have hm := Nat.mul_le_mul hcoeff hOpQ
    have heq : 54 * L2 * (B + 1) * (1320000000 * (Hjp + 1) * (cvRounds B + 1) * (B + 1)) = 71280000000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      rw [show (71280000000 : Nat) = 54 * 1320000000 by decide, show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rwa [heq] at hm
  have hTermTab : jpTableMaintWork B (jpOneCallNodes B Hjp W) ≤ 1000000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    unfold jpTableMaintWork jpOneCallNodes jpLcpNodeBudget jpOpNodeBudget jpStepNodeBudget; dsimp only; rw [Nat.mul_zero, Nat.zero_add]
    have hcoeff : 4 * lw + 2 * B + 40 ≤ 50 * L2 * (B + 1) := by have h1 : 50 * L2 * (B + 1) = 50 * L2 * B + 50 * L2 := (by rw [Nat.mul_add, Nat.mul_one]); have h2 : 2 * B ≤ 50 * L2 * B := Nat.mul_le_mul_right B (by omega); omega
    have hon : (2 * (Hjp + 2) + 3) * (70 * (cvRounds B + 1) + 28) ≤ 686 * (Hjp + 1) * (cvRounds B + 1) := by
      have hm := Nat.mul_le_mul (by omega : 2 * (Hjp + 2) + 3 ≤ 7 * (Hjp + 1)) (by omega : 70 * (cvRounds B + 1) + 28 ≤ 98 * (cvRounds B + 1))
      have heq : 7 * (Hjp + 1) * (98 * (cvRounds B + 1)) = 686 * (Hjp + 1) * (cvRounds B + 1) := (by rw [show (686 : Nat) = 7 * 98 by decide]; ac_rfl); rwa [heq] at hm
    have hNodes : (4 * lw + 2 * B + 40) * ((2 * (Hjp + 2) + 3) * (70 * (cvRounds B + 1) + 28)) + 24 ≤ 34324 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) := by
      have hm := Nat.mul_le_mul hcoeff hon; have heq : 50 * L2 * (B + 1) * (686 * (Hjp + 1) * (cvRounds B + 1)) = 34300 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) := (by rw [show (34300 : Nat) = 50 * 686 by decide]; ac_rfl); rw [heq] at hm
      have hpos : 1 ≤ L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega)) (by omega)
      have hsp : 34324 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) = 34300 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) + 24 * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1)) := by
        have hL : ∀ k, k * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) = k * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1)) := fun k => by ac_rfl
        rw [hL 34324, hL 34300, show (34324 : Nat) = 34300 + 24 by decide, Nat.add_mul]
      omega
    have hm := Nat.mul_le_mul hNodes (by omega : 4 * B + 9 ≤ 9 * (B + 1))
    have heq : 34324 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) * (9 * (B + 1)) = 308916 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
      rw [show (308916 : Nat) = 34324 * 9 by decide, show (B + 1) ^ 2 = (B + 1) * (B + 1) by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl
    rw [heq] at hm; have hle : 308916 * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2) ≤ 1000000 * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have hL : ∀ k, k * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 = k * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := fun k => by ac_rfl
    rw [hL 308916] at hm; rw [hL 1000000]; exact Nat.le_trans hm hle
  have hTerm3 : 12 * internCost St + 160 * lw * (Hjp + 2) + 64 * lw + B + 200 ≤ 3000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hB1 : 1 ≤ (B + 1) ^ 2 := Nat.pow_pos (by omega); have hP_pos : 1 ≤ L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega)) hB1
    have hB_le : B + 1 ≤ L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by have hL : 1 ≤ L2 * (Hjp + 1) * (cvRounds B + 1) := Nat.mul_pos (Nat.mul_pos hL2_1 (by omega)) (by omega); simpa [Nat.one_mul] using Nat.mul_le_mul hL hBsq
    have hLH_le : L2 * (Hjp + 1) ≤ L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := (by simpa [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_left (L2 * (Hjp + 1)) (by omega : 1 ≤ cvRounds B + 1)) hB1)
    have hL2_le : L2 ≤ L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := (by simpa [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left L2 (by omega : 1 ≤ Hjp + 1)) (by omega : 1 ≤ cvRounds B + 1)) hB1)
    have h160 : 160 * lw * (Hjp + 2) ≤ 960 * (L2 * (Hjp + 1)) := by
      have hb := Nat.mul_le_mul (by omega : 160 * lw ≤ 320 * L2) (by omega : Hjp + 2 ≤ 3 * (Hjp + 1)); have heq : 320 * L2 * (3 * (Hjp + 1)) = 960 * (L2 * (Hjp + 1)) := (by rw [show (960 : Nat) = 320 * 3 by decide]; ac_rfl); rwa [heq] at hb
    have hsp : 3000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 = 3000 * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := (by ac_rfl); rw [hsp]; omega
  have hsp : 90000000000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 = 1500060 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 + 71280000000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 + 1000000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 +
             3000 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 + 18717496940 * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 := by
    have hc : (90000000000 : Nat) = 1500060 + 71280000000 + 1000000 + 3000 + 18717496940 := (by decide)
    have hL : ∀ k, k * L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2 = k * (L2 * (Hjp + 1) * (cvRounds B + 1) * (B + 1) ^ 2) := fun k => by ac_rfl
    rw [hL 90000000000, hL 1500060, hL 71280000000, hL 1000000, hL 3000, hL 18717496940, hc]; repeat rw [Nat.add_mul]
  dsimp only [lw, L2] at hTerm1 hTerm2 hTermTab hTerm3 hsp ⊢; omega

-- =============================================================================
-- SECTION 3: LAYER 1B — CLOSED-INTERVAL `MergedBitPiece` & OKASAKI RED-BLACK
--            `GateIntervalTree` (`gateTreeHeight ≤ 2 * natLog2 (W + 1)`)
-- =============================================================================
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
def apply (pc : MergedBitPiece) (x : Dyad) : Dyad := Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset
theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) : Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop := ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)
def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad := Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)
def comp (p1 p2 : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD p1.lo (p1.pullbackPt p2.lo)
  hi := match p1.hi, p2.hi with | none, none => none | some u1, none => some u1 | none, some u2 => some (p1.pullbackPt u2) | some u1, some u2 => some (Dyad.minD u1 (p1.pullbackPt u2))
  slope := p1.slope + p2.slope
  offset := Dyad.addAlign (Dyad.scale2Align p1.offset p2.slope) p2.offset
def pieceId : MergedBitPiece := ⟨Dyad.zero, none, 0, Dyad.zero⟩
def pieceGenxLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 1, Dyad.zero⟩
def pieceGenxHigh : MergedBitPiece := ⟨Dyad.one, none, 0, Dyad.one⟩
def pieceGenXLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.two, -1, Dyad.zero⟩
def pieceGenXHigh : MergedBitPiece := ⟨Dyad.two, none, 0, ⟨-1, 0⟩⟩
def pieceLiftLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 0, Dyad.zero⟩
theorem pieceId_sound : pieceId.Sound DyadHomeo.id := fun x _ => Dyad.eqv_symm (Dyad.eqv_trans (pieceId.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)))
theorem pieceGenxLow_sound : pieceGenxLow.Sound DyadHomeo.genx := fun x ⟨_, hle⟩ => Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.dbl_eqv_scale2_pos1 x)))))
theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := fun x ⟨hge, _⟩ => Dyad.eqv_trans (DyadHomeo.genx_of_ge_one hge)
    (Dyad.eqv_trans (Dyad.addOne_eqv_add_one x) (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one)))))
theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := fun x ⟨_, hle⟩ => Dyad.eqv_trans (DyadHomeo.genX_of_le_two hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.half_eqv_scale2_neg1 x)))))
theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := fun x ⟨hge, _⟩ => by
  have h2 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x ⟨-1, 0⟩) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.neg_mul, Int.one_mul]; have : x.num - (2 ^ x.exp : Int) = x.num + -(2 ^ x.exp : Int) := (by omega); rw [this]
  exact Dyad.eqv_trans (DyadHomeo.genX_of_ge_two hge) (Dyad.eqv_trans h2 (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _)))))
theorem pieceLiftLow_sound (h : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift h) := fun x ⟨_, hle⟩ => Dyad.eqv_trans (DyadHomeo.lift_of_le_one h hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))
theorem ray_coalesce_sound {r1 r2 : MergedBitPiece} {h : DyadHomeo} (hr1 : r1.hi = none) (hr2 : r2.hi = none) (hsl : r1.slope = r2.slope) (hoff : Dyad.Eqv r1.offset r2.offset) (hs1 : r1.Sound h) (hs2 : r2.Sound h) :
    MergedBitPiece.Sound ⟨Dyad.minD r1.lo r2.lo, none, r1.slope, r1.offset⟩ h := by
  intro x hx; cases (Dyad.minD_le_iff r1.lo r2.lo x).mp hx.1 with
  | inl h1 => exact hs1 x ⟨h1, by rw [hr1]; trivial⟩
  | inr h2 =>
    have hval := hs2 x ⟨h2, by rw [hr2]; trivial⟩
    have hEq : Dyad.Eqv (r2.apply x) (MergedBitPiece.apply ⟨Dyad.minD r1.lo r2.lo, none, r1.slope, r1.offset⟩ x) := by
      refine Dyad.eqv_trans (r2.apply_eqv_std x) (Dyad.eqv_trans ?_ (Dyad.eqv_symm (MergedBitPiece.apply_eqv_std _ x)))
      dsimp only; rw [hsl]; exact Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hoff)
    exact Dyad.eqv_trans hval hEq

end MergedBitPiece
/-- Concrete Okasaki Red-Black `GateIntervalTree` storing exact closed-interval `MergedBitPiece`s! -/
inductive RBColor where | red | blk deriving DecidableEq
def pieceLt (a b : MergedBitPiece) : Bool := Dyad.ltb a.lo b.lo
inductive GateIntervalTree where
  | leaf : GateIntervalTree
  | node (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : GateIntervalTree
  deriving DecidableEq
def gateTreeSize : GateIntervalTree → Nat | .leaf => 0 | .node _ l _ r => gateTreeSize l + 1 + gateTreeSize r
def gateTreeHeight : GateIntervalTree → Nat | .leaf => 0 | .node _ l _ r => max (gateTreeHeight l) (gateTreeHeight r) + 1
def gateTreeMem (x : MergedBitPiece) : GateIntervalTree → Prop | .leaf => False | .node _ l k r => x = k ∨ gateTreeMem x l ∨ gateTreeMem x r
def rbIsBlack : GateIntervalTree → Prop | .leaf => True | .node .blk _ _ _ => True | .node .red _ _ _ => False
def gateRBInv : Nat → GateIntervalTree → Prop
  | bh, .leaf => bh = 0 | bh, .node .blk l _ r => ∃ bh', bh = bh' + 1 ∧ gateRBInv bh' l ∧ gateRBInv bh' r | bh, .node .red l _ r => rbIsBlack l ∧ rbIsBlack r ∧ gateRBInv bh l ∧ gateRBInv bh r
def gateRBAlmost (bh : Nat) : GateIntervalTree → Prop
  | .leaf => bh = 0 | .node .blk l _ r => ∃ bh', bh = bh' + 1 ∧ gateRBInv bh' l ∧ gateRBInv bh' r | .node .red l _ r => gateRBInv bh l ∧ gateRBInv bh r
theorem gateRBInv_to_almost {bh : Nat} {t : GateIntervalTree} (h : gateRBInv bh t) : gateRBAlmost bh t := by cases t with | leaf => exact h | node c _ _ _ => cases c with | blk => exact h | red => exact ⟨h.2.2.1, h.2.2.2⟩
theorem gateRBInv_size_lower : ∀ {bh : Nat} {t : GateIntervalTree}, gateRBInv bh t → 2 ^ bh ≤ gateTreeSize t + 1 := by
  intro bh t; induction t generalizing bh with
  | leaf => intro h; rw [gateRBInv] at h; subst h; decide
  | node c l k r ihl ihr =>
    intro h; cases c with
    | blk => rcases h with ⟨bh', rfl, hl, hr⟩; have := ihl hl; have := ihr hr; rw [Nat.pow_succ]; unfold gateTreeSize; omega
    | red => rcases h with ⟨_, _, hl, hr⟩; have := ihl hl; have := ihr hr; unfold gateTreeSize; omega
theorem gateRBInv_height_le : ∀ {bh : Nat} {t : GateIntervalTree}, gateRBInv bh t → (rbIsBlack t → gateTreeHeight t ≤ 2 * bh) ∧ gateTreeHeight t ≤ 2 * bh + 1 := by
  intro bh t; induction t generalizing bh with
  | leaf => intro h; rw [gateRBInv] at h; subst h; exact ⟨fun _ => Nat.le_refl 0, by decide⟩
  | node c l k r ihl ihr =>
    intro h; cases c with
    | blk => rcases h with ⟨bh', rfl, hl, hr⟩; have := (ihl hl).2; have := (ihr hr).2; unfold gateTreeHeight; exact ⟨fun _ => by omega, by omega⟩
    | red => rcases h with ⟨hbl, hbr, hl, hr⟩; have := (ihl hl).1 hbl; have := (ihr hr).1 hbr; unfold gateTreeHeight; exact ⟨fun hred => False.elim hred, by omega⟩
theorem gateRBInv_height_le_two_log2 {bh : Nat} {t : GateIntervalTree} (hblk : rbIsBlack t) (hrb : gateRBInv bh t) : gateTreeHeight t ≤ 2 * natLog2 (gateTreeSize t + 1) := by
  have hsz := gateRBInv_size_lower hrb; have hht := (gateRBInv_height_le hrb).1 hblk; have hlog : bh ≤ natLog2 (gateTreeSize t + 1) := (by rw [← natLog2_pow2 bh]; exact natLog2_mono hsz); omega
def rbBalanceL : RBColor → GateIntervalTree → MergedBitPiece → GateIntervalTree → GateIntervalTree
  | .blk, .node .red (.node .red a x b) y c, z, d => .node .red (.node .blk a x b) y (.node .blk c z d) | .blk, .node .red a x (.node .red b y c), z, d => .node .red (.node .blk a x b) y (.node .blk c z d) | c, l, k, r => .node c l k r
def rbBalanceR : RBColor → GateIntervalTree → MergedBitPiece → GateIntervalTree → GateIntervalTree
  | .blk, a, x, .node .red (.node .red b y c) z d => .node .red (.node .blk a x b) y (.node .blk c z d) | .blk, a, x, .node .red b y (.node .red c z d) => .node .red (.node .blk a x b) y (.node .blk c z d) | c, l, k, r => .node c l k r
def rbMakeBlack : GateIntervalTree → GateIntervalTree
  | .leaf => .leaf | .node _ l k r => .node .blk l k r
theorem rbBalanceL_size (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeSize (rbBalanceL c l k r) = gateTreeSize l + 1 + gateTreeSize r := by
  cases c with | red => rfl | blk => cases l with | leaf => rfl | node cl ll kl lr => cases cl with | blk => rfl | red =>
    cases ll with
    | node cll _ _ _ => cases cll with | red => simp [rbBalanceL, gateTreeSize]; omega | blk => cases lr with | leaf => rfl | node clr _ _ _ => cases clr <;> (simp [rbBalanceL, gateTreeSize]; try omega)
    | leaf => cases lr with | leaf => rfl | node clr _ _ _ => cases clr <;> (simp [rbBalanceL, gateTreeSize]; try omega)
theorem rbBalanceR_size (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeSize (rbBalanceR c l k r) = gateTreeSize l + 1 + gateTreeSize r := by
  cases c with | red => rfl | blk => cases r with | leaf => rfl | node cr rl kr rr => cases cr with | blk => rfl | red =>
    cases rl with
    | node crl _ _ _ => cases crl with | red => simp [rbBalanceR, gateTreeSize]; omega | blk => cases rr with | leaf => rfl | node crr _ _ _ => cases crr <;> (simp [rbBalanceR, gateTreeSize]; try omega)
    | leaf => cases rr with | leaf => rfl | node crr _ _ _ => cases crr <;> (simp [rbBalanceR, gateTreeSize]; try omega)
theorem rbMakeBlack_size (t : GateIntervalTree) : gateTreeSize (rbMakeBlack t) = gateTreeSize t := by cases t <;> rfl
theorem rbMakeBlack_mem (q : MergedBitPiece) (t : GateIntervalTree) : gateTreeMem q (rbMakeBlack t) ↔ gateTreeMem q t := by cases t <;> rfl
theorem rbBalanceL_mem (q : MergedBitPiece) (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeMem q (rbBalanceL c l k r) → q = k ∨ gateTreeMem q l ∨ gateTreeMem q r := by
  cases c with | red => exact id | blk => cases l with | leaf => exact id | node cl ll kl lr => cases cl with | blk => exact id | red =>
    cases ll with
    | node cll _ _ _ => cases cll with
      | red => intro h; simp only [rbBalanceL, gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h) <;> simp [*]
      | blk => cases lr with | leaf => exact id | node clr _ _ _ => cases clr with | blk => exact id | red =>
        intro h; simp only [rbBalanceL, gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h) <;> simp [*]
    | leaf => cases lr with | leaf => exact id | node clr _ _ _ => cases clr with | blk => exact id | red =>
      intro h; simp only [rbBalanceL, gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h) <;> simp [*]
theorem rbBalanceR_mem (q : MergedBitPiece) (c : RBColor) (l : GateIntervalTree) (k : MergedBitPiece) (r : GateIntervalTree) : gateTreeMem q (rbBalanceR c l k r) → q = k ∨ gateTreeMem q l ∨ gateTreeMem q r := by
  cases c with | red => exact id | blk => cases r with | leaf => exact id | node cr rl kr rr => cases cr with | blk => exact id | red =>
    cases rl with
    | node crl _ _ _ => cases crl with
      | red => intro h; simp only [rbBalanceR, gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h) <;> simp [*]
      | blk => cases rr with | leaf => exact id | node crr _ _ _ => cases crr with | blk => exact id | red =>
        intro h; simp only [rbBalanceR, gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h) <;> simp [*]
    | leaf => cases rr with | leaf => exact id | node crr _ _ _ => cases crr with | blk => exact id | red =>
      intro h; simp only [rbBalanceR, gateTreeMem] at h ⊢; rcases h with rfl | (rfl | h | h) | (rfl | h | h) <;> simp [*]
theorem rbBalanceL_rb {bh : Nat} {l r : GateIntervalTree} {k : MergedBitPiece} (hl : gateRBAlmost bh l) (hr : gateRBInv bh r) : gateRBInv (bh + 1) (rbBalanceL .blk l k r) := by
  cases l with | leaf => exact ⟨bh, rfl, hl, hr⟩ | node cl ll kl lr => cases cl with | blk => exact ⟨bh, rfl, hl, hr⟩ | red =>
    rcases hl with ⟨hll, hlr⟩; cases ll with
    | node cll _ _ _ => cases cll with
      | red => rcases hll with ⟨_, _, h1, h2⟩; simp only [rbBalanceL, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, h1, h2⟩, ⟨bh, rfl, hlr, hr⟩⟩
      | blk => cases lr with
        | leaf => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
        | node clr _ _ _ => cases clr with
          | red => rcases hlr with ⟨_, _, h1, h2⟩; simp only [rbBalanceL, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hll, h1⟩, ⟨bh, rfl, h2, hr⟩⟩
          | blk => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
    | leaf => cases lr with
      | leaf => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
      | node clr _ _ _ => cases clr with
        | red => rcases hlr with ⟨_, _, h1, h2⟩; simp only [rbBalanceL, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hll, h1⟩, ⟨bh, rfl, h2, hr⟩⟩
        | blk => exact ⟨bh, rfl, ⟨trivial, trivial, hll, hlr⟩, hr⟩
theorem rbBalanceR_rb {bh : Nat} {l r : GateIntervalTree} {k : MergedBitPiece} (hl : gateRBInv bh l) (hr : gateRBAlmost bh r) : gateRBInv (bh + 1) (rbBalanceR .blk l k r) := by
  cases r with | leaf => exact ⟨bh, rfl, hl, hr⟩ | node cr rl kr rr => cases cr with | blk => exact ⟨bh, rfl, hl, hr⟩ | red =>
    rcases hr with ⟨hrl, hrr⟩; cases rl with
    | node crl _ _ _ => cases crl with
      | red => rcases hrl with ⟨_, _, h1, h2⟩; simp only [rbBalanceR, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hl, h1⟩, ⟨bh, rfl, h2, hrr⟩⟩
      | blk => cases rr with
        | leaf => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
        | node crr _ _ _ => cases crr with
          | red => rcases hrr with ⟨_, _, h1, h2⟩; simp only [rbBalanceR, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h1, h2⟩⟩
          | blk => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
    | leaf => cases rr with
      | leaf => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
      | node crr _ _ _ => cases crr with
        | red => rcases hrr with ⟨_, _, h1, h2⟩; simp only [rbBalanceR, gateRBInv]; exact ⟨trivial, trivial, ⟨bh, rfl, hl, hrl⟩, ⟨bh, rfl, h1, h2⟩⟩
        | blk => exact ⟨bh, rfl, hl, ⟨trivial, trivial, hrl, hrr⟩⟩
def gateRBInsertAux (x : MergedBitPiece) : GateIntervalTree → GateIntervalTree × Nat
  | .leaf => (.node .red .leaf x .leaf, 1)
  | .node c l k r =>
    if pieceLt x k then let (l', w) := gateRBInsertAux x l; (rbBalanceL c l' k r, w + 1)
    else if pieceLt k x then let (r', w) := gateRBInsertAux x r; (rbBalanceR c l k r', w + 1)
    else (.node c l x r, 1)
def gateRBInsert (x : MergedBitPiece) (t : GateIntervalTree) : GateIntervalTree × Nat :=
  let (t', w) := gateRBInsertAux x t; (rbMakeBlack t', w + 1)
def gateRBLookup (x : Dyad) : GateIntervalTree → Option MergedBitPiece × Nat
  | .leaf => (none, 1)
  | .node _ l k r =>
    if k.inDomBool x then (some k, 1)
    else if Dyad.ltb x k.lo then let (res, w) := gateRBLookup x l; (res, w + 1)
    else let (res, w) := gateRBLookup x r; (res, w + 1)
theorem gateRBLookup_steps_le (x : Dyad) (t : GateIntervalTree) : (gateRBLookup x t).2 ≤ gateTreeHeight t + 1 := by
  induction t with
  | leaf => exact Nat.le_refl 1
  | node _ l k r ihl ihr =>
    unfold gateRBLookup gateTreeHeight
    by_cases h1 : k.inDomBool x = true
    · rw [if_pos h1]; omega
    · rw [if_neg h1]; by_cases h2 : Dyad.ltb x k.lo = true
      · rw [if_pos h2]; dsimp only; omega
      · rw [if_neg h2]; dsimp only; omega
theorem gateRBLookup_some_mem_and_inDom (x : Dyad) : ∀ (t : GateIntervalTree) (pc : MergedBitPiece), (gateRBLookup x t).1 = some pc → gateTreeMem pc t ∧ pc.InDom x := by
  intro t; induction t with
  | leaf => intro _ h; cases h
  | node _ l k r ihl ihr =>
    intro pc h; unfold gateRBLookup at h
    by_cases h1 : k.inDomBool x = true
    · rw [if_pos h1] at h; cases h; exact ⟨Or.inl rfl, (MergedBitPiece.inDomBool_true_iff k x).mp h1⟩
    · rw [if_neg h1] at h; by_cases h2 : Dyad.ltb x k.lo = true
      · rw [if_pos h2] at h; dsimp only at h; have ⟨hm, hd⟩ := ihl pc h; exact ⟨Or.inr (Or.inl hm), hd⟩
      · rw [if_neg h2] at h; dsimp only at h; have ⟨hm, hd⟩ := ihr pc h; exact ⟨Or.inr (Or.inr hm), hd⟩
theorem gateRBInsertAux_mem (x q : MergedBitPiece) : ∀ (t : GateIntervalTree), gateTreeMem q (gateRBInsertAux x t).1 → q = x ∨ gateTreeMem q t := by
  intro t; induction t with
  | leaf => intro h; simp only [gateRBInsertAux, gateTreeMem] at h; rcases h with rfl | h | h; exact Or.inl rfl; cases h; cases h
  | node c l k r ihl ihr =>
    intro h; unfold gateRBInsertAux at h; by_cases h1 : pieceLt x k = true
    · rw [if_pos h1] at h; dsimp only at h; rcases rbBalanceL_mem q c _ k r h with rfl | hl | hr
      · exact Or.inr (Or.inl rfl)
      · rcases ihl hl with rfl | hm; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hr))
    · rw [if_neg h1] at h; by_cases h2 : pieceLt k x = true
      · rw [if_pos h2] at h; dsimp only at h; rcases rbBalanceR_mem q c l k _ h with rfl | hl | hr
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hl))
        · rcases ihr hr with rfl | hm; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr hm))
      · rw [if_neg h2] at h; simp only [gateTreeMem] at h; rcases h with rfl | hl | hr
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hl))
        · exact Or.inr (Or.inr (Or.inr hr))
theorem gateRBInsert_mem (x q : MergedBitPiece) (t : GateIntervalTree) (h : gateTreeMem q (gateRBInsert x t).1) : q = x ∨ gateTreeMem q t := gateRBInsertAux_mem x q t ((rbMakeBlack_mem q _).mp h)
theorem gateRBInsertAux_spec (x : MergedBitPiece) : ∀ (bh : Nat) (t : GateIntervalTree), gateRBInv bh t →
    let res := gateRBInsertAux x t
    (rbIsBlack t → gateRBInv bh res.1) ∧ gateRBAlmost bh res.1 ∧ (gateTreeSize res.1 = gateTreeSize t ∨ gateTreeSize res.1 = gateTreeSize t + 1) ∧ res.2 ≤ gateTreeHeight t + 1 := by
  intro bh t; induction t generalizing bh with
  | leaf => intro h; rw [gateRBInv] at h; subst h; unfold gateRBInsertAux gateTreeSize gateTreeHeight; exact ⟨fun _ => ⟨trivial, trivial, rfl, rfl⟩, ⟨rfl, rfl⟩, Or.inr rfl, Nat.le_refl 1⟩
  | node c l k r ihl ihr =>
    intro h; unfold gateRBInsertAux
    by_cases h1 : pieceLt x k = true
    · rw [if_pos h1]; cases c with
      | blk =>
        rcases h with ⟨bh', rfl, hl, hr⟩; have ih := ihl bh' hl; dsimp only at ih ⊢
        have hrb := rbBalanceL_rb (k := k) ih.2.1 hr; refine ⟨fun _ => hrb, gateRBInv_to_almost hrb, ?_, by unfold gateTreeHeight; omega⟩
        rw [rbBalanceL_size]; rcases ih.2.2.1 with h' | h'
        · exact Or.inl (by simp only [gateTreeSize, h'])
        · exact Or.inr (by simp only [gateTreeSize, h']; omega)
      | red =>
        rcases h with ⟨hbl, hbr, hl, hr⟩; have ih := ihl bh hl; dsimp only at ih ⊢
        refine ⟨fun hred => False.elim hred, ⟨ih.1 hbl, hr⟩, ?_, by unfold gateTreeHeight; omega⟩
        rw [rbBalanceL_size]; rcases ih.2.2.1 with h' | h'
        · exact Or.inl (by simp only [gateTreeSize, h'])
        · exact Or.inr (by simp only [gateTreeSize, h']; omega)
    · rw [if_neg h1]; by_cases h2 : pieceLt k x = true
      · rw [if_pos h2]; cases c with
        | blk =>
          rcases h with ⟨bh', rfl, hl, hr⟩; have ih := ihr bh' hr; dsimp only at ih ⊢
          have hrb := rbBalanceR_rb (k := k) hl ih.2.1; refine ⟨fun _ => hrb, gateRBInv_to_almost hrb, ?_, by unfold gateTreeHeight; omega⟩
          rw [rbBalanceR_size]; rcases ih.2.2.1 with h' | h'
          · exact Or.inl (by simp only [gateTreeSize, h'])
          · exact Or.inr (by simp only [gateTreeSize, h']; omega)
        | red =>
          rcases h with ⟨hbl, hbr, hl, hr⟩; have ih := ihr bh hr; dsimp only at ih ⊢
          refine ⟨fun hred => False.elim hred, ⟨hl, ih.1 hbr⟩, ?_, by unfold gateTreeHeight; omega⟩
          rw [rbBalanceR_size]; rcases ih.2.2.1 with h' | h'
          · exact Or.inl (by simp only [gateTreeSize, h'])
          · exact Or.inr (by simp only [gateTreeSize, h']; omega)
      · rw [if_neg h2]; dsimp only
        have hx : gateRBInv bh (.node c l x r) := by cases c <;> exact h
        exact ⟨fun _ => hx, gateRBInv_to_almost hx, Or.inl rfl, by unfold gateTreeHeight; omega⟩
theorem gateRBInsert_spec (x : MergedBitPiece) {bh : Nat} {t : GateIntervalTree} (hblk : rbIsBlack t) (hrb : gateRBInv bh t) :
    let res := gateRBInsert x t
    rbIsBlack res.1 ∧ (∃ bh', gateRBInv bh' res.1) ∧ (gateTreeSize res.1 = gateTreeSize t ∨ gateTreeSize res.1 = gateTreeSize t + 1) ∧ res.2 ≤ gateTreeHeight t + 2 := by
  have h := gateRBInsertAux_spec x bh t hrb; unfold gateRBInsert; dsimp only at h ⊢; have hinv := h.1 hblk
  have hrb' : rbIsBlack (rbMakeBlack (gateRBInsertAux x t).1) ∧ ∃ bh', gateRBInv bh' (rbMakeBlack (gateRBInsertAux x t).1) := by
    cases ht : (gateRBInsertAux x t).1 with
    | leaf => exact ⟨trivial, bh, by rw [ht] at hinv; exact hinv⟩
    | node c l k r =>
      rw [ht] at hinv; cases c with
      | blk => exact ⟨trivial, bh, hinv⟩ | red => exact ⟨trivial, bh + 1, ⟨bh, rfl, hinv.2.2.1, hinv.2.2.2⟩⟩
  exact ⟨hrb'.1, hrb'.2, by rw [rbMakeBlack_size]; exact h.2.2.1, by omega⟩
/-- Per-gate `OnlineGateCache` storing high ray + Okasaki RB `GateIntervalTree` + exact `misses`/`merges`. -/
structure OnlineGateCache where
  ray    : Option MergedBitPiece
  cells  : GateIntervalTree
  misses : Nat
  merges : Nat
  deriving DecidableEq
def emptyGateCache : OnlineGateCache := ⟨none, .leaf, 0, 0⟩
def gateCacheEntries (gc : OnlineGateCache) : Nat := (match gc.ray with | none => 0 | some _ => 1) + gateTreeSize gc.cells
def GateCacheBalanced (gc : OnlineGateCache) : Prop := rbIsBlack gc.cells ∧ ∃ bh, gateRBInv bh gc.cells
def GateCacheSound (h : DyadHomeo) (gc : OnlineGateCache) : Prop := (∀ r, gc.ray = some r → r.hi = none ∧ r.Sound h) ∧ (∀ pc, gateTreeMem pc gc.cells → pc.Sound h)
theorem gateCacheBalanced_empty : GateCacheBalanced emptyGateCache := ⟨trivial, 0, rfl⟩
theorem gateCacheSound_empty (h : DyadHomeo) : GateCacheSound h emptyGateCache := ⟨(fun _ hr => by cases hr), fun _ hm => False.elim hm⟩
theorem theorem_gateIntervalTree_height_le_2logW {gc : OnlineGateCache} {W : Nat} (hb : GateCacheBalanced gc) (hW : gateCacheEntries gc ≤ W) : gateTreeHeight gc.cells ≤ 2 * natLog2 (W + 1) := by
  rcases hb with ⟨hblk, bh, hrb⟩
  exact Nat.le_trans (gateRBInv_height_le_two_log2 hblk hrb) (Nat.mul_le_mul_left 2 (natLog2_mono (by unfold gateCacheEntries at hW; omega)))
def lookupGateCache (gc : OnlineGateCache) (x : Dyad) : Option MergedBitPiece × Nat :=
  match gc.ray with
  | some r => if r.inDomBool x then (some r, 1) else let (o, s) := gateRBLookup x gc.cells; (o, s + 1)
  | none => let (o, s) := gateRBLookup x gc.cells; (o, s + 1)
theorem lookupGateCache_spec (h : DyadHomeo) (gc : OnlineGateCache) (x : Dyad) (W : Nat) (hb : GateCacheBalanced gc) (hs : GateCacheSound h gc) (hW : gateCacheEntries gc ≤ W) :
    let res := lookupGateCache gc x
    res.2 ≤ 2 * natLog2 (W + 1) + 2 ∧ (∀ pc, res.1 = some pc → pc.Sound h ∧ pc.InDom x) := by
  have hht := theorem_gateIntervalTree_height_le_2logW hb hW; have hst := gateRBLookup_steps_le x gc.cells
  unfold lookupGateCache; cases hr : gc.ray with
  | none => dsimp only; refine ⟨by omega, fun pc hpc => ?_⟩; have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc hpc; exact ⟨hs.2 pc hm, hd⟩
  | some r =>
    dsimp only; by_cases hdom : r.inDomBool x = true
    · rw [if_pos hdom]; dsimp only; exact ⟨by omega, fun pc hpc => by cases hpc; exact ⟨(hs.1 r hr).2, (MergedBitPiece.inDomBool_true_iff r x).mp hdom⟩⟩
    · rw [if_neg hdom]; dsimp only; refine ⟨by omega, fun pc hpc => ?_⟩; have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc hpc; exact ⟨hs.2 pc hm, hd⟩
def insertGateCache (useCoalesce : Bool) (gc : OnlineGateCache) (pc : MergedBitPiece) : OnlineGateCache × Nat × Nat :=
  match pc.hi with
  | none =>
    match gc.ray with
    | none => ({ gc with ray := some pc, misses := gc.misses + 1 }, 0, 1)
    | some r0 =>
      if useCoalesce && (r0.slope == pc.slope) && Dyad.eqvb r0.offset pc.offset then
        ({ gc with ray := some ⟨Dyad.minD r0.lo pc.lo, none, r0.slope, r0.offset⟩, misses := gc.misses + 1, merges := gc.merges + 1 }, 1, 1)
      else
        let (t', s) := gateRBInsert pc gc.cells
        let dm := if gateTreeSize t' == gateTreeSize gc.cells then 1 else 0
        ({ gc with cells := t', misses := gc.misses + 1, merges := gc.merges + dm }, dm, s + 1)
  | some _ =>
    let (t', s) := gateRBInsert pc gc.cells
    let dm := if gateTreeSize t' == gateTreeSize gc.cells then 1 else 0
    ({ gc with cells := t', misses := gc.misses + 1, merges := gc.merges + dm }, dm, s + 1)
theorem insertGateCache_spec (useCoalesce : Bool) (h : DyadHomeo) (gc : OnlineGateCache) (pc : MergedBitPiece) (W : Nat) (hb : GateCacheBalanced gc) (hs : GateCacheSound h gc) (hpS : pc.Sound h) (hW : gateCacheEntries gc ≤ W) :
    let res := insertGateCache useCoalesce gc pc
    GateCacheBalanced res.1 ∧ GateCacheSound h res.1 ∧ res.1.misses = gc.misses + 1 ∧ res.1.merges = gc.merges + res.2.1 ∧ gateCacheEntries res.1 + res.2.1 = gateCacheEntries gc + 1 ∧ res.2.2 ≤ 2 * natLog2 (W + 1) + 3 := by
  have hht := theorem_gateIntervalTree_height_le_2logW hb hW
  rcases hb with ⟨hblk, bh, hrb⟩
  have hins := gateRBInsert_spec pc hblk hrb
  have hTreeBranch : let t' := (gateRBInsert pc gc.cells).1; let s := (gateRBInsert pc gc.cells).2
      let dm := if gateTreeSize t' == gateTreeSize gc.cells then 1 else 0
      GateCacheBalanced { gc with cells := t', misses := gc.misses + 1, merges := gc.merges + dm } ∧ GateCacheSound h { gc with cells := t', misses := gc.misses + 1, merges := gc.merges + dm } ∧
      gateCacheEntries { gc with cells := t', misses := gc.misses + 1, merges := gc.merges + dm } + dm = gateCacheEntries gc + 1 ∧ s + 1 ≤ 2 * natLog2 (W + 1) + 3 := by
    dsimp only; refine ⟨⟨hins.1, hins.2.1⟩, ⟨hs.1, fun q hq => (gateRBInsert_mem pc q gc.cells hq).elim (fun e => e ▸ hpS) (hs.2 q)⟩, ?_, by omega⟩; unfold gateCacheEntries; dsimp only
    rcases hins.2.2.1 with heq | hinc
    · rw [heq, show (gateTreeSize gc.cells == gateTreeSize gc.cells) = true from decide_eq_true rfl]; simp only [↓reduceIte]
    · rw [hinc, show (gateTreeSize gc.cells + 1 == gateTreeSize gc.cells) = false from decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  unfold insertGateCache; cases hhi : pc.hi with
  | some _ => dsimp only; exact ⟨hTreeBranch.1, hTreeBranch.2.1, rfl, rfl, hTreeBranch.2.2.1, hTreeBranch.2.2.2⟩
  | none =>
    cases hr : gc.ray with
    | none => dsimp only; refine ⟨⟨hblk, bh, hrb⟩, ⟨fun r hr' => by cases hr'; exact ⟨hhi, hpS⟩, hs.2⟩, rfl, rfl, ?_, by omega⟩; unfold gateCacheEntries; rw [hr]; dsimp only; omega
    | some r0 =>
      dsimp only
      by_cases hc : (useCoalesce && (r0.slope == pc.slope) && Dyad.eqvb r0.offset pc.offset) = true
      · rw [if_pos hc]; dsimp only; have hsl : r0.slope = pc.slope := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).2; have hoff : Dyad.Eqv r0.offset pc.offset := Dyad.eqvb_true_iff.mp ((Bool.and_eq_true _ _).mp hc).2
        refine ⟨⟨hblk, bh, hrb⟩, ⟨fun r hr' => by cases hr'; exact ⟨rfl, MergedBitPiece.ray_coalesce_sound (hs.1 r0 hr).1 hhi hsl hoff (hs.1 r0 hr).2 hpS⟩, hs.2⟩, rfl, rfl, ?_, by omega⟩
        unfold gateCacheEntries; rw [hr]
      · rw [if_neg hc]; dsimp only; rw [← hr]; exact ⟨hTreeBranch.1, hTreeBranch.2.1, rfl, rfl, hTreeBranch.2.2.1, hTreeBranch.2.2.2⟩
def GateCacheUncachedAt (gc : OnlineGateCache) (x : Dyad) : Prop := (∀ r, gc.ray = some r → ¬ r.InDom x) ∧ (∀ pc, gateTreeMem pc gc.cells → ¬ pc.InDom x)
theorem gateCacheUncachedAt_empty (x : Dyad) : GateCacheUncachedAt emptyGateCache x := ⟨(fun _ h => by cases h), fun _ h => False.elim h⟩
theorem lookupGateCache_none_of_uncached {gc : OnlineGateCache} {x : Dyad} (h : GateCacheUncachedAt gc x) : (lookupGateCache gc x).1 = none := by
  have hTreeNone : (gateRBLookup x gc.cells).1 = none := by
    cases hlu : (gateRBLookup x gc.cells).1 with
    | none => rfl | some pc => have ⟨hm, hd⟩ := gateRBLookup_some_mem_and_inDom x gc.cells pc hlu; exact False.elim (h.2 pc hm hd)
  unfold lookupGateCache; cases hr : gc.ray with
  | none => exact hTreeNone
  | some r =>
    dsimp only; cases hd : r.inDomBool x with
    | true => exact False.elim (h.1 r hr ((MergedBitPiece.inDomBool_true_iff r x).mp hd)) | false => exact hTreeNone
theorem insertGateCache_preserves_uncached (useCoalesce : Bool) (gc : OnlineGateCache) (pc : MergedBitPiece) (x : Dyad) (hRayHi : ∀ r0, gc.ray = some r0 → r0.hi = none) (hOld : GateCacheUncachedAt gc x) (hNew : ¬ pc.InDom x) :
    GateCacheUncachedAt (insertGateCache useCoalesce gc pc).1 x := by
  unfold insertGateCache; cases hhi : pc.hi with
  | some _ => exact ⟨hOld.1, fun q hq => (gateRBInsert_mem pc q gc.cells hq).elim (fun e => e ▸ hNew) (hOld.2 q)⟩
  | none =>
    cases hr : gc.ray with
    | none => exact ⟨fun r hr' => by cases hr'; exact hNew, hOld.2⟩
    | some r0 =>
      dsimp only; by_cases hc : (useCoalesce && (r0.slope == pc.slope) && Dyad.eqvb r0.offset pc.offset) = true
      · rw [if_pos hc]; refine ⟨fun r hr' hIn => ?_, hOld.2⟩
        cases hr'; cases (Dyad.minD_le_iff r0.lo pc.lo x).mp hIn.1 with
        | inl h1 => exact hOld.1 r0 hr ⟨h1, by rw [hRayHi r0 hr]; trivial⟩ | inr h2 => exact hNew ⟨h2, by rw [hhi]; trivial⟩
      · rw [if_neg hc]; dsimp only; rw [← hr]; exact ⟨hOld.1, fun q hq => (gateRBInsert_mem pc q gc.cells hq).elim (fun e => e ▸ hNew) (hOld.2 q)⟩

-- =============================================================================
-- SECTION 4: LAYER 2A — GENERALIZED `BandSLP` + SEAM-CROSSING `X^m`-CONJUGATE
--            `BandForm` ROUTING (`DyadBandSupported`, `evalBandSLP`,
--            `openBoxLiftTowerSLP`, `seamStraddlingBandSLP`)
-- =============================================================================
/-- General dyadic-interval support `DyadBandSupported lo hi h`:
    fixes all `x ≤ lo` and `x ≥ hi`, and preserves `(lo, hi]`.
    Unifies unit-band (`(0, 1]`), open-box (`(lo, R]`, `R ≥ 1`), AND
    seam-straddling (`(1/2, 2]`, crossing `x = 1`) homeomorphisms! -/
def DyadBandSupported (lo hi : Dyad) (h : DyadHomeo) : Prop := (∀ x, Dyad.Le x lo → Dyad.Eqv (h.fwd x) x) ∧ (∀ x, Dyad.Le hi x → Dyad.Eqv (h.fwd x) x) ∧ (∀ x, Dyad.Lt lo x → Dyad.Le x hi → Dyad.Lt lo (h.fwd x) ∧ Dyad.Le (h.fwd x) hi)
theorem dyadBandSupported_le_mono {a : DyadHomeo} (haMono : ∀ x y, Dyad.Lt x y → Dyad.Lt (a.fwd x) (a.fwd y)) (x y : Dyad) (h : Dyad.Le x y) : Dyad.Le (a.fwd x) (a.fwd y) := by
  cases Dyad.le_or_lt y x with
  | inl hyx => exact Dyad.le_of_eqv (a.congr (Dyad.eqv_of_le_of_le h hyx)) | inr hxy => exact Dyad.le_of_lt (haMono x y hxy)
theorem dyad_add_le_add_right {a b : Dyad} (h : Dyad.Le a b) (c : Dyad) : Dyad.Le (Dyad.add a c) (Dyad.add b c) := (Dyad.add_le_iff_le_sub (a := Dyad.add b c) (b := a) (c := c)).mpr ((Dyad.le_congr (Dyad.eqv_refl a) (Dyad.eqv_symm (Dyad.sub_add_cancel b c))).mp h)
/-- **UNIVERSAL CONJUGATION BAND THEOREM**:
    For ANY strictly monotone inverse pair `(a, b)`, conjugating a `(lo, hi]`-supported map
    by `conj a b` shifts its support EXACTLY to `(b lo, b hi]`!
    Instantiates BOTH `zeroConj c` (`a = x_0^c, b = X_0^c`) AND `seamConj m` (`a = X_0^m, b = x_0^m`)! -/
theorem dyadBandSupported_conj {lo hi : Dyad} {a b G : DyadHomeo} (hab : ∀ x, Dyad.Eqv (b.fwd (a.fwd x)) x) (hba : ∀ x, Dyad.Eqv (a.fwd (b.fwd x)) x) (haM : ∀ x y, Dyad.Lt x y → Dyad.Lt (a.fwd x) (a.fwd y)) (hbM : ∀ x y, Dyad.Lt x y → Dyad.Lt (b.fwd x) (b.fwd y))
    (hG : DyadBandSupported lo hi G) :
    DyadBandSupported (b.fwd lo) (b.fwd hi) (DyadHomeo.conj a b G) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hlo hhi => ?_⟩
  · have hax : Dyad.Le (a.fwd x) lo :=
      (Dyad.le_congr (Dyad.eqv_refl _) (hba lo)).mp (dyadBandSupported_le_mono haM x (b.fwd lo) hx)
    exact Dyad.eqv_trans (b.congr (hG.1 _ hax)) (hab x)
  · have hax : Dyad.Le hi (a.fwd x) :=
      (Dyad.le_congr (hba hi) (Dyad.eqv_refl _)).mp (dyadBandSupported_le_mono haM (b.fwd hi) x hx)
    exact Dyad.eqv_trans (b.congr (hG.2.1 _ hax)) (hab x)
  · have h1 : Dyad.Lt lo (a.fwd x) := (Dyad.lt_congr (hba lo) (Dyad.eqv_refl _)).mp (haM _ _ hlo)
    have h2 : Dyad.Le (a.fwd x) hi := (Dyad.le_congr (Dyad.eqv_refl _) (hba hi)).mp (dyadBandSupported_le_mono haM _ _ hhi); have hGax := hG.2.2 _ h1 h2; exact ⟨hbM _ _ hGax.1, dyadBandSupported_le_mono hbM _ _ hGax.2⟩
theorem dyadBandSupported_zeroConj (c : Nat) {lo hi : Dyad} {G : DyadHomeo} (hG : DyadBandSupported lo hi G) : DyadBandSupported ((DyadHomeo.iterPow DyadHomeo.genX c).fwd lo) ((DyadHomeo.iterPow DyadHomeo.genX c).fwd hi) (zeroConj c G) :=
  dyadBandSupported_conj (DyadHomeo.iterPow_genx_genX_cancel c) (DyadHomeo.iterPow_genX_genx_cancel c)
    (fun _ _ h => DyadHomeo.iterPow_genx_monoLt c h) (fun _ _ h => DyadHomeo.iterPow_genX_monoLt c h) hG
theorem dyadBandSupported_seamConj (m : Nat) {lo hi : Dyad} {G : DyadHomeo} (hG : DyadBandSupported lo hi G) : DyadBandSupported ((DyadHomeo.iterPow DyadHomeo.genx m).fwd lo) ((DyadHomeo.iterPow DyadHomeo.genx m).fwd hi) (seamConj m G) :=
  dyadBandSupported_conj (DyadHomeo.iterPow_genX_genx_cancel m) (DyadHomeo.iterPow_genx_genX_cancel m)
    (fun _ _ h => DyadHomeo.iterPow_genX_monoLt m h) (fun _ _ h => DyadHomeo.iterPow_genx_monoLt m h) hG
theorem dyadBandSupported_iterLift (s : Nat) {lo hi : Dyad} {G : DyadHomeo} (hlo0 : Dyad.Le Dyad.zero lo) (hG : DyadBandSupported lo hi G) : DyadBandSupported (Dyad.add lo (Dyad.ofNat s)) (Dyad.add hi (Dyad.ofNat s)) (DyadHomeo.iterLift s G) := by
  have hL := DyadHomeo.theorem_lift_bandSupported_shift_exact s G
  have hFixLeS : ∀ x, Dyad.Le x (Dyad.ofNat s) → Dyad.Eqv ((DyadHomeo.iterLift s G).fwd x) x := by
    intro x hx
    cases Dyad.le_or_lt x Dyad.zero with
    | inl hx0 =>
      induction s with
      | zero => exact hG.1 x (Dyad.le_trans hx0 hlo0) | succ m _ => exact DyadHomeo.lift_of_le_one _ (Dyad.le_trans hx0 (by unfold Dyad.Le Dyad.zero Dyad.one; decide))
    | inr hx0 => exact hL.1 x hx0 hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hlo hhi => ?_⟩
  · cases Dyad.le_or_lt x (Dyad.ofNat s) with
    | inl hxs => exact hFixLeS x hxs
    | inr hxs => have hsub : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) lo := (Dyad.le_add_iff_sub_le (a := x) (b := lo) (c := Dyad.ofNat s)).mp hx; exact Dyad.eqv_trans (hL.2.1 x hxs) (Dyad.eqv_trans (Dyad.add_congr (hG.1 _ hsub) (Dyad.eqv_refl _)) (Dyad.add_sub_cancel x _))
  · cases Dyad.le_or_lt x (Dyad.ofNat s) with
    | inl hle => exact hFixLeS x hle
    | inr hgt =>
      have hsub : Dyad.Le hi (Dyad.sub x (Dyad.ofNat s)) := (Dyad.add_le_iff_le_sub (a := x) (b := hi) (c := Dyad.ofNat s)).mp hx; exact Dyad.eqv_trans (hL.2.1 x hgt) (Dyad.eqv_trans (Dyad.add_congr (hG.2.1 _ hsub) (Dyad.eqv_refl _)) (Dyad.add_sub_cancel x _))
  · have hsle : Dyad.Le (Dyad.ofNat s) (Dyad.add lo (Dyad.ofNat s)) := by
      have := dyad_add_le_add_right hlo0 (Dyad.ofNat s); exact (Dyad.le_congr (Dyad.eqv_trans (Dyad.add_comm Dyad.zero _) (Dyad.add_zero _)) (Dyad.eqv_refl _)).mp this
    have hxs : Dyad.Lt (Dyad.ofNat s) x := Dyad.lt_of_le_of_lt hsle hlo; have h1 : Dyad.Lt lo (Dyad.sub x (Dyad.ofNat s)) := (Dyad.add_lt_iff_lt_sub (a := x) (b := lo) (c := Dyad.ofNat s)).mp hlo
    have h2 : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) hi := (Dyad.le_add_iff_sub_le (a := x) (b := hi) (c := Dyad.ofNat s)).mp hhi; have hGsub := hG.2.2 _ h1 h2; have hLx := hL.2.1 x hxs
    have hlt' : Dyad.Lt (Dyad.add lo (Dyad.ofNat s)) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s)) := (Dyad.add_lt_iff_lt_sub (a := Dyad.add _ (Dyad.ofNat s)) (b := lo) (c := Dyad.ofNat s)).mpr
        ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hGsub.1)
    have hle' : Dyad.Le (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s)) (Dyad.add hi (Dyad.ofNat s)) := dyad_add_le_add_right hGsub.2 (Dyad.ofNat s)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hLx)).mp hlt', (Dyad.le_congr (Dyad.eqv_symm hLx) (Dyad.eqv_refl _)).mp hle'⟩
theorem dyadBandSupported_sameComp {lo hi : Dyad} {A B : DyadHomeo} (hA : DyadBandSupported lo hi A) (hB : DyadBandSupported lo hi B) : DyadBandSupported lo hi (DyadHomeo.comp A B) :=
  ⟨fun x hx => Dyad.eqv_trans (hB.1 _ (Dyad.le_trans (Dyad.le_of_eqv (hA.1 x hx)) hx)) (hA.1 x hx), fun x hx => Dyad.eqv_trans (hB.2.1 _ (Dyad.le_trans hx (Dyad.le_of_eqv (Dyad.eqv_symm (hA.2.1 x hx))))) (hA.2.1 x hx),
   fun x hlo hhi => let hAx := hA.2.2 x hlo hhi; hB.2.2 _ hAx.1 hAx.2⟩
theorem dyadBandSupported_disjComp {loA hiA loB hiB : Dyad} {A B : DyadHomeo} (hAord : Dyad.Le loA hiA) (hDisj : Dyad.Le hiA loB) (hBord : Dyad.Le loB hiB) (hA : DyadBandSupported loA hiA A) (hB : DyadBandSupported loB hiB B) :
    let C := DyadHomeo.comp A B
    (∀ x, Dyad.Le x hiA → Dyad.Eqv (C.fwd x) (A.fwd x)) ∧ (∀ x, Dyad.Lt hiA x → Dyad.Le x loB → Dyad.Eqv (C.fwd x) x) ∧ (∀ x, Dyad.Le loB x → Dyad.Eqv (C.fwd x) (B.fwd x)) ∧ DyadBandSupported loA hiB C := by
  dsimp only
  have hInA : ∀ x, Dyad.Le x hiA → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) (A.fwd x) := by
    intro x hx
    cases Dyad.le_or_lt x loA with
    | inl hle => exact hB.1 _ (Dyad.le_trans (Dyad.le_of_eqv (hA.1 x hle)) (Dyad.le_trans hle (Dyad.le_trans hAord hDisj))) | inr hgt => exact hB.1 _ (Dyad.le_trans (hA.2.2 x hgt hx).2 hDisj)
  have hGap : ∀ x, Dyad.Lt hiA x → Dyad.Le x loB → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) x := fun x hgt hle => Dyad.eqv_trans (hB.1 _ (Dyad.le_trans (Dyad.le_of_eqv (hA.2.1 x (Dyad.le_of_lt hgt))) hle)) (hA.2.1 x (Dyad.le_of_lt hgt))
  have hInB : ∀ x, Dyad.Le loB x → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) (B.fwd x) := fun x hge =>
    B.congr (hA.2.1 x (Dyad.le_trans hDisj hge))
  refine ⟨hInA, hGap, hInB, fun x hx => Dyad.eqv_trans (hInA x (Dyad.le_trans hx hAord)) (hA.1 x hx), fun x hx => Dyad.eqv_trans (hInB x (Dyad.le_trans hBord hx)) (hB.2.1 x hx), fun x hlo hhi => ?_⟩
  cases Dyad.le_or_lt x hiA with
  | inl hle => have heq := hInA x hle; have hAx := hA.2.2 x hlo hle; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hAx.1, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (Dyad.le_trans hAx.2 (Dyad.le_trans hDisj hBord))⟩
  | inr hgt =>
    cases Dyad.le_or_lt x loB with
    | inl hleB => have heq := hGap x hgt hleB; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hlo, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hhi⟩
    | inr hgtB =>
      have heq := hInB x (Dyad.le_of_lt hgtB); have hBx := hB.2.2 x hgtB hhi; exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (Dyad.lt_of_le_of_lt (Dyad.le_trans hAord hDisj) hBx.1), (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hBx.2⟩
theorem dyadBandSupported_congr_bounds {lo1 hi1 lo2 hi2 : Dyad} {h : DyadHomeo} (hlo : Dyad.Eqv lo1 lo2) (hhi : Dyad.Eqv hi1 hi2) (hB : DyadBandSupported lo1 hi1 h) : DyadBandSupported lo2 hi2 h :=
  ⟨fun x hx => hB.1 x ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm hlo)).mp hx), fun x hx => hB.2.1 x ((Dyad.le_congr (Dyad.eqv_symm hhi) (Dyad.eqv_refl x)).mp hx), fun x h1 h2 =>
     let r := hB.2.2 x ((Dyad.lt_congr (Dyad.eqv_symm hlo) (Dyad.eqv_refl x)).mp h1) ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm hhi)).mp h2)
     ⟨(Dyad.lt_congr hlo (Dyad.eqv_refl _)).mp r.1, (Dyad.le_congr (Dyad.eqv_refl _) hhi).mp r.2⟩⟩
theorem bumpPos_dyadBand : DyadBandSupported Dyad.one Dyad.three bumpPos := ⟨fun _ h => bumpPos_on_le_one h, fun _ h => bumpPos_on_ge_3 h, bumpPos_multiBand.2.2⟩
theorem unitBump0_dyadBand : DyadBandSupported ⟨1, 3⟩ ⟨1, 1⟩ unitBump0 :=
  dyadBandSupported_congr_bounds (by unfold Dyad.Eqv DyadHomeo.iterPow DyadHomeo.genX Dyad.one; decide)
    (by unfold Dyad.Eqv DyadHomeo.iterPow DyadHomeo.genX Dyad.three; decide)
    (dyadBandSupported_zeroConj 3 bumpPos_dyadBand)
theorem unitBump1_dyadBand : DyadBandSupported ⟨1, 2⟩ Dyad.one unitBump1 :=
  dyadBandSupported_congr_bounds (by unfold Dyad.Eqv DyadHomeo.iterPow DyadHomeo.genX Dyad.one; decide)
    (by unfold Dyad.Eqv DyadHomeo.iterPow DyadHomeo.genX Dyad.three; decide)
    (dyadBandSupported_zeroConj 2 bumpPos_dyadBand)
theorem unitBump2_dyadBand : DyadBandSupported ⟨1, 2⟩ Dyad.one unitBump2 := dyadBandSupported_sameComp unitBump1_dyadBand unitBump1_dyadBand
theorem openBoxGate_dyadBand : DyadBandSupported Dyad.two Dyad.four openBoxGate :=
  dyadBandSupported_congr_bounds (by unfold Dyad.Eqv Dyad.add Dyad.one Dyad.two Dyad.ofNat; decide)
    (by unfold Dyad.Eqv Dyad.add Dyad.three Dyad.four Dyad.ofNat; decide)
    (dyadBandSupported_iterLift 1 (by unfold Dyad.Le Dyad.zero Dyad.one; decide) bumpPos_dyadBand)
theorem seamBump2_dyadBand : DyadBandSupported ⟨1, 1⟩ Dyad.two seamBump2 :=
  dyadBandSupported_congr_bounds (by unfold Dyad.Eqv DyadHomeo.iterPow DyadHomeo.genx; decide)
    (by unfold Dyad.Eqv DyadHomeo.iterPow DyadHomeo.genx Dyad.two; decide)
    (dyadBandSupported_seamConj 2 unitBump0_dyadBand)
/-- **Highway #6+ Generalized `BandSLP` Gate Grammar**:
    Unifies unit-band (`baseUnit0/1/2`, `zeroShift`), open-box (`baseOpenBox`, `liftShift`), `X^m`-conjugated seam-straddling `BandForm` (`seamShift`), AND disjoint multi-band routing (`disjComp`)! -/
inductive BandSLPGate where
  | baseBumpPos : BandSLPGate
  | baseUnit0   : BandSLPGate
  | baseUnit1   : BandSLPGate
  | baseUnit2   : BandSLPGate
  | baseOpenBox : BandSLPGate
  | liftShift (s : Nat) (child : Nat) : BandSLPGate
  | zeroShift (c : Nat) (child : Nat) : BandSLPGate
  | seamShift (m : Nat) (child : Nat) : BandSLPGate
  | disjComp  (a b : Nat) : BandSLPGate
  deriving DecidableEq
abbrev BandSLPDAG := List BandSLPGate
def bandSLPBandAux (d : List BandSLPGate) : Nat → Dyad × Dyad
  | 0 => match (d[0]? : Option BandSLPGate) with
    | some .baseBumpPos => (Dyad.one, Dyad.three) | some .baseUnit0   => (⟨1, 3⟩, ⟨1, 1⟩) | some .baseUnit1   => (⟨1, 2⟩, Dyad.one) | some .baseUnit2   => (⟨1, 2⟩, Dyad.one) | some .baseOpenBox => (Dyad.two, Dyad.four)
    | _ => (Dyad.zero, Dyad.zero)
  | u + 1 => match (d[u + 1]? : Option BandSLPGate) with
    | some .baseBumpPos => (Dyad.one, Dyad.three) | some .baseUnit0   => (⟨1, 3⟩, ⟨1, 1⟩) | some .baseUnit1   => (⟨1, 2⟩, Dyad.one) | some .baseUnit2   => (⟨1, 2⟩, Dyad.one) | some .baseOpenBox => (Dyad.two, Dyad.four)
    | some (.liftShift s c) => if c ≤ u then let (lo, hi) := bandSLPBandAux d c; (Dyad.add lo (Dyad.ofNat s), Dyad.add hi (Dyad.ofNat s)) else (Dyad.zero, Dyad.zero)
    | some (.zeroShift c ch) => if ch ≤ u then let (lo, hi) := bandSLPBandAux d ch; ((DyadHomeo.iterPow DyadHomeo.genX c).fwd lo, (DyadHomeo.iterPow DyadHomeo.genX c).fwd hi) else (Dyad.zero, Dyad.zero)
    | some (.seamShift m ch) => if ch ≤ u then let (lo, hi) := bandSLPBandAux d ch; ((DyadHomeo.iterPow DyadHomeo.genx m).fwd lo, (DyadHomeo.iterPow DyadHomeo.genx m).fwd hi) else (Dyad.zero, Dyad.zero)
    | some (.disjComp a b) => if a ≤ u ∧ b ≤ u then ((bandSLPBandAux d a).1, (bandSLPBandAux d b).2) else (Dyad.zero, Dyad.zero) | none => (Dyad.zero, Dyad.zero)
def bandSLPDepth (d : List BandSLPGate) : Nat → Nat
  | 0 => 0
  | u + 1 => match (d[u + 1]? : Option BandSLPGate) with
    | some (.liftShift _ c) => if c ≤ u then bandSLPDepth d c + 1 else 0 | some (.zeroShift _ ch) => if ch ≤ u then bandSLPDepth d ch + 1 else 0 | some (.seamShift _ ch) => if ch ≤ u then bandSLPDepth d ch + 1 else 0
    | some (.disjComp a b) => if a ≤ u ∧ b ≤ u then max (bandSLPDepth d a) (bandSLPDepth d b) + 1 else 0 | _ => 0
def evalBandSLPHo (d : List BandSLPGate) : Nat → DyadHomeo
  | 0 => match (d[0]? : Option BandSLPGate) with
    | some .baseBumpPos => bumpPos | some .baseUnit0 => unitBump0 | some .baseUnit1 => unitBump1 | some .baseUnit2 => unitBump2 | some .baseOpenBox => openBoxGate | _ => DyadHomeo.id
  | u + 1 => match (d[u + 1]? : Option BandSLPGate) with
    | some .baseBumpPos => bumpPos | some .baseUnit0 => unitBump0 | some .baseUnit1 => unitBump1 | some .baseUnit2 => unitBump2 | some .baseOpenBox => openBoxGate
    | some (.liftShift s c) => if c ≤ u then DyadHomeo.iterLift s (evalBandSLPHo d c) else DyadHomeo.id | some (.zeroShift c ch) => if ch ≤ u then zeroConj c (evalBandSLPHo d ch) else DyadHomeo.id
    | some (.seamShift m ch) => if ch ≤ u then seamConj m (evalBandSLPHo d ch) else DyadHomeo.id | some (.disjComp a b) => if a ≤ u ∧ b ≤ u then DyadHomeo.comp (evalBandSLPHo d a) (evalBandSLPHo d b) else DyadHomeo.id | none => DyadHomeo.id
def BandSLPWF (d : List BandSLPGate) : Prop :=
  ∀ u (g : BandSLPGate), d[u]? = some g → match g with
    | .baseBumpPos | .baseUnit0 | .baseUnit1 | .baseUnit2 | .baseOpenBox => True | .liftShift _ c => c < u ∧ Dyad.Le Dyad.zero (bandSLPBandAux d c).1 ∧ Dyad.Le (bandSLPBandAux d c).1 (bandSLPBandAux d c).2
    | .zeroShift _ ch => ch < u ∧ Dyad.Le (bandSLPBandAux d ch).1 (bandSLPBandAux d ch).2 | .seamShift _ ch => ch < u ∧ Dyad.Le (bandSLPBandAux d ch).1 (bandSLPBandAux d ch).2
    | .disjComp a b => a < u ∧ b < u ∧
        Dyad.Le (bandSLPBandAux d a).1 (bandSLPBandAux d a).2 ∧ Dyad.Le (bandSLPBandAux d a).2 (bandSLPBandAux d b).1 ∧ Dyad.Le (bandSLPBandAux d b).1 (bandSLPBandAux d b).2
/-- **EXECUTABLE `O(depth)` SINGLE-PATH `BandSLP` ROUTER (`evalBandSLP`)**:
    NEVER recurses into both children of `disjComp`; routes `liftShift`, `zeroShift`, AND `seamShift`
    (`X^m`-conjugate `BandForm`) in strictly `≤ bandSLPDepth d u + 1` steps! -/
def evalBandSLP (d : List BandSLPGate) : Nat → Dyad → Dyad × Nat
  | u, x =>
    let (lo, hi) := bandSLPBandAux d u
    if Dyad.leb x lo || Dyad.leb hi x then (x, 1)
    else match u with
      | 0 => match (d[0]? : Option BandSLPGate) with
        | some .baseBumpPos => (bumpPos.fwd x, 1) | some .baseUnit0   => (unitBump0.fwd x, 1) | some .baseUnit1   => (unitBump1.fwd x, 1) | some .baseUnit2   => (unitBump2.fwd x, 1) | some .baseOpenBox => (openBoxGate.fwd x, 1)
        | _ => (x, 1)
      | k + 1 => match (d[k + 1]? : Option BandSLPGate) with
        | some .baseBumpPos => (bumpPos.fwd x, 1) | some .baseUnit0   => (unitBump0.fwd x, 1) | some .baseUnit1   => (unitBump1.fwd x, 1) | some .baseUnit2   => (unitBump2.fwd x, 1) | some .baseOpenBox => (openBoxGate.fwd x, 1)
        | some (.liftShift s c) => if _ : c ≤ k then let (y, w) := evalBandSLP d c (Dyad.sub x (Dyad.ofNat s)); (Dyad.add y (Dyad.ofNat s), w + 1) else (x, 1)
        | some (.zeroShift c ch) => if _ : ch ≤ k then let (y, w) := evalBandSLP d ch ((DyadHomeo.iterPow DyadHomeo.genx c).fwd x); ((DyadHomeo.iterPow DyadHomeo.genX c).fwd y, w + 1) else (x, 1)
        | some (.seamShift m ch) => if _ : ch ≤ k then let (y, w) := evalBandSLP d ch ((DyadHomeo.iterPow DyadHomeo.genX m).fwd x); ((DyadHomeo.iterPow DyadHomeo.genx m).fwd y, w + 1) else (x, 1)
        | some (.disjComp a b) =>
          if _ : a ≤ k ∧ b ≤ k then
            let (_, hiA) := bandSLPBandAux d a; let (loB, _) := bandSLPBandAux d b
            if Dyad.leb x hiA then let (y, w) := evalBandSLP d a x; (y, w + 1)
            else if Dyad.leb x loB then (x, 1)
            else let (y, w) := evalBandSLP d b x; (y, w + 1)
          else (x, 1)
        | none => (x, 1)
termination_by u _ => u
/-- **HIGHWAY #6+ EXACT `BandSLP` + `X^m`-CONJUGATE `BandForm` ROUTING THEOREM**:
    For EVERY well-formed `BandSLPDAG d`, EVERY gate `u < d.length`, and EVERY `x : Dyad`:
    1. `DyadBandSupported lo_u hi_u (evalBandSLPHo d u)` (exact active band invariant), 2. `Dyad.Eqv (evalBandSLP d u x).1 ((evalBandSLPHo d u).fwd x)` (100% exact semantics), 3. `(evalBandSLP d u x).2 ≤ bandSLPDepth d u + 1` (`O(depth)` single-path routing!). -/
theorem theorem_bandSLP_seamConj_multiband_routing_exact {d : List BandSLPGate} (hwf : BandSLPWF d) : ∀ u, u < d.length → DyadBandSupported (bandSLPBandAux d u).1 (bandSLPBandAux d u).2 (evalBandSLPHo d u) ∧
      (∀ x : Dyad, Dyad.Eqv (evalBandSLP d u x).1 ((evalBandSLPHo d u).fwd x) ∧ (evalBandSLP d u x).2 ≤ bandSLPDepth d u + 1) := by
  intro u; refine nat_strong_ind (P := fun u => u < d.length → DyadBandSupported (bandSLPBandAux d u).1 (bandSLPBandAux d u).2 (evalBandSLPHo d u) ∧ (∀ x : Dyad, Dyad.Eqv (evalBandSLP d u x).1 ((evalBandSLPHo d u).fwd x) ∧
                   (evalBandSLP d u x).2 ≤ bandSLPDepth d u + 1)) ?_ u
  intro u ih hu
  cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
    have hwg := hwf u g hg
    have hBand : DyadBandSupported (bandSLPBandAux d u).1 (bandSLPBandAux d u).2 (evalBandSLPHo d u) := by
      cases u with
      | zero =>
        cases g <;> simp only [bandSLPBandAux, evalBandSLPHo, hg] at hwg ⊢
        · exact bumpPos_dyadBand
        · exact unitBump0_dyadBand
        · exact unitBump1_dyadBand
        · exact unitBump2_dyadBand
        · exact openBoxGate_dyadBand
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
      | succ k =>
        cases g with
        | baseBumpPos => simp only [bandSLPBandAux, evalBandSLPHo, hg]; exact bumpPos_dyadBand | baseUnit0 => simp only [bandSLPBandAux, evalBandSLPHo, hg]; exact unitBump0_dyadBand
        | baseUnit1 => simp only [bandSLPBandAux, evalBandSLPHo, hg]; exact unitBump1_dyadBand | baseUnit2 => simp only [bandSLPBandAux, evalBandSLPHo, hg]; exact unitBump2_dyadBand
        | baseOpenBox => simp only [bandSLPBandAux, evalBandSLPHo, hg]; exact openBoxGate_dyadBand
        | liftShift s c =>
          dsimp only at hwg; have hck : c ≤ k := by omega
          simp only [bandSLPBandAux, evalBandSLPHo, hg, if_pos hck]; exact dyadBandSupported_iterLift s hwg.2.1 (ih c hwg.1 (by omega)).1
        | zeroShift c ch =>
          dsimp only at hwg; have hck : ch ≤ k := by omega
          simp only [bandSLPBandAux, evalBandSLPHo, hg, if_pos hck]; exact dyadBandSupported_zeroConj c (ih ch hwg.1 (by omega)).1
        | seamShift m ch =>
          dsimp only at hwg; have hck : ch ≤ k := by omega
          simp only [bandSLPBandAux, evalBandSLPHo, hg, if_pos hck]; exact dyadBandSupported_seamConj m (ih ch hwg.1 (by omega)).1
        | disjComp a b =>
          dsimp only at hwg; have hab : a ≤ k ∧ b ≤ k := ⟨by omega, by omega⟩; simp only [bandSLPBandAux, evalBandSLPHo, hg, if_pos hab]; exact (dyadBandSupported_disjComp hwg.2.2.1 hwg.2.2.2.1 hwg.2.2.2.2 (ih a hwg.1 (by omega)).1 (ih b hwg.2.1 (by omega)).1).2.2.2
    refine ⟨hBand, fun x => ?_⟩
    unfold evalBandSLP; dsimp only
    by_cases hout : (Dyad.leb x (bandSLPBandAux d u).1 || Dyad.leb (bandSLPBandAux d u).2 x) = true
    · rw [if_pos hout]; dsimp only; refine ⟨?_, by omega⟩
      cases (Bool.or_eq_true _ _).mp hout with
      | inl hlo => exact Dyad.eqv_symm (hBand.1 x (Dyad.leb_true_iff.mp hlo)) | inr hhi => exact Dyad.eqv_symm (hBand.2.1 x (Dyad.leb_true_iff.mp hhi))
    · rw [if_neg hout]
      have hNotLo : ¬ Dyad.Le x (bandSLPBandAux d u).1 := fun h => hout ((Bool.or_eq_true _ _).mpr (Or.inl (Dyad.leb_true_iff.mpr h)))
      have hLoLt : Dyad.Lt (bandSLPBandAux d u).1 x := (Dyad.le_or_lt x _).elim (fun h => False.elim (hNotLo h)) id
      cases u with
      | zero =>
        cases g <;> simp only [evalBandSLPHo, bandSLPDepth, hg] at hwg ⊢
        · exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        · exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        · exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        · exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        · exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
        · exact False.elim (Nat.not_lt_zero _ hwg.1)
      | succ k =>
        cases g with
        | baseBumpPos => simp only [evalBandSLPHo, bandSLPDepth, hg]; exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩ | baseUnit0 => simp only [evalBandSLPHo, bandSLPDepth, hg]; exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        | baseUnit1 => simp only [evalBandSLPHo, bandSLPDepth, hg]; exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩ | baseUnit2 => simp only [evalBandSLPHo, bandSLPDepth, hg]; exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        | baseOpenBox => simp only [evalBandSLPHo, bandSLPDepth, hg]; exact ⟨Dyad.eqv_refl _, Nat.le_refl 1⟩
        | liftShift s c =>
          dsimp only at hwg; have hck : c ≤ k := by omega
          simp only [evalBandSLPHo, bandSLPDepth, hg, if_pos hck, dif_pos hck]; have hih := (ih c hwg.1 (by omega)).2 (Dyad.sub x (Dyad.ofNat s))
          have hloS : Dyad.Lt (Dyad.ofNat s) x := by
            simp only [bandSLPBandAux, hg, if_pos hck] at hLoLt
            have h0s : Dyad.Le (Dyad.ofNat s) (Dyad.add (bandSLPBandAux d c).1 (Dyad.ofNat s)) := (Dyad.le_congr (Dyad.eqv_trans (Dyad.add_comm Dyad.zero _) (Dyad.add_zero _)) (Dyad.eqv_refl _)).mp (dyad_add_le_add_right hwg.2.1 (Dyad.ofNat s))
            exact Dyad.lt_of_le_of_lt h0s hLoLt
          have hL := (DyadHomeo.theorem_lift_bandSupported_shift_exact s (evalBandSLPHo d c)).2.1 x hloS; exact ⟨Dyad.eqv_trans (Dyad.add_congr hih.1 (Dyad.eqv_refl _)) (Dyad.eqv_symm hL), by omega⟩
        | zeroShift c ch =>
          dsimp only at hwg; have hck : ch ≤ k := by omega
          simp only [evalBandSLPHo, bandSLPDepth, hg, if_pos hck, dif_pos hck]; have hih := (ih ch hwg.1 (by omega)).2 ((DyadHomeo.iterPow DyadHomeo.genx c).fwd x); exact ⟨(DyadHomeo.iterPow DyadHomeo.genX c).congr hih.1, by omega⟩
        | seamShift m ch =>
          dsimp only at hwg; have hck : ch ≤ k := by omega
          simp only [evalBandSLPHo, bandSLPDepth, hg, if_pos hck, dif_pos hck]; have hih := (ih ch hwg.1 (by omega)).2 ((DyadHomeo.iterPow DyadHomeo.genX m).fwd x); exact ⟨(DyadHomeo.iterPow DyadHomeo.genx m).congr hih.1, by omega⟩
        | disjComp a b =>
          dsimp only at hwg; have hab : a ≤ k ∧ b ≤ k := ⟨by omega, by omega⟩; simp only [evalBandSLPHo, bandSLPDepth, hg, if_pos hab, dif_pos hab]
          have hDisj := dyadBandSupported_disjComp hwg.2.2.1 hwg.2.2.2.1 hwg.2.2.2.2 (ih a hwg.1 (by omega)).1 (ih b hwg.2.1 (by omega)).1
          by_cases h1 : Dyad.leb x (bandSLPBandAux d a).2 = true
          · rw [if_pos h1]; dsimp only; have hih := (ih a hwg.1 (by omega)).2 x; exact ⟨Dyad.eqv_trans hih.1 (Dyad.eqv_symm (hDisj.1 x (Dyad.leb_true_iff.mp h1))), by omega⟩
          · rw [if_neg h1]; have hgtA : Dyad.Lt (bandSLPBandAux d a).2 x := (Dyad.le_or_lt x _).elim (fun h => False.elim (h1 (Dyad.leb_true_iff.mpr h))) id
            by_cases h2 : Dyad.leb x (bandSLPBandAux d b).1 = true
            · rw [if_pos h2]; dsimp only; exact ⟨Dyad.eqv_symm (hDisj.2.1 x hgtA (Dyad.leb_true_iff.mp h2)), by omega⟩
            · rw [if_neg h2]; dsimp only; have hgtB : Dyad.Lt (bandSLPBandAux d b).1 x := (Dyad.le_or_lt x _).elim (fun h => False.elim (h2 (Dyad.leb_true_iff.mpr h))) id; have hih := (ih b hwg.2.1 (by omega)).2 x
              exact ⟨Dyad.eqv_trans hih.1 (Dyad.eqv_symm (hDisj.2.2.1 x (Dyad.le_of_lt hgtB))), by omega⟩
def iterGenXFast (c : Nat) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.two then Dyad.scale2 x (-(c : Int)) else iterFwd genXFwd c x
/-- Linear `O(|d|)` bottom-up band table for `BandSLPDAG` (`buildBandSLPBands`) & exact proof-free memoized router `evalBandSLPMemo`! -/
def bandSLPStepBand (bands : List (Dyad × Dyad)) : BandSLPGate → Dyad × Dyad
  | .baseBumpPos => (Dyad.one, Dyad.three) | .baseUnit0   => (⟨1, 3⟩, ⟨1, 1⟩) | .baseUnit1   => (⟨1, 2⟩, Dyad.one) | .baseUnit2   => (⟨1, 2⟩, Dyad.one) | .baseOpenBox => (Dyad.two, Dyad.four)
  | .liftShift s c => let (lo, hi) := (listGet? bands c).getD (Dyad.zero, Dyad.zero); (Dyad.add lo (Dyad.ofNat s), Dyad.add hi (Dyad.ofNat s))
  | .zeroShift c ch => let (lo, hi) := (listGet? bands ch).getD (Dyad.zero, Dyad.zero); (iterGenXFast c lo, iterGenXFast c hi)
  | .seamShift m ch => let (lo, hi) := (listGet? bands ch).getD (Dyad.zero, Dyad.zero); (iterFwd genxFwd m lo, iterFwd genxFwd m hi)
  | .disjComp a b => (((listGet? bands a).getD (Dyad.zero, Dyad.zero)).1, ((listGet? bands b).getD (Dyad.zero, Dyad.zero)).2)
def buildBandSLPBandsAux (acc : List (Dyad × Dyad)) : List BandSLPGate → List (Dyad × Dyad)
  | [] => acc | g :: rest => buildBandSLPBandsAux (acc ++ [bandSLPStepBand acc g]) rest
def buildBandSLPBands (d : BandSLPDAG) : List (Dyad × Dyad) := buildBandSLPBandsAux [] d
def evalBandSLPMemoAux (d : List BandSLPGate) (bands : List (Dyad × Dyad)) : Nat → Nat → Dyad → Dyad × Nat
  | 0, _, x => (x, 1)
  | fuel + 1, u, x =>
    let (lo, hi) := (listGet? bands u).getD (Dyad.zero, Dyad.zero)
    if Dyad.leb x lo || Dyad.leb hi x then (x, 1)
    else match listGet? d u with
      | some .baseBumpPos => (bumpPosFwd x, 1) | some .baseUnit0 => (unitBump0Fwd x, 1) | some .baseUnit1 => (unitBump1Fwd x, 1) | some .baseUnit2 => (unitBump2Fwd x, 1) | some .baseOpenBox => (openBoxGateFwd x, 1)
      | some (.liftShift s c) => if c < u then let (y, w) := evalBandSLPMemoAux d bands fuel c (Dyad.sub x (Dyad.ofNat s)); (Dyad.add y (Dyad.ofNat s), w + 1) else (x, 1)
      | some (.zeroShift c ch) => if ch < u then let (y, w) := evalBandSLPMemoAux d bands fuel ch (iterFwd genxFwd c x); (iterGenXFast c y, w + 1) else (x, 1)
      | some (.seamShift m ch) => if ch < u then let (y, w) := evalBandSLPMemoAux d bands fuel ch (iterGenXFast m x); (iterFwd genxFwd m y, w + 1) else (x, 1)
      | some (.disjComp a b) =>
        if a < u ∧ b < u then
          let (_, hiA) := (listGet? bands a).getD (Dyad.zero, Dyad.zero); let (loB, _) := (listGet? bands b).getD (Dyad.zero, Dyad.zero)
          if Dyad.leb x hiA then let (y, w) := evalBandSLPMemoAux d bands fuel a x; (y, w + 1)
          else if Dyad.leb x loB then (x, 1)
          else let (y, w) := evalBandSLPMemoAux d bands fuel b x; (y, w + 1)
        else (x, 1)
      | none => (x, 1)
def evalBandSLPMemo (d : BandSLPDAG) (u : Nat) (x : Dyad) : Dyad × Nat := evalBandSLPMemoAux d (buildBandSLPBands d) (u + 1) u x
/-- Concrete `OpenBoxLiftTower` `BandSLPDAG` (`2^k` disjoint bands `(2, 2 + 2·2^k]`, `O(k)` gates!). -/
def openBoxLiftTowerSLPAux : Nat → BandSLPDAG × Nat
  | 0 => ([.baseOpenBox], 0)
  | j + 1 =>
    let (d, g) := openBoxLiftTowerSLPAux j; let gs := d.length; let gc := d.length + 1
    (d ++ [.liftShift (2 * 2 ^ j) g, .disjComp g gs], gc)
def openBoxLiftTowerSLP (k : Nat) : BandSLPDAG × Nat := openBoxLiftTowerSLPAux k
/-- Concrete `SeamStraddling` `X^2`-conjugate `BandForm` `BandSLPDAG` (`seamShift 2` over `zeroShift` bumps,
    plus direct `k`-level seam-shifted `OpenBox` tower!). -/
def seamStraddlingSLPAux : Nat → BandSLPDAG × Nat
  | 0 => ([.baseUnit0], 0)
  | j + 1 =>
    let (d, g) := seamStraddlingSLPAux j; let gs := d.length; let gc := d.length + 1
    (d ++ [.zeroShift (2 * 2 ^ j) g, .disjComp gs g], gc)
def seamStraddlingSLP (k : Nat) : BandSLPDAG × Nat :=
  let (d, g) := seamStraddlingSLPAux k
  (d ++ [.seamShift 2 g], d.length)

-- =============================================================================
-- SECTION 5: LAYER 1+2+3 FUSED ZERO-ORACLE `H6JumpPowOpNet` MACHINE
--            (`DAGGate`, `H6Dyad`, `H6EngineTier`, `O(1)` `GateH6Meta`,
--             Layer 1 `JumpPowDetLC` + RB Cache, Layer 2 Highway #6+ Fast Paths,
--             Layer 3 `FixesGeOne` Zero-Slot-0 Gauge Erasure, & `RefOpNet`)
-- =============================================================================
/-- Primitive `OpNet` Thompson `F` DAG gate grammar (`5` constructors only — ZERO oracle!). -/
inductive DAGGate where
  | id : DAGGate | genx : DAGGate | genX : DAGGate | lift (a : Nat) : DAGGate | cat (a b : Nat) : DAGGate
  deriving DecidableEq
def DAGWF (d : List DAGGate) : Prop :=
  ∀ i (g : DAGGate), d[i]? = some g → match g with
    | .lift a => a < i | .cat a b => a < i ∧ b < i | _ => True
def evalDAGFuel (d : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, u => match listGet? d u with
    | some .id => DyadHomeo.id | some .genx => DyadHomeo.genx | some .genX => DyadHomeo.genX | some (.lift a) => if a < u then DyadHomeo.lift (evalDAGFuel d fuel a) else DyadHomeo.id
    | some (.cat a b) => if a < u ∧ b < u then DyadHomeo.comp (evalDAGFuel d fuel a) (evalDAGFuel d fuel b) else DyadHomeo.id | none => DyadHomeo.id
def evalDAG (d : List DAGGate) (u : Nat) : DyadHomeo := evalDAGFuel d (u + 1) u
theorem evalDAGFuel_irrel (d : List DAGGate) : ∀ f1 f2 u, u < f1 → u < f2 → evalDAGFuel d f1 u = evalDAGFuel d f2 u := by
  intro f1; induction f1 with
  | zero => intro _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ m1 ih =>
    intro f2 u h1 h2; cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ m2 =>
      unfold evalDAGFuel; cases listGet? d u with
      | none => rfl
      | some gd => cases gd with
        | id | genx | genX => rfl
        | lift a =>
          dsimp only; by_cases ha : a < u
          · rw [if_pos ha, if_pos ha, ih m2 a (by omega) (by omega)]
          · rw [if_neg ha, if_neg ha]
        | cat a b =>
          dsimp only; by_cases hab : a < u ∧ b < u
          · rw [if_pos hab, if_pos hab, ih m2 a (by omega) (by omega), ih m2 b (by omega) (by omega)]
          · rw [if_neg hab, if_neg hab]
/-- Pure proof-free computational DAG evaluator (`evalDAGFwd`, zero `DyadHomeo` proof fields in kernel!). -/
def evalDAGFwdFuel (d : List DAGGate) : Nat → Nat → Dyad → Dyad
  | 0, _, x => x
  | fuel + 1, u, x =>
    match listGet? d u with
    | some .id => x | some .genx => genxFwd x | some .genX => genXFwd x | some (.lift a) => if a < u then liftFwd (evalDAGFwdFuel d fuel a) x else x
    | some (.cat a b) => if a < u ∧ b < u then evalDAGFwdFuel d fuel b (evalDAGFwdFuel d fuel a x) else x | none => x
def evalDAGFwd (d : List DAGGate) (u : Nat) (x : Dyad) : Dyad := evalDAGFwdFuel d (u + 1) u x
theorem evalDAGFwdFuel_eq (d : List DAGGate) : ∀ fuel u x, evalDAGFwdFuel d fuel u x = (evalDAGFuel d fuel u).fwd x := by
  intro fuel; induction fuel with
  | zero => intros; rfl
  | succ m ih =>
    intro u x; unfold evalDAGFwdFuel evalDAGFuel; cases listGet? d u with
    | none => rfl
    | some gd => cases gd with
      | id | genx | genX => rfl
      | lift a =>
        dsimp only; by_cases ha : a < u
        · rw [if_pos ha, if_pos ha]; unfold liftFwd DyadHomeo.lift; dsimp only; split; rfl; rw [ih a]
        · rw [if_neg ha, if_neg ha]; rfl
      | cat a b =>
        dsimp only; by_cases hab : a < u ∧ b < u
        · rw [if_pos hab, if_pos hab]; unfold DyadHomeo.comp; dsimp only; rw [ih a, ih b]
        · rw [if_neg hab, if_neg hab]; rfl
theorem evalDAGFwd_eq (d : List DAGGate) (u : Nat) (x : Dyad) : evalDAGFwd d u x = (evalDAG d u).fwd x := evalDAGFwdFuel_eq d (u + 1) u x
theorem evalDAG_eq_of_getElem {d : List DAGGate} (hwf : DAGWF d) {u : Nat} {g : DAGGate} (hg : d[u]? = some g) : evalDAG d u = match g with
      | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
      | .lift a => DyadHomeo.lift (evalDAG d a) | .cat a b => DyadHomeo.comp (evalDAG d a) (evalDAG d b) := by
  have hw := hwf u g hg; unfold evalDAG; conv => lhs; unfold evalDAGFuel; rw [listGet?_eq_getElem?, hg]
  cases g with
  | id | genx | genX => rfl | lift a => dsimp only; rw [if_pos hw, evalDAGFuel_irrel d u (a + 1) a hw (Nat.lt_succ_self a)]
  | cat a b => dsimp only; rw [if_pos hw, evalDAGFuel_irrel d u (a + 1) a hw.1 (Nat.lt_succ_self a), evalDAGFuel_irrel d u (b + 1) b hw.2 (Nat.lt_succ_self b)]
theorem evalDAG_append_lt {d1 d2 : List DAGGate} (hwf : DAGWF d1) : ∀ u, u < d1.length → evalDAG (d1 ++ d2) u = evalDAG d1 u := by
  intro u; refine nat_strong_ind (P := fun u => u < d1.length → evalDAG (d1 ++ d2) u = evalDAG d1 u) ?_ u; intro u ih hu
  cases hg : d1[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
    have hg' : (d1 ++ d2)[u]? = some g := (by rw [List.getElem?_append_left hu]; exact hg); have hw := hwf u g hg
    unfold evalDAG; rw [evalDAGFuel, evalDAGFuel, listGet?_eq_getElem?, listGet?_eq_getElem?, hg', hg]; cases g with
    | id | genx | genX => rfl
    | lift a => dsimp only; rw [if_pos hw, if_pos hw, evalDAGFuel_irrel (d1 ++ d2) u (a + 1) a hw (Nat.lt_succ_self a), evalDAGFuel_irrel d1 u (a + 1) a hw (Nat.lt_succ_self a)]; exact congrArg DyadHomeo.lift (ih a hw (by omega))
    | cat a b =>
      dsimp only
      rw [if_pos hw, if_pos hw, evalDAGFuel_irrel (d1 ++ d2) u (a + 1) a hw.1 (Nat.lt_succ_self a), evalDAGFuel_irrel (d1 ++ d2) u (b + 1) b hw.2 (Nat.lt_succ_self b), evalDAGFuel_irrel d1 u (a + 1) a hw.1 (Nat.lt_succ_self a),
          evalDAGFuel_irrel d1 u (b + 1) b hw.2 (Nat.lt_succ_self b)]
      change DyadHomeo.comp (evalDAG (d1 ++ d2) a) (evalDAG (d1 ++ d2) b) = DyadHomeo.comp (evalDAG d1 a) (evalDAG d1 b); rw [ih a hw.1 (by omega), ih b hw.2 (by omega)]
theorem evalDAG_fixes_zero_and_mono {d : List DAGGate} (hwf : DAGWF d) : ∀ u, u < d.length → Dyad.Eqv ((evalDAG d u).fwd Dyad.zero) Dyad.zero ∧ (∀ x y, Dyad.Lt x y → Dyad.Lt ((evalDAG d u).fwd x) ((evalDAG d u).fwd y)) := by
  intro u; refine nat_strong_ind (P := fun u => u < d.length → Dyad.Eqv ((evalDAG d u).fwd Dyad.zero) Dyad.zero ∧ (∀ x y, Dyad.Lt x y → Dyad.Lt ((evalDAG d u).fwd x) ((evalDAG d u).fwd y))) ?_ u
  intro u ih hu; cases hg : d[u]? with
  | none => rw [List.getElem?_eq_getElem hu] at hg; cases hg
  | some g =>
    rw [evalDAG_eq_of_getElem hwf hg]; have hw := hwf u g hg
    cases g with
    | id => exact ⟨Dyad.eqv_refl _, fun _ _ h => h⟩ | genx => exact ⟨by dsimp only; unfold DyadHomeo.genx Dyad.Eqv Dyad.zero Dyad.dbl; decide, fun _ _ h => DyadHomeo.genx_monoLt h⟩
    | genX => exact ⟨by dsimp only; unfold DyadHomeo.genX Dyad.Eqv Dyad.zero Dyad.half; decide, fun _ _ h => DyadHomeo.genX_monoLt h⟩
    | lift a =>
      dsimp only; have ⟨hz, hm⟩ := ih a hw (by omega); refine ⟨DyadHomeo.lift_of_le_one _ (by unfold Dyad.Le Dyad.zero Dyad.one; decide), fun x y hxy => ?_⟩
      cases Dyad.le_or_lt x Dyad.one with
      | inl hx1 =>
        cases Dyad.le_or_lt y Dyad.one with
        | inl hy1 => exact (Dyad.lt_congr (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hx1)) (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hy1))).mp hxy
        | inr hy1 =>
          have hsub0 : Dyad.Lt Dyad.zero (Dyad.subOne y) := (by unfold Dyad.Lt Dyad.one at hy1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hy1 ⊢; omega)
          have hpos : Dyad.Lt Dyad.zero ((evalDAG d a).fwd (Dyad.subOne y)) := (Dyad.lt_congr hz (Dyad.eqv_refl _)).mp (hm _ _ hsub0)
          have h1lt : Dyad.Lt Dyad.one (Dyad.addOne ((evalDAG d a).fwd (Dyad.subOne y))) := (by unfold Dyad.Lt Dyad.zero at hpos; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hpos ⊢; omega)
          exact (Dyad.lt_congr (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hx1)) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hy1))).mp (Dyad.lt_of_le_of_lt hx1 h1lt)
      | inr hx1 =>
        have hy1 := Dyad.lt_trans hx1 hxy; have hsub : Dyad.Lt (Dyad.subOne x) (Dyad.subOne y) := (by unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.subOne; dsimp only at hxy ⊢; rw [Int.sub_mul, Int.sub_mul, Int.mul_comm ((2 : Int) ^ x.exp) ((2 : Int) ^ y.exp)]; omega)
        have hlt := hm _ _ hsub
        have hadd : Dyad.Lt (Dyad.addOne ((evalDAG d a).fwd (Dyad.subOne x))) (Dyad.addOne ((evalDAG d a).fwd (Dyad.subOne y))) := by
          unfold Dyad.Lt at hlt; unfold Dyad.Lt Dyad.addOne; dsimp only at hlt ⊢; rw [Int.add_mul, Int.add_mul, Int.mul_comm ((2 : Int) ^ _) ((2 : Int) ^ _)]; omega
        exact (Dyad.lt_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1)) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hy1))).mp hadd
    | cat a b => dsimp only; have ⟨hza, hma⟩ := ih a hw.1 (by omega); have ⟨hzb, hmb⟩ := ih b hw.2 (by omega); exact ⟨Dyad.eqv_trans ((evalDAG d b).congr hza) hzb, fun x y hxy => hmb _ _ (hma x y hxy)⟩
theorem evalDAG_pos_pres {d : List DAGGate} (hwf : DAGWF d) {u : Nat} (hu : u < d.length) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((evalDAG d u).fwd x) :=
  (Dyad.lt_congr (evalDAG_fixes_zero_and_mono hwf u hu).1 (Dyad.eqv_refl _)).mp ((evalDAG_fixes_zero_and_mono hwf u hu).2 Dyad.zero x hx)
/-- Thue-Morse parity bit (`thueBit n`) & exact `O(log n)` prefix ones counter (`thuePrefixOnes n`). -/
def thueBit : Nat → Bool
  | 0 => false | n + 1 => xor ((n + 1) % 2 == 1) (thueBit ((n + 1) / 2))
termination_by n => n
theorem thueBit_two_mul (q : Nat) : thueBit (2 * q) = thueBit q := by
  cases q with
  | zero => rfl
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := (by omega); rw [h1]; conv => lhs; unfold thueBit
    simp only [show (2 * m + 1 + 1) % 2 = 0 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]; simp
theorem thueBit_two_mul_add_one (q : Nat) : thueBit (2 * q + 1) = !(thueBit q) := by
  conv => lhs; unfold thueBit
  simp only [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega, show (1 == 1) = true from rfl, Bool.true_xor]
def thuePrefixOnes (n : Nat) : Nat := n / 2 + if n % 2 == 1 && thueBit (n - 1) then 1 else 0
def thueRangeOnes (r m : Nat) : Nat := thuePrefixOnes (r + m) - thuePrefixOnes r
def thueSpecOnes : Nat → Nat
  | 0 => 0 | n + 1 => thueSpecOnes n + if thueBit n then 1 else 0
theorem thuePrefixOnes_eq_spec (n : Nat) : thuePrefixOnes n = thueSpecOnes n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold thueSpecOnes; rw [← ih]; unfold thuePrefixOnes
    by_cases he : m % 2 = 0
    · have h1 : (m + 1) % 2 = 1 := by omega
      have h2 : (m + 1) / 2 = m / 2 := (by omega); simp only [he, h1, h2, show (0 == 1) = false from rfl, show (1 == 1) = true from rfl, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      cases thueBit m <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hq : m = 2 * (m / 2) + 1 := by omega
      have h1 : m % 2 = 1 := (by omega); have h2 : (m + 1) % 2 = 0 := (by omega); have h3 : (m + 1) / 2 = m / 2 + 1 := (by omega)
      have hflip : thueBit m = !(thueBit (m - 1)) := (by rw [show m = 2 * (m / 2) + 1 from hq, show 2 * (m / 2) + 1 - 1 = 2 * (m / 2) by omega, thueBit_two_mul_add_one, thueBit_two_mul]); simp only [h1, h2, h3, show (1 == 1) = true from rfl, Bool.true_and, hflip]
      cases thueBit (m - 1) <;> simp only [show (0 == 1) = false from rfl, Bool.false_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
theorem thueRangeOnes_succ (r m : Nat) : thueRangeOnes r (m + 1) = thueRangeOnes r m + if thueBit (r + m) then 1 else 0 := by
  unfold thueRangeOnes; rw [thuePrefixOnes_eq_spec, thuePrefixOnes_eq_spec, thuePrefixOnes_eq_spec]
  have hmono : ∀ a b, a ≤ b → thueSpecOnes a ≤ thueSpecOnes b := by
    intro a b hab; induction b with
    | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a ≤ k
      · have hk := ih h; show thueSpecOnes a ≤ thueSpecOnes k + _; omega
      · rw [show a = k + 1 by omega]; exact Nat.le_refl _
  have h1 := hmono r (r + m) (by omega); rw [show r + (m + 1) = (r + m) + 1 by omega]
  show (thueSpecOnes (r + m) + if thueBit (r + m) then 1 else 0) - thueSpecOnes r = (thueSpecOnes (r + m) - thueSpecOnes r) + if thueBit (r + m) then 1 else 0
  omega
/-- Compressed symbolic dyadic germs `H6Dyad` unifying exact dyadics and all 4 exponential-separator orbits! -/
inductive H6Dyad where
  | exact    (d : Dyad) : H6Dyad
  | zeroGerm (r d : Nat) : H6Dyad
  | thueGerm (r d : Nat) : H6Dyad
  | boxGerm  (r d : Nat) : H6Dyad
  | seamGerm (r d : Nat) : H6Dyad
  deriving DecidableEq
def h6DyadToDyad : H6Dyad → Dyad
  | .exact d => d | .zeroGerm r d => ⟨(2 ^ (d + 1) : Int) - 1, 2 * r + d + 2⟩ | .thueGerm r d => ⟨(2 ^ (d + 2) : Int) - 1, 2 * r + d + 2⟩ | .boxGerm  r d => ⟨((4 + 2 * r : Nat) : Int) * (2 ^ d : Int) - 1, d⟩
  | .seamGerm r d => match r with
    | 0 => ⟨(2 ^ (d + 1) : Int) - 1, d⟩ | r' + 1 => ⟨(2 ^ (d + 1) : Int) - 1, 2 * r' + d + 2⟩
def h6DyadGtOneBool : H6Dyad → Bool
  | .exact d => Dyad.ltb Dyad.one d | .zeroGerm _ _ => false | .thueGerm _ _ => false | .boxGerm  _ _ => true | .seamGerm r d => (r == 0) && decide (1 ≤ d)
theorem h6DyadGtOneBool_eq (x : H6Dyad) : h6DyadGtOneBool x = Dyad.ltb Dyad.one (h6DyadToDyad x) := by
  have hPow2Cast : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by
    induction n with | zero => rfl | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
  cases x with
  | exact d => rfl
  | zeroGerm r d =>
    unfold h6DyadGtOneBool h6DyadToDyad Dyad.ltb Dyad.one; dsimp only; simp only [Int.one_mul, hPow2Cast]
    have h1 : (2 : Int) ^ (d + 1) ≤ (2 : Int) ^ (2 * r + d + 2) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show d + 1 ≤ 2 * r + d + 2 by omega); rw [← hPow2Cast, ← hPow2Cast]; omega
    exact (decide_eq_false (by rw [Int.pow_zero, Int.mul_one]; omega)).symm
  | thueGerm r d =>
    unfold h6DyadGtOneBool h6DyadToDyad Dyad.ltb Dyad.one; dsimp only; simp only [Int.one_mul, hPow2Cast]
    have h1 : (2 : Int) ^ (d + 2) ≤ (2 : Int) ^ (2 * r + d + 2) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show d + 2 ≤ 2 * r + d + 2 by omega); rw [← hPow2Cast, ← hPow2Cast]; omega
    exact (decide_eq_false (by rw [Int.pow_zero, Int.mul_one]; omega)).symm
  | boxGerm r d =>
    unfold h6DyadGtOneBool h6DyadToDyad Dyad.ltb Dyad.one; dsimp only; simp only [Int.one_mul, hPow2Cast]; have hpos := Dyad.pow2_pos_int d
    have hge4 : (4 : Int) * (2 : Int) ^ d ≤ ((4 + 2 * r : Nat) : Int) * (2 : Int) ^ d := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hpos); exact (decide_eq_true (by rw [Int.pow_zero, Int.mul_one]; omega)).symm
  | seamGerm r d =>
    cases r with
    | zero =>
      unfold h6DyadGtOneBool h6DyadToDyad Dyad.ltb Dyad.one; dsimp only; simp only [Int.one_mul, show (0 == 0) = true from rfl, Bool.true_and, hPow2Cast]
      cases d with
      | zero => decide | succ d' => have hpos := Dyad.pow2_pos_int d'; rw [decide_eq_true (by omega : 1 ≤ d' + 1)]; exact (decide_eq_true (by rw [Int.pow_zero, Int.mul_one, Int.pow_succ, Int.pow_succ]; omega)).symm
    | succ r' =>
      unfold h6DyadGtOneBool h6DyadToDyad Dyad.ltb Dyad.one; dsimp only; simp only [Int.one_mul, hPow2Cast]; have hne : ((r' + 1 == 0) && decide (1 ≤ d)) = false := rfl; rw [hne]
      have h1 : (2 : Int) ^ (d + 1) ≤ (2 : Int) ^ (2 * r' + d + 2) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show d + 1 ≤ 2 * r' + d + 2 by omega); rw [← hPow2Cast, ← hPow2Cast]; omega
      exact (decide_eq_false (by rw [Int.pow_zero, Int.mul_one]; omega)).symm
def zeroCombTreeHo : Nat → DyadHomeo
  | 0 => unitBump0 | k + 1 => DyadHomeo.comp (zeroCombTreeHo k) (zeroConj (2 * 2 ^ k) (zeroCombTreeHo k))
def thueCombHo : Nat → Bool → DyadHomeo
  | 0, false => unitBump1 | 0, true  => unitBump2 | k + 1, b => DyadHomeo.comp (thueCombHo k b) (zeroConj (2 * 2 ^ k) (thueCombHo k (!b)))
def openBoxTowerHo : Nat → DyadHomeo
  | 0 => openBoxGate | k + 1 => DyadHomeo.comp (openBoxTowerHo k) (DyadHomeo.iterLift (2 * 2 ^ k) (openBoxTowerHo k))
def seamCombTreeHo (k : Nat) : DyadHomeo := seamConj 2 (zeroCombTreeHo k)
/-- Exact 5-tier engine flag (`flat` < `h4SingleComb` < `h5UnitPieceSLP` < `h6PlainBandSLP` < `h6PlusSeamConj`). -/
inductive H6EngineTier where
  | flat | h4SingleComb | h5UnitPieceSLP | h6PlainBandSLP | h6PlusSeamConj
  deriving DecidableEq
/-- Zero-oracle incremental `O(1)`-per-gate structural metadata tags (`GateStructTag`). -/
inductive GateStructTag where
  | plain
  | powGenx (n : Nat) | powGenX (n : Nat)
  | liftGenX | preBump | baseBumpPos
  | halfZeroBump (c : Nat)
  | zeroCombTree (k : Nat) | halfZeroTree (s k : Nat) | shiftZeroTree (s k : Nat)
  | zeroStepIter (k m : Nat)
  | thueComb (k : Nat) (flp : Bool) | halfThue (s k : Nat) (flp : Bool) | shiftThue (s k : Nat) (flp : Bool)
  | thueStepIter (k m : Nat)
  | openBoxTower (k : Nat) | halfBoxTower (s k : Nat) | shiftBoxTower (s k : Nat)
  | boxStepIter (k m : Nat)
  | halfSeamTree (k : Nat) | seamCombTree (k : Nat)
  | seamStepIter (k m : Nat)
  deriving DecidableEq
structure GateH6Meta where
  tag        : GateStructTag
  fixesGeOne : Bool
  deriving DecidableEq
def tagSem : GateStructTag → Option DyadHomeo
  | .plain => none | .powGenx n => some (DyadHomeo.iterPow DyadHomeo.genx n) | .powGenX n => some (DyadHomeo.iterPow DyadHomeo.genX n) | .liftGenX => some (DyadHomeo.lift DyadHomeo.genX)
  | .preBump => some (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) | .baseBumpPos => some bumpPos | .halfZeroBump c => some (DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genx c) bumpPos)
  | .zeroCombTree k => some (zeroCombTreeHo k) | .halfZeroTree s k => some (DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genx s) (zeroCombTreeHo k)) | .shiftZeroTree s k => some (zeroConj s (zeroCombTreeHo k))
  | .zeroStepIter k m => some (DyadHomeo.iterPow (DyadHomeo.comp (zeroCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)) m) | .thueComb k b => some (thueCombHo k b)
  | .halfThue s k b => some (DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genx s) (thueCombHo k b)) | .shiftThue s k b => some (zeroConj s (thueCombHo k b))
  | .thueStepIter k m => some (DyadHomeo.iterPow (DyadHomeo.comp (thueCombHo k false) (DyadHomeo.iterPow DyadHomeo.genX 2)) m) | .openBoxTower k => some (openBoxTowerHo k)
  | .halfBoxTower s k => some (DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genX s) (openBoxTowerHo k)) | .shiftBoxTower s k => some (DyadHomeo.iterLift s (openBoxTowerHo k))
  | .boxStepIter k m => some (DyadHomeo.iterPow (DyadHomeo.comp (openBoxTowerHo k) (DyadHomeo.iterPow DyadHomeo.genx 2)) m) | .halfSeamTree k => some (DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genX 2) (zeroCombTreeHo k))
  | .seamCombTree k => some (seamCombTreeHo k) | .seamStepIter k m => some (DyadHomeo.iterPow (DyadHomeo.comp (seamCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)) m)
def combineCatTags (ta tb : GateStructTag) : GateStructTag :=
  match ta with
  | .powGenx m => match tb with
    | .powGenx n => .powGenx (m + n)
    | .liftGenX => if m == 1 then .preBump else .plain
    | .baseBumpPos => .halfZeroBump m | .zeroCombTree k => .halfZeroTree m k | .thueComb k flp => .halfThue m k flp
    | _ => .plain
  | .powGenX m => match tb with
    | .powGenX n => .powGenX (m + n) | .openBoxTower k => .halfBoxTower m k
    | .zeroCombTree k => if m == 2 then .halfSeamTree k else .plain
    | _ => .plain
  | .halfZeroBump c => match tb with
    | .powGenX n => if c == 3 && n == 3 then .zeroCombTree 0 else if c == 2 && n == 2 then .thueComb 0 false else .plain
    | _ => .plain
  | .thueComb k flp => match tb with
    | .thueComb k' flp' => if k == 0 && !flp && k' == 0 && !flp' then .thueComb 0 true else .plain
    | .shiftThue s k' flp' => if k == k' && flp' == (!flp) && s == 2 * 2 ^ k then .thueComb (k + 1) flp else .plain
    | .powGenX n => if !flp && n == 2 then .thueStepIter k 1 else .plain
    | _ => .plain
  | .halfZeroTree s k => match tb with
    | .powGenX s' => if s == s' then .shiftZeroTree s k else .plain
    | _ => .plain
  | .zeroCombTree k => match tb with
    | .shiftZeroTree s k' => if k == k' && s == 2 * 2 ^ k then .zeroCombTree (k + 1) else .plain
    | .powGenX n => if n == 2 then .zeroStepIter k 1 else .plain
    | _ => .plain
  | .zeroStepIter k m => match tb with
    | .zeroStepIter k' m' => if k == k' then .zeroStepIter k (m + m') else .plain
    | _ => .plain
  | .halfThue s k flp => match tb with
    | .powGenX s' => if s == s' then .shiftThue s k flp else .plain
    | _ => .plain
  | .thueStepIter k m => match tb with
    | .thueStepIter k' m' => if k == k' then .thueStepIter k (m + m') else .plain
    | _ => .plain
  | .halfBoxTower s k => match tb with
    | .powGenx s' => if s == s' then .shiftBoxTower s k else .plain
    | _ => .plain
  | .openBoxTower k => match tb with
    | .shiftBoxTower s k' => if k == k' && s == 2 * 2 ^ k then .openBoxTower (k + 1) else .plain
    | .powGenx n => if n == 2 then .boxStepIter k 1 else .plain
    | _ => .plain
  | .boxStepIter k m => match tb with
    | .boxStepIter k' m' => if k == k' then .boxStepIter k (m + m') else .plain
    | _ => .plain
  | .halfSeamTree k => match tb with
    | .powGenx n => if n == 2 then .seamCombTree k else .plain
    | _ => .plain
  | .seamCombTree k => match tb with
    | .powGenX n => if n == 2 then .seamStepIter k 1 else .plain
    | _ => .plain
  | .seamStepIter k m => match tb with
    | .seamStepIter k' m' => if k == k' then .seamStepIter k (m + m') else .plain
    | _ => .plain
  | _ => .plain
def tagFixesGeOne : GateStructTag → Bool
  | .zeroCombTree _ | .shiftZeroTree _ _ | .thueComb _ _ | .shiftThue _ _ _ => true | _ => false
def computeGateMeta (metas : List GateH6Meta) (g : DAGGate) : GateH6Meta :=
  match g with
  | .id => ⟨.powGenx 0, true⟩ | .genx => ⟨.powGenx 1, false⟩ | .genX => ⟨.powGenX 1, false⟩
  | .lift a =>
    match listGet? metas a with
    | some m => match m.tag with
      | .powGenX 1 => ⟨.liftGenX, false⟩ | .preBump => ⟨.baseBumpPos, false⟩ | .baseBumpPos => ⟨.openBoxTower 0, false⟩ | _ => ⟨.plain, false⟩
    | none => ⟨.plain, false⟩
  | .cat a b =>
    match listGet? metas a, listGet? metas b with
    | some ma, some mb =>
      let t := combineCatTags ma.tag mb.tag
      ⟨t, (ma.fixesGeOne && mb.fixesGeOne) || tagFixesGeOne t⟩
    | _, _ => ⟨.plain, false⟩
/-- Soundness invariant on `GateH6Meta` (`x > 0` matches `tagSem`, and `fixesGeOne = true → FixesGeOne`)! -/
def GateMetaSound (h : DyadHomeo) (m : GateH6Meta) : Prop := (m.fixesGeOne = true → DyadHomeo.FixesGeOne h) ∧ (∀ t, tagSem m.tag = some t → ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (h.fwd x) (t.fwd x))
/-- Every `openBoxTowerHo k` is supported on `(2, 2 + 2·2^k]`, so `slotConj s ≈ iterLift s` on `x > 0`! -/
theorem openBoxTowerHo_multiBand (k : Nat) : DyadHomeo.MultiBandSupported 2 (2 + 2 * 2 ^ k) (openBoxTowerHo k) := by
  induction k with
  | zero => exact openBoxGate_multiBand
  | succ j ih =>
    unfold openBoxTowerHo; have hL := (DyadHomeo.theorem_lift_bandSupported_shift_exact (2 * 2 ^ j) (openBoxTowerHo j)).2.2.2 2 (2 + 2 * 2 ^ j) (by omega) ih
    have hD := (disjMultiBand_routing_exact 2 (2 + 2 * 2 ^ j) (2 + 2 * 2 ^ j) (2 + 2 * 2 ^ j + 2 * 2 ^ j) (by omega) (by omega) (by omega) (openBoxTowerHo j) (DyadHomeo.iterLift (2 * 2 ^ j) (openBoxTowerHo j)) ih hL).2.2.2.2.2
    rw [show 2 + 2 * 2 ^ j + 2 * 2 ^ j = 2 + 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega] at hD; exact hD
theorem zeroCombTreeHo_dyadBand (k : Nat) : DyadBandSupported ⟨1, 2 * 2 ^ k + 1⟩ ⟨1, 1⟩ (zeroCombTreeHo k) := by
  have hZeroScale : ∀ s e, Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX s).fwd ⟨1, e⟩) ⟨1, e + s⟩ := by
    intro s e
    have hle2 : Dyad.Le ⟨1, e⟩ Dyad.two := by unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int e; simp only [Int.pow_zero, Int.mul_one]; omega
    refine Dyad.eqv_trans (DyadHomeo.iterPow_genX_le_two s ⟨1, e⟩ hle2) ?_
    cases s with
    | zero => unfold Dyad.Eqv Dyad.scale2; simp | succ m => have hneg : (-((m + 1 : Nat) : Int)) = Int.negSucc m := rfl; rw [hneg]; unfold Dyad.Eqv Dyad.scale2; dsimp only; congr 1
  induction k with
  | zero => exact unitBump0_dyadBand
  | succ j ih =>
    unfold zeroCombTreeHo; have hZ := dyadBandSupported_zeroConj (2 * 2 ^ j) ih; have hZ' := dyadBandSupported_congr_bounds (hZeroScale (2 * 2 ^ j) (2 * 2 ^ j + 1)) (hZeroScale (2 * 2 ^ j) 1) hZ
    have hOrd1 : Dyad.Le ⟨1, 2 * 2 ^ j + 1 + 2 * 2 ^ j⟩ ⟨1, 1 + 2 * 2 ^ j⟩ := by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 + 2 * 2 ^ j ≤ 2 * 2 ^ j + 1 + 2 * 2 ^ j by omega); exact_mod_cast this
    have hOrd2 : Dyad.Le ⟨1, 2 * 2 ^ j + 1⟩ ⟨1, 1⟩ := by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ 2 * 2 ^ j + 1 by omega); exact_mod_cast this
    have hDisj : Dyad.Le ⟨1, 1 + 2 * 2 ^ j⟩ ⟨1, 2 * 2 ^ j + 1⟩ := (by rw [show 1 + 2 * 2 ^ j = 2 * 2 ^ j + 1 by omega]; exact Dyad.le_refl _); have hC := dyadBandSupported_disjComp hOrd1 hDisj hOrd2 hZ' ih
    have hComm : ∀ x, Dyad.Eqv ((DyadHomeo.comp (zeroCombTreeHo j) (zeroConj (2 * 2 ^ j) (zeroCombTreeHo j))).fwd x) ((DyadHomeo.comp (zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)) (zeroCombTreeHo j)).fwd x) := by
      intro x
      cases Dyad.le_or_lt x ⟨1, 2 * 2 ^ j + 1⟩ with
      | inl hle =>
        have h1 := ih.1 x hle; have h2 := hC.1 x ((Dyad.le_congr (Dyad.eqv_refl x) (by rw [show 1 + 2 * 2 ^ j = 2 * 2 ^ j + 1 by omega]; exact Dyad.eqv_refl _)).mp hle); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)).congr h1) (Dyad.eqv_symm h2)
      | inr hgt =>
        have h1 := hC.2.2.1 x (Dyad.le_of_lt hgt)
        have hAx : Dyad.Le ⟨1, 1 + 2 * 2 ^ j⟩ ((zeroCombTreeHo j).fwd x) := by
          rw [show 1 + 2 * 2 ^ j = 2 * 2 ^ j + 1 by omega]
          cases Dyad.le_or_lt x ⟨1, 1⟩ with
          | inl hle1 => exact Dyad.le_of_lt (ih.2.2 x hgt hle1).1 | inr hgt1 => exact Dyad.le_trans (Dyad.le_of_lt hgt) (Dyad.le_of_eqv (Dyad.eqv_symm (ih.2.1 x (Dyad.le_of_lt hgt1))))
        exact Dyad.eqv_trans (hZ'.2.1 _ hAx) (Dyad.eqv_symm h1)
    have hB := hC.2.2.2; rw [show 2 * 2 ^ j + 1 + 2 * 2 ^ j = 2 * 2 ^ (j + 1) + 1 by rw [Nat.pow_succ]; omega] at hB
    exact ⟨fun x hx => Dyad.eqv_trans (hComm x) (hB.1 x hx), fun x hx => Dyad.eqv_trans (hComm x) (hB.2.1 x hx),
           fun x hlo hhi => let r := hB.2.2 x hlo hhi; ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hComm x))).mp r.1, (Dyad.le_congr (Dyad.eqv_symm (hComm x)) (Dyad.eqv_refl _)).mp r.2⟩⟩
theorem thueCombHo_dyadBand (k : Nat) (b : Bool) : DyadBandSupported ⟨1, 2 * 2 ^ k⟩ Dyad.one (thueCombHo k b) := by
  have hZeroScale : ∀ s e, Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX s).fwd ⟨1, e⟩) ⟨1, e + s⟩ := by
    intro s e
    have hle2 : Dyad.Le ⟨1, e⟩ Dyad.two := by unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int e; simp only [Int.pow_zero, Int.mul_one]; omega
    refine Dyad.eqv_trans (DyadHomeo.iterPow_genX_le_two s ⟨1, e⟩ hle2) ?_
    cases s with
    | zero => unfold Dyad.Eqv Dyad.scale2; simp | succ m => have hneg : (-((m + 1 : Nat) : Int)) = Int.negSucc m := rfl; rw [hneg]; unfold Dyad.Eqv Dyad.scale2; dsimp only; congr 1
  induction k generalizing b with
  | zero => cases b; exact unitBump1_dyadBand; exact unitBump2_dyadBand
  | succ j ih =>
    unfold thueCombHo; have hZ := dyadBandSupported_zeroConj (2 * 2 ^ j) (ih (!b)); have hZ' := dyadBandSupported_congr_bounds (hZeroScale (2 * 2 ^ j) (2 * 2 ^ j)) (hZeroScale (2 * 2 ^ j) 0) hZ
    have hOrd1 : Dyad.Le ⟨1, 2 * 2 ^ j + 2 * 2 ^ j⟩ ⟨1, 0 + 2 * 2 ^ j⟩ := by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 0 + 2 * 2 ^ j ≤ 2 * 2 ^ j + 2 * 2 ^ j by omega); exact_mod_cast this
    have hOrd2 : Dyad.Le ⟨1, 2 * 2 ^ j⟩ Dyad.one := by unfold Dyad.Le Dyad.one; dsimp only; simp only [Int.one_mul, Int.pow_zero]; have := Dyad.pow2_pos_int (2 * 2 ^ j); omega
    have hDisj : Dyad.Le ⟨1, 0 + 2 * 2 ^ j⟩ ⟨1, 2 * 2 ^ j⟩ := (by rw [Nat.zero_add]; exact Dyad.le_refl _); have hC := dyadBandSupported_disjComp hOrd1 hDisj hOrd2 hZ' (ih b)
    have hComm : ∀ x, Dyad.Eqv ((DyadHomeo.comp (thueCombHo j b) (zeroConj (2 * 2 ^ j) (thueCombHo j (!b)))).fwd x) ((DyadHomeo.comp (zeroConj (2 * 2 ^ j) (thueCombHo j (!b))) (thueCombHo j b)).fwd x) := by
      intro x
      cases Dyad.le_or_lt x ⟨1, 2 * 2 ^ j⟩ with
      | inl hle => have h1 := (ih b).1 x hle; have h2 := hC.1 x (by rw [Nat.zero_add]; exact hle); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (thueCombHo j (!b))).congr h1) (Dyad.eqv_symm h2)
      | inr hgt =>
        have h1 := hC.2.2.1 x (Dyad.le_of_lt hgt)
        have hAx : Dyad.Le ⟨1, 0 + 2 * 2 ^ j⟩ ((thueCombHo j b).fwd x) := by
          rw [Nat.zero_add]
          cases Dyad.le_or_lt x Dyad.one with
          | inl hle1 => exact Dyad.le_of_lt ((ih b).2.2 x hgt hle1).1 | inr hgt1 => exact Dyad.le_trans (Dyad.le_of_lt hgt) (Dyad.le_of_eqv (Dyad.eqv_symm ((ih b).2.1 x (Dyad.le_of_lt hgt1))))
        exact Dyad.eqv_trans (hZ'.2.1 _ hAx) (Dyad.eqv_symm h1)
    have hB := hC.2.2.2; rw [show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega] at hB
    exact ⟨fun x hx => Dyad.eqv_trans (hComm x) (hB.1 x hx), fun x hx => Dyad.eqv_trans (hComm x) (hB.2.1 x hx),
           fun x hlo hhi => let r := hB.2.2 x hlo hhi; ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hComm x))).mp r.1, (Dyad.le_congr (Dyad.eqv_symm (hComm x)) (Dyad.eqv_refl _)).mp r.2⟩⟩
theorem zeroCombTreeHo_fixesGeOne (k : Nat) : DyadHomeo.FixesGeOne (zeroCombTreeHo k) := fun x hx => Dyad.eqv_trans ((zeroCombTreeHo_dyadBand k).2.1 x (Dyad.le_trans (by unfold Dyad.Le Dyad.ofNat; decide) hx)) (Dyad.eqv_symm (Dyad.add_zero x))
theorem thueCombHo_fixesGeOne (k : Nat) (b : Bool) : DyadHomeo.FixesGeOne (thueCombHo k b) := fun x hx => Dyad.eqv_trans ((thueCombHo_dyadBand k b).2.1 x hx) (Dyad.eqv_symm (Dyad.add_zero x))
theorem zeroConj_fixesGeOne {G : DyadHomeo} (s : Nat) (hG : DyadHomeo.FixesGeOne G) : DyadHomeo.FixesGeOne (zeroConj s G) := by
  intro x hx
  have hgx : Dyad.Le Dyad.one ((DyadHomeo.iterPow DyadHomeo.genx s).fwd x) := by
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle => have h1 := DyadHomeo.iterPow_genx_one s; exact Dyad.le_trans ((Dyad.ofNat_le_iff 1 (s + 1)).mpr (by omega)) (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx s).congr (Dyad.eqv_of_le_of_le hle hx)) h1)))
    | inr hgt =>
      have h1 := DyadHomeo.iterPow_genx_gt_one s x hgt
      exact Dyad.le_trans (Dyad.le_trans hx (dyad_add_le_add_right (Dyad.le_refl x) (Dyad.ofNat s) |> fun _ => by
        have := dyad_add_le_add_right (a := Dyad.zero) (b := Dyad.ofNat s) ((Dyad.ofNat_le_iff 0 s).mpr (Nat.zero_le _)) x
        exact (Dyad.le_congr (Dyad.eqv_trans (Dyad.add_comm Dyad.zero x) (Dyad.add_zero x)) (Dyad.add_comm (Dyad.ofNat s) x)).mp this))
        (Dyad.le_of_eqv (Dyad.eqv_symm h1))
  exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX s).congr (DyadHomeo.bandSupported_zero_eq_id hG hgx)) (Dyad.eqv_trans (DyadHomeo.iterPow_genx_genX_cancel s x) (Dyad.eqv_symm (Dyad.add_zero x)))
theorem tagFixesGeOne_sound {t : GateStructTag} {T : DyadHomeo} (hT : tagSem t = some T) (hf : tagFixesGeOne t = true) : DyadHomeo.FixesGeOne T := by
  cases t <;> simp only [tagFixesGeOne, tagSem] at hf hT <;> try cases hf
  · cases hT; exact zeroCombTreeHo_fixesGeOne _
  · cases hT; exact zeroConj_fixesGeOne _ (zeroCombTreeHo_fixesGeOne _)
  · cases hT; exact thueCombHo_fixesGeOne _ _
  · cases hT; exact zeroConj_fixesGeOne _ (thueCombHo_fixesGeOne _ _)
theorem combineCatTags_sound {A B : DyadHomeo} {ta tb : GateStructTag} (hAp : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (A.fwd x)) (hA : ∀ T, tagSem ta = some T → ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (A.fwd x) (T.fwd x))
    (hB : ∀ T, tagSem tb = some T → ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (B.fwd x) (T.fwd x)) :
    ∀ T, tagSem (combineCatTags ta tb) = some T → ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) (T.fwd x) := by
  have hComp : ∀ {TA TB : DyadHomeo}, tagSem ta = some TA → tagSem tb = some TB → ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((DyadHomeo.comp A B).fwd x) ((DyadHomeo.comp TA TB).fwd x) :=
    fun {TA TB} hta htb x hx => Dyad.eqv_trans (hB TB htb _ (hAp x hx)) (TB.congr (hA TA hta x hx))
  intro T hT x hx; cases ta <;> simp only [combineCatTags] at hT
  · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    · exact Dyad.eqv_trans (hComp rfl rfl x hx) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ _ _ x))
    · split at hT
      · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
      · cases hT
    · exact hComp rfl rfl x hx
    · exact hComp rfl rfl x hx
    · exact hComp rfl rfl x hx
  · cases tb <;> simp only at hT <;> try cases hT
    · exact Dyad.eqv_trans (hComp rfl rfl x hx) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ _ _ x))
    · split at hT
      · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
      · cases hT
    · exact hComp rfl rfl x hx
  · cases hT
  · cases hT
  · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; rcases (Bool.and_eq_true _ _).mp hc with ⟨h1, h2⟩
      have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2; subst h1'; subst h2'; cases hT; exact hComp rfl rfl x hx
    · split at hT
      · rename_i hc; rcases (Bool.and_eq_true _ _).mp hc with ⟨h1, h2⟩
        have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2; subst h1'; subst h2'; cases hT; exact hComp rfl rfl x hx
      · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    · split at hT
      · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
      · cases hT
    · split at hT
      · rename_i hc; rcases (Bool.and_eq_true _ _).mp hc with ⟨h1, h2⟩
        have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2; subst h1'; subst h2'; cases hT; exact hComp rfl rfl x hx
      · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
    · cases hT
  · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT
      exact Dyad.eqv_trans (hComp rfl rfl x hx) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ _ _ x))
    · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    · split at hT
      · rename_i hc; rcases (Bool.and_eq_true _ _).mp hc with ⟨hf, hn⟩
        have hflp : ∀ b : Bool, (!b) = true → b = false := fun b hb => by cases b <;> simp at hb ⊢
        have hf' := hflp _ hf; have hn' := of_decide_eq_true hn; subst hf'; subst hn'; cases hT; exact hComp rfl rfl x hx
      · cases hT
    · split at hT
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; subst h1; subst h2; subst h3; subst h4; cases hT; exact hComp rfl rfl x hx
      · cases hT
    · split at hT
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; subst h3; cases hT; exact hComp rfl rfl x hx
      · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
    · cases hT
  · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT
      exact Dyad.eqv_trans (hComp rfl rfl x hx) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ _ _ x))
    · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    · split at hT
      · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
      · cases hT
    · split at hT
      · rename_i hc; rcases (Bool.and_eq_true _ _).mp hc with ⟨h1, h2⟩
        have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2; subst h1'; subst h2'; cases hT; exact hComp rfl rfl x hx
      · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT
      exact Dyad.eqv_trans (hComp rfl rfl x hx) (slotConj_eq_iterLift_of_lo_ge_one 2 _ _ (by omega) (by omega) _ (openBoxTowerHo_multiBand _) x hx)
    · cases hT
  · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT
      exact Dyad.eqv_trans (hComp rfl rfl x hx) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ _ _ x))
    · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
    · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT; exact hComp rfl rfl x hx
    · cases hT
  · cases tb <;> simp only at hT <;> try cases hT
    split at hT
    · rename_i hc; have := of_decide_eq_true hc; subst this; cases hT
      exact Dyad.eqv_trans (hComp rfl rfl x hx) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ _ _ x))
    · cases hT
/-- **INCREMENTAL `O(1)` METADATA SOUNDNESS (`computeGateMeta_sound`)**:
    Every gate added to `H6JumpPowOpNet` gets 100% sound `GateH6Meta` in `O(1)` time with ZERO oracle! -/
theorem computeGateMeta_sound {dag : List DAGGate} {metas : List GateH6Meta} (hwf : DAGWF dag) (hsound : ∀ i (m : GateH6Meta), i < dag.length → metas[i]? = some m → GateMetaSound (evalDAG dag i) m)
    (g : DAGGate) (hgwf : match g with | .lift a => a < dag.length | .cat a b => a < dag.length ∧ b < dag.length | _ => True) :
    let h := match g with
      | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX | .lift a => DyadHomeo.lift (evalDAG dag a) | .cat a b => DyadHomeo.comp (evalDAG dag a) (evalDAG dag b)
    GateMetaSound h (computeGateMeta metas g) := by
  cases g with
  | id => dsimp only; exact ⟨fun _ x _ => Dyad.eqv_symm (Dyad.add_zero x), fun t ht x _ => by cases ht; exact Dyad.eqv_refl x⟩ | genx => dsimp only; exact ⟨(fun h => by cases h), fun t ht x _ => by cases ht; exact Dyad.eqv_refl _⟩
  | genX => dsimp only; exact ⟨(fun h => by cases h), fun t ht x _ => by cases ht; exact Dyad.eqv_refl _⟩
  | lift a =>
    dsimp only at hgwf ⊢; simp only [computeGateMeta, listGet?_eq_getElem?]; cases hma : metas[a]? with
    | none => exact ⟨(fun h => by cases h), fun _ ht => by cases ht⟩
    | some ma =>
      dsimp only; have hsa := hsound a ma hgwf hma
      have hLiftEq : ∀ T, (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((evalDAG dag a).fwd x) (T.fwd x)) → ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((DyadHomeo.lift (evalDAG dag a)).fwd x) ((DyadHomeo.lift T).fwd x) := by
        intro T hT x _
        cases Dyad.le_or_lt x Dyad.one with
        | inl hle => exact Dyad.eqv_trans (DyadHomeo.lift_of_le_one _ hle) (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hle))
        | inr hgt =>
          have hsub0 : Dyad.Lt Dyad.zero (Dyad.subOne x) := (by unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt ⊢; omega)
          exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hgt) (Dyad.eqv_trans (Dyad.addOne_congr (hT _ hsub0)) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hgt)))
      cases hta : ma.tag with
      | powGenX n =>
        cases n with
        | succ n' => cases n' with
          | zero => exact ⟨(fun h => by cases h), fun t ht => by cases ht; exact hLiftEq _ (hsa.2 _ (by rw [hta]; rfl))⟩ | succ _ => exact ⟨(fun h => by cases h), fun _ ht => by cases ht⟩
        | zero => exact ⟨(fun h => by cases h), fun _ ht => by cases ht⟩
      | preBump => exact ⟨(fun h => by cases h), fun t ht => by cases ht; exact hLiftEq _ (hsa.2 _ (by rw [hta]; rfl))⟩ | baseBumpPos => exact ⟨(fun h => by cases h), fun t ht => by cases ht; exact hLiftEq _ (hsa.2 _ (by rw [hta]; rfl))⟩
      | _ => exact ⟨(fun h => by cases h), fun _ ht => by cases ht⟩
  | cat a b =>
    dsimp only at hgwf ⊢; simp only [computeGateMeta, listGet?_eq_getElem?]
    cases hma : metas[a]? with
    | none => exact ⟨(fun h => by cases h), fun _ ht => by cases ht⟩
    | some ma =>
      cases hmb : metas[b]? with
      | none => exact ⟨(fun h => by cases h), fun _ ht => by cases ht⟩
      | some mb =>
        dsimp only; have hsa := hsound a ma hgwf.1 hma; have hsb := hsound b mb hgwf.2 hmb; have hTag := combineCatTags_sound (fun _ hx => evalDAG_pos_pres hwf hgwf.1 hx) hsa.2 hsb.2; refine ⟨fun hf => ?_, hTag⟩
        cases (Bool.or_eq_true _ _).mp hf with
        | inl hboth => have h := DyadHomeo.bandSupported_comp (R3 := 1) (hsa.1 ((Bool.and_eq_true _ _).mp hboth).1) (hsb.1 ((Bool.and_eq_true _ _).mp hboth).2) (by omega) (by omega); simpa using h
        | inr htf =>
          cases ht : tagSem (combineCatTags ma.tag mb.tag) with
          | none => cases hcc : combineCatTags ma.tag mb.tag <;> rw [hcc] at htf ht <;> cases htf <;> cases ht
          | some T => intro x hx; exact Dyad.eqv_trans (hTag T ht x (Dyad.lt_of_lt_of_le (by unfold Dyad.Lt Dyad.zero Dyad.ofNat; decide) hx)) (tagFixesGeOne_sound ht htf x hx)

/-! ### Part 5.2: Exact Orbit Step Lemmas for All 4 Exponential-Separator Families -/
theorem int_pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have hc : ∀ n, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by
    induction n with | zero => rfl | succ m hm => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, hm]; rfl
  rw [← hc a, ← hc b]; exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) h)
theorem h6DyadToDyad_pos_of_germ (x : H6Dyad) (h : match x with | .exact d => Dyad.Lt Dyad.zero d | _ => True) : Dyad.Lt Dyad.zero (h6DyadToDyad x) := by
  have hp : ∀ n, (1 : Int) ≤ (2 : Int) ^ n := fun n => Dyad.pow2_pos_int n
  cases x with
  | exact d => exact h | zeroGerm r d => unfold h6DyadToDyad Dyad.Lt Dyad.zero; dsimp only; have := hp d; rw [Int.pow_succ]; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega
  | thueGerm r d => unfold h6DyadToDyad Dyad.Lt Dyad.zero; dsimp only; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; have := hp d; rw [Int.pow_succ, Int.pow_succ]; omega
  | boxGerm r d => unfold h6DyadToDyad Dyad.Lt Dyad.zero; dsimp only; have h1 := hp d; have h2 : (4 : Int) * (2 : Int) ^ d ≤ ((4 + 2 * r : Nat) : Int) * (2 : Int) ^ d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega
  | seamGerm r d => cases r <;> (unfold h6DyadToDyad Dyad.Lt Dyad.zero; dsimp only; have := hp d; rw [Int.pow_succ]; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega)
theorem iterPow_genX_dyad_le2 (s : Nat) {n : Int} {e : Nat} (h : Dyad.Le ⟨n, e⟩ Dyad.two) : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX s).fwd ⟨n, e⟩) ⟨n, e + s⟩ := by
  refine Dyad.eqv_trans (DyadHomeo.iterPow_genX_le_two s ⟨n, e⟩ h) ?_
  cases s with
  | zero => unfold Dyad.Eqv Dyad.scale2; simp | succ m => have hn : (-((m + 1 : Nat) : Int)) = Int.negSucc m := rfl; rw [hn]; unfold Dyad.Eqv Dyad.scale2; dsimp only; congr 1
theorem iterPow_genx_dyad_lePow (s : Nat) {n : Int} {e : Nat} (h : Dyad.Le ⟨n, e⟩ ⟨1, 0⟩) : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx s).fwd ⟨n, e + s⟩) ⟨n, e⟩ := by
  have h1 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX s).fwd ⟨n, e⟩) ⟨n, e + s⟩ := iterPow_genX_dyad_le2 s (Dyad.le_trans h (by unfold Dyad.Le Dyad.two; decide))
  exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx s).congr (Dyad.eqv_symm h1)) (DyadHomeo.iterPow_genX_genx_cancel s ⟨n, e⟩)
theorem thueBit_add_pow2 : ∀ (k m : Nat), m < 2 ^ k → thueBit (2 ^ k + m) = !(thueBit m)
  | 0, m, hm => by rw [show m = 0 by omega, show 2 ^ 0 + 0 = 2 * 0 + 1 by decide, thueBit_two_mul_add_one]
  | k + 1, m, hm => by
    have hq : m / 2 < 2 ^ k := (by rw [Nat.pow_succ] at hm; omega)
    by_cases he : m % 2 = 0
    · have hm2 : m = 2 * (m / 2) := by omega
      have hadd : 2 ^ (k + 1) + m = 2 * (2 ^ k + m / 2) := (by rw [Nat.pow_succ]; omega); rw [hadd, thueBit_two_mul, thueBit_add_pow2 k (m / 2) hq]; conv => rhs; rw [hm2, thueBit_two_mul]
    · have hm2 : m = 2 * (m / 2) + 1 := by omega
      have hadd : 2 ^ (k + 1) + m = 2 * (2 ^ k + m / 2) + 1 := (by rw [Nat.pow_succ]; omega); rw [hadd, thueBit_two_mul_add_one, thueBit_add_pow2 k (m / 2) hq]; conv => rhs; rw [hm2, thueBit_two_mul_add_one]
theorem unitBump0_on_zeroGerm0 (d : Nat) (hd : 1 ≤ d) : Dyad.Eqv (unitBump0.fwd (h6DyadToDyad (.zeroGerm 0 d))) (h6DyadToDyad (.zeroGerm 0 (d + 1))) := by
  unfold unitBump0 zeroConj DyadHomeo.conj DyadHomeo.comp h6DyadToDyad; dsimp only; have hpos := Dyad.pow2_pos_int d
  have hle1 : Dyad.Le ⟨(2 : Int) ^ (d + 1) - 1, d + 1⟩ ⟨1, 0⟩ := (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega)
  have hx1 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd ⟨(2 : Int) ^ (d + 1) - 1, 2 * 0 + d + 2⟩) ⟨(2 : Int) ^ (d + 1) - 1, d⟩ := by
    have h1 := iterPow_genx_dyad_lePow 1 (n := (2 : Int) ^ (d + 1) - 1) (e := d + 1) hle1
    have h2 : Dyad.Eqv (DyadHomeo.genx.fwd ⟨(2 : Int) ^ (d + 1) - 1, d + 1⟩) ⟨(2 : Int) ^ (d + 1) - 1, d⟩ := Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle1) (by unfold Dyad.Eqv Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl)
    rw [show 2 * 0 + d + 2 = (d + 1) + 1 by omega]; exact Dyad.eqv_trans (DyadHomeo.iterPow_add DyadHomeo.genx 1 1 _) (Dyad.eqv_trans (DyadHomeo.genx.congr h1) h2)
  have hgt1 : Dyad.Lt Dyad.one ⟨(2 : Int) ^ (d + 1) - 1, d⟩ := by unfold Dyad.Lt Dyad.one; dsimp only; simp only [Int.pow_zero, Int.one_mul, Int.mul_one]; rw [Int.pow_succ]; cases d with | zero => omega | succ d' => have := Dyad.pow2_pos_int d'; rw [Int.pow_succ]; omega
  have hx3 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 3).fwd ⟨(2 : Int) ^ (d + 1) - 1, 2 * 0 + d + 2⟩) ⟨3 * (2 : Int) ^ d - 1, d⟩ := by
    refine Dyad.eqv_trans (DyadHomeo.iterPow_add DyadHomeo.genx 2 1 _) (Dyad.eqv_trans (DyadHomeo.genx.congr hx1) (Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hgt1) ?_))
    unfold Dyad.Eqv Dyad.addOne; dsimp only; rw [Int.pow_succ]; congr 1; omega
  have h23 : Dyad.Lt Dyad.two ⟨3 * (2 : Int) ^ d - 1, d⟩ ∧ Dyad.Le ⟨3 * (2 : Int) ^ d - 1, d⟩ Dyad.three := by
    unfold Dyad.Lt Dyad.Le Dyad.two Dyad.three; dsimp only; simp only [Int.pow_zero, Int.mul_one]
    cases d with | zero => exact False.elim (by omega) | succ d' => have := Dyad.pow2_pos_int d'; rw [Int.pow_succ]; constructor <;> omega
  have hb : Dyad.Eqv (bumpPos.fwd ⟨3 * (2 : Int) ^ d - 1, d⟩) ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩ := by
    refine Dyad.eqv_trans (bumpPos_on_2_to_3 h23.1 h23.2) ?_
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega
  have hX1 : Dyad.Eqv (DyadHomeo.genX.fwd ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩) ⟨(2 : Int) ^ (d + 2) - 1, d + 1⟩ := by
    have hgt2 : Dyad.Lt Dyad.two ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩ := (by unfold Dyad.Lt Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; rw [Int.pow_succ]; omega); refine Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hgt2) ?_
    unfold Dyad.Eqv Dyad.subOne; dsimp only; rw [Int.pow_succ, Int.pow_succ]; congr 1; omega
  have hle2 : Dyad.Le ⟨(2 : Int) ^ (d + 2) - 1, d + 1⟩ Dyad.two := (by unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; rw [Int.pow_succ]; omega)
  have hX3 := Dyad.eqv_trans (DyadHomeo.iterPow_add DyadHomeo.genX 1 2 _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr hX1) (iterPow_genX_dyad_le2 2 hle2))
  refine Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 3).congr (Dyad.eqv_trans (bumpPos.congr hx3) hb)) (Dyad.eqv_trans hX3 (by unfold Dyad.Eqv; dsimp only; rw [show d + 1 + 2 = 2 * 0 + (d + 1) + 2 by omega]))
theorem unitBump1_on_thueGerm0 (d : Nat) (_hd : 1 ≤ d) : Dyad.Eqv (unitBump1.fwd (h6DyadToDyad (.thueGerm 0 d))) (h6DyadToDyad (.thueGerm 0 (d + 1))) := by
  unfold unitBump1 zeroConj DyadHomeo.conj DyadHomeo.comp h6DyadToDyad; dsimp only; have hpos := Dyad.pow2_pos_int d
  have hle1 : Dyad.Le ⟨(2 : Int) ^ (d + 2) - 1, 2 * 0 + d + 2⟩ Dyad.one := (by unfold Dyad.Le Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; rw [Nat.mul_zero, Nat.zero_add]; omega)
  have hx1 : Dyad.Eqv (DyadHomeo.genx.fwd ⟨(2 : Int) ^ (d + 2) - 1, 2 * 0 + d + 2⟩) ⟨(2 : Int) ^ (d + 2) - 1, d + 1⟩ := Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle1) (by unfold Dyad.Eqv Dyad.dbl; dsimp only; rw [Nat.mul_zero, Nat.zero_add, Int.pow_succ]; ac_rfl)
  have hgt1 : Dyad.Lt Dyad.one ⟨(2 : Int) ^ (d + 2) - 1, d + 1⟩ := (by unfold Dyad.Lt Dyad.one; dsimp only; simp only [Int.pow_zero, Int.one_mul, Int.mul_one]; rw [Int.pow_succ, Int.pow_succ]; omega)
  have hx2 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd ⟨(2 : Int) ^ (d + 2) - 1, 2 * 0 + d + 2⟩) ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩ := by
    refine Dyad.eqv_trans (DyadHomeo.genx.congr hx1) (Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hgt1) ?_)
    unfold Dyad.Eqv Dyad.addOne; dsimp only; rw [Int.pow_succ]; congr 1; omega
  have h23 : Dyad.Lt Dyad.two ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩ ∧ Dyad.Le ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩ Dyad.three := (by unfold Dyad.Lt Dyad.Le Dyad.two Dyad.three; dsimp only; simp only [Int.pow_zero, Int.mul_one]; rw [Int.pow_succ]; constructor <;> omega)
  have hb : Dyad.Eqv (bumpPos.fwd ⟨3 * (2 : Int) ^ (d + 1) - 1, d + 1⟩) ⟨3 * (2 : Int) ^ (d + 2) - 1, d + 2⟩ := by
    refine Dyad.eqv_trans (bumpPos_on_2_to_3 h23.1 h23.2) ?_
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega
  have hX1 : Dyad.Eqv (DyadHomeo.genX.fwd ⟨3 * (2 : Int) ^ (d + 2) - 1, d + 2⟩) ⟨(2 : Int) ^ (d + 3) - 1, d + 2⟩ := by
    have hgt2 : Dyad.Lt Dyad.two ⟨3 * (2 : Int) ^ (d + 2) - 1, d + 2⟩ := by unfold Dyad.Lt Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (d + 1); rw [Int.pow_succ 2 (d + 1)]; omega
    refine Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hgt2) ?_
    unfold Dyad.Eqv Dyad.subOne; dsimp only; have h2 : (3 * (2 : Int) ^ (d + 2) - 1) - (2 : Int) ^ (d + 2) = (2 : Int) ^ (d + 3) - 1 := (by rw [Int.pow_succ 2 (d + 2)]; omega); rw [h2]
  have hle2 : Dyad.Le ⟨(2 : Int) ^ (d + 3) - 1, d + 2⟩ Dyad.two := (by unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; rw [Int.pow_succ 2 (d + 2)]; omega); have hX2 := Dyad.eqv_trans (DyadHomeo.genX.congr hX1) (iterPow_genX_dyad_le2 1 hle2)
  exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr (Dyad.eqv_trans (bumpPos.congr hx2) hb)) (Dyad.eqv_trans hX2 (by unfold Dyad.Eqv; dsimp only; rw [show d + 2 + 1 = 2 * 0 + (d + 1) + 2 by omega]))
theorem zeroCombTreeHo_on_zeroGerm (k r d : Nat) (hr : r < 2 ^ k) (hd : 1 ≤ d) : Dyad.Eqv ((zeroCombTreeHo k).fwd (h6DyadToDyad (.zeroGerm r d))) (h6DyadToDyad (.zeroGerm r (d + 1))) := by
  induction k generalizing r with
  | zero => rw [show r = 0 by omega]; exact unitBump0_on_zeroGerm0 d hd
  | succ j ih =>
    unfold zeroCombTreeHo; have hBand := zeroCombTreeHo_dyadBand j
    by_cases hlt : r < 2 ^ j
    · have h1 := ih r hlt
      have hgt : Dyad.Le ⟨1, 2 * 2 ^ j + 1⟩ (h6DyadToDyad (.zeroGerm r (d + 1))) := by
        unfold h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; have h2p : (2 : Int) ^ (2 * r + (d + 1) + 2) ≤ (2 : Int) ^ (2 * 2 ^ j + d + 1) := int_pow2_mono (by omega)
        have hmul : (2 : Int) ^ (2 * 2 ^ j + d + 1) ≤ ((2 : Int) ^ (d + 1 + 1) - 1) * (2 : Int) ^ (2 * 2 ^ j + 1) := by
          have hp1 := Dyad.pow2_pos_int (2 * 2 ^ j + 1); have hp2 := Dyad.pow2_pos_int d; have h3 : (2 : Int) ^ d ≤ (2 : Int) ^ (d + 1 + 1) - 1 := (by rw [Int.pow_succ, Int.pow_succ]; omega); have := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt hp1)
          rw [show 2 * 2 ^ j + d + 1 = d + (2 * 2 ^ j + 1) by omega, Int.pow_add]; exact this
        omega
      have hZ := (dyadBandSupported_zeroConj (2 * 2 ^ j) hBand).2.1; have hSc : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd ⟨1, 1⟩) ⟨1, 1 + 2 * 2 ^ j⟩ := iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; decide)
      have hFix := hZ (h6DyadToDyad (.zeroGerm r (d + 1))) ((Dyad.le_congr (Dyad.eqv_symm hSc) (Dyad.eqv_refl _)).mp (by rw [show 1 + 2 * 2 ^ j = 2 * 2 ^ j + 1 by omega]; exact hgt)); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)).congr h1) hFix
    · have hr' : r - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at hr; omega
      have hle : Dyad.Le (h6DyadToDyad (.zeroGerm r d)) ⟨1, 2 * 2 ^ j + 1⟩ := by
        unfold h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; have h1 : (2 : Int) ^ (d + 1 + (2 * 2 ^ j + 1)) ≤ (2 : Int) ^ (2 * r + d + 2) := int_pow2_mono (by omega)
        rw [Int.pow_add] at h1; have := Dyad.pow2_pos_int (2 * 2 ^ j + 1); rw [Int.sub_mul, Int.one_mul]; omega
      have hFix := hBand.1 _ hle
      have hShiftIn : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx (2 * 2 ^ j)).fwd (h6DyadToDyad (.zeroGerm r d))) (h6DyadToDyad (.zeroGerm (r - 2 ^ j) d)) := by
        unfold h6DyadToDyad; dsimp only; rw [show 2 * r + d + 2 = (2 * (r - 2 ^ j) + d + 2) + 2 * 2 ^ j by omega]
        exact iterPow_genx_dyad_lePow (2 * 2 ^ j) (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; have := int_pow2_mono (show d + 1 ≤ 2 * (r - 2 ^ j) + d + 2 by omega); omega)
      have hShiftOut : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd (h6DyadToDyad (.zeroGerm (r - 2 ^ j) (d + 1)))) (h6DyadToDyad (.zeroGerm r (d + 1))) := by
        unfold h6DyadToDyad; dsimp only
        have hle2 : Dyad.Le ⟨(2 : Int) ^ (d + 1 + 1) - 1, 2 * (r - 2 ^ j) + (d + 1) + 2⟩ Dyad.two := by
          unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := int_pow2_mono (show d + 1 + 1 ≤ 2 * (r - 2 ^ j) + (d + 1) + 2 by omega); have := Dyad.pow2_pos_int (2 * (r - 2 ^ j) + (d + 1) + 2); omega
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) hle2) ?_
        rw [show 2 * (r - 2 ^ j) + (d + 1) + 2 + 2 * 2 ^ j = 2 * r + (d + 1) + 2 by omega]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)).congr hFix) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).congr (Dyad.eqv_trans ((zeroCombTreeHo j).congr hShiftIn) (ih (r - 2 ^ j) hr'))) hShiftOut)
theorem thueCombHo_on_thueGerm (k r d : Nat) (b : Bool) (hr : r < 2 ^ k) (hd : 1 ≤ d) : Dyad.Eqv ((thueCombHo k b).fwd (h6DyadToDyad (.thueGerm r d))) (h6DyadToDyad (.thueGerm r (d + if xor b (thueBit r) then 2 else 1))) := by
  induction k generalizing r b with
  | zero =>
    rw [show r = 0 by omega]; cases b
    · simp only [thueCombHo, thueBit, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]; exact unitBump1_on_thueGerm0 d hd
    · simp only [thueCombHo, thueBit, Bool.true_xor, Bool.not_false, ↓reduceIte]; exact Dyad.eqv_trans (unitBump1.congr (unitBump1_on_thueGerm0 d hd)) (unitBump1_on_thueGerm0 (d + 1) (by omega))
  | succ j ih =>
    unfold thueCombHo; have hBand := thueCombHo_dyadBand j b; have hBand' := thueCombHo_dyadBand j (!b)
    by_cases hlt : r < 2 ^ j
    · have h1 := ih r b hlt
      let d' := d + if xor b (thueBit r) then 2 else 1
      have hgt : Dyad.Le ⟨1, 2 * 2 ^ j⟩ (h6DyadToDyad (.thueGerm r d')) := by
        unfold h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; have h2p : (2 : Int) ^ (2 * r + d' + 2) ≤ (2 : Int) ^ (d' + 2 * 2 ^ j) := int_pow2_mono (by omega); have hp1 := Dyad.pow2_pos_int (2 * 2 ^ j); have hp2 := Dyad.pow2_pos_int d'
        have h3 : (2 : Int) ^ d' ≤ (2 : Int) ^ (d' + 2) - 1 := (by rw [Int.pow_succ, Int.pow_succ]; omega); have hmul := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt hp1); rw [Int.pow_add 2 d' (2 * 2 ^ j)] at h2p; omega
      have hSc : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd Dyad.one) ⟨1, 0 + 2 * 2 ^ j⟩ := iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; decide)
      have hFix := (dyadBandSupported_zeroConj (2 * 2 ^ j) hBand').2.1 _ ((Dyad.le_congr (Dyad.eqv_symm hSc) (Dyad.eqv_refl _)).mp (by rw [Nat.zero_add]; exact hgt)); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (thueCombHo j (!b))).congr h1) hFix
    · have hr' : r - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at hr; omega
      have hle : Dyad.Le (h6DyadToDyad (.thueGerm r d)) ⟨1, 2 * 2 ^ j⟩ := by
        unfold h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; have h1 : (2 : Int) ^ (d + 2 + 2 * 2 ^ j) ≤ (2 : Int) ^ (2 * r + d + 2) := int_pow2_mono (by omega)
        rw [Int.pow_add] at h1; have := Dyad.pow2_pos_int (2 * 2 ^ j); rw [Int.sub_mul, Int.one_mul]; omega
      have hFix := hBand.1 _ hle
      have hShiftIn : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx (2 * 2 ^ j)).fwd (h6DyadToDyad (.thueGerm r d))) (h6DyadToDyad (.thueGerm (r - 2 ^ j) d)) := by
        unfold h6DyadToDyad; dsimp only; rw [show 2 * r + d + 2 = (2 * (r - 2 ^ j) + d + 2) + 2 * 2 ^ j by omega]
        exact iterPow_genx_dyad_lePow (2 * 2 ^ j) (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; have := int_pow2_mono (show d + 2 ≤ 2 * (r - 2 ^ j) + d + 2 by omega); omega)
      have hbit : xor (!b) (thueBit (r - 2 ^ j)) = xor b (thueBit r) := by
        have h1 := thueBit_add_pow2 j (r - 2 ^ j) hr'; rw [show 2 ^ j + (r - 2 ^ j) = r by omega] at h1
        rw [h1]; cases b <;> cases thueBit (r - 2 ^ j) <;> rfl
      let d' := d + if xor b (thueBit r) then 2 else 1
      have hShiftOut : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd (h6DyadToDyad (.thueGerm (r - 2 ^ j) d'))) (h6DyadToDyad (.thueGerm r d')) := by
        unfold h6DyadToDyad; dsimp only
        have hle2 : Dyad.Le ⟨(2 : Int) ^ (d' + 2) - 1, 2 * (r - 2 ^ j) + d' + 2⟩ Dyad.two := by
          unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := int_pow2_mono (show d' + 2 ≤ 2 * (r - 2 ^ j) + d' + 2 by omega); have := Dyad.pow2_pos_int (2 * (r - 2 ^ j) + d' + 2); omega
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) hle2) ?_
        rw [show 2 * (r - 2 ^ j) + d' + 2 + 2 * 2 ^ j = 2 * r + d' + 2 by omega]; exact Dyad.eqv_refl _
      have hih := ih (r - 2 ^ j) (!b) hr'; rw [hbit] at hih
      exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (thueCombHo j (!b))).congr hFix) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).congr (Dyad.eqv_trans ((thueCombHo j (!b)).congr hShiftIn) hih)) hShiftOut)
theorem openBoxTowerHo_on_boxGerm (k r d : Nat) (hr : r < 2 ^ k) (hd : 1 ≤ d) : Dyad.Eqv ((openBoxTowerHo k).fwd (h6DyadToDyad (.boxGerm r d))) (h6DyadToDyad (.boxGerm r (d + 1))) := by
  induction k generalizing r with
  | zero =>
    rw [show r = 0 by omega]; unfold openBoxTowerHo h6DyadToDyad; dsimp only; have hpos := Dyad.pow2_pos_int d
    have h34 : Dyad.Lt Dyad.three ⟨((4 : Nat) : Int) * (2 : Int) ^ d - 1, d⟩ ∧ Dyad.Le ⟨((4 : Nat) : Int) * (2 : Int) ^ d - 1, d⟩ Dyad.four := by
      unfold Dyad.Lt Dyad.Le Dyad.three Dyad.four; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      cases d with | zero => exact False.elim (by omega) | succ d' => have := Dyad.pow2_pos_int d'; rw [Int.pow_succ]; constructor <;> omega
    refine Dyad.eqv_trans (openBoxGate_on_3_to_4 h34.1 h34.2) ?_
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; unfold Dyad.Eqv germStep Dyad.four Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega
  | succ j ih =>
    unfold openBoxTowerHo; have hMB := openBoxTowerHo_multiBand j; have hL := DyadHomeo.theorem_lift_bandSupported_shift_exact (2 * 2 ^ j) (openBoxTowerHo j); have hpos := Dyad.pow2_pos_int d
    by_cases hlt : r < 2 ^ j
    · have h1 := ih r hlt
      have hle : Dyad.Le (h6DyadToDyad (.boxGerm r (d + 1))) (Dyad.ofNat (2 + 2 * 2 ^ j)) := by
        unfold h6DyadToDyad Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have hm := Int.mul_le_mul_of_nonneg_right (show ((4 + 2 * r : Nat) : Int) ≤ ((2 + 2 * 2 ^ j : Nat) : Int) by omega) (Int.le_of_lt (Dyad.pow2_pos_int (d + 1))); omega
      have hgt0 := h6DyadToDyad_pos_of_germ (.boxGerm r (d + 1)) trivial; have hFix := (hL.2.2.2 2 (2 + 2 * 2 ^ j) (by omega) hMB).1 _ hgt0 hle; exact Dyad.eqv_trans ((DyadHomeo.iterLift (2 * 2 ^ j) (openBoxTowerHo j)).congr h1) hFix
    · have hr' : r - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at hr; omega
      have hge : Dyad.Le (Dyad.ofNat (2 + 2 * 2 ^ j)) (h6DyadToDyad (.boxGerm r d)) := by
        unfold h6DyadToDyad Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have hm := Int.mul_le_mul_of_nonneg_right (show ((2 + 2 * 2 ^ j + 2 : Nat) : Int) ≤ ((4 + 2 * r : Nat) : Int) by omega) (Int.le_of_lt hpos)
        rw [show ((2 + 2 * 2 ^ j + 2 : Nat) : Int) = ((2 + 2 * 2 ^ j : Nat) : Int) + 2 by omega, Int.add_mul] at hm; omega
      have hFix := DyadHomeo.bandSupported_zero_eq_id hMB.2.1 hge; have hgtS : Dyad.Lt (Dyad.ofNat (2 * 2 ^ j)) (h6DyadToDyad (.boxGerm r d)) := Dyad.lt_of_lt_of_le ((Dyad.ofNat_lt_iff _ _).mpr (by omega)) hge
      have hSub : Dyad.Eqv (Dyad.sub (h6DyadToDyad (.boxGerm r d)) (Dyad.ofNat (2 * 2 ^ j))) (h6DyadToDyad (.boxGerm (r - 2 ^ j) d)) := by
        unfold h6DyadToDyad Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
        congr 1; have h1 : ((4 + 2 * (r - 2 ^ j) : Nat) : Int) = ((4 + 2 * r : Nat) : Int) - ((2 * 2 ^ j : Nat) : Int) := by omega
        rw [h1, Int.sub_mul]; omega
      have hAdd : Dyad.Eqv (Dyad.add (h6DyadToDyad (.boxGerm (r - 2 ^ j) (d + 1))) (Dyad.ofNat (2 * 2 ^ j))) (h6DyadToDyad (.boxGerm r (d + 1))) := by
        unfold h6DyadToDyad Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
        congr 1; have h1 : ((4 + 2 * r : Nat) : Int) = ((4 + 2 * (r - 2 ^ j) : Nat) : Int) + ((2 * 2 ^ j : Nat) : Int) := by omega
        rw [h1, Int.add_mul]; omega
      exact Dyad.eqv_trans ((DyadHomeo.iterLift (2 * 2 ^ j) (openBoxTowerHo j)).congr hFix) (Dyad.eqv_trans (hL.2.1 _ hgtS) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans ((openBoxTowerHo j).congr hSub) (ih (r - 2 ^ j) hr')) (Dyad.eqv_refl _)) hAdd))
theorem seamGerm_eqv_genx2_zeroGerm (r d : Nat) : Dyad.Eqv (h6DyadToDyad (.seamGerm r d)) ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd (h6DyadToDyad (.zeroGerm r d))) := by
  cases r with
  | zero =>
    unfold h6DyadToDyad; dsimp only; have hle1 : Dyad.Le ⟨(2 : Int) ^ (d + 1) - 1, d + 1⟩ ⟨1, 0⟩ := (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega)
    have h1 := iterPow_genx_dyad_lePow 1 (n := (2 : Int) ^ (d + 1) - 1) (e := d + 1) hle1
    have h2 : Dyad.Eqv (DyadHomeo.genx.fwd ⟨(2 : Int) ^ (d + 1) - 1, d + 1⟩) ⟨(2 : Int) ^ (d + 1) - 1, d⟩ := Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle1) (by unfold Dyad.Eqv Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl)
    rw [show 2 * 0 + d + 2 = (d + 1) + 1 by omega]; exact Dyad.eqv_symm (Dyad.eqv_trans (DyadHomeo.iterPow_add DyadHomeo.genx 1 1 _) (Dyad.eqv_trans (DyadHomeo.genx.congr h1) h2))
  | succ r' =>
    unfold h6DyadToDyad; dsimp only; rw [show 2 * (r' + 1) + d + 2 = (2 * r' + d + 2) + 2 by omega]
    exact Dyad.eqv_symm (iterPow_genx_dyad_lePow 2 (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; have := int_pow2_mono (show d + 1 ≤ 2 * r' + d + 2 by omega); omega))
theorem four_family_iter_step_exact (k m r d : Nat) (hrm : r + m ≤ 2 ^ k) (hd : 1 ≤ d) :
    Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (zeroCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)) m).fwd (h6DyadToDyad (.zeroGerm r d))) (h6DyadToDyad (.zeroGerm (r + m) (d + m))) ∧
    Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (thueCombHo k false) (DyadHomeo.iterPow DyadHomeo.genX 2)) m).fwd (h6DyadToDyad (.thueGerm r d))) (h6DyadToDyad (.thueGerm (r + m) (d + m + thueRangeOnes r m))) ∧
    Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (openBoxTowerHo k) (DyadHomeo.iterPow DyadHomeo.genx 2)) m).fwd (h6DyadToDyad (.boxGerm r d))) (h6DyadToDyad (.boxGerm (r + m) (d + m))) ∧
    Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (seamCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)) m).fwd (h6DyadToDyad (.seamGerm r d))) (h6DyadToDyad (.seamGerm (r + m) (d + m))) := by
  induction m generalizing r d with
  | zero =>
    have hz : thueRangeOnes r 0 = 0 := (by unfold thueRangeOnes; simp)
    refine ⟨by simp [DyadHomeo.iterPow]; exact Dyad.eqv_refl _, by simp [DyadHomeo.iterPow, hz]; exact Dyad.eqv_refl _, by simp [DyadHomeo.iterPow]; exact Dyad.eqv_refl _, by simp [DyadHomeo.iterPow]; exact Dyad.eqv_refl _⟩
  | succ m' ih =>
    have h1 := ih r d (by omega) hd; have hrm' : r + m' < 2 ^ k := (by omega); refine ⟨?_, ?_, ?_, ?_⟩
    · have hS1 := zeroCombTreeHo_on_zeroGerm k (r + m') (d + m') hrm' (by omega)
      have hS2 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd (h6DyadToDyad (.zeroGerm (r + m') (d + m' + 1)))) (h6DyadToDyad (.zeroGerm (r + (m' + 1)) (d + (m' + 1)))) := by
        unfold h6DyadToDyad; dsimp only
        have hle2 : Dyad.Le ⟨(2 : Int) ^ (d + m' + 1 + 1) - 1, 2 * (r + m') + (d + m' + 1) + 2⟩ Dyad.two := by
          unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := int_pow2_mono (show d + m' + 1 + 1 ≤ 2 * (r + m') + (d + m' + 1) + 2 by omega); have := Dyad.pow2_pos_int (2 * (r + m') + (d + m' + 1) + 2); omega
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 2 hle2) ?_
        rw [show 2 * (r + m') + (d + m' + 1) + 2 + 2 = 2 * (r + (m' + 1)) + (d + (m' + 1)) + 2 by omega]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans ((DyadHomeo.comp (zeroCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)).congr h1.1) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr hS1) hS2)
    · let d1 := d + m' + thueRangeOnes r m'; have hS1 := thueCombHo_on_thueGerm k (r + m') d1 false hrm' (by omega)
      have hS2 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd (h6DyadToDyad (.thueGerm (r + m') (d1 + if xor false (thueBit (r + m')) then 2 else 1)))) (h6DyadToDyad (.thueGerm (r + (m' + 1)) (d + (m' + 1) + thueRangeOnes r (m' + 1)))) := by
        unfold h6DyadToDyad; dsimp only
        let d2 := d1 + if xor false (thueBit (r + m')) then 2 else 1
        have hd2 : d2 = d + (m' + 1) + thueRangeOnes r (m' + 1) := by dsimp only [d2, d1]; rw [thueRangeOnes_succ]; cases thueBit (r + m') <;> simp <;> omega
        have hle2 : Dyad.Le ⟨(2 : Int) ^ (d2 + 2) - 1, 2 * (r + m') + d2 + 2⟩ Dyad.two := by
          unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := int_pow2_mono (show d2 + 2 ≤ 2 * (r + m') + d2 + 2 by omega); have := Dyad.pow2_pos_int (2 * (r + m') + d2 + 2); omega
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 2 hle2) ?_
        rw [← hd2, show 2 * (r + m') + d2 + 2 + 2 = 2 * (r + (m' + 1)) + d2 + 2 by omega]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans ((DyadHomeo.comp (thueCombHo k false) (DyadHomeo.iterPow DyadHomeo.genX 2)).congr h1.2.1) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr hS1) hS2)
    · have hS1 := openBoxTowerHo_on_boxGerm k (r + m') (d + m') hrm' (by omega); have hgt1 : Dyad.Lt Dyad.one (h6DyadToDyad (.boxGerm (r + m') (d + m' + 1))) := Dyad.ltb_true_iff.mp (by rw [← h6DyadGtOneBool_eq]; rfl)
      have hS2 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd (h6DyadToDyad (.boxGerm (r + m') (d + m' + 1)))) (h6DyadToDyad (.boxGerm (r + (m' + 1)) (d + (m' + 1)))) := by
        refine Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1) ?_
        unfold h6DyadToDyad Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; rw [show d + (m' + 1) = d + m' + 1 by omega]; congr 1
        have h1 : ((4 + 2 * (r + (m' + 1)) : Nat) : Int) = ((4 + 2 * (r + m') : Nat) : Int) + 2 := (by omega); rw [h1, Int.add_mul]; omega
      exact Dyad.eqv_trans ((DyadHomeo.comp (openBoxTowerHo k) (DyadHomeo.iterPow DyadHomeo.genx 2)).congr h1.2.2.1) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx 2).congr hS1) hS2)
    · have hStep : Dyad.Eqv ((DyadHomeo.comp (seamCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)).fwd (h6DyadToDyad (.seamGerm (r + m') (d + m'))))
                            (h6DyadToDyad (.seamGerm (r + (m' + 1)) (d + (m' + 1)))) := by
        unfold seamCombTreeHo seamConj slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only; have hIn := Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr (seamGerm_eqv_genx2_zeroGerm (r + m') (d + m'))) (DyadHomeo.iterPow_genx_genX_cancel 2 _)
        have hMid := Dyad.eqv_trans ((zeroCombTreeHo k).congr hIn) (zeroCombTreeHo_on_zeroGerm k (r + m') (d + m') hrm' (by omega)); exact Dyad.eqv_trans (DyadHomeo.iterPow_genx_genX_cancel 2 _) hMid
      exact Dyad.eqv_trans ((DyadHomeo.comp (seamCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)).congr h1.2.2.2) hStep

/-! ### Part 5.3: Layer 1 (`JumpPow` + RB Cache) + Layer 2 (`Highway #6+`) + Layer 3 (`FixesGeOne`) Executable Machine -/
/-- Exact `CV` bit-width budget `h6CVBits N = 6 * natLog2 (N + 2) + 40` (keeps `jpStore ≤ 2^B`!). -/
def h6CVBits (N : Nat) : Nat := 6 * natLog2 (N + 2) + 40
/-- One-call `JumpPowDetLC` + `jpTableMaintWork` + RB-tree RAM cost using `O(log |D|)` height `jpBoundaryEffHeight`! -/
def h6JumpPowMissWork (N_cap stNodes : Nat) : Nat :=
  let B := h6CVBits N_cap; let Hjp := jpBoundaryEffHeight (N_cap + 2)
  jpOneCallWork B Hjp N_cap stNodes
def h6JumpPowMissNodes (N_cap : Nat) : Nat := jpOneCallNodes (h6CVBits N_cap) (jpBoundaryEffHeight (N_cap + 2)) N_cap
def MergedBitPiece.pointPiece (x y : Dyad) : MergedBitPiece := ⟨x, some x, 0, Dyad.sub y x⟩
theorem MergedBitPiece.pointPiece_sound (h : DyadHomeo) (x : Dyad) : (MergedBitPiece.pointPiece x (h.fwd x)).Sound h := fun u hu => by
  have heq : Dyad.Eqv u x := Dyad.eqv_of_le_of_le hu.2 hu.1; refine Dyad.eqv_trans (h.congr heq) ?_; refine Dyad.eqv_symm (Dyad.eqv_trans ((MergedBitPiece.pointPiece x (h.fwd x)).apply_eqv_std u) ?_)
  unfold pointPiece; dsimp only; exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero u) (Dyad.eqv_refl _)) (Dyad.eqv_trans (Dyad.add_congr heq (Dyad.eqv_refl _)) (Dyad.eqv_trans (Dyad.add_comm x _) (Dyad.add_sub_cancel (h.fwd x) x)))
def listSetCache : List OnlineGateCache → Nat → OnlineGateCache → List OnlineGateCache
  | [], _, _ => [] | _ :: t, 0, v => v :: t | h :: t, i + 1, v => h :: listSetCache t i v
theorem listSetCache_length (cs : List OnlineGateCache) (i : Nat) (v : OnlineGateCache) : (listSetCache cs i v).length = cs.length := by induction cs generalizing i with | nil => rfl | cons h t ih => cases i with | zero => rfl | succ j => simp [listSetCache, ih]
theorem listSetCache_getElem?_eq (cs : List OnlineGateCache) (i : Nat) (v : OnlineGateCache) (hi : i < cs.length) : (listSetCache cs i v)[i]? = some v := by
  induction cs generalizing i with | nil => simp at hi | cons h t ih => cases i with | zero => rfl | succ j => exact ih j (by simp at hi; omega)
theorem listSetCache_getElem?_ne (cs : List OnlineGateCache) (i j : Nat) (v : OnlineGateCache) (hne : i ≠ j) : (listSetCache cs i v)[j]? = cs[j]? := by
  induction cs generalizing i j with
  | nil => rfl
  | cons h t ih =>
    cases i with
    | zero => cases j with | zero => exact absurd rfl hne | succ _ => rfl
    | succ i' => cases j with | zero => rfl | succ j' => exact ih i' j' (by omega)
/-- Full Zero-Oracle Executable `H6JumpPowOpNet` Machine State! -/
structure H6FusedState where
  tier             : H6EngineTier
  useGauge         : Bool
  useCoalesce      : Bool
  nCap             : Nat
  dag              : List DAGGate
  metas            : List GateH6Meta
  caches           : List OnlineGateCache
  signs            : List Bool
  gauges           : List Bool
  anns             : List Nat
  comms            : List Nat
  storeCount       : Nat
  jpNodes          : Nat
  totalCalls       : Nat
  totalHits        : Nat
  totalMisses      : Nat
  totalMerges      : Nat
  totalSlot0Probes : Nat
  totalGeOneProbes : Nat
  ramCost          : Nat
  deriving DecidableEq
/-- Layer 1 Online RB-Cached `JumpPowDetLC` Evaluator (`evalH6FSLPFuel` / `evalH6FSLPAux`, pure structural recursion on `fuel`!). -/
def evalH6FSLPFuel : Nat → H6FusedState → Nat → Dyad → Dyad × H6FusedState
  | 0, st, _, x => (x, st)
  | fuel + 1, st, g, x =>
    let gc := (listGet? st.caches g).getD emptyGateCache; let (hit, lSteps) := lookupGateCache gc x
    match hit with
    | some pc => (pc.apply x, { st with totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1, ramCost := st.ramCost + lSteps + 1 })
    | none =>
      let computeChild : Dyad × MergedBitPiece × H6FusedState :=
        match listGet? st.dag g with
        | some .id => (x, MergedBitPiece.pieceId, st)
        | some .genx =>
          if Dyad.leb x Dyad.one then (Dyad.dbl x, MergedBitPiece.pieceGenxLow, st)
          else (Dyad.addOne x, MergedBitPiece.pieceGenxHigh, st)
        | some .genX =>
          if Dyad.leb x Dyad.two then (Dyad.half x, MergedBitPiece.pieceGenXLow, st)
          else (Dyad.subOne x, MergedBitPiece.pieceGenXHigh, st)
        | some (.lift a) =>
          if a < g then
            if Dyad.leb x Dyad.one then (x, MergedBitPiece.pieceLiftLow, st)
            else let (y, st1) := evalH6FSLPFuel fuel st a (Dyad.subOne x); let z := Dyad.addOne y; (z, MergedBitPiece.pointPiece x z, st1)
          else (x, MergedBitPiece.pointPiece x x, st)
        | some (.cat a b) =>
          if a < g ∧ b < g then
            let (y, st1) := evalH6FSLPFuel fuel st a x; let (z, st2) := evalH6FSLPFuel fuel st1 b y
            (z, MergedBitPiece.pointPiece x z, st2)
          else (x, MergedBitPiece.pointPiece x x, st)
        | none => (x, MergedBitPiece.pointPiece x x, st)
      let (res, pc, st1) := computeChild; let missW := h6JumpPowMissWork st1.nCap st1.jpNodes; let addN := h6JumpPowMissNodes st1.nCap; let gc1 := (listGet? st1.caches g).getD emptyGateCache; let (gc2, dm, iSteps) := insertGateCache st1.useCoalesce gc1 pc
      (res, { st1 with
        caches      := listSetCache st1.caches g gc2
        storeCount  := st1.storeCount + (1 - dm)
        jpNodes     := st1.jpNodes + addN
        totalCalls  := st1.totalCalls + 1
        totalMisses := st1.totalMisses + 1
        totalMerges := st1.totalMerges + dm
        ramCost     := st1.ramCost + lSteps + iSteps + missW })
def evalH6FSLPAux (st : H6FusedState) (g : Nat) (x : Dyad) : Dyad × H6FusedState := evalH6FSLPFuel (g + 1) st g x
theorem evalH6FSLPFuel_irrel : ∀ f1 f2 st g x, g < f1 → g < f2 → evalH6FSLPFuel f1 st g x = evalH6FSLPFuel f2 st g x := by
  intro f1; induction f1 with
  | zero => intro _ _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ m1 ih =>
    intro f2 st g x h1 h2; cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ m2 =>
      unfold evalH6FSLPFuel; dsimp only
      cases (lookupGateCache ((listGet? st.caches g).getD emptyGateCache) x).1 with
      | some _ => rfl
      | none =>
        cases listGet? st.dag g with
        | none => rfl
        | some gd => cases gd with
          | id | genx | genX => rfl
          | lift a =>
            dsimp only; by_cases hag : a < g
            · rw [if_pos hag, if_pos hag]; by_cases hle : Dyad.leb x Dyad.one = true
              · rw [if_pos hle, if_pos hle]
              · rw [if_neg hle, if_neg hle, ih m2 st a (Dyad.subOne x) (by omega) (by omega)]
            · rw [if_neg hag, if_neg hag]
          | cat a b =>
            dsimp only; by_cases hab : a < g ∧ b < g
            · rw [if_pos hab, if_pos hab]; have hA := ih m2 st a x (by omega) (by omega); rw [hA, ih m2 (evalH6FSLPFuel m2 st a x).2 b (evalH6FSLPFuel m2 st a x).1 (by omega) (by omega)]
            · rw [if_neg hab, if_neg hab]
theorem evalH6FSLPAux_unfold (st : H6FusedState) (g : Nat) (x : Dyad) : evalH6FSLPAux st g x =
    let gc := (st.caches[g]? : Option OnlineGateCache).getD emptyGateCache; let (hit, lSteps) := lookupGateCache gc x
    match hit with
    | some pc => (pc.apply x, { st with totalCalls := st.totalCalls + 1, totalHits := st.totalHits + 1, ramCost := st.ramCost + lSteps + 1 })
    | none =>
      let computeChild : Dyad × MergedBitPiece × H6FusedState :=
        match (st.dag[g]? : Option DAGGate) with
        | some .id => (x, MergedBitPiece.pieceId, st)
        | some .genx =>
          if Dyad.leb x Dyad.one then (Dyad.dbl x, MergedBitPiece.pieceGenxLow, st)
          else (Dyad.addOne x, MergedBitPiece.pieceGenxHigh, st)
        | some .genX =>
          if Dyad.leb x Dyad.two then (Dyad.half x, MergedBitPiece.pieceGenXLow, st)
          else (Dyad.subOne x, MergedBitPiece.pieceGenXHigh, st)
        | some (.lift a) =>
          if a < g then
            if Dyad.leb x Dyad.one then (x, MergedBitPiece.pieceLiftLow, st)
            else let (y, st1) := evalH6FSLPAux st a (Dyad.subOne x); let z := Dyad.addOne y; (z, MergedBitPiece.pointPiece x z, st1)
          else (x, MergedBitPiece.pointPiece x x, st)
        | some (.cat a b) =>
          if a < g ∧ b < g then
            let (y, st1) := evalH6FSLPAux st a x; let (z, st2) := evalH6FSLPAux st1 b y
            (z, MergedBitPiece.pointPiece x z, st2)
          else (x, MergedBitPiece.pointPiece x x, st)
        | none => (x, MergedBitPiece.pointPiece x x, st)
      let (res, pc, st1) := computeChild; let missW := h6JumpPowMissWork st1.nCap st1.jpNodes; let addN := h6JumpPowMissNodes st1.nCap; let gc1 := (st1.caches[g]? : Option OnlineGateCache).getD emptyGateCache
      let (gc2, dm, iSteps) := insertGateCache st1.useCoalesce gc1 pc
      (res, { st1 with
        caches      := listSetCache st1.caches g gc2
        storeCount  := st1.storeCount + (1 - dm)
        jpNodes     := st1.jpNodes + addN
        totalCalls  := st1.totalCalls + 1
        totalMisses := st1.totalMisses + 1
        totalMerges := st1.totalMerges + dm
        ramCost     := st1.ramCost + lSteps + iSteps + missW }) := by
  unfold evalH6FSLPAux; conv => lhs; unfold evalH6FSLPFuel
  simp only [listGet?_eq_getElem?]
  cases (lookupGateCache ((st.caches[g]? : Option OnlineGateCache).getD emptyGateCache) x).1 with
  | some _ => rfl
  | none =>
    cases (st.dag[g]? : Option DAGGate) with
    | none => rfl
    | some gd => cases gd with
      | id | genx | genX => rfl
      | lift a =>
        dsimp only; by_cases hag : a < g
        · rw [if_pos hag, if_pos hag]; by_cases hle : Dyad.leb x Dyad.one = true
          · rw [if_pos hle, if_pos hle]
          · rw [if_neg hle, if_neg hle, evalH6FSLPFuel_irrel g (a + 1) st a (Dyad.subOne x) hag (Nat.lt_succ_self a)]
        · rw [if_neg hag, if_neg hag]
      | cat a b =>
        dsimp only; by_cases hab : a < g ∧ b < g
        · rw [if_pos hab, if_pos hab]; rw [evalH6FSLPFuel_irrel g (a + 1) st a x hab.1 (Nat.lt_succ_self a), evalH6FSLPFuel_irrel g (b + 1) (evalH6FSLPFuel (a + 1) st a x).2 b (evalH6FSLPFuel (a + 1) st a x).1 hab.2 (Nat.lt_succ_self b)]
        · rw [if_neg hab, if_neg hab]
/-- Layer 2 Engine Tier Gating (`flat` < `h4SingleComb` < `h5UnitPieceSLP` < `h6PlainBandSLP` < `h6PlusSeamConj`). -/
def tierAllowsTag (tier : H6EngineTier) (tag : GateStructTag) : Bool :=
  match tag with
  | .zeroStepIter _ _ => match tier with | .flat => false | _ => true
  | .thueStepIter _ _ => match tier with | .flat | .h4SingleComb => false | _ => true
  | .boxStepIter  _ _ => match tier with | .flat | .h4SingleComb | .h5UnitPieceSLP => false | _ => true
  | .seamStepIter _ _ => match tier with | .h6PlusSeamConj => true | _ => false
  | _ => false
/-- Layer 2 Highway #6+ Fast-Path Symbolic Evaluator (`tryH6TagFastPath`) — ZERO oracle, strict `O(1)` (`4` steps)! -/
def tryH6TagFastPath (tier : H6EngineTier) (tag : GateStructTag) (x : H6Dyad) : Option (H6Dyad × Nat) :=
  if !tierAllowsTag tier tag then none
  else match tag, x with
    | .zeroStepIter k m, .zeroGerm r d => if r + m ≤ 2 ^ k && 1 ≤ d then some (.zeroGerm (r + m) (d + m), 4) else none
    | .thueStepIter k m, .thueGerm r d => if r + m ≤ 2 ^ k && 1 ≤ d && r % 2 == 0 && m % 2 == 0 then some (.thueGerm (r + m) (d + m + m / 2), 4) else none
    | .boxStepIter  k m, .boxGerm  r d => if r + m ≤ 2 ^ k && 1 ≤ d then some (.boxGerm  (r + m) (d + m), 4) else none | .seamStepIter k m, .seamGerm r d => if r + m ≤ 2 ^ k && 1 ≤ d then some (.seamGerm (r + m) (d + m), 4) else none
    | _, _ => none
/-- Layer 2 + Layer 1 Top-Level Fused Evaluator (`evalH6TopLevel`). -/
def evalH6TopLevel (st : H6FusedState) (g : Nat) (x : H6Dyad) : H6Dyad × H6FusedState :=
  match listGet? st.metas g with
  | some m =>
    match tryH6TagFastPath st.tier m.tag x with
    | some (y, w) => (y, { st with totalCalls := st.totalCalls + 1, ramCost := st.ramCost + w })
    | none => let (y, st1) := evalH6FSLPAux st g (h6DyadToDyad x); (.exact y, st1)
  | none => let (y, st1) := evalH6FSLPAux st g (h6DyadToDyad x); (.exact y, st1)
/-- Strictly `s ≥ 1` slot probe dyadic `probePt s = (2*s + 1)/2 > 1` (NEVER touches slot 0!). -/
def probePt (s : Nat) : Dyad := ⟨(2 * s + 1 : Nat), 1⟩
theorem probePt_ge_one (s : Nat) (hs : 1 ≤ s) : Dyad.Le Dyad.one (probePt s) := by unfold Dyad.Le Dyad.one probePt; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Dyad.int_pow2_one]; omega
/-- Layer 3 Certified `FixesGeOne` Gauge Erasure (`certifyFixesGeOne`): `totalSlot0Probes = 0` ALWAYS! -/
def certifyFixesGeOneLoop (st : H6FusedState) (g : Nat) : Nat → Nat → Bool × H6FusedState
  | 0, _ => (true, st)
  | rem + 1, slot =>
    let pt := probePt slot; let (y, st1) := evalH6FSLPAux st g pt; let st2 := { st1 with totalGeOneProbes := st1.totalGeOneProbes + 1 }
    if Dyad.eqvb y pt then certifyFixesGeOneLoop st2 g rem (slot + 1)
    else (false, st2)
def certifyFixesGeOne (st : H6FusedState) (g r : Nat) : Bool × H6FusedState :=
  if st.useGauge then
    match listGet? st.metas g with
    | some m =>
      if m.fixesGeOne then
        (true, { st with totalGeOneProbes := st.totalGeOneProbes + r, ramCost := st.ramCost + r + 1 })
      else certifyFixesGeOneLoop st g r 1
    | none => certifyFixesGeOneLoop st g r 1
  else certifyFixesGeOneLoop st g r 1
/-- `OpNet` Command Language (shared identically by `RefOpNet` and `H6JumpPowOpNet`). -/
inductive OpCmd where
  | addGate (g : DAGGate)
  | evalSign (g : Nat) (x : H6Dyad)
  | hkGauge (g r : Nat)
  | annEdge (g : Nat)
  | commPush (g : Nat)
  deriving DecidableEq
/-- Pure Oracle-Free Reference `OpNet` (`RefOpNet`)! -/
structure RefOpNet where
  dag    : List DAGGate
  signs  : List Bool
  gauges : List Bool
  anns   : List Nat
  comms  : List Nat
  deriving DecidableEq
def refGaugeCheck (dag : List DAGGate) (g : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, slot =>
    let pt := probePt slot
    if Dyad.eqvb (evalDAGFwd dag g pt) pt then refGaugeCheck dag g rem (slot + 1) else false
def bootRefOpNet : RefOpNet := ⟨[], [], [], [], []⟩
def stepRefOpNet (st : RefOpNet) : OpCmd → RefOpNet
  | .addGate g => { st with dag := st.dag ++ [g] } | .evalSign g x => { st with signs := st.signs ++ [Dyad.ltb Dyad.one (evalDAGFwd st.dag g (h6DyadToDyad x))] }
  | .hkGauge g r => { st with gauges := st.gauges ++ [refGaugeCheck st.dag g r 1] } | .annEdge g => { st with anns := st.anns ++ [g] } | .commPush g => { st with comms := st.comms ++ [g] }
def runRefOpNet (st : RefOpNet) : List OpCmd → RefOpNet
  | [] => st | c :: cs => runRefOpNet (stepRefOpNet st c) cs
/-- Executable Zero-Oracle `H6JumpPowOpNet` Driver (`bootH6JumpPowOpNet`, `stepH6JumpPowOpNet`, `runH6JumpPowOpNet`). -/
def bootH6JumpPowOpNet (tier : H6EngineTier) (useGauge useCoalesce : Bool) (nCap : Nat) : H6FusedState := ⟨tier, useGauge, useCoalesce, nCap, [], [], [], [], [], [], [], 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def stepH6JumpPowOpNet (st : H6FusedState) : OpCmd → H6FusedState
  | .addGate g =>
    let m := computeGateMeta st.metas g
    { st with dag := st.dag ++ [g], metas := st.metas ++ [m], caches := st.caches ++ [emptyGateCache], ramCost := st.ramCost + 1 }
  | .evalSign g x =>
    let (y, st1) := evalH6TopLevel st g x
    { st1 with signs := st1.signs ++ [h6DyadGtOneBool y], ramCost := st1.ramCost + 1 }
  | .hkGauge g r =>
    let (ok, st1) := certifyFixesGeOne st g r
    { st1 with gauges := st1.gauges ++ [ok] }
  | .annEdge g => { st with anns := st.anns ++ [g], ramCost := st.ramCost + 1 } | .commPush g => { st with comms := st.comms ++ [g], ramCost := st.ramCost + 1 }
def runH6JumpPowOpNet (st : H6FusedState) : List OpCmd → H6FusedState
  | [] => st | c :: cs => runH6JumpPowOpNet (stepH6JumpPowOpNet st c) cs
def toRefOpNet (st : H6FusedState) : RefOpNet := ⟨st.dag, st.signs, st.gauges, st.anns, st.comms⟩

-- =============================================================================
-- SECTION 6: HEADLINE THEOREMS 1 & 2 (`EXACT SEMANTICS`, `UNCONDITIONAL D=2`),
--            AND GENERIC `Ω(2^k)` NON-COLLINEARITY LOWER-BOUND ENGINE
-- =============================================================================
/-- Per-call worst-case deterministic RAM envelope inside `H6JumpPowOpNet`. -/
def h6PerCallCap (nCap : Nat) : Nat := h6JumpPowMissWork nCap (nCap * h6JumpPowMissNodes nCap) + 4 * natLog2 (nCap + 1) + 12
/-- Global machine invariant preserved across every step of `H6JumpPowOpNet`. -/
structure H6StateInv (st : H6FusedState) : Prop where
  wfDag       : DAGWF st.dag
  lenMeta     : st.metas.length = st.dag.length
  lenCache    : st.caches.length = st.dag.length
  metaSound   : ∀ i (m : GateH6Meta), i < st.dag.length → st.metas[i]? = some m → GateMetaSound (evalDAG st.dag i) m
  cacheBal    : ∀ i (gc : OnlineGateCache), i < st.dag.length → st.caches[i]? = some gc → GateCacheBalanced gc
  cacheSound  : ∀ i (gc : OnlineGateCache), i < st.dag.length → st.caches[i]? = some gc → GateCacheSound (evalDAG st.dag i) gc
  cacheBound  : ∀ i (gc : OnlineGateCache), i < st.dag.length → st.caches[i]? = some gc → gateCacheEntries gc ≤ st.storeCount
  cons        : st.storeCount + st.totalMerges = st.totalMisses
  missLeCalls : st.totalMisses ≤ st.totalCalls
  jpNodesEq   : st.jpNodes = st.totalMisses * h6JumpPowMissNodes st.nCap
  zeroSlot0   : st.totalSlot0Probes = 0
def OpCmdWF (dagLen : Nat) : OpCmd → Prop
  | .addGate (.lift a) => a < dagLen | .addGate (.cat a b) => a < dagLen ∧ b < dagLen | .addGate _ => True | .evalSign g x => g < dagLen ∧ (match x with | .exact d => Dyad.Lt Dyad.zero d | _ => True) | .hkGauge g _ => g < dagLen
  | .annEdge g => g < dagLen | .commPush g => g < dagLen
def OpProgWF : Nat → List OpCmd → Prop
  | _, [] => True | n, c :: cs => OpCmdWF n c ∧ OpProgWF (match c with | .addGate _ => n + 1 | _ => n) cs
theorem h6StateInv_boot (tier : H6EngineTier) (useGauge useCoalesce : Bool) (nCap : Nat) : H6StateInv (bootH6JumpPowOpNet tier useGauge useCoalesce nCap) :=
  ⟨fun _ _ h => by simp [bootH6JumpPowOpNet] at h, rfl, rfl, fun _ _ hi => by simp [bootH6JumpPowOpNet] at hi, fun _ _ hi => by simp [bootH6JumpPowOpNet] at hi, fun _ _ hi => by simp [bootH6JumpPowOpNet] at hi,
   fun _ _ hi => by simp [bootH6JumpPowOpNet] at hi, rfl, Nat.le_refl 0, (Nat.zero_mul _).symm, rfl⟩
/-- Bundled header-equality invariant (`H6HeaderEq`) and evaluator postcondition (`H6EvalPost`)
    preventing nested-`And` unification blowups while keeping proofs crystal-clean! -/
structure H6HeaderEq (a b : H6FusedState) : Prop where
  dag    : a.dag = b.dag
  metas  : a.metas = b.metas
  signs  : a.signs = b.signs
  gauges : a.gauges = b.gauges
  anns   : a.anns = b.anns
  comms  : a.comms = b.comms
  nCap   : a.nCap = b.nCap
  tier   : a.tier = b.tier
  useG   : a.useGauge = b.useGauge
  useC   : a.useCoalesce = b.useCoalesce
theorem H6HeaderEq.refl (a : H6FusedState) : H6HeaderEq a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem H6HeaderEq.trans {a b c : H6FusedState} (h1 : H6HeaderEq a b) (h2 : H6HeaderEq b c) : H6HeaderEq a c :=
  ⟨h1.dag.trans h2.dag, h1.metas.trans h2.metas, h1.signs.trans h2.signs, h1.gauges.trans h2.gauges, h1.anns.trans h2.anns, h1.comms.trans h2.comms, h1.nCap.trans h2.nCap, h1.tier.trans h2.tier, h1.useG.trans h2.useG, h1.useC.trans h2.useC⟩
structure H6EvalPost (st st' : H6FusedState) : Prop where
  inv      : H6StateInv st'
  hdr      : H6HeaderEq st' st
  geProbes : st'.totalGeOneProbes = st.totalGeOneProbes
  callsInc : st.totalCalls + 1 ≤ st'.totalCalls
  missMono : st.totalMisses ≤ st'.totalMisses
  ramMono  : st.ramCost ≤ st'.ramCost
  ramBound : st'.totalMisses ≤ st.nCap → st'.ramCost - st.ramCost ≤ (st'.totalCalls - st.totalCalls) * h6PerCallCap st.nCap
theorem evalH6FSLPAux_spec (g : Nat) : ∀ (st : H6FusedState) (x : Dyad), H6StateInv st → g < st.dag.length →
    let res := evalH6FSLPAux st g x
    H6EvalPost st res.2 ∧ Dyad.Eqv res.1 ((evalDAG st.dag g).fwd x) := by
  refine nat_strong_ind (P := fun g => ∀ (st : H6FusedState) (x : Dyad), H6StateInv st → g < st.dag.length →
    let res := evalH6FSLPAux st g x
    H6EvalPost st res.2 ∧ Dyad.Eqv res.1 ((evalDAG st.dag g).fwd x)) ?_ g
  intro g ih st x hinv hg
  have hgcSome : ∃ gc, st.caches[g]? = some gc := by
    cases h : st.caches[g]? with
    | none => rw [List.getElem?_eq_getElem (by rw [hinv.lenCache]; exact hg)] at h; cases h
    | some gc => exact ⟨gc, rfl⟩
  rcases hgcSome with ⟨gc0, hgc0⟩
  have hBal0 := hinv.cacheBal g gc0 hg hgc0; have hSnd0 := hinv.cacheSound g gc0 hg hgc0; have hEnt0 := hinv.cacheBound g gc0 hg hgc0; have hLu := lookupGateCache_spec (evalDAG st.dag g) gc0 x st.storeCount hBal0 hSnd0 hEnt0
  dsimp only; rw [evalH6FSLPAux_unfold, hgc0]; dsimp only [Option.getD]
  cases hhit : (lookupGateCache gc0 x).1 with
  | some pc =>
    dsimp only; have ⟨hpS, hpD⟩ := hLu.2 pc hhit
    refine ⟨⟨⟨hinv.wfDag, hinv.lenMeta, hinv.lenCache, hinv.metaSound, hinv.cacheBal, hinv.cacheSound, hinv.cacheBound, hinv.cons, by dsimp only; have := hinv.missLeCalls; omega, hinv.jpNodesEq, hinv.zeroSlot0⟩,
             ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega, fun hmCap => ?_⟩,
            Dyad.eqv_symm (hpS x hpD)⟩
    dsimp only at hmCap ⊢
    have hstLe : st.storeCount ≤ st.nCap := by have := hinv.cons; omega
    have hlLe : (lookupGateCache gc0 x).2 ≤ 2 * natLog2 (st.nCap + 1) + 2 := Nat.le_trans hLu.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (natLog2_mono (by omega))) 2); have hstep1 : st.totalCalls + 1 - st.totalCalls = 1 := (by omega)
    rw [hstep1, Nat.one_mul]; unfold h6PerCallCap; omega
  | none =>
    dsimp only
    have hPost : ∀ (res : Dyad) (pc : MergedBitPiece) (st1 : H6FusedState), H6StateInv st1 → Dyad.Eqv res ((evalDAG st.dag g).fwd x) → pc.Sound (evalDAG st.dag g) → H6HeaderEq st1 st → st1.totalGeOneProbes = st.totalGeOneProbes →
        st.totalCalls ≤ st1.totalCalls → st.totalMisses ≤ st1.totalMisses → st.ramCost ≤ st1.ramCost → (st1.totalMisses ≤ st.nCap → st1.ramCost - st.ramCost ≤ (st1.totalCalls - st.totalCalls) * h6PerCallCap st.nCap) →
        let missW := h6JumpPowMissWork st1.nCap st1.jpNodes; let addN := h6JumpPowMissNodes st1.nCap; let gc1 := (st1.caches[g]? : Option OnlineGateCache).getD emptyGateCache; let ins := insertGateCache st1.useCoalesce gc1 pc
        let stNext : H6FusedState :=
          { st1 with
            caches := listSetCache st1.caches g ins.1
            storeCount := st1.storeCount + (1 - ins.2.1)
            jpNodes := st1.jpNodes + addN
            totalCalls := st1.totalCalls + 1
            totalMisses := st1.totalMisses + 1
            totalMerges := st1.totalMerges + ins.2.1
            ramCost := st1.ramCost + (lookupGateCache gc0 x).2 + ins.2.2 + missW }
        H6EvalPost st stNext ∧ Dyad.Eqv res ((evalDAG st.dag g).fwd x) := by
      intro res pc st1 hi1 hRes hPcS hHdr hgp1 htc1 htm1 hrm1 hrc1; dsimp only
      have hgc1Some : ∃ gc1, st1.caches[g]? = some gc1 := by
        cases h : st1.caches[g]? with
        | none => rw [List.getElem?_eq_getElem (by rw [hi1.lenCache, hHdr.dag]; exact hg)] at h; cases h
        | some gc1 => exact ⟨gc1, rfl⟩
      rcases hgc1Some with ⟨gc1, hgc1⟩
      rw [hgc1]; dsimp only [Option.getD]
      have hIns := insertGateCache_spec st1.useCoalesce (evalDAG st1.dag g) gc1 pc st1.storeCount (hi1.cacheBal g gc1 (by rw [hHdr.dag]; exact hg) hgc1) (hi1.cacheSound g gc1 (by rw [hHdr.dag]; exact hg) hgc1)
        (by rw [hHdr.dag]; exact hPcS) (hi1.cacheBound g gc1 (by rw [hHdr.dag]; exact hg) hgc1)
      let ins := insertGateCache st1.useCoalesce gc1 pc
      have hDmLe1 : ins.2.1 ≤ 1 := by
        dsimp only [ins]; unfold insertGateCache
        cases pc.hi with
        | some _ => dsimp only; split <;> omega
        | none => cases gc1.ray with
          | none => exact Nat.zero_le 1
          | some _ => dsimp only; split; exact Nat.le_refl 1; dsimp only; split <;> omega
      let stNext : H6FusedState :=
        { st1 with
          caches := listSetCache st1.caches g ins.1
          storeCount := st1.storeCount + (1 - ins.2.1)
          jpNodes := st1.jpNodes + h6JumpPowMissNodes st1.nCap
          totalCalls := st1.totalCalls + 1
          totalMisses := st1.totalMisses + 1
          totalMerges := st1.totalMerges + ins.2.1
          ramCost := st1.ramCost + (lookupGateCache gc0 x).2 + ins.2.2 + h6JumpPowMissWork st1.nCap st1.jpNodes }
      have hInv2 : H6StateInv stNext := by
        refine ⟨hi1.wfDag, hi1.lenMeta, by rw [listSetCache_length]; exact hi1.lenCache, hi1.metaSound, ?_, ?_, ?_, ?_, ?_, ?_, hi1.zeroSlot0⟩
        · intro i gc hi hgi
          by_cases heq : i = g
          · subst heq; rw [listSetCache_getElem?_eq _ _ _ (by rw [hi1.lenCache]; exact hi)] at hgi; cases hgi; exact hIns.1
          · rw [listSetCache_getElem?_ne _ _ _ _ (Ne.symm heq)] at hgi; exact hi1.cacheBal i gc hi hgi
        · intro i gc hi hgi
          by_cases heq : i = g
          · subst heq; rw [listSetCache_getElem?_eq _ _ _ (by rw [hi1.lenCache]; exact hi)] at hgi; cases hgi; exact hIns.2.1
          · rw [listSetCache_getElem?_ne _ _ _ _ (Ne.symm heq)] at hgi; exact hi1.cacheSound i gc hi hgi
        · intro i gc hi hgi; dsimp only [stNext] at hi
          by_cases heq : i = g
          · subst i; rw [listSetCache_getElem?_eq _ _ _ (by rw [hi1.lenCache]; exact hi)] at hgi; cases hgi
            have h1 := hIns.2.2.2.2.1; have h2 := hi1.cacheBound g gc1 (by rw [hHdr.dag]; exact hg) hgc1; dsimp only [stNext, ins] at hDmLe1 ⊢; omega
          · rw [listSetCache_getElem?_ne _ _ _ _ (Ne.symm heq)] at hgi; have h2 := hi1.cacheBound i gc hi hgi; dsimp only [stNext]; omega
        · have := hi1.cons; dsimp only [stNext]; omega
        · have := hi1.missLeCalls; dsimp only [stNext]; omega
        · dsimp only [stNext]; rw [hi1.jpNodesEq, Nat.succ_mul]
      refine ⟨⟨hInv2, ⟨hHdr.dag, hHdr.metas, hHdr.signs, hHdr.gauges, hHdr.anns, hHdr.comms, hHdr.nCap, hHdr.tier, hHdr.useG, hHdr.useC⟩, hgp1, by dsimp only [stNext]; omega, by dsimp only [stNext]; omega, by dsimp only [stNext]; omega, fun hmCap => ?_⟩, hRes⟩
      dsimp only [stNext] at hmCap ⊢; have h1 := hrc1 (by omega)
      have hst0Le : st.storeCount ≤ st.nCap := by have := hinv.cons; omega
      have hst1Le : st1.storeCount ≤ st.nCap := by have := hi1.cons; omega
      have hlLe : (lookupGateCache gc0 x).2 ≤ 2 * natLog2 (st.nCap + 1) + 2 := Nat.le_trans hLu.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (natLog2_mono (by omega))) 2)
      have hiLe : (insertGateCache st1.useCoalesce gc1 pc).2.2 ≤ 2 * natLog2 (st.nCap + 1) + 3 := Nat.le_trans hIns.2.2.2.2.2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (natLog2_mono (by omega))) 3)
      have hjpLe : st1.jpNodes ≤ st.nCap * h6JumpPowMissNodes st.nCap := (by rw [hi1.jpNodesEq, hHdr.nCap]; exact Nat.mul_le_mul_right _ (by omega))
      have hwLe : h6JumpPowMissWork st1.nCap st1.jpNodes ≤ h6JumpPowMissWork st.nCap (st.nCap * h6JumpPowMissNodes st.nCap) := (by rw [hHdr.nCap]; unfold h6JumpPowMissWork; exact jpOneCallWork_mono hjpLe)
      have hStepLe : (lookupGateCache gc0 x).2 + (insertGateCache st1.useCoalesce gc1 pc).2.2 + h6JumpPowMissWork st1.nCap st1.jpNodes ≤ h6PerCallCap st.nCap := (by unfold h6PerCallCap; omega)
      have hmul : (st1.totalCalls + 1 - st.totalCalls) * h6PerCallCap st.nCap = (st1.totalCalls - st.totalCalls) * h6PerCallCap st.nCap + h6PerCallCap st.nCap := by
        rw [show st1.totalCalls + 1 - st.totalCalls = (st1.totalCalls - st.totalCalls) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hPrim : ∀ {u : Nat} {gt : DAGGate}, st.dag[u]? = some gt → (gt = .id ∨ gt = .genx ∨ gt = .genX) →
        let resPc := match gt with
          | .genx => if Dyad.leb x Dyad.one then (Dyad.dbl x, MergedBitPiece.pieceGenxLow) else (Dyad.addOne x, MergedBitPiece.pieceGenxHigh)
          | .genX => if Dyad.leb x Dyad.two then (Dyad.half x, MergedBitPiece.pieceGenXLow) else (Dyad.subOne x, MergedBitPiece.pieceGenXHigh) | _ => (x, MergedBitPiece.pieceId)
        Dyad.Eqv resPc.1 ((evalDAG st.dag u).fwd x) ∧ resPc.2.Sound (evalDAG st.dag u) := by
      intro u gt hdu hId; have heu := evalDAG_eq_of_getElem hinv.wfDag hdu
      rcases hId with rfl | rfl | rfl <;> rw [heu] <;> dsimp only
      · exact ⟨Dyad.eqv_refl x, MergedBitPiece.pieceId_sound⟩
      · by_cases h1 : Dyad.leb x Dyad.one = true
        · rw [if_pos h1]; exact ⟨Dyad.eqv_symm (DyadHomeo.genx_of_le_one (Dyad.leb_true_iff.mp h1)), MergedBitPiece.pieceGenxLow_sound⟩
        · rw [if_neg h1]; have hgt : Dyad.Lt Dyad.one x := (Dyad.le_or_lt x _).elim (fun h => False.elim (h1 (Dyad.leb_true_iff.mpr h))) id; exact ⟨Dyad.eqv_symm (DyadHomeo.genx_of_gt_one hgt), MergedBitPiece.pieceGenxHigh_sound⟩
      · by_cases h2 : Dyad.leb x Dyad.two = true
        · rw [if_pos h2]; exact ⟨Dyad.eqv_symm (DyadHomeo.genX_of_le_two (Dyad.leb_true_iff.mp h2)), MergedBitPiece.pieceGenXLow_sound⟩
        · rw [if_neg h2]; have hgt : Dyad.Lt Dyad.two x := (Dyad.le_or_lt x _).elim (fun h => False.elim (h2 (Dyad.leb_true_iff.mpr h))) id; exact ⟨Dyad.eqv_symm (DyadHomeo.genX_of_gt_two hgt), MergedBitPiece.pieceGenXHigh_sound⟩
    cases hdg : (st.dag[g]? : Option DAGGate) with
    | none => rw [List.getElem?_eq_getElem hg] at hdg; cases hdg
    | some gate =>
      have hwfS := hinv.wfDag g gate hdg; have hEvS := evalDAG_eq_of_getElem hinv.wfDag hdg
      cases gate with
      | id => have hp := hPrim hdg (Or.inl rfl); exact hPost _ _ st hinv hp.1 hp.2 (H6HeaderEq.refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => by simp)
      | genx =>
        have hp := hPrim hdg (Or.inr (Or.inl rfl))
        by_cases h1 : Dyad.leb x Dyad.one = true
        · rw [if_pos h1] at hp; rw [if_pos h1]; dsimp only; exact hPost _ _ st hinv hp.1 hp.2 (H6HeaderEq.refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => by simp)
        · rw [if_neg h1] at hp; rw [if_neg h1]; dsimp only; exact hPost _ _ st hinv hp.1 hp.2 (H6HeaderEq.refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => by simp)
      | genX =>
        have hp := hPrim hdg (Or.inr (Or.inr rfl))
        by_cases h2 : Dyad.leb x Dyad.two = true
        · rw [if_pos h2] at hp; rw [if_pos h2]; dsimp only; exact hPost _ _ st hinv hp.1 hp.2 (H6HeaderEq.refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => by simp)
        · rw [if_neg h2] at hp; rw [if_neg h2]; dsimp only; exact hPost _ _ st hinv hp.1 hp.2 (H6HeaderEq.refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => by simp)
      | lift a =>
        dsimp only at hwfS ⊢; rw [if_pos hwfS]
        by_cases h1 : Dyad.leb x Dyad.one = true
        · rw [if_pos h1]; dsimp only
          exact hPost _ _ st hinv (by rw [hEvS]; exact Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp h1)))
            (by rw [hEvS]; exact MergedBitPiece.pieceLiftLow_sound _) (H6HeaderEq.refl _) rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => by simp)
        · rw [if_neg h1]; dsimp only; have hgt : Dyad.Lt Dyad.one x := (Dyad.le_or_lt x _).elim (fun h => False.elim (h1 (Dyad.leb_true_iff.mpr h))) id; have hRec := ih a hwfS st (Dyad.subOne x) hinv (by omega); dsimp only at hRec
          have hRes : Dyad.Eqv (Dyad.addOne (evalH6FSLPAux st a (Dyad.subOne x)).1) ((evalDAG st.dag g).fwd x) := (by rw [hEvS]; exact Dyad.eqv_trans (Dyad.addOne_congr hRec.2) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hgt)))
          have hPt : (MergedBitPiece.pointPiece x (Dyad.addOne (evalH6FSLPAux st a (Dyad.subOne x)).1)).Sound (evalDAG st.dag g) := by
            intro u hu; have hps := MergedBitPiece.pointPiece_sound (evalDAG st.dag g) x u hu
            refine Dyad.eqv_trans hps (Dyad.eqv_trans ((MergedBitPiece.pointPiece x _).apply_eqv_std u) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.sub_congr (Dyad.eqv_symm hRes) (Dyad.eqv_refl x)))
                (Dyad.eqv_symm ((MergedBitPiece.pointPiece x _).apply_eqv_std u))))
          exact hPost _ _ _ hRec.1.inv hRes hPt hRec.1.hdr hRec.1.geProbes (by have := hRec.1.callsInc; omega) hRec.1.missMono hRec.1.ramMono hRec.1.ramBound
      | cat a b =>
        dsimp only at hwfS ⊢; rw [if_pos hwfS]; dsimp only; have hR1 := ih a hwfS.1 st x hinv (by omega); dsimp only at hR1; have hR2 := ih b hwfS.2 (evalH6FSLPAux st a x).2 (evalH6FSLPAux st a x).1 hR1.1.inv (by rw [hR1.1.hdr.dag]; omega); dsimp only at hR2
        have hRes : Dyad.Eqv (evalH6FSLPAux (evalH6FSLPAux st a x).2 b (evalH6FSLPAux st a x).1).1 ((evalDAG st.dag g).fwd x) := by rw [hEvS]; have h2 := hR2.2; rw [hR1.1.hdr.dag] at h2; exact Dyad.eqv_trans h2 ((evalDAG st.dag b).congr hR1.2)
        have hPt : (MergedBitPiece.pointPiece x (evalH6FSLPAux (evalH6FSLPAux st a x).2 b (evalH6FSLPAux st a x).1).1).Sound (evalDAG st.dag g) := by
          intro u hu; have hps := MergedBitPiece.pointPiece_sound (evalDAG st.dag g) x u hu
          exact Dyad.eqv_trans hps (Dyad.eqv_trans ((MergedBitPiece.pointPiece x _).apply_eqv_std u) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.sub_congr (Dyad.eqv_symm hRes) (Dyad.eqv_refl x)))
              (Dyad.eqv_symm ((MergedBitPiece.pointPiece x _).apply_eqv_std u))))
        refine hPost _ _ _ hR2.1.inv hRes hPt (hR2.1.hdr.trans hR1.1.hdr) (hR2.1.geProbes.trans hR1.1.geProbes) (by have := hR1.1.callsInc; have := hR2.1.callsInc; omega) (Nat.le_trans hR1.1.missMono hR2.1.missMono)
                (Nat.le_trans hR1.1.ramMono hR2.1.ramMono) (fun hmCap => ?_)
        have htc1 := hR1.1.callsInc; have htc2 := hR2.1.callsInc; have hrm1 := hR1.1.ramMono; have hrm2 := hR2.1.ramMono; have h1 := hR1.1.ramBound (Nat.le_trans hR2.1.missMono hmCap)
        have h2 := hR2.1.ramBound (by rw [hR1.1.hdr.nCap]; exact hmCap); rw [hR1.1.hdr.nCap] at h2
        have hmul : ((evalH6FSLPAux (evalH6FSLPAux st a x).2 b (evalH6FSLPAux st a x).1).2.totalCalls - st.totalCalls) * h6PerCallCap st.nCap =
                    ((evalH6FSLPAux (evalH6FSLPAux st a x).2 b (evalH6FSLPAux st a x).1).2.totalCalls - (evalH6FSLPAux st a x).2.totalCalls) * h6PerCallCap st.nCap + ((evalH6FSLPAux st a x).2.totalCalls - st.totalCalls) * h6PerCallCap st.nCap := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
theorem evalH6TopLevel_spec {st : H6FusedState} (hinv : H6StateInv st) {g : Nat} (hg : g < st.dag.length) {x : H6Dyad} (hxPos : match x with | .exact d => Dyad.Lt Dyad.zero d | _ => True) :
    let res := evalH6TopLevel st g x
    H6EvalPost st res.2 ∧ Dyad.Eqv (h6DyadToDyad res.1) ((evalDAG st.dag g).fwd (h6DyadToDyad x)) := by
  have hF := evalH6FSLPAux_spec g st (h6DyadToDyad x) hinv hg; dsimp only at hF ⊢; unfold evalH6TopLevel; rw [listGet?_eq_getElem?]
  cases hm : (st.metas[g]? : Option GateH6Meta) with
  | none => exact hF
  | some m =>
    dsimp only
    cases hfp : tryH6TagFastPath st.tier m.tag x with
    | none => exact hF
    | some p =>
      rcases p with ⟨y, w⟩; dsimp only
      have hms := hinv.metaSound g m hg hm; have hPos := h6DyadToDyad_pos_of_germ x hxPos
      have hFast : Dyad.Eqv (h6DyadToDyad y) ((evalDAG st.dag g).fwd (h6DyadToDyad x)) ∧ w = 4 := by
        unfold tryH6TagFastPath at hfp
        cases ht : tierAllowsTag st.tier m.tag <;> simp only [ht, Bool.not_false, Bool.not_true, ↓reduceIte] at hfp
        · cases hfp
        · cases hmt : m.tag <;> cases x <;> simp only [hmt] at hfp <;> try cases hfp
          · rename_i k m' r d; by_cases hcond : (decide (r + m' ≤ 2 ^ k) && decide (1 ≤ d)) = true
            · rw [if_pos hcond] at hfp; cases hfp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨Dyad.eqv_symm (Dyad.eqv_trans (hms.2 _ (by rw [hmt]; rfl) _ hPos) (four_family_iter_step_exact k m' r d hcond.1 hcond.2).1), rfl⟩
            · rw [if_neg hcond] at hfp; cases hfp
          · rename_i k m' r d; by_cases hcond : ((decide (r + m' ≤ 2 ^ k) && decide (1 ≤ d)) && (r % 2 == 0) && (m' % 2 == 0)) = true
            · rw [if_pos hcond] at hfp; cases hfp; simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨hrm, hd⟩, hr0⟩, hm0⟩
              have h4 := (four_family_iter_step_exact k m' r d hrm hd).2.1
              have hTr : thueRangeOnes r m' = m' / 2 := by unfold thueRangeOnes thuePrefixOnes; have hrm0 : (r + m') % 2 = 0 := (by omega); simp only [hrm0, hr0, show (0 == 1) = false by decide, Bool.false_and]; omega
              rw [hTr] at h4; exact ⟨Dyad.eqv_symm (Dyad.eqv_trans (hms.2 _ (by rw [hmt]; rfl) _ hPos) h4), rfl⟩
            · rw [if_neg hcond] at hfp; cases hfp
          · rename_i k m' r d; by_cases hcond : (decide (r + m' ≤ 2 ^ k) && decide (1 ≤ d)) = true
            · rw [if_pos hcond] at hfp; cases hfp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨Dyad.eqv_symm (Dyad.eqv_trans (hms.2 _ (by rw [hmt]; rfl) _ hPos) (four_family_iter_step_exact k m' r d hcond.1 hcond.2).2.2.1), rfl⟩
            · rw [if_neg hcond] at hfp; cases hfp
          · rename_i k m' r d; by_cases hcond : (decide (r + m' ≤ 2 ^ k) && decide (1 ≤ d)) = true
            · rw [if_pos hcond] at hfp; cases hfp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨Dyad.eqv_symm (Dyad.eqv_trans (hms.2 _ (by rw [hmt]; rfl) _ hPos) (four_family_iter_step_exact k m' r d hcond.1 hcond.2).2.2.2), rfl⟩
            · rw [if_neg hcond] at hfp; cases hfp
      refine ⟨⟨⟨hinv.wfDag, hinv.lenMeta, hinv.lenCache, hinv.metaSound, hinv.cacheBal, hinv.cacheSound, hinv.cacheBound, hinv.cons, by dsimp only; have := hinv.missLeCalls; omega, hinv.jpNodesEq, hinv.zeroSlot0⟩,
               ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega, fun _ => ?_⟩, hFast.1⟩
      dsimp only; have h1 : st.totalCalls + 1 - st.totalCalls = 1 := by omega
      rw [hFast.2, h1, Nat.one_mul]; unfold h6PerCallCap; omega
structure H6LoopPost (st st' : H6FusedState) : Prop where
  inv      : H6StateInv st'
  hdr      : H6HeaderEq st' st
  callsM   : st.totalCalls ≤ st'.totalCalls
  missM    : st.totalMisses ≤ st'.totalMisses
  ramM     : st.ramCost ≤ st'.ramCost
  ramBound : st'.totalMisses ≤ st.nCap → st'.ramCost - st.ramCost ≤ (st'.totalCalls - st.totalCalls) * h6PerCallCap st.nCap
theorem certifyFixesGeOneLoop_spec (rem : Nat) : ∀ (st : H6FusedState) (g slot : Nat), H6StateInv st → g < st.dag.length →
    let res := certifyFixesGeOneLoop st g rem slot
    H6LoopPost st res.2 ∧ res.1 = refGaugeCheck st.dag g rem slot := by
  induction rem with
  | zero => intro st g slot hinv _; dsimp only [certifyFixesGeOneLoop, refGaugeCheck]; exact ⟨⟨hinv, H6HeaderEq.refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => by simp⟩, rfl⟩
  | succ m ih =>
    intro st g slot hinv hg; dsimp only; unfold certifyFixesGeOneLoop refGaugeCheck; dsimp only; rw [evalDAGFwd_eq]; have hF := evalH6FSLPAux_spec g st (probePt slot) hinv hg; dsimp only at hF
    cases hEv : evalH6FSLPAux st g (probePt slot) with
    | mk y st1 =>
      rw [hEv] at hF; dsimp only at hF ⊢
      have hEqvB : Dyad.eqvb y (probePt slot) = Dyad.eqvb ((evalDAG st.dag g).fwd (probePt slot)) (probePt slot) := by
        cases hb : Dyad.eqvb ((evalDAG st.dag g).fwd (probePt slot)) (probePt slot) with
        | true => exact Dyad.eqvb_true_iff.mpr (Dyad.eqv_trans hF.2 (Dyad.eqvb_true_iff.mp hb))
        | false =>
          cases hb' : Dyad.eqvb y (probePt slot) with
          | false => rfl
          | true => have hcontr := Dyad.eqvb_true_iff.mpr (Dyad.eqv_trans (Dyad.eqv_symm hF.2) (Dyad.eqvb_true_iff.mp hb')); rw [hb] at hcontr; cases hcontr
      rw [hEqvB]
      have hi2 : H6StateInv { st1 with totalGeOneProbes := st1.totalGeOneProbes + 1 } :=
        ⟨hF.1.inv.wfDag, hF.1.inv.lenMeta, hF.1.inv.lenCache, hF.1.inv.metaSound, hF.1.inv.cacheBal, hF.1.inv.cacheSound, hF.1.inv.cacheBound, hF.1.inv.cons, hF.1.inv.missLeCalls, hF.1.inv.jpNodesEq, hF.1.inv.zeroSlot0⟩
      have hHdr1' : H6HeaderEq { st1 with totalGeOneProbes := st1.totalGeOneProbes + 1 } st := ⟨hF.1.hdr.dag, hF.1.hdr.metas, hF.1.hdr.signs, hF.1.hdr.gauges, hF.1.hdr.anns, hF.1.hdr.comms, hF.1.hdr.nCap, hF.1.hdr.tier, hF.1.hdr.useG, hF.1.hdr.useC⟩
      cases hchk : Dyad.eqvb ((evalDAG st.dag g).fwd (probePt slot)) (probePt slot) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨⟨hi2, hHdr1', by dsimp only; have := hF.1.callsInc; omega, hF.1.missMono, hF.1.ramMono, hF.1.ramBound⟩, trivial⟩
      | true =>
        simp only [↓reduceIte]; let st1' : H6FusedState := { st1 with totalGeOneProbes := st1.totalGeOneProbes + 1 }; have hRec := ih st1' g (slot + 1) hi2 (by rw [show st1'.dag = st.dag from hF.1.hdr.dag]; exact hg); dsimp only at hRec
        refine ⟨⟨hRec.1.inv, hRec.1.hdr.trans hHdr1', by have h1 := hF.1.callsInc; have h2 := hRec.1.callsM; dsimp only [st1'] at h2; omega, Nat.le_trans hF.1.missMono hRec.1.missM, Nat.le_trans hF.1.ramMono hRec.1.ramM, fun hmCap => ?_⟩,
                by rw [hRec.2, show st1'.dag = st.dag from hF.1.hdr.dag]⟩
        have htc1 := hF.1.callsInc; have htc2 : st1.totalCalls ≤ (certifyFixesGeOneLoop st1' g m (slot + 1)).2.totalCalls := hRec.1.callsM; have hrm1 := hF.1.ramMono; have hrm2 : st1.ramCost ≤ (certifyFixesGeOneLoop st1' g m (slot + 1)).2.ramCost := hRec.1.ramM
        have h1 := hF.1.ramBound (Nat.le_trans hRec.1.missM hmCap)
        have h2 : (certifyFixesGeOneLoop st1' g m (slot + 1)).2.ramCost - st1.ramCost ≤ ((certifyFixesGeOneLoop st1' g m (slot + 1)).2.totalCalls - st1.totalCalls) * h6PerCallCap st.nCap := by
          have := hRec.1.ramBound (by rw [show st1'.nCap = st.nCap from hF.1.hdr.nCap]; exact hmCap); rwa [show st1'.nCap = st.nCap from hF.1.hdr.nCap] at this
        have hmul : ((certifyFixesGeOneLoop st1' g m (slot + 1)).2.totalCalls - st.totalCalls) * h6PerCallCap st.nCap = ((certifyFixesGeOneLoop st1' g m (slot + 1)).2.totalCalls - st1.totalCalls) * h6PerCallCap st.nCap +
                    (st1.totalCalls - st.totalCalls) * h6PerCallCap st.nCap := by
          rw [← Nat.add_mul]; congr 1; omega
        change (certifyFixesGeOneLoop st1' g m (slot + 1)).2.ramCost - st.ramCost ≤
               ((certifyFixesGeOneLoop st1' g m (slot + 1)).2.totalCalls - st.totalCalls) * h6PerCallCap st.nCap
        omega
theorem certifyFixesGeOneLoop_probes_mono (rem : Nat) : ∀ (st : H6FusedState) (g slot : Nat), H6StateInv st → g < st.dag.length → st.totalGeOneProbes ≤ (certifyFixesGeOneLoop st g rem slot).2.totalGeOneProbes := by
  induction rem with
  | zero => intros; exact Nat.le_refl _
  | succ m ih =>
    intro st g slot hi hg; unfold certifyFixesGeOneLoop; dsimp only; have hF := evalH6FSLPAux_spec g st (probePt slot) hi hg
    have hi2 : H6StateInv { (evalH6FSLPAux st g (probePt slot)).2 with totalGeOneProbes := (evalH6FSLPAux st g (probePt slot)).2.totalGeOneProbes + 1 } :=
      ⟨hF.1.inv.wfDag, hF.1.inv.lenMeta, hF.1.inv.lenCache, hF.1.inv.metaSound, hF.1.inv.cacheBal, hF.1.inv.cacheSound, hF.1.inv.cacheBound, hF.1.inv.cons, hF.1.inv.missLeCalls, hF.1.inv.jpNodesEq, hF.1.inv.zeroSlot0⟩
    split
    · have hRec := ih _ g (slot + 1) hi2 (by rw [hF.1.hdr.dag]; exact hg); dsimp only at hRec; have := hF.1.geProbes; omega
    · dsimp only; have := hF.1.geProbes; omega
theorem refGaugeCheck_true_of_fixesGeOne {dag : List DAGGate} {g : Nat} (hf : DyadHomeo.FixesGeOne (evalDAG dag g)) : ∀ rem slot, 1 ≤ slot → refGaugeCheck dag g rem slot = true := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ m ih => intro slot hs; unfold refGaugeCheck; dsimp only; rw [evalDAGFwd_eq]; have heq := DyadHomeo.bandSupported_zero_eq_id hf (probePt_ge_one slot hs); rw [Dyad.eqvb_true_iff.mpr heq]; exact ih (slot + 1) (by omega)
theorem stepH6JumpPowOpNet_spec {st : H6FusedState} (hinv : H6StateInv st) {cmd : OpCmd} (hwf : OpCmdWF st.dag.length cmd) :
    let st' := stepH6JumpPowOpNet st cmd
    H6StateInv st' ∧ toRefOpNet st' = stepRefOpNet (toRefOpNet st) cmd ∧ st'.nCap = st.nCap ∧ st.totalCalls ≤ st'.totalCalls ∧ st.totalMisses ≤ st'.totalMisses ∧ st.totalGeOneProbes ≤ st'.totalGeOneProbes ∧ st.ramCost ≤ st'.ramCost ∧ (st'.totalMisses ≤ st.nCap →
      st'.ramCost - st.ramCost ≤ (st'.totalCalls - st.totalCalls) * h6PerCallCap st.nCap + (st'.totalGeOneProbes - st.totalGeOneProbes) + 2) := by
  cases cmd with
  | addGate g =>
    dsimp only [stepH6JumpPowOpNet, stepRefOpNet, toRefOpNet]
    have hwf' : DAGWF (st.dag ++ [g]) := by
      intro i g' hg'
      by_cases hi : i < st.dag.length
      · rw [List.getElem?_append_left hi] at hg'; exact hinv.wfDag i g' hg'
      · have hieq : i = st.dag.length := by
          cases hlt : Nat.lt_or_ge i (st.dag ++ [g]).length with
          | inl h => simp at h; omega
          | inr h => rw [List.getElem?_eq_none h] at hg'; cases hg'
        subst hieq; rw [List.getElem?_append_right (Nat.le_refl _)] at hg'; simp at hg'; subst hg'
        cases g <;> exact hwf
    have hms := computeGateMeta_sound hinv.wfDag hinv.metaSound g (by cases g <;> exact hwf)
    have hInv' : H6StateInv { st with dag := st.dag ++ [g], metas := st.metas ++ [computeGateMeta st.metas g], caches := st.caches ++ [emptyGateCache], ramCost := st.ramCost + 1 } := by
      refine ⟨hwf', by simp [hinv.lenMeta], by simp [hinv.lenCache], ?_, ?_, ?_, ?_, hinv.cons, hinv.missLeCalls, hinv.jpNodesEq, hinv.zeroSlot0⟩
      · intro i m hi hm
        by_cases hlt : i < st.dag.length
        · rw [evalDAG_append_lt hinv.wfDag i hlt]; rw [List.getElem?_append_left (by rw [hinv.lenMeta]; exact hlt)] at hm; exact hinv.metaSound i m hlt hm
        · have hieq : i = st.dag.length := by simp at hi; omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_of_eq hinv.lenMeta), hinv.lenMeta, Nat.sub_self] at hm; simp at hm; subst hm; have hdg : (st.dag ++ [g])[st.dag.length]? = some g := (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
          rw [evalDAG_eq_of_getElem hwf' hdg]
          cases g with
          | id => exact hms | genx => exact hms | genX => exact hms | lift a => dsimp only at hwf hms ⊢; rw [evalDAG_append_lt hinv.wfDag a hwf]; exact hms
          | cat a b => dsimp only at hwf hms ⊢; rw [evalDAG_append_lt hinv.wfDag a hwf.1, evalDAG_append_lt hinv.wfDag b hwf.2]; exact hms
      · intro i gc hi hgc
        by_cases hlt : i < st.dag.length
        · rw [List.getElem?_append_left (by rw [hinv.lenCache]; exact hlt)] at hgc; exact hinv.cacheBal i gc hlt hgc
        · have hieq : i = st.dag.length := by simp at hi; omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_of_eq hinv.lenCache), hinv.lenCache, Nat.sub_self] at hgc; simp at hgc; subst hgc; exact gateCacheBalanced_empty
      · intro i gc hi hgc
        by_cases hlt : i < st.dag.length
        · rw [evalDAG_append_lt hinv.wfDag i hlt]; rw [List.getElem?_append_left (by rw [hinv.lenCache]; exact hlt)] at hgc; exact hinv.cacheSound i gc hlt hgc
        · have hieq : i = st.dag.length := by simp at hi; omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_of_eq hinv.lenCache), hinv.lenCache, Nat.sub_self] at hgc; simp at hgc; subst hgc; exact gateCacheSound_empty _
      · intro i gc hi hgc
        by_cases hlt : i < st.dag.length
        · rw [List.getElem?_append_left (by rw [hinv.lenCache]; exact hlt)] at hgc; exact hinv.cacheBound i gc hlt hgc
        · have hieq : i = st.dag.length := by simp at hi; omega
          subst hieq; rw [List.getElem?_append_right (Nat.le_of_eq hinv.lenCache), hinv.lenCache, Nat.sub_self] at hgc; simp at hgc; subst hgc; exact Nat.zero_le _
    exact ⟨hInv', rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, fun _ => by omega⟩
  | evalSign g x =>
    dsimp only [stepH6JumpPowOpNet, stepRefOpNet, toRefOpNet]; rw [evalDAGFwd_eq]; have hT := evalH6TopLevel_spec hinv hwf.1 hwf.2; dsimp only at hT
    cases hEv : evalH6TopLevel st g x with
    | mk y st1 =>
      rw [hEv] at hT; dsimp only at hT ⊢
      have hSign : h6DyadGtOneBool y = Dyad.ltb Dyad.one ((evalDAG st.dag g).fwd (h6DyadToDyad x)) := by
        rw [h6DyadGtOneBool_eq]
        cases hb : Dyad.ltb Dyad.one ((evalDAG st.dag g).fwd (h6DyadToDyad x)) with
        | true => exact Dyad.ltb_true_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hT.2)).mp (Dyad.ltb_true_iff.mp hb))
        | false =>
          cases hb' : Dyad.ltb Dyad.one (h6DyadToDyad y) with
          | false => rfl
          | true => have hc := Dyad.ltb_true_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) hT.2).mp (Dyad.ltb_true_iff.mp hb')); rw [hb] at hc; cases hc
      refine ⟨⟨hT.1.inv.wfDag, hT.1.inv.lenMeta, hT.1.inv.lenCache, hT.1.inv.metaSound, hT.1.inv.cacheBal, hT.1.inv.cacheSound, hT.1.inv.cacheBound, hT.1.inv.cons, hT.1.inv.missLeCalls, hT.1.inv.jpNodesEq, hT.1.inv.zeroSlot0⟩,
              by rw [hT.1.hdr.dag, hT.1.hdr.signs, hT.1.hdr.gauges, hT.1.hdr.anns, hT.1.hdr.comms, hSign], hT.1.hdr.nCap, by have := hT.1.callsInc; omega, hT.1.missMono, by have := hT.1.geProbes; omega,
              by have := hT.1.ramMono; omega, fun hm => by have := hT.1.ramBound hm; have := hT.1.ramMono; omega⟩
  | hkGauge g r =>
    dsimp only [stepH6JumpPowOpNet, stepRefOpNet, toRefOpNet]; unfold certifyFixesGeOne; rw [listGet?_eq_getElem?]; have hLoop := certifyFixesGeOneLoop_spec r st g 1 hinv hwf; dsimp only at hLoop; have hGMono := certifyFixesGeOneLoop_probes_mono r st g 1 hinv hwf
    have hCaseLoop : let st' := { (certifyFixesGeOneLoop st g r 1).2 with gauges := (certifyFixesGeOneLoop st g r 1).2.gauges ++ [(certifyFixesGeOneLoop st g r 1).1] }
        H6StateInv st' ∧ toRefOpNet st' = { toRefOpNet st with gauges := st.gauges ++ [refGaugeCheck st.dag g r 1] } ∧ st'.nCap = st.nCap ∧ st.totalCalls ≤ st'.totalCalls ∧ st.totalMisses ≤ st'.totalMisses ∧
        st.totalGeOneProbes ≤ st'.totalGeOneProbes ∧ st.ramCost ≤ st'.ramCost ∧ (st'.totalMisses ≤ st.nCap → st'.ramCost - st.ramCost ≤ (st'.totalCalls - st.totalCalls) * h6PerCallCap st.nCap + (st'.totalGeOneProbes - st.totalGeOneProbes) + 2) := by
      refine ⟨⟨hLoop.1.inv.wfDag, hLoop.1.inv.lenMeta, hLoop.1.inv.lenCache, hLoop.1.inv.metaSound, hLoop.1.inv.cacheBal, hLoop.1.inv.cacheSound, hLoop.1.inv.cacheBound, hLoop.1.inv.cons, hLoop.1.inv.missLeCalls, hLoop.1.inv.jpNodesEq, hLoop.1.inv.zeroSlot0⟩,
              by unfold toRefOpNet; dsimp only; rw [hLoop.2, hLoop.1.hdr.dag, hLoop.1.hdr.signs, hLoop.1.hdr.gauges, hLoop.1.hdr.anns, hLoop.1.hdr.comms], hLoop.1.hdr.nCap, hLoop.1.callsM, hLoop.1.missM, hGMono, hLoop.1.ramM,
              fun hmCap => by dsimp only at hmCap ⊢; have := hLoop.1.ramBound hmCap; omega⟩
    by_cases hug : st.useGauge = true
    · rw [if_pos hug]; cases hm : (st.metas[g]? : Option GateH6Meta) with
      | none => exact hCaseLoop
      | some m =>
        dsimp only; by_cases hfix : m.fixesGeOne = true
        · rw [if_pos hfix]; dsimp only; have href := refGaugeCheck_true_of_fixesGeOne ((hinv.metaSound g m hwf hm).1 hfix) r 1 (by omega)
          refine ⟨⟨hinv.wfDag, hinv.lenMeta, hinv.lenCache, hinv.metaSound, hinv.cacheBal, hinv.cacheSound, hinv.cacheBound, hinv.cons, hinv.missLeCalls, hinv.jpNodesEq, hinv.zeroSlot0⟩,
                  by rw [href], rfl, Nat.le_refl _, Nat.le_refl _, by omega, by omega, fun _ => by omega⟩
        · rw [if_neg hfix]; exact hCaseLoop
    · rw [if_neg hug]; exact hCaseLoop
  | annEdge g =>
    dsimp only [stepH6JumpPowOpNet, stepRefOpNet, toRefOpNet]
    exact ⟨⟨hinv.wfDag, hinv.lenMeta, hinv.lenCache, hinv.metaSound, hinv.cacheBal, hinv.cacheSound, hinv.cacheBound, hinv.cons, hinv.missLeCalls, hinv.jpNodesEq, hinv.zeroSlot0⟩, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, fun _ => by omega⟩
  | commPush g =>
    dsimp only [stepH6JumpPowOpNet, stepRefOpNet, toRefOpNet]
    exact ⟨⟨hinv.wfDag, hinv.lenMeta, hinv.lenCache, hinv.metaSound, hinv.cacheBal, hinv.cacheSound, hinv.cacheBound, hinv.cons, hinv.missLeCalls, hinv.jpNodesEq, hinv.zeroSlot0⟩, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, fun _ => by omega⟩
theorem opProgWF_step_of_ref_eq {st st' : H6FusedState} {c : OpCmd} {rest : List OpCmd} (h : toRefOpNet st' = stepRefOpNet (toRefOpNet st) c) (hw : OpProgWF st.dag.length (c :: rest)) : OpProgWF st'.dag.length rest := by
  have hd := congrArg RefOpNet.dag h
  cases c <;> (dsimp only [toRefOpNet, stepRefOpNet] at hd; dsimp only [OpProgWF] at hw; rw [hd]; try rw [List.length_append])
  all_goals exact hw.2
/-- **HEADLINE THEOREM 1 (`theorem_h6_jumppow_opnet_exact_semantics`)**:
    100% ZERO-ORACLE EXACT LOCKSTEP PARITY between the executable `H6JumpPowOpNet` machine and `RefOpNet`
    across ALL engine tiers, ALL `useGauge`/`useCoalesce` settings, and ALL well-formed `OpNet` programs, with exact cache conservation (`storeCount + totalMerges = totalMisses`), certified `FixesGeOne`, AND `totalSlot0Probes = 0`! -/
theorem theorem_h6_jumppow_opnet_exact_semantics (tier : H6EngineTier) (useGauge useCoalesce : Bool) (nCap : Nat) (cmds : List OpCmd) (hwf : OpProgWF 0 cmds) :
    let fin := runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce nCap) cmds
    toRefOpNet fin = runRefOpNet bootRefOpNet cmds ∧ fin.storeCount + fin.totalMerges = fin.totalMisses ∧ fin.totalSlot0Probes = 0 ∧ (∀ i (m : GateH6Meta), i < fin.dag.length → fin.metas[i]? = some m → m.fixesGeOne = true → DyadHomeo.FixesGeOne (evalDAG fin.dag i)) ∧
    (fin.totalMisses ≤ nCap → fin.ramCost ≤ fin.totalCalls * h6PerCallCap nCap + fin.totalGeOneProbes + 2 * cmds.length) := by
  have hRun : ∀ (cs : List OpCmd) (st : H6FusedState), H6StateInv st → OpProgWF st.dag.length cs →
      let fin := runH6JumpPowOpNet st cs
      H6StateInv fin ∧ toRefOpNet fin = runRefOpNet (toRefOpNet st) cs ∧ fin.nCap = st.nCap ∧ st.totalCalls ≤ fin.totalCalls ∧ st.totalMisses ≤ fin.totalMisses ∧ st.totalGeOneProbes ≤ fin.totalGeOneProbes ∧ st.ramCost ≤ fin.ramCost ∧
      (fin.totalMisses ≤ st.nCap → fin.ramCost - st.ramCost ≤ (fin.totalCalls - st.totalCalls) * h6PerCallCap st.nCap + (fin.totalGeOneProbes - st.totalGeOneProbes) + 2 * cs.length) := by
    intro cs; induction cs with
    | nil => intro st hi _; exact ⟨hi, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => by simp [runH6JumpPowOpNet]⟩
    | cons c rest ih =>
      intro st hi hwf'; have hS := stepH6JumpPowOpNet_spec hi hwf'.1; dsimp only at hS; have hR := ih (stepH6JumpPowOpNet st c) hS.1 (opProgWF_step_of_ref_eq hS.2.1 hwf'); dsimp only at hR; rw [hS.2.2.1] at hR
      have hEqRef : toRefOpNet (runH6JumpPowOpNet (stepH6JumpPowOpNet st c) rest) = runRefOpNet (stepRefOpNet (toRefOpNet st) c) rest := (by rw [hR.2.1, hS.2.1]); dsimp only [runH6JumpPowOpNet, runRefOpNet]
      refine ⟨hR.1, hEqRef, hR.2.2.1, Nat.le_trans hS.2.2.2.1 hR.2.2.2.1, Nat.le_trans hS.2.2.2.2.1 hR.2.2.2.2.1, Nat.le_trans hS.2.2.2.2.2.1 hR.2.2.2.2.2.1, Nat.le_trans hS.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.1, fun hmCap => ?_⟩
      have htc1 := hS.2.2.2.1; have htc2 := hR.2.2.2.1; have htm2 := hR.2.2.2.2.1; have h1 := hS.2.2.2.2.2.2.2 (Nat.le_trans htm2 hmCap); have h2 := hR.2.2.2.2.2.2.2 hmCap
      have hmul : ((runH6JumpPowOpNet (stepH6JumpPowOpNet st c) rest).totalCalls - st.totalCalls) * h6PerCallCap st.nCap = ((runH6JumpPowOpNet (stepH6JumpPowOpNet st c) rest).totalCalls - (stepH6JumpPowOpNet st c).totalCalls) * h6PerCallCap st.nCap +
                  ((stepH6JumpPowOpNet st c).totalCalls - st.totalCalls) * h6PerCallCap st.nCap := by
        rw [← Nat.add_mul]; congr 1; omega
      have ha := hS.2.2.2.2.2.1; have hb := hR.2.2.2.2.2.1; have hc := hS.2.2.2.2.2.2.1; have hd := hR.2.2.2.2.2.2.1; simp only [List.length_cons]; omega
  have h0 := hRun cmds (bootH6JumpPowOpNet tier useGauge useCoalesce nCap) (h6StateInv_boot tier useGauge useCoalesce nCap) hwf; dsimp only at h0; refine ⟨h0.2.1, h0.1.cons, h0.1.zeroSlot0, fun i m hi hm hf => (h0.1.metaSound i m hi hm).1 hf, fun hm => ?_⟩
  have h := h0.2.2.2.2.2.2.2 hm; dsimp only [bootH6JumpPowOpNet] at h; simp only [Nat.sub_zero] at h; exact h
/-- **STORE CAPACITY LEMMA**: `N_cap * jpOneCallNodes ≤ 2 ^ (h6CVBits N_cap)` unconditionally! -/
theorem h6JumpPow_store_cap_le_pow2 (N_cap : Nat) : N_cap * h6JumpPowMissNodes N_cap ≤ 2 ^ h6CVBits N_cap := by
  unfold h6JumpPowMissNodes h6CVBits jpBoundaryEffHeight; let L := natLog2 (N_cap + 2); let B := 6 * L + 40; let Hjp := 21 * (L + 2); change N_cap * jpOneCallNodes B Hjp N_cap ≤ 2 ^ B
  have hlt2 : ∀ m, m < 2 ^ m := fun m => by induction m with | zero => decide | succ r ih => rw [Nat.pow_succ]; omega
  have hW : natLog2 (N_cap + 1) + 1 ≤ B + 1 := by have := natLog2_mono (show N_cap + 1 ≤ N_cap + 2 by omega); dsimp only [B, L]; omega
  have hNodes := jpOneCallNodes_le_60000 B Hjp N_cap hW
  have hN : N_cap ≤ 2 ^ (L + 1) := by have := natLog2_pow_bound (N_cap + 2); dsimp only [L]; omega
  have hH : Hjp + 1 ≤ 2 ^ (L + 7) := by
    have h1 : Hjp + 1 ≤ 64 * (L + 1) := (by dsimp only [Hjp, L]; omega); have h2 : L + 1 ≤ 2 ^ (L + 1) := Nat.le_of_lt (hlt2 (L + 1)); have h3 : 64 * 2 ^ (L + 1) = 2 ^ (L + 7) := (by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]; congr 1; omega)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 64 h2) (Nat.le_of_eq h3))
  have hB : B + 1 ≤ 2 ^ (L + 7) := by
    have h1 : B + 1 ≤ 64 * (L + 1) := (by dsimp only [B, L]; omega); have h2 : L + 1 ≤ 2 ^ (L + 1) := Nat.le_of_lt (hlt2 (L + 1)); have h3 : 64 * 2 ^ (L + 1) = 2 ^ (L + 7) := (by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]; congr 1; omega)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 64 h2) (Nat.le_of_eq h3))
  have hB2 : (B + 1) ^ 2 ≤ 2 ^ (2 * L + 14) := by have := Nat.mul_le_mul hB hB; rw [show (B + 1) * (B + 1) = (B + 1) ^ 2 by rw [Nat.pow_succ, Nat.pow_one], ← Nat.pow_add, show L + 7 + (L + 7) = 2 * L + 14 by omega] at this; exact this
  have h60k : 60000 ≤ 2 ^ 16 := (by decide); have hProd := Nat.mul_le_mul hN (Nat.le_trans hNodes (Nat.mul_le_mul (Nat.mul_le_mul h60k hH) hB2))
  have hPowEq : 2 ^ (L + 1) * (2 ^ 16 * 2 ^ (L + 7) * 2 ^ (2 * L + 14)) = 2 ^ (4 * L + 38) := (by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega); rw [hPowEq] at hProd
  exact Nat.le_trans hProd (Nat.pow_le_pow_right (by omega) (show 4 * L + 38 ≤ B by dsimp only [B, L]; omega))
/-- **HEADLINE THEOREM 2 (`theorem_h6_jumppow_opnet_unconditional_deg2_worstcase`)**:
    UNCONDITIONAL **`D = 2`** WORST-CASE DETERMINISTIC RAM ENVELOPE across EVERY arbitrary `OpNet` program:
    1. Sharp `JumpPowDetLC` envelope: `O(N_cap * L^4 * LL)` (`L = natLog2 (N_cap + 2) + 1`, `LL = cvRounds B + 1`), 2. Pure **`D = 2`** collapse: **`≤ C_deg2 * N_cap ^ 2`** (`37.5×` collapse from `63C`'s `D=75`, strictly beating `68B5`'s `D=3`!),
    3. Zero slot-0 probes: `fin.totalSlot0Probes = 0`! -/
theorem theorem_h6_jumppow_opnet_unconditional_deg2_worstcase (tier : H6EngineTier) (useGauge useCoalesce : Bool) (N_cap : Nat) (hN1 : 1 ≤ N_cap) (cmds : List OpCmd) (hwf : OpProgWF 0 cmds)
    (hEnv : let fin := runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds
            fin.totalCalls + fin.totalGeOneProbes + 2 * cmds.length ≤ N_cap) :
    let fin := runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds; let L := natLog2 (N_cap + 2) + 1; let LL := cvRounds (h6CVBits N_cap) + 1
    fin.jpNodes ≤ 2 ^ h6CVBits N_cap ∧ fin.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧ fin.totalSlot0Probes = 0 := by
  have hEx := theorem_h6_jumppow_opnet_exact_semantics tier useGauge useCoalesce N_cap cmds hwf
  have hInvRaw : H6StateInv (runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds) ∧ (runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds).nCap = N_cap := by
    have hRun : ∀ (cs : List OpCmd) (st : H6FusedState), H6StateInv st → OpProgWF st.dag.length cs → H6StateInv (runH6JumpPowOpNet st cs) ∧ (runH6JumpPowOpNet st cs).nCap = st.nCap := by
      intro cs; induction cs with
      | nil => exact fun _ hi _ => ⟨hi, rfl⟩
      | cons c r ih => intro st hi hw; have hs := stepH6JumpPowOpNet_spec hi hw.1; have hr := ih _ hs.1 (opProgWF_step_of_ref_eq hs.2.1 hw); exact ⟨hr.1, hr.2.trans hs.2.2.1⟩
    exact hRun cmds _ (h6StateInv_boot tier useGauge useCoalesce N_cap) hwf
  dsimp only at hEx hEnv ⊢
  generalize runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds = fin at hEx hInvRaw hEnv ⊢
  have hInvN : fin.nCap = N_cap := hInvRaw.2; have hInv : H6StateInv fin := hInvRaw.1; let L := natLog2 (N_cap + 2) + 1; let B := h6CVBits N_cap; let LL := cvRounds B + 1; have hMissLe : fin.totalMisses ≤ N_cap := Nat.le_trans hInv.missLeCalls (by omega)
  have hStCap := h6JumpPow_store_cap_le_pow2 N_cap; have hJpLe : fin.jpNodes ≤ 2 ^ B := (by rw [hInv.jpNodesEq, hInvN]; exact Nat.le_trans (Nat.mul_le_mul_right _ hMissLe) hStCap)
  have hW : h6JumpPowMissWork N_cap (N_cap * h6JumpPowMissNodes N_cap) ≤ 90000000000 * natLog2 (N_cap + 2) * (jpBoundaryEffHeight (N_cap + 2) + 1) * LL * (B + 1) ^ 2 := by
    unfold h6JumpPowMissWork; exact jpOneCallWork_height_bound B (jpBoundaryEffHeight (N_cap + 2)) N_cap _ hStCap
  have hPerCap : h6PerCallCap N_cap ≤ 9000000000000000 * L ^ 4 * LL := by
    unfold h6PerCallCap; have hL1 : 1 ≤ L := (by omega); have hLL1 : 1 ≤ LL := (by omega); have hlog1 : 1 ≤ natLog2 (N_cap + 2) := natLog2_ge_one_of_two_le (by omega); have hlogLe : natLog2 (N_cap + 2) ≤ L := (by omega)
    have hHLe : jpBoundaryEffHeight (N_cap + 2) + 1 ≤ 42 * L := (by unfold jpBoundaryEffHeight; dsimp only [L]; omega); have hBLe : B + 1 ≤ 45 * L := (by dsimp only [B, L]; unfold h6CVBits; omega)
    have hB2 : (B + 1) ^ 2 ≤ 2025 * L ^ 2 := by
      have := Nat.mul_le_mul hBLe hBLe; rw [show (B + 1) * (B + 1) = (B + 1) ^ 2 by rw [Nat.pow_succ, Nat.pow_one], show 45 * L * (45 * L) = 2025 * L ^ 2 by rw [Nat.pow_succ, Nat.pow_one]; rw [show (2025 : Nat) = 45 * 45 by omega]; ac_rfl] at this; exact this
    have hProd := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 90000000000 hlogLe) hHLe) (Nat.le_refl LL)) hB2
    have hEq1 : 90000000000 * L * (42 * L) * LL * (2025 * L ^ 2) = 7654500000000000 * L ^ 4 * LL := by
      have hc : (7654500000000000 : Nat) = 90000000000 * 42 * 2025 := (by omega); rw [show L ^ 4 = L * L * L ^ 2 by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; ac_rfl, hc]; ac_rfl
    rw [hEq1] at hProd
    have hTail : 4 * natLog2 (N_cap + 1) + 12 ≤ 16 * L ^ 4 * LL := by
      have h1 := natLog2_mono (show N_cap + 1 ≤ N_cap + 2 by omega)
      have h2 : L ≤ L ^ 4 * LL := by have hp : 1 ≤ L ^ 3 * LL := Nat.mul_pos (Nat.pow_pos hL1) hLL1; have := Nat.mul_le_mul_left L hp; rw [Nat.mul_one] at this; rwa [show L * (L ^ 3 * LL) = L ^ 4 * LL by rw [Nat.pow_succ L 3]; ac_rfl] at this
      have h16 : 16 * L ≤ 16 * (L ^ 4 * LL) := Nat.mul_le_mul_left 16 h2; rw [show 16 * (L ^ 4 * LL) = 16 * L ^ 4 * LL by ac_rfl] at h16; dsimp only [L] at h16 ⊢; omega
    have hM := Nat.le_trans hW hProd
    have hsum : 7654500000000000 * L ^ 4 * LL + 16 * L ^ 4 * LL ≤ 9000000000000000 * L ^ 4 * LL := by
      have heqA : 7654500000000000 * L ^ 4 * LL = 7654500000000000 * (L ^ 4 * LL) := (by ac_rfl); have heqB : 16 * L ^ 4 * LL = 16 * (L ^ 4 * LL) := (by ac_rfl); have heqC : 9000000000000000 * L ^ 4 * LL = 9000000000000000 * (L ^ 4 * LL) := (by ac_rfl)
      rw [heqA, heqB, heqC, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hRam : fin.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL := by
    have h1 := hEx.2.2.2.2 hMissLe; have h2 := Nat.mul_le_mul (show fin.totalCalls ≤ N_cap by omega) hPerCap; have hL4 : 1 ≤ L ^ 4 * LL := Nat.mul_pos (Nat.pow_pos (by omega : 1 ≤ L)) (by omega)
    have hExtra : fin.totalGeOneProbes + 2 * cmds.length ≤ N_cap * L ^ 4 * LL := by have := Nat.mul_le_mul_left N_cap hL4; rw [Nat.mul_one, show N_cap * (L ^ 4 * LL) = N_cap * L ^ 4 * LL by ac_rfl] at this; omega
    have hSum : N_cap * (9000000000000000 * L ^ 4 * LL) + N_cap * L ^ 4 * LL ≤ 10 ^ 16 * N_cap * L ^ 4 * LL := by
      have heq1 : N_cap * (9000000000000000 * L ^ 4 * LL) = 9000000000000000 * (N_cap * L ^ 4 * LL) := (by ac_rfl)
      have heq2 : 10 ^ 16 * N_cap * L ^ 4 * LL = 10000000000000000 * (N_cap * L ^ 4 * LL) := (by rw [show (10 : Nat) ^ 16 = 10000000000000000 by decide]; ac_rfl); rw [heq1, heq2]; omega
    omega
  have hDeg2 : fin.ramCost ≤ 10 ^ 21 * N_cap ^ 2 := by
    have hLLLe : LL ≤ 45 * L := by have := cvRounds_le_succ B; dsimp only [B, L, LL] at this ⊢; unfold h6CVBits at this ⊢; omega
    have hL5 : L ^ 4 * LL ≤ 45 * L ^ 5 := by have := Nat.mul_le_mul_left (L ^ 4) hLLLe; rwa [show L ^ 4 * (45 * L) = 45 * L ^ 5 by rw [Nat.pow_succ L 4]; ac_rfl] at this
    have hPoly := natLog2_succ_pow5_le_263_mul (show 1 ≤ N_cap + 2 by omega); have hN2 : N_cap + 2 ≤ 3 * N_cap := (by omega)
    have hL5N : L ^ 5 ≤ 789 * N_cap := Nat.le_trans hPoly (Nat.le_trans (Nat.mul_le_mul_left 263 hN2) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _))
    have hBound : 10 ^ 16 * N_cap * L ^ 4 * LL ≤ 10 ^ 21 * N_cap ^ 2 := by
      have h1 := Nat.mul_le_mul_left (10 ^ 16 * N_cap) (Nat.le_trans hL5 (Nat.mul_le_mul_left 45 hL5N)); have heqL : 10 ^ 16 * N_cap * (L ^ 4 * LL) = 10 ^ 16 * N_cap * L ^ 4 * LL := (by ac_rfl)
      have heqR : 10 ^ 16 * N_cap * (45 * (789 * N_cap)) = 35505 * 10 ^ 16 * N_cap ^ 2 := (by rw [show (35505 : Nat) = 45 * 789 by omega, show N_cap ^ 2 = N_cap * N_cap by rw [Nat.pow_succ, Nat.pow_one]]; ac_rfl); rw [heqL, heqR] at h1
      have h3 : 35505 * 10 ^ 16 ≤ 10 ^ 21 := (by rw [show (10 : Nat) ^ 21 = 100000 * 10 ^ 16 by rw [show (100000 : Nat) = 10 ^ 5 by decide, ← Nat.pow_add]]; exact Nat.mul_le_mul_right _ (by decide)); exact Nat.le_trans h1 (Nat.mul_le_mul_right (N_cap ^ 2) h3)
    exact Nat.le_trans hRam hBound
  exact ⟨hJpLe, hRam, hDeg2, hEx.2.2.1⟩

/-! ### Part 6.2: Generic 3-Point Non-Collinearity & `Ω(2^k)` Lower-Bound Engine -/
/-- **UNIVERSAL 3-POINT NON-COLLINEARITY OBSTRUCTION**:
    If `a < mid ≤ b`, `h(mid) - h(a) ≈ scale2 (mid - a) s0`, and `scale2 (b - mid) s0 < h(b) - h(mid)`, NO single sound `MergedBitPiece` can cover BOTH `a` and `b`! -/
theorem mergedBitPiece_no_shared_piece {h : DyadHomeo} {a mid b : Dyad} {s0 : Int} (ham : Dyad.Lt a mid) (hmb : Dyad.Le mid b) (hSlope1 : Dyad.Eqv (Dyad.sub (h.fwd mid) (h.fwd a)) (Dyad.scale2 (Dyad.sub mid a) s0))
    (hSlope2 : Dyad.Lt (Dyad.scale2 (Dyad.sub b mid) s0) (Dyad.sub (h.fwd b) (h.fwd mid))) :
    ∀ pc : MergedBitPiece, pc.Sound h → ¬ (pc.InDom a ∧ pc.InDom b) := by
  intro pc hS ⟨ha, hb⟩; have hmid : pc.InDom mid := ⟨Dyad.le_trans ha.1 (Dyad.le_of_lt ham), match hhi : pc.hi with | none => trivial | some u => Dyad.le_trans hmb (by have := hb.2; rw [hhi] at this; exact this)⟩
  have hDiff : ∀ u v, pc.InDom u → pc.InDom v → Dyad.Eqv (Dyad.sub (h.fwd v) (h.fwd u)) (Dyad.scale2 (Dyad.sub v u) pc.slope) := by
    intro u v hu hv; have h1 := Dyad.sub_congr (Dyad.eqv_trans (hS v hv) (pc.apply_eqv_std v)) (Dyad.eqv_trans (hS u hu) (pc.apply_eqv_std u))
    have h2 : Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.scale2 v pc.slope) pc.offset) (Dyad.add (Dyad.scale2 u pc.slope) pc.offset)) (Dyad.sub (Dyad.scale2 v pc.slope) (Dyad.scale2 u pc.slope)) := by
      unfold Dyad.Eqv Dyad.sub Dyad.add; dsimp only; simp only [Int.add_mul, Int.sub_mul, Int.pow_add]
      have p1 : (Dyad.scale2 v pc.slope).num * (2 : Int) ^ pc.offset.exp * ((2 : Int) ^ (Dyad.scale2 u pc.slope).exp * (2 : Int) ^ pc.offset.exp) * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ (Dyad.scale2 u pc.slope).exp) =
                (Dyad.scale2 v pc.slope).num * (2 : Int) ^ (Dyad.scale2 u pc.slope).exp * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ pc.offset.exp * ((2 : Int) ^ (Dyad.scale2 u pc.slope).exp * (2 : Int) ^ pc.offset.exp)) := by ac_rfl
      have p2 : (Dyad.scale2 u pc.slope).num * (2 : Int) ^ pc.offset.exp * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ pc.offset.exp) * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ (Dyad.scale2 u pc.slope).exp) =
                (Dyad.scale2 u pc.slope).num * (2 : Int) ^ (Dyad.scale2 v pc.slope).exp * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ pc.offset.exp * ((2 : Int) ^ (Dyad.scale2 u pc.slope).exp * (2 : Int) ^ pc.offset.exp)) := by ac_rfl
      have p3 : pc.offset.num * (2 : Int) ^ (Dyad.scale2 v pc.slope).exp * ((2 : Int) ^ (Dyad.scale2 u pc.slope).exp * (2 : Int) ^ pc.offset.exp) * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ (Dyad.scale2 u pc.slope).exp) =
                pc.offset.num * (2 : Int) ^ (Dyad.scale2 u pc.slope).exp * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ pc.offset.exp) * ((2 : Int) ^ (Dyad.scale2 v pc.slope).exp * (2 : Int) ^ (Dyad.scale2 u pc.slope).exp) := by ac_rfl
      omega
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_symm (Dyad.scale2_sub v u pc.slope)))
  have hSubPos : Dyad.Lt Dyad.zero (Dyad.sub mid a) := (by unfold Dyad.Lt at ham; unfold Dyad.Lt Dyad.zero Dyad.sub; dsimp only at ham ⊢; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega)
  have hSlEq : pc.slope = s0 := Dyad.scale2_inj hSubPos (Dyad.eqv_trans (Dyad.eqv_symm (hDiff a mid ha hmid)) hSlope1); have hContr := hDiff mid b hmid hb; rw [hSlEq] at hContr; exact Dyad.not_le_of_lt hSlope2 (Dyad.le_of_eqv hContr)
theorem evalH6FSLPAux_caches_gt_unchanged (g : Nat) : ∀ (st : H6FusedState) (x : Dyad) (t : Nat), g < t → (evalH6FSLPAux st g x).2.caches[t]? = st.caches[t]? := by
  refine nat_strong_ind (P := fun g => ∀ (st : H6FusedState) (x : Dyad) (t : Nat), g < t → (evalH6FSLPAux st g x).2.caches[t]? = st.caches[t]?) ?_ g
  intro g ih st x t hgt; rw [evalH6FSLPAux_unfold]; dsimp only
  cases hhit : (lookupGateCache ((st.caches[g]? : Option OnlineGateCache).getD emptyGateCache) x).1 with
  | some _ => rfl
  | none =>
    dsimp only; rw [listSetCache_getElem?_ne _ g t _ (by omega)]
    cases hdg : (st.dag[g]? : Option DAGGate) with
    | none => rfl
    | some gd => cases gd with
      | id => rfl
      | genx | genX => dsimp only; split <;> rfl
      | lift a =>
        dsimp only; by_cases hag : a < g
        · rw [if_pos hag]; by_cases h1 : Dyad.leb x Dyad.one = true
          · rw [if_pos h1]
          · rw [if_neg h1]; dsimp only; exact ih a hag st (Dyad.subOne x) t (by omega)
        · rw [if_neg hag]
      | cat a b =>
        dsimp only; by_cases hab : a < g ∧ b < g
        · rw [if_pos hab]; dsimp only; exact (ih b hab.2 (evalH6FSLPAux st a x).2 (evalH6FSLPAux st a x).1 t (by omega)).trans (ih a hab.1 st x t (by omega))
        · rw [if_neg hab]
/-- **UNIVERSAL `Ω(2^k)` LOWER-BOUND ENGINE (`evalH6FSLPAux_pow2Tower_exp_lower`)**:
    For ANY `stepG` + doubling tower `iterG j` (`iterG (j+1) = cat (iterG j) (iterG j)`) whose orbit
    `orb 0, ..., orb (2^k - 1)` allows no shared sound `MergedBitPiece` at `stepG`:
    Layer 1 `evalH6FSLPAux` MUST suffer `≥ 2^k` misses AND `≥ 2^k` deterministic RAM! -/
theorem evalH6FSLPAux_pow2Tower_exp_lower (dag : List DAGGate) (hwf : DAGWF dag) (stepG : Nat) (hStepLt : stepG < dag.length) (hStepCat : ∃ a b, dag[stepG]? = some (.cat a b)) (iterG : Nat → Nat) (hIter0 : iterG 0 = stepG) (hIterInc : ∀ j, iterG j < iterG (j + 1))
    (k : Nat)
    (hIterS : ∀ j, j < k → iterG (j + 1) < dag.length ∧ dag[iterG (j + 1)]? = some (.cat (iterG j) (iterG j)))
    (orb : Nat → Dyad) (hOrb : ∀ i, i < 2 ^ k → Dyad.Eqv ((evalDAG dag stepG).fwd (orb i)) (orb (i + 1)))
    (hNoShare : ∀ i j, i < 2 ^ k → j < 2 ^ k → i < j → ∀ pc : MergedBitPiece, pc.Sound (evalDAG dag stepG) → ¬ (pc.InDom (orb i) ∧ pc.InDom (orb j)))
    (st : H6FusedState) (hinv : H6StateInv st) (hdag : st.dag = dag)
    (hEmpty : ∀ m, m ≤ k → ∀ i, i < 2 ^ k → GateCacheUncachedAt ((st.caches[iterG m]? : Option OnlineGateCache).getD emptyGateCache) (orb i)) :
    let res := evalH6FSLPAux st (iterG k) (orb 0)
    Dyad.Eqv res.1 (orb (2 ^ k)) ∧ res.2.totalMisses ≥ st.totalMisses + 2 ^ k ∧ res.2.ramCost ≥ st.ramCost + 2 ^ k := by
  have hIterMono : ∀ m n, m < n → iterG m < iterG n := by
    intro m n hmn; induction n with
    | zero => omega
    | succ q ih =>
      by_cases h : m < q
      · exact Nat.lt_trans (ih h) (hIterInc q)
      · rw [show m = q by omega]; exact hIterInc q
  have hIterLt : ∀ m, m ≤ k → iterG m < dag.length := fun m hm => by
    cases m with | zero => rw [hIter0]; exact hStepLt | succ q => exact (hIterS q (by omega)).1
  have hUncEqv : ∀ gc u v, GateCacheUncachedAt gc u → Dyad.Eqv u v → GateCacheUncachedAt gc v := fun gc u v hu heq =>
    ⟨fun r hr hv => hu.1 r hr ⟨Dyad.le_trans hv.1 (Dyad.le_of_eqv (Dyad.eqv_symm heq)), match hhi : r.hi with | none => trivial | some hi => Dyad.le_trans (Dyad.le_of_eqv heq) (by have := hv.2; rw [hhi] at this; exact this)⟩,
     fun pc hpc hv => hu.2 pc hpc ⟨Dyad.le_trans hv.1 (Dyad.le_of_eqv (Dyad.eqv_symm heq)), match hhi : pc.hi with | none => trivial | some hi => Dyad.le_trans (Dyad.le_of_eqv heq) (by have := hv.2; rw [hhi] at this; exact this)⟩⟩
  have hPtNotIn : ∀ {i t : Nat} {x z : Dyad}, i < 2 ^ k → t < 2 ^ k → i < t → Dyad.Eqv x (orb i) → ¬ (MergedBitPiece.pointPiece x z).InDom (orb t) := by
    intro i t x z hi ht hilt heq hIn; have heqt : Dyad.Eqv (orb t) (orb i) := Dyad.eqv_trans (Dyad.eqv_of_le_of_le hIn.2 hIn.1) heq; have hptS := MergedBitPiece.pointPiece_sound (evalDAG dag stepG) (orb i)
    exact hNoShare i t hi ht hilt _ hptS ⟨⟨Dyad.le_refl _, Dyad.le_refl _⟩, ⟨Dyad.le_of_eqv (Dyad.eqv_symm heqt), Dyad.le_of_eqv heqt⟩⟩
  have hRec : ∀ (j : Nat), j ≤ k → ∀ (base : Nat) (x : Dyad) (s : H6FusedState), base + 2 ^ j ≤ 2 ^ k → Dyad.Eqv x (orb base) → H6StateInv s → s.dag = dag →
      (∀ m, m ≤ j → ∀ t, base ≤ t → t < 2 ^ k → GateCacheUncachedAt ((s.caches[iterG m]? : Option OnlineGateCache).getD emptyGateCache) (orb t)) →
      let res := evalH6FSLPAux s (iterG j) x
      H6StateInv res.2 ∧ res.2.dag = dag ∧ Dyad.Eqv res.1 (orb (base + 2 ^ j)) ∧ res.2.totalMisses ≥ s.totalMisses + 2 ^ j ∧ res.2.ramCost ≥ s.ramCost + 2 ^ j ∧
      (∀ m, m ≤ j → ∀ t, base + 2 ^ j ≤ t → t < 2 ^ k → GateCacheUncachedAt ((res.2.caches[iterG m]? : Option OnlineGateCache).getD emptyGateCache) (orb t)) := by
    intro j; induction j with
    | zero =>
      intro hjk base x s hbk hx hi hd hUnc; have hUnc0 := hUnc 0 (Nat.le_refl 0) base (Nat.le_refl base) (by omega); have hUncX := hUncEqv _ _ _ hUnc0 (Dyad.eqv_symm hx); have hNone := lookupGateCache_none_of_uncached hUncX
      have hF := evalH6FSLPAux_spec (iterG 0) s x hi (by rw [hd]; exact hIterLt 0 hjk); dsimp only at hF
      have hEv : Dyad.Eqv (evalH6FSLPAux s (iterG 0) x).1 (orb (base + 1)) := (by rw [hd, hIter0] at hF; rw [hIter0]; exact Dyad.eqv_trans hF.2 (Dyad.eqv_trans ((evalDAG dag stepG).congr hx) (hOrb base (by omega))))
      rcases hStepCat with ⟨a, b, hcat⟩
      have hstepPos : ∃ k0, stepG = k0 + 1 := by
        cases h0 : stepG with
        | zero => rw [h0] at hcat; exact absurd (hwf 0 (.cat a b) hcat) (by simp) | succ k0 => exact ⟨k0, rfl⟩
      rcases hstepPos with ⟨k0, hk0⟩
      have hcw : a < stepG ∧ b < stepG := hwf stepG (.cat a b) hcat; let gc := (s.caches[stepG]? : Option OnlineGateCache).getD emptyGateCache; let y1 := (evalH6FSLPAux s a x).1; let s1 := (evalH6FSLPAux s a x).2
      let z1 := (evalH6FSLPAux s1 b y1).1; let s2 := (evalH6FSLPAux s1 b y1).2; let gc2 := (s2.caches[stepG]? : Option OnlineGateCache).getD emptyGateCache; let ins := insertGateCache s2.useCoalesce gc2 (MergedBitPiece.pointPiece x z1)
      have hUnf : evalH6FSLPAux s (iterG 0) x = (z1, { s2 with caches := listSetCache s2.caches stepG ins.1, storeCount := s2.storeCount + (1 - ins.2.1), jpNodes := s2.jpNodes + h6JumpPowMissNodes s2.nCap, totalCalls := s2.totalCalls + 1, totalMisses := s2.totalMisses + 1, totalMerges := s2.totalMerges + ins.2.1, ramCost := s2.ramCost + (lookupGateCache gc x).2 + ins.2.2 + h6JumpPowMissWork s2.nCap s2.jpNodes }) := by
        rw [hIter0, evalH6FSLPAux_unfold]; rw [hIter0] at hNone; dsimp only [gc] at hNone ⊢; rw [hNone]; dsimp only; have hdcat : s.dag[stepG]? = some (.cat a b) := (by rw [hd]; exact hcat); rw [hdcat]; dsimp only; rw [if_pos hcw]
      have hSpecA := evalH6FSLPAux_spec a s x hi (by rw [hd]; omega); dsimp only at hSpecA; have hSpecB := evalH6FSLPAux_spec b s1 y1 hSpecA.1.inv (by rw [hSpecA.1.hdr.dag, hd]; omega); dsimp only at hSpecB
      have hCgt : s2.caches[stepG]? = s.caches[stepG]? := (evalH6FSLPAux_caches_gt_unchanged b s1 y1 stepG hcw.2).trans (evalH6FSLPAux_caches_gt_unchanged a s x stepG hcw.1)
      have hInsMiss : (evalH6FSLPAux s (iterG 0) x).2.totalMisses ≥ s.totalMisses + 1 := by rw [hUnf]; dsimp only; have hma := hSpecA.1.missMono; have hmb := hSpecB.1.missMono; dsimp only [s1, s2, y1] at hma hmb ⊢; omega
      have hInsRam : (evalH6FSLPAux s (iterG 0) x).2.ramCost ≥ s.ramCost + 1 := by
        rw [hUnf]; dsimp only; have hposW : 1 ≤ h6JumpPowMissWork s2.nCap s2.jpNodes := (by unfold h6JumpPowMissWork jpOneCallWork; dsimp only; omega); have hRamA := hSpecA.1.ramMono; have hRamB := hSpecB.1.ramMono; dsimp only [s1, s2, y1] at hRamA hRamB hposW ⊢; omega
      refine ⟨hF.1.inv, hF.1.hdr.dag.trans hd, hEv, hInsMiss, hInsRam, fun m hm t hbt htk => ?_⟩
      rw [Nat.le_zero.mp hm, hUnf]; dsimp only; rw [hIter0]; rw [listSetCache_getElem?_eq _ _ _ (by rw [hSpecB.1.inv.lenCache, hSpecB.1.hdr.dag, hSpecA.1.hdr.dag, hd]; exact hStepLt)]; dsimp only [Option.getD, ins, gc2]; rw [hCgt]
      have hgcSnd : ∀ r0, ((s.caches[stepG]? : Option OnlineGateCache).getD emptyGateCache).ray = some r0 → r0.hi = none := by
        cases hc : s.caches[stepG]? with
        | none => intro _ hr; cases hr
        | some gc' => intro r0 hr; exact ((hi.cacheSound stepG gc' (by rw [hd]; exact hStepLt) hc).1 r0 hr).1
      refine insertGateCache_preserves_uncached _ _ _ _ hgcSnd ?_ (hPtNotIn (by omega) htk (by omega) hx)
      have := hUnc 0 (Nat.le_refl 0) t (by omega) htk; rwa [hIter0] at this
    | succ r ih =>
      intro hrk base x s hbk hx hi hd hUnc; have hpr1 := pow2_pos (r + 1); have hUncR := hUnc (r + 1) (Nat.le_refl _) base (Nat.le_refl base) (by omega); have hNone := lookupGateCache_none_of_uncached (hUncEqv _ _ _ hUncR (Dyad.eqv_symm hx))
      have hIS := hIterS r (by omega); have hF := evalH6FSLPAux_spec (iterG (r + 1)) s x hi (by rw [hd]; exact hIS.1); dsimp only at hF
      have hStepPos : ∃ k0, iterG (r + 1) = k0 + 1 := by
        cases h0 : iterG (r + 1) with
        | zero => rw [h0] at hIS; exact absurd (hwf 0 (.cat (iterG r) (iterG r)) hIS.2) (by simp) | succ k0 => exact ⟨k0, rfl⟩
      rcases hStepPos with ⟨k0, hk0⟩
      have hcw := hwf (iterG (r + 1)) (.cat (iterG r) (iterG r)) hIS.2; let gc := (s.caches[iterG (r + 1)]? : Option OnlineGateCache).getD emptyGateCache; let y1 := (evalH6FSLPAux s (iterG r) x).1; let s1 := (evalH6FSLPAux s (iterG r) x).2
      let z1 := (evalH6FSLPAux s1 (iterG r) y1).1; let s2 := (evalH6FSLPAux s1 (iterG r) y1).2; let gc2 := (s2.caches[iterG (r + 1)]? : Option OnlineGateCache).getD emptyGateCache; let ins := insertGateCache s2.useCoalesce gc2 (MergedBitPiece.pointPiece x z1)
      have hUnf : evalH6FSLPAux s (iterG (r + 1)) x = (z1, { s2 with caches := listSetCache s2.caches (iterG (r + 1)) ins.1, storeCount := s2.storeCount + (1 - ins.2.1), jpNodes := s2.jpNodes + h6JumpPowMissNodes s2.nCap, totalCalls := s2.totalCalls + 1, totalMisses := s2.totalMisses + 1, totalMerges := s2.totalMerges + ins.2.1, ramCost := s2.ramCost + (lookupGateCache gc x).2 + ins.2.2 + h6JumpPowMissWork s2.nCap s2.jpNodes }) := by
        rw [evalH6FSLPAux_unfold]; dsimp only [gc] at hNone ⊢; rw [hNone]; dsimp only; have hdcat : s.dag[iterG (r + 1)]? = some (.cat (iterG r) (iterG r)) := (by rw [hd]; exact hIS.2); rw [hdcat]; dsimp only; rw [if_pos hcw]
      have hP1 := ih (by omega) base x s (by rw [Nat.pow_succ] at hbk; omega) hx hi hd (fun m hm => hUnc m (by omega)); dsimp only at hP1; have hP2 := ih (by omega) (base + 2 ^ r) y1 s1 (by rw [Nat.pow_succ] at hbk; omega) hP1.2.2.1 hP1.1 hP1.2.1 hP1.2.2.2.2.2
      dsimp only at hP2; have hCgt : s2.caches[iterG (r + 1)]? = s.caches[iterG (r + 1)]? := (evalH6FSLPAux_caches_gt_unchanged (iterG r) s1 y1 (iterG (r + 1)) (hIterInc r)).trans (evalH6FSLPAux_caches_gt_unchanged (iterG r) s x (iterG (r + 1)) (hIterInc r))
      have hPow2 : base + 2 ^ r + 2 ^ r = base + 2 ^ (r + 1) := (by rw [Nat.pow_succ]; omega)
      refine ⟨hF.1.inv, hF.1.hdr.dag.trans hd, by rw [hUnf]; dsimp only; rw [← hPow2]; exact hP2.2.2.1, by rw [hUnf]; dsimp only; have hm1 := hP1.2.2.2.1; have hm2 := hP2.2.2.2.1; dsimp only [s1, s2, y1] at hm1 hm2 ⊢; rw [Nat.pow_succ]; omega,
              by rw [hUnf]; dsimp only; have hr1 := hP1.2.2.2.2.1; have hr2 := hP2.2.2.2.2.1; dsimp only [s1, s2, y1] at hr1 hr2 ⊢; rw [Nat.pow_succ]; omega, fun m hm t hbt htk => ?_⟩
      rw [hUnf]; dsimp only
      by_cases hmeq : m = r + 1
      · subst hmeq; rw [listSetCache_getElem?_eq _ _ _ (by rw [hP2.1.lenCache, hP2.2.1]; exact hIS.1)]; dsimp only [Option.getD, ins, gc2]; rw [hCgt]
        have hgcSnd : ∀ r0, ((s.caches[iterG (r + 1)]? : Option OnlineGateCache).getD emptyGateCache).ray = some r0 → r0.hi = none := by
          cases hc : s.caches[iterG (r + 1)]? with
          | none => intro _ hr; cases hr
          | some gc' => intro r0 hr; exact ((hi.cacheSound (iterG (r + 1)) gc' (by rw [hd]; exact hIS.1) hc).1 r0 hr).1
        have hp2 := pow2_pos (r + 1); exact insertGateCache_preserves_uncached _ _ _ _ hgcSnd (hUnc (r + 1) (Nat.le_refl _) t (by omega) htk) (hPtNotIn (by omega) htk (by omega) hx)
      · have hne : iterG (r + 1) ≠ iterG m := by have := hIterMono m (r + 1) (by omega); omega
        rw [listSetCache_getElem?_ne _ _ _ _ hne]; exact hP2.2.2.2.2.2 m (by omega) t (by omega) htk
  have h0 := hRec k (Nat.le_refl k) 0 (orb 0) st (by omega) (Dyad.eqv_refl _) hinv hdag (fun m hm t _ htk => hEmpty m hm t htk); dsimp only at h0; rw [Nat.zero_add] at h0; exact ⟨h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1⟩

-- =============================================================================
-- SECTION 7: ALL FOUR EXPONENTIAL-SEPARATOR FAMILIES & HEADLINE THEOREM 3
--            (`theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families`)
-- =============================================================================

/-! ### Part 7.1: Generic `addGates`, `addIterDoublings`, and Call-Bound Lemmas -/
def computeMetas (ms : List GateH6Meta) : List DAGGate → List GateH6Meta
  | [] => ms | g :: gs => computeMetas (ms ++ [computeGateMeta ms g]) gs
theorem computeMetas_append (ms : List GateH6Meta) (gs1 gs2 : List DAGGate) : computeMetas ms (gs1 ++ gs2) = computeMetas (computeMetas ms gs1) gs2 := by induction gs1 generalizing ms with | nil => rfl | cons g r ih => exact ih (ms ++ [computeGateMeta ms g])
theorem computeMetas_length (ms : List GateH6Meta) (gs : List DAGGate) : (computeMetas ms gs).length = ms.length + gs.length := by
  induction gs generalizing ms with
  | nil => simp [computeMetas] | cons g r ih => simp only [computeMetas, ih, List.length_append, List.length_cons, List.length_nil]; omega
theorem computeMetas_getElem?_lt (ms : List GateH6Meta) (gs : List DAGGate) {i : Nat} (hi : i < ms.length) : (computeMetas ms gs)[i]? = ms[i]? := by
  induction gs generalizing ms with
  | nil => rfl | cons g r ih => simp only [computeMetas]; rw [ih (ms ++ [computeGateMeta ms g]) (by rw [List.length_append]; omega), List.getElem?_append_left hi]
theorem runH6JumpPowOpNet_append (st : H6FusedState) (cs1 cs2 : List OpCmd) : runH6JumpPowOpNet st (cs1 ++ cs2) = runH6JumpPowOpNet (runH6JumpPowOpNet st cs1) cs2 := by induction cs1 generalizing st with | nil => rfl | cons c r ih => exact ih (stepH6JumpPowOpNet st c)
theorem runH6JumpPowOpNet_addGates (st : H6FusedState) (gs : List DAGGate) :
    let fin := runH6JumpPowOpNet st (gs.map OpCmd.addGate)
    fin.dag = st.dag ++ gs ∧ fin.metas = computeMetas st.metas gs ∧ fin.caches = st.caches ++ List.replicate gs.length emptyGateCache ∧ fin.signs = st.signs ∧ fin.gauges = st.gauges ∧ fin.anns = st.anns ∧ fin.comms = st.comms ∧
    fin.totalCalls = st.totalCalls ∧ fin.totalMisses = st.totalMisses ∧ fin.totalSlot0Probes = st.totalSlot0Probes ∧ fin.totalGeOneProbes = st.totalGeOneProbes ∧ fin.ramCost = st.ramCost + gs.length ∧ fin.tier = st.tier ∧
    fin.useGauge = st.useGauge ∧ fin.useCoalesce = st.useCoalesce ∧ fin.nCap = st.nCap := by
  induction gs generalizing st with
  | nil => simp [runH6JumpPowOpNet, computeMetas]
  | cons g r ih =>
    dsimp only [List.map, runH6JumpPowOpNet, stepH6JumpPowOpNet]; have h := ih { st with dag := st.dag ++ [g], metas := st.metas ++ [computeGateMeta st.metas g], caches := st.caches ++ [emptyGateCache], ramCost := st.ramCost + 1 }; dsimp only at h
    refine ⟨by rw [h.1, List.append_assoc]; rfl, h.2.1, by rw [h.2.2.1, List.append_assoc]; simp [List.replicate_succ], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, by rw [h.2.2.2.2.2.2.2.2.2.2.2.1]; simp; omega, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
theorem opProgWF_addGates_append (gs : List DAGGate) (tail : List OpCmd) (hdag : DAGWF gs) (htail : OpProgWF gs.length tail) : OpProgWF 0 (gs.map OpCmd.addGate ++ tail) := by
  have hAux : ∀ (pre suf : List DAGGate), (∀ i g, i < suf.length → suf[i]? = some g → match g with | .lift a => a < pre.length + i | .cat a b => a < pre.length + i ∧ b < pre.length + i | _ => True) → OpProgWF (pre.length + suf.length) tail →
      OpProgWF pre.length (suf.map OpCmd.addGate ++ tail) := by
    intro pre suf; induction suf generalizing pre with
    | nil => intro _ ht; simpa using ht
    | cons g r ih =>
      intro hwf ht; dsimp only [List.map, List.cons_append, OpProgWF]; refine ⟨by have h0 := hwf 0 g (by simp) rfl; cases g <;> simpa using h0, ?_⟩
      have hpre : pre.length + 1 = (pre ++ [g]).length := (by simp); rw [hpre]; refine ih (pre ++ [g]) (fun i g' hi hg' => ?_) (by simp at ht ⊢; rwa [show pre.length + 1 + r.length = pre.length + (r.length + 1) by omega])
      have h1 := hwf (i + 1) g' (by simp; omega) hg'; simp only [List.length_append, List.length_cons, List.length_nil]
      cases g' <;> simp only [Nat.add_assoc, Nat.add_comm 1 i] at h1 ⊢ <;> exact h1
  have h0 := hAux [] gs (fun i g _ hg => by simpa using hdag i g hg) (by simpa using htail); simpa using h0
def addIterDoublings (stepG : Nat) : Nat → List DAGGate
  | 0 => [] | j + 1 => addIterDoublings stepG j ++ [.cat (stepG + j) (stepG + j)]
theorem addIterDoublings_length (stepG k : Nat) : (addIterDoublings stepG k).length = k := by induction k with | zero => rfl | succ j ih => simp [addIterDoublings, ih]
theorem addIterDoublings_getElem? (stepG k j : Nat) (hj : j < k) : (addIterDoublings stepG k)[j]? = some (.cat (stepG + j) (stepG + j)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    unfold addIterDoublings
    by_cases h : j < m
    · rw [List.getElem?_append_left (by rw [addIterDoublings_length]; exact h)]; exact ih h
    · have hjeq : j = m := by omega
      subst hjeq; rw [List.getElem?_append_right (by rw [addIterDoublings_length]; exact Nat.le_refl _), addIterDoublings_length, Nat.sub_self]; rfl
theorem addIterDoublings_meta (stepG k : Nat) (mkTag : Nat → GateStructTag) (hComb : ∀ a b, combineCatTags (mkTag a) (mkTag b) = mkTag (a + b)) (hFix : ∀ m, tagFixesGeOne (mkTag m) = false)
    (ms : List GateH6Meta) (hlen : ms.length = stepG + 1) (hBase : ms[stepG]? = some ⟨mkTag 1, false⟩) :
    (computeMetas ms (addIterDoublings stepG k))[stepG + k]? = some ⟨mkTag (2 ^ k), false⟩ := by
  induction k with
  | zero => simpa [addIterDoublings, computeMetas] using hBase
  | succ j ih =>
    unfold addIterDoublings; rw [computeMetas_append]; let msJ := computeMetas ms (addIterDoublings stepG j); have hlenJ : msJ.length = stepG + j + 1 := (by dsimp only [msJ]; rw [computeMetas_length, hlen, addIterDoublings_length]; omega)
    have hEq : computeMetas msJ [.cat (stepG + j) (stepG + j)] = msJ ++ [computeGateMeta msJ (.cat (stepG + j) (stepG + j))] := rfl; rw [hEq, List.getElem?_append_right (by omega), show stepG + (j + 1) - msJ.length = 0 by omega]
    change some (computeGateMeta msJ (.cat (stepG + j) (stepG + j))) = _; congr 1; unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [msJ] at ih ⊢; rw [ih]; dsimp only
    rw [hComb, hFix, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]; rfl
theorem emptyGateCache_uncached (x : Dyad) : GateCacheUncachedAt emptyGateCache x := gateCacheUncachedAt_empty x
theorem evalH6FSLPAux_calls_le_pow2 (g : Nat) : ∀ (st : H6FusedState) (x : Dyad), (evalH6FSLPAux st g x).2.totalCalls + 1 ≤ st.totalCalls + 2 ^ (g + 1) := by
  refine nat_strong_ind (P := fun g => ∀ (st : H6FusedState) (x : Dyad), (evalH6FSLPAux st g x).2.totalCalls + 1 ≤ st.totalCalls + 2 ^ (g + 1)) ?_ g
  intro g ih st x; rw [evalH6FSLPAux_unfold]; dsimp only
  have hp : 2 ≤ 2 ^ (g + 1) := by rw [Nat.pow_succ]; have := pow2_pos g; omega
  cases hhit : (lookupGateCache ((st.caches[g]? : Option OnlineGateCache).getD emptyGateCache) x).1 with
  | some _ => dsimp only; omega
  | none =>
    dsimp only
    cases hdg : (st.dag[g]? : Option DAGGate) with
    | none => dsimp only; omega
    | some gd => cases gd with
      | id => dsimp only; omega
      | genx | genX => dsimp only; split <;> (dsimp only; omega)
      | lift a =>
        dsimp only; by_cases hag : a < g
        · rw [if_pos hag]; by_cases h1 : Dyad.leb x Dyad.one = true
          · rw [if_pos h1]; dsimp only; omega
          · rw [if_neg h1]; dsimp only; have h1' := ih a hag st (Dyad.subOne x); have hle : 2 ^ (a + 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (by omega); rw [Nat.pow_succ 2 g]; have := pow2_pos g; omega
        · rw [if_neg hag]; dsimp only; omega
      | cat a b =>
        dsimp only; by_cases hab : a < g ∧ b < g
        · rw [if_pos hab]; dsimp only
          have h1 := ih a hab.1 st x; have h2 := ih b hab.2 (evalH6FSLPAux st a x).2 (evalH6FSLPAux st a x).1; have hla : 2 ^ (a + 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (by omega); have hlb : 2 ^ (b + 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ 2 g]; omega
        · rw [if_neg hab]; dsimp only; omega
theorem certifyFixesGeOneLoop_bounds (rem : Nat) : ∀ (st : H6FusedState) (g slot : Nat),
    let res := certifyFixesGeOneLoop st g rem slot
    res.2.totalCalls ≤ st.totalCalls + rem * 2 ^ (g + 1) ∧ res.2.totalGeOneProbes ≤ st.totalGeOneProbes + rem ∧ (∀ t, g < t → res.2.caches[t]? = st.caches[t]?) ∧ res.2.dag = st.dag ∧ res.2.metas = st.metas ∧ res.2.tier = st.tier := by
  have hdg : ∀ g' (s : H6FusedState) (x : Dyad), (evalH6FSLPAux s g' x).2.dag = s.dag ∧ (evalH6FSLPAux s g' x).2.metas = s.metas ∧ (evalH6FSLPAux s g' x).2.tier = s.tier ∧ (evalH6FSLPAux s g' x).2.totalGeOneProbes = s.totalGeOneProbes := by
    intro g'; refine nat_strong_ind (P := fun g' => ∀ (s : H6FusedState) (x : Dyad), (evalH6FSLPAux s g' x).2.dag = s.dag ∧ (evalH6FSLPAux s g' x).2.metas = s.metas ∧ (evalH6FSLPAux s g' x).2.tier = s.tier ∧ (evalH6FSLPAux s g' x).2.totalGeOneProbes = s.totalGeOneProbes) ?_ g'
    intro g' ih' s x; rw [evalH6FSLPAux_unfold]; dsimp only
    cases (lookupGateCache ((s.caches[g']? : Option OnlineGateCache).getD emptyGateCache) x).1 with
    | some _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      dsimp only; cases s.dag[g']? with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some gd => cases gd with
        | id => exact ⟨rfl, rfl, rfl, rfl⟩
        | genx | genX => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        | lift a =>
          dsimp only; by_cases hag : a < g'
          · rw [if_pos hag]; by_cases h1 : Dyad.leb x Dyad.one = true
            · rw [if_pos h1]; exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [if_neg h1]; dsimp only; exact ih' a hag s (Dyad.subOne x)
          · rw [if_neg hag]; exact ⟨rfl, rfl, rfl, rfl⟩
        | cat a b =>
          dsimp only; by_cases hab : a < g' ∧ b < g'
          · rw [if_pos hab]; dsimp only; have r1 := ih' a hab.1 s x; have r2 := ih' b hab.2 (evalH6FSLPAux s a x).2 (evalH6FSLPAux s a x).1; exact ⟨r2.1.trans r1.1, r2.2.1.trans r1.2.1, r2.2.2.1.trans r1.2.2.1, r2.2.2.2.trans r1.2.2.2⟩
          · rw [if_neg hab]; exact ⟨rfl, rfl, rfl, rfl⟩
  induction rem with
  | zero => intro st g slot; exact ⟨by simp [certifyFixesGeOneLoop], by simp [certifyFixesGeOneLoop], fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro st g slot; unfold certifyFixesGeOneLoop; dsimp only; have hc := evalH6FSLPAux_calls_le_pow2 g st (probePt slot); have hgt := evalH6FSLPAux_caches_gt_unchanged g st (probePt slot); have hP := hdg g st (probePt slot)
    cases hEv : evalH6FSLPAux st g (probePt slot) with
    | mk y st1 =>
      rw [hEv] at hc hgt hP; dsimp only at hc hgt hP ⊢
      split
      · have hRec := ih { st1 with totalGeOneProbes := st1.totalGeOneProbes + 1 } g (slot + 1); dsimp only at hRec
        refine ⟨by rw [Nat.succ_mul]; omega, by omega, fun t ht => (hRec.2.2.1 t ht).trans (hgt t ht), hRec.2.2.2.1.trans hP.1, hRec.2.2.2.2.1.trans hP.2.1, hRec.2.2.2.2.2.trans hP.2.2.1⟩
      · dsimp only; refine ⟨by rw [Nat.succ_mul]; omega, by omega, hgt, hP.1, hP.2.1, hP.2.2.1⟩

/-! ### Part 7.2: Exact Boundary Fixpoints, Semantic Separations, and 3-Point Non-Collinearity for All 4 Families -/
theorem zeroCombTreeHo_fixes_pow2 (k r : Nat) (hr : r ≤ 2 ^ k) : Dyad.Eqv ((zeroCombTreeHo k).fwd ⟨1, 2 * r + 1⟩) ⟨1, 2 * r + 1⟩ := by
  induction k generalizing r with
  | zero =>
    have hB := unitBump0_dyadBand
    cases r with
    | zero => exact hB.2.1 _ (Dyad.le_refl _) | succ r' => rw [show r' = 0 by omega]; exact hB.1 _ (Dyad.le_refl _)
  | succ j ih =>
    unfold zeroCombTreeHo; have hB := zeroCombTreeHo_dyadBand j
    by_cases hle : r ≤ 2 ^ j
    · have h1 := ih r hle; have hge : Dyad.Le ⟨1, 2 * 2 ^ j + 1⟩ ⟨1, 2 * r + 1⟩ := (by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; exact int_pow2_mono (by omega))
      have hSc : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd ⟨1, 1⟩) ⟨1, 2 * 2 ^ j + 1⟩ := by
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; decide)) ?_
        rw [Nat.add_comm]; exact Dyad.eqv_refl _
      have h2 := (dyadBandSupported_zeroConj (2 * 2 ^ j) hB).2.1 _ ((Dyad.le_congr (Dyad.eqv_symm hSc) (Dyad.eqv_refl _)).mp hge); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)).congr h1) h2
    · have hr' : r - 2 ^ j ≤ 2 ^ j := by rw [Nat.pow_succ] at hr; omega
      have h1 := hB.1 ⟨1, 2 * r + 1⟩ (by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; exact int_pow2_mono (by omega))
      have hIn : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx (2 * 2 ^ j)).fwd ⟨1, 2 * r + 1⟩) ⟨1, 2 * (r - 2 ^ j) + 1⟩ := by
        rw [show 2 * r + 1 = (2 * (r - 2 ^ j) + 1) + 2 * 2 ^ j by omega]; exact iterPow_genx_dyad_lePow (2 * 2 ^ j) (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; have := Dyad.pow2_pos_int (2 * (r - 2 ^ j) + 1); omega)
      have hOut : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd ⟨1, 2 * (r - 2 ^ j) + 1⟩) ⟨1, 2 * r + 1⟩ := by
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (2 * (r - 2 ^ j) + 1); omega)) ?_
        rw [show 2 * (r - 2 ^ j) + 1 + 2 * 2 ^ j = 2 * r + 1 by omega]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)).congr h1) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).congr (Dyad.eqv_trans ((zeroCombTreeHo j).congr hIn) (ih (r - 2 ^ j) hr'))) hOut)
theorem thueCombHo_fixes_pow2 (k r : Nat) (b : Bool) (hr : r ≤ 2 ^ k) : Dyad.Eqv ((thueCombHo k b).fwd ⟨1, 2 * r⟩) ⟨1, 2 * r⟩ := by
  induction k generalizing r b with
  | zero =>
    have hB := thueCombHo_dyadBand 0 b
    cases r with
    | zero => exact hB.2.1 _ (Dyad.le_refl _) | succ r' => rw [show r' = 0 by omega]; exact hB.1 _ (Dyad.le_refl _)
  | succ j ih =>
    unfold thueCombHo; have hB := thueCombHo_dyadBand j b; have hB' := thueCombHo_dyadBand j (!b)
    by_cases hle : r ≤ 2 ^ j
    · have h1 := ih r b hle; have hge : Dyad.Le ⟨1, 2 * 2 ^ j⟩ ⟨1, 2 * r⟩ := (by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; exact int_pow2_mono (by omega))
      have hSc : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd Dyad.one) ⟨1, 2 * 2 ^ j⟩ := by
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; decide)) ?_
        rw [Nat.zero_add]; exact Dyad.eqv_refl _
      have h2 := (dyadBandSupported_zeroConj (2 * 2 ^ j) hB').2.1 _ ((Dyad.le_congr (Dyad.eqv_symm hSc) (Dyad.eqv_refl _)).mp hge); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (thueCombHo j (!b))).congr h1) h2
    · have hr' : r - 2 ^ j ≤ 2 ^ j := by rw [Nat.pow_succ] at hr; omega
      have h1 := hB.1 ⟨1, 2 * r⟩ (by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; exact int_pow2_mono (by omega))
      have hIn : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx (2 * 2 ^ j)).fwd ⟨1, 2 * r⟩) ⟨1, 2 * (r - 2 ^ j)⟩ := by
        rw [show 2 * r = 2 * (r - 2 ^ j) + 2 * 2 ^ j by omega]; exact iterPow_genx_dyad_lePow (2 * 2 ^ j) (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; have := Dyad.pow2_pos_int (2 * (r - 2 ^ j)); omega)
      have hOut : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd ⟨1, 2 * (r - 2 ^ j)⟩) ⟨1, 2 * r⟩ := by
        refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (2 * (r - 2 ^ j)); omega)) ?_
        rw [show 2 * (r - 2 ^ j) + 2 * 2 ^ j = 2 * r by omega]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (thueCombHo j (!b))).congr h1) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).congr (Dyad.eqv_trans ((thueCombHo j (!b)).congr hIn) (ih (r - 2 ^ j) (!b) hr'))) hOut)
theorem openBoxTowerHo_fixes_even (k r : Nat) (hr : r ≤ 2 ^ k) : Dyad.Eqv ((openBoxTowerHo k).fwd (Dyad.ofNat (2 + 2 * r))) (Dyad.ofNat (2 + 2 * r)) := by
  induction k generalizing r with
  | zero =>
    have hMB := openBoxGate_multiBand
    cases r with
    | zero => exact hMB.1 _ ((Dyad.ofNat_lt_iff 0 2).mpr (by omega)) (Dyad.le_refl _) | succ r' => rw [show r' = 0 by omega]; exact DyadHomeo.bandSupported_zero_eq_id hMB.2.1 (Dyad.le_refl _)
  | succ j ih =>
    unfold openBoxTowerHo; have hMB := openBoxTowerHo_multiBand j; have hL := DyadHomeo.theorem_lift_bandSupported_shift_exact (2 * 2 ^ j) (openBoxTowerHo j)
    by_cases hle : r ≤ 2 ^ j
    · have h1 := ih r hle; have h2 := (hL.2.2.2 2 (2 + 2 * 2 ^ j) (by omega) hMB).1 (Dyad.ofNat (2 + 2 * r)) ((Dyad.ofNat_lt_iff 0 (2 + 2 * r)).mpr (by omega)) ((Dyad.ofNat_le_iff (2 + 2 * r) (2 + 2 * 2 ^ j)).mpr (by omega))
      exact Dyad.eqv_trans ((DyadHomeo.iterLift (2 * 2 ^ j) (openBoxTowerHo j)).congr h1) h2
    · have hlt : 2 ^ j < r := Nat.lt_of_not_le hle; have hr' : r - 2 ^ j ≤ 2 ^ j := (by rw [Nat.pow_succ] at hr; omega); have h1 := DyadHomeo.bandSupported_zero_eq_id hMB.2.1 ((Dyad.ofNat_le_iff _ _).mpr (show 2 + 2 * 2 ^ j ≤ 2 + 2 * r by omega))
      have hgtS : Dyad.Lt (Dyad.ofNat (2 * 2 ^ j)) (Dyad.ofNat (2 + 2 * r)) := (Dyad.ofNat_lt_iff _ _).mpr (by omega)
      have hSub : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 + 2 * r)) (Dyad.ofNat (2 * 2 ^ j))) (Dyad.ofNat (2 + 2 * (r - 2 ^ j))) := (by unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega)
      have hAdd : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 + 2 * (r - 2 ^ j))) (Dyad.ofNat (2 * 2 ^ j))) (Dyad.ofNat (2 + 2 * r)) := (by unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega)
      exact Dyad.eqv_trans ((DyadHomeo.iterLift (2 * 2 ^ j) (openBoxTowerHo j)).congr h1)
        (Dyad.eqv_trans (hL.2.1 (Dyad.ofNat (2 + 2 * r)) hgtS) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans ((openBoxTowerHo j).congr hSub) (ih (r - 2 ^ j) hr')) (Dyad.eqv_refl _)) hAdd))
theorem seamCombTreeHo_fixes_pow2 (k r : Nat) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) : Dyad.Eqv ((seamCombTreeHo k).fwd ⟨1, 2 * r - 1⟩) ⟨1, 2 * r - 1⟩ := by
  unfold seamCombTreeHo seamConj slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only
  have hle2 : Dyad.Le ⟨1, 2 * r - 1⟩ Dyad.two := by unfold Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (2 * r - 1); omega
  have hIn : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd ⟨1, 2 * r - 1⟩) ⟨1, 2 * r + 1⟩ := (by refine Dyad.eqv_trans (iterPow_genX_dyad_le2 2 hle2) ?_; rw [show 2 * r - 1 + 2 = 2 * r + 1 by omega]; exact Dyad.eqv_refl _)
  have hOut : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd ⟨1, 2 * r + 1⟩) ⟨1, 2 * r - 1⟩ := by
    rw [show 2 * r + 1 = (2 * r - 1) + 2 by omega]; exact iterPow_genx_dyad_lePow 2 (by unfold Dyad.Le; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; have := Dyad.pow2_pos_int (2 * r - 1); omega)
  exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx 2).congr (Dyad.eqv_trans ((zeroCombTreeHo k).congr hIn) (zeroCombTreeHo_fixes_pow2 k r hr))) hOut
theorem zeroCombTreeHo_eqv_unitBump0_ge_eighth (k : Nat) {x : Dyad} (hx : Dyad.Le ⟨1, 3⟩ x) : Dyad.Eqv ((zeroCombTreeHo k).fwd x) (unitBump0.fwd x) := by
  induction k with
  | zero => exact Dyad.eqv_refl _
  | succ j ih =>
    unfold zeroCombTreeHo; have h1 := ih
    have hge : Dyad.Le ⟨1, 2 * 2 ^ j + 1⟩ (unitBump0.fwd x) := by
      have hle0 : Dyad.Le ⟨1, 2 * 2 ^ j + 1⟩ ⟨1, 3⟩ := (by unfold Dyad.Le; dsimp only; simp only [Int.one_mul]; exact int_pow2_mono (by have := pow2_pos j; omega))
      cases Dyad.le_or_lt x ⟨1, 3⟩ with
      | inl hle => exact Dyad.le_trans hle0 (Dyad.le_trans hx (Dyad.le_of_eqv (Dyad.eqv_symm (unitBump0_dyadBand.1 x hle))))
      | inr hgt => cases Dyad.le_or_lt x ⟨1, 1⟩ with
        | inl hle1 => exact Dyad.le_trans hle0 (Dyad.le_of_lt (unitBump0_dyadBand.2.2 x hgt hle1).1) | inr hgt1 => exact Dyad.le_trans hle0 (Dyad.le_trans hx (Dyad.le_of_eqv (Dyad.eqv_symm (unitBump0_dyadBand.2.1 x (Dyad.le_of_lt hgt1)))))
    have hSc : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd ⟨1, 1⟩) ⟨1, 2 * 2 ^ j + 1⟩ := (by refine Dyad.eqv_trans (iterPow_genX_dyad_le2 (2 * 2 ^ j) (by unfold Dyad.Le Dyad.two; decide)) ?_; rw [Nat.add_comm]; exact Dyad.eqv_refl _)
    have h2 := (dyadBandSupported_zeroConj (2 * 2 ^ j) (zeroCombTreeHo_dyadBand j)).2.1 _ ((Dyad.le_congr (Dyad.eqv_symm hSc) (Dyad.eqv_refl _)).mp hge); exact Dyad.eqv_trans ((zeroConj (2 * 2 ^ j) (zeroCombTreeHo j)).congr h1) h2
theorem openBoxTowerHo_not_fixesGeOne (k : Nat) : ¬ DyadHomeo.FixesGeOne (openBoxTowerHo k) := by
  intro hf; have h1 := openBoxTowerHo_on_boxGerm k 0 1 (pow2_pos k) (Nat.le_refl 1); have h2 := DyadHomeo.bandSupported_zero_eq_id hf (show Dyad.Le Dyad.one (h6DyadToDyad (.boxGerm 0 1)) by unfold h6DyadToDyad Dyad.Le Dyad.one; decide)
  have hEq := Dyad.eqv_trans (Dyad.eqv_symm h1) h2; exact absurd hEq (by unfold h6DyadToDyad Dyad.Eqv; decide)
theorem seamCombTreeHo_straddles_seam (k : Nat) : ¬ DyadHomeo.FixesGeOne (seamCombTreeHo k) ∧ ∀ R, ¬ DyadHomeo.MultiBandSupported 1 R (seamCombTreeHo k) := by
  have hEq78 : Dyad.Eqv ((seamCombTreeHo k).fwd ⟨7, 3⟩) ⟨5, 2⟩ := by
    have hX : Dyad.Le ⟨1, 3⟩ ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd ⟨7, 3⟩) := (by unfold DyadHomeo.iterPow DyadHomeo.comp DyadHomeo.genX Dyad.Le; decide); have hMid := zeroCombTreeHo_eqv_unitBump0_ge_eighth k hX
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx 2).congr hMid) seamBump2_crosses_slot0_slot1_seam.1
  have hEq32 : Dyad.Eqv ((seamCombTreeHo k).fwd ⟨3, 1⟩) ⟨7, 2⟩ := by
    have hX : Dyad.Le ⟨1, 3⟩ ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd ⟨3, 1⟩) := (by unfold DyadHomeo.iterPow DyadHomeo.comp DyadHomeo.genX Dyad.Le; decide); have hMid := zeroCombTreeHo_eqv_unitBump0_ge_eighth k hX
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx 2).congr hMid) seamBump2_crosses_slot0_slot1_seam.2.1
  refine ⟨fun hf => ?_, fun R hMB => ?_⟩
  · have hFix := DyadHomeo.bandSupported_zero_eq_id hf (show Dyad.Le Dyad.one ⟨3, 1⟩ by unfold Dyad.Le Dyad.one; decide); exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hEq32) hFix) (by unfold Dyad.Eqv; decide)
  · have hFix := hMB.1 ⟨7, 3⟩ (by unfold Dyad.Lt Dyad.zero; decide) (by unfold Dyad.Le Dyad.ofNat; decide); exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hEq78) hFix) (by unfold Dyad.Eqv; decide)
theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by have h1 : (2 : Int) ^ (a + 1) ≤ (2 : Int) ^ b := int_pow2_mono (by omega); rw [Int.pow_succ] at h1; have := Dyad.pow2_pos_int a; omega
theorem int_sub_one_sq (a b : Int) : (a * b - (a - 1) * b) * (a * b) = b * (a * b) := by rw [Int.sub_mul a 1 b, Int.one_mul]; congr 1; omega
theorem int_slope_factor_L (a b c : Int) : ((a - 1) * b - c) * (8 * c * (4 * b)) = 32 * ((a * b - b - c) * (c * b)) := by
  have h1 : (a - 1) * b = a * b - b := (by rw [Int.sub_mul, Int.one_mul]); have h2 : 8 * c * (4 * b) = 32 * (c * b) := (by rw [Int.mul_assoc 8 c, ← Int.mul_assoc c 4 b, Int.mul_comm c 4, Int.mul_assoc 4 c b, ← Int.mul_assoc 8 4, show (8 * 4 : Int) = 32 by decide])
  rw [h1, h2]; ac_rfl
theorem int_slope_factor_R (a b c : Int) : ((2 * a - 1) * (4 * b) - 8 * c) * (8 * (c * b)) = 32 * ((2 * (a * b) - b - 2 * c) * (c * b)) := by
  have h1 : (2 * a - 1) * (4 * b) - 8 * c = 4 * (2 * (a * b) - b - 2 * c) := by
    rw [Int.sub_mul, Int.one_mul]; have h2 : 2 * a * (4 * b) = 8 * (a * b) := (by rw [Int.mul_assoc 2 a, ← Int.mul_assoc a 4 b, Int.mul_comm a 4, Int.mul_assoc 4 a b, ← Int.mul_assoc 2 4, show (2 * 4 : Int) = 8 by decide]); omega
  rw [h1]
  have h3 : ∀ u v : Int, 4 * u * (8 * v) = 32 * (u * v) := fun u v => by
    rw [Int.mul_assoc 4 u, ← Int.mul_assoc u 8 v, Int.mul_comm u 8, Int.mul_assoc 8 u v, ← Int.mul_assoc 4 8, show (4 * 8 : Int) = 32 by decide]
  exact h3 _ _
theorem casc_no_shared_piece (k i j : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k) (hij : i < j) :
    let hStep := DyadHomeo.comp (zeroCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)
    ∀ pc : MergedBitPiece, pc.Sound hStep → ¬ (pc.InDom (h6DyadToDyad (.zeroGerm i (i + 1))) ∧ pc.InDom (h6DyadToDyad (.zeroGerm j (j + 1)))) := by
  intro hStep pc hS ⟨hiD, hjD⟩; let a := h6DyadToDyad (.zeroGerm j (j + 1)); let mid : Dyad := ⟨1, 2 * j + 1⟩; let b := h6DyadToDyad (.zeroGerm i (i + 1))
  have ham : Dyad.Lt a mid := by
    unfold a mid h6DyadToDyad Dyad.Lt; dsimp only; simp only [Int.one_mul]; rw [show 2 * j + (j + 1) + 2 = (j + 2) + (2 * j + 1) by omega, show j + 1 + 1 = j + 2 by omega, Int.pow_add (2 : Int) (j + 2) (2 * j + 1), Int.sub_mul, Int.one_mul]
    have := Dyad.pow2_pos_int (2 * j + 1); omega
  have hmb : Dyad.Le mid b := by
    unfold mid b h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; rw [show 2 * i + (i + 1) + 2 = (i + 2) + (2 * i + 1) by omega, show i + 1 + 1 = i + 2 by omega, Int.pow_add (2 : Int) (i + 2) (2 * i + 1), Int.sub_mul, Int.one_mul]
    have h1 : (2 : Int) ^ ((i + 2) + (2 * i + 3)) ≤ (2 : Int) ^ ((i + 2) + (2 * j + 1)) := int_pow2_mono (by omega)
    have h4p : (2 : Int) ^ (2 * i + 3) = 4 * (2 : Int) ^ (2 * i + 1) := (by rw [show 2 * i + 3 = (2 * i + 1) + 2 by omega, Int.pow_add, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl)
    rw [Int.pow_add (2 : Int) (i + 2) (2 * i + 3), Int.pow_add (2 : Int) (i + 2) (2 * j + 1), h4p] at h1
    have h1' : 4 * ((2 : Int) ^ (i + 2) * (2 : Int) ^ (2 * i + 1)) ≤ (2 : Int) ^ (i + 2) * (2 : Int) ^ (2 * j + 1) := by have : (2 : Int) ^ (i + 2) * (4 * (2 : Int) ^ (2 * i + 1)) = 4 * ((2 : Int) ^ (i + 2) * (2 : Int) ^ (2 * i + 1)) := (by ac_rfl); omega
    have h3 : (4 : Int) ≤ (2 : Int) ^ (i + 2) := by have h2 := int_pow2_mono (show 2 ≤ i + 2 by omega); have h22 : (2 : Int) ^ 2 = 4 := (by decide); omega
    have h4 : 4 * (2 : Int) ^ (2 * j + 1) ≤ (2 : Int) ^ (i + 2) * (2 : Int) ^ (2 * j + 1) := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt (Dyad.pow2_pos_int _))
    have hposP : 0 ≤ (2 : Int) ^ (i + 2) * (2 : Int) ^ (2 * i + 1) := Int.le_of_lt (Int.mul_pos (Dyad.pow2_pos_int _) (Dyad.pow2_pos_int _)); have hp3 := Dyad.pow2_pos_int (2 * j + 1); omega
  have hFa := (four_family_iter_step_exact k 1 j (j + 1) (by omega) (by omega)).1; have hFb := (four_family_iter_step_exact k 1 i (i + 1) (by omega) (by omega)).1
  have hFmid : Dyad.Eqv (hStep.fwd mid) ⟨1, 2 * j + 3⟩ := by
    have h1 := zeroCombTreeHo_fixes_pow2 k j (by omega)
    have hle2 : Dyad.Le mid Dyad.two := by unfold mid Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (2 * j + 1); omega
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr h1) (Dyad.eqv_trans (iterPow_genX_dyad_le2 2 hle2) (by rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega]; exact Dyad.eqv_refl _))
  have hSubMidA : Dyad.Eqv (Dyad.sub mid a) ⟨1, 3 * j + 3⟩ := by
    unfold mid a h6DyadToDyad Dyad.Eqv Dyad.sub; dsimp only; simp only [Int.one_mul]
    rw [show 2 * j + (j + 1) + 2 = 3 * j + 3 by omega, show j + 1 + 1 = j + 2 by omega, Int.pow_add (2 : Int) (2 * j + 1) (3 * j + 3), show (3 * j + 3 : Nat) = (j + 2) + (2 * j + 1) by omega, Int.pow_add (2 : Int) (j + 2) (2 * j + 1)]
    exact int_sub_one_sq ((2 : Int) ^ (j + 2)) ((2 : Int) ^ (2 * j + 1))
  have hSubFMidA : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) ⟨1, 3 * j + 6⟩ := by
    refine Dyad.eqv_trans (Dyad.sub_congr hFmid hFa) ?_
    unfold h6DyadToDyad Dyad.Eqv Dyad.sub; dsimp only; simp only [Int.one_mul]
    rw [show 2 * (j + 1) + (j + 1 + 1) + 2 = 3 * j + 6 by omega, show j + 1 + 1 + 1 = j + 3 by omega, Int.pow_add (2 : Int) (2 * j + 3) (3 * j + 6), show (3 * j + 6 : Nat) = (j + 3) + (2 * j + 3) by omega, Int.pow_add (2 : Int) (j + 3) (2 * j + 3)]
    exact int_sub_one_sq ((2 : Int) ^ (j + 3)) ((2 : Int) ^ (2 * j + 3))
  have hSlope1 : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) (Dyad.scale2 (Dyad.sub mid a) (-3)) := by
    refine Dyad.eqv_trans hSubFMidA (Dyad.eqv_trans ?_ (Dyad.eqv_symm (Dyad.scale2_congr (-3) hSubMidA)))
    have hn3 : (-3 : Int) = Int.negSucc 2 := rfl; rw [hn3]; exact Dyad.eqv_refl _
  have hSlope2 : Dyad.Lt (Dyad.scale2 (Dyad.sub b mid) (-3)) (Dyad.sub (hStep.fwd b) (hStep.fwd mid)) := by
    refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_congr hFb hFmid))).mp ?_
    have hn3 : (-3 : Int) = Int.negSucc 2 := rfl; rw [hn3]; unfold b mid h6DyadToDyad Dyad.Lt Dyad.scale2 Dyad.sub; dsimp only; simp only [Int.one_mul]
    rw [show 2 * i + (i + 1) + 2 = 3 * i + 3 by omega, show 2 * (i + 1) + (i + 1 + 1) + 2 = 3 * i + 6 by omega, show i + 1 + 1 = i + 2 by omega, Int.pow_add (2 : Int) (3 * i + 6) (2 * j + 3)]
    have hP1 : (2 : Int) ^ (3 * i + 6) = 8 * (2 : Int) ^ (3 * i + 3) := (by rw [show 3 * i + 6 = (3 * i + 3) + 3 by omega, Int.pow_add, show (2 : Int) ^ 3 = 8 by decide]; ac_rfl)
    have hP2 : (2 : Int) ^ (2 * j + 3) = 4 * (2 : Int) ^ (2 * j + 1) := (by rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, Int.pow_add, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl)
    have hP3 : (2 : Int) ^ (i + 2 + 1) = 2 * (2 : Int) ^ (i + 2) := (by rw [Int.pow_succ]; omega)
    have hP4 : (2 : Int) ^ (3 * i + 3 + (2 * j + 1) + (2 + 1)) = 8 * ((2 : Int) ^ (3 * i + 3) * (2 : Int) ^ (2 * j + 1)) := (by rw [Int.pow_add, Int.pow_add, show (2 : Int) ^ (2 + 1) = 8 by decide]; ac_rfl); rw [hP1, hP2, hP3, hP4]
    have hposA := Dyad.pow2_pos_int (3 * i + 3); have hposB := Dyad.pow2_pos_int (2 * j + 1); have hltIJ : (2 : Int) ^ (3 * i + 3) < (2 : Int) ^ (i + 2) * (2 : Int) ^ (2 * j + 1) := (by rw [← Int.pow_add]; exact int_pow2_lt (by omega))
    rw [int_slope_factor_L ((2 : Int) ^ (i + 2)) ((2 : Int) ^ (2 * j + 1)) ((2 : Int) ^ (3 * i + 3)), int_slope_factor_R ((2 : Int) ^ (i + 2)) ((2 : Int) ^ (2 * j + 1)) ((2 : Int) ^ (3 * i + 3))]
    exact Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_right (by omega) (Int.mul_pos hposA hposB)) (by decide)
  exact mergedBitPiece_no_shared_piece ham hmb hSlope1 hSlope2 pc hS ⟨hjD, hiD⟩
theorem thue_no_shared_piece (k i j : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k) (hij : i < j) :
    let hStep := DyadHomeo.comp (thueCombHo k false) (DyadHomeo.iterPow DyadHomeo.genX 2); let di := 1 + i + thuePrefixOnes i; let dj := 1 + j + thuePrefixOnes j
    ∀ pc : MergedBitPiece, pc.Sound hStep → ¬ (pc.InDom (h6DyadToDyad (.thueGerm i di)) ∧ pc.InDom (h6DyadToDyad (.thueGerm j dj))) := by
  intro hStep di dj pc hS ⟨hiD, hjD⟩; let a := h6DyadToDyad (.thueGerm j dj); let mid : Dyad := ⟨1, 2 * j⟩; let b := h6DyadToDyad (.thueGerm i di)
  let cj : Nat := if thueBit j then 2 else 1
  let ci : Nat := if thueBit i then 2 else 1
  have ham : Dyad.Lt a mid := by unfold a mid h6DyadToDyad Dyad.Lt; dsimp only; simp only [Int.one_mul]; rw [show 2 * j + dj + 2 = (dj + 2) + 2 * j by omega, Int.pow_add (2 : Int) (dj + 2) (2 * j), Int.sub_mul, Int.one_mul]; have := Dyad.pow2_pos_int (2 * j); omega
  have hmb : Dyad.Le mid b := by
    unfold mid b h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; rw [show 2 * i + di + 2 = (di + 2) + 2 * i by omega, Int.pow_add (2 : Int) (di + 2) (2 * i), Int.sub_mul, Int.one_mul]
    have h1 : (2 : Int) ^ ((di + 2) + (2 * i + 2)) ≤ (2 : Int) ^ ((di + 2) + 2 * j) := int_pow2_mono (by omega); have h4p : (2 : Int) ^ (2 * i + 2) = 4 * (2 : Int) ^ (2 * i) := (by rw [Int.pow_add, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl)
    rw [Int.pow_add (2 : Int) (di + 2) (2 * i + 2), Int.pow_add (2 : Int) (di + 2) (2 * j), h4p] at h1
    have h1' : 4 * ((2 : Int) ^ (di + 2) * (2 : Int) ^ (2 * i)) ≤ (2 : Int) ^ (di + 2) * (2 : Int) ^ (2 * j) := by have : (2 : Int) ^ (di + 2) * (4 * (2 : Int) ^ (2 * i)) = 4 * ((2 : Int) ^ (di + 2) * (2 : Int) ^ (2 * i)) := (by ac_rfl); omega
    have h3 : (4 : Int) ≤ (2 : Int) ^ (di + 2) := by have h2 := int_pow2_mono (show 2 ≤ di + 2 by omega); have h22 : (2 : Int) ^ 2 = 4 := (by decide); omega
    have h4 : 4 * (2 : Int) ^ (2 * j) ≤ (2 : Int) ^ (di + 2) * (2 : Int) ^ (2 * j) := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt (Dyad.pow2_pos_int _))
    have hposP : 0 ≤ (2 : Int) ^ (di + 2) * (2 : Int) ^ (2 * i) := Int.le_of_lt (Int.mul_pos (Dyad.pow2_pos_int _) (Dyad.pow2_pos_int _)); have hp3 := Dyad.pow2_pos_int (2 * j); omega
  have hFa := (four_family_iter_step_exact k 1 j dj (by omega) (by dsimp only [dj]; omega)).2.1; have hFb := (four_family_iter_step_exact k 1 i di (by omega) (by dsimp only [di]; omega)).2.1
  have hTrJ : thueRangeOnes j 1 = if thueBit j then 1 else 0 := by have := thueRangeOnes_succ j 0; unfold thueRangeOnes at this ⊢; simp at this ⊢; omega
  have hTrI : thueRangeOnes i 1 = if thueBit i then 1 else 0 := by have := thueRangeOnes_succ i 0; unfold thueRangeOnes at this ⊢; simp at this ⊢; omega
  rw [hTrJ] at hFa; rw [hTrI] at hFb
  have hFmid : Dyad.Eqv (hStep.fwd mid) ⟨1, 2 * j + 2⟩ := by
    have h1 := thueCombHo_fixes_pow2 k j false (by omega)
    have hle2 : Dyad.Le mid Dyad.two := by unfold mid Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (2 * j); omega
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr h1) (iterPow_genX_dyad_le2 2 hle2)
  have hSubMidA : Dyad.Eqv (Dyad.sub mid a) ⟨1, 2 * j + dj + 2⟩ := by
    unfold mid a h6DyadToDyad Dyad.Eqv Dyad.sub; dsimp only; simp only [Int.one_mul]; rw [Int.pow_add (2 : Int) (2 * j) (2 * j + dj + 2), show 2 * j + dj + 2 = (dj + 2) + 2 * j by omega, Int.pow_add (2 : Int) (dj + 2) (2 * j)]
    exact int_sub_one_sq ((2 : Int) ^ (dj + 2)) ((2 : Int) ^ (2 * j))
  have hSubFMidA : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) ⟨1, 2 * j + dj + 4 + cj⟩ := by
    refine Dyad.eqv_trans (Dyad.sub_congr hFmid hFa) ?_
    unfold h6DyadToDyad Dyad.Eqv Dyad.sub; dsimp only; simp only [Int.one_mul]
    have hdj : dj + 1 + (if thueBit j then 1 else 0) = dj + cj := by dsimp only [cj]; cases thueBit j <;> simp <;> omega
    rw [hdj, show 2 * (j + 1) + (dj + cj) + 2 = 2 * j + dj + 4 + cj by omega, Int.pow_add (2 : Int) (2 * j + 2) (2 * j + dj + 4 + cj), show 2 * j + dj + 4 + cj = (dj + cj + 2) + (2 * j + 2) by omega, Int.pow_add (2 : Int) (dj + cj + 2) (2 * j + 2)]
    exact int_sub_one_sq ((2 : Int) ^ (dj + cj + 2)) ((2 : Int) ^ (2 * j + 2))
  let s0 : Int := -((2 + cj : Nat) : Int)
  have hSlope1 : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) (Dyad.scale2 (Dyad.sub mid a) s0) := by
    refine Dyad.eqv_trans hSubFMidA (Dyad.eqv_trans ?_ (Dyad.eqv_symm (Dyad.scale2_congr s0 hSubMidA)))
    have hneg : s0 = Int.negSucc (cj + 1) := (by dsimp only [s0]; omega); rw [hneg]; unfold Dyad.Eqv Dyad.scale2; dsimp only; rw [show 2 * j + dj + 2 + (cj + 1) + 1 = 2 * j + dj + 4 + cj by omega]
  have hSlope2 : Dyad.Lt (Dyad.scale2 (Dyad.sub b mid) s0) (Dyad.sub (hStep.fwd b) (hStep.fwd mid)) := by
    refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_congr hFb hFmid))).mp ?_
    have hneg : s0 = Int.negSucc (cj + 1) := (by dsimp only [s0]; omega); rw [hneg]; unfold b mid h6DyadToDyad Dyad.Lt Dyad.scale2 Dyad.sub; dsimp only; simp only [Int.one_mul]
    have hdi : di + 1 + (if thueBit i then 1 else 0) = di + ci := by dsimp only [ci]; cases thueBit i <;> simp <;> omega
    rw [hdi, Int.pow_add (2 : Int) (2 * (i + 1) + (di + ci) + 2) (2 * j + 2)]; have hE1 : 2 * (i + 1) + (di + ci) + 2 = (2 * i + di + 2) + (2 + ci) := (by omega); have hE3 : (2 * i + di + 2) + 2 * j + (cj + 1) + 1 = ((2 * i + di + 2) + 2 * j) + (2 + cj) := (by omega)
    have hE4 : di + ci + 2 = (di + 2) + ci := (by omega)
    rw [hE1, hE3, hE4, Int.pow_add (2 : Int) (2 * i + di + 2) (2 + ci), Int.pow_add (2 : Int) (2 * j) 2, Int.pow_add (2 : Int) ((2 * i + di + 2) + 2 * j) (2 + cj), Int.pow_add (2 : Int) (2 * i + di + 2) (2 * j), Int.pow_add (2 : Int) (di + 2) ci]
    let A := (2 : Int) ^ (di + 2); let B := (2 : Int) ^ (2 * j); let C := (2 : Int) ^ (2 * i + di + 2)
    have hA : 8 ≤ A := by dsimp only [A, di]; have h2 := int_pow2_mono (show 3 ≤ 1 + i + thuePrefixOnes i + 2 by omega); have h23 : (2 : Int) ^ 3 = 8 := (by decide); omega
    have hB : 1 ≤ B := Dyad.pow2_pos_int _; have hC : 1 ≤ C := Dyad.pow2_pos_int _
    have hAB_ge_4C : 4 * C ≤ A * B := by dsimp only [A, B, C]; rw [← Int.pow_add]; have h1 : (2 : Int) ^ (2 * i + di + 2 + 2) ≤ (2 : Int) ^ (di + 2 + 2 * j) := int_pow2_mono (by omega); rw [Int.pow_add, show (2 : Int) ^ 2 = 4 by decide] at h1; omega
    have hAB_ge_8B : 8 * B ≤ A * B := Int.mul_le_mul_of_nonneg_right hA (by omega)
    have hCi : ci = 1 ∨ ci = 2 := by dsimp only [ci]; cases thueBit i <;> simp
    have hCj : cj = 1 ∨ cj = 2 := by dsimp only [cj]; cases thueBit j <;> simp
    have hStepIneq : ∀ (ei ej : Nat), (ei = 1 ∨ ei = 2) → (ej = 1 ∨ ej = 2) → ((A - 1) * B - C) * (C * (2 : Int) ^ (2 + ei) * (B * (2 : Int) ^ 2)) < ((A * (2 : Int) ^ ei - 1) * (B * (2 : Int) ^ 2) - C * (2 : Int) ^ (2 + ei)) * (C * B * (2 : Int) ^ (2 + ej)) := by
      intro ei ej hei hej
      have h1 : ((A - 1) * B - C) * (C * (2 : Int) ^ (2 + ei) * (B * (2 : Int) ^ 2)) = ((A * B - B - C) * ((2 : Int) ^ (2 + ei) * 4)) * (C * B) := by
        have hsub : (A - 1) * B = A * B - B := (by rw [Int.sub_mul, Int.one_mul]); rw [hsub, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl
      have h2 : ((A * (2 : Int) ^ ei - 1) * (B * (2 : Int) ^ 2) - C * (2 : Int) ^ (2 + ei)) * (C * B * (2 : Int) ^ (2 + ej)) = ((A * B * ((2 : Int) ^ ei * 4) - 4 * B - C * (2 : Int) ^ (2 + ei)) * (2 : Int) ^ (2 + ej)) * (C * B) := by
        have hsub : (A * (2 : Int) ^ ei - 1) * (B * (2 : Int) ^ 2) = A * B * ((2 : Int) ^ ei * 4) - 4 * B := by
          rw [Int.sub_mul, Int.one_mul, show (2 : Int) ^ 2 = 4 by decide]; have hA1 : A * (2 : Int) ^ ei * (B * 4) = A * B * ((2 : Int) ^ ei * 4) := (by ac_rfl); have hB1 : B * 4 = 4 * B := (by ac_rfl); rw [hA1, hB1]
        rw [hsub]; ac_rfl
      rw [h1, h2]; refine Int.mul_lt_mul_of_pos_right ?_ (Int.mul_pos hC hB)
      rcases hei with rfl | rfl <;> rcases hej with rfl | rfl <;>
        (simp only [show (2 : Int) ^ 1 = 2 by decide, show (2 : Int) ^ 2 = 4 by decide, show (2 : Int) ^ 3 = 8 by decide, show (2 : Int) ^ 4 = 16 by decide]; omega)
    exact hStepIneq ci cj hCi hCj
  exact mergedBitPiece_no_shared_piece ham hmb hSlope1 hSlope2 pc hS ⟨hjD, hiD⟩
theorem box_no_shared_piece (k i j : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k) (hij : i < j) :
    let hStep := DyadHomeo.comp (openBoxTowerHo k) (DyadHomeo.iterPow DyadHomeo.genx 2)
    ∀ pc : MergedBitPiece, pc.Sound hStep → ¬ (pc.InDom (h6DyadToDyad (.boxGerm i (i + 1))) ∧ pc.InDom (h6DyadToDyad (.boxGerm j (j + 1)))) := by
  intro hStep pc hS ⟨hiD, hjD⟩; let a := h6DyadToDyad (.boxGerm i (i + 1)); let mid := Dyad.ofNat (4 + 2 * i); let b := h6DyadToDyad (.boxGerm j (j + 1))
  have ham : Dyad.Lt a mid := (by unfold a mid h6DyadToDyad Dyad.Lt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega)
  have hmb : Dyad.Le mid b := by
    unfold mid b h6DyadToDyad Dyad.Le Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have hp := Dyad.pow2_pos_int (j + 1)
    have hmul := Int.mul_le_mul_of_nonneg_right (show ((4 + 2 * i + 2 : Nat) : Int) ≤ ((4 + 2 * j : Nat) : Int) by omega) (Int.le_of_lt hp); rw [show ((4 + 2 * i + 2 : Nat) : Int) = ((4 + 2 * i : Nat) : Int) + 2 by omega, Int.add_mul] at hmul; omega
  have hFa := (four_family_iter_step_exact k 1 i (i + 1) (by omega) (by omega)).2.2.1; have hFb := (four_family_iter_step_exact k 1 j (j + 1) (by omega) (by omega)).2.2.1
  have hFmid : Dyad.Eqv (hStep.fwd mid) (Dyad.ofNat (6 + 2 * i)) := by
    have h1 := openBoxTowerHo_fixes_even k (i + 1) (by omega); rw [show 2 + 2 * (i + 1) = 4 + 2 * i by omega] at h1; have h2 := DyadHomeo.iterPow_genx_gt_one 2 mid ((Dyad.ofNat_lt_iff 1 _).mpr (by omega))
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx 2).congr h1) (Dyad.eqv_trans h2 (by unfold mid Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega))
  have hSubMidA : Dyad.Eqv (Dyad.sub mid a) ⟨1, i + 1⟩ := (by unfold mid a h6DyadToDyad Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.one_mul]; omega)
  have hSubFMidA : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) ⟨1, i + 2⟩ := by
    refine Dyad.eqv_trans (Dyad.sub_congr hFmid hFa) ?_
    unfold h6DyadToDyad Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.one_mul]; rw [show 4 + 2 * (i + 1) = 6 + 2 * i by omega, show (i + 1 + 1 : Nat) = i + 2 by omega]; omega
  have hSlope1 : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) (Dyad.scale2 (Dyad.sub mid a) (-1)) := by
    refine Dyad.eqv_trans hSubFMidA (Dyad.eqv_trans ?_ (Dyad.eqv_symm (Dyad.scale2_congr (-1) hSubMidA)))
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; exact Dyad.eqv_refl _
  have hSlope2 : Dyad.Lt (Dyad.scale2 (Dyad.sub b mid) (-1)) (Dyad.sub (hStep.fwd b) (hStep.fwd mid)) := by
    refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_congr hFb hFmid))).mp ?_
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]; unfold b mid h6DyadToDyad Dyad.Lt Dyad.scale2 Dyad.sub Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; rw [show 4 + 2 * (j + 1) = 6 + 2 * j by omega]
    have hP1 : ((4 + 2 * j : Nat) : Int) * (2 : Int) ^ (j + 1) - 1 - ((4 + 2 * i : Nat) : Int) * (2 : Int) ^ (j + 1) = ((2 * (j - i) : Nat) : Int) * (2 : Int) ^ (j + 1) - 1 := by
      have : ((4 + 2 * j : Nat) : Int) = ((4 + 2 * i : Nat) : Int) + ((2 * (j - i) : Nat) : Int) := (by omega); rw [this, Int.add_mul]; omega
    have hP2 : ((6 + 2 * j : Nat) : Int) * (2 : Int) ^ (j + 2) - 1 - ((6 + 2 * i : Nat) : Int) * (2 : Int) ^ (j + 2) = ((2 * (j - i) : Nat) : Int) * (2 : Int) ^ (j + 2) - 1 := by
      have : ((6 + 2 * j : Nat) : Int) = ((6 + 2 * i : Nat) : Int) + ((2 * (j - i) : Nat) : Int) := (by omega); rw [this, Int.add_mul]; omega
    rw [hP1, hP2, show j + 1 + 1 = j + 2 by omega]; have hp := Dyad.pow2_pos_int (j + 2); have hlt : ((2 * (j - i) : Nat) : Int) * (2 : Int) ^ (j + 1) < ((2 * (j - i) : Nat) : Int) * (2 : Int) ^ (j + 2) := Int.mul_lt_mul_of_pos_left (int_pow2_lt (by omega)) (by omega)
    exact Int.mul_lt_mul_of_pos_right (by omega) hp
  exact mergedBitPiece_no_shared_piece ham hmb hSlope1 hSlope2 pc hS ⟨hiD, hjD⟩
theorem seam_no_shared_piece (k i j : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k) (hij : i < j) :
    let hStep := DyadHomeo.comp (seamCombTreeHo k) (DyadHomeo.iterPow DyadHomeo.genX 2)
    ∀ pc : MergedBitPiece, pc.Sound hStep → ¬ (pc.InDom (h6DyadToDyad (.seamGerm i (i + 1))) ∧ pc.InDom (h6DyadToDyad (.seamGerm j (j + 1)))) := by
  intro hStep pc hS ⟨hiD, hjD⟩; have hj1 : 1 ≤ j := (by omega); let a := h6DyadToDyad (.seamGerm j (j + 1)); let mid : Dyad := ⟨1, 2 * j - 1⟩; let b := h6DyadToDyad (.seamGerm i (i + 1))
  have haEq : a = ⟨(2 : Int) ^ (j + 2) - 1, 3 * j + 1⟩ := by cases j with | zero => omega | succ j' => unfold a h6DyadToDyad; dsimp only; congr 1; omega
  have ham : Dyad.Lt a mid := by rw [haEq]; unfold mid Dyad.Lt; dsimp only; simp only [Int.one_mul]; rw [show 3 * j + 1 = (j + 2) + (2 * j - 1) by omega, Int.pow_add (2 : Int) (j + 2) (2 * j - 1), Int.sub_mul, Int.one_mul]; have := Dyad.pow2_pos_int (2 * j - 1); omega
  have hmb : Dyad.Le mid b := by
    cases i with
    | zero =>
      unfold mid b h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; have h1 : (2 : Int) ^ 1 ≤ (2 : Int) ^ (2 * j - 1) := int_pow2_mono (by omega); have h2 : (2 : Int) ^ (0 + 1 + 1) - 1 = 3 := (by decide); have h3 : (2 : Int) ^ 1 = 2 := (by decide)
      rw [h2]; rw [h3] at h1; omega
    | succ i' =>
      unfold mid b h6DyadToDyad Dyad.Le; dsimp only; simp only [Int.one_mul]; rw [show 2 * i' + (i' + 1 + 1) + 2 = (i' + 3) + (2 * i' + 1) by omega, show i' + 1 + 1 + 1 = i' + 3 by omega, Int.pow_add (2 : Int) (i' + 3) (2 * i' + 1), Int.sub_mul, Int.one_mul]
      have h1 : (2 : Int) ^ ((i' + 3) + (2 * i' + 3)) ≤ (2 : Int) ^ ((i' + 3) + (2 * j - 1)) := int_pow2_mono (by omega)
      have h4p : (2 : Int) ^ (2 * i' + 3) = 4 * (2 : Int) ^ (2 * i' + 1) := (by rw [show 2 * i' + 3 = (2 * i' + 1) + 2 by omega, Int.pow_add, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl)
      rw [Int.pow_add (2 : Int) (i' + 3) (2 * i' + 3), Int.pow_add (2 : Int) (i' + 3) (2 * j - 1), h4p] at h1
      have h1' : 4 * ((2 : Int) ^ (i' + 3) * (2 : Int) ^ (2 * i' + 1)) ≤ (2 : Int) ^ (i' + 3) * (2 : Int) ^ (2 * j - 1) := by have : (2 : Int) ^ (i' + 3) * (4 * (2 : Int) ^ (2 * i' + 1)) = 4 * ((2 : Int) ^ (i' + 3) * (2 : Int) ^ (2 * i' + 1)) := (by ac_rfl); omega
      have h3 : (4 : Int) ≤ (2 : Int) ^ (i' + 3) := by have h2 := int_pow2_mono (show 2 ≤ i' + 3 by omega); have h22 : (2 : Int) ^ 2 = 4 := (by decide); omega
      have h4 : 4 * (2 : Int) ^ (2 * j - 1) ≤ (2 : Int) ^ (i' + 3) * (2 : Int) ^ (2 * j - 1) := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt (Dyad.pow2_pos_int _))
      have hposP : 0 ≤ (2 : Int) ^ (i' + 3) * (2 : Int) ^ (2 * i' + 1) := Int.le_of_lt (Int.mul_pos (Dyad.pow2_pos_int _) (Dyad.pow2_pos_int _)); have hp3 := Dyad.pow2_pos_int (2 * j - 1); omega
  have hFa := (four_family_iter_step_exact k 1 j (j + 1) (by omega) (by omega)).2.2.2; have hFb := (four_family_iter_step_exact k 1 i (i + 1) (by omega) (by omega)).2.2.2
  have hFmid : Dyad.Eqv (hStep.fwd mid) ⟨1, 2 * j + 1⟩ := by
    have h1 := seamCombTreeHo_fixes_pow2 k j hj1 (by omega)
    have hle2 : Dyad.Le mid Dyad.two := by unfold mid Dyad.Le Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]; have := Dyad.pow2_pos_int (2 * j - 1); omega
    exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX 2).congr h1) (Dyad.eqv_trans (iterPow_genX_dyad_le2 2 hle2) (by rw [show 2 * j - 1 + 2 = 2 * j + 1 by omega]; exact Dyad.eqv_refl _))
  have hSubMidA : Dyad.Eqv (Dyad.sub mid a) ⟨1, 3 * j + 1⟩ := by
    rw [haEq]; unfold mid Dyad.Eqv Dyad.sub; dsimp only; simp only [Int.one_mul]; rw [Int.pow_add (2 : Int) (2 * j - 1) (3 * j + 1), show 3 * j + 1 = (j + 2) + (2 * j - 1) by omega, Int.pow_add (2 : Int) (j + 2) (2 * j - 1)]
    exact int_sub_one_sq ((2 : Int) ^ (j + 2)) ((2 : Int) ^ (2 * j - 1))
  have hSubFMidA : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) ⟨1, 3 * j + 4⟩ := by
    refine Dyad.eqv_trans (Dyad.sub_congr hFmid hFa) ?_
    unfold h6DyadToDyad Dyad.Eqv Dyad.sub; dsimp only; simp only [Int.one_mul]
    rw [show 2 * j + (j + 1 + 1) + 2 = 3 * j + 4 by omega, show j + 1 + 1 + 1 = j + 3 by omega, Int.pow_add (2 : Int) (2 * j + 1) (3 * j + 4), show (3 * j + 4 : Nat) = (j + 3) + (2 * j + 1) by omega, Int.pow_add (2 : Int) (j + 3) (2 * j + 1)]
    exact int_sub_one_sq ((2 : Int) ^ (j + 3)) ((2 : Int) ^ (2 * j + 1))
  have hSlope1 : Dyad.Eqv (Dyad.sub (hStep.fwd mid) (hStep.fwd a)) (Dyad.scale2 (Dyad.sub mid a) (-3)) := by
    refine Dyad.eqv_trans hSubFMidA (Dyad.eqv_trans ?_ (Dyad.eqv_symm (Dyad.scale2_congr (-3) hSubMidA)))
    have hn3 : (-3 : Int) = Int.negSucc 2 := rfl; rw [hn3]; exact Dyad.eqv_refl _
  have hSlope2 : Dyad.Lt (Dyad.scale2 (Dyad.sub b mid) (-3)) (Dyad.sub (hStep.fwd b) (hStep.fwd mid)) := by
    refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_congr hFb hFmid))).mp ?_
    have hn3 : (-3 : Int) = Int.negSucc 2 := rfl; rw [hn3]
    cases i with
    | zero =>
      unfold b mid h6DyadToDyad Dyad.Lt Dyad.scale2 Dyad.sub; dsimp only; simp only [Int.one_mul]; rw [Int.pow_add (2 : Int) (2 * 0 + (0 + 1 + 1) + 2) (2 * j + 1)]; have hB := Dyad.pow2_pos_int (2 * j - 1)
      have hB2 : (2 : Int) ^ (2 * j + 1) = 4 * (2 : Int) ^ (2 * j - 1) := (by rw [show 2 * j + 1 = (2 * j - 1) + 2 by omega, Int.pow_add, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl)
      have hP1 : (2 : Int) ^ (1 + (2 * j - 1) + (2 + 1)) = 16 * (2 : Int) ^ (2 * j - 1) := by
        rw [Int.pow_add, Int.pow_add, show (2 : Int) ^ 1 = 2 by decide, show (2 : Int) ^ (2 + 1) = 8 by decide]; rw [Int.mul_comm 2, Int.mul_assoc, show (2 * 8 : Int) = 16 by decide]; ac_rfl
      have hP2 : (2 : Int) ^ (2 * 0 + (0 + 1 + 1) + 2) = 16 := (by decide); have hP3 : ((2 : Int) ^ (0 + 1 + 1) - 1) = 3 := (by decide); have hP4 : ((2 : Int) ^ (0 + 1 + 1 + 1) - 1) = 7 := (by decide); have hP5 : (2 : Int) ^ 1 = 2 := (by decide)
      rw [hB2, hP1, hP2, hP3, hP4, hP5]
      have h2j : (2 : Int) ≤ (2 : Int) ^ (2 * j - 1) := by have h2 := int_pow2_mono (show 1 ≤ 2 * j - 1 by omega); have h21 : (2 : Int) ^ 1 = 2 := (by decide); omega
      have hL : (3 * (2 : Int) ^ (2 * j - 1) - 2) * (16 * (4 * (2 : Int) ^ (2 * j - 1))) = 64 * ((3 * (2 : Int) ^ (2 * j - 1) - 2) * (2 : Int) ^ (2 * j - 1)) := by
        have h164 : 16 * (4 * (2 : Int) ^ (2 * j - 1)) = 64 * (2 : Int) ^ (2 * j - 1) := (by rw [← Int.mul_assoc, show (16 * 4 : Int) = 64 by decide]); rw [h164]; ac_rfl
      have hR : (7 * (4 * (2 : Int) ^ (2 * j - 1)) - 16) * (16 * (2 : Int) ^ (2 * j - 1)) = 64 * ((7 * (2 : Int) ^ (2 * j - 1) - 4) * (2 : Int) ^ (2 * j - 1)) := by
        have h1 : 7 * (4 * (2 : Int) ^ (2 * j - 1)) - 16 = 4 * (7 * (2 : Int) ^ (2 * j - 1) - 4) := (by omega); rw [h1]
        have h416 : ∀ u v : Int, 4 * u * (16 * v) = 64 * (u * v) := fun u v => by
          rw [Int.mul_assoc 4 u, ← Int.mul_assoc u 16 v, Int.mul_comm u 16, Int.mul_assoc 16 u v, ← Int.mul_assoc 4 16, show (4 * 16 : Int) = 64 by decide]
        exact h416 _ _
      rw [hL, hR]; exact Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_right (by omega) hB) (by decide)
    | succ i' =>
      unfold b mid h6DyadToDyad Dyad.Lt Dyad.scale2 Dyad.sub; dsimp only; simp only [Int.one_mul]
      rw [show 2 * i' + (i' + 1 + 1) + 2 = 3 * i' + 4 by omega, show 2 * (i' + 1) + (i' + 1 + 1 + 1) + 2 = 3 * i' + 7 by omega, show i' + 1 + 1 + 1 = i' + 3 by omega, Int.pow_add (2 : Int) (3 * i' + 7) (2 * j + 1)]
      have hP1 : (2 : Int) ^ (3 * i' + 7) = 8 * (2 : Int) ^ (3 * i' + 4) := (by rw [show 3 * i' + 7 = (3 * i' + 4) + 3 by omega, Int.pow_add, show (2 : Int) ^ 3 = 8 by decide]; ac_rfl)
      have hP2 : (2 : Int) ^ (2 * j + 1) = 4 * (2 : Int) ^ (2 * j - 1) := (by rw [show 2 * j + 1 = (2 * j - 1) + 2 by omega, Int.pow_add, show (2 : Int) ^ 2 = 4 by decide]; ac_rfl)
      have hP3 : (2 : Int) ^ (i' + 3 + 1) = 2 * (2 : Int) ^ (i' + 3) := (by rw [Int.pow_succ]; omega)
      have hP4 : (2 : Int) ^ (3 * i' + 4 + (2 * j - 1) + (2 + 1)) = 8 * ((2 : Int) ^ (3 * i' + 4) * (2 : Int) ^ (2 * j - 1)) := (by rw [Int.pow_add, Int.pow_add, show (2 : Int) ^ (2 + 1) = 8 by decide]; ac_rfl); rw [hP1, hP2, hP3, hP4]
      have hposA := Dyad.pow2_pos_int (3 * i' + 4); have hposB := Dyad.pow2_pos_int (2 * j - 1); have hltIJ : (2 : Int) ^ (3 * i' + 4) < (2 : Int) ^ (i' + 3) * (2 : Int) ^ (2 * j - 1) := (by rw [← Int.pow_add]; exact int_pow2_lt (by omega))
      rw [int_slope_factor_L ((2 : Int) ^ (i' + 3)) ((2 : Int) ^ (2 * j - 1)) ((2 : Int) ^ (3 * i' + 4)), int_slope_factor_R ((2 : Int) ^ (i' + 3)) ((2 : Int) ^ (2 * j - 1)) ((2 : Int) ^ (3 * i' + 4))]
      exact Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_right (by omega) (Int.mul_pos hposA hposB)) (by decide)
  exact mergedBitPiece_no_shared_piece ham hmb hSlope1 hSlope2 pc hS ⟨hjD, hiD⟩

/-! ### Part 7.3: Concrete `O(k)` Programs for ALL FOUR Exponential-Separator Families -/
/-- Family 1: `CascUTLC_BF(k)` (`CombShiftDAG(k)`), `6*k + 12` gates, `6*k + 14` commands. -/
def cascInitGates : List DAGGate := [.genx, .genX, .lift 1, .cat 0 2, .lift 3, .cat 0 0, .cat 1 1, .cat 5 0, .cat 6 1, .cat 7 4, .cat 9 8]
def cascCombGates : Nat → List DAGGate
  | 0 => cascInitGates
  | j + 1 =>
    let b := 11 + 5 * j
    let px := if j == 0 then 5 else b - 2
    let pX := if j == 0 then 6 else b - 1
    let tz := if j == 0 then 10 else b - 3
    cascCombGates j ++ [.cat px tz, .cat b pX, .cat tz (b + 1), .cat px px, .cat pX pX]
def cascCombIdx (k : Nat) : Nat := if k == 0 then 10 else 11 + 5 * (k - 1) + 2
def cascStepIdx (k : Nat) : Nat := 11 + 5 * k
def cascGates (k : Nat) : List DAGGate := cascCombGates k ++ [.cat (cascCombIdx k) 6] ++ addIterDoublings (cascStepIdx k) k
def cascUTLCBFProg (k : Nat) : List OpCmd := (cascGates k).map OpCmd.addGate ++ [.hkGauge (cascCombIdx k) (k + 1), .evalSign (cascStepIdx k + k) (.zeroGerm 0 1)]
/-- Family 2: `ThueMorseCombDAG(k)` (`k ≥ 1`), `9*k + 11` gates, `9*k + 13` commands (breaks Highway #4!). -/
def thueInitGates : List DAGGate := [.genx, .genX, .lift 1, .cat 0 2, .lift 3, .cat 0 0, .cat 1 1, .cat 5 4, .cat 7 6, .cat 8 8]
def thueCombGates : Nat → List DAGGate
  | 0 => thueInitGates
  | j + 1 =>
    let b := 10 + 8 * j
    let px := if j == 0 then 5 else b - 2
    let pX := if j == 0 then 6 else b - 1
    let tf := if j == 0 then 8 else b - 6
    let tt := if j == 0 then 9 else b - 3
    thueCombGates j ++ [.cat px tt, .cat b pX, .cat tf (b + 1), .cat px tf, .cat (b + 3) pX, .cat tt (b + 4), .cat px px, .cat pX pX]
def thueCombIdx (k : Nat) : Nat := if k == 0 then 8 else 10 + 8 * (k - 1) + 2
def thueStepIdx (k : Nat) : Nat := 10 + 8 * k
def thueGates (k : Nat) : List DAGGate := thueCombGates k ++ [.cat (thueCombIdx k) 6] ++ addIterDoublings (thueStepIdx k) k
def thueMorseProg (k : Nat) : List OpCmd := (thueGates k).map OpCmd.addGate ++ [.hkGauge (thueCombIdx k) (k + 1), .evalSign (thueStepIdx k + k) (.thueGerm 0 1)]
/-- Family 3: `OpenBoxLiftTowerDAG(k)`, `6*k + 9` gates, `6*k + 11` commands (breaks Highway #5!). -/
def boxInitGates : List DAGGate := [.genx, .genX, .lift 1, .cat 0 2, .lift 3, .lift 4, .cat 0 0, .cat 1 1]
def boxCombGates : Nat → List DAGGate
  | 0 => boxInitGates
  | j + 1 =>
    let b := 8 + 5 * j
    let tb := if j == 0 then 5 else b - 3
    let px := if j == 0 then 6 else b - 2
    let pX := if j == 0 then 7 else b - 1
    boxCombGates j ++ [.cat pX tb, .cat b px, .cat tb (b + 1), .cat px px, .cat pX pX]
def boxCombIdx (k : Nat) : Nat := if k == 0 then 5 else 8 + 5 * (k - 1) + 2
def boxStepIdx (k : Nat) : Nat := 8 + 5 * k
def boxGates (k : Nat) : List DAGGate := boxCombGates k ++ [.cat (boxCombIdx k) 6] ++ addIterDoublings (boxStepIdx k) k
def openBoxLiftTowerProg (k : Nat) : List OpCmd := (boxGates k).map OpCmd.addGate ++ [.hkGauge 5 3, .evalSign (boxStepIdx k + k) (.boxGerm 0 1)]
/-- Family 4: `SeamStraddlingBandDAG(k)` (`69G2` Breaker!), `6*k + 16` gates, `6*k + 18` commands (breaks plain Highway #6!). -/
def seamInitGates : List DAGGate := cascInitGates ++ [.cat 6 10, .cat 11 5]
def seamZeroGates : Nat → List DAGGate
  | 0 => seamInitGates
  | j + 1 =>
    let b := 13 + 5 * j
    let px := if j == 0 then 5 else b - 2
    let pX := if j == 0 then 6 else b - 1
    let tz := if j == 0 then 10 else b - 3
    seamZeroGates j ++ [.cat px tz, .cat b pX, .cat tz (b + 1), .cat px px, .cat pX pX]
def seamZeroIdx (k : Nat) : Nat := if k == 0 then 10 else 13 + 5 * (k - 1) + 2
def seamStepIdx (k : Nat) : Nat := 15 + 5 * k
def seamGates (k : Nat) : List DAGGate :=
  let b := 13 + 5 * k
  seamZeroGates k ++ [.cat 6 (seamZeroIdx k), .cat b 5, .cat (b + 1) 6] ++ addIterDoublings (seamStepIdx k) k
def seamStraddlingProg (k : Nat) : List OpCmd := (seamGates k).map OpCmd.addGate ++ [.hkGauge 12 1, .evalSign (seamStepIdx k + k) (.seamGerm 0 1)]
/-- Generic meta/WF proof helpers for the 4 families. -/
theorem cascCombGates_spec (k : Nat) :
    let gs := cascCombGates k; let ms := computeMetas [] gs
    gs.length = 11 + 5 * k ∧ DAGWF gs ∧ ms[6]? = some ⟨.powGenX 2, false⟩ ∧ ms[cascCombIdx k]? = some ⟨.zeroCombTree k, true⟩ ∧ ms[if k == 0 then 5 else 11 + 5 * k - 2]? = some ⟨.powGenx (2 * 2 ^ k), false⟩ ∧
    ms[if k == 0 then 6 else 11 + 5 * k - 1]? = some ⟨.powGenX (2 * 2 ^ k), false⟩ := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro i g hg; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases hg; decide | _ + 11 => simp [cascCombGates, cascInitGates] at hg
  | succ j ih =>
    rcases ih with ⟨hlen, hwf, h6, htz, hpx, hpX⟩
    dsimp only at hlen hwf h6 htz hpx hpX ⊢; let b := 11 + 5 * j
    let px := if j == 0 then 5 else b - 2
    let pX := if j == 0 then 6 else b - 1
    let tz := if j == 0 then 10 else b - 3
    have hpxLt : px < b := by dsimp only [px, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpXLt : pX < b := by dsimp only [pX, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htzLt : tz < b := by dsimp only [tz, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htzEq : tz = cascCombIdx j := by dsimp only [tz, b, cascCombIdx]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hwf' : DAGWF (cascCombGates (j + 1)) := by
      intro i g hg; unfold cascCombGates at hg
      by_cases hi : i < (cascCombGates j).length
      · rw [List.getElem?_append_left hi] at hg; exact hwf i g hg
      · rw [List.getElem?_append_right (by omega), hlen] at hg
        match hsub : i - (11 + 5 * j) with
        | 0 | 1 | 2 | 3 | 4 => rw [hsub] at hg; cases hg; constructor <;> (cases j <;> (try simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]) <;> omega)
        | _ + 5 => rw [hsub] at hg; cases hg
    let ms0 := computeMetas [] (cascCombGates j); have hml0 : ms0.length = b := (by dsimp only [ms0, b]; rw [computeMetas_length, hlen]; simp)
    have hStep : computeMetas [] (cascCombGates (j + 1)) = ms0 ++ [⟨.halfZeroTree (2 * 2 ^ j) j, false⟩, ⟨.shiftZeroTree (2 * 2 ^ j) j, true⟩, ⟨.zeroCombTree (j + 1), true⟩, ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩, ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩] := by
      unfold cascCombGates; rw [computeMetas_append]; change computeMetas ms0 [.cat px tz, .cat b pX, .cat tz (b + 1), .cat px px, .cat pX pX] = _
      have h0 : computeGateMeta ms0 (.cat px tz) = ⟨.halfZeroTree (2 * 2 ^ j) j, false⟩ := (by unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms0]; rw [show px = if j == 0 then 5 else 11 + 5 * j - 2 from rfl, hpx, htzEq, htz]; rfl)
      let ms1 := ms0 ++ [⟨.halfZeroTree (2 * 2 ^ j) j, false⟩]
      have h1 : computeGateMeta ms1 (.cat b pX) = ⟨.shiftZeroTree (2 * 2 ^ j) j, true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms1]; rw [List.getElem?_append_right (by omega), hml0, Nat.sub_self, List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 11 + 5 * j - 1 from rfl, hpX]; simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms2 := ms1 ++ [⟨.shiftZeroTree (2 * 2 ^ j) j, true⟩]
      have h2 : computeGateMeta ms2 (.cat tz (b + 1)) = ⟨.zeroCombTree (j + 1), true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms2]; have hlen1 : ms1.length = b + 1 := (by dsimp only [ms1]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self, List.getElem?_append_left (by rw [hlen1]; omega)]; dsimp only [ms1]; rw [List.getElem?_append_left (by omega), htzEq, show ms0[cascCombIdx j]? = some ⟨.zeroCombTree j, true⟩ from htz]
        simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms3 := ms2 ++ [⟨.zeroCombTree (j + 1), true⟩]
      have h3 : computeGateMeta ms3 (.cat px px) = ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms3, ms2, ms1]; rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show px = if j == 0 then 5 else 11 + 5 * j - 2 from rfl, hpx]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      let ms4 := ms3 ++ [⟨.powGenx (2 * 2 ^ (j + 1)), false⟩]
      have h4 : computeGateMeta ms4 (.cat pX pX) = ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms4, ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 11 + 5 * j - 1 from rfl, hpX]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      unfold computeMetas; rw [h0]; change computeMetas ms1 _ = _; unfold computeMetas; rw [h1]; change computeMetas ms2 _ = _; unfold computeMetas; rw [h2]; change computeMetas ms3 _ = _; unfold computeMetas; rw [h3]; change computeMetas ms4 _ = _
      unfold computeMetas; rw [h4]; unfold computeMetas; simp only [ms4, ms3, ms2, ms1, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨by unfold cascCombGates; simp [hlen]; omega, hwf', ?_, ?_, ?_, ?_⟩
    · rw [hStep, List.getElem?_append_left (by omega)]; exact h6
    · rw [hStep]; unfold cascCombIdx; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [List.getElem?_append_right (by omega), show 11 + 5 * j + 2 - ms0.length = 2 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 11 + 5 * (j + 1) - 2 - ms0.length = 3 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 11 + 5 * (j + 1) - 1 - ms0.length = 4 by omega]; rfl
theorem thueCombGates_spec (k : Nat) :
    let gs := thueCombGates k; let ms := computeMetas [] gs
    gs.length = 10 + 8 * k ∧ DAGWF gs ∧ ms[6]? = some ⟨.powGenX 2, false⟩ ∧ ms[thueCombIdx k]? = some ⟨.thueComb k false, true⟩ ∧ ms[if k == 0 then 9 else 10 + 8 * k - 3]? = some ⟨.thueComb k true, true⟩ ∧
    ms[if k == 0 then 5 else 10 + 8 * k - 2]? = some ⟨.powGenx (2 * 2 ^ k), false⟩ ∧ ms[if k == 0 then 6 else 10 + 8 * k - 1]? = some ⟨.powGenX (2 * 2 ^ k), false⟩ := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    intro i g hg; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hg; decide | _ + 10 => simp [thueCombGates, thueInitGates] at hg
  | succ j ih =>
    rcases ih with ⟨hlen, hwf, h6, htf, htt, hpx, hpX⟩
    dsimp only at hlen hwf h6 htf htt hpx hpX ⊢; let b := 10 + 8 * j
    let px := if j == 0 then 5 else b - 2
    let pX := if j == 0 then 6 else b - 1
    let tf := if j == 0 then 8 else b - 6
    let tt := if j == 0 then 9 else b - 3
    have hpxLt : px < b := by dsimp only [px, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpXLt : pX < b := by dsimp only [pX, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htfLt : tf < b := by dsimp only [tf, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have httLt : tt < b := by dsimp only [tt, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htfEq : tf = thueCombIdx j := by dsimp only [tf, b, thueCombIdx]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hwf' : DAGWF (thueCombGates (j + 1)) := by
      intro i g hg; unfold thueCombGates at hg
      by_cases hi : i < (thueCombGates j).length
      · rw [List.getElem?_append_left hi] at hg; exact hwf i g hg
      · rw [List.getElem?_append_right (by omega), hlen] at hg
        match hsub : i - (10 + 8 * j) with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rw [hsub] at hg; cases hg; constructor <;> (cases j <;> (try simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]) <;> omega)
        | _ + 8 => rw [hsub] at hg; cases hg
    let ms0 := computeMetas [] (thueCombGates j); have hml0 : ms0.length = b := (by dsimp only [ms0, b]; rw [computeMetas_length, hlen]; simp)
    have hStep : computeMetas [] (thueCombGates (j + 1)) = ms0 ++ [⟨.halfThue (2 * 2 ^ j) j true, false⟩, ⟨.shiftThue (2 * 2 ^ j) j true, true⟩, ⟨.thueComb (j + 1) false, true⟩,
                ⟨.halfThue (2 * 2 ^ j) j false, false⟩, ⟨.shiftThue (2 * 2 ^ j) j false, true⟩, ⟨.thueComb (j + 1) true, true⟩, ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩, ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩] := by
      unfold thueCombGates; rw [computeMetas_append]; change computeMetas ms0 [.cat px tt, .cat b pX, .cat tf (b + 1), .cat px tf, .cat (b + 3) pX, .cat tt (b + 4), .cat px px, .cat pX pX] = _
      have h0 : computeGateMeta ms0 (.cat px tt) = ⟨.halfThue (2 * 2 ^ j) j true, false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms0]; rw [show px = if j == 0 then 5 else 10 + 8 * j - 2 from rfl, show tt = if j == 0 then 9 else 10 + 8 * j - 3 from rfl, hpx, htt]; rfl
      let ms1 := ms0 ++ [⟨.halfThue (2 * 2 ^ j) j true, false⟩]
      have h1 : computeGateMeta ms1 (.cat b pX) = ⟨.shiftThue (2 * 2 ^ j) j true, true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms1]; rw [List.getElem?_append_right (by omega), hml0, Nat.sub_self, List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 10 + 8 * j - 1 from rfl, hpX]; simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms2 := ms1 ++ [⟨.shiftThue (2 * 2 ^ j) j true, true⟩]
      have h2 : computeGateMeta ms2 (.cat tf (b + 1)) = ⟨.thueComb (j + 1) false, true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms2]; have hlen1 : ms1.length = b + 1 := (by dsimp only [ms1]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self, List.getElem?_append_left (by rw [hlen1]; omega)]; dsimp only [ms1]; rw [List.getElem?_append_left (by omega), htfEq, show ms0[thueCombIdx j]? = some ⟨.thueComb j false, true⟩ from htf]
        simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, show (true == !false) = true from rfl, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms3 := ms2 ++ [⟨.thueComb (j + 1) false, true⟩]
      have h3 : computeGateMeta ms3 (.cat px tf) = ⟨.halfThue (2 * 2 ^ j) j false, false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms3, ms2, ms1]; rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]; dsimp only [ms0]; rw [show px = if j == 0 then 5 else 10 + 8 * j - 2 from rfl, hpx, htfEq, htf]; rfl
      let ms4 := ms3 ++ [⟨.halfThue (2 * 2 ^ j) j false, false⟩]
      have h4 : computeGateMeta ms4 (.cat (b + 3) pX) = ⟨.shiftThue (2 * 2 ^ j) j false, true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms4]; have hlen3 : ms3.length = b + 3 := (by dsimp only [ms3, ms2, ms1]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlen3), hlen3, Nat.sub_self]; rw [List.getElem?_append_left (by omega)]; dsimp only [ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 10 + 8 * j - 1 from rfl, hpX]; simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms5 := ms4 ++ [⟨.shiftThue (2 * 2 ^ j) j false, true⟩]
      have h5 : computeGateMeta ms5 (.cat tt (b + 4)) = ⟨.thueComb (j + 1) true, true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms5]; have hlen4 : ms4.length = b + 4 := (by dsimp only [ms4, ms3, ms2, ms1]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlen4), hlen4, Nat.sub_self]; rw [List.getElem?_append_left (by omega)]; dsimp only [ms4, ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show tt = if j == 0 then 9 else 10 + 8 * j - 3 from rfl, htt]; simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, show (false == !true) = true from rfl, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms6 := ms5 ++ [⟨.thueComb (j + 1) true, true⟩]
      have h6' : computeGateMeta ms6 (.cat px px) = ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms6, ms5, ms4, ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show px = if j == 0 then 5 else 10 + 8 * j - 2 from rfl, hpx]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      let ms7 := ms6 ++ [⟨.powGenx (2 * 2 ^ (j + 1)), false⟩]
      have h7 : computeGateMeta ms7 (.cat pX pX) = ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms7, ms6, ms5, ms4, ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 10 + 8 * j - 1 from rfl, hpX]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      unfold computeMetas; rw [h0]; change computeMetas ms1 _ = _; unfold computeMetas; rw [h1]; change computeMetas ms2 _ = _; unfold computeMetas; rw [h2]; change computeMetas ms3 _ = _; unfold computeMetas; rw [h3]; change computeMetas ms4 _ = _
      unfold computeMetas; rw [h4]; change computeMetas ms5 _ = _; unfold computeMetas; rw [h5]; change computeMetas ms6 _ = _; unfold computeMetas; rw [h6']; change computeMetas ms7 _ = _; unfold computeMetas; rw [h7]; unfold computeMetas
      simp only [ms7, ms6, ms5, ms4, ms3, ms2, ms1, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨by unfold thueCombGates; simp [hlen]; omega, hwf', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hStep, List.getElem?_append_left (by omega)]; exact h6
    · rw [hStep]; unfold thueCombIdx; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [List.getElem?_append_right (by omega), show 10 + 8 * j + 2 - ms0.length = 2 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 10 + 8 * (j + 1) - 3 - ms0.length = 5 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 10 + 8 * (j + 1) - 2 - ms0.length = 6 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 10 + 8 * (j + 1) - 1 - ms0.length = 7 by omega]; rfl
theorem boxCombGates_spec (k : Nat) :
    let gs := boxCombGates k; let ms := computeMetas [] gs
    gs.length = 8 + 5 * k ∧ DAGWF gs ∧ ms[6]? = some ⟨.powGenx 2, false⟩ ∧ ms[boxCombIdx k]? = some ⟨.openBoxTower k, false⟩ ∧ ms[if k == 0 then 6 else 8 + 5 * k - 2]? = some ⟨.powGenx (2 * 2 ^ k), false⟩ ∧
    ms[if k == 0 then 7 else 8 + 5 * k - 1]? = some ⟨.powGenX (2 * 2 ^ k), false⟩ := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro i g hg; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases hg; decide | _ + 8 => simp [boxCombGates, boxInitGates] at hg
  | succ j ih =>
    rcases ih with ⟨hlen, hwf, h6, htb, hpx, hpX⟩
    dsimp only at hlen hwf h6 htb hpx hpX ⊢; let b := 8 + 5 * j
    let tb := if j == 0 then 5 else b - 3
    let px := if j == 0 then 6 else b - 2
    let pX := if j == 0 then 7 else b - 1
    have htbLt : tb < b := by dsimp only [tb, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpxLt : px < b := by dsimp only [px, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpXLt : pX < b := by dsimp only [pX, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htbEq : tb = boxCombIdx j := by dsimp only [tb, b, boxCombIdx]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hwf' : DAGWF (boxCombGates (j + 1)) := by
      intro i g hg; unfold boxCombGates at hg
      by_cases hi : i < (boxCombGates j).length
      · rw [List.getElem?_append_left hi] at hg; exact hwf i g hg
      · rw [List.getElem?_append_right (by omega), hlen] at hg
        match hsub : i - (8 + 5 * j) with
        | 0 | 1 | 2 | 3 | 4 => rw [hsub] at hg; cases hg; constructor <;> (cases j <;> (try simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]) <;> omega)
        | _ + 5 => rw [hsub] at hg; cases hg
    let ms0 := computeMetas [] (boxCombGates j); have hml0 : ms0.length = b := (by dsimp only [ms0, b]; rw [computeMetas_length, hlen]; simp)
    have hStep : computeMetas [] (boxCombGates (j + 1)) = ms0 ++ [⟨.halfBoxTower (2 * 2 ^ j) j, false⟩, ⟨.shiftBoxTower (2 * 2 ^ j) j, false⟩, ⟨.openBoxTower (j + 1), false⟩, ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩, ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩] := by
      unfold boxCombGates; rw [computeMetas_append]; change computeMetas ms0 [.cat pX tb, .cat b px, .cat tb (b + 1), .cat px px, .cat pX pX] = _
      have h0 : computeGateMeta ms0 (.cat pX tb) = ⟨.halfBoxTower (2 * 2 ^ j) j, false⟩ := (by unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms0]; rw [show pX = if j == 0 then 7 else 8 + 5 * j - 1 from rfl, hpX, htbEq, htb]; rfl)
      let ms1 := ms0 ++ [⟨.halfBoxTower (2 * 2 ^ j) j, false⟩]
      have h1 : computeGateMeta ms1 (.cat b px) = ⟨.shiftBoxTower (2 * 2 ^ j) j, false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms1]; rw [List.getElem?_append_right (by omega), hml0, Nat.sub_self, List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show px = if j == 0 then 6 else 8 + 5 * j - 2 from rfl, hpx]; simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_false, ↓reduceIte]
      let ms2 := ms1 ++ [⟨.shiftBoxTower (2 * 2 ^ j) j, false⟩]
      have h2 : computeGateMeta ms2 (.cat tb (b + 1)) = ⟨.openBoxTower (j + 1), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms2]; have hlen1 : ms1.length = b + 1 := (by dsimp only [ms1]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self, List.getElem?_append_left (by rw [hlen1]; omega)]; dsimp only [ms1]; rw [List.getElem?_append_left (by omega), htbEq, show ms0[boxCombIdx j]? = some ⟨.openBoxTower j, false⟩ from htb]
        simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_false, ↓reduceIte]
      let ms3 := ms2 ++ [⟨.openBoxTower (j + 1), false⟩]
      have h3 : computeGateMeta ms3 (.cat px px) = ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms3, ms2, ms1]; rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show px = if j == 0 then 6 else 8 + 5 * j - 2 from rfl, hpx]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      let ms4 := ms3 ++ [⟨.powGenx (2 * 2 ^ (j + 1)), false⟩]
      have h4 : computeGateMeta ms4 (.cat pX pX) = ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms4, ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 7 else 8 + 5 * j - 1 from rfl, hpX]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      unfold computeMetas; rw [h0]; change computeMetas ms1 _ = _; unfold computeMetas; rw [h1]; change computeMetas ms2 _ = _; unfold computeMetas; rw [h2]; change computeMetas ms3 _ = _; unfold computeMetas; rw [h3]; change computeMetas ms4 _ = _
      unfold computeMetas; rw [h4]; unfold computeMetas; simp only [ms4, ms3, ms2, ms1, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨by unfold boxCombGates; simp [hlen]; omega, hwf', ?_, ?_, ?_, ?_⟩
    · rw [hStep, List.getElem?_append_left (by omega)]; exact h6
    · rw [hStep]; unfold boxCombIdx; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [List.getElem?_append_right (by omega), show 8 + 5 * j + 2 - ms0.length = 2 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 8 + 5 * (j + 1) - 2 - ms0.length = 3 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 8 + 5 * (j + 1) - 1 - ms0.length = 4 by omega]; rfl
theorem seamZeroGates_spec (k : Nat) :
    let gs := seamZeroGates k; let ms := computeMetas [] gs
    gs.length = 13 + 5 * k ∧ DAGWF gs ∧ ms[5]? = some ⟨.powGenx 2, false⟩ ∧ ms[6]? = some ⟨.powGenX 2, false⟩ ∧ ms[seamZeroIdx k]? = some ⟨.zeroCombTree k, true⟩ ∧ ms[if k == 0 then 5 else 13 + 5 * k - 2]? = some ⟨.powGenx (2 * 2 ^ k), false⟩ ∧
    ms[if k == 0 then 6 else 13 + 5 * k - 1]? = some ⟨.powGenX (2 * 2 ^ k), false⟩ := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    intro i g hg; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => cases hg; decide | _ + 13 => simp [seamZeroGates, seamInitGates, cascInitGates] at hg
  | succ j ih =>
    rcases ih with ⟨hlen, hwf, h5, h6, htz, hpx, hpX⟩
    dsimp only at hlen hwf h5 h6 htz hpx hpX ⊢; let b := 13 + 5 * j
    let px := if j == 0 then 5 else b - 2
    let pX := if j == 0 then 6 else b - 1
    let tz := if j == 0 then 10 else b - 3
    have hpxLt : px < b := by dsimp only [px, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpXLt : pX < b := by dsimp only [pX, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htzLt : tz < b := by dsimp only [tz, b]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have htzEq : tz = seamZeroIdx j := by dsimp only [tz, b, seamZeroIdx]; cases j <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hwf' : DAGWF (seamZeroGates (j + 1)) := by
      intro i g hg; unfold seamZeroGates at hg
      by_cases hi : i < (seamZeroGates j).length
      · rw [List.getElem?_append_left hi] at hg; exact hwf i g hg
      · rw [List.getElem?_append_right (by omega), hlen] at hg
        match hsub : i - (13 + 5 * j) with
        | 0 | 1 | 2 | 3 | 4 => rw [hsub] at hg; cases hg; constructor <;> (cases j <;> (try simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]) <;> omega)
        | _ + 5 => rw [hsub] at hg; cases hg
    let ms0 := computeMetas [] (seamZeroGates j); have hml0 : ms0.length = b := (by dsimp only [ms0, b]; rw [computeMetas_length, hlen]; simp)
    have hStep : computeMetas [] (seamZeroGates (j + 1)) = ms0 ++ [⟨.halfZeroTree (2 * 2 ^ j) j, false⟩, ⟨.shiftZeroTree (2 * 2 ^ j) j, true⟩, ⟨.zeroCombTree (j + 1), true⟩, ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩, ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩] := by
      unfold seamZeroGates; rw [computeMetas_append]; change computeMetas ms0 [.cat px tz, .cat b pX, .cat tz (b + 1), .cat px px, .cat pX pX] = _
      have h0 : computeGateMeta ms0 (.cat px tz) = ⟨.halfZeroTree (2 * 2 ^ j) j, false⟩ := (by unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms0]; rw [show px = if j == 0 then 5 else 13 + 5 * j - 2 from rfl, hpx, htzEq, htz]; rfl)
      let ms1 := ms0 ++ [⟨.halfZeroTree (2 * 2 ^ j) j, false⟩]
      have h1 : computeGateMeta ms1 (.cat b pX) = ⟨.shiftZeroTree (2 * 2 ^ j) j, true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms1]; rw [List.getElem?_append_right (by omega), hml0, Nat.sub_self, List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 13 + 5 * j - 1 from rfl, hpX]; simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms2 := ms1 ++ [⟨.shiftZeroTree (2 * 2 ^ j) j, true⟩]
      have h2 : computeGateMeta ms2 (.cat tz (b + 1)) = ⟨.zeroCombTree (j + 1), true⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms2]; have hlen1 : ms1.length = b + 1 := (by dsimp only [ms1]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self, List.getElem?_append_left (by rw [hlen1]; omega)]; dsimp only [ms1]; rw [List.getElem?_append_left (by omega), htzEq, show ms0[seamZeroIdx j]? = some ⟨.zeroCombTree j, true⟩ from htz]
        simp only [List.getElem?_cons_zero, combineCatTags, tagFixesGeOne, nat_beq_self, Bool.and_self, Bool.or_true, ↓reduceIte]
      let ms3 := ms2 ++ [⟨.zeroCombTree (j + 1), true⟩]
      have h3 : computeGateMeta ms3 (.cat px px) = ⟨.powGenx (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms3, ms2, ms1]; rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show px = if j == 0 then 5 else 13 + 5 * j - 2 from rfl, hpx]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      let ms4 := ms3 ++ [⟨.powGenx (2 * 2 ^ (j + 1)), false⟩]
      have h4 : computeGateMeta ms4 (.cat pX pX) = ⟨.powGenX (2 * 2 ^ (j + 1)), false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms4, ms3, ms2, ms1]
        rw [List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by simp [hml0]; omega), List.getElem?_append_left (by omega)]
        dsimp only [ms0]; rw [show pX = if j == 0 then 6 else 13 + 5 * j - 1 from rfl, hpX]; simp only [combineCatTags, tagFixesGeOne, Bool.and_self, Bool.or_false, show 2 * 2 ^ j + 2 * 2 ^ j = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      unfold computeMetas; rw [h0]; change computeMetas ms1 _ = _; unfold computeMetas; rw [h1]; change computeMetas ms2 _ = _; unfold computeMetas; rw [h2]; change computeMetas ms3 _ = _; unfold computeMetas; rw [h3]; change computeMetas ms4 _ = _
      unfold computeMetas; rw [h4]; unfold computeMetas; simp only [ms4, ms3, ms2, ms1, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨by unfold seamZeroGates; simp [hlen]; omega, hwf', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hStep, List.getElem?_append_left (by omega)]; exact h5
    · rw [hStep, List.getElem?_append_left (by omega)]; exact h6
    · rw [hStep]; unfold seamZeroIdx; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; rw [List.getElem?_append_right (by omega), show 13 + 5 * j + 2 - ms0.length = 2 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 13 + 5 * (j + 1) - 2 - ms0.length = 3 by omega]; rfl
    · rw [hStep]; simp only [nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem?_append_right (by omega), show 13 + 5 * (j + 1) - 1 - ms0.length = 4 by omega]; rfl
/-- Generic helper proving BOTH the `O(k)` fast-path upper bound AND the `Ω(2^k)` lower bound for any family! -/
theorem family_poly_and_exp_engine (gs : List DAGGate) (hwfG : DAGWF gs) (k stepG gaugeG gaugeR : Nat) (x0 : H6Dyad) (hLenG : gs.length = stepG + k + 1) (hGaugeLt : gaugeG < stepG) (hStepCat : ∃ a b, gs[stepG]? = some (.cat a b))
    (hIterS : ∀ j, j < k → gs[stepG + j + 1]? = some (.cat (stepG + j) (stepG + j)))
    (_hStepTag : (computeMetas [] gs)[stepG]? = some ⟨mkStepTag, false⟩)
    (hIterTag : (computeMetas [] gs)[stepG + k]? = some ⟨mkIterTag, false⟩)
    (hFastOk : ∃ y, tryH6TagFastPath .h6PlusSeamConj mkIterTag x0 = some (y, 4))
    (hBlockedTier : H6EngineTier) (hBlocked : tierAllowsTag hBlockedTier mkIterTag = false)
    (hGaugeBound : ∀ st : H6FusedState, st.dag = gs → st.metas = computeMetas [] gs → st.useGauge = true → (certifyFixesGeOne st gaugeG gaugeR).2.totalCalls ≤ st.totalCalls + 8192 ∧ (certifyFixesGeOne st gaugeG gaugeR).2.totalGeOneProbes ≤ st.totalGeOneProbes + (k + 4))
    (orb : Nat → Dyad) (hOrb0 : orb 0 = h6DyadToDyad x0)
    (hOrb : ∀ i, i < 2 ^ k → Dyad.Eqv ((evalDAG gs stepG).fwd (orb i)) (orb (i + 1)))
    (hNoShare : ∀ i j, i < 2 ^ k → j < 2 ^ k → i < j → ∀ pc : MergedBitPiece, pc.Sound (evalDAG gs stepG) → ¬ (pc.InDom (orb i) ∧ pc.InDom (orb j)))
    (hProgLenLe : gs.length + 2 ≤ 10 * k + 20) (hX0Pos : match x0 with | .exact d => Dyad.Lt Dyad.zero d | _ => True) :
    let prog := gs.map OpCmd.addGate ++ [.hkGauge gaugeG gaugeR, .evalSign (stepG + k) x0]; let N_cap := 22 * k + 10000; let finHi := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) prog
    OpProgWF 0 prog ∧ toRefOpNet finHi = runRefOpNet bootRefOpNet prog ∧ finHi.totalSlot0Probes = 0 ∧ finHi.ramCost ≤ 10 ^ 16 * N_cap * (natLog2 (N_cap + 2) + 1) ^ 4 * (cvRounds (h6CVBits N_cap) + 1) ∧ finHi.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧
    (∀ (useGauge useCoalesce : Bool) (nCapB : Nat),
      let finLo := runH6JumpPowOpNet (bootH6JumpPowOpNet hBlockedTier useGauge useCoalesce nCapB) prog
      finLo.totalMisses ≥ 2 ^ k ∧ finLo.ramCost ≥ 2 ^ k) := by
  intro prog N_cap finHi
  have hProgWF : OpProgWF 0 prog :=
    opProgWF_addGates_append gs [.hkGauge gaugeG gaugeR, .evalSign (stepG + k) x0] hwfG
      ⟨by change gaugeG < gs.length; rw [hLenG]; omega, ⟨⟨by change stepG + k < gs.length; rw [hLenG]; omega, hX0Pos⟩, trivial⟩⟩
  have hEx := theorem_h6_jumppow_opnet_exact_semantics .h6PlusSeamConj true true N_cap prog hProgWF
  -- Upper bound on `.h6PlusSeamConj` (`useGauge = true`):
  have hAddHi := runH6JumpPowOpNet_addGates (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) gs; let st1 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (gs.map OpCmd.addGate)
  have hFinHiEq : finHi = stepH6JumpPowOpNet (stepH6JumpPowOpNet st1 (.hkGauge gaugeG gaugeR)) (.evalSign (stepG + k) x0) := (by dsimp only [finHi, prog, st1]; rw [runH6JumpPowOpNet_append]; rfl); have hug1 : st1.useGauge = true := hAddHi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTier1 : st1.tier = .h6PlusSeamConj := hAddHi.2.2.2.2.2.2.2.2.2.2.2.2.1; have hMeta1 : st1.metas = computeMetas [] gs := (by simpa [bootH6JumpPowOpNet] using hAddHi.2.1); have hDag1 : st1.dag = gs := (by simpa [bootH6JumpPowOpNet] using hAddHi.1)
  have hG1 := hGaugeBound st1 hDag1 hMeta1 hug1; let st2 := stepH6JumpPowOpNet st1 (.hkGauge gaugeG gaugeR)
  have hSt2Meta : st2.metas = computeMetas [] gs ∧ st2.tier = .h6PlusSeamConj := by
    dsimp only [st2, stepH6JumpPowOpNet]; unfold certifyFixesGeOne; rw [listGet?_eq_getElem?]; have hL := certifyFixesGeOneLoop_bounds gaugeR st1 gaugeG 1; rw [if_pos hug1]
    cases st1.metas[gaugeG]? with
    | none => exact ⟨hL.2.2.2.2.1.trans hMeta1, hL.2.2.2.2.2.trans hTier1⟩
    | some m =>
      dsimp only; by_cases hf : m.fixesGeOne = true
      · rw [if_pos hf]; exact ⟨hMeta1, hTier1⟩
      · rw [if_neg hf]; exact ⟨hL.2.2.2.2.1.trans hMeta1, hL.2.2.2.2.2.trans hTier1⟩
  have hEnvHi : finHi.totalCalls + finHi.totalGeOneProbes + 2 * prog.length ≤ N_cap := by
    rw [hFinHiEq]; change (stepH6JumpPowOpNet st2 (.evalSign (stepG + k) x0)).totalCalls + (stepH6JumpPowOpNet st2 (.evalSign (stepG + k) x0)).totalGeOneProbes + 2 * prog.length ≤ N_cap
    unfold stepH6JumpPowOpNet; dsimp only; unfold evalH6TopLevel; rw [listGet?_eq_getElem?]; rw [hSt2Meta.1, hIterTag, hSt2Meta.2]; dsimp only
    rcases hFastOk with ⟨y, hy⟩; rw [hy]; dsimp only
    have hPL : prog.length = gs.length + 2 := (by dsimp only [prog]; simp); have hTc0 : st1.totalCalls = 0 := hAddHi.2.2.2.2.2.2.2.1; have hGp0 : st1.totalGeOneProbes = 0 := hAddHi.2.2.2.2.2.2.2.2.2.2.1; dsimp only [st2, stepH6JumpPowOpNet] at hG1 ⊢; omega
  have hDeg2 := theorem_h6_jumppow_opnet_unconditional_deg2_worstcase .h6PlusSeamConj true true N_cap (by omega) prog hProgWF hEnvHi; refine ⟨hProgWF, hEx.1, hEx.2.2.1, hDeg2.2.1, hDeg2.2.2.1, ?_⟩
  -- Lower bound on `hBlockedTier` (`∀ useGauge useCoalesce nCapB`):
  intro useGauge useCoalesce nCapB; let stA := runH6JumpPowOpNet (bootH6JumpPowOpNet hBlockedTier useGauge useCoalesce nCapB) (gs.map OpCmd.addGate); have hAddLo := runH6JumpPowOpNet_addGates (bootH6JumpPowOpNet hBlockedTier useGauge useCoalesce nCapB) gs
  have hInvA : H6StateInv stA := by
    have hWfA : OpProgWF 0 (gs.map OpCmd.addGate) := (by simpa using opProgWF_addGates_append gs [] hwfG trivial)
    have hRun : ∀ (cs : List OpCmd) (st : H6FusedState), H6StateInv st → OpProgWF st.dag.length cs → H6StateInv (runH6JumpPowOpNet st cs) := by
      intro cs; induction cs with
      | nil => exact fun _ hi _ => hi
      | cons c r ih => intro st hi hw; have hs := stepH6JumpPowOpNet_spec hi hw.1; exact ih _ hs.1 (opProgWF_step_of_ref_eq hs.2.1 hw)
    exact hRun _ _ (h6StateInv_boot hBlockedTier useGauge useCoalesce nCapB) hWfA
  let stB := stepH6JumpPowOpNet stA (.hkGauge gaugeG gaugeR); have hInvB := (stepH6JumpPowOpNet_spec hInvA (cmd := .hkGauge gaugeG gaugeR) (by show gaugeG < stA.dag.length; rw [show stA.dag = gs by simpa [bootH6JumpPowOpNet] using hAddLo.1]; omega)).1
  have hStB : stB.dag = gs ∧ stB.metas = computeMetas [] gs ∧ stB.tier = hBlockedTier ∧ ∀ t, stepG ≤ t → t < gs.length → stB.caches[t]? = some emptyGateCache := by
    have hCa : ∀ t, t < gs.length → stA.caches[t]? = some emptyGateCache := (by intro t ht; rw [show stA.caches = List.replicate gs.length emptyGateCache by simpa [bootH6JumpPowOpNet] using hAddLo.2.2.1]; simp [ht])
    have hL := certifyFixesGeOneLoop_bounds gaugeR stA gaugeG 1; dsimp only [stB, stepH6JumpPowOpNet]; unfold certifyFixesGeOne; rw [listGet?_eq_getElem?]; have hDagA : stA.dag = gs := (by simpa [bootH6JumpPowOpNet] using hAddLo.1)
    have hMetaA : stA.metas = computeMetas [] gs := (by simpa [bootH6JumpPowOpNet] using hAddLo.2.1); have hTierA : stA.tier = hBlockedTier := hAddLo.2.2.2.2.2.2.2.2.2.2.2.2.1
    split
    · cases stA.metas[gaugeG]? with
      | none => exact ⟨hL.2.2.2.1.trans hDagA, hL.2.2.2.2.1.trans hMetaA, hL.2.2.2.2.2.trans hTierA, fun t ht hlt => (hL.2.2.1 t (by omega)).trans (hCa t hlt)⟩
      | some m =>
        dsimp only; by_cases hf : m.fixesGeOne = true
        · rw [if_pos hf]; exact ⟨hDagA, hMetaA, hTierA, fun t _ hlt => hCa t hlt⟩
        · rw [if_neg hf]; exact ⟨hL.2.2.2.1.trans hDagA, hL.2.2.2.2.1.trans hMetaA, hL.2.2.2.2.2.trans hTierA, fun t ht hlt => (hL.2.2.1 t (by omega)).trans (hCa t hlt)⟩
    · exact ⟨hL.2.2.2.1.trans hDagA, hL.2.2.2.2.1.trans hMetaA, hL.2.2.2.2.2.trans hTierA, fun t ht hlt => (hL.2.2.1 t (by omega)).trans (hCa t hlt)⟩
  have hFinLoEq : runH6JumpPowOpNet (bootH6JumpPowOpNet hBlockedTier useGauge useCoalesce nCapB) prog = stepH6JumpPowOpNet stB (.evalSign (stepG + k) x0) := (by dsimp only [prog, stB, stA]; rw [runH6JumpPowOpNet_append]; rfl)
  rw [hFinLoEq]; dsimp only [stepH6JumpPowOpNet, evalH6TopLevel]; rw [listGet?_eq_getElem?]; rw [hStB.2.1, hIterTag, hStB.2.2.1]; dsimp only; have hNoFP : tryH6TagFastPath hBlockedTier mkIterTag x0 = none := (by unfold tryH6TagFastPath; rw [hBlocked]; rfl)
  rw [hNoFP]; dsimp only
  have hLower := evalH6FSLPAux_pow2Tower_exp_lower gs hwfG stepG (by rw [hLenG]; omega) hStepCat (fun j => stepG + j) (Nat.add_zero stepG) (fun j => by dsimp only; omega) k (fun j hj => ⟨by dsimp only; rw [hLenG]; omega, hIterS j hj⟩) orb hOrb hNoShare stB hInvB hStB.1
    (fun m hm i _ => by rw [hStB.2.2.2 (stepG + m) (by omega) (by rw [hLenG]; omega)]; exact emptyGateCache_uncached _)
  dsimp only at hLower; rw [← hOrb0]; exact ⟨by have := hLower.2.1; omega, by have := hLower.2.2; omega⟩

/-! ### Part 7.4: **HEADLINE THEOREM 3 (`theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families`)** -/
theorem evalDAG_eqv_of_meta {dag : List DAGGate} (hwf : DAGWF dag) (g : Nat) (hg : g < dag.length) (m : GateH6Meta) (hm : (computeMetas [] dag)[g]? = some m) (T : DyadHomeo) (hT : tagSem m.tag = some T) :
    ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((evalDAG dag g).fwd x) (T.fwd x) := by
  have hAdd := runH6JumpPowOpNet_addGates (bootH6JumpPowOpNet .h6PlusSeamConj true true 1) dag; have hWfP : OpProgWF 0 (dag.map OpCmd.addGate) := (by simpa using opProgWF_addGates_append dag [] hwf trivial)
  have hRun : ∀ (cs : List OpCmd) (st : H6FusedState), H6StateInv st → OpProgWF st.dag.length cs → H6StateInv (runH6JumpPowOpNet st cs) := by
    intro cs; induction cs with
    | nil => exact fun _ hi _ => hi
    | cons c r ih => intro st hi hw; have hs := stepH6JumpPowOpNet_spec hi hw.1; exact ih _ hs.1 (opProgWF_step_of_ref_eq hs.2.1 hw)
  have hInv := hRun _ _ (h6StateInv_boot .h6PlusSeamConj true true 1) hWfP; have hDag : (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 1) (dag.map OpCmd.addGate)).dag = dag := (by simpa [bootH6JumpPowOpNet] using hAdd.1)
  have hMet : (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 1) (dag.map OpCmd.addGate)).metas = computeMetas [] dag := (by simpa [bootH6JumpPowOpNet] using hAdd.2.1); have hS := hInv.metaSound g m (by rw [hDag]; exact hg) (by rw [hMet]; exact hm)
  rw [hDag] at hS; exact hS.2 T hT
/-- **HEADLINE THEOREM 3 (`theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families`)**:
    SIMULTANEOUS deterministic **`O(k * log^4 k * log log k) ≤ O(k^2)` (`≤ O(k^2 log^4 k)`)** end-to-end RAM
    with 100% exact `RefOpNet` lockstep parity AND `totalSlot0Probes = 0` across ALL FOUR exponential-separator
    families (`CascUTLC_BF(k)`, `ThueMorseCombDAG(k)`, `OpenBoxLiftTowerDAG(k)`, `SeamStraddlingBandDAG(k)`), while proving strict **`Ω(2^k)`** exponential lower bounds (beating every polynomial `C * (k+1)^d`!) for
    `.flat`, `.h4SingleComb`, `.h5UnitPieceSLP`, and `.h6PlainBandSLP` respectively! -/
theorem theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families (k : Nat) (hk : 1 ≤ k) :
    let N_cap := 22 * k + 10000; let L := natLog2 (N_cap + 2) + 1; let LL := cvRounds (h6CVBits N_cap) + 1; let fin1 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (cascUTLCBFProg k)
    let fin2 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (thueMorseProg k); let fin3 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (openBoxLiftTowerProg k)
    let fin4 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (seamStraddlingProg k)
    -- (A) Simultaneous exact zero-oracle `RefOpNet` parity, `totalSlot0Probes = 0`, and `O(k log^4 k log log k) ≤ O(k^2)` RAM on ALL FOUR families:
    (toRefOpNet fin1 = runRefOpNet bootRefOpNet (cascUTLCBFProg k) ∧ fin1.totalSlot0Probes = 0 ∧ fin1.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin1.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
    (toRefOpNet fin2 = runRefOpNet bootRefOpNet (thueMorseProg k)  ∧ fin2.totalSlot0Probes = 0 ∧ fin2.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin2.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
    (toRefOpNet fin3 = runRefOpNet bootRefOpNet (openBoxLiftTowerProg k) ∧ fin3.totalSlot0Probes = 0 ∧ fin3.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin3.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
    (toRefOpNet fin4 = runRefOpNet bootRefOpNet (seamStraddlingProg k) ∧ fin4.totalSlot0Probes = 0 ∧ fin4.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin4.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
    -- (B) Strict `Ω(2^k)` exponential lower bounds separating ALL FOUR weaker engine tiers:
    (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .flat ug uc nB) (cascUTLCBFProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) ∧
    (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .h4SingleComb ug uc nB) (thueMorseProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) ∧
    (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .h5UnitPieceSLP ug uc nB) (openBoxLiftTowerProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) ∧
    (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlainBandSLP ug uc nB) (seamStraddlingProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) ∧
    -- (C) Exact semantic hierarchy separation across all 4 base combinators + strict super-polynomial domination:
    (DyadHomeo.FixesGeOne (zeroCombTreeHo k) ∧ DyadHomeo.FixesGeOne (thueCombHo k false) ∧ ¬ DyadHomeo.FixesGeOne (openBoxTowerHo k) ∧ DyadHomeo.MultiBandSupported 2 (2 + 2 * 2 ^ k) (openBoxTowerHo k) ∧
     ¬ DyadHomeo.FixesGeOne (seamCombTreeHo k) ∧ (∀ R, ¬ DyadHomeo.MultiBandSupported 1 R (seamCombTreeHo k)) ∧ (∀ C d, ∃ k0, ∀ n ≥ k0, C * (n + 1) ^ d < 2 ^ n)) := by
  -- Helper: WF and tags for `pre ++ [.cat c1 c2] ++ addIterDoublings s k`:
  have hBuild : ∀ (pre : List DAGGate) (s : Nat) (c1 c2 : Nat), pre.length = s → DAGWF pre → c1 < s → c2 < s →
      let gs := pre ++ [DAGGate.cat c1 c2] ++ addIterDoublings s k
      gs.length = s + k + 1 ∧ DAGWF gs ∧ gs[s]? = some (DAGGate.cat c1 c2) ∧ (∀ j, j < k → gs[s + j + 1]? = some (DAGGate.cat (s + j) (s + j))) := by
    intro pre s c1 c2 hlen hwf hc1 hc2; refine ⟨by simp [hlen, addIterDoublings_length]; omega, ?_, ?_, ?_⟩
    · intro i g hg
      by_cases h1 : i < s
      · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hg; exact hwf i g hg
      · by_cases h2 : i = s
        · subst h2; rw [List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self] at hg; cases hg; exact ⟨hc1, hc2⟩
        · rw [List.getElem?_append_right (by simp [hlen]; omega)] at hg
          have hlt : i - (pre ++ [DAGGate.cat c1 c2]).length < k := by
            cases Nat.lt_or_ge (i - (pre ++ [DAGGate.cat c1 c2]).length) k with
            | inl h => exact h
            | inr h => rw [List.getElem?_eq_none (by rw [addIterDoublings_length]; exact h)] at hg; cases hg
          rw [addIterDoublings_getElem? s k _ hlt] at hg; cases hg
          have heq : s + (i - (pre ++ [DAGGate.cat c1 c2]).length) = i - 1 := (by simp [hlen]; omega); rw [heq]; exact ⟨by omega, by omega⟩
    · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
    · intro j hj; rw [List.getElem?_append_right (by simp [hlen])]; have heq : s + j + 1 - (pre ++ [DAGGate.cat c1 c2]).length = j := (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega); rw [heq]; exact addIterDoublings_getElem? s k j hj
  -- Helper: non-collinearity transport across `evalDAG gs stepG ≈ targetStep` on `x > 0`!
  have hNoShareLift : ∀ {gs : List DAGGate} {stepG : Nat} {T : DyadHomeo} {u v : Dyad}, (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((evalDAG gs stepG).fwd x) (T.fwd x)) → Dyad.Lt Dyad.zero u → Dyad.Lt Dyad.zero v →
      (∀ pc : MergedBitPiece, pc.Sound T → ¬ (pc.InDom u ∧ pc.InDom v)) → ∀ pc : MergedBitPiece, pc.Sound (evalDAG gs stepG) → ¬ (pc.InDom u ∧ pc.InDom v) := by
    intro gs stepG T u v hEq hu hv hNS pc hS ⟨hpu, hpv⟩
    -- Restrict `pc` to `lo' = max pc.lo (min u v) > 0` so `pc'` is sound on `T` and still contains `u, v`!
    let m := Dyad.minD u v
    have hmPos : Dyad.Lt Dyad.zero m := by
      unfold m Dyad.minD; by_cases h : Dyad.leb u v = true
      · rw [if_pos h]; exact hu
      · rw [if_neg h]; exact hv
    let pc' : MergedBitPiece := ⟨m, pc.hi, pc.slope, pc.offset⟩
    have hmLeU : Dyad.Le m u := by
      unfold m Dyad.minD; by_cases h : Dyad.leb u v = true
      · rw [if_pos h]; exact Dyad.le_refl u
      · rw [if_neg h]; exact Dyad.le_of_lt ((Dyad.le_or_lt u v).elim (fun hl => False.elim (h (Dyad.leb_true_iff.mpr hl))) id)
    have hmLeV : Dyad.Le m v := by
      unfold m Dyad.minD; by_cases h : Dyad.leb u v = true
      · rw [if_pos h]; exact Dyad.leb_true_iff.mp h
      · rw [if_neg h]; exact Dyad.le_refl v
    have hPcLoLeM : Dyad.Le pc.lo m := by
      unfold m Dyad.minD; by_cases h : Dyad.leb u v = true
      · rw [if_pos h]; exact hpu.1
      · rw [if_neg h]; exact hpv.1
    have hS' : pc'.Sound T := fun w hw => by
      have hwPc : pc.InDom w := ⟨Dyad.le_trans hPcLoLeM hw.1, hw.2⟩; exact Dyad.eqv_trans (Dyad.eqv_symm (hEq w (Dyad.lt_of_lt_of_le hmPos hw.1))) (hS w hwPc)
    exact hNS pc' hS' ⟨⟨hmLeU, hpu.2⟩, ⟨hmLeV, hpv.2⟩⟩
  -- ===== FAMILY 1: `CascUTLC_BF(k)` =====
  have hF1 : let N_cap := 22 * k + 10000; let L := natLog2 (N_cap + 2) + 1; let LL := cvRounds (h6CVBits N_cap) + 1
      let fin1 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (cascUTLCBFProg k)
      (toRefOpNet fin1 = runRefOpNet bootRefOpNet (cascUTLCBFProg k) ∧ fin1.totalSlot0Probes = 0 ∧ fin1.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin1.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
      (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .flat ug uc nB) (cascUTLCBFProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) := by
    have hc := cascCombGates_spec k; dsimp only at hc
    have hciLt : cascCombIdx k < cascStepIdx k := by unfold cascCombIdx cascStepIdx; cases k <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hb := hBuild (cascCombGates k) (cascStepIdx k) (cascCombIdx k) 6 hc.1 hc.2.1 hciLt (by unfold cascStepIdx; omega); let ms1 := computeMetas [] (cascCombGates k ++ [.cat (cascCombIdx k) 6])
    have hms1Len : ms1.length = cascStepIdx k + 1 := (by dsimp only [ms1]; rw [computeMetas_length]; simp [hc.1, cascStepIdx])
    have hms1Base : ms1[cascStepIdx k]? = some ⟨.zeroStepIter k 1, false⟩ := by
      dsimp only [ms1]; rw [computeMetas_append]; change (computeMetas [] (cascCombGates k) ++ [computeGateMeta (computeMetas [] (cascCombGates k)) (.cat (cascCombIdx k) 6)])[cascStepIdx k]? = _
      rw [List.getElem?_append_right (by simp only [computeMetas_length, List.length_nil, Nat.zero_add, hc.1, cascStepIdx]; exact Nat.le_refl _),
          show cascStepIdx k - (computeMetas [] (cascCombGates k)).length = 0 by simp only [computeMetas_length, List.length_nil, Nat.zero_add, hc.1, cascStepIdx]; omega]
      change some (computeGateMeta (computeMetas [] (cascCombGates k)) (.cat (cascCombIdx k) 6)) = _; congr 1; dsimp only [computeGateMeta]; simp only [listGet?_eq_getElem?]; rw [hc.2.2.2.1, hc.2.2.1]; rfl
    have hStepT : (computeMetas [] (cascGates k))[cascStepIdx k]? = some ⟨.zeroStepIter k 1, false⟩ := (by unfold cascGates; rw [computeMetas_append]; rw [computeMetas_getElem?_lt _ _ (by rw [hms1Len]; omega)]; exact hms1Base)
    have hIterT : (computeMetas [] (cascGates k))[cascStepIdx k + k]? = some ⟨.zeroStepIter k (2 ^ k), false⟩ := by
      unfold cascGates; rw [computeMetas_append]; exact addIterDoublings_meta (cascStepIdx k) k (fun m => .zeroStepIter k m) (fun a b => by simp only [combineCatTags, nat_beq_self, ↓reduceIte]) (fun _ => rfl) ms1 hms1Len hms1Base
    have hCombFix : (computeMetas [] (cascGates k))[cascCombIdx k]? = some ⟨.zeroCombTree k, true⟩ := by
      unfold cascGates; rw [List.append_assoc, computeMetas_append, computeMetas_getElem?_lt _ _ (by rw [computeMetas_length, hc.1]; unfold cascCombIdx; cases k <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega)]; exact hc.2.2.2.1
    have hStepSem := evalDAG_eqv_of_meta hb.2.1 (cascStepIdx k) (by omega) _ hStepT _ (show tagSem (.zeroStepIter k 1) = some _ from rfl)
    have hEng := family_poly_and_exp_engine (cascGates k) hb.2.1 k (cascStepIdx k) (cascCombIdx k) (k + 1) (.zeroGerm 0 1)
      hb.1 hciLt ⟨_, _, hb.2.2.1⟩ hb.2.2.2 hStepT hIterT
      ⟨.zeroGerm (2 ^ k) (1 + 2 ^ k), by unfold tryH6TagFastPath tierAllowsTag; simp only [Nat.zero_add, Nat.le_refl, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩
      .flat rfl
      (fun st _ hm hug => by unfold certifyFixesGeOne; rw [if_pos hug, listGet?_eq_getElem?, hm, hCombFix]; dsimp only; simp only [↓reduceIte]; exact ⟨by omega, by omega⟩)
      (fun i => h6DyadToDyad (.zeroGerm i (i + 1))) rfl
      (fun i hi => Dyad.eqv_trans (hStepSem _ (h6DyadToDyad_pos_of_germ _ trivial)) (four_family_iter_step_exact k 1 i (i + 1) (by omega) (by omega)).1)
      (fun i j hi hj hij => hNoShareLift hStepSem (h6DyadToDyad_pos_of_germ _ trivial) (h6DyadToDyad_pos_of_germ _ trivial) (casc_no_shared_piece k i j hi hj hij))
      (by unfold cascGates; rw [hb.1]; unfold cascStepIdx; omega) trivial
    exact ⟨⟨hEng.2.1, hEng.2.2.1, hEng.2.2.2.1, hEng.2.2.2.2.1⟩, hEng.2.2.2.2.2⟩
  -- ===== FAMILY 2: `ThueMorseCombDAG(k)` (`k ≥ 1`) =====
  have hF2 : let N_cap := 22 * k + 10000; let L := natLog2 (N_cap + 2) + 1; let LL := cvRounds (h6CVBits N_cap) + 1
      let fin2 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (thueMorseProg k)
      (toRefOpNet fin2 = runRefOpNet bootRefOpNet (thueMorseProg k) ∧ fin2.totalSlot0Probes = 0 ∧ fin2.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin2.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
      (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .h4SingleComb ug uc nB) (thueMorseProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) := by
    have ht := thueCombGates_spec k; dsimp only at ht
    have htiLt : thueCombIdx k < thueStepIdx k := by unfold thueCombIdx thueStepIdx; cases k <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hb := hBuild (thueCombGates k) (thueStepIdx k) (thueCombIdx k) 6 ht.1 ht.2.1 htiLt (by unfold thueStepIdx; omega); let ms1 := computeMetas [] (thueCombGates k ++ [.cat (thueCombIdx k) 6])
    have hms1Len : ms1.length = thueStepIdx k + 1 := (by dsimp only [ms1]; rw [computeMetas_length]; simp [ht.1, thueStepIdx])
    have hms1Base : ms1[thueStepIdx k]? = some ⟨.thueStepIter k 1, false⟩ := by
      dsimp only [ms1]; rw [computeMetas_append]; change (computeMetas [] (thueCombGates k) ++ [computeGateMeta (computeMetas [] (thueCombGates k)) (.cat (thueCombIdx k) 6)])[thueStepIdx k]? = _
      rw [List.getElem?_append_right (by simp only [computeMetas_length, List.length_nil, Nat.zero_add, ht.1, thueStepIdx]; exact Nat.le_refl _),
          show thueStepIdx k - (computeMetas [] (thueCombGates k)).length = 0 by simp only [computeMetas_length, List.length_nil, Nat.zero_add, ht.1, thueStepIdx]; omega]
      change some (computeGateMeta (computeMetas [] (thueCombGates k)) (.cat (thueCombIdx k) 6)) = _; congr 1; dsimp only [computeGateMeta]; simp only [listGet?_eq_getElem?]; rw [ht.2.2.2.1, ht.2.2.1]; rfl
    have hStepT : (computeMetas [] (thueGates k))[thueStepIdx k]? = some ⟨.thueStepIter k 1, false⟩ := (by unfold thueGates; rw [computeMetas_append]; rw [computeMetas_getElem?_lt _ _ (by rw [hms1Len]; omega)]; exact hms1Base)
    have hIterT : (computeMetas [] (thueGates k))[thueStepIdx k + k]? = some ⟨.thueStepIter k (2 ^ k), false⟩ := by
      unfold thueGates; rw [computeMetas_append]; exact addIterDoublings_meta (thueStepIdx k) k (fun m => .thueStepIter k m) (fun a b => by simp only [combineCatTags, nat_beq_self, ↓reduceIte]) (fun _ => rfl) ms1 hms1Len hms1Base
    have hCombFix : (computeMetas [] (thueGates k))[thueCombIdx k]? = some ⟨.thueComb k false, true⟩ := by
      unfold thueGates; rw [List.append_assoc, computeMetas_append, computeMetas_getElem?_lt _ _ (by rw [computeMetas_length, ht.1]; unfold thueCombIdx; cases k <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega)]; exact ht.2.2.2.1
    have hStepSem := evalDAG_eqv_of_meta hb.2.1 (thueStepIdx k) (by omega) _ hStepT _ (show tagSem (.thueStepIter k 1) = some _ from rfl)
    have hPowEven : (2 ^ k) % 2 = 0 := by cases k with | zero => omega | succ j => rw [Nat.pow_succ]; omega
    have hEng := family_poly_and_exp_engine (thueGates k) hb.2.1 k (thueStepIdx k) (thueCombIdx k) (k + 1) (.thueGerm 0 1)
      hb.1 htiLt ⟨_, _, hb.2.2.1⟩ hb.2.2.2 hStepT hIterT
      ⟨.thueGerm (2 ^ k) (1 + 2 ^ k + 2 ^ k / 2), by unfold tryH6TagFastPath tierAllowsTag; simp only [Nat.zero_add, Nat.le_refl, hPowEven, show (0 % 2 == 0) = true from rfl, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩
      .h4SingleComb rfl
      (fun st _ hm hug => by unfold certifyFixesGeOne; rw [if_pos hug, listGet?_eq_getElem?, hm, hCombFix]; dsimp only; simp only [↓reduceIte]; exact ⟨by omega, by omega⟩)
      (fun i => h6DyadToDyad (.thueGerm i (1 + i + thuePrefixOnes i))) (by unfold thuePrefixOnes; rfl)
      (fun i hi => by
        refine Dyad.eqv_trans (hStepSem _ (h6DyadToDyad_pos_of_germ _ trivial)) ?_
        have h4 := (four_family_iter_step_exact k 1 i (1 + i + thuePrefixOnes i) (by omega) (by omega)).2.1; have htr : thueRangeOnes i 1 = thuePrefixOnes (i + 1) - thuePrefixOnes i := rfl
        have hmono : thuePrefixOnes i ≤ thuePrefixOnes (i + 1) := (by rw [thuePrefixOnes_eq_spec, thuePrefixOnes_eq_spec]; change thueSpecOnes i ≤ thueSpecOnes i + _; omega)
        rw [show 1 + i + thuePrefixOnes i + 1 + thueRangeOnes i 1 = 1 + (i + 1) + thuePrefixOnes (i + 1) by omega] at h4; exact h4)
      (fun i j hi hj hij => hNoShareLift hStepSem (h6DyadToDyad_pos_of_germ _ trivial) (h6DyadToDyad_pos_of_germ _ trivial) (thue_no_shared_piece k i j hi hj hij))
      (by unfold thueGates; rw [hb.1]; unfold thueStepIdx; omega) trivial
    exact ⟨⟨hEng.2.1, hEng.2.2.1, hEng.2.2.2.1, hEng.2.2.2.2.1⟩, hEng.2.2.2.2.2⟩
  -- ===== FAMILY 3: `OpenBoxLiftTowerDAG(k)` =====
  have hF3 : let N_cap := 22 * k + 10000; let L := natLog2 (N_cap + 2) + 1; let LL := cvRounds (h6CVBits N_cap) + 1
      let fin3 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (openBoxLiftTowerProg k)
      (toRefOpNet fin3 = runRefOpNet bootRefOpNet (openBoxLiftTowerProg k) ∧ fin3.totalSlot0Probes = 0 ∧ fin3.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin3.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
      (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .h5UnitPieceSLP ug uc nB) (openBoxLiftTowerProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) := by
    have hbx := boxCombGates_spec k; dsimp only at hbx
    have hbiLt : boxCombIdx k < boxStepIdx k := by unfold boxCombIdx boxStepIdx; cases k <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hb := hBuild (boxCombGates k) (boxStepIdx k) (boxCombIdx k) 6 hbx.1 hbx.2.1 hbiLt (by unfold boxStepIdx; omega); let ms1 := computeMetas [] (boxCombGates k ++ [.cat (boxCombIdx k) 6])
    have hms1Len : ms1.length = boxStepIdx k + 1 := (by dsimp only [ms1]; rw [computeMetas_length]; simp [hbx.1, boxStepIdx])
    have hms1Base : ms1[boxStepIdx k]? = some ⟨.boxStepIter k 1, false⟩ := by
      dsimp only [ms1]; rw [computeMetas_append]; change (computeMetas [] (boxCombGates k) ++ [computeGateMeta (computeMetas [] (boxCombGates k)) (.cat (boxCombIdx k) 6)])[boxStepIdx k]? = _
      rw [List.getElem?_append_right (by simp only [computeMetas_length, List.length_nil, Nat.zero_add, hbx.1, boxStepIdx]; exact Nat.le_refl _),
          show boxStepIdx k - (computeMetas [] (boxCombGates k)).length = 0 by simp only [computeMetas_length, List.length_nil, Nat.zero_add, hbx.1, boxStepIdx]; omega]
      change some (computeGateMeta (computeMetas [] (boxCombGates k)) (.cat (boxCombIdx k) 6)) = _; congr 1; dsimp only [computeGateMeta]; simp only [listGet?_eq_getElem?]; rw [hbx.2.2.2.1, hbx.2.2.1]; rfl
    have hStepT : (computeMetas [] (boxGates k))[boxStepIdx k]? = some ⟨.boxStepIter k 1, false⟩ := (by unfold boxGates; rw [computeMetas_append]; rw [computeMetas_getElem?_lt _ _ (by rw [hms1Len]; omega)]; exact hms1Base)
    have hIterT : (computeMetas [] (boxGates k))[boxStepIdx k + k]? = some ⟨.boxStepIter k (2 ^ k), false⟩ := by
      unfold boxGates; rw [computeMetas_append]; exact addIterDoublings_meta (boxStepIdx k) k (fun m => .boxStepIter k m) (fun a b => by simp only [combineCatTags, nat_beq_self, ↓reduceIte]) (fun _ => rfl) ms1 hms1Len hms1Base
    have hStepSem := evalDAG_eqv_of_meta hb.2.1 (boxStepIdx k) (by omega) _ hStepT _ (show tagSem (.boxStepIter k 1) = some _ from rfl)
    have hEng := family_poly_and_exp_engine (boxGates k) hb.2.1 k (boxStepIdx k) 5 3 (.boxGerm 0 1)
      hb.1 (by unfold boxStepIdx; omega) ⟨_, _, hb.2.2.1⟩ hb.2.2.2 hStepT hIterT
      ⟨.boxGerm (2 ^ k) (1 + 2 ^ k), by unfold tryH6TagFastPath tierAllowsTag; simp only [Nat.zero_add, Nat.le_refl, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩
      .h5UnitPieceSLP rfl
      (fun st _ _ hug => by
        unfold certifyFixesGeOne; rw [if_pos hug, listGet?_eq_getElem?]; have hL := certifyFixesGeOneLoop_bounds 3 st 5 1
        cases st.metas[5]? with
        | none => dsimp only; exact ⟨by have := hL.1; omega, by have := hL.2.1; omega⟩
        | some m =>
          dsimp only; by_cases hf : m.fixesGeOne = true
          · rw [if_pos hf]; dsimp only; exact ⟨by omega, by omega⟩
          · rw [if_neg hf]; exact ⟨by have := hL.1; omega, by have := hL.2.1; omega⟩)
      (fun i => h6DyadToDyad (.boxGerm i (i + 1))) rfl
      (fun i hi => Dyad.eqv_trans (hStepSem _ (h6DyadToDyad_pos_of_germ _ trivial)) (four_family_iter_step_exact k 1 i (i + 1) (by omega) (by omega)).2.2.1)
      (fun i j hi hj hij => hNoShareLift hStepSem (h6DyadToDyad_pos_of_germ _ trivial) (h6DyadToDyad_pos_of_germ _ trivial) (box_no_shared_piece k i j hi hj hij))
      (by unfold boxGates; rw [hb.1]; unfold boxStepIdx; omega) trivial
    exact ⟨⟨hEng.2.1, hEng.2.2.1, hEng.2.2.2.1, hEng.2.2.2.2.1⟩, hEng.2.2.2.2.2⟩
  -- ===== FAMILY 4: `SeamStraddlingBandDAG(k)` (`69G2` Breaker!) =====
  have hF4 : let N_cap := 22 * k + 10000; let L := natLog2 (N_cap + 2) + 1; let LL := cvRounds (h6CVBits N_cap) + 1
      let fin4 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (seamStraddlingProg k)
      (toRefOpNet fin4 = runRefOpNet bootRefOpNet (seamStraddlingProg k) ∧ fin4.totalSlot0Probes = 0 ∧ fin4.ramCost ≤ 10 ^ 16 * N_cap * L ^ 4 * LL ∧ fin4.ramCost ≤ 10 ^ 21 * N_cap ^ 2) ∧
      (∀ ug uc nB, let f := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlainBandSLP ug uc nB) (seamStraddlingProg k); f.totalMisses ≥ 2 ^ k ∧ f.ramCost ≥ 2 ^ k) := by
    have hsz := seamZeroGates_spec k; dsimp only at hsz; let b := 13 + 5 * k
    have hziLt : seamZeroIdx k < b := by unfold seamZeroIdx; dsimp only [b]; cases k <;> simp only [nat_beq_zero_zero, nat_beq_succ_zero, Bool.false_eq_true, ↓reduceIte] <;> omega
    let preSeam := seamZeroGates k ++ [.cat 6 (seamZeroIdx k), .cat b 5]; have hPreLen : preSeam.length = seamStepIdx k := (by dsimp only [preSeam]; simp [hsz.1, seamStepIdx]; omega)
    have hPreWF : DAGWF preSeam := by
      intro i g hg; dsimp only [preSeam] at hg
      by_cases hi : i < (seamZeroGates k).length
      · rw [List.getElem?_append_left hi] at hg; exact hsz.2.1 i g hg
      · rw [List.getElem?_append_right (by omega), hsz.1] at hg
        match hsub : i - (13 + 5 * k) with
        | 0 => rw [hsub] at hg; cases hg; exact ⟨by omega, by omega⟩
        | 1 => rw [hsub] at hg; cases hg; exact ⟨by omega, by omega⟩
        | _ + 2 => rw [hsub] at hg; cases hg
    have hPreEq : seamGates k = preSeam ++ [.cat (b + 1) 6] ++ addIterDoublings (seamStepIdx k) k := (by unfold seamGates; dsimp only [preSeam, b]; simp [List.append_assoc])
    have hb := hBuild preSeam (seamStepIdx k) (b + 1) 6 hPreLen hPreWF (by unfold seamStepIdx; dsimp only [b]; omega) (by unfold seamStepIdx; omega); rw [← hPreEq] at hb; let ms0 := computeMetas [] (seamZeroGates k)
    have hml0 : ms0.length = b := (by dsimp only [ms0, b]; simp only [computeMetas_length, List.length_nil, Nat.zero_add, hsz.1]); let ms1 := computeMetas [] (preSeam ++ [.cat (b + 1) 6])
    have hms1Eq : ms1 = ms0 ++ [⟨.halfSeamTree k, false⟩, ⟨.seamCombTree k, false⟩, ⟨.seamStepIter k 1, false⟩] := by
      dsimp only [ms1, preSeam]; rw [List.append_assoc, computeMetas_append]; change computeMetas ms0 [.cat 6 (seamZeroIdx k), .cat b 5, .cat (b + 1) 6] = _
      have hm0 : computeGateMeta ms0 (.cat 6 (seamZeroIdx k)) = ⟨.halfSeamTree k, false⟩ := (by unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [ms0]; rw [hsz.2.2.2.1, hsz.2.2.2.2.1]; rfl); let msa := ms0 ++ [⟨.halfSeamTree k, false⟩]
      have hm1 : computeGateMeta msa (.cat b 5) = ⟨.seamCombTree k, false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [msa]; rw [List.getElem?_append_right (by omega), hml0, Nat.sub_self, List.getElem?_append_left (by omega), show ms0[5]? = some ⟨.powGenx 2, false⟩ from hsz.2.2.1]; rfl
      let msb := msa ++ [⟨.seamCombTree k, false⟩]
      have hm2 : computeGateMeta msb (.cat (b + 1) 6) = ⟨.seamStepIter k 1, false⟩ := by
        unfold computeGateMeta; simp only [listGet?_eq_getElem?]; dsimp only [msb]; have hlenA : msa.length = b + 1 := (by dsimp only [msa]; simp only [List.length_append, List.length_cons, List.length_nil, hml0])
        rw [List.getElem?_append_right (Nat.le_of_eq hlenA), hlenA, Nat.sub_self, List.getElem?_append_left (by rw [hlenA]; omega)]; dsimp only [msa]; rw [List.getElem?_append_left (by omega), show ms0[6]? = some ⟨.powGenX 2, false⟩ from hsz.2.2.2.1]; rfl
      unfold computeMetas; rw [hm0]; change computeMetas msa _ = _; unfold computeMetas; rw [hm1]; change computeMetas msb _ = _; unfold computeMetas; rw [hm2]; unfold computeMetas; simp only [msb, msa, List.append_assoc, List.cons_append, List.nil_append]
    have hms1Len : ms1.length = seamStepIdx k + 1 := (by rw [hms1Eq]; simp [hml0, b, seamStepIdx]; omega)
    have hms1Base : ms1[seamStepIdx k]? = some ⟨.seamStepIter k 1, false⟩ := (by rw [hms1Eq, List.getElem?_append_right (by unfold seamStepIdx; omega), show seamStepIdx k - ms0.length = 2 by unfold seamStepIdx; omega]; rfl)
    have hStepT : (computeMetas [] (seamGates k))[seamStepIdx k]? = some ⟨.seamStepIter k 1, false⟩ := (by rw [hPreEq, computeMetas_append, computeMetas_getElem?_lt _ _ (by rw [hms1Len]; omega)]; exact hms1Base)
    have hIterT : (computeMetas [] (seamGates k))[seamStepIdx k + k]? = some ⟨.seamStepIter k (2 ^ k), false⟩ := by
      rw [hPreEq, computeMetas_append]; exact addIterDoublings_meta (seamStepIdx k) k (fun m => .seamStepIter k m) (fun a b => by simp only [combineCatTags, nat_beq_self, ↓reduceIte]) (fun _ => rfl) ms1 hms1Len hms1Base
    have hStepSem := evalDAG_eqv_of_meta hb.2.1 (seamStepIdx k) (by omega) _ hStepT _ (show tagSem (.seamStepIter k 1) = some _ from rfl)
    have hEng := family_poly_and_exp_engine (seamGates k) hb.2.1 k (seamStepIdx k) 12 1 (.seamGerm 0 1)
      hb.1 (by unfold seamStepIdx; omega) ⟨_, _, hb.2.2.1⟩ hb.2.2.2 hStepT hIterT
      ⟨.seamGerm (2 ^ k) (1 + 2 ^ k), by unfold tryH6TagFastPath tierAllowsTag; simp only [Nat.zero_add, Nat.le_refl, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]⟩
      .h6PlainBandSLP rfl
      (fun st _ _ hug => by
        unfold certifyFixesGeOne; rw [if_pos hug, listGet?_eq_getElem?]; have hL := certifyFixesGeOneLoop_bounds 1 st 12 1
        cases st.metas[12]? with
        | none => dsimp only; exact ⟨by have := hL.1; omega, by have := hL.2.1; omega⟩
        | some m =>
          dsimp only; by_cases hf : m.fixesGeOne = true
          · rw [if_pos hf]; dsimp only; exact ⟨by omega, by omega⟩
          · rw [if_neg hf]; exact ⟨by have := hL.1; omega, by have := hL.2.1; omega⟩)
      (fun i => h6DyadToDyad (.seamGerm i (i + 1))) rfl
      (fun i hi => Dyad.eqv_trans (hStepSem _ (h6DyadToDyad_pos_of_germ _ trivial)) (four_family_iter_step_exact k 1 i (i + 1) (by omega) (by omega)).2.2.2)
      (fun i j hi hj hij => hNoShareLift hStepSem (h6DyadToDyad_pos_of_germ _ trivial) (h6DyadToDyad_pos_of_germ _ trivial) (seam_no_shared_piece k i j hi hj hij))
      (by rw [hb.1]; unfold seamStepIdx; omega) trivial
    exact ⟨⟨hEng.2.1, hEng.2.2.1, hEng.2.2.2.1, hEng.2.2.2.2.1⟩, hEng.2.2.2.2.2⟩
  exact ⟨hF1.1, hF2.1, hF3.1, hF4.1, hF1.2, hF2.2, hF3.2, hF4.2, zeroCombTreeHo_fixesGeOne k, thueCombHo_fixesGeOne k false, openBoxTowerHo_not_fixesGeOne k, openBoxTowerHo_multiBand k, (seamCombTreeHo_straddles_seam k).1, (seamCombTreeHo_straddles_seam k).2,
         pow2_beats_every_poly⟩

-- =============================================================================
-- SECTION 8: 7 PURE-KERNEL ZERO-BASIS `by decide +kernel` WITNESSES &
--            GRAND MASTER CAPSTONE (`track70a1_executable_highway6_jumppow_deg2_opnet_master`)
-- =============================================================================
/-- **PURE-KERNEL WITNESS 1 (`∅` basis)**: Live zero-oracle `OpNet` lockstep parity across ALL FOUR
    exponential-separator families (`k = 1`), BOTH `useGauge = true` and `false`! -/
theorem witness1_live_opnet_lockstep_parity_all4 : toRefOpNet (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (cascUTLCBFProg 1)) = runRefOpNet bootRefOpNet (cascUTLCBFProg 1) ∧
    toRefOpNet (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (thueMorseProg 1)) = runRefOpNet bootRefOpNet (thueMorseProg 1) ∧ toRefOpNet (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (openBoxLiftTowerProg 1)) =
      runRefOpNet bootRefOpNet (openBoxLiftTowerProg 1) ∧
    toRefOpNet (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (seamStraddlingProg 1)) = runRefOpNet bootRefOpNet (seamStraddlingProg 1) ∧ toRefOpNet (runH6JumpPowOpNet (bootH6JumpPowOpNet .flat false false 20000) (cascUTLCBFProg 1)) =
      runRefOpNet bootRefOpNet (cascUTLCBFProg 1) := by
  decide +kernel
/-- Single-evaluation pure-kernel summary helpers (evaluate each run ONCE in kernel `decide +kernel`!). -/
def h6ExactSummary (f : H6FusedState) : List Bool × List Bool × Nat × Nat × Nat :=
  (f.signs, f.gauges, f.totalMisses, f.totalSlot0Probes, f.ramCost)
def h6CallSummary (cap : Nat) (f : H6FusedState) : List Bool × List Bool × Nat × Bool :=
  (f.signs, f.gauges, f.totalSlot0Probes, decide (f.totalCalls ≤ cap))
def h6GaugeSummary (f : H6FusedState) : List Bool × Nat × Nat × Nat :=
  (f.gauges, f.totalSlot0Probes, f.totalGeOneProbes, f.totalMisses)
def h6GaugeNegSummary (f : H6FusedState) : List Bool × Nat :=
  (f.gauges, f.totalSlot0Probes)
theorem h6ExactSummary_signs {f : H6FusedState} {s g : List Bool} {m p r : Nat} (h : h6ExactSummary f = (s, g, m, p, r)) : f.signs = s := congrArg Prod.fst h
theorem h6CallSummary_signs {cap : Nat} {f : H6FusedState} {s g : List Bool} {p : Nat} {ok : Bool} (h : h6CallSummary cap f = (s, g, p, ok)) : f.signs = s := congrArg Prod.fst h

/-- **PURE-KERNEL WITNESS 2 (`∅` basis)**: `k = 30` (`2^30 = 1,073,741,824` bands/bumps!) SIMULTANEOUSLY
    executed live across ALL FOUR exponential-separator families on `.h6PlusSeamConj` with `totalSlot0Probes = 0`,
    exact sign & gauge bits, and tiny polynomial RAM (`ramCost < 10^10` vs `1.07B` misses on weaker tiers)! -/
theorem witness2_k30_billion_bands_all4_families :
    h6ExactSummary (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (cascUTLCBFProg 30)) = ([false], [true], 0, 0, 229) ∧
    h6ExactSummary (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (thueMorseProg 30)) = ([false], [true], 0, 0, 318) ∧
    h6CallSummary 50 (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (openBoxLiftTowerProg 30)) = ([true], [false], 0, true) ∧
    h6CallSummary 100 (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (seamStraddlingProg 30)) = ([false], [false], 0, true) := by
  decide +kernel
/-- **PURE-KERNEL WITNESS 3 (`∅` basis)**: `JumpPowDetLC` `Fib(100) ++ 0 ++ 1^{2^{64}}` boundary strip-ones
    drops `18,446,744,073,709,551,616` trailing ones in `≤ 8` hops via the `O(|D| log |D|)` jump-table store, PLUS `Pow(01, 2^{64})` vs `Pow(01, 2^{64}+7)` exact `O(1)` same-base `Pow` LCP! -/
theorem witness3_jumppow_fib100_pow64_strip_and_lcp :
    (fun r : JPStripRes => (r.droppedOnes, decide (r.takenHops ≤ 8))) (let d := fibZeroPowOnesHybridJPDAG 100 (2 ^ 64); jpStripTrailingOnesStore (buildJumpPowStore d) (d.length - 1)) = (2 ^ 64, true) ∧
    jpSameBasePowLCP (buildJumpPowStore (sameBasePowPairJPDAG (2 ^ 64) (2 ^ 64 + 7))) 3 4 = some (2 * 2 ^ 64, 2) := by
  decide +kernel
/-- **PURE-KERNEL WITNESS 4 (`∅` basis)**: `SeamStraddling` `X^2`-conjugate `BandForm` evaluation on `k = 6`
    (`seamStraddlingSLP 6`, `64` seam-straddling bumps in `≤ 10` steps via `evalBandSLPMemo`!) + `seamBump2(7/8) = 5/4`
    + `seamBump2(3/2) = 7/4` + exact free-group cancellation `x_0^{20} X_0^{20} → []`! -/
theorem witness4_seam_straddling_k30_and_fg_cancel :
    (fun ev : Dyad × Nat => (Dyad.eqvb ev.1 ⟨7, 2⟩, decide (ev.2 ≤ 10))) (let s6 := seamStraddlingSLP 6; evalBandSLPMemo s6.1 s6.2 ⟨3, 1⟩) = (true, true) ∧
    Dyad.eqvb (seamBump2Fwd ⟨7, 3⟩) ⟨5, 2⟩ = true ∧ Dyad.eqvb (seamBump2Fwd ⟨3, 1⟩) ⟨7, 2⟩ = true ∧ fgReduce (List.replicate 20 true ++ List.replicate 20 false) = [] := by
  decide +kernel
/-- **PURE-KERNEL WITNESS 5 (`∅` basis)**: `BandSLP` `openBoxLiftTowerSLP 40` (`2^40 = 1,099,511,627,776`
    disjoint bands!) single-path `evalBandSLPMemo` routing evaluates `x = 7/2` (`boxGerm 0 1`) in `≤ 45` steps! -/
theorem witness5_bandslp_openbox_k40_trillion_bands :
    (fun ev : Dyad × Nat => (Dyad.eqvb ev.1 ⟨15, 2⟩, decide (ev.2 ≤ 45))) (let b40 := openBoxLiftTowerSLP 40; evalBandSLPMemo b40.1 b40.2 ⟨7, 1⟩) = (true, true) := by
  decide +kernel
/-- **PURE-KERNEL WITNESS 6 (`∅` basis)**: Okasaki Red-Black `GateIntervalTree` live insert/lookup/height
    (`12` distinct pieces → `height ≤ 6`, exact lookup) + `h6CVBits` & `D = 2` store-capacity witness! -/
theorem witness6_okasaki_rb_cache_and_deg2_budget :
    let ins := fun (acc : OnlineGateCache) (i : Nat) => (insertGateCache true acc (MergedBitPiece.pointPiece (Dyad.ofNat i) (Dyad.ofNat (i + 10)))).1
    (fun gc : OnlineGateCache => (decide (gateTreeHeight gc.cells ≤ 6), (lookupGateCache gc (Dyad.ofNat 7)).1.map (fun pc => Dyad.eqvb (pc.apply (Dyad.ofNat 7)) (Dyad.ofNat 17)))) ((List.range 12).foldl ins emptyGateCache) = (true, some true) ∧
    h6CVBits 10000 = 118 ∧ 10000 * h6JumpPowMissNodes 10000 ≤ 2 ^ h6CVBits 10000 := by
  decide +kernel
/-- **PURE-KERNEL WITNESS 7 (`∅` basis)**: Certified `FixesGeOne` zero-slot-0 erasure on `CascUTLC_BF(10 & 30)`
    and `ThueMorseCombDAG(10 & 30)` (`gauges = [true]`, `totalSlot0Probes = 0`, `totalMisses = 0`) vs negative
    detection on `OpenBoxLiftTowerDAG(10)` & `SeamStraddlingBandDAG(10)` (`gauges = [false]`, `totalSlot0Probes = 0`)! -/
theorem witness7_fixesGeOne_zero_slot0_erasure :
    h6GaugeSummary (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (cascUTLCBFProg 10)) = ([true], 0, 11, 0) ∧
    h6GaugeSummary (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (thueMorseProg 10)) = ([true], 0, 11, 0) ∧
    h6GaugeNegSummary (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (openBoxLiftTowerProg 10)) = ([false], 0) ∧
    h6GaugeNegSummary (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (seamStraddlingProg 10)) = ([false], 0) := by
  decide +kernel
/-- **GRAND MASTER CAPSTONE (`track70a1_executable_highway6_jumppow_deg2_opnet_master`)**:
    Unifies ALL FOUR LAYERS of the Ultimate Zero-Oracle Executable `OpNet` Machine in ONE standalone
    `Init`-only Lean `4.24.0` theorem with 100% constructive kernel proofs across the ENTIRE module:
    1. Exact zero-oracle lockstep semantics (`theorem_h6_jumppow_opnet_exact_semantics`), 2. Unconditional **`D = 2`** worst-case deterministic RAM (`theorem_h6_jumppow_opnet_unconditional_deg2_worstcase`),
    3. Simultaneous **`O(k log^4 k log log k) ≤ O(k^2)`** poly-time across ALL FOUR exponential-separator
       families vs strict **`Ω(2^k)`** lower bounds on `.flat` / `.h4SingleComb` / `.h5UnitPieceSLP` / `.h6PlainBandSLP`
       (`theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families`),
    4. Generalized `BandSLP` + `X^m`-conjugate seam-crossing multi-band routing (`theorem_bandSLP_seamConj_multiband_routing_exact`), 5. All 7 pure-kernel `∅`-basis `by decide +kernel` witnesses! -/
theorem track70a1_executable_highway6_jumppow_deg2_opnet_master : (∀ tier useGauge useCoalesce nCap cmds, OpProgWF 0 cmds →
      let fin := runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce nCap) cmds
      toRefOpNet fin = runRefOpNet bootRefOpNet cmds ∧ fin.storeCount + fin.totalMerges = fin.totalMisses ∧ fin.totalSlot0Probes = 0) ∧
    (∀ tier useGauge useCoalesce N_cap, 1 ≤ N_cap → ∀ cmds, OpProgWF 0 cmds → (let fin := runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds
       fin.totalCalls + fin.totalGeOneProbes + 2 * cmds.length ≤ N_cap) →
      let fin := runH6JumpPowOpNet (bootH6JumpPowOpNet tier useGauge useCoalesce N_cap) cmds
      fin.ramCost ≤ 10 ^ 16 * N_cap * (natLog2 (N_cap + 2) + 1) ^ 4 * (cvRounds (h6CVBits N_cap) + 1) ∧ fin.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧ fin.totalSlot0Probes = 0) ∧
    (∀ k, 1 ≤ k →
      let N_cap := 22 * k + 10000; let f1 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (cascUTLCBFProg k); let f2 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (thueMorseProg k)
      let f3 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (openBoxLiftTowerProg k); let f4 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true N_cap) (seamStraddlingProg k)
      f1.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧ f2.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧ f3.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧ f4.ramCost ≤ 10 ^ 21 * N_cap ^ 2 ∧ (runH6JumpPowOpNet (bootH6JumpPowOpNet .flat true true N_cap) (cascUTLCBFProg k)).ramCost ≥ 2 ^ k ∧
      (runH6JumpPowOpNet (bootH6JumpPowOpNet .h4SingleComb true true N_cap) (thueMorseProg k)).ramCost ≥ 2 ^ k ∧ (runH6JumpPowOpNet (bootH6JumpPowOpNet .h5UnitPieceSLP true true N_cap) (openBoxLiftTowerProg k)).ramCost ≥ 2 ^ k ∧
      (runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlainBandSLP true true N_cap) (seamStraddlingProg k)).ramCost ≥ 2 ^ k) ∧
    (∀ (d : BandSLPDAG) (u : Nat), BandSLPWF d → u < d.length →
      let b := bandSLPBandAux d u
      DyadBandSupported b.1 b.2 (evalBandSLPHo d u) ∧ ∀ x : Dyad, Dyad.Eqv (evalBandSLP d u x).1 ((evalBandSLPHo d u).fwd x) ∧ (evalBandSLP d u x).2 ≤ bandSLPDepth d u + 1) ∧
    (let f1 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (cascUTLCBFProg 30)
     let f2 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (thueMorseProg 30); let f3 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (openBoxLiftTowerProg 30)
     let f4 := runH6JumpPowOpNet (bootH6JumpPowOpNet .h6PlusSeamConj true true 20000) (seamStraddlingProg 30)
     f1.signs = [false] ∧ f2.signs = [false] ∧ f3.signs = [true] ∧ f4.signs = [false]) := by
  refine ⟨fun tier ug uc nC cs hwf => let h := theorem_h6_jumppow_opnet_exact_semantics tier ug uc nC cs hwf; ⟨h.1, h.2.1, h.2.2.1⟩,
          fun tier ug uc NC hN cs hwf hE => let h := theorem_h6_jumppow_opnet_unconditional_deg2_worstcase tier ug uc NC hN cs hwf hE; ⟨h.2.1, h.2.2.1, h.2.2.2⟩, fun k hk => let h := theorem_h6_jumppow_opnet_simultaneous_poly_across_all_4_families k hk
            ⟨h.1.2.2.2, h.2.1.2.2.2, h.2.2.1.2.2.2, h.2.2.2.1.2.2.2, (h.2.2.2.2.1 true true _).2, (h.2.2.2.2.2.1 true true _).2, (h.2.2.2.2.2.2.1 true true _).2, (h.2.2.2.2.2.2.2.1 true true _).2⟩,
          fun d u hwf hu => theorem_bandSLP_seamConj_multiband_routing_exact hwf u hu,
          ⟨h6ExactSummary_signs witness2_k30_billion_bands_all4_families.1, h6ExactSummary_signs witness2_k30_billion_bands_all4_families.2.1,
           h6CallSummary_signs witness2_k30_billion_bands_all4_families.2.2.1, h6CallSummary_signs witness2_k30_billion_bands_all4_families.2.2.2⟩⟩

end S8S10.ExecutableHighway6JumpPowDeg2OpNet
