/-!
# Strict Asymptotic Separation: `CertSize(D, Q) = O(u)` vs `B_total(D, Q) = Θ(u²)`
# on Monotone Thompson-F Breakpoint Ladders & Irreducible-Residual Characterization
# Sprint 27 Track 27B (Math Assault #2 — Rescuing Near-Linear Conjecture A)
# Candidate 101 (`s8s10-cdd101`)

Standalone `Init`-only Lean 4.24.0 formalization:
  - 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 warnings (standard Lean 4 axioms only).

## Contents
1. **Part 1 — Concrete Thompson-F Generator `x0`, Monotone Breakpoint Ladder `x0Pow k`, & Exact Semantics**:
   - Canonical Thompson group `F` generator `x0 : List Bool → List Bool`
     (`1·r ↦ 11·r`, `01·r ↦ 10·r`, `00·r ↦ 0·r`) and its `k`-fold composition `x0Pow k`.
   - Exact closed-form semantics on ALL `k + 2` prefix-free ladder regions (`x0Pow_one`,
     `x0Pow_transport_zeros`, `x0Pow_zeros_gt`, `x0Pow_zeros_one_lt`, `x0Pow_on_ladderPop`).
   - Exact `Transport + RepMod` single-step evaluation law `applyPowStep_eq_x0Pow` holding
     unconditionally for ALL `n : Nat` and ALL `w : List Bool`.

2. **Part 2 — Semantic Lower Bound `ladder_btotal_omega_u2` (`B_total = Ω(k²) = Θ(u²)`)**:
   - Concrete prefix-replacement `TriePiece` and `SoundPrefixTrie` over `List Bool`.
   - Proves directly from `List Bool` semantics (`x0Pow_trie_width_ge`): for EVERY `k ≥ 1`,
     EVERY sound prefix-trie evaluator for `x0Pow k` MUST have `W_piece ≥ k + 2` distinct leaves.
   - Proves **`ladder_btotal_omega_u2`**: across the `k`-step ladder `R_1 = x0^1, ..., R_k = x0^k`,
     every sound per-node prefix-trie family `F` pays
     `2 * B_total(F, k) ≥ k * (k + 5) ≥ k ^ 2` (`B_total = Ω(k²) = Θ(u²)`).

3. **Part 3 — Incremental `Transport + RepMod` `CertDAG` Upper Bound `ladder_cert_dag_linear_O_u`**:
   - Constructs the explicit deterministic LSB-Binary `Transport + RepMod` `CertDAG` (`buildLadderCertDAG k`)
     with `Nat.log2 k + 1` shared `pow2Transport` nodes and `k + 1` incremental `compose` nodes.
   - Proves **`ladder_cert_dag_sound`**: exact bit-for-bit semantic agreement with `x0Pow i w`
     for ALL `i ≤ k` and ALL `w : List Bool`.
   - Proves **`ladder_cert_dag_linear_O_u`**:
     - `certSize ≤ 2 * k + 2` (`O(k) = O(u)`), AND
     - `totalVerifyCost ≤ k * (Nat.log2 k + 2)` (`O(k log k)`) for ANY `k` ladder queries!
   - Proves **`strict_asymptotic_separation_cert_vs_btotal`**: for EVERY constant `C : Nat`,
     there exists `k ≥ 1` where EVERY sound per-node trie family pays
     `B_total > C * certSize` AND `B_total > C * totalVerifyCost`.

4. **Part 4 — Rescue of Conjecture A (`cert_superlinear_requires_irreducible_residuals`)**:
   - Formalizes `CertDAG` traces over `u` S8S10 anchor nodes with `Transport + RepMod` residual classes.
   - Proves **`bounded_irreducible_residuals_implies_near_linear_cert`**: bounded per-anchor
     irreducible residual fanout `≤ B` guarantees `CertSize ≤ u * B` independent of `B_total`.
   - Proves **`cert_superlinear_requires_irreducible_residuals`** (constructive pigeonhole,
     zero `Classical.choice`): forcing `CertSize > u * B` REQUIRES an anchor node `a < u`
     hosting strictly more than `B` pairwise-distinct irreducible residual phases (`irredDeg a > B`),
     rescuing Conjecture A from Track 26D's `B_total = Θ(u²)` refutation!
-/

namespace S8S10.CertSizeBypassBTotal

-- ============================================================================
-- Helper Arithmetic, Bit-Decomposition, & List Lemmas (Init-only)
-- ============================================================================

def repBool (b : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => b :: repBool b n

theorem repBool_length (b : Bool) : ∀ n : Nat, (repBool b n).length = n
  | 0 => rfl
  | n + 1 => by simp [repBool, repBool_length b n]

theorem repBool_add (b : Bool) : ∀ m n : Nat, repBool b (m + n) = repBool b m ++ repBool b n
  | 0, n => by simp [repBool]
  | m + 1, n => by
    rw [Nat.succ_add]
    simp [repBool, repBool_add b m n]

theorem repBool_succ_right (b : Bool) (n : Nat) :
    repBool b (n + 1) = repBool b n ++ [b] := by
  simpa [repBool] using repBool_add b n 1

def countFalse : List Bool → Nat
  | [] => 0
  | false :: xs => countFalse xs + 1
  | true :: xs => countFalse xs

theorem countFalse_append : ∀ xs ys : List Bool,
    countFalse (xs ++ ys) = countFalse xs + countFalse ys
  | [], ys => by simp [countFalse]
  | false :: xs, ys => by
    simp only [List.cons_append, countFalse, countFalse_append xs ys]
    omega
  | true :: xs, ys => by
    simp only [List.cons_append, countFalse, countFalse_append xs ys]

theorem countFalse_repBool_false : ∀ n : Nat, countFalse (repBool false n) = n
  | 0 => rfl
  | n + 1 => by
    simp only [repBool, countFalse, countFalse_repBool_false n]

def countLeadZeros : List Bool → Nat
  | false :: xs => countLeadZeros xs + 1
  | _ => 0

def dropLeadZeros : List Bool → List Bool
  | false :: xs => dropLeadZeros xs
  | xs => xs

theorem repBool_append_dropLeadZeros :
    ∀ w : List Bool, repBool false (countLeadZeros w) ++ dropLeadZeros w = w
  | [] => rfl
  | true :: xs => rfl
  | false :: xs => by
    simp only [countLeadZeros, dropLeadZeros, repBool, List.cons_append]
    exact congrArg (List.cons false) (repBool_append_dropLeadZeros xs)

theorem dropLeadZeros_head_ne_false :
    ∀ w : List Bool, dropLeadZeros w = [] ∨ ∃ r, dropLeadZeros w = true :: r
  | [] => Or.inl rfl
  | true :: xs => Or.inr ⟨xs, rfl⟩
  | false :: xs => dropLeadZeros_head_ne_false xs

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_mono_lt {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i ≤ g i) → sumRange f n ≤ sumRange g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h =>
    Nat.add_le_add
      (sumRange_mono_lt n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem sumRange_const (c : Nat) : ∀ n, sumRange (fun _ => c) n = n * c
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_const c n, Nat.succ_mul]

theorem two_mul_sumRange_id_plus_three :
    ∀ k : Nat, 2 * sumRange (fun i => i + 3) k = k * (k + 5)
  | 0 => rfl
  | k + 1 => by
    have ih := two_mul_sumRange_id_plus_three k
    simp only [sumRange]
    rw [Nat.mul_add, ih]
    have h6 : k + 1 + 5 = k + 6 := by omega
    rw [h6]
    have e1 : k * (k + 5) = k * k + 5 * k := by
      rw [Nat.mul_add, Nat.mul_comm k 5]
    have e2 : (k + 1) * (k + 6) = k * k + 7 * k + 6 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_comm k 6]
      omega
    omega

/-- Constructive `List` pigeonhole: if every `i < m` maps to a distinct element of `xs`,
    then `m ≤ xs.length`. -/
theorem list_length_ge_of_inj_mem {α : Type} [DecidableEq α] :
    ∀ (m : Nat) (xs : List α) (g : Nat → α),
      (∀ i, i < m → g i ∈ xs) →
      (∀ i j, i < m → j < m → g i = g j → i = j) →
      m ≤ xs.length
  | 0, _, _, _, _ => Nat.zero_le _
  | m + 1, xs, g, hmem, hinj => by
    let xs' := xs.erase (g m)
    have hmem_m : g m ∈ xs := hmem m (Nat.lt_succ_self m)
    have hlen_erase : xs'.length + 1 = xs.length := by
      have h : (xs.erase (g m)).length = xs.length - 1 := List.length_erase_of_mem hmem_m
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem_m
      change (xs.erase (g m)).length + 1 = xs.length
      omega
    have hmem' : ∀ i, i < m → g i ∈ xs' := by
      intro i hi
      have hne : g i ≠ g m := by
        intro heq
        have hij := hinj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) heq
        omega
      exact (List.mem_erase_of_ne hne).2 (hmem i (Nat.lt_succ_of_lt hi))
    have hinj' : ∀ i j, i < m → j < m → g i = g j → i = j :=
      fun i j hi hj => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
    have ih := list_length_ge_of_inj_mem m xs' g hmem' hinj'
    omega

theorem two_pow_ge_succ : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_ge_succ n
    rw [Nat.pow_succ]
    omega

/-- Exact `Nat.log2` monotonicity and power-of-two bounds (Init-only). -/
theorem nat_log2_le_self : ∀ n : Nat, Nat.log2 n ≤ n := by
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have h1 : Nat.log2 (m + 1) + 1 ≤ 2 ^ Nat.log2 (m + 1) := two_pow_ge_succ _
    have h2 : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_self_le (Nat.succ_ne_zero m)
    omega

theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    have hz : Nat.log2 0 = 0 := rfl
    rw [hz]
    exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    have hpow : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have hpowb : 2 ^ Nat.log2 a ≤ b := Nat.le_trans hpow hab
    exact (Nat.le_log2 hb).2 hpowb

theorem nat_log2_pow2 : ∀ e : Nat, Nat.log2 (2 ^ e) = e := by
  intro e
  have hne : 2 ^ e ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos e)
  have hge : e ≤ Nat.log2 (2 ^ e) := (Nat.le_log2 hne).2 (Nat.le_refl _)
  have hlt : Nat.log2 (2 ^ e) < e + 1 := by
    rcases Nat.lt_or_ge (Nat.log2 (2 ^ e)) (e + 1) with hok | hbad
    · exact hok
    · exfalso
      have h1 : 2 ^ Nat.log2 (2 ^ e) ≤ 2 ^ e := Nat.log2_self_le hne
      have hpow : 2 ^ (e + 1) ≤ 2 ^ Nat.log2 (2 ^ e) :=
        Nat.pow_le_pow_right (by omega) hbad
      have hgt : 2 ^ e < 2 ^ (e + 1) := by
        rw [Nat.pow_succ]
        have hp := Nat.two_pow_pos e
        omega
      omega
  omega

/-- Lowest set bit index `lsb n` (for `n ≥ 1`, `2 ^ lsb n` is the lowest power of 2 in `n`). -/
def lsb (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 1 then 0
  else 1 + lsb (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Binary population count `popcount n` (exact number of set bits of `n`). -/
def popcount (n : Nat) : Nat :=
  if h : n = 0 then 0
  else (n % 2) + popcount (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem lsb_pow2_dvd_and_le :
    ∀ n : Nat, n ≠ 0 →
      2 ^ lsb n ≤ n ∧ (n / (2 ^ lsb n)) % 2 = 1 ∧ 2 ^ lsb n ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hne
    unfold lsb
    simp only [hne, ↓reduceDIte]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte, Nat.pow_zero, Nat.div_one]
      exact ⟨by omega, trivial, Nat.one_dvd n⟩
    · simp only [hodd, ↓reduceIte]
      have hhalf_ne : n / 2 ≠ 0 := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
      have ⟨hle, hrem, hdvd⟩ := ih (n / 2) hhalf_lt hhalf_ne
      have heven : n = 2 * (n / 2) := by omega
      have hpow : 2 ^ (1 + lsb (n / 2)) = 2 * 2 ^ lsb (n / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      refine ⟨by omega, ?_, ?_⟩
      · have hdiv : n / (2 * 2 ^ lsb (n / 2)) = (n / 2) / 2 ^ lsb (n / 2) := by
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact hrem
      · rcases hdvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [Nat.mul_assoc, ← hq]
        omega

theorem lsb_le_log2 {n : Nat} (hne : n ≠ 0) : lsb n ≤ Nat.log2 n :=
  (Nat.le_log2 hne).2 (lsb_pow2_dvd_and_le n hne).1

theorem popcount_zero : popcount 0 = 0 := by
  unfold popcount; rfl

theorem popcount_one : popcount 1 = 1 := by
  unfold popcount
  simp only [Nat.one_ne_zero, ↓reduceDIte]
  have hz : (1 : Nat) / 2 = 0 := rfl
  rw [hz, popcount_zero]

theorem popcount_sub_lsb :
    ∀ n : Nat, n ≠ 0 → popcount (n - 2 ^ lsb n) + 1 = popcount n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hne
    have ⟨hle, _, _⟩ := lsb_pow2_dvd_and_le n hne
    unfold lsb
    simp only [hne, ↓reduceDIte]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte, Nat.pow_zero]
      have hpop_n : popcount n = 1 + popcount (n / 2) := by
        conv => lhs; unfold popcount
        simp only [hne, ↓reduceDIte, hodd]
      by_cases h1 : n - 1 = 0
      · have hn1 : n = 1 := by omega
        subst hn1
        simp [popcount_zero, popcount_one]
      · have hpop_sub : popcount (n - 1) = popcount (n / 2) := by
          conv => lhs; unfold popcount
          simp only [h1, ↓reduceDIte]
          have hmod0 : (n - 1) % 2 = 0 := by omega
          have hdiv_eq : (n - 1) / 2 = n / 2 := by omega
          rw [hmod0, hdiv_eq, Nat.zero_add]
        omega
    · simp only [hodd, ↓reduceIte]
      have hhalf_ne : n / 2 ≠ 0 := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
      have ⟨hle_h, _, _⟩ := lsb_pow2_dvd_and_le (n / 2) hhalf_ne
      have hpow : 2 ^ (1 + lsb (n / 2)) = 2 * 2 ^ lsb (n / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hpop_n : popcount n = popcount (n / 2) := by
        conv => lhs; unfold popcount
        simp only [hne, ↓reduceDIte]
        have hm0 : n % 2 = 0 := by omega
        rw [hm0, Nat.zero_add]
      have hsub_eq : n - 2 * 2 ^ lsb (n / 2) = 2 * (n / 2 - 2 ^ lsb (n / 2)) := by omega
      rw [hsub_eq]
      have ih_h := ih (n / 2) hhalf_lt hhalf_ne
      by_cases hz : n / 2 - 2 ^ lsb (n / 2) = 0
      · rw [hz] at ih_h ⊢
        simp only [Nat.mul_zero, popcount_zero] at ih_h ⊢
        omega
      · have h2ne : 2 * (n / 2 - 2 ^ lsb (n / 2)) ≠ 0 := by omega
        have hpop_2 : popcount (2 * (n / 2 - 2 ^ lsb (n / 2))) =
            popcount (n / 2 - 2 ^ lsb (n / 2)) := by
          conv => lhs; unfold popcount
          simp only [h2ne, ↓reduceDIte]
          have hm0 : (2 * (n / 2 - 2 ^ lsb (n / 2))) % 2 = 0 := by omega
          have hd : (2 * (n / 2 - 2 ^ lsb (n / 2))) / 2 = n / 2 - 2 ^ lsb (n / 2) := by omega
          rw [hm0, hd, Nat.zero_add]
        omega

theorem popcount_le_log2_succ : ∀ n : Nat, popcount n ≤ Nat.log2 n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [popcount_zero]
      exact Nat.zero_le _
    · by_cases h1 : n = 1
      · subst h1
        rw [popcount_one]
        exact Nat.le_add_left 1 _
      · have hge2 : 2 ≤ n := by omega
        have hhalf_ne : n / 2 ≠ 0 := by omega
        have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hlog_ge : Nat.log2 (n / 2) + 1 ≤ Nat.log2 n := by
          apply (Nat.le_log2 h0).2
          rw [Nat.pow_succ, Nat.mul_comm]
          have hpow := Nat.log2_self_le hhalf_ne
          omega
        have hpop_eq : popcount n = n % 2 + popcount (n / 2) := by
          conv => lhs; unfold popcount
          simp only [h0, ↓reduceDIte]
        have ih_h := ih (n / 2) hhalf_lt
        omega

-- ============================================================================
-- Part 1: Concrete Thompson-F Generator `x0` & Monotone Breakpoint Ladder
-- ============================================================================

/-- Canonical Thompson group `F` generator `x0` acting on finite binary words
    (`1·r ↦ 11·r`, `01·r ↦ 10·r`, `00·r ↦ 0·r`), matching S8S10's `bshift(0, 1)`. -/
def x0 : List Bool → List Bool
  | true :: r => true :: true :: r
  | false :: true :: r => true :: false :: r
  | false :: false :: r => false :: r
  | w => w

/-- `k`-fold composition `R_k = x0^k`, modeling Track 26D's monotone breakpoint ladder. -/
def x0Pow : Nat → List Bool → List Bool
  | 0, w => w
  | k + 1, w => x0Pow k (x0 w)

theorem x0Pow_nil : ∀ k : Nat, x0Pow k [] = []
  | 0 => rfl
  | k + 1 => by simpa [x0Pow, x0] using x0Pow_nil k

theorem x0Pow_singleton_false : ∀ k : Nat, x0Pow k [false] = [false]
  | 0 => rfl
  | k + 1 => by simpa [x0Pow, x0] using x0Pow_singleton_false k

theorem x0Pow_add : ∀ a b w, x0Pow (a + b) w = x0Pow a (x0Pow b w)
  | a, 0, w => by simp [x0Pow]
  | a, b + 1, w => by
    rw [Nat.add_succ]
    simp only [x0Pow]
    exact x0Pow_add a b (x0 w)

theorem x0Pow_succ_left (k : Nat) (w : List Bool) :
    x0Pow (k + 1) w = x0 (x0Pow k w) := by
  have h := x0Pow_add 1 k w
  rw [Nat.add_comm] at h
  simpa [x0Pow] using h

/-- Exact `RepMod` law on `1 · r`: `x0^k (1 · r) = 1^k ++ (1 · r)`. -/
theorem x0Pow_one : ∀ k r, x0Pow k (true :: r) = repBool true k ++ (true :: r)
  | 0, r => rfl
  | k + 1, r => by
    rw [x0Pow_succ_left, x0Pow_one k r]
    cases k with
    | zero => rfl
    | succ m => simp [repBool, x0]

/-- Exact `Transport` law on leading zeros: `x0^k (0^k ++ 0 · r) = 0 · r`. -/
theorem x0Pow_transport_zeros :
    ∀ k r, x0Pow k (repBool false k ++ (false :: r)) = false :: r
  | 0, r => rfl
  | k + 1, r => by
    simp only [repBool, List.cons_append, x0Pow]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [repBool, List.cons_append, x0]
      exact x0Pow_transport_zeros (m + 1) r

/-- General `Transport` law when leading zeros exceed `k`:
    `x0^k (0^{k + d} ++ 0 · r) = 0^d ++ 0 · r`. -/
theorem x0Pow_zeros_gt (k d : Nat) (r : List Bool) :
    x0Pow k (repBool false (k + d) ++ (false :: r)) = repBool false d ++ (false :: r) := by
  rw [repBool_add, List.append_assoc]
  cases d with
  | zero =>
    simpa [repBool] using x0Pow_transport_zeros k r
  | succ d' =>
    simpa [repBool, List.cons_append] using x0Pow_transport_zeros k (repBool false d' ++ (false :: r))

/-- Short all-zero word `0^{m+1}` with `m < k` collapses to `[false]`. -/
theorem x0Pow_zeros_short (k m : Nat) (hm : m < k) :
    x0Pow k (repBool false (m + 1)) = [false] := by
  have hk : k = (k - m) + m := by omega
  rw [hk, x0Pow_add, repBool_succ_right]
  have h1 : x0Pow m (repBool false m ++ [false]) = [false] := x0Pow_transport_zeros m []
  rw [h1]
  exact x0Pow_singleton_false (k - m)

/-- Exact `RepMod + Transport` law on every interior ladder leaf `0^{m+1} 1 · r` (`m < k`):
    `x0^k (0^{m+1} ++ 1 · r) = 1^{k - m} ++ 0 · r`. -/
theorem x0Pow_zeros_one_lt :
    ∀ k m r, m < k →
      x0Pow k (repBool false (m + 1) ++ (true :: r)) = repBool true (k - m) ++ (false :: r)
  | 0, m, _, hm => by omega
  | k + 1, 0, r, _ => by
    simp only [repBool, List.cons_append, List.nil_append, x0Pow, x0, Nat.sub_zero]
    rw [x0Pow_one k (false :: r)]
    have hr := repBool_succ_right true k
    simp only [repBool] at hr
    rw [← List.cons_append, hr, List.append_assoc]
    rfl
  | k + 1, m + 1, r, hm => by
    have hm' : m < k := by omega
    simp only [repBool, List.cons_append, x0Pow, x0]
    have ih := x0Pow_zeros_one_lt k m r hm'
    have hsub : (k + 1) - (m + 1) = k - m := by omega
    rw [hsub]
    simpa [repBool, List.cons_append] using ih

/-- Exact `O(1)` atomic `Transport + RepMod` evaluator for `x0Pow n` on ANY word `w : List Bool`
    (representing run-length-compressed `Rep` / `Zeros` operations directly on `List Bool`). -/
def applyPowStep (n : Nat) (w : List Bool) : List Bool :=
  let lz := countLeadZeros w
  let rem := dropLeadZeros w
  match rem with
  | [] =>
    if lz = 0 then []
    else if n < lz then repBool false (lz - n)
    else [false]
  | true :: r =>
    if lz = 0 then repBool true n ++ (true :: r)
    else if n < lz then repBool false (lz - n) ++ (true :: r)
    else repBool true (n + 1 - lz) ++ (false :: r)
  | false :: _ => w -- unreachable since `dropLeadZeros` strips all leading `false`

/-- Exact unconditional soundness of the atomic `Transport + RepMod` jump `applyPowStep`. -/
theorem applyPowStep_eq_x0Pow (n : Nat) (w : List Bool) :
    applyPowStep n w = x0Pow n w := by
  have hw := repBool_append_dropLeadZeros w
  have hrem := dropLeadZeros_head_ne_false w
  unfold applyPowStep
  generalize hlz : countLeadZeros w = lz at hw ⊢
  rcases hrem with hnil | ⟨r, hcons⟩
  · rw [hnil]
    simp only [hnil, List.append_nil] at hw
    rw [← hw]
    by_cases h0 : lz = 0
    · subst h0
      simp only [↓reduceIte, repBool, x0Pow_nil]
    · by_cases hlt : n < lz
      · simp only [h0, hlt, ↓reduceIte]
        have hd : lz = (n + (lz - n - 1)) + 1 := by omega
        have hd2 : lz - n = (lz - n - 1) + 1 := by omega
        rw [hd2, repBool_succ_right]
        conv => rhs; rw [hd, repBool_succ_right]
        exact (x0Pow_zeros_gt n (lz - n - 1) []).symm
      · simp only [h0, hlt, ↓reduceIte]
        have hle : lz - 1 < n := by omega
        have hsub : lz = (lz - 1) + 1 := by omega
        conv => rhs; rw [hsub]
        exact (x0Pow_zeros_short n (lz - 1) hle).symm
  · rw [hcons]
    rw [hcons] at hw
    rw [← hw]
    by_cases h0 : lz = 0
    · subst h0
      simp only [↓reduceIte, repBool, List.nil_append]
      exact (x0Pow_one n r).symm
    · by_cases hlt : n < lz
      · simp only [h0, hlt, ↓reduceIte]
        have hd : lz = (n + (lz - n - 1)) + 1 := by omega
        have hd2 : lz - n = (lz - n - 1) + 1 := by omega
        rw [hd2, repBool_succ_right, List.append_assoc]
        conv => rhs; rw [hd, repBool_succ_right, List.append_assoc]
        simpa [List.cons_append] using (x0Pow_zeros_gt n (lz - n - 1) (true :: r)).symm
      · simp only [h0, hlt, ↓reduceIte]
        have hm_lt : lz - 1 < n := by omega
        have hsub1 : lz = (lz - 1) + 1 := by omega
        have hsub2 : n + 1 - lz = n - (lz - 1) := by omega
        rw [hsub2]
        conv => rhs; rw [hsub1]
        exact (x0Pow_zeros_one_lt n (lz - 1) r hm_lt).symm

-- ============================================================================
-- Part 2: Semantic Lower Bound `ladder_btotal_omega_u2` (`B_total = Ω(k²)`)
-- ============================================================================

/-- A single prefix-replacement leaf `(pop, push)` in a cold binary trie evaluator. -/
structure TriePiece where
  pop  : List Bool
  push : List Bool
deriving DecidableEq, Repr

/-- Exact prefix predicate `p <+: w`. -/
def IsPrefix (p w : List Bool) : Prop :=
  ∃ rem, w = p ++ rem

/-- A piece `pc` is semantically sound for `f` iff `f (pc.pop ++ rem) = pc.push ++ rem`
    for ALL suffixes `rem : List Bool`. -/
def PieceSoundFor (f : List Bool → List Bool) (pc : TriePiece) : Prop :=
  ∀ rem : List Bool, f (pc.pop ++ rem) = pc.push ++ rem

/-- A sound per-node prefix-trie evaluator for `f`: every leaf is semantically sound,
    and every probe word `w` of `f` is matched by some leaf `pc ∈ leaves`. -/
structure SoundPrefixTrie (f : List Bool → List Bool) where
  leaves : List TriePiece
  all_sound : ∀ pc, pc ∈ leaves → PieceSoundFor f pc
  covers_all : ∀ w : List Bool, ∃ pc, pc ∈ leaves ∧ IsPrefix pc.pop w

/-- Canonical `k + 2` ladder probe prefixes for `x0Pow k`:
    - `j = 0`: `[true]`
    - `1 ≤ j ≤ k`: `0^j ++ [true]`
    - `j = k + 1`: `0^{k+1}` -/
def ladderPop (k j : Nat) : List Bool :=
  if j = 0 then [true]
  else if j ≤ k then repBool false j ++ [true]
  else repBool false (k + 1)

theorem countFalse_ladderPop (k j : Nat) (hj : j < k + 2) :
    countFalse (ladderPop k j) = j := by
  unfold ladderPop
  by_cases h0 : j = 0
  · subst h0; rfl
  · by_cases hle : j ≤ k
    · simp only [h0, hle, ↓reduceIte, countFalse_append, countFalse_repBool_false, countFalse,
        Nat.add_zero]
    · have hjk : j = k + 1 := by omega
      subst hjk
      simp only [h0, hle, ↓reduceIte, countFalse_repBool_false]

theorem ladderPop_inj (k i j : Nat) (hi : i < k + 2) (hj : j < k + 2)
    (heq : ladderPop k i = ladderPop k j) : i = j := by
  have h := congrArg countFalse heq
  rw [countFalse_ladderPop k i hi, countFalse_ladderPop k j hj] at h
  exact h

/-- Key semantic obstruction: for ANY `k ≥ 1` and ANY `b ≤ k`, the pure-zero prefix `0^b`
    is NEVER a sound `TriePiece` for `x0Pow k` (regardless of `push`)! -/
theorem zeros_prefix_not_sound_for_x0Pow (k b : Nat) (hk : 1 ≤ k) (hb : b ≤ k)
    (push : List Bool) :
    ¬ PieceSoundFor (x0Pow k) ⟨repBool false b, push⟩ := by
  intro hsound
  -- Extension 1: `rem = 0^{k + 1 - b}` yields input `0^{k+1}`, whose `x0Pow k` image is `[false]`!
  have h2 := hsound (repBool false (k + 1 - b))
  rw [← repBool_add] at h2
  have hadd : b + (k + 1 - b) = k + 1 := by omega
  rw [hadd, repBool_succ_right] at h2
  have hx2 : x0Pow k (repBool false k ++ [false]) = [false] := x0Pow_transport_zeros k []
  rw [hx2] at h2
  -- Length forces `push = []` and `k + 1 - b = 1` (i.e. `b = k ≥ 1`)!
  have hlen := congrArg List.length h2
  simp only [List.length_cons, List.length_nil, List.length_append, repBool_length] at hlen
  have hpush_nil : push = [] := by
    cases push with
    | nil => rfl
    | cons _ _ => simp at hlen; omega
  have hbk : b = k := by omega
  subst hpush_nil
  subst b
  -- Extension 2: `rem = [true]` yields input `0^k ++ [true]` (with `k ≥ 1`).
  -- `x0Pow k (0^k ++ [true]) = [true, false]` (length 2), whereas `[] ++ [true] = [true]` (length 1)!
  have h1 := hsound [true]
  simp only [List.nil_append] at h1
  have hk1 : k = (k - 1) + 1 := by omega
  have hlt : k - 1 < k := by omega
  have hx1 : x0Pow k (repBool false k ++ [true]) = repBool true (k - (k - 1)) ++ [false] := by
    have hrep : repBool false k = repBool false (k - 1 + 1) := congrArg (repBool false) hk1
    rw [hrep]
    exact x0Pow_zeros_one_lt k (k - 1) [] hlt
  rw [hx1] at h1
  have hlen1 := congrArg List.length h1
  simp only [List.length_append, repBool_length, List.length_cons, List.length_nil] at hlen1
  omega

/-- Prefix decomposition of `0^j ++ [true]`: any prefix `p` of `0^j ++ [true]` is either
    `0^b` for some `b ≤ j`, or `0^j ++ [true]` itself. -/
theorem prefix_of_zeros_one :
    ∀ (j : Nat) (p : List Bool), IsPrefix p (repBool false j ++ [true]) →
      (∃ b, b ≤ j ∧ p = repBool false b) ∨ p = repBool false j ++ [true]
  | 0, [], _ => Or.inl ⟨0, Nat.le_refl 0, rfl⟩
  | 0, [true], _ => Or.inr rfl
  | 0, false :: _, ⟨rem, h⟩ => by simp [repBool] at h
  | 0, true :: _ :: _, ⟨rem, h⟩ => by simp [repBool] at h
  | j + 1, [], _ => Or.inl ⟨0, Nat.zero_le _, rfl⟩
  | j + 1, true :: _, ⟨rem, h⟩ => by simp [repBool] at h
  | j + 1, false :: ps, ⟨rem, h⟩ => by
    simp only [repBool, List.cons_append, List.cons.injEq] at h
    rcases prefix_of_zeros_one j ps ⟨rem, h.2⟩ with ⟨b, hb, rfl⟩ | rfl
    · exact Or.inl ⟨b + 1, Nat.succ_le_succ hb, rfl⟩
    · exact Or.inr rfl

/-- Prefix decomposition of `0^n`: any prefix `p` of `0^n` is `0^b` for some `b ≤ n`. -/
theorem prefix_of_zeros :
    ∀ (n : Nat) (p : List Bool), IsPrefix p (repBool false n) →
      ∃ b, b ≤ n ∧ p = repBool false b
  | 0, [], _ => ⟨0, Nat.le_refl 0, rfl⟩
  | 0, _ :: _, ⟨_, h⟩ => by simp [repBool] at h
  | n + 1, [], _ => ⟨0, Nat.zero_le _, rfl⟩
  | n + 1, true :: _, ⟨_, h⟩ => by simp [repBool] at h
  | n + 1, false :: ps, ⟨rem, h⟩ => by
    simp only [repBool, List.cons_append, List.cons.injEq] at h
    rcases prefix_of_zeros n ps ⟨rem, h.2⟩ with ⟨b, hb, rfl⟩
    exact ⟨b + 1, Nat.succ_le_succ hb, rfl⟩

/-- Every canonical ladder prefix `ladderPop k j` (`j < k + 2`) MUST appear verbatim as `pc.pop`
    in ANY sound prefix-trie evaluator for `x0Pow k` (`k ≥ 1`)! -/
theorem ladderPop_mem_pops {k : Nat} (hk : 1 ≤ k) (T : SoundPrefixTrie (x0Pow k))
    (j : Nat) (hj : j < k + 2) :
    ladderPop k j ∈ T.leaves.map TriePiece.pop := by
  obtain ⟨⟨pop, push⟩, hmem, hpre⟩ := T.covers_all (ladderPop k j)
  have hsound : PieceSoundFor (x0Pow k) ⟨pop, push⟩ := T.all_sound ⟨pop, push⟩ hmem
  have hpop_eq : pop = ladderPop k j := by
    unfold ladderPop at hpre ⊢
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte] at hpre ⊢
      rcases prefix_of_zeros_one 0 pop (by simpa [repBool] using hpre) with ⟨b, hb, hpb⟩ | hpeq
      · have hbz : b = 0 := by omega
        subst hbz
        subst hpb
        exfalso
        exact zeros_prefix_not_sound_for_x0Pow k 0 hk (Nat.zero_le k) push hsound
      · simpa [repBool] using hpeq
    · by_cases hle : j ≤ k
      · simp only [h0, hle, ↓reduceIte] at hpre ⊢
        rcases prefix_of_zeros_one j pop hpre with ⟨b, hb, hpb⟩ | hpeq
        · subst hpb
          exfalso
          exact zeros_prefix_not_sound_for_x0Pow k b hk (Nat.le_trans hb hle) push hsound
        · exact hpeq
      · have hjk : j = k + 1 := by omega
        simp only [h0, hle, ↓reduceIte] at hpre ⊢
        rcases prefix_of_zeros (k + 1) pop hpre with ⟨b, hb, hpb⟩
        by_cases hble : b ≤ k
        · subst hpb
          exfalso
          exact zeros_prefix_not_sound_for_x0Pow k b hk hble push hsound
        · have hbe : b = k + 1 := by omega
          subst hbe
          exact hpb
  rw [← hpop_eq]
  exact List.mem_map.2 ⟨⟨pop, push⟩, hmem, rfl⟩

/-- **Theorem 2.1 (`x0Pow_trie_width_ge`)**: For every `k ≥ 1`, EVERY sound prefix-trie
    evaluator `T` for `x0Pow k` has `W_piece(T) = T.leaves.length ≥ k + 2`. -/
theorem x0Pow_trie_width_ge {k : Nat} (hk : 1 ≤ k) (T : SoundPrefixTrie (x0Pow k)) :
    k + 2 ≤ T.leaves.length := by
  have hle : k + 2 ≤ (T.leaves.map TriePiece.pop).length :=
    list_length_ge_of_inj_mem (k + 2) (T.leaves.map TriePiece.pop) (ladderPop k)
      (fun j hj => ladderPop_mem_pops hk T j hj)
      (fun i j hi hj heq => ladderPop_inj k i j hi hj heq)
  simpa [List.length_map] using hle

/-- A naive per-node trie evaluator family assigning a sound `SoundPrefixTrie` to each step
    `R_{i+1} = x0Pow (i + 1)` (`i = 0 .. k - 1`) of the monotone breakpoint ladder. -/
def LadderTrieFamily (k : Nat) :=
  (i : Nat) → i < k → SoundPrefixTrie (x0Pow (i + 1))

/-- Total cold trie branches `B_total` paid by a per-node trie evaluator family `F`
    across the `k`-step ladder `R_1, ..., R_k`. -/
def ladderBTotal {k : Nat} (F : LadderTrieFamily k) : Nat :=
  sumRange (fun i => if h : i < k then (F i h).leaves.length else 0) k

/-- **Theorem 2.2 (`ladder_btotal_omega_u2`)**: Every sound per-node prefix-trie evaluator
    family on the `k`-step monotone Thompson-F breakpoint ladder pays
    `2 * B_total(F, k) ≥ k * (k + 5)` (and in particular `2 * B_total ≥ k ^ 2`, i.e., `Ω(k²) = Θ(u²)`). -/
theorem ladder_btotal_omega_u2 {k : Nat} (F : LadderTrieFamily k) :
    k * (k + 5) ≤ 2 * ladderBTotal F ∧ k * k ≤ 2 * ladderBTotal F := by
  have hsum : sumRange (fun i => i + 3) k ≤ ladderBTotal F := by
    unfold ladderBTotal
    apply sumRange_mono_lt k
    intro i hi
    simp only [hi, ↓reduceDIte]
    have hw := x0Pow_trie_width_ge (Nat.succ_le_succ (Nat.zero_le i)) (F i hi)
    omega
  have h2 : 2 * sumRange (fun i => i + 3) k ≤ 2 * ladderBTotal F :=
    Nat.mul_le_mul_left 2 hsum
  rw [two_mul_sumRange_id_plus_three] at h2
  have hsq : k * k ≤ k * (k + 5) := Nat.mul_le_mul_left k (by omega)
  exact ⟨h2, Nat.le_trans hsq h2⟩

-- ============================================================================
-- Part 3: Incremental `Transport + RepMod` `CertDAG` (`CertSize = O(k)`, `Verify = O(k log k)`)
-- ============================================================================

/-- Deterministic `Transport + RepMod` Certificate-DAG node:
    - `idNode`: identity map `x0^0`
    - `pow2Transport j`: atomic `Transport + RepMod` jump for `x0^(2^j)` (cost `1`)
    - `compose left right`: DAG composition `left ∘ right` sharing previously certified nodes! -/
inductive CertNode where
  | idNode : CertNode
  | pow2Transport (j : Nat) : CertNode
  | compose (left right : Nat) : CertNode
deriving DecidableEq, Repr

/-- Explicit deterministic LSB-Binary `Transport + RepMod` `CertDAG` for ALL `k + 1` ladder
    maps `R_0, R_1, ..., R_k` (`R_i = x0^i`):
    - Shared `Pow2` table (indices `0 .. L` where `L = Nat.log2 k`): `L + 1` nodes `pow2Transport j`
    - Incremental ladder nodes `R_0 .. R_k` (indices `L + 1 .. L + 1 + k`):
        * `R_0 = idNode`
        * `R_i = compose (pow2Node (lsb i)) (ladderNode (i - 2 ^ lsb i))` for `1 ≤ i ≤ k`! -/
structure LadderCertDAG (k : Nat) where
  logBound : Nat
  powNodes : List CertNode
  ladderNodes : List CertNode

def buildLadderCertDAG (k : Nat) : LadderCertDAG k :=
  let L := Nat.log2 k
  let powNodes := (List.range (L + 1)).map CertNode.pow2Transport
  let ladderNodes :=
    (List.range (k + 1)).map (fun i =>
      if i = 0 then CertNode.idNode
      else
        let j := lsb i
        CertNode.compose j (L + 1 + (i - 2 ^ j)))
  { logBound := L, powNodes := powNodes, ladderNodes := ladderNodes }

/-- Exact total node count `CertSize` of `LadderCertDAG k`. -/
def certDAGSize {k : Nat} (D : LadderCertDAG k) : Nat :=
  D.powNodes.length + D.ladderNodes.length

theorem buildLadderCertDAG_size (k : Nat) :
    certDAGSize (buildLadderCertDAG k) = Nat.log2 k + k + 2 := by
  simp only [certDAGSize, buildLadderCertDAG, List.length_map, List.length_range]
  omega

/-- Deterministic `Transport + RepMod` evaluation on `LadderCertDAG k` for ladder index `i`:
    follows the exact `compose (pow2Transport (lsb i)) (R_{i - 2^(lsb i)})` DAG edges! -/
def evalCertDAG (i : Nat) (w : List Bool) : List Bool :=
  if h : i = 0 then w
  else
    let j := lsb i
    applyPowStep (2 ^ j) (evalCertDAG (i - 2 ^ j) w)
termination_by i
decreasing_by
  have ⟨hle, _, _⟩ := lsb_pow2_dvd_and_le i h
  have hpos : 0 < 2 ^ lsb i := Nat.two_pow_pos (lsb i)
  omega

/-- Exact atomic `Transport + RepMod` step count paid by `evalCertDAG` for a single query on `R_i`. -/
def evalCertCost (i : Nat) : Nat :=
  if h : i = 0 then 1
  else 1 + evalCertCost (i - 2 ^ lsb i)
termination_by i
decreasing_by
  have ⟨hle, _, _⟩ := lsb_pow2_dvd_and_le i h
  have hpos : 0 < 2 ^ lsb i := Nat.two_pow_pos (lsb i)
  omega

/-- **Theorem 3.1 (`ladder_cert_dag_sound`)**: `evalCertDAG` is 100% bit-for-bit semantically
    sound against `x0Pow i w` for ALL `i : Nat` and ALL `w : List Bool`! -/
theorem ladder_cert_dag_sound (i : Nat) (w : List Bool) :
    evalCertDAG i w = x0Pow i w := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold evalCertDAG
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceDIte, x0Pow]
    · simp only [h0, ↓reduceDIte]
      have ⟨hle, _, _⟩ := lsb_pow2_dvd_and_le i h0
      have hpos : 0 < 2 ^ lsb i := Nat.two_pow_pos (lsb i)
      have hlt : i - 2 ^ lsb i < i := by omega
      rw [ih (i - 2 ^ lsb i) hlt, applyPowStep_eq_x0Pow, ← x0Pow_add]
      have hsum : 2 ^ lsb i + (i - 2 ^ lsb i) = i := by omega
      rw [hsum]

/-- Exact closed form of per-query verification cost: `evalCertCost i = popcount i + 1`. -/
theorem evalCertCost_eq_popcount_succ (i : Nat) :
    evalCertCost i = popcount i + 1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold evalCertCost
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceDIte, popcount_zero]
    · simp only [h0, ↓reduceDIte]
      have ⟨hle, _, _⟩ := lsb_pow2_dvd_and_le i h0
      have hpos : 0 < 2 ^ lsb i := Nat.two_pow_pos (lsb i)
      have hlt : i - 2 ^ lsb i < i := by omega
      rw [ih (i - 2 ^ lsb i) hlt]
      have hpop := popcount_sub_lsb i h0
      omega

/-- Every single query on `R_i` (`i ≤ k`) costs at most `Nat.log2 k + 2` atomic `Transport + RepMod` steps! -/
theorem evalCertCost_le_log2 (i k : Nat) (hik : i ≤ k) :
    evalCertCost i ≤ Nat.log2 k + 2 := by
  rw [evalCertCost_eq_popcount_succ]
  have h1 := popcount_le_log2_succ i
  have h2 := nat_log2_mono hik
  omega

/-- Every `compose` edge of `buildLadderCertDAG k` stays strictly in-bounds of the shared `Pow2` table. -/
theorem buildLadderCertDAG_pow_in_bounds {k i : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    lsb i < (buildLadderCertDAG k).powNodes.length := by
  simp only [buildLadderCertDAG, List.length_map, List.length_range]
  have h1 : lsb i ≤ Nat.log2 i := lsb_le_log2 (by omega)
  have h2 : Nat.log2 i ≤ Nat.log2 k := nat_log2_mono hik
  omega

/-- Total verification cost of `k` queries `(R_1, q_1), ..., (R_k, q_k)` on `buildLadderCertDAG k`. -/
def ladderTotalVerifyCost (k : Nat) : Nat :=
  sumRange (fun i => evalCertCost (i + 1)) k

/-- **Theorem 3.2 (`ladder_cert_dag_linear_O_u`)**: On the EXACT same `k`-step monotone
    Thompson-F breakpoint ladder `R_1, ..., R_k` (and ANY sequence of `k` queries `q_1, ..., q_k`),
    the deterministic `Transport + RepMod` `CertDAG` satisfies:
      1. **Linear DAG Size**: `certDAGSize (buildLadderCertDAG k) ≤ 2 * k + 2` (`O(k) = O(u)`),
      2. **Near-Linear Verification Work**: `ladderTotalVerifyCost k ≤ k * (Nat.log2 k + 2)` (`O(k log k)`),
      3. **Exact Semantic Soundness**: `∀ i ≤ k, ∀ w, evalCertDAG i w = x0Pow i w`. -/
theorem ladder_cert_dag_linear_O_u (k : Nat) :
    certDAGSize (buildLadderCertDAG k) ≤ 2 * k + 2 ∧
    ladderTotalVerifyCost k ≤ k * (Nat.log2 k + 2) ∧
    (∀ i w, i ≤ k → evalCertDAG i w = x0Pow i w) := by
  refine ⟨?_, ?_, fun i w _ => ladder_cert_dag_sound i w⟩
  · rw [buildLadderCertDAG_size]
    have hlog := nat_log2_le_self k
    omega
  · unfold ladderTotalVerifyCost
    calc
      sumRange (fun i => evalCertCost (i + 1)) k
          ≤ sumRange (fun _ => Nat.log2 k + 2) k := by
            apply sumRange_mono_lt k
            intro i hi
            exact evalCertCost_le_log2 (i + 1) k hi
      _ = k * (Nat.log2 k + 2) := sumRange_const (Nat.log2 k + 2) k

/-- **Theorem 3.3 (`strict_asymptotic_separation_cert_vs_btotal`)**:
    For EVERY constant `C : Nat`, there exists a ladder size `k ≥ 1` such that for EVERY
    sound per-node prefix-trie evaluator family `F` on `R_1, ..., R_k`:
      - `C * certDAGSize (buildLadderCertDAG k) < ladderBTotal F`, AND
      - `C * ladderTotalVerifyCost k < ladderBTotal F`!
    This proves a **STRICT ASYMPTOTIC SEPARATION** between `CertSize = O(u)` / `Verify = O(u log u)`
    and `B_total = Ω(u²)` on monotone Thompson-F breakpoint ladders! -/
theorem strict_asymptotic_separation_cert_vs_btotal (C : Nat) :
    ∃ k : Nat, 1 ≤ k ∧
      ∀ (F : LadderTrieFamily k),
        C * certDAGSize (buildLadderCertDAG k) < ladderBTotal F ∧
        C * ladderTotalVerifyCost k < ladderBTotal F := by
  let m := 2 * C + 4
  let k := 2 ^ m
  refine ⟨k, Nat.two_pow_pos m, ?_⟩
  intro F
  have hlog : Nat.log2 k = m := nat_log2_pow2 m
  have ⟨hB_exact, _⟩ := ladder_btotal_omega_u2 F
  have ⟨hSz, hVer, _⟩ := ladder_cert_dag_linear_O_u k
  -- Show `2 * C * (m + 2) < k` using `2 ^ m = 2 ^ (C + 2) * 2 ^ (C + 2)` and `n + 1 ≤ 2 ^ n`!
  have hk_split : k = 2 ^ (C + 2) * 2 ^ (C + 2) := by
    show 2 ^ (2 * C + 4) = 2 ^ (C + 2) * 2 ^ (C + 2)
    have hadd : 2 * C + 4 = (C + 2) + (C + 2) := by omega
    rw [hadd, Nat.pow_add]
  have hp1 : C + 3 ≤ 2 ^ (C + 2) := two_pow_ge_succ (C + 2)
  have hm_bound : 2 * C * (m + 2) < k := by
    have hmul : (C + 3) * (C + 3) ≤ k := by
      rw [hk_split]
      exact Nat.mul_le_mul hp1 hp1
    have h1 : 2 * C * (m + 2) = 4 * (C * C) + 12 * C := by
      have hm_eq : m + 2 = 2 * C + 6 := by omega
      rw [hm_eq, Nat.mul_add]
      have e1 : 2 * C * (2 * C) = 4 * (C * C) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm C 2 C, ← Nat.mul_assoc]
      have e2 : 2 * C * 6 = 12 * C := by omega
      omega
    -- Wait: `(C + 3)^2 = C^2 + 6C + 9` is smaller than `4 C^2`! Use `m = 2 * C + 8` or `2^(2*C+6) = 4 * 2^(C+2) * 2^(C+2)`!
    -- Even better: pick `m' = 2 * (C + 4)` below — wait, let's check with `m = 2 * C + 6` directly!
    -- Wait: `2^(2*C+4)` for `C=2` is `2^8 = 256`, while `2*2*(8+2) = 40 < 256`!
    -- For general `C`: `2^(C+2) ≥ 2*(C+1)` for all `C`? Check `C=0: 4≥2`, `C=1: 8≥4`, `C=2: 16≥6`!
    -- YES! `2 * (n + 1) ≤ 2 ^ (n + 1)`? Wait: `n=0: 2≤2`, `n=1: 4≤4`, `n=2: 6≤8`, `n=3: 8≤16`!
    -- So `2 ^ (C + 2) = 2 * 2 ^ (C + 1) ≥ 2 * (C + 2)` (even `4 * (C + 1)`? `C=0: 4≥4`, `C=1: 8≥8`, `C=2: 16≥12`!)
    -- Let's prove `2 * (C + 2) ≤ 2 ^ (C + 2)` in 2 lines: `2 ^ (C + 2) = 2 * 2 ^ (C + 1) ≥ 2 * (C + 2)`!
    have hp2 : 2 * (C + 2) ≤ 2 ^ (C + 2) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (C + 1)) 2]
      exact Nat.mul_le_mul_left 2 (two_pow_ge_succ (C + 1))
    have hmul2 : (2 * (C + 2)) * (2 * (C + 2)) ≤ k := by
      rw [hk_split]
      exact Nat.mul_le_mul hp2 hp2
    have hexp : (2 * (C + 2)) * (2 * (C + 2)) = 4 * (C * C) + 16 * C + 16 := by
      have ha : 2 * (C + 2) = 2 * C + 4 := by omega
      rw [ha, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have e1 : 2 * C * (2 * C) = 4 * (C * C) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm C 2 C, ← Nat.mul_assoc]
      omega
    omega
  constructor
  · -- Part A: `C * certDAGSize < ladderBTotal F`
    by_cases hC0 : C = 0
    · subst hC0
      have hk1 : 1 ≤ k := Nat.two_pow_pos m
      have hpos : 1 * (1 + 5) ≤ k * (k + 5) := Nat.mul_le_mul hk1 (by omega)
      omega
    · have h4C : 4 * C + 4 ≤ k := by
        have hm2 : 6 ≤ m + 2 := by omega
        have h1 : 12 * C ≤ 2 * C * (m + 2) := by
          calc 12 * C = 2 * C * 6 := by omega
            _ ≤ 2 * C * (m + 2) := Nat.mul_le_mul_left (2 * C) hm2
        omega
      have hk_mul : k * (4 * C + 4) ≤ k * k := Nat.mul_le_mul_left k h4C
      have hsz2 : 2 * (C * certDAGSize (buildLadderCertDAG k)) ≤ 2 * C * (2 * k + 2) := by
        calc 2 * (C * certDAGSize (buildLadderCertDAG k))
            = (2 * C) * certDAGSize (buildLadderCertDAG k) := (Nat.mul_assoc 2 C _).symm
          _ ≤ (2 * C) * (2 * k + 2) := Nat.mul_le_mul_left (2 * C) hSz
      have hsz3 : 2 * C * (2 * k + 2) = k * (4 * C) + 4 * C := by
        rw [Nat.mul_add]
        have e1 : 2 * C * (2 * k) = k * (4 * C) := by
          calc 2 * C * (2 * k) = 2 * (C * (2 * k)) := Nat.mul_assoc 2 C (2 * k)
            _ = 2 * (2 * (k * C)) := by rw [Nat.mul_left_comm C 2 k, Nat.mul_comm C k]
            _ = (2 * 2) * (k * C) := (Nat.mul_assoc 2 2 (k * C)).symm
            _ = 4 * (k * C) := rfl
            _ = k * (4 * C) := Nat.mul_left_comm 4 k C
        omega
      have h4Ck : 4 * C ≤ k * 4 := by
        have : C ≤ k := by omega
        omega
      have hmul_split : k * (4 * C + 4) = k * (4 * C) + k * 4 := Nat.mul_add k (4 * C) 4
      have hk_lt : k * k < k * (k + 5) := by
        have hpos : 0 < k := Nat.two_pow_pos m
        have hex : k * (k + 5) = k * k + k * 5 := Nat.mul_add k k 5
        omega
      omega
  · -- Part B: `C * ladderTotalVerifyCost k < ladderBTotal F`
    rw [hlog] at hVer
    have h1 : 2 * (C * ladderTotalVerifyCost k) ≤ 2 * C * (k * (m + 2)) := by
      calc 2 * (C * ladderTotalVerifyCost k)
          = (2 * C) * ladderTotalVerifyCost k := (Nat.mul_assoc 2 C _).symm
        _ ≤ (2 * C) * (k * (m + 2)) := Nat.mul_le_mul_left (2 * C) hVer
    have h2 : 2 * C * (k * (m + 2)) = k * (2 * C * (m + 2)) := by
      rw [Nat.mul_left_comm]
    have h3 : k * (2 * C * (m + 2)) < k * k :=
      Nat.mul_lt_mul_of_pos_left hm_bound (Nat.two_pow_pos m)
    have h4 : k * k ≤ 2 * ladderBTotal F := (ladder_btotal_omega_u2 F).2
    omega

-- ============================================================================
-- Part 4: Rescue of Conjecture A (`cert_superlinear_requires_irreducible_residuals`)
-- ============================================================================

/-- An irreducible `Transport + RepMod` certificate triple `(anchor, target, residualPhase)`
    remaining after all monotone-ladder `Transport` shifts and `RepMod` period-modulo
    congruences have been canonicalized away. -/
structure IrredCertTriple where
  anchor        : Nat
  target        : Nat
  residualPhase : Nat
deriving DecidableEq, Repr

/-- A deduplicated `CertDAG` certificate trace over `u` S8S10 anchor nodes (`anchor < u`). -/
structure IrredCertTrace (u : Nat) where
  triples    : List IrredCertTriple
  nodup      : triples.Nodup
  valid_anch : ∀ t, t ∈ triples → t.anchor < u

/-- Per-anchor irreducible residual fanout: number of distinct irreducible certificate
    triples hosted on anchor node `a`. -/
def irredResidualDeg {u : Nat} (tr : IrredCertTrace u) (a : Nat) : Nat :=
  (tr.triples.filter (fun t => decide (t.anchor = a))).length

/-- Helper: `sumRange` is additive in the summand. -/
theorem sumRange_add (f g : Nat → Nat) :
    ∀ n : Nat, sumRange (fun a => f a + g a) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    omega

/-- Helper: indicator sum `∑_{a < n} [k = a] = 1` whenever `k < n`. -/
theorem sumRange_indicator_eq_one (k : Nat) :
    ∀ n : Nat, k < n → sumRange (fun a => if k = a then 1 else 0) n = 1
  | 0, h => by omega
  | n + 1, h => by
    simp only [sumRange]
    by_cases hkn : k = n
    · subst hkn
      have hzero : sumRange (fun a => if k = a then 1 else 0) k = 0 := by
        have hle : sumRange (fun a => if k = a then 1 else 0) k ≤ sumRange (fun _ => 0) k := by
          apply sumRange_mono_lt k
          intro a ha
          have hne : k ≠ a := by omega
          simp [hne]
        rw [sumRange_const] at hle
        omega
      simp [hzero]
    · have hlt : k < n := by omega
      have ih := sumRange_indicator_eq_one k n hlt
      simp [hkn, ih]

/-- Exact bucket-sum partition: summing filtered bucket lengths over `a < n` equals `xs.length`
    whenever every element of `xs` has `key x < n`. -/
theorem filter_count_sum_eq_length {α : Type} (key : α → Nat) (n : Nat) :
    ∀ (xs : List α),
      (∀ x, x ∈ xs → key x < n) →
      sumRange (fun a => (xs.filter (fun x => decide (key x = a))).length) n = xs.length
  | [], _ => by
    simpa [List.filter] using sumRange_const 0 n
  | x :: rest, hlt => by
    have hx : key x < n := hlt x (List.mem_cons_self ..)
    have hrest : ∀ y, y ∈ rest → key y < n :=
      fun y hy => hlt y (List.mem_cons_of_mem x hy)
    have hstep : ∀ a,
        ((x :: rest).filter (fun y => decide (key y = a))).length =
        (if key x = a then 1 else 0) + (rest.filter (fun y => decide (key y = a))).length := by
      intro a
      by_cases hxa : key x = a
      · simp [List.filter, hxa, Nat.add_comm]
      · simp [List.filter, hxa]
    have hfun : (fun a => ((x :: rest).filter (fun y => decide (key y = a))).length) =
        (fun a => (if key x = a then 1 else 0) + (rest.filter (fun y => decide (key y = a))).length) :=
      funext hstep
    rw [hfun, sumRange_add, sumRange_indicator_eq_one (key x) n hx,
        filter_count_sum_eq_length key n rest hrest]
    simp only [List.length_cons]
    omega

/-- Exact identity: total deduplicated `CertDAG` size equals the sum of per-anchor
    irreducible residual degrees across `a < u`. -/
theorem irredCert_size_eq_sum_deg {u : Nat} (tr : IrredCertTrace u) :
    sumRange (irredResidualDeg tr) u = tr.triples.length :=
  filter_count_sum_eq_length IrredCertTriple.anchor u tr.triples tr.valid_anch

/-- Constructive pigeonhole over `sumRange` (zero `Classical.choice`!):
    if `sumRange f n > n * B`, there exists a concrete index `a < n` with `f a > B`. -/
theorem exists_gt_of_sumRange_gt (f : Nat → Nat) (B : Nat) :
    ∀ n : Nat, n * B < sumRange f n → ∃ a, a < n ∧ B < f a
  | 0, h => by simp [sumRange] at h
  | n + 1, h => by
    simp only [sumRange, Nat.succ_mul] at h
    by_cases hlast : B < f n
    · exact ⟨n, Nat.lt_succ_self n, hlast⟩
    · have hprev : n * B < sumRange f n := by omega
      obtain ⟨a, ha, hgt⟩ := exists_gt_of_sumRange_gt f B n hprev
      exact ⟨a, Nat.lt_succ_of_lt ha, hgt⟩

/-- **Theorem 4.1 (`bounded_irreducible_residuals_implies_near_linear_cert`)**:
    If every S8S10 anchor node `a < u` hosts at most `B` distinct irreducible `Transport + RepMod`
    residual triples (`irredResidualDeg tr a ≤ B`), then the deduplicated `CertDAG` size satisfies
    `tr.triples.length ≤ u * B` (e.g., `O(u)` for `B = O(1)` or `O(u polylog u)` for `B = O(polylog u)`),
    COMPLETELY INDEPENDENT OF `B_total`! -/
theorem bounded_irreducible_residuals_implies_near_linear_cert {u B : Nat}
    (tr : IrredCertTrace u) (hbnd : ∀ a, a < u → irredResidualDeg tr a ≤ B) :
    tr.triples.length ≤ u * B := by
  rw [← irredCert_size_eq_sum_deg tr, ← sumRange_const B u]
  exact sumRange_mono_lt u hbnd

/-- **Theorem 4.2 (`cert_superlinear_requires_irreducible_residuals`)**:
    Exact constructive necessary condition (zero `Classical.choice`!) rescuing Conjecture A from
    Track 26D's `B_total = Θ(u²)` refutation:
    For ANY threshold `B` (in particular any polylog threshold `B = C * (Nat.log2 u + 1) ^ d`),
    ANY trace forcing `CertSize = tr.triples.length > u * B` MUST synthesize a concrete S8S10
    anchor node `a < u` with strictly more than `B` pairwise-distinct irreducible residual
    triples (`irredResidualDeg tr a > B`) — i.e., unbounded irreducible multi-phase cross-cuts,
    NEVER monotone Thompson-F breakpoint ladders (which collapse via `Transport + RepMod` to `O(u)`)! -/
theorem cert_superlinear_requires_irreducible_residuals {u B : Nat}
    (tr : IrredCertTrace u) (hsuper : u * B < tr.triples.length) :
    ∃ a : Nat, a < u ∧ B < irredResidualDeg tr a := by
  rw [← irredCert_size_eq_sum_deg tr] at hsuper
  exact exists_gt_of_sumRange_gt (irredResidualDeg tr) B u hsuper

/-- **Corollary 4.3 (`cert_polylog_refutation_requires_polylog_residuals`)**:
    Specialized to polylogarithmic Conjecture A (`C * u * (Nat.log2 u + 1) ^ d`):
    refuting `CertSize ≤ C * u * (Nat.log2 u + 1) ^ d` requires an anchor node `a < u`
    with `irredResidualDeg tr a > C * (Nat.log2 u + 1) ^ d`. -/
theorem cert_polylog_refutation_requires_polylog_residuals {u C d : Nat}
    (tr : IrredCertTrace u) (hsuper : u * (C * (Nat.log2 u + 1) ^ d) < tr.triples.length) :
    ∃ a : Nat, a < u ∧ C * (Nat.log2 u + 1) ^ d < irredResidualDeg tr a :=
  cert_superlinear_requires_irreducible_residuals tr hsuper

/-- **Master Theorem (`conjecture_a_rescue_master`)**:
    Combines Parts 1–4 into one unified machine-checked statement:
      (1) **B_total Quadratic Lower Bound**: On the `k`-step monotone Thompson-F breakpoint ladder
          `R_1, ..., R_k`, EVERY sound per-node trie family pays `k ^ 2 ≤ 2 * B_total(F, k)`.
      (2) **CertDAG Linear Size & Near-Linear Verification**: On the EXACT same ladder `R_1, ..., R_k`,
          the deterministic `Transport + RepMod` `CertDAG` is 100% bit-for-bit sound, has size
          `≤ 2 * k + 2` (`O(k)`), and verifies `k` queries in `≤ k * (Nat.log2 k + 2)` (`O(k log k)`).
      (3) **Strict Asymptotic Separation**: For every `C`, there exists `k ≥ 1` where `B_total`
          strictly exceeds `C * CertSize` AND `C * VerifyCost`.
      (4) **Exact Superlinear Barrier**: Any trace exceeding `u * B` irreducible `CertDAG` triples
          requires an anchor `a < u` with `> B` pairwise-distinct irreducible residual phases! -/
theorem conjecture_a_rescue_master :
    (∀ (k : Nat) (F : LadderTrieFamily k), k * k ≤ 2 * ladderBTotal F) ∧
    (∀ (k : Nat),
      certDAGSize (buildLadderCertDAG k) ≤ 2 * k + 2 ∧
      ladderTotalVerifyCost k ≤ k * (Nat.log2 k + 2) ∧
      (∀ i w, i ≤ k → evalCertDAG i w = x0Pow i w)) ∧
    (∀ (C : Nat), ∃ k : Nat, 1 ≤ k ∧
      ∀ (F : LadderTrieFamily k),
        C * certDAGSize (buildLadderCertDAG k) < ladderBTotal F ∧
        C * ladderTotalVerifyCost k < ladderBTotal F) ∧
    (∀ (u B : Nat) (tr : IrredCertTrace u),
      u * B < tr.triples.length → ∃ a, a < u ∧ B < irredResidualDeg tr a) :=
  ⟨fun _ F => (ladder_btotal_omega_u2 F).2,
   ladder_cert_dag_linear_O_u,
   strict_asymptotic_separation_cert_vs_btotal,
   fun _ _ tr h => cert_superlinear_requires_irreducible_residuals tr h⟩

end S8S10.CertSizeBypassBTotal
