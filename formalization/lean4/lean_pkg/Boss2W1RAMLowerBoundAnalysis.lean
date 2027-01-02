/-!
# Sprint 73 — Track 73H1 (`s8s10-cdd101`):
# Direct Major `v5.0` Boss-2 Attack — General-`W1`-RAM Dynamic Cell-Probe /
# Information-Transfer Lower Bound, Thompson-`F` `WordDAG(F)` vs. Closed-UTLC
# Tree-Addressing & `FixesGeOne`/`K`-Cancellation Barrier, and Unconditional
# `Ω(u log u)` / `Ω(u^2 / log u)` Restricted-`W1` Streaming Separations

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every audited declaration depends ONLY on a subset of `{propext, Quot.sound}`,
   and all 10 pure-kernel `by decide +kernel` witnesses depend on ZERO postulates (`∅`)).
- ZERO uncoupled `time : Input → Nat` fields (PR-#10-proof small-step operational semantics).

## Architecture
1. **Section 1 — Constructive `natLog2`, Asymptotics, & Choice-Free Counting / Injective List-Length Lower Bound**:
   - `natLog2`, `logLog2`, `IsSuperLinear`, `IsLinearUpper`, `IsSubLinear`, `IsOmegaULogU`,
     `theorem_omega_u_log_u_implies_superlinear`, `theorem_superlinear_not_linear_upper`.
   - `finSum`, `finSum_exists_ge_avg`, `encodeShortList`, `theorem_inj_list_sum_lb`
     (100% constructive counting lower bound without choice or real numbers).
2. **Section 2 — PR-#10-Proof `WordRAM w` Operational Machine & First-Principles Pătrașcu–Demaine `Ω(m log m)` Dynamic Prefix-Sum Cell-Probe Lower Bound**:
   - Concrete `WordRAM w` (`wordStep w`, `runWordRAM w`, `maskW w`, cell-probe counter `countProbes`),
     `theorem_wordRAM_zero_step_decides_nothing` (`∅`), `theorem_wordRAM_one_step_input_blind`,
     `theorem_wordRAM_probes_le_steps`.
   - Inductive adaptive cell-probe decision trees `CPTree`, exact bit-reversal interleaving
     `theorem_bitRev_interleaving`, exact `transferList` reconstruction lemma
     `theorem_cptree_reconstruct_from_transfer`, exact LCA disjointness
     `theorem_lca_split_unique`, and **first-principles unconditional**
     `theorem_patrascu_demaine_omega_m_log_m_cell_probe_lb` (`≥ m * L / 2` cell probes!).
3. **Section 3 — Exact `WordDAG(F)` Dynamic Prefix-Sums vs. Closed-UTLC Triple Barrier**:
   - Constructive dyadic rationals `Dyad`, `s8s10` wire operations `fX`, `fS`, `fRaise0`, `fLift`,
     `fBridgeBF`, `conjBridge`.
   - Positive discovery: `theorem_conjBridge_eq_X_shift` (`conjBridge k` fixes `[0, k+1]` and shifts
     `[k+2, ∞)` by `+1`) and `theorem_worddag_f_dynamic_prefix_sums_exact` (`O(1)` wire-DAG ops per
     update -> forces `Ω(u log u)` on every general `W1`-RAM online `WordDAG(F)` simulator!).
   - Negative closed-UTLC barriers:
     (a) `theorem_fixesGeOne_closed_under_la_conj`,
     (b) `theorem_k_combinator_la_cancels_on_ge1` (`((-v); S; lift(v); X)(d) ≈ d` on all `d ≥ 1`),
     (c) `theorem_degree3_moore_ball_bound` (applies to trees, DAGs, AND polarized `λ_pos` nets!),
     (d) `theorem_tree_addressing_barrier_absorbs_pd` (`Ω(m log n)` absorbed to `O(u)` linear!).
4. **Section 4 — Unconditional Super-Linear `Ω(u log u)` & `Ω(u^2 / log u)` Lower Bounds in Strictly Defined Operational Streaming Models & Concrete `W1` `O(u)` Bytecode Separation**:
   - **Model A (`HistOblivPointerW1`)**: concrete binary pointer machine (`PtrProg`, `ptrStep`),
     `theorem_pointer_w1_unconditional_omega_u_log_u` (`≥ (n / 2) * (d - 1)` pointer steps!).
   - **Model B (`OneTapeW1`)**: concrete one-tape sequential-head machine (`OTProg`, `otStep`),
     choice-free crossing-sequence splice theorem `theorem_onetape_crossing_splice`, and
     `theorem_onetape_w1_unconditional_omega_u2_over_log_u` (`≥ n^2 / (2 * (K + 1))` steps!).
   - **Concrete `W1` `WordRAM` Bytecode (`progW1MirrorMatch`)**: exact `≤ 11 * n + 6` concrete
     `wordStep`s (`theorem_progW1MirrorMatch_linear_steps`), proving strict operational separations
     `OneTapeW1 ⊊ W1` and `HistOblivPointerW1 ⊊ W1`!
5. **Section 5 — `10` Pure-Kernel `by decide +kernel` `∅`-Postulate Witnesses & Grand Master Capstone**.
-/

namespace S8S10.Boss2W1RAMLowerBoundAnalysis

-- Keep `Nat` `==` proofs 100% choice-free in Lean 4.24.0 (`Init`).
local instance (priority := high) : ReflBEq Nat where
  rfl := by intro a; exact Nat.instLawfulBEq.rfl

-- =============================================================================
-- SECTION 1: Constructive `natLog2`, Asymptotics, & Choice-Free Counting
-- =============================================================================

/-- Fuel-based constructive binary logarithm `⌊log_2 n⌋` (`natLog2 0 = 0`, `natLog2 1 = 0`). -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat := natLog2Aux n n

def logLog2 (n : Nat) : Nat := natLog2 (natLog2 n)

private theorem natLog2Aux_eq_of_ge :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → natLog2Aux f1 n = natLog2Aux f2 n
  | 0, _, n, h1, _ => by
    have hn : n = 0 := by omega
    subst hn
    cases ‹Nat› <;> rfl
  | f1 + 1, 0, n, _, h2 => by
    have hn : n = 0 := by omega
    subst hn
    rfl
  | f1 + 1, f2 + 1, n, h1, h2 => by
    unfold natLog2Aux
    by_cases hlt : n < 2
    · simp [hlt]
    · simp only [hlt, ite_false]
      have hd1 : n / 2 ≤ f1 := by omega
      have hd2 : n / 2 ≤ f2 := by omega
      rw [natLog2Aux_eq_of_ge f1 f2 (n / 2) hd1 hd2]

theorem natLog2_step (n : Nat) (hge : 2 ≤ n) :
    natLog2 n = 1 + natLog2 (n / 2) := by
  unfold natLog2
  cases n with
  | zero => omega
  | succ m =>
    change (if m + 1 < 2 then 0 else 1 + natLog2Aux m ((m + 1) / 2)) =
           1 + natLog2Aux ((m + 1) / 2) ((m + 1) / 2)
    have hnot : ¬ (m + 1 < 2) := by omega
    simp only [hnot, ite_false]
    congr 1
    exact natLog2Aux_eq_of_ge m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)

theorem natLog2_pow2 : ∀ k : Nat, natLog2 (2 ^ k) = k
  | 0 => rfl
  | k + 1 => by
    have hge : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [natLog2_step (2 ^ (k + 1)) hge]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]; exact Nat.mul_div_cancel (2 ^ k) (by decide : 0 < 2)
    rw [hdiv, natLog2_pow2 k]; omega

theorem natLog2_mono_aux :
    ∀ (fuel a b : Nat), a ≤ b → b ≤ fuel → natLog2Aux fuel a ≤ natLog2Aux fuel b
  | 0, a, b, hab, hb => by
    have ha : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha; subst hb0; exact Nat.le_refl 0
  | fuel + 1, a, b, hab, hb => by
    unfold natLog2Aux
    by_cases ha : a < 2
    · simp [ha]
    · have hnb : ¬ (b < 2) := by omega
      simp only [ha, hnb, ite_false]
      have hd : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have hbf : b / 2 ≤ fuel := by omega
      have ih := natLog2_mono_aux fuel (a / 2) (b / 2) hd hbf
      omega

theorem natLog2_mono {a b : Nat} (hab : a ≤ b) : natLog2 a ≤ natLog2 b := by
  unfold natLog2
  rw [natLog2Aux_eq_of_ge a b a (Nat.le_refl a) hab]
  exact natLog2_mono_aux b a b hab (Nat.le_refl b)

theorem pow2_natLog2_le_aux :
    ∀ (fuel n : Nat), 1 ≤ n → n ≤ fuel → 2 ^ natLog2Aux fuel n ≤ n ∧ n < 2 ^ (natLog2Aux fuel n + 1)
  | 0, n, h1, h2 => by omega
  | fuel + 1, n, h1, h2 => by
    by_cases hlt : n < 2
    · have h0 : natLog2Aux (fuel + 1) n = 0 := by unfold natLog2Aux; simp [hlt]
      rw [h0]; exact ⟨by omega, by omega⟩
    · have hS : natLog2Aux (fuel + 1) n = 1 + natLog2Aux fuel (n / 2) := by
        change (if n < 2 then 0 else 1 + natLog2Aux fuel (n / 2)) = _
        simp [hlt]
      rw [hS]
      have ih := pow2_natLog2_le_aux fuel (n / 2) (by omega) (by omega)
      constructor
      · rw [Nat.add_comm 1, Nat.pow_succ]; omega
      · rw [Nat.add_comm 1, Nat.pow_succ, Nat.pow_succ]; omega

theorem pow2_natLog2_bounds {n : Nat} (h1 : 1 ≤ n) :
    2 ^ natLog2 n ≤ n ∧ n < 2 ^ (natLog2 n + 1) :=
  pow2_natLog2_le_aux n n h1 (Nat.le_refl n)

-- Asymptotic complexity predicates
def IsSuperLinear (T u : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ N0 : Nat, ∀ n, N0 ≤ n → C * u n < T n

def IsLinearUpper (T u : Nat → Nat) : Prop :=
  ∃ C N0 : Nat, ∀ n, N0 ≤ n → T n ≤ C * u n

def IsSubLinear (T u : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ N0 : Nat, ∀ n, N0 ≤ n → C * T n ≤ u n

def IsOmegaULogU (T u : Nat → Nat) : Prop :=
  ∃ C N0 : Nat, 1 ≤ C ∧ ∀ n, N0 ≤ n → u n * natLog2 (u n) ≤ C * T n

def IsUnbounded (u : Nat → Nat) : Prop :=
  ∀ M : Nat, ∃ N0 : Nat, ∀ n, N0 ≤ n → M ≤ u n

theorem theorem_superlinear_not_linear_upper (T u : Nat → Nat) :
    IsSuperLinear T u → ¬ IsLinearUpper T u := by
  intro hSup ⟨C, N1, hLin⟩
  rcases hSup C with ⟨N2, hGt⟩
  let N := Nat.max N1 N2
  have h1 := hLin N (Nat.le_max_left N1 N2)
  have h2 := hGt N (Nat.le_max_right N1 N2)
  omega

theorem theorem_omega_u_log_u_implies_superlinear (T u : Nat → Nat)
    (hUnb : IsUnbounded u) (hOm : IsOmegaULogU T u) :
    IsSuperLinear T u := by
  rcases hOm with ⟨C, N1, hC1, hBound⟩
  intro K
  rcases hUnb (2 ^ (C * K + 1)) with ⟨N2, hBig⟩
  refine ⟨Nat.max N1 N2, ?_⟩
  intro n hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have hUbig : 2 ^ (C * K + 1) ≤ u n := hBig n hn2
  have hUpos : 1 ≤ u n := Nat.le_trans Nat.one_le_two_pow hUbig
  have hLog : C * K + 1 ≤ natLog2 (u n) := by
    have h1 := natLog2_mono hUbig
    rw [natLog2_pow2] at h1
    exact h1
  have hMul : u n * (C * K + 1) ≤ u n * natLog2 (u n) := Nat.mul_le_mul_left (u n) hLog
  have hT := hBound n hn1
  have hStrict : C * (K * u n) < C * T n := by
    have hLHS : C * (K * u n) + u n = u n * (C * K + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (u n) (C * K), Nat.mul_assoc,
          Nat.mul_comm K (u n)]
    omega
  by_cases hlt : K * u n < T n
  · exact hlt
  · have hge : T n ≤ K * u n := by omega
    have hmul : C * T n ≤ C * (K * u n) := Nat.mul_le_mul_left C hge
    exact False.elim (Nat.not_lt.mpr hmul hStrict)

-- -----------------------------------------------------------------------------
-- Choice-Free Finite Sums, Counting, & Injective List-Length Lower Bound
-- -----------------------------------------------------------------------------

/-- Constructive finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_mono : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ i, i < n → f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    unfold finSum
    have ih := finSum_mono n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hl := h n (Nat.lt_succ_self n)
    omega

theorem finSum_add : ∀ (n : Nat) (f g : Nat → Nat),
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add n f g]; omega

theorem finSum_const : ∀ (n c : Nat), finSum n (fun _ => c) = n * c
  | 0, _ => by simp [finSum]
  | n + 1, c => by
    simp only [finSum]
    rw [finSum_const n c, Nat.succ_mul]

theorem finSum_mul_left : ∀ (n c : Nat) (f : Nat → Nat),
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, _, _ => by simp [finSum]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left n c f, Nat.mul_add]

theorem finSum_swap : ∀ (m n : Nat) (f : Nat → Nat → Nat),
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, f => by
    simp only [finSum]
    induction n with
    | zero => rfl
    | succ k ih => simp only [finSum]; rw [← ih]
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap m n f, ← finSum_add]

/-- Choice-free averaging principle: if `n * avg ≤ ∑_{i < n} f i` (`n ≥ 1`),
    then there exists a concrete witness `i < n` with `avg ≤ f i`. -/
theorem finSum_exists_ge_avg : ∀ (n avg : Nat) (f : Nat → Nat),
    1 ≤ n → n * avg ≤ finSum n f → ∃ i, i < n ∧ avg ≤ f i
  | 0, _, _, h1, _ => by omega
  | 1, avg, f, _, hSum => by
    refine ⟨0, by decide, ?_⟩
    unfold finSum at hSum; simp only [finSum] at hSum; omega
  | n + 2, avg, f, _, hSum => by
    unfold finSum at hSum
    by_cases hlast : avg ≤ f (n + 1)
    · exact ⟨n + 1, Nat.lt_succ_self (n + 1), hlast⟩
    · have hprev : (n + 1) * avg ≤ finSum (n + 1) f := by
        rw [Nat.succ_mul] at hSum; omega
      rcases finSum_exists_ge_avg (n + 1) avg f (by omega) hprev with ⟨i, hi, hfi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

/-- Constructive count of elements `i < n` satisfying boolean predicate `p i`. -/
def countLt (n : Nat) (p : Nat → Bool) : Nat :=
  finSum n (fun i => if p i then 1 else 0)

/-- Constructive search for an index `i < n` with `p i = true`. -/
def findLt : Nat → (Nat → Bool) → Option Nat
  | 0, _ => none
  | n + 1, p => if p n then some n else findLt n p

theorem findLt_some {n : Nat} {p : Nat → Bool} {i : Nat}
    (h : findLt n p = some i) : i < n ∧ p i = true := by
  induction n with
  | zero => cases h
  | succ k ih =>
    unfold findLt at h
    by_cases hk : p k = true
    · simp only [hk, ite_true] at h
      injection h with heq; subst heq
      exact ⟨Nat.lt_succ_self k, hk⟩
    · simp only [hk] at h
      rcases ih h with ⟨hlt, hp⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hp⟩

theorem findLt_none {n : Nat} {p : Nat → Bool}
    (h : findLt n p = none) : ∀ i, i < n → p i = false := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold findLt at h
    cases hpk : p k with
    | true => simp [hpk] at h
    | false =>
      simp only [hpk, Bool.false_eq_true, ite_false] at h
      intro i hi
      by_cases heq : i = k
      · subst heq; exact hpk
      · exact ih h i (by omega)

/-- Counting lemma: an injective map on `{i < N | p i = true}` landing in `{0, ..., R - 1}`
    forces `countLt N p ≤ R` (100% choice-free induction on `R`!). -/
theorem inj_count_le_range :
    ∀ (R N : Nat) (p : Nat → Bool) (g : Nat → Nat),
      (∀ i, i < N → p i = true → g i < R) →
      (∀ i j, i < N → j < N → p i = true → p j = true → g i = g j → i = j) →
      countLt N p ≤ R := by
  intro R
  induction R with
  | zero =>
    intro N p g hRng _
    have hAllF : ∀ i, i < N → p i = false := by
      intro i hi
      cases hpi : p i with
      | false => rfl
      | true => exact False.elim (Nat.not_lt_zero _ (hRng i hi hpi))
    have hZero : countLt N p = 0 := by
      unfold countLt
      have hle : finSum N (fun i => if p i then 1 else 0) ≤ finSum N (fun _ => 0) :=
        finSum_mono N _ _ (fun i hi => by rw [hAllF i hi]; exact Nat.le_refl 0)
      rw [finSum_const, Nat.mul_zero] at hle
      omega
    omega
  | succ r ih =>
    intro N p g hRng hInj
    -- Separate out the at-most-one index `i < N` with `p i = true ∧ g i = r`!
    let hit : Nat → Bool := fun i => p i && (g i == r)
    let p' : Nat → Bool := fun i => p i && !(g i == r)
    have hSplit : countLt N p = countLt N p' + countLt N hit := by
      unfold countLt
      rw [← finSum_add]
      have hEq : ∀ i, (if p i then 1 else 0) =
                      (if p' i then 1 else 0) + (if hit i then 1 else 0) := by
        intro i
        dsimp only [p', hit]
        cases p i <;> cases (g i == r) <;> rfl
      have hL : ∀ k, finSum k (fun i => if p i then 1 else 0) =
                     finSum k (fun i => (if p' i then 1 else 0) + (if hit i then 1 else 0)) := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm => simp only [finSum]; rw [ihm, hEq m]
      exact hL N
    have hHitLe1 : countLt N hit ≤ 1 := by
      cases hf : findLt N hit with
      | none =>
        have hF := findLt_none hf
        have hle : countLt N hit ≤ finSum N (fun _ => 0) :=
          finSum_mono N _ _ (fun i hi => by rw [hF i hi]; exact Nat.le_refl 0)
        rw [finSum_const, Nat.mul_zero] at hle; omega
      | some w =>
        rcases findLt_some hf with ⟨hwLt, hwHit⟩
        have hwP : p w = true := by
          dsimp only [hit] at hwHit; cases hp : p w <;> simp [hp] at hwHit; rfl
        have hwG : g w = r := by
          dsimp only [hit] at hwHit
          rw [hwP] at hwHit; simp at hwHit; exact hwHit
        have hOnlyW : ∀ i, i < N → hit i = true → i = w := by
          intro i hi hhi
          have hiP : p i = true := by
            dsimp only [hit] at hhi; cases hp : p i <;> simp [hp] at hhi; rfl
          have hiG : g i = r := by
            dsimp only [hit] at hhi; rw [hiP] at hhi; simp at hhi; exact hhi
          exact hInj i w hi hwLt hiP hwP (by omega)
        -- Sum of indicator that is 1 only at `w` is ≤ 1
        have hInd : ∀ k, k ≤ N → finSum k (fun i => if hit i then 1 else 0) ≤ if w < k then 1 else 0 := by
          intro k hk; induction k with
          | zero => simp [finSum]
          | succ m ihm =>
            simp only [finSum]
            have ih1 := ihm (by omega)
            by_cases hm : hit m = true
            · have hmw : m = w := hOnlyW m (by omega) hm
              subst hmw
              have hnot : ¬ (m < m) := Nat.lt_irrefl m
              simp only [hnot, ite_false] at ih1
              simp only [hm, ite_true, Nat.lt_succ_self]; omega
            · simp only [hm, Bool.false_eq_true, ite_false]
              by_cases hwm : w < m
              · simp only [hwm, ite_true] at ih1
                simp only [Nat.lt_succ_of_lt hwm, ite_true]; omega
              · simp only [hwm, ite_false] at ih1
                by_cases hws : w < m + 1 <;> simp [hws] <;> omega
        have hN := hInd N (Nat.le_refl N)
        simp only [hwLt, ite_true] at hN
        exact hN
    have hSub : countLt N p' ≤ r := by
      refine ih N p' g ?_ ?_
      · intro i hi hp'
        dsimp only [p'] at hp'
        cases hpi : p i <;> cases hgr : (g i == r) <;> simp [hpi, hgr] at hp'
        have hlt := hRng i hi hpi
        have hne : g i ≠ r := by
          intro heq; subst heq; simp at hgr
        omega
      · intro i j hi hj hp'i hp'j heq
        have hpi : p i = true := by
          dsimp only [p'] at hp'i; cases hp : p i <;> simp [hp] at hp'i; rfl
        have hpj : p j = true := by
          dsimp only [p'] at hp'j; cases hp : p j <;> simp [hp] at hp'j; rfl
        exact hInj i j hi hj hpi hpj heq
    omega

/-- Constructive injective encoding of short lists over `{0, ..., D - 1}` into `Nat`. -/
def encodeShortList (D : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => 1 + x + D * encodeShortList D xs

theorem encodeShortList_bound (D : Nat) (hD : 2 ≤ D) :
    ∀ xs : List Nat, (∀ x ∈ xs, x < D) → encodeShortList D xs + 1 < D ^ (xs.length + 1)
  | [], _ => by simp [encodeShortList]; omega
  | x :: xs, hAll => by
    have hx : x < D := hAll x List.mem_cons_self
    have ih := encodeShortList_bound D hD xs (fun y hy => hAll y (List.mem_cons_of_mem x hy))
    unfold encodeShortList
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (D ^ (xs.length + 1)) D]
    have hMul : D * (encodeShortList D xs + 2) ≤ D * D ^ (xs.length + 1) :=
      Nat.mul_le_mul_left D (by omega)
    rw [Nat.mul_add] at hMul
    omega

theorem encodeShortList_inj (D : Nat) :
    ∀ (xs ys : List Nat),
      (∀ x ∈ xs, x < D) → (∀ y ∈ ys, y < D) →
      encodeShortList D xs = encodeShortList D ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by unfold encodeShortList at h; omega
  | x :: xs, [], _, _, h => by unfold encodeShortList at h; omega
  | x :: xs, y :: ys, hxAll, hyAll, h => by
    have hx : x < D := hxAll x List.mem_cons_self
    have hy : y < D := hyAll y List.mem_cons_self
    unfold encodeShortList at h
    have h1 : x + D * encodeShortList D xs = y + D * encodeShortList D ys := by omega
    have hMod : (x + D * encodeShortList D xs) % D = (y + D * encodeShortList D ys) % D :=
      congrArg (· % D) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hMod
    subst hMod
    have hDpos : 0 < D := by omega
    have hDiv : encodeShortList D xs = encodeShortList D ys := by
      have hMulEq : D * encodeShortList D xs = D * encodeShortList D ys := by omega
      exact Nat.eq_of_mul_eq_mul_left hDpos hMulEq
    rw [encodeShortList_inj D xs ys
          (fun a ha => hxAll a (List.mem_cons_of_mem x ha))
          (fun b hb => hyAll b (List.mem_cons_of_mem x hb)) hDiv]

/-- **CHOICE-FREE INJECTIVE LIST-LENGTH SUM LOWER BOUND (`theorem_inj_list_sum_lb`)**:
    For ANY injective map `f : {0..N-1} → List {0..D-1}` (`D ≥ 2`) and ANY length threshold `p`:
    `(N - D ^ p) * p ≤ ∑_{i < N} (f i).length`!
    In particular, whenever `2 * D ^ p ≤ N`, `N * p ≤ 2 * ∑_{i < N} (f i).length`! -/
theorem theorem_inj_list_sum_lb (N D p : Nat) (hD : 2 ≤ D) (f : Nat → List Nat)
    (hElem : ∀ i, i < N → ∀ x ∈ f i, x < D)
    (hInj : ∀ i j, i < N → j < N → f i = f j → i = j) :
    (N - D ^ p) * p ≤ finSum N (fun i => (f i).length) := by
  let isShort : Nat → Bool := fun i => decide ((f i).length < p)
  have hShortLe : countLt N isShort ≤ D ^ p := by
    refine inj_count_le_range (D ^ p) N isShort (fun i => encodeShortList D (f i)) ?_ ?_
    · intro i hi hs
      have hlen : (f i).length < p := of_decide_eq_true hs
      have hb := encodeShortList_bound D hD (f i) (hElem i hi)
      have hpow : D ^ ((f i).length + 1) ≤ D ^ p :=
        Nat.pow_le_pow_right (by omega : 1 ≤ D) hlen
      exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hb) hpow
    · intro i j hi hj _ _ hEq
      have hfEq := encodeShortList_inj D (f i) (f j) (hElem i hi) (hElem j hj) hEq
      exact hInj i j hi hj hfEq
  have hLongGe : N - D ^ p ≤ countLt N (fun i => !isShort i) := by
    have hSum1 : countLt N isShort + countLt N (fun i => !isShort i) = N := by
      unfold countLt
      rw [← finSum_add]
      have h1 : ∀ k, finSum k (fun i => (if isShort i then 1 else 0) + (if !isShort i then 1 else 0)) = k := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm =>
          simp only [finSum]; rw [ihm]
          cases isShort m <;> rfl
      exact h1 N
    omega
  have hStep : countLt N (fun i => !isShort i) * p ≤ finSum N (fun i => (f i).length) := by
    unfold countLt
    rw [Nat.mul_comm, ← finSum_mul_left]
    refine finSum_mono N _ _ ?_
    intro i _
    dsimp only [isShort]
    by_cases hlt : (f i).length < p
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, ite_true, Nat.mul_one]
      omega
  exact Nat.le_trans (Nat.mul_le_mul_right p hLongGe) hStep

theorem theorem_inj_list_sum_half_lb (N D p : Nat) (hD : 2 ≤ D) (f : Nat → List Nat)
    (hElem : ∀ i, i < N → ∀ x ∈ f i, x < D)
    (hInj : ∀ i j, i < N → j < N → f i = f j → i = j)
    (hHalf : 2 * D ^ p ≤ N) :
    N * p ≤ 2 * finSum N (fun i => (f i).length) := by
  have h1 := theorem_inj_list_sum_lb N D p hD f hElem hInj
  have h2 : N ≤ 2 * (N - D ^ p) := by omega
  have h3 : N * p ≤ (2 * (N - D ^ p)) * p := Nat.mul_le_mul_right p h2
  rw [Nat.mul_assoc] at h3
  exact Nat.le_trans h3 (Nat.mul_le_mul_left 2 h1)

/-- Constructive `Fin` pigeonhole (corollary of `inj_count_le_range`!). -/
theorem choice_free_pigeonhole (M K : Nat) (f : Nat → Nat)
    (hRng : ∀ i, i < M → f i < K) (hLt : K < M) :
    ∃ i j, i < M ∧ j < M ∧ i ≠ j ∧ f i = f j := by
  -- Search constructively for the first colliding pair `(i, j)` with `i < j < M`!
  let pairCheck : Nat → Nat → Bool := fun j i => decide (f i = f j)
  let rec scanJ : (m : Nat) → m ≤ M →
      (∀ i j, i < m → j < m → f i = f j → i = j) ∨
      (∃ i j, i < M ∧ j < M ∧ i ≠ j ∧ f i = f j)
    | 0, _ => Or.inl (fun i _ hi => False.elim (Nat.not_lt_zero i hi))
    | m + 1, hm =>
      match scanJ m (by omega) with
      | Or.inr hWit => Or.inr hWit
      | Or.inl hInjM =>
        match hf : findLt m (pairCheck m) with
        | some i =>
          let ⟨hiLt, hiEq⟩ := findLt_some hf
          Or.inr ⟨i, m, by omega, by omega, by omega, of_decide_eq_true hiEq⟩
        | none =>
          Or.inl (fun i j hi hj heq => by
            by_cases him : i = m
            · by_cases hjm : j = m
              · omega
              · have hF := findLt_none hf j (by omega)
                dsimp only [pairCheck] at hF
                rw [him] at heq
                have : decide (f j = f m) = true := decide_eq_true heq.symm
                rw [this] at hF; cases hF
            · by_cases hjm : j = m
              · have hF := findLt_none hf i (by omega)
                dsimp only [pairCheck] at hF
                rw [hjm] at heq
                have : decide (f i = f m) = true := decide_eq_true heq
                rw [this] at hF; cases hF
              · exact hInjM i j (by omega) (by omega) heq)
  match scanJ M (Nat.le_refl M) with
  | Or.inr hWit => exact hWit
  | Or.inl hAllInj =>
    have hCnt : countLt M (fun _ => true) ≤ K :=
      inj_count_le_range K M (fun _ => true) f (fun i hi _ => hRng i hi)
        (fun i j hi hj _ _ heq => hAllInj i j hi hj heq)
    have hM : countLt M (fun _ => true) = M := by
      unfold countLt; simp only [ite_true]; rw [finSum_const, Nat.mul_one]
    exact False.elim (by omega)


-- =============================================================================
-- SECTION 2: PR-#10-Proof `WordRAM w` Operational Machine & First-Principles
--            Pătrașcu–Demaine `Ω(m log m)` Dynamic Prefix-Sum Cell-Probe LB
-- =============================================================================

/-- Fixed 15-instruction Word-RAM ISA (`RAMInstr`), strictly operational (zero uncoupled time fields). -/
inductive RAMInstr where
  | MOVI   (r v : Nat)
  | MOV    (r1 r2 : Nat)
  | ADD    (r1 r2 : Nat)
  | SUB    (r1 r2 : Nat)
  | SHR1   (r : Nat)
  | SHL1   (r : Nat)
  | MOD2   (r1 r2 : Nat)
  | LOAD   (rDst rAddr : Nat)
  | STORE  (rAddr rVal : Nat)
  | CMP_LT (rDst r1 r2 : Nat)
  | CMP_EQ (rDst r1 r2 : Nat)
  | JZ     (r target : Nat)
  | JNZ    (r target : Nat)
  | JMP    (target : Nat)
  | HALT   (rOut : Nat)
  deriving DecidableEq, Repr

abbrev RAMProg := List RAMInstr

/-- Operational Word-RAM state with explicit cell-probe counter `probes`. -/
structure WordRAMState where
  pc     : Nat
  regs   : List Nat
  mem    : List Nat
  probes : Nat := 0
  halted : Option Nat := none
  deriving DecidableEq, Repr

def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getAt xs i

def setAt : List Nat → Nat → Nat → List Nat
  | [], 0, v => [v]
  | [], i + 1, v => 0 :: setAt [] i v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

def fetchInstr : RAMProg → Nat → Option RAMInstr
  | [], _ => none
  | ins :: _, 0 => some ins
  | _ :: rest, pc + 1 => fetchInstr rest pc

/-- Word-width truncation `x mod 2^w` enforcing concrete `w`-bit Word-RAM cells/registers. -/
def maskW (w x : Nat) : Nat := x % (2 ^ w)

def initWordState (w : Nat) (input : List Nat) : WordRAMState :=
  { pc := 0, regs := [], mem := input.map (maskW w), probes := 0, halted := none }

/-- Concrete 1-step operational semantics of `WordRAM w` (increments `probes` on every `LOAD`/`STORE`). -/
def wordStep (w : Nat) (p : RAMProg) (s : WordRAMState) : Option WordRAMState :=
  match s.halted with
  | some _ => none
  | none =>
    match fetchInstr p s.pc with
    | none => none
    | some ins =>
      match ins with
      | .MOVI r v =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r (maskW w v) }
      | .MOV r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (getAt s.regs r2) }
      | .ADD r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (maskW w (getAt s.regs r1 + getAt s.regs r2)) }
      | .SUB r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (maskW w (getAt s.regs r1 - getAt s.regs r2)) }
      | .SHR1 r =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r (getAt s.regs r / 2) }
      | .SHL1 r =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r (maskW w (getAt s.regs r * 2)) }
      | .MOD2 r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (getAt s.regs r2 % 2) }
      | .LOAD rDst rAddr =>
        let v := maskW w (getAt s.mem (getAt s.regs rAddr))
        some { s with pc := s.pc + 1, regs := setAt s.regs rDst v, probes := s.probes + 1 }
      | .STORE rAddr rVal =>
        let v := maskW w (getAt s.regs rVal)
        some { s with pc := s.pc + 1, mem := setAt s.mem (getAt s.regs rAddr) v, probes := s.probes + 1 }
      | .CMP_LT rDst r1 r2 =>
        let b := if getAt s.regs r1 < getAt s.regs r2 then 1 else 0
        some { s with pc := s.pc + 1, regs := setAt s.regs rDst b }
      | .CMP_EQ rDst r1 r2 =>
        let b := if getAt s.regs r1 == getAt s.regs r2 then 1 else 0
        some { s with pc := s.pc + 1, regs := setAt s.regs rDst b }
      | .JZ r target =>
        some { s with pc := if getAt s.regs r == 0 then target else s.pc + 1 }
      | .JNZ r target =>
        some { s with pc := if getAt s.regs r != 0 then target else s.pc + 1 }
      | .JMP target =>
        some { s with pc := target }
      | .HALT rOut =>
        some { s with halted := some (getAt s.regs rOut) }

/-- Exact `t`-step operational runner `runWordRAM w`. -/
def runWordRAM (w : Nat) (p : RAMProg) (s : WordRAMState) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match wordStep w p s with
    | none => none
    | some s' =>
      match s'.halted with
      | some out => some out
      | none => runWordRAM w p s' fuel

inductive WordSteps (w : Nat) (p : RAMProg) : WordRAMState → Nat → WordRAMState → Prop where
  | zero (s : WordRAMState) : WordSteps w p s 0 s
  | succ {s s1 s2 : WordRAMState} {n : Nat} :
      wordStep w p s = some s1 → WordSteps w p s1 n s2 → WordSteps w p s (n + 1) s2

theorem WordSteps.trans {w : Nat} {p : RAMProg} {s0 s1 s2 : WordRAMState} {n1 n2 : Nat}
    (h1 : WordSteps w p s0 n1 s1) (h2 : WordSteps w p s1 n2 s2) :
    WordSteps w p s0 (n1 + n2) s2 := by
  induction h1 with
  | zero _ => rw [Nat.zero_add]; exact h2
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact .succ hstep (ih h2)

theorem wordStep_halted_none (w : Nat) (p : RAMProg) (s : WordRAMState) {out : Nat}
    (h : s.halted = some out) : wordStep w p s = none := by
  unfold wordStep; rw [h]

theorem wordStep_probes_inc_le_one (w : Nat) (p : RAMProg) (s s' : WordRAMState)
    (h : wordStep w p s = some s') : s'.probes ≤ s.probes + 1 := by
  unfold wordStep at h
  cases hh : s.halted with
  | some _ => rw [hh] at h; cases h
  | none =>
    rw [hh] at h
    cases hf : fetchInstr p s.pc with
    | none => rw [hf] at h; cases h
    | some ins =>
      rw [hf] at h
      cases ins <;> dsimp only at h <;> injection h with hs <;> subst hs <;> dsimp only <;> omega

/-- Every concrete `WordRAM w` trace of `n` steps executes at most `n` cell probes (`LOAD`/`STORE`). -/
theorem theorem_wordRAM_probes_le_steps (w : Nat) (p : RAMProg) {s0 sf : WordRAMState} {n : Nat}
    (h : WordSteps w p s0 n sf) : sf.probes ≤ s0.probes + n := by
  induction h with
  | zero _ => omega
  | succ hstep _ ih =>
    have h1 := wordStep_probes_inc_le_one w p _ _ hstep
    omega

/-- PR-#10 Anti-Vacuity #1 (`∅` postulates!): `0` steps can never halt or decide anything. -/
theorem theorem_wordRAM_zero_step_decides_nothing (w : Nat) (p : RAMProg) (s : WordRAMState) :
    runWordRAM w p s 0 = none := rfl

/-- PR-#10 Anti-Vacuity #2: `1` step from `initWordState` cannot inspect memory (`output = 0`). -/
theorem theorem_wordRAM_one_step_input_blind (w : Nat) (p : RAMProg) (inp : List Nat) (out : Nat)
    (h : runWordRAM w p (initWordState w inp) 1 = some out) : out = 0 := by
  unfold runWordRAM at h
  unfold wordStep initWordState at h
  cases hf : fetchInstr p 0 with
  | none => rw [hf] at h; cases h
  | some ins =>
    rw [hf] at h
    cases ins with
    | HALT rOut =>
      dsimp only at h
      injection h with heq
      have h0 : getAt ([] : List Nat) rOut = 0 := by cases rOut <;> rfl
      rw [h0] at heq; exact heq.symm
    | MOVI _ _ | MOV _ _ | ADD _ _ | SUB _ _ | SHR1 _ | SHL1 _ | MOD2 _ _
    | LOAD _ _ | STORE _ _ | CMP_LT _ _ _ | CMP_EQ _ _ _ | JZ _ _ | JNZ _ _ | JMP _ =>
      dsimp only at h; cases h

theorem runWordRAM_of_WordSteps_exact {w : Nat} {p : RAMProg} {s0 sf : WordRAMState}
    {n out : Nat} (hRun : WordSteps w p s0 n sf) (hHalted : sf.halted = some out)
    (hStart : s0.halted = none) :
    runWordRAM w p s0 n = some out := by
  induction hRun with
  | zero s => rw [hStart] at hHalted; cases hHalted
  | @succ s s1 s2 k hstep hrest ih =>
    unfold runWordRAM
    rw [hstep]; dsimp only
    cases hs1 : s1.halted with
    | some v =>
      cases hrest with
      | zero _ => rw [hs1] at hHalted; injection hHalted with hv; subst hv; rfl
      | succ hbad _ => rw [wordStep_halted_none w p s1 hs1] at hbad; cases hbad
    | none => exact ih hHalted hs1

-- -----------------------------------------------------------------------------
-- First-Principles Pătrașcu–Demaine `Ω(m log m)` Dynamic Prefix-Sum Cell-Probe LB
-- -----------------------------------------------------------------------------

/-- Bit-reversal of the bottom `L` bits of `x`. -/
def bitRevAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc => bitRevAux k (x / 2) (2 * acc + x % 2)

def bitRev (L x : Nat) : Nat := bitRevAux L x 0

theorem bitRevAux_acc (k x acc : Nat) :
    bitRevAux k x acc = acc * 2 ^ k + bitRevAux k x 0 := by
  induction k generalizing x acc with
  | zero => simp [bitRevAux]
  | succ m ih =>
    unfold bitRevAux
    rw [ih (x / 2) (2 * acc + x % 2), ih (x / 2) (2 * 0 + x % 2)]
    rw [Nat.pow_succ, Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    have h1 : 2 * acc * 2 ^ m = acc * (2 ^ m * 2) := by
      rw [Nat.mul_comm 2 acc, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
    omega

theorem bitRev_lt (L x : Nat) : bitRev L x < 2 ^ L := by
  unfold bitRev
  induction L generalizing x with
  | zero => simp [bitRevAux]
  | succ m ih =>
    unfold bitRevAux
    rw [bitRevAux_acc, Nat.mul_zero, Nat.zero_add, Nat.pow_succ]
    have hmod : x % 2 < 2 := Nat.mod_lt x (by decide)
    have hih := ih (x / 2)
    have hmul : (x % 2) * 2 ^ m ≤ 2 ^ m := by
      cases hx : x % 2 with
      | zero => simp
      | succ r =>
        have hr0 : r = 0 := by omega
        subst hr0; simp
    omega

theorem bitRev_split (L1 L2 x : Nat) :
    bitRev (L1 + L2) x = bitRev L1 x * 2 ^ L2 + bitRev L2 (x / 2 ^ L1) := by
  unfold bitRev
  induction L1 generalizing x with
  | zero =>
    rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]
    simp [bitRevAux]
  | succ m ih =>
    rw [Nat.succ_add]
    change bitRevAux (m + L2) (x / 2) (2 * 0 + x % 2) =
           bitRevAux m (x / 2) (2 * 0 + x % 2) * 2 ^ L2 + bitRevAux L2 (x / 2 ^ (m + 1)) 0
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [bitRevAux_acc (m + L2), bitRevAux_acc m, ih (x / 2)]
    have hdiv : x / 2 / 2 ^ m = x / 2 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv, Nat.add_mul, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]

theorem bitRev_one (b : Nat) : bitRev 1 b = b % 2 := by
  unfold bitRev bitRevAux bitRevAux; omega

theorem bitRev_mod_pow2 (L x : Nat) : bitRev L (x % 2 ^ L) = bitRev L x := by
  unfold bitRev
  induction L generalizing x with
  | zero => rfl
  | succ m ih =>
    unfold bitRevAux
    have hmod : (x % 2 ^ (m + 1)) % 2 = x % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
      exact Nat.mod_mul_right_mod x 2 (2 ^ m)
    have hdiv : (x % 2 ^ (m + 1)) / 2 = (x / 2) % 2 ^ m := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdm := Nat.div_add_mod x (2 ^ (m + 1))
      have hlt : x % 2 ^ (m + 1) < 2 * 2 ^ m := by rw [← hp]; exact Nat.mod_lt x (Nat.two_pow_pos (m + 1))
      have hq : x / 2 = 2 ^ m * (x / 2 ^ (m + 1)) + (x % 2 ^ (m + 1)) / 2 := by
        have h1 : x = 2 * (2 ^ m * (x / 2 ^ (m + 1))) + x % 2 ^ (m + 1) := by
          rw [← Nat.mul_assoc, ← hp]; exact hdm.symm
        calc x / 2 = (2 * (2 ^ m * (x / 2 ^ (m + 1))) + x % 2 ^ (m + 1)) / 2 := congrArg (· / 2) h1
          _ = 2 ^ m * (x / 2 ^ (m + 1)) + (x % 2 ^ (m + 1)) / 2 := Nat.mul_add_div (by decide : 0 < 2) _ _
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : (x % 2 ^ (m + 1)) / 2 < 2 ^ m)]
    rw [hmod, hdiv, bitRevAux_acc, bitRevAux_acc m (x / 2), ih (x / 2)]

theorem bitRev_involutive (L x : Nat) (hx : x < 2 ^ L) : bitRev L (bitRev L x) = x := by
  induction L generalizing x with
  | zero => simp at hx; unfold bitRev bitRevAux; omega
  | succ m ih =>
    have hsplit := bitRev_split m 1 x
    have hstep1 : bitRev (1 + m) (bitRev (m + 1) x) =
        bitRev 1 (bitRev (m + 1) x) * 2 ^ m + bitRev m (bitRev (m + 1) x / 2) := by
      have h := bitRev_split 1 m (bitRev (m + 1) x)
      rw [Nat.pow_one] at h; exact h
    rw [Nat.add_comm 1 m] at hstep1
    rw [hstep1, hsplit, bitRev_one, Nat.pow_one]
    have hlt2 : x / 2 ^ m < 2 := by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact (Nat.div_lt_iff_lt_mul hpos).mpr hx
    have hbr1 : bitRev 1 (x / 2 ^ m) = x / 2 ^ m := by
      rw [bitRev_one]; exact Nat.mod_eq_of_lt hlt2
    rw [hbr1]
    have hmod2 : (bitRev m x * 2 + x / 2 ^ m) % 2 = x / 2 ^ m := by
      rw [Nat.mul_comm (bitRev m x) 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    have hdiv2 : (bitRev m x * 2 + x / 2 ^ m) / 2 = bitRev m x := by omega
    rw [hmod2, hdiv2]
    have hih := ih (x % 2 ^ m) (Nat.mod_lt x (Nat.two_pow_pos m))
    rw [bitRev_mod_pow2] at hih
    rw [hih]
    have hdm := Nat.div_add_mod x (2 ^ m)
    rw [Nat.mul_comm] at hdm; omega

/-- **EXACT BIT-REVERSAL INTERLEAVING THEOREM (`theorem_bitRev_interleaving`)**:
    At EVERY internal node `(ell, q)` (`ell < L`, `q < 2^ell`) of the dyadic timeline tree
    over `m = 2^L` steps (half-size `k = 2^(L - 1 - ell)`), the `k` indices in the left half
    `L_{ell,q}` (`a u`) and the `k` indices in the right half `R_{ell,q}` (`b u`) obey the
    EXACT strict interleaving `a 0 < b 0 < a 1 < b 1 < ... < a (k-1) < b (k-1)`! -/
theorem theorem_bitRev_interleaving (L ell q : Nat) (hEll : ell < L) (hq : q < 2 ^ ell) :
    let h := L - 1 - ell
    let half := 2 ^ h
    let base := q * (2 * half)
    let a : Nat → Nat := fun u => bitRev L (base + bitRev h u)
    let b : Nat → Nat := fun u => bitRev L (base + half + bitRev h u)
    (∀ u, u < half → a u = u * 2 ^ (ell + 1) + bitRev ell q) ∧
    (∀ u, u < half → b u = u * 2 ^ (ell + 1) + 2 ^ ell + bitRev ell q) ∧
    (∀ u, u < half → a u < b u) ∧
    (∀ u, u + 1 < half → b u < a (u + 1)) := by
  intro h half base a b
  have hL : h + (1 + ell) = L := by omega
  have hA : ∀ u, u < half → a u = u * 2 ^ (ell + 1) + bitRev ell q := by
    intro u hu
    dsimp only [a]
    rw [← hL, bitRev_split h (1 + ell)]
    have hbr_lt : bitRev h u < 2 ^ h := bitRev_lt h u
    have hmod : (base + bitRev h u) % 2 ^ h = bitRev h u := by
      dsimp only [base, half]
      have hmul : q * (2 * 2 ^ h) = (q * 2) * 2 ^ h := by rw [Nat.mul_assoc]
      rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbr_lt]
    have hdiv : (base + bitRev h u) / 2 ^ h = 2 * q := by
      dsimp only [base, half]
      have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
      have hmul : q * (2 * 2 ^ h) = 2 ^ h * (2 * q) := by
        rw [Nat.mul_comm q, Nat.mul_comm 2 (2 ^ h), Nat.mul_assoc, Nat.mul_comm 2 q]
      rw [hmul, Nat.mul_add_div hpos, Nat.div_eq_of_lt hbr_lt, Nat.add_zero]
    rw [← bitRev_mod_pow2 h (base + bitRev h u), hmod, bitRev_involutive h u hu, hdiv]
    rw [bitRev_split 1 ell (2 * q), bitRev_one, Nat.pow_one]
    have h2qMod : (2 * q) % 2 = 0 := Nat.mul_mod_right 2 q
    have h2qDiv : (2 * q) / 2 = q := Nat.mul_div_right q (by decide : 0 < 2)
    rw [h2qMod, h2qDiv, Nat.zero_mul, Nat.zero_add, Nat.add_comm 1 ell]
  have hB : ∀ u, u < half → b u = u * 2 ^ (ell + 1) + 2 ^ ell + bitRev ell q := by
    intro u hu
    dsimp only [b]
    rw [← hL, bitRev_split h (1 + ell)]
    have hbr_lt : bitRev h u < 2 ^ h := bitRev_lt h u
    have hmod : (base + half + bitRev h u) % 2 ^ h = bitRev h u := by
      dsimp only [base, half]
      have hmul : q * (2 * 2 ^ h) + 2 ^ h = (2 * q + 1) * 2 ^ h := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ h)]
      rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbr_lt]
    have hdiv : (base + half + bitRev h u) / 2 ^ h = 2 * q + 1 := by
      dsimp only [base, half]
      have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
      have hmul : q * (2 * 2 ^ h) + 2 ^ h = 2 ^ h * (2 * q + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ h) (2 * q), Nat.mul_comm 2 q,
            Nat.mul_assoc, Nat.mul_comm 2 (2 ^ h)]
      rw [hmul, Nat.mul_add_div hpos, Nat.div_eq_of_lt hbr_lt, Nat.add_zero]
    rw [← bitRev_mod_pow2 h (base + half + bitRev h u), hmod, bitRev_involutive h u hu, hdiv]
    rw [bitRev_split 1 ell (2 * q + 1), bitRev_one, Nat.pow_one]
    have h2qMod : (2 * q + 1) % 2 = 1 := by omega
    have h2qDiv : (2 * q + 1) / 2 = q := by omega
    rw [h2qMod, h2qDiv, Nat.one_mul, Nat.add_comm 1 ell, Nat.add_assoc]
  refine ⟨hA, hB, ?_, ?_⟩
  · intro u hu
    rw [hA u hu, hB u hu]
    have hp : 0 < 2 ^ ell := Nat.two_pow_pos ell
    omega
  · intro u hu
    rw [hB u (by omega), hA (u + 1) hu, Nat.add_mul, Nat.one_mul, Nat.pow_succ]
    have hp : 0 < 2 ^ ell := Nat.two_pow_pos ell
    omega

/-- Exact specification of `m = 2^L`-step bit-reversal Dynamic Prefix Sums mod `2^b`:
    given updates `Δ : Nat → Nat` (at time `t`, we add `Δ t` to index `bitRev L t` and then
    query prefix sum over all indices `≤ bitRev L t` from updates at times `0..t`). -/
def bitRevPrefixSum (L b : Nat) (Δ : Nat → Nat) (t : Nat) : Nat :=
  (finSum (t + 1) (fun s => if bitRev L s ≤ bitRev L t then Δ s else 0)) % (2 ^ b)

/-- At internal node `(ell, q)`, fixing ALL updates outside `L_{ell,q}`, the right-half
    prefix sums `bitRevPrefixSum L b Δ (base + half + r)` (`r < half`) UNIQUELY DETERMINE
    all `half` independent `b`-bit updates `Δ (base + r)` inside `L_{ell,q}`! -/
theorem theorem_bitRev_right_queries_determine_left_updates
    (L b ell q : Nat) (hEll : ell < L) (hq : q < 2 ^ ell) (Δ1 Δ2 : Nat → Nat)
    (hLt1 : ∀ t, t < 2 ^ L → Δ1 t < 2 ^ b)
    (hLt2 : ∀ t, t < 2 ^ L → Δ2 t < 2 ^ b)
    (hOut : ∀ t, t < 2 ^ L →
      ¬ (q * (2 * 2 ^ (L - 1 - ell)) ≤ t ∧ t < q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell)) →
      Δ1 t = Δ2 t)
    (hQEq : ∀ r, r < 2 ^ (L - 1 - ell) →
      bitRevPrefixSum L b Δ1 (q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell) + r) =
      bitRevPrefixSum L b Δ2 (q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell) + r)) :
    ∀ r, r < 2 ^ (L - 1 - ell) →
      Δ1 (q * (2 * 2 ^ (L - 1 - ell)) + r) = Δ2 (q * (2 * 2 ^ (L - 1 - ell)) + r) := by
  let h := L - 1 - ell
  let half := 2 ^ h
  let base := q * (2 * half)
  have hInter := theorem_bitRev_interleaving L ell q hEll hq
  have hA := hInter.1
  have hB := hInter.2.1
  have hBaseEnd : base + 2 * half ≤ 2 ^ L := by
    have hpow : 2 ^ ell * (2 * 2 ^ h) = 2 ^ L := by
      have hL : ell + (1 + h) = L := by omega
      rw [← hL, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hq1 : (q + 1) * (2 * half) ≤ 2 ^ ell * (2 * half) := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at hq1
    exact Nat.le_trans hq1 (Nat.le_of_eq hpow)
  -- Helper: split `finSum (t + 1)` into `outside L_v` + `inside L_v`, where outside agrees on Δ1, Δ2!
  have hSumSplit : ∀ (u : Nat), u < half →
      let tq := base + half + bitRev h u
      (finSum half (fun r => if bitRev L (base + r) ≤ bitRev L tq then Δ1 (base + r) else 0)) % 2 ^ b =
      (finSum half (fun r => if bitRev L (base + r) ≤ bitRev L tq then Δ2 (base + r) else 0)) % 2 ^ b := by
    intro u hu tq
    have hQ := hQEq (bitRev h u) (bitRev_lt h u)
    unfold bitRevPrefixSum at hQ
    -- Split `finSum (tq + 1)` into `0..base-1`, `base..base+half-1`, `base+half..tq`
    have hDecomp : ∀ (Δ : Nat → Nat),
        finSum (tq + 1) (fun s => if bitRev L s ≤ bitRev L tq then Δ s else 0) =
        finSum base (fun s => if bitRev L s ≤ bitRev L tq then Δ s else 0) +
        finSum half (fun r => if bitRev L (base + r) ≤ bitRev L tq then Δ (base + r) else 0) +
        finSum (bitRev h u + 1) (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ (base + half + r) else 0) := by
      intro Δ
      have hAddSum : ∀ (a c : Nat) (g : Nat → Nat), finSum (a + c) g = finSum a g + finSum c (fun i => g (a + i)) := by
        intro a c g; induction c with
        | zero => simp [finSum]
        | succ k ih =>
          rw [Nat.add_succ]; simp only [finSum]; rw [ih, Nat.add_assoc]
      have htq : tq + 1 = (base + half) + (bitRev h u + 1) := by dsimp only [tq]; omega
      rw [htq, hAddSum (base + half) (bitRev h u + 1), hAddSum base half]
    rw [hDecomp Δ1, hDecomp Δ2] at hQ
    have hOut' : ∀ t, t < 2 ^ L → ¬ (base ≤ t ∧ t < base + half) → Δ1 t = Δ2 t := hOut
    have hPreEq : finSum base (fun s => if bitRev L s ≤ bitRev L tq then Δ1 s else 0) =
                  finSum base (fun s => if bitRev L s ≤ bitRev L tq then Δ2 s else 0) := by
      have hRec : ∀ k, k ≤ base →
          finSum k (fun s => if bitRev L s ≤ bitRev L tq then Δ1 s else 0) =
          finSum k (fun s => if bitRev L s ≤ bitRev L tq then Δ2 s else 0) := by
        intro k hk; induction k with
        | zero => rfl
        | succ m ihm =>
          simp only [finSum]; rw [ihm (by omega)]
          rw [hOut' m (by omega) (by omega)]
      exact hRec base (Nat.le_refl base)
    have hPostEq : finSum (bitRev h u + 1) (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ1 (base + half + r) else 0) =
                   finSum (bitRev h u + 1) (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ2 (base + half + r) else 0) := by
      have hRec : ∀ k, k ≤ bitRev h u + 1 →
          finSum k (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ1 (base + half + r) else 0) =
          finSum k (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ2 (base + half + r) else 0) := by
        intro k hk; induction k with
        | zero => rfl
        | succ m ihm =>
          simp only [finSum]; rw [ihm (by omega)]
          have hbr_lt : bitRev h u < half := bitRev_lt h u
          rw [hOut' (base + half + m) (by omega) (by omega)]
      exact hRec (bitRev h u + 1) (Nat.le_refl _)
    rw [hPreEq, hPostEq] at hQ
    -- Cancel identical outer sum modulo `2^b`!
    let O := finSum base (fun s => if bitRev L s ≤ bitRev L tq then Δ2 s else 0) +
             finSum (bitRev h u + 1) (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ2 (base + half + r) else 0)
    let S1 := finSum half (fun r => if bitRev L (base + r) ≤ bitRev L tq then Δ1 (base + r) else 0)
    let S2 := finSum half (fun r => if bitRev L (base + r) ≤ bitRev L tq then Δ2 (base + r) else 0)
    have hQ' : (O + S1) % 2 ^ b = (O + S2) % 2 ^ b := by
      have h1 : finSum base (fun s => if bitRev L s ≤ bitRev L tq then Δ2 s else 0) + S1 +
                finSum (bitRev h u + 1) (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ2 (base + half + r) else 0) = O + S1 := by
        dsimp only [O]; omega
      have h2 : finSum base (fun s => if bitRev L s ≤ bitRev L tq then Δ2 s else 0) + S2 +
                finSum (bitRev h u + 1) (fun r => if bitRev L (base + half + r) ≤ bitRev L tq then Δ2 (base + half + r) else 0) = O + S2 := by
        dsimp only [O]; omega
      rw [← h1, ← h2]; exact hQ
    have hCancel : ∀ (M A B C : Nat), 0 < M → (A + B) % M = (A + C) % M → B % M = C % M := by
      intro M A B C hM hEq
      have hB : B % M = ((M - A % M) + (A + B)) % M := by
        have h1 : (M - A % M) + (A + B) = (A / M + 1) * M + B := by
          have hdm := Nat.div_add_mod A M
          have hlt := Nat.mod_lt A hM
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A / M) M]; omega
        rw [h1, Nat.mul_comm (A / M + 1) M, Nat.mul_add_mod]
      have hC : C % M = ((M - A % M) + (A + C)) % M := by
        have h1 : (M - A % M) + (A + C) = (A / M + 1) * M + C := by
          have hdm := Nat.div_add_mod A M
          have hlt := Nat.mod_lt A hM
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A / M) M]; omega
        rw [h1, Nat.mul_comm (A / M + 1) M, Nat.mul_add_mod]
      rw [hB, hC, Nat.add_mod, hEq, ← Nat.add_mod]
    exact hCancel (2 ^ b) O S1 S2 (Nat.two_pow_pos b) hQ'
  -- Re-index `r < half` by `u' = bitRev h r` (involution!) and induct on `u < half`!
  have hReindex : ∀ (u : Nat), u < half → ∀ (Δ : Nat → Nat),
      finSum half (fun r => if bitRev L (base + r) ≤ bitRev L (base + half + bitRev h u) then Δ (base + r) else 0) =
      finSum (u + 1) (fun w => Δ (base + bitRev h w)) := by
    intro u hu Δ
    -- Every `r < half` has unique `w = bitRev h r < half`; and `bitRev L (base + r) ≤ b u ↔ w ≤ u`!
    have hBi : ∀ r, r < half →
        (bitRev L (base + r) ≤ bitRev L (base + half + bitRev h u) ↔ bitRev h r ≤ u) := by
      intro r hr
      have hw : bitRev h r < half := bitRev_lt h r
      have hinv : bitRev h (bitRev h r) = r := bitRev_involutive h r hr
      have hAr : bitRev L (base + r) = bitRev h r * 2 ^ (ell + 1) + bitRev ell q := by
        have h1 := hA (bitRev h r) hw; dsimp only at h1; rw [hinv] at h1; exact h1
      have hBu : bitRev L (base + half + bitRev h u) = u * 2 ^ (ell + 1) + 2 ^ ell + bitRev ell q :=
        hB u hu
      rw [hAr, hBu]
      have hp : 0 < 2 ^ ell := Nat.two_pow_pos ell
      have hpow : 2 ^ (ell + 1) = 2 * 2 ^ ell := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      constructor
      · intro hle
        by_cases hgt : bitRev h r ≤ u
        · exact hgt
        · have hge : u + 1 ≤ bitRev h r := by omega
          have hmul : (u + 1) * (2 * 2 ^ ell) ≤ bitRev h r * (2 * 2 ^ ell) :=
            Nat.mul_le_mul_right _ hge
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · intro hle
        have hmul : bitRev h r * (2 * 2 ^ ell) ≤ u * (2 * 2 ^ ell) :=
          Nat.mul_le_mul_right _ hle
        omega
    -- Rewrite using bijection `bitRev h` on `{0..half-1}`!
    have hPermSum : ∀ (f : Nat → Nat), finSum half (fun r => f (bitRev h r)) = finSum half f := by
      intro f
      -- For each `k ≤ half`, sum over `r < half` with `bitRev h r < k` equals `finSum k f`!
      have hK : ∀ k, k ≤ half →
          finSum half (fun r => if bitRev h r < k then f (bitRev h r) else 0) = finSum k f := by
        intro k hk; induction k with
        | zero =>
          simp only [Nat.not_lt_zero, ite_false, finSum]
          exact finSum_const half 0
        | succ m ihm =>
          simp only [finSum]
          rw [← ihm (by omega)]
          have hSplit1 : ∀ r, r < half →
              (if bitRev h r < m + 1 then f (bitRev h r) else 0) =
              (if bitRev h r < m then f (bitRev h r) else 0) +
              (if r = bitRev h m then f m else 0) := by
            intro r hr
            by_cases hrm : bitRev h r = m
            · have hrEq : r = bitRev h m := by
                rw [← hrm, bitRev_involutive h r hr]
              rw [hrm, if_pos (Nat.lt_succ_self m), if_neg (Nat.lt_irrefl m), if_pos hrEq, Nat.zero_add]
            · have hrNe : r ≠ bitRev h m := by
                intro heq; subst heq; exact hrm (bitRev_involutive h m (by omega))
              have hiff : (bitRev h r < m + 1) ↔ (bitRev h r < m) :=
                ⟨fun h => by omega, fun h => by omega⟩
              by_cases hlt : bitRev h r < m
              · simp [hlt, hiff.mpr hlt, hrNe]
              · have hnl : ¬ (bitRev h r < m + 1) := fun hc => hlt (hiff.mp hc)
                simp [hlt, hnl, hrNe]
          have hEqN : ∀ t, t ≤ half →
              finSum t (fun r => if bitRev h r < m + 1 then f (bitRev h r) else 0) =
              finSum t (fun r => (if bitRev h r < m then f (bitRev h r) else 0) +
                                 (if r = bitRev h m then f m else 0)) := by
            intro t ht; induction t with
            | zero => rfl
            | succ j ihj => simp only [finSum]; rw [ihj (by omega), hSplit1 j (by omega)]
          rw [hEqN half (Nat.le_refl half), finSum_add]
          congr 1
          -- `finSum half (fun r => if r = bitRev h m then f m else 0) = f m`
          have hTarget : bitRev h m < half := bitRev_lt h m
          have hDelta : ∀ t, finSum t (fun r => if r = bitRev h m then f m else 0) =
                             if bitRev h m < t then f m else 0 := by
            intro t; induction t with
            | zero => simp [finSum]
            | succ j ihj =>
              simp only [finSum]; rw [ihj]
              by_cases heq : j = bitRev h m
              · subst heq; simp
              · by_cases hlt : bitRev h m < j
                · simp [heq, hlt, Nat.lt_succ_of_lt hlt]
                · have hnl : ¬ (bitRev h m < j + 1) := by omega
                  simp [heq, hlt, hnl]
          rw [hDelta half, if_pos hTarget]
      have hFull := hK half (Nat.le_refl half)
      have hAll : ∀ t, t ≤ half →
          finSum t (fun r => if bitRev h r < half then f (bitRev h r) else 0) =
          finSum t (fun r => f (bitRev h r)) := by
        intro t ht; induction t with
        | zero => rfl
        | succ j ihj => simp only [finSum]; rw [ihj (by omega), if_pos (bitRev_lt h j)]
      rw [hAll half (Nat.le_refl half)] at hFull
      exact hFull
    let g : Nat → Nat := fun w => if w ≤ u then Δ (base + bitRev h w) else 0
    have hMatch : ∀ t, t ≤ half →
        finSum t (fun r => if bitRev L (base + r) ≤ bitRev L (base + half + bitRev h u) then Δ (base + r) else 0) =
        finSum t (fun r => g (bitRev h r)) := by
      intro t ht; induction t with
      | zero => rfl
      | succ j ihj =>
        simp only [finSum]; rw [ihj (by omega)]
        dsimp only [g]
        rw [bitRev_involutive h j (by omega)]
        by_cases hc : bitRev h j ≤ u
        · rw [if_pos ((hBi j (by omega)).mpr hc), if_pos hc]
        · rw [if_neg (fun h1 => hc ((hBi j (by omega)).mp h1)), if_neg hc]
    rw [hMatch half (Nat.le_refl half), hPermSum g]
    -- `finSum half (fun w => if w ≤ u then F w else 0) = finSum (u + 1) F`
    have hTrunc : ∀ k, u + 1 ≤ k → finSum k g = finSum (u + 1) (fun w => Δ (base + bitRev h w)) := by
      intro k hk; induction k with
      | zero => omega
      | succ m ihm =>
        by_cases heq : m = u
        · subst heq
          have hAllLe : ∀ t, t ≤ m + 1 → finSum t g = finSum t (fun w => Δ (base + bitRev h w)) := by
            intro t ht; induction t with
            | zero => rfl
            | succ j ihj =>
              simp only [finSum]; rw [ihj (by omega)]; dsimp only [g]; rw [if_pos (by omega)]
          exact hAllLe (m + 1) (Nat.le_refl _)
        · simp only [finSum]; rw [ihm (by omega)]
          dsimp only [g]; rw [if_neg (by omega), Nat.add_zero]
          rfl
    exact hTrunc half (by omega)
  -- Now prove `∀ u < half, Δ1 (base + bitRev h u) = Δ2 (base + bitRev h u)` by strong induction on `u`!
  have hByU : ∀ u, u < half → Δ1 (base + bitRev h u) = Δ2 (base + bitRev h u) := by
    intro u; induction u with
    | zero =>
      intro hu
      have hS := hSumSplit 0 hu; dsimp only at hS
      rw [hReindex 0 hu Δ1, hReindex 0 hu Δ2] at hS
      simp only [finSum, Nat.zero_add] at hS
      have h1 := hLt1 (base + bitRev h 0) (by have := bitRev_lt h 0; omega)
      have h2 := hLt2 (base + bitRev h 0) (by have := bitRev_lt h 0; omega)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hS
      exact hS
    | succ k _ =>
      intro hu
      have hSk := hSumSplit k (by omega); dsimp only at hSk
      have hSs := hSumSplit (k + 1) hu; dsimp only at hSs
      rw [hReindex k (by omega) Δ1, hReindex k (by omega) Δ2] at hSk
      rw [hReindex (k + 1) hu Δ1, hReindex (k + 1) hu Δ2] at hSs
      simp only [finSum] at hSs
      -- `finSum (k + 1) Δ1 % 2^b = finSum (k + 1) Δ2 % 2^b` and adding last term gives equal mod `2^b`!
      have hCancelMod : ∀ (M A1 A2 X1 X2 : Nat), 0 < M → X1 < M → X2 < M →
          A1 % M = A2 % M → (A1 + X1) % M = (A2 + X2) % M → X1 = X2 := by
        intro M A1 A2 X1 X2 hM hX1 hX2 hAeq hTot
        have h1 : (A1 % M + X1) % M = (A2 % M + X2) % M := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hTot
        rw [hAeq] at h1
        have h2 : X1 % M = ((M - A2 % M) + (A2 % M + X1)) % M := by
          have hlt := Nat.mod_lt A2 hM
          have : (M - A2 % M) + (A2 % M + X1) = M + X1 := by omega
          rw [this, Nat.add_mod_left]
        have h3 : X2 % M = ((M - A2 % M) + (A2 % M + X2)) % M := by
          have hlt := Nat.mod_lt A2 hM
          have : (M - A2 % M) + (A2 % M + X2) = M + X2 := by omega
          rw [this, Nat.add_mod_left]
        have hXeq : X1 % M = X2 % M := by
          rw [h2, h3, Nat.add_mod, h1, ← Nat.add_mod]
        rw [Nat.mod_eq_of_lt hX1, Nat.mod_eq_of_lt hX2] at hXeq
        exact hXeq
      exact hCancelMod (2 ^ b) _ _ _ _ (Nat.two_pow_pos b)
        (hLt1 _ (by have := bitRev_lt h (k + 1); omega))
        (hLt2 _ (by have := bitRev_lt h (k + 1); omega)) hSk hSs
  intro r hr
  have hInv : bitRev h (bitRev h r) = r := bitRev_involutive h r hr
  have hRes := hByU (bitRev h r) (bitRev_lt h r)
  rw [hInv] at hRes
  exact hRes

-- -----------------------------------------------------------------------------
-- Adaptive Cell-Probe Decision Trees (`CPTree`), Transfer-Set Reconstruction,
-- Exact LCA Disjointness, & Unconditional `Ω(m log m)` Lower Bound!
-- -----------------------------------------------------------------------------

/-- Adaptive deterministic cell-probe decision tree (`CPTree`) for a single dynamic operation. -/
inductive CPTree where
  | done  (ans : Nat)
  | read  (addr : Nat) (k : Nat → CPTree)
  | write (addr val : Nat) (k : CPTree)

def memUpd (mem : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun x => if x == a then v else mem x

/-- Execute a single `CPTree`, returning `(answer, newMem, readCount)`. -/
def execCPTree : CPTree → (Nat → Nat) → Nat × (Nat → Nat) × Nat
  | .done ans, mem => (ans, mem, 0)
  | .read addr k, mem =>
    let (ans, mem', r) := execCPTree (k (mem addr)) mem
    (ans, mem', r + 1)
  | .write addr val k, mem =>
    execCPTree k (memUpd mem addr val)

/-- Execute a single `CPTree` while tracking last-write timestamps (`lw : Nat → Option Nat`),
    recording for every read event its `(lastWriteTime, curTime)`! -/
def execCPTreeLog (curTime : Nat) :
    CPTree → (Nat → Nat) → (Nat → Option Nat) →
    Nat × (Nat → Nat) × (Nat → Option Nat) × List (Option Nat × Nat)
  | .done ans, mem, lw => (ans, mem, lw, [])
  | .read addr k, mem, lw =>
    let (ans, mem', lw', evs) := execCPTreeLog curTime (k (mem addr)) mem lw
    (ans, mem', lw', (lw addr, curTime) :: evs)
  | .write addr val k, mem, lw =>
    execCPTreeLog curTime k (memUpd mem addr val) (fun x => if x == addr then some curTime else lw x)

/-- Run a sequence of `m` operations `(opTree t (Δ t))` from zero memory, returning all answers
    and the complete log of `(lastWriteTime, readTime)` events! -/
def runCPSeq (opTree : Nat → Nat → CPTree) (Δ : Nat → Nat) :
    Nat → (Nat → Nat) × (Nat → Option Nat) × List Nat × List (Option Nat × Nat)
  | 0 => (fun _ => 0, fun _ => none, [], [])
  | t + 1 =>
    let (mem, lw, ansRev, evs) := runCPSeq opTree Δ t
    let (ans, mem', lw', evs1) := execCPTreeLog t (opTree t (Δ t)) mem lw
    (mem', lw', ans :: ansRev, evs ++ evs1)

/-- Helper: check if `a ∈ xs` (decidable, choice-free). -/
def memList (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == a) || memList a xs

theorem memList_true_iff (a : Nat) (xs : List Nat) : memList a xs = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [memList]
  | cons x xs ih =>
    unfold memList
    by_cases h : a = x
    · subst h; simp
    · have hne : (x == a) = false := beq_false_of_ne (Ne.symm h)
      simp [hne, ih, h]

/-- Record the **exact transferred `(addr, val)` list** during a right-block `CPTree` execution:
    records `(addr, memMid addr)` ONLY on the FIRST read of `addr` before any write to `addr`
    in the right block, whenever `memMid addr ≠ memPre addr`! -/
def transferTree (memPre memMid : Nat → Nat) :
    CPTree → (Nat → Nat) → List Nat → List (Nat × Nat) × (Nat → Nat) × List Nat × Nat
  | .done ans, memCur, seen => ([], memCur, seen, ans)
  | .write addr val k, memCur, seen =>
    transferTree memPre memMid k (memUpd memCur addr val) (addr :: seen)
  | .read addr k, memCur, seen =>
    let isNew := !memList addr seen && !(memMid addr == memPre addr)
    let seen' := if isNew then addr :: seen else seen
    let (rest, mem', seen'', ans) := transferTree memPre memMid (k (memCur addr)) memCur seen'
    (if isNew then (addr, memMid addr) :: rest else rest, mem', seen'', ans)

def transferList (memPre memMid : Nat → Nat) :
    List CPTree → (Nat → Nat) → List Nat → List (Nat × Nat) × List Nat
  | [], _, _ => ([], [])
  | tr :: trs, memCur, seen =>
    let (t1, mem1, seen1, ans1) := transferTree memPre memMid tr memCur seen
    let (t2, anss) := transferList memPre memMid trs mem1 seen1
    (t1 ++ t2, ans1 :: anss)

private theorem transferTree_emits_only_diff (memPre memMid : Nat → Nat) :
    ∀ (tr : CPTree) (memCur : Nat → Nat) (seen : List Nat) (a v : Nat),
      (a, v) ∈ (transferTree memPre memMid tr memCur seen).1 →
      memMid a ≠ memPre a ∧ memList a seen = false := by
  intro tr; induction tr with
  | done _ => intro _ _ _ _ h; cases h
  | write addr val k ih =>
    intro memCur seen a v h
    have ⟨hd, hs⟩ := ih (memUpd memCur addr val) (addr :: seen) a v h
    refine ⟨hd, ?_⟩
    unfold memList at hs
    cases hEq : (addr == a) <;> simp [hEq] at hs
    exact hs
  | read addr k ih =>
    intro memCur seen a v h
    unfold transferTree at h
    dsimp only at h
    by_cases hNew : (!memList addr seen && !(memMid addr == memPre addr)) = true
    · simp only [hNew, ite_true] at h
      cases h with
      | head =>
        cases hms : memList addr seen <;> cases hme : (memMid addr == memPre addr) <;>
          simp [hms, hme] at hNew
        exact ⟨fun heq => by rw [heq] at hme; simp at hme, rfl⟩
      | tail _ hmem =>
        have ⟨hd, hs⟩ := ih (memCur addr) memCur (addr :: seen) a v hmem
        refine ⟨hd, ?_⟩
        unfold memList at hs
        cases hEq : (addr == a) <;> simp [hEq] at hs
        exact hs
    · simp only [hNew] at h
      exact ih (memCur addr) memCur seen a v h

private theorem transferList_emits_only_diff (memPre memMid : Nat → Nat) :
    ∀ (trs : List CPTree) (memCur : Nat → Nat) (seen : List Nat) (a v : Nat),
      (a, v) ∈ (transferList memPre memMid trs memCur seen).1 →
      memMid a ≠ memPre a := by
  intro trs; induction trs with
  | nil => intro _ _ _ _ h; cases h
  | cons tr rest ih =>
    intro memCur seen a v h
    unfold transferList at h; dsimp only at h
    rw [List.mem_append] at h
    cases h with
    | inl h1 => exact (transferTree_emits_only_diff memPre memMid tr memCur seen a v h1).1
    | inr h2 => exact ih _ _ a v h2

private theorem transferTree_reconstruct_aux (memPre memMid1 memMid2 : Nat → Nat) :
    ∀ (tr : CPTree) (rest : List CPTree) (mem1 mem2 : Nat → Nat) (seen : List Nat),
      (∀ c, memList c seen = true → mem1 c = mem2 c) →
      (∀ c, memList c seen = false → mem1 c = memMid1 c ∧ mem2 c = memMid2 c) →
      (transferList memPre memMid1 (tr :: rest) mem1 seen).1 =
      (transferList memPre memMid2 (tr :: rest) mem2 seen).1 →
      let r1 := transferTree memPre memMid1 tr mem1 seen
      let r2 := transferTree memPre memMid2 tr mem2 seen
      r1.2.2.2 = r2.2.2.2 ∧
      r1.2.2.1 = r2.2.2.1 ∧
      (∀ c, memList c r1.2.2.1 = true → r1.2.1 c = r2.2.1 c) ∧
      (∀ c, memList c r1.2.2.1 = false → r1.2.1 c = memMid1 c ∧ r2.2.1 c = memMid2 c) ∧
      (transferList memPre memMid1 rest r1.2.1 r1.2.2.1).1 =
      (transferList memPre memMid2 rest r2.2.1 r2.2.2.1).1 := by
  intro tr; induction tr with
  | done ans =>
    intro rest mem1 mem2 seen hIn hOut hEq
    change ([] ++ (transferList memPre memMid1 rest mem1 seen).1) =
           ([] ++ (transferList memPre memMid2 rest mem2 seen).1) at hEq
    simp only [List.nil_append] at hEq
    exact ⟨rfl, rfl, hIn, hOut, hEq⟩
  | write addr val k ih =>
    intro rest mem1 mem2 seen hIn hOut hEq
    change (transferList memPre memMid1 (k :: rest) (memUpd mem1 addr val) (addr :: seen)).1 =
           (transferList memPre memMid2 (k :: rest) (memUpd mem2 addr val) (addr :: seen)).1 at hEq
    refine ih rest (memUpd mem1 addr val) (memUpd mem2 addr val) (addr :: seen) ?_ ?_ hEq
    · intro c hc
      unfold memList at hc
      by_cases hca : addr = c
      · subst hca; simp [memUpd]
      · have hne : (addr == c) = false := beq_false_of_ne hca
        simp only [hne, Bool.false_or] at hc
        unfold memUpd
        have hne2 : (c == addr) = false := beq_false_of_ne (Ne.symm hca)
        simp only [hne2]
        exact hIn c hc
    · intro c hc
      unfold memList at hc
      cases hca : (addr == c) with
      | true => simp [hca] at hc
      | false =>
        simp only [hca, Bool.false_or] at hc
        have hne : (c == addr) = false := by
          apply beq_false_of_ne; intro heq; subst heq; simp at hca
        unfold memUpd; simp only [hne]
        exact hOut c hc
  | read addr k ih =>
    intro rest mem1 mem2 seen hIn hOut hEq
    have hUnf1 : (transferList memPre memMid1 (CPTree.read addr k :: rest) mem1 seen).1 =
        (let isNew := !memList addr seen && !(memMid1 addr == memPre addr)
         let seen' := if isNew then addr :: seen else seen
         let r := transferTree memPre memMid1 (k (mem1 addr)) mem1 seen'
         (if isNew then (addr, memMid1 addr) :: r.1 else r.1) ++
           (transferList memPre memMid1 rest r.2.1 r.2.2.1).1) := rfl
    have hUnf2 : (transferList memPre memMid2 (CPTree.read addr k :: rest) mem2 seen).1 =
        (let isNew := !memList addr seen && !(memMid2 addr == memPre addr)
         let seen' := if isNew then addr :: seen else seen
         let r := transferTree memPre memMid2 (k (mem2 addr)) mem2 seen'
         (if isNew then (addr, memMid2 addr) :: r.1 else r.1) ++
           (transferList memPre memMid2 rest r.2.1 r.2.2.1).1) := rfl
    rw [hUnf1, hUnf2] at hEq
    dsimp only at hEq
    cases hSeen : memList addr seen with
    | true =>
      have hv : mem1 addr = mem2 addr := hIn addr hSeen
      simp only [hSeen, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at hEq
      have hEq' : (transferList memPre memMid1 (k (mem2 addr) :: rest) mem1 seen).1 =
                  (transferList memPre memMid2 (k (mem2 addr) :: rest) mem2 seen).1 := by
        rw [hv] at hEq; exact hEq
      have hRes := ih (mem2 addr) rest mem1 mem2 seen hIn hOut hEq'
      dsimp only; unfold transferTree
      simp only [hSeen, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [hv]; exact hRes
    | false =>
      have ⟨hm1, hm2⟩ := hOut addr hSeen
      simp only [hSeen, Bool.not_false, Bool.true_and] at hEq
      cases hd1 : (memMid1 addr == memPre addr) with
      | true =>
        cases hd2 : (memMid2 addr == memPre addr) with
        | true =>
          simp only [hd1, hd2, Bool.not_true, Bool.false_eq_true, ite_false] at hEq
          have heq1 : memMid1 addr = memPre addr := of_decide_eq_true hd1
          have heq2 : memMid2 addr = memPre addr := of_decide_eq_true hd2
          have hv : mem1 addr = mem2 addr := by rw [hm1, hm2, heq1, heq2]
          have hEq' : (transferList memPre memMid1 (k (mem2 addr) :: rest) mem1 seen).1 =
                      (transferList memPre memMid2 (k (mem2 addr) :: rest) mem2 seen).1 := by
            rw [hv] at hEq; exact hEq
          have hRes := ih (mem2 addr) rest mem1 mem2 seen hIn hOut hEq'
          dsimp only; unfold transferTree
          simp only [hSeen, hd1, hd2, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
          rw [hv]; exact hRes
        | false =>
          simp only [hd1, hd2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.cons_append] at hEq
          have hInR2 : (addr, memMid2 addr) ∈
              (transferList memPre memMid1 (k (mem1 addr) :: rest) mem1 seen).1 := by
            change (addr, memMid2 addr) ∈
              (transferTree memPre memMid1 (k (mem1 addr)) mem1 seen).1 ++
              (transferList memPre memMid1 rest
                (transferTree memPre memMid1 (k (mem1 addr)) mem1 seen).2.1
                (transferTree memPre memMid1 (k (mem1 addr)) mem1 seen).2.2.1).1
            rw [hEq]; exact List.mem_cons_self
          have hNe1 := transferList_emits_only_diff memPre memMid1 _ mem1 seen addr (memMid2 addr) hInR2
          have hEq1 : memMid1 addr = memPre addr := of_decide_eq_true hd1
          exact False.elim (hNe1 hEq1)
      | false =>
        cases hd2 : (memMid2 addr == memPre addr) with
        | true =>
          simp only [hd1, hd2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.cons_append] at hEq
          have hInR1 : (addr, memMid1 addr) ∈
              (transferList memPre memMid2 (k (mem2 addr) :: rest) mem2 seen).1 := by
            change (addr, memMid1 addr) ∈
              (transferTree memPre memMid2 (k (mem2 addr)) mem2 seen).1 ++
              (transferList memPre memMid2 rest
                (transferTree memPre memMid2 (k (mem2 addr)) mem2 seen).2.1
                (transferTree memPre memMid2 (k (mem2 addr)) mem2 seen).2.2.1).1
            rw [← hEq]; exact List.mem_cons_self
          have hNe2 := transferList_emits_only_diff memPre memMid2 _ mem2 seen addr (memMid1 addr) hInR1
          have hEq2 : memMid2 addr = memPre addr := of_decide_eq_true hd2
          exact False.elim (hNe2 hEq2)
        | false =>
          simp only [hd1, hd2, Bool.not_false, ite_true, List.cons_append] at hEq
          injection hEq with hHead hTail
          injection hHead with _ hValEq
          have hv : mem1 addr = mem2 addr := by rw [hm1, hm2, hValEq]
          have hTail' : (transferList memPre memMid1 (k (mem2 addr) :: rest) mem1 (addr :: seen)).1 =
                        (transferList memPre memMid2 (k (mem2 addr) :: rest) mem2 (addr :: seen)).1 := by
            rw [hv] at hTail; exact hTail
          have hRes := ih (mem2 addr) rest mem1 mem2 (addr :: seen)
            (fun c hc => by
              unfold memList at hc
              by_cases hca : addr = c
              · subst hca; exact hv
              · have hne : (addr == c) = false := beq_false_of_ne hca
                simp only [hne, Bool.false_or] at hc; exact hIn c hc)
            (fun c hc => by
              unfold memList at hc
              cases hca : (addr == c) with
              | true => simp [hca] at hc
              | false => simp only [hca, Bool.false_or] at hc; exact hOut c hc)
            hTail'
          dsimp only; unfold transferTree
          simp only [hSeen, hd1, hd2, Bool.not_false, Bool.true_and, ite_true]
          rw [hv]; exact hRes

/-- **EXACT TRANSFER-SET RECONSTRUCTION THEOREM (`theorem_cptree_reconstruct_from_transfer`)**:
    If two runs entering right-block `R_trees` from `memMid1` and `memMid2` produce the exact
    same transferred `(addr, val)` list, then `R_trees` produces **BIT-FOR-BIT IDENTICAL**
    query answers on both runs! -/
theorem theorem_cptree_reconstruct_from_transfer (memPre memMid1 memMid2 : Nat → Nat)
    (trs : List CPTree) :
    (transferList memPre memMid1 trs memMid1 []).1 =
    (transferList memPre memMid2 trs memMid2 []).1 →
    (transferList memPre memMid1 trs memMid1 []).2 =
    (transferList memPre memMid2 trs memMid2 []).2 := by
  have hGen : ∀ (ts : List CPTree) (m1 m2 : Nat → Nat) (seen : List Nat),
      (∀ c, memList c seen = true → m1 c = m2 c) →
      (∀ c, memList c seen = false → m1 c = memMid1 c ∧ m2 c = memMid2 c) →
      (transferList memPre memMid1 ts m1 seen).1 = (transferList memPre memMid2 ts m2 seen).1 →
      (transferList memPre memMid1 ts m1 seen).2 = (transferList memPre memMid2 ts m2 seen).2 := by
    intro ts; induction ts with
    | nil => intro _ _ _ _ _ _; rfl
    | cons tr rest ih =>
      intro m1 m2 seen hIn hOut hEq
      have hStep := transferTree_reconstruct_aux memPre memMid1 memMid2 tr rest m1 m2 seen hIn hOut hEq
      rcases hStep with ⟨hAns, hSeenEq, hIn', hOut', hRestEq⟩
      unfold transferList; dsimp only
      rw [hAns]
      congr 1
      rw [← hSeenEq]
      rw [← hSeenEq] at hRestEq
      exact ih _ _ _ hIn' hOut' hRestEq
  exact hGen trs memMid1 memMid2 []
    (fun _ h => by cases h) (fun _ _ => ⟨rfl, rfl⟩)

/-- Exact connection between `transferTree` and `execCPTreeLog`:
    (1) `transferTree` returns the exact same answer and final memory as `execCPTreeLog`;
    (2) Every cell `(addr, _)` emitted by `transferTree` corresponds to a read event in
        `execCPTreeLog` whose `lastWrite` timestamp lies strictly inside `[lo, mid)` (the left half)! -/
def countEventsFrom (lo mid : Nat) (evs : List (Option Nat × Nat)) : Nat :=
  evs.foldl (fun acc ev => match ev.1 with
    | some s => if lo ≤ s && s < mid then acc + 1 else acc
    | none => acc) 0

private theorem foldl_countEventsFrom_init (lo mid a : Nat) (evs : List (Option Nat × Nat)) :
    evs.foldl (fun acc ev => match ev.1 with
      | some s => if lo ≤ s && s < mid then acc + 1 else acc
      | none => acc) a = a + countEventsFrom lo mid evs := by
  unfold countEventsFrom
  induction evs generalizing a with
  | nil => simp
  | cons ev rest ih =>
    simp only [List.foldl_cons]
    cases ev.1 with
    | none => exact ih a
    | some s =>
      by_cases h : (lo ≤ s && s < mid) = true
      · simp only [h, ite_true]
        rw [ih (a + 1), ih 1]; omega
      · simp only [h]; exact ih a

private theorem countEventsFrom_append (lo mid : Nat) (e1 e2 : List (Option Nat × Nat)) :
    countEventsFrom lo mid (e1 ++ e2) = countEventsFrom lo mid e1 + countEventsFrom lo mid e2 := by
  unfold countEventsFrom
  rw [List.foldl_append, foldl_countEventsFrom_init]; rfl

theorem transferTree_le_log_and_eq (lo mid curTime : Nat) (hCur : mid ≤ curTime)
    (memPre memMid : Nat → Nat) :
    ∀ (tr : CPTree) (memCur : Nat → Nat) (lw : Nat → Option Nat) (seen : List Nat),
      (∀ c, memList c seen = false → memMid c ≠ memPre c →
        ∃ s, lw c = some s ∧ lo ≤ s ∧ s < mid) →
      let rT := transferTree memPre memMid tr memCur seen
      let rL := execCPTreeLog curTime tr memCur lw
      rT.2.2.2 = rL.1 ∧
      rT.2.1 = rL.2.1 ∧
      rT.1.length ≤ countEventsFrom lo mid rL.2.2.2 ∧
      (∀ c, memList c rT.2.2.1 = false → memMid c ≠ memPre c →
        ∃ s, rL.2.2.1 c = some s ∧ lo ≤ s ∧ s < mid) := by
  have _ := hCur
  intro tr; induction tr with
  | done ans =>
    intro memCur lw seen hInv
    refine ⟨rfl, rfl, Nat.le_refl 0, hInv⟩
  | write addr val k ih =>
    intro memCur lw seen hInv
    unfold transferTree execCPTreeLog
    refine ih (memUpd memCur addr val) (fun x => if x == addr then some curTime else lw x) (addr :: seen) ?_
    intro c hc hdiff
    unfold memList at hc
    cases hca : (addr == c) with
    | true => simp [hca] at hc
    | false =>
      simp only [hca, Bool.false_or] at hc
      have hne : (c == addr) = false := by
        apply beq_false_of_ne; intro heq; subst heq; simp at hca
      simp only [hne]
      exact hInv c hc hdiff
  | read addr k ih =>
    intro memCur lw seen hInv
    unfold transferTree execCPTreeLog
    dsimp only
    by_cases hNew : (!memList addr seen && !(memMid addr == memPre addr)) = true
    · simp only [hNew, ite_true]
      cases hms : memList addr seen <;> cases hme : (memMid addr == memPre addr) <;>
        simp [hms, hme] at hNew
      have hDiff : memMid addr ≠ memPre addr := fun heq => by rw [heq] at hme; simp at hme
      rcases hInv addr hms hDiff with ⟨s, hlw, hlo, hhi⟩
      have hInv' : ∀ c, memList c (addr :: seen) = false → memMid c ≠ memPre c →
          ∃ s', lw c = some s' ∧ lo ≤ s' ∧ s' < mid := by
        intro c hc hd
        unfold memList at hc
        cases hEq : (addr == c) <;> simp [hEq] at hc
        exact hInv c hc hd
      have hRec := ih (memCur addr) memCur lw (addr :: seen) hInv'
      rcases hRec with ⟨hAns, hMem, hLen, hInvOut⟩
      refine ⟨hAns, hMem, ?_, hInvOut⟩
      rw [List.length_cons]
      have hCons : countEventsFrom lo mid ((lw addr, curTime) :: (execCPTreeLog curTime (k (memCur addr)) memCur lw).2.2.2) =
          1 + countEventsFrom lo mid (execCPTreeLog curTime (k (memCur addr)) memCur lw).2.2.2 := by
        unfold countEventsFrom; simp only [List.foldl_cons, hlw]
        have hcond : (decide (lo ≤ s) && decide (s < mid)) = true := by
          simp [decide_eq_true hlo, decide_eq_true hhi]
        simp only [hcond, ite_true]
        rw [foldl_countEventsFrom_init]; rfl
      rw [hCons]; omega
    · simp only [hNew]
      have hRec := ih (memCur addr) memCur lw seen hInv
      rcases hRec with ⟨hAns, hMem, hLen, hInvOut⟩
      refine ⟨hAns, hMem, ?_, hInvOut⟩
      have hMono : countEventsFrom lo mid (execCPTreeLog curTime (k (memCur addr)) memCur lw).2.2.2 ≤
          countEventsFrom lo mid ((lw addr, curTime) :: (execCPTreeLog curTime (k (memCur addr)) memCur lw).2.2.2) := by
        unfold countEventsFrom; simp only [List.foldl_cons]
        cases lw addr with
        | none => exact Nat.le_refl _
        | some s =>
          by_cases hc : (decide (lo ≤ s) && decide (s < mid)) = true
          · simp only [hc, ite_true]
            rw [foldl_countEventsFrom_init lo mid (0 + 1)]
            change countEventsFrom lo mid _ ≤ (0 + 1) + countEventsFrom lo mid _
            omega
          · simp only [hc]; exact Nat.le_refl _
      exact Nat.le_trans hLen hMono

/-- Exact LCA split predicate for internal node `(ell, q)` in the depth-`L` dyadic tree:
    `inNodeSplit L ell q s t = true` iff `s` is in left half `L_{ell,q}` and `t` is in right half `R_{ell,q}`! -/
def inNodeSplit (L ell q s t : Nat) : Bool :=
  let half := 2 ^ (L - 1 - ell)
  let base := q * (2 * half)
  decide (base ≤ s) && decide (s < base + half) &&
  decide (base + half ≤ t) && decide (t < base + 2 * half)

/-- **EXACT LCA UNIQUENESS THEOREM (`theorem_lca_split_unique`)**:
    Every `(s, t)` pair belongs to AT MOST ONE dyadic tree node `(ell, q)` (`ell < L, q < 2^ell`)! -/
theorem theorem_lca_split_unique (L ell1 q1 ell2 q2 s t : Nat)
    (hL1 : ell1 < L) (hL2 : ell2 < L)
    (h1 : inNodeSplit L ell1 q1 s t = true)
    (h2 : inNodeSplit L ell2 q2 s t = true) :
    ell1 = ell2 ∧ q1 = q2 := by
  have unpack : ∀ ell q, inNodeSplit L ell q s t = true →
      q * (2 * 2 ^ (L - 1 - ell)) ≤ s ∧
      s < q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell) ∧
      q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell) ≤ t ∧
      t < q * (2 * 2 ^ (L - 1 - ell)) + 2 * 2 ^ (L - 1 - ell) := by
    intro ell q h
    unfold inNodeSplit at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  rcases unpack ell1 q1 h1 with ⟨a1, b1, c1, d1⟩
  rcases unpack ell2 q2 h2 with ⟨a2, b2, c2, d2⟩
  have hDivSame : ∀ ell q,
      q * (2 * 2 ^ (L - 1 - ell)) ≤ s → t < q * (2 * 2 ^ (L - 1 - ell)) + 2 * 2 ^ (L - 1 - ell) →
      s / (2 * 2 ^ (L - 1 - ell)) = q ∧ t / (2 * 2 ^ (L - 1 - ell)) = q := by
    intro ell q hlo hhi
    have hpos : 0 < 2 * 2 ^ (L - 1 - ell) := by have := Nat.two_pow_pos (L - 1 - ell); omega
    have hst : s < t := by omega
    have hs : s / (2 * 2 ^ (L - 1 - ell)) = q := by
      have hlt : s - q * (2 * 2 ^ (L - 1 - ell)) < 2 * 2 ^ (L - 1 - ell) := by omega
      have heq : s = (2 * 2 ^ (L - 1 - ell)) * q + (s - q * (2 * 2 ^ (L - 1 - ell))) := by
        rw [Nat.mul_comm]; omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have ht : t / (2 * 2 ^ (L - 1 - ell)) = q := by
      have hlt : t - q * (2 * 2 ^ (L - 1 - ell)) < 2 * 2 ^ (L - 1 - ell) := by omega
      have heq : t = (2 * 2 ^ (L - 1 - ell)) * q + (t - q * (2 * 2 ^ (L - 1 - ell))) := by
        rw [Nat.mul_comm]; omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    exact ⟨hs, ht⟩
  have hDivDiff : ∀ ell q,
      q * (2 * 2 ^ (L - 1 - ell)) ≤ s → s < q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell) →
      q * (2 * 2 ^ (L - 1 - ell)) + 2 ^ (L - 1 - ell) ≤ t →
      s / 2 ^ (L - 1 - ell) < t / 2 ^ (L - 1 - ell) := by
    intro ell q hlo hs1 ht1
    have hpos : 0 < 2 ^ (L - 1 - ell) := Nat.two_pow_pos (L - 1 - ell)
    have h1 : s / 2 ^ (L - 1 - ell) ≤ 2 * q := by
      have hlt : s < (2 * q + 1) * 2 ^ (L - 1 - ell) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q, Nat.mul_assoc]; exact hs1
      have hle : s / 2 ^ (L - 1 - ell) < 2 * q + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
      omega
    have h2 : 2 * q + 1 ≤ t / 2 ^ (L - 1 - ell) := by
      have hge : (2 * q + 1) * 2 ^ (L - 1 - ell) ≤ t := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q, Nat.mul_assoc]; exact ht1
      exact (Nat.le_div_iff_mul_le hpos).mpr hge
    omega
  have hNotLt : ∀ eA qA eB qB, eA < eB → eB < L →
      inNodeSplit L eA qA s t = true → inNodeSplit L eB qB s t = true → False := by
    intro eA qA eB qB hlt hB hA' hB'
    rcases unpack eA qA hA' with ⟨aA, bA, cA, _⟩
    rcases unpack eB qB hB' with ⟨aB, _, _, dB⟩
    have ⟨hsB, htB⟩ := hDivSame eB qB aB dB
    have hDiffA := hDivDiff eA qA aA bA cA
    -- `2 * 2^(L - 1 - eB) = 2^(L - eB)` divides `2^(L - 1 - eA)` since `L - eB ≤ L - 1 - eA`!
    let diff := (L - 1 - eA) - (L - eB)
    have hPowEq : 2 ^ (L - 1 - eA) = (2 * 2 ^ (L - 1 - eB)) * 2 ^ diff := by
      have hE : (L - 1 - eB) + 1 + diff = L - 1 - eA := by omega
      rw [← hE, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_comm (2 ^ (L - 1 - eB)) 2]
    have hSameA : s / 2 ^ (L - 1 - eA) = t / 2 ^ (L - 1 - eA) := by
      rw [hPowEq, ← Nat.div_div_eq_div_mul s (2 * 2 ^ (L - 1 - eB)) (2 ^ diff),
          ← Nat.div_div_eq_div_mul t (2 * 2 ^ (L - 1 - eB)) (2 ^ diff), hsB, htB]
    omega
  have hEllEq : ell1 = ell2 := by
    by_cases hlt1 : ell1 < ell2
    · exact False.elim (hNotLt ell1 q1 ell2 q2 hlt1 hL2 h1 h2)
    · by_cases hlt2 : ell2 < ell1
      · exact False.elim (hNotLt ell2 q2 ell1 q1 hlt2 hL1 h2 h1)
      · omega
  subst hEllEq
  have ⟨hs1, _⟩ := hDivSame ell1 q1 a1 d1
  have ⟨hs2, _⟩ := hDivSame ell1 q2 a2 d2
  exact ⟨rfl, by omega⟩

/-- Sum of `inNodeSplit L ell q s t` over ALL internal nodes `(ell < L, q < 2^ell)` is `≤ 1`! -/
theorem theorem_lca_split_sum_le_one (L s t : Nat) :
    finSum L (fun ell => finSum (2 ^ ell) (fun q => if inNodeSplit L ell q s t then 1 else 0)) ≤ 1 := by
  -- For any `ell < L`, at most one `q < 2^ell` fires; across `ell < L`, at most one `ell` fires!
  have hRowLe1 : ∀ ell, ell < L →
      finSum (2 ^ ell) (fun q => if inNodeSplit L ell q s t then 1 else 0) ≤ 1 := by
    intro ell hEll
    have hRec : ∀ k, finSum k (fun q => if inNodeSplit L ell q s t then 1 else 0) ≤ 1 ∧
        (finSum k (fun q => if inNodeSplit L ell q s t then 1 else 0) = 1 →
         ∃ q0, q0 < k ∧ inNodeSplit L ell q0 s t = true) := by
      intro k; induction k with
      | zero => exact ⟨by simp [finSum], fun h => by simp [finSum] at h⟩
      | succ m ihm =>
        simp only [finSum]
        by_cases hm : inNodeSplit L ell m s t = true
        · simp only [hm, ite_true]
          have hPrev0 : finSum m (fun q => if inNodeSplit L ell q s t then 1 else 0) = 0 := by
            by_cases h1 : finSum m (fun q => if inNodeSplit L ell q s t then 1 else 0) = 1
            · rcases ihm.2 h1 with ⟨q0, hq0, hq0T⟩
              have hEq := (theorem_lca_split_unique L ell q0 ell m s t hEll hEll hq0T hm).2
              omega
            · have := ihm.1; omega
          rw [hPrev0]
          exact ⟨Nat.le_refl 1, fun _ => ⟨m, Nat.lt_succ_self m, hm⟩⟩
        · rw [if_neg hm, Nat.add_zero]
          refine ⟨ihm.1, fun h1 => ?_⟩
          rcases ihm.2 h1 with ⟨q0, hq0, hq0T⟩
          exact ⟨q0, Nat.lt_succ_of_lt hq0, hq0T⟩
    exact (hRec (2 ^ ell)).1
  have hAll : ∀ k, k ≤ L →
      finSum k (fun ell => finSum (2 ^ ell) (fun q => if inNodeSplit L ell q s t then 1 else 0)) ≤ 1 ∧
      (finSum k (fun ell => finSum (2 ^ ell) (fun q => if inNodeSplit L ell q s t then 1 else 0)) = 1 →
       ∃ ell0 q0, ell0 < k ∧ q0 < 2 ^ ell0 ∧ inNodeSplit L ell0 q0 s t = true) := by
    intro k hk; induction k with
    | zero => exact ⟨by simp [finSum], fun h => by simp [finSum] at h⟩
    | succ m ihm =>
      simp only [finSum]
      have hrm := hRowLe1 m (by omega)
      by_cases hRow1 : finSum (2 ^ m) (fun q => if inNodeSplit L m q s t then 1 else 0) = 1
      · -- Extract witness `q1` in row `m`
        have hFindQ : ∃ q1, q1 < 2 ^ m ∧ inNodeSplit L m q1 s t = true := by
          cases hf : findLt (2 ^ m) (fun q => inNodeSplit L m q s t) with
          | some q1 => exact let ⟨h1, h2⟩ := findLt_some hf; ⟨q1, h1, h2⟩
          | none =>
            have hF := findLt_none hf
            have h0 : finSum (2 ^ m) (fun q => if inNodeSplit L m q s t then 1 else 0) ≤ finSum (2 ^ m) (fun _ => 0) :=
              finSum_mono _ _ _ (fun q hq => by rw [hF q hq]; exact Nat.le_refl 0)
            rw [finSum_const, Nat.mul_zero] at h0; omega
        rcases hFindQ with ⟨q1, hq1, hq1T⟩
        have hPrev0 : finSum m (fun ell => finSum (2 ^ ell) (fun q => if inNodeSplit L ell q s t then 1 else 0)) = 0 := by
          by_cases hp1 : finSum m (fun ell => finSum (2 ^ ell) (fun q => if inNodeSplit L ell q s t then 1 else 0)) = 1
          · rcases (ihm (by omega)).2 hp1 with ⟨e0, q0, he0, _, h0T⟩
            have hEq := (theorem_lca_split_unique L e0 q0 m q1 s t (by omega) (by omega) h0T hq1T).1
            omega
          · have := (ihm (by omega)).1; omega
        rw [hPrev0, hRow1]
        exact ⟨Nat.le_refl 1, fun _ => ⟨m, q1, Nat.lt_succ_self m, hq1, hq1T⟩⟩
      · have hRow0 : finSum (2 ^ m) (fun q => if inNodeSplit L m q s t then 1 else 0) = 0 := by omega
        rw [hRow0, Nat.add_zero]
        refine ⟨(ihm (by omega)).1, fun h1 => ?_⟩
        rcases (ihm (by omega)).2 h1 with ⟨e0, q0, he0, hq0, h0T⟩
        exact ⟨e0, q0, Nat.lt_succ_of_lt he0, hq0, h0T⟩
  exact (hAll L (Nat.le_refl L)).1

/-- Clean structure packaging a concrete `a`-bit-address, `w`-bit-word adaptive Cell-Probe
    data structure solving `m = 2^L`-step bit-reversal Dynamic Prefix Sums mod `2^b`. -/
structure DynamicPrefixSumCellProbeDS (L a w b : Nat) where
  opTree : Nat → Nat → CPTree
  transferPairBound : ∀ (Δ : Nat → Nat) (ell q : Nat),
    ell < L → q < 2 ^ ell →
    let h := L - 1 - ell
    let half := 2 ^ h
    let base := q * (2 * half)
    let memPre := (runCPSeq opTree Δ base).1
    let memMid := (runCPSeq opTree Δ (base + half)).1
    let rTrees := (List.range half).map (fun r => opTree (base + half + r) (Δ (base + half + r)))
    ∀ p ∈ (transferList memPre memMid rTrees memMid []).1, p.1 < 2 ^ a ∧ p.2 < 2 ^ w
  hCorrect : ∀ (Δ : Nat → Nat), (∀ t, t < 2 ^ L → Δ t < 2 ^ b) →
    let res := runCPSeq opTree Δ (2 ^ L)
    ∀ t, t < 2 ^ L → res.2.2.1.getD (2 ^ L - 1 - t) 0 = bitRevPrefixSum L b Δ t

/-- Encode `(addr, val)` (`addr < 2^a`, `val < 2^w`) injectively into `{0, ..., 2^(a+w) - 1}`. -/
def encodeCellPair (w : Nat) (p : Nat × Nat) : Nat := p.1 * 2 ^ w + p.2

theorem encodeCellPair_lt (a w : Nat) (p : Nat × Nat) (ha : p.1 < 2 ^ a) (hw : p.2 < 2 ^ w) :
    encodeCellPair w p < 2 ^ (a + w) := by
  unfold encodeCellPair
  rw [Nat.pow_add]
  have h1 : (p.1 + 1) * 2 ^ w ≤ 2 ^ a * 2 ^ w := Nat.mul_le_mul_right (2 ^ w) ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem encodeCellPair_inj (w : Nat) (p1 p2 : Nat × Nat)
    (hw1 : p1.2 < 2 ^ w) (hw2 : p2.2 < 2 ^ w)
    (heq : encodeCellPair w p1 = encodeCellPair w p2) : p1 = p2 := by
  unfold encodeCellPair at heq
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod : (p1.1 * 2 ^ w + p1.2) % 2 ^ w = (p2.1 * 2 ^ w + p2.2) % 2 ^ w :=
    congrArg (· % 2 ^ w) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at hmod
  have h1 : p1.1 = p2.1 := Nat.eq_of_mul_eq_mul_right hpos (by omega)
  cases p1; cases p2; dsimp only at h1 hmod; subst h1; subst hmod; rfl

/-- Helper: decode index `code < (2^b)^m` into assignment `Δ : Nat → Nat` (`Δ t < 2^b`). -/
def decodeVec (B : Nat) (code t : Nat) : Nat := (code / B ^ t) % B

theorem decodeVec_lt (B code t : Nat) (hB : 0 < B) : decodeVec B code t < B :=
  Nat.mod_lt _ hB

/-- Helper: sum over ALL `code < B^m` of `F (decodeVec B code)` splits cleanly into
    outer coordinates (`t ∉ [base, base+half)`) and inner coordinates (`t ∈ [base, base+half)`)! -/
theorem finSum_split_block (B m base half : Nat) (hB : 1 ≤ B) (hEnd : base + half ≤ m)
    (F : (Nat → Nat) → Nat) (LB : Nat)
    (hInner : ∀ (outer : Nat → Nat), (∀ t, t < m → outer t < B) →
      LB * B ^ half ≤ finSum (B ^ half) (fun ic =>
        F (fun t => if base ≤ t && t < base + half
                    then decodeVec B ic (t - base) else outer t))) :
    LB * B ^ m ≤ finSum (B ^ m) (fun code => F (decodeVec B code)) := by
  -- Bijection between `code < B^m` and `(lo < B^base, mid < B^half, hi < B^(m - base - half))`!
  let tail := m - (base + half)
  have hm : base + half + tail = m := by omega
  have hPowM : B ^ m = B ^ base * B ^ half * B ^ tail := by
    rw [← hm, Nat.pow_add, Nat.pow_add]
  -- Helper: `finSum (P * Q) g = finSum Q (fun q => finSum P (fun p => g (p + P * q)))`
  have hProdSum : ∀ (P Q : Nat) (g : Nat → Nat),
      finSum (P * Q) g = finSum Q (fun q => finSum P (fun p => g (p + P * q))) := by
    intro P Q g; induction Q with
    | zero => simp [finSum]
    | succ q ih =>
      rw [Nat.mul_succ]; simp only [finSum]
      have hAdd : ∀ (a c : Nat) (h : Nat → Nat), finSum (a + c) h = finSum a h + finSum c (fun i => h (a + i)) := by
        intro a c h; induction c with
        | zero => simp [finSum]
        | succ k ihk => rw [Nat.add_succ]; simp only [finSum]; rw [ihk, Nat.add_assoc]
      rw [hAdd (P * q) P, ih]
      congr 1
      have hComm : ∀ k, finSum k (fun i => g (P * q + i)) = finSum k (fun i => g (i + P * q)) := by
        intro k; induction k with
        | zero => rfl
        | succ j ihj => simp only [finSum]; rw [ihj, Nat.add_comm (P * q) j]
      exact hComm P
  rw [hPowM]
  rw [hProdSum (B ^ base * B ^ half) (B ^ tail)]
  have hStep1 : ∀ hi, hi < B ^ tail →
      finSum (B ^ base * B ^ half) (fun x => F (decodeVec B (x + B ^ base * B ^ half * hi))) =
      finSum (B ^ base) (fun lo => finSum (B ^ half) (fun mid =>
        F (decodeVec B ((lo + B ^ base * mid) + B ^ base * B ^ half * hi)))) := by
    intro hi _
    rw [hProdSum (B ^ base) (B ^ half), finSum_swap]
  have hGeTail : ∀ hi, hi < B ^ tail →
      LB * (B ^ base * B ^ half) ≤
      finSum (B ^ base * B ^ half) (fun x => F (decodeVec B (x + B ^ base * B ^ half * hi))) := by
    intro hi hhi
    rw [hStep1 hi hhi]
    have hGeLo : ∀ lo, lo < B ^ base →
        LB * B ^ half ≤ finSum (B ^ half) (fun mid =>
          F (decodeVec B ((lo + B ^ base * mid) + B ^ base * B ^ half * hi))) := by
      intro lo hlo
      let outer : Nat → Nat := fun t => decodeVec B (lo + B ^ base * B ^ half * hi) t
      have hOuterLt : ∀ t, t < m → outer t < B := fun t _ => decodeVec_lt B _ t hB
      have hEq : ∀ mid, mid < B ^ half →
          decodeVec B ((lo + B ^ base * mid) + B ^ base * B ^ half * hi) =
          (fun t => if base ≤ t && t < base + half then decodeVec B mid (t - base) else outer t) := by
        intro mid hmid
        funext t
        unfold outer decodeVec
        by_cases hIn : base ≤ t ∧ t < base + half
        · have hcond : (decide (base ≤ t) && decide (t < base + half)) = true := by
            simp [decide_eq_true hIn.1, decide_eq_true hIn.2]
          rw [if_pos hcond]
          have ht : t = base + (t - base) := by omega
          have hSplit : ((lo + B ^ base * mid) + B ^ base * B ^ half * hi) / B ^ t =
                        (mid + B ^ half * hi) / B ^ (t - base) := by
            have hPowT : B ^ t = B ^ base * B ^ (t - base) := by rw [← Nat.pow_add, ← ht]
            rw [hPowT, ← Nat.div_div_eq_div_mul]
            have hpos : 0 < B ^ base := Nat.pow_pos hB
            have h1 : (lo + B ^ base * mid) + B ^ base * B ^ half * hi =
                      B ^ base * (mid + B ^ half * hi) + lo := by
              rw [Nat.mul_add, Nat.mul_assoc]; omega
            rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo, Nat.add_zero]
          rw [hSplit]
          have hSplit2 : (mid + B ^ half * hi) / B ^ (t - base) % B = (mid / B ^ (t - base)) % B := by
            have hRem : half = (t - base) + (half - (t - base)) := by omega
            have hPowH : B ^ half = B ^ (t - base) * B ^ (half - (t - base)) := by rw [← Nat.pow_add, ← hRem]
            have hDiv : B ^ half * hi = B ^ (t - base) * (B ^ (half - (t - base)) * hi) := by
              rw [hPowH, Nat.mul_assoc]
            rw [hDiv, Nat.add_comm mid, Nat.mul_add_div (Nat.pow_pos hB)]
            have hPow1 : B ^ (half - (t - base)) = B * B ^ (half - (t - base) - 1) := by
              have hE : half - (t - base) = (half - (t - base) - 1) + 1 := by omega
              calc B ^ (half - (t - base)) = B ^ ((half - (t - base) - 1) + 1) := congrArg (B ^ ·) hE
                _ = B * B ^ (half - (t - base) - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hPow1, Nat.mul_assoc, Nat.mul_add_mod]
          exact hSplit2
        · have hcond : (decide (base ≤ t) && decide (t < base + half)) = false := by
            by_cases h1 : base ≤ t
            · have h2 : ¬ (t < base + half) := fun hc => hIn ⟨h1, hc⟩
              simp [h1, h2]
            · simp [h1]
          rw [if_neg (by rw [hcond]; decide)]
          by_cases hLt : t < base
          · have hRem : base = t + (base - t) := by omega
            have hPow1 : B ^ base = B ^ t * (B * B ^ (base - t - 1)) := by
              have hE : base - t = (base - t - 1) + 1 := by omega
              calc B ^ base = B ^ (t + (base - t)) := congrArg (B ^ ·) hRem
                _ = B ^ t * B ^ ((base - t - 1) + 1) := by rw [Nat.pow_add, ← hE]
                _ = B ^ t * (B * B ^ (base - t - 1)) := by rw [Nat.pow_succ, Nat.mul_comm (B ^ (base - t - 1)) B]
            have hpos : 0 < B ^ t := Nat.pow_pos hB
            have hL : ((lo + B ^ base * mid) + B ^ base * B ^ half * hi) / B ^ t % B = (lo / B ^ t) % B := by
              have h1 : (lo + B ^ base * mid) + B ^ base * B ^ half * hi =
                        B ^ t * (B * (B ^ (base - t - 1) * (mid + B ^ half * hi))) + lo := by
                have hA : B ^ base * mid + B ^ base * B ^ half * hi = B ^ base * (mid + B ^ half * hi) := by
                  rw [Nat.mul_add, Nat.mul_assoc]
                have hB' : lo + B ^ base * mid + B ^ base * B ^ half * hi = B ^ base * (mid + B ^ half * hi) + lo := by omega
                rw [hB', hPow1, Nat.mul_assoc, Nat.mul_assoc]
              rw [h1, Nat.mul_add_div hpos, Nat.mul_add_mod]
            have hR : (lo + B ^ base * B ^ half * hi) / B ^ t % B = (lo / B ^ t) % B := by
              have h1 : lo + B ^ base * B ^ half * hi =
                        B ^ t * (B * (B ^ (base - t - 1) * (B ^ half * hi))) + lo := by
                have hB' : lo + B ^ base * B ^ half * hi = B ^ base * (B ^ half * hi) + lo := by
                  rw [Nat.mul_assoc, Nat.add_comm]
                rw [hB', hPow1, Nat.mul_assoc, Nat.mul_assoc]
              rw [h1, Nat.mul_add_div hpos, Nat.mul_add_mod]
            rw [hL, hR]
          · have hGe : base + half ≤ t := by
              by_cases h1 : base + half ≤ t
              · exact h1
              · exact False.elim (hIn ⟨by omega, by omega⟩)
            have hht : t = (base + half) + (t - (base + half)) := by omega
            have hpos : 0 < B ^ base * B ^ half := Nat.mul_pos (Nat.pow_pos hB) (Nat.pow_pos hB)
            have hLlt : lo + B ^ base * mid < B ^ base * B ^ half := by
              have h1 : B ^ base * (mid + 1) ≤ B ^ base * B ^ half := Nat.mul_le_mul_left _ hmid
              rw [Nat.mul_add, Nat.mul_one] at h1; omega
            have hLlt2 : lo < B ^ base * B ^ half := by
              have h1 : 1 ≤ B ^ half := Nat.pow_pos hB
              have h2 : B ^ base * 1 ≤ B ^ base * B ^ half := Nat.mul_le_mul_left _ h1
              omega
            rw [hht, Nat.pow_add, Nat.pow_add B base half,
                ← Nat.div_div_eq_div_mul _ (B ^ base * B ^ half) (B ^ (t - (base + half))),
                ← Nat.div_div_eq_div_mul _ (B ^ base * B ^ half) (B ^ (t - (base + half)))]
            rw [Nat.add_comm (lo + B ^ base * mid), Nat.mul_add_div hpos, Nat.div_eq_of_lt hLlt, Nat.add_zero]
            rw [Nat.add_comm lo, Nat.mul_add_div hpos, Nat.div_eq_of_lt hLlt2, Nat.add_zero]
      have hSame : finSum (B ^ half) (fun mid =>
            F (decodeVec B ((lo + B ^ base * mid) + B ^ base * B ^ half * hi))) =
          finSum (B ^ half) (fun mid =>
            F (fun t => if base ≤ t && t < base + half then decodeVec B mid (t - base) else outer t)) := by
        have hK : ∀ k, k ≤ B ^ half →
            finSum k (fun mid => F (decodeVec B ((lo + B ^ base * mid) + B ^ base * B ^ half * hi))) =
            finSum k (fun mid => F (fun t => if base ≤ t && t < base + half then decodeVec B mid (t - base) else outer t)) := by
          intro k hk; induction k with
          | zero => rfl
          | succ j ihj => simp only [finSum]; rw [ihj (by omega), hEq j (by omega)]
        exact hK (B ^ half) (Nat.le_refl _)
      rw [hSame]
      exact hInner outer hOuterLt
    have hLoSum := finSum_mono (B ^ base) (fun _ => LB * B ^ half) _ hGeLo
    rw [finSum_const] at hLoSum
    have hComm : LB * (B ^ base * B ^ half) = B ^ base * (LB * B ^ half) := by
      rw [Nat.mul_comm LB (B ^ base * B ^ half), Nat.mul_assoc, Nat.mul_comm (B ^ half) LB]
    rw [hComm]; exact hLoSum
  have hTailSum := finSum_mono (B ^ tail) (fun _ => LB * (B ^ base * B ^ half)) _ hGeTail
  rw [finSum_const] at hTailSum
  have hComm : LB * (B ^ base * B ^ half * B ^ tail) = B ^ tail * (LB * (B ^ base * B ^ half)) := by
    rw [Nat.mul_comm (B ^ base * B ^ half) (B ^ tail), ← Nat.mul_assoc, Nat.mul_comm LB (B ^ tail), Nat.mul_assoc]
  rw [hComm]; exact hTailSum

private theorem execCPTreeLog_diff_implies_lw (curTime : Nat) :
    ∀ (tr : CPTree) (mem : Nat → Nat) (lw : Nat → Option Nat) (c : Nat),
      (execCPTreeLog curTime tr mem lw).2.1 c ≠ mem c →
      (execCPTreeLog curTime tr mem lw).2.2.1 c = some curTime := by
  intro tr; induction tr with
  | done _ => intro _ _ _ h; exact False.elim (h rfl)
  | read addr k ih =>
    intro mem lw c h
    exact ih (mem addr) mem lw c h
  | write addr val k ih =>
    intro mem lw c h
    change (execCPTreeLog curTime k (memUpd mem addr val) (fun x => if x == addr then some curTime else lw x)).2.1 c ≠ mem c at h
    change (execCPTreeLog curTime k (memUpd mem addr val) (fun x => if x == addr then some curTime else lw x)).2.2.1 c = some curTime
    by_cases hNext : (execCPTreeLog curTime k (memUpd mem addr val) (fun x => if x == addr then some curTime else lw x)).2.1 c = memUpd mem addr val c
    · have hca : c = addr := by
        unfold memUpd at hNext
        by_cases hc : c = addr
        · exact hc
        · have hne : (c == addr) = false := beq_false_of_ne hc
          simp only [hne] at hNext; exact False.elim (h hNext)
      have hPres : ∀ (t2 : CPTree) (m2 : Nat → Nat) (lw2 : Nat → Option Nat),
          lw2 c = some curTime → (execCPTreeLog curTime t2 m2 lw2).2.2.1 c = some curTime := by
        intro t2; induction t2 with
        | done _ => intro _ _ hl; exact hl
        | read a2 k2 ih2 => intro m2 lw2 hl; exact ih2 (m2 a2) m2 lw2 hl
        | write a2 v2 k2 ih2 =>
          intro m2 lw2 hl; unfold execCPTreeLog
          refine ih2 (memUpd m2 a2 v2) _ ?_
          by_cases h2 : (c == a2) = true
          · simp [h2]
          · simp [h2, hl]
      refine hPres k (memUpd mem addr val) _ ?_
      subst hca; simp
    · exact ih (memUpd mem addr val) (fun x => if x == addr then some curTime else lw x) c hNext

private theorem runCPSeq_diff_lw (opTree : Nat → Nat → CPTree) (Δ : Nat → Nat) (base : Nat) :
    ∀ (k c : Nat),
      (runCPSeq opTree Δ (base + k)).1 c ≠ (runCPSeq opTree Δ base).1 c →
      ∃ s, (runCPSeq opTree Δ (base + k)).2.1 c = some s ∧ base ≤ s ∧ s < base + k := by
  intro k; induction k with
  | zero => intro c h; exact False.elim (h rfl)
  | succ m ih =>
    intro c h
    change (runCPSeq opTree Δ ((base + m) + 1)).1 c ≠ (runCPSeq opTree Δ base).1 c at h
    change ∃ s, (runCPSeq opTree Δ ((base + m) + 1)).2.1 c = some s ∧ base ≤ s ∧ s < base + (m + 1)
    let rm := runCPSeq opTree Δ (base + m)
    let rstep := execCPTreeLog (base + m) (opTree (base + m) (Δ (base + m))) rm.1 rm.2.1
    change rstep.2.1 c ≠ (runCPSeq opTree Δ base).1 c at h
    change ∃ s, rstep.2.2.1 c = some s ∧ base ≤ s ∧ s < base + (m + 1)
    by_cases hSame : rstep.2.1 c = rm.1 c
    · rw [hSame] at h
      rcases ih c h with ⟨s, hs, hlo, hhi⟩
      have hPres2 : ∀ (t2 : CPTree) (m2 : Nat → Nat) (lw2 : Nat → Option Nat),
          (∃ s0, lw2 c = some s0 ∧ base ≤ s0 ∧ s0 ≤ base + m) →
          ∃ s1, (execCPTreeLog (base + m) t2 m2 lw2).2.2.1 c = some s1 ∧ base ≤ s1 ∧ s1 ≤ base + m := by
        intro t2; induction t2 with
        | done _ => intro _ _ hex; exact hex
        | read a2 k2 ih2 => intro m2 lw2 hex; exact ih2 (m2 a2) m2 lw2 hex
        | write a2 v2 k2 ih2 =>
          intro m2 lw2 hex; unfold execCPTreeLog
          refine ih2 (memUpd m2 a2 v2) _ ?_
          by_cases hc2 : (c == a2) = true
          · exact ⟨base + m, by simp [hc2], Nat.le_add_right base m, Nat.le_refl _⟩
          · rcases hex with ⟨s0, h0, ha, hb⟩; exact ⟨s0, by simp [hc2, h0], ha, hb⟩
      rcases hPres2 (opTree (base + m) (Δ (base + m))) rm.1 rm.2.1 ⟨s, hs, hlo, by omega⟩ with ⟨s1, h1, ha, hb⟩
      exact ⟨s1, h1, ha, by omega⟩
    · have hLw := execCPTreeLog_diff_implies_lw (base + m) (opTree (base + m) (Δ (base + m))) rm.1 rm.2.1 c hSame
      exact ⟨base + m, hLw, by omega, by omega⟩

/-- Helper: `transferList` over `R_trees` of length `half` matches `runCPSeq` answers and is
    bounded in length by the number of `inNodeSplit` read events in the full `runCPSeq` log! -/
private theorem transferList_matches_runCPSeq (opTree : Nat → Nat → CPTree) (Δ : Nat → Nat)
    (L ell q : Nat) (hEll : ell < L) (hq : q < 2 ^ ell) :
    let h := L - 1 - ell
    let half := 2 ^ h
    let base := q * (2 * half)
    let memPre := (runCPSeq opTree Δ base).1
    let memMid := (runCPSeq opTree Δ (base + half)).1
    let rTrees := (List.range half).map (fun r => opTree (base + half + r) (Δ (base + half + r)))
    let resFull := runCPSeq opTree Δ (2 ^ L)
    (∀ r, r < half → (transferList memPre memMid rTrees memMid []).2.getD r 0 =
                      resFull.2.2.1.getD (2 ^ L - 1 - (base + half + r)) 0) ∧
    (transferList memPre memMid rTrees memMid []).1.length ≤
      resFull.2.2.2.foldl (fun acc ev => match ev.1 with
        | some s => if inNodeSplit L ell q s ev.2 then acc + 1 else acc
        | none => acc) 0 := by
  intro h half base memPre memMid rTrees resFull
  have hEnd : base + 2 * half ≤ 2 ^ L := by
    have hpow : 2 ^ ell * (2 * 2 ^ h) = 2 ^ L := by
      have hL : ell + (1 + h) = L := by omega
      rw [← hL, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hq1 : (q + 1) * (2 * half) ≤ 2 ^ ell * (2 * half) := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at hq1
    exact Nat.le_trans hq1 (Nat.le_of_eq hpow)
  -- Helper: `runCPSeq` answer at step `t < T` is invariant for all `T > t`!
  have hAnsLen : ∀ T, (runCPSeq opTree Δ T).2.2.1.length = T := by
    intro T; induction T with
    | zero => rfl
    | succ k ih => unfold runCPSeq; simp [ih]
  have hAnsAt : ∀ (T t : Nat), t < T →
      (runCPSeq opTree Δ T).2.2.1.getD (T - 1 - t) 0 =
      (execCPTreeLog t (opTree t (Δ t)) (runCPSeq opTree Δ t).1 (runCPSeq opTree Δ t).2.1).1 := by
    intro T; induction T with
    | zero => intro _ ht; omega
    | succ k ih =>
      intro t ht
      simp only [runCPSeq]
      by_cases htk : t = k
      · subst htk
        have h0 : t + 1 - 1 - t = 0 := by omega
        rw [h0]; rfl
      · have hidx : k + 1 - 1 - t = (k - 1 - t) + 1 := by omega
        rw [hidx]; simp only [List.getD_cons_succ]; exact ih t (by omega)
  -- Helper: foldl count over `inNodeSplit` is monotonic under list append!
  let cntNode : List (Option Nat × Nat) → Nat := fun evs =>
    evs.foldl (fun acc ev => match ev.1 with
      | some s => if inNodeSplit L ell q s ev.2 then acc + 1 else acc
      | none => acc) 0
  have hCntInit : ∀ a evs, evs.foldl (fun acc ev => match ev.1 with
      | some s => if inNodeSplit L ell q s ev.2 then acc + 1 else acc
      | none => acc) a = a + cntNode evs := by
    intro a evs; unfold cntNode
    induction evs generalizing a with
    | nil => simp
    | cons ev rest ih =>
      simp only [List.foldl_cons]
      cases ev.1 with
      | none => exact ih a
      | some s =>
        by_cases hc : inNodeSplit L ell q s ev.2 = true
        · simp only [hc, ite_true]; rw [ih (a + 1), ih 1]; omega
        · simp only [hc]; exact ih a
  have hCntApp : ∀ e1 e2, cntNode (e1 ++ e2) = cntNode e1 + cntNode e2 := by
    intro e1 e2; unfold cntNode; rw [List.foldl_append, hCntInit]
  have hEvsMono : ∀ T1 T2, T1 ≤ T2 → cntNode (runCPSeq opTree Δ T1).2.2.2 ≤ cntNode (runCPSeq opTree Δ T2).2.2.2 := by
    intro T1 T2 hle; induction hle with
    | refl => exact Nat.le_refl _
    | step _ ih =>
      simp only [runCPSeq]; rw [hCntApp]; exact Nat.le_trans ih (Nat.le_add_right _ _)
  -- Helper: for events produced at `curTime ∈ [base + half, base + 2*half)`,
  -- `countEventsFrom base (base + half) evs = cntNode evs`!
  have hEvsMatchNode : ∀ (curTime : Nat), base + half ≤ curTime → curTime < base + 2 * half →
      ∀ (tr : CPTree) (m : Nat → Nat) (lw : Nat → Option Nat),
        countEventsFrom base (base + half) (execCPTreeLog curTime tr m lw).2.2.2 =
        cntNode (execCPTreeLog curTime tr m lw).2.2.2 := by
    intro curTime hlo hhi tr; induction tr with
    | done _ => intro _ _; rfl
    | write addr val k ih => intro m lw; exact ih _ _
    | read addr k ih =>
      intro m lw; unfold execCPTreeLog; dsimp only
      have hRest := ih (m addr) m lw
      unfold countEventsFrom cntNode at hRest ⊢
      simp only [List.foldl_cons]
      cases lw addr with
      | none => exact hRest
      | some s =>
        have hIff : (decide (base ≤ s) && decide (s < base + half)) = inNodeSplit L ell q s curTime := by
          unfold inNodeSplit
          have h1 : decide (base + half ≤ curTime) = true := decide_eq_true hlo
          have h2 : decide (curTime < base + 2 * half) = true := decide_eq_true hhi
          dsimp only [base, half, h] at h1 h2 ⊢
          rw [h1, h2, Bool.and_true, Bool.and_true]
        by_cases hc : inNodeSplit L ell q s curTime = true
        · have hcL : (decide (base ≤ s) && decide (s < base + half)) = true := by rw [hIff, hc]
          simp only [hc, hcL, ite_true]
          rw [foldl_countEventsFrom_init, hCntInit]; unfold countEventsFrom cntNode; rw [hRest]
        · have hcL : (decide (base ≤ s) && decide (s < base + half)) = false := by
            rw [hIff]; cases h1 : inNodeSplit L ell q s curTime with | false => rfl | true => exact False.elim (hc h1)
          simp only [hc, hcL, Bool.false_eq_true, ite_false]; exact hRest
  -- Now run generalized induction over suffix `rTrees` starting at `start = base + half + j` (`j + rem = half`)!
  have hSuffix : ∀ (rem j : Nat) (seen : List Nat),
      j + rem = half →
      (∀ c, memList c seen = false → memMid c ≠ memPre c →
        ∃ s, (runCPSeq opTree Δ (base + half + j)).2.1 c = some s ∧ base ≤ s ∧ s < base + half) →
      let trs := (List.range rem).map (fun r => opTree (base + half + j + r) (Δ (base + half + j + r)))
      let mJ := (runCPSeq opTree Δ (base + half + j)).1
      let resT := transferList memPre memMid trs mJ seen
      (∀ r, r < rem → resT.2.getD r 0 = resFull.2.2.1.getD (2 ^ L - 1 - (base + half + j + r)) 0) ∧
      resT.1.length + cntNode (runCPSeq opTree Δ (base + half + j)).2.2.2 ≤
        cntNode (runCPSeq opTree Δ (base + 2 * half)).2.2.2 := by
    intro rem; induction rem with
    | zero =>
      intro j seen hj _
      have hje : base + half + j = base + 2 * half := by omega
      refine ⟨fun r hr => by omega, ?_⟩
      simp [transferList, hje]
    | succ k ih =>
      intro j seen hj hInv
      have hRange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
        List.range_succ_eq_map (n := k)
      have hMapEq : (List.range (k + 1)).map (fun r => opTree (base + half + j + r) (Δ (base + half + j + r))) =
          opTree (base + half + j) (Δ (base + half + j)) ::
          (List.range k).map (fun r => opTree (base + half + (j + 1) + r) (Δ (base + half + (j + 1) + r))) := by
        rw [hRange, List.map_cons, List.map_map, Nat.add_zero]
        congr 1
        refine List.map_congr_left ?_
        intro r _
        simp only [Function.comp_apply]
        have heq : base + half + j + (r + 1) = base + half + (j + 1) + r := by omega
        rw [heq]
      dsimp only
      rw [hMapEq]
      unfold transferList; dsimp only
      let tCur := base + half + j
      let rCur := runCPSeq opTree Δ tCur
      have hStep := transferTree_le_log_and_eq base (base + half) tCur (by omega)
                      memPre memMid (opTree tCur (Δ tCur)) rCur.1 rCur.2.1 seen hInv
      rcases hStep with ⟨hAns1, hMem1, hLen1, hInv1⟩
      have hNextSeq : runCPSeq opTree Δ (base + half + (j + 1)) =
          let l1 := execCPTreeLog tCur (opTree tCur (Δ tCur)) rCur.1 rCur.2.1
          (l1.2.1, l1.2.2.1, l1.1 :: rCur.2.2.1, rCur.2.2.2 ++ l1.2.2.2) := by
        have ht : base + half + (j + 1) = tCur + 1 := by dsimp only [tCur]; omega
        rw [ht]; rfl
      have hMemEq : (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).2.1 =
                    (runCPSeq opTree Δ (base + half + (j + 1))).1 := by
        rw [hMem1, hNextSeq]
      have hInvNext : ∀ c, memList c (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).2.2.1 = false →
          memMid c ≠ memPre c →
          ∃ s, (runCPSeq opTree Δ (base + half + (j + 1))).2.1 c = some s ∧ base ≤ s ∧ s < base + half := by
        rw [hNextSeq]; exact hInv1
      have hRec := ih (j + 1) (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).2.2.1 (by omega) hInvNext
      rw [← hMemEq] at hRec
      constructor
      · intro r hr
        cases r with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          rw [hAns1, hAnsAt (2 ^ L) tCur (by dsimp only [tCur]; omega)]
        | succ r' =>
          simp only [List.getD_cons_succ]
          have hr' := hRec.1 r' (by omega)
          have heq : base + half + (j + 1) + r' = base + half + j + (r' + 1) := by omega
          rw [heq] at hr'; exact hr'
      · rw [List.length_append]
        have hCntNext : cntNode (runCPSeq opTree Δ (base + half + (j + 1))).2.2.2 =
            cntNode rCur.2.2.2 + cntNode (execCPTreeLog tCur (opTree tCur (Δ tCur)) rCur.1 rCur.2.1).2.2.2 := by
          rw [hNextSeq]; exact hCntApp _ _
        have hMatchC := hEvsMatchNode tCur (by dsimp only [tCur]; omega) (by dsimp only [tCur]; omega)
                          (opTree tCur (Δ tCur)) rCur.1 rCur.2.1
        have hRecLen := hRec.2
        rw [hCntNext] at hRecLen
        have hLen1' : (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).1.length ≤
            cntNode (execCPTreeLog tCur (opTree tCur (Δ tCur)) rCur.1 rCur.2.1).2.2.2 := by
          rw [← hMatchC]; exact hLen1
        let len2 := (transferList memPre memMid
            ((List.range k).map (fun r => opTree (base + half + (j + 1) + r) (Δ (base + half + (j + 1) + r))))
            (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).2.1
            (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).2.2.1).1.length
        have hComb :
            (transferTree memPre memMid (opTree tCur (Δ tCur)) rCur.1 seen).1.length +
            len2 + cntNode rCur.2.2.2 ≤
            cntNode (runCPSeq opTree Δ (base + 2 * half)).2.2.2 := by
          have hAdd := Nat.add_le_add_right (Nat.add_le_add_right hLen1' len2) (cntNode rCur.2.2.2)
          have hSwap :
              cntNode (execCPTreeLog tCur (opTree tCur (Δ tCur)) rCur.1 rCur.2.1).2.2.2 +
              len2 + cntNode rCur.2.2.2 =
              len2 + (cntNode rCur.2.2.2 + cntNode (execCPTreeLog tCur (opTree tCur (Δ tCur)) rCur.1 rCur.2.1).2.2.2) := by
            omega
          exact Nat.le_trans hAdd (hSwap ▸ hRecLen)
        exact hComb
  have hInit := hSuffix half 0 [] (Nat.zero_add half) (fun c _ hdiff => by
    rw [Nat.add_zero]
    exact runCPSeq_diff_lw opTree Δ base half c hdiff)
  simp only [Nat.add_zero] at hInit
  refine ⟨hInit.1, ?_⟩
  have hM := hEvsMono (base + 2 * half) (2 ^ L) hEnd
  have h1 := hInit.2
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans h1 hM)

/-- **FIRST-PRINCIPLES UNCONDITIONAL PĂTRAȘCU–DEMAINE `Ω(m log m)` CELL-PROBE LOWER BOUND
    (`theorem_patrascu_demaine_omega_m_log_m_cell_probe_lb`)**:
    For EVERY depth `L ≥ 1` (`m = 2^L`), address width `a ≥ 1`, word width `w ≥ 1`,
    update bit-width `b = 2 * (a + w) + 2` (`O(1)` machine words when `a ≤ w`), and EVERY
    deterministic adaptive cell-probe data structure `DS : DynamicPrefixSumCellProbeDS L a w b`,
    there exists a concrete input sequence `Δ : Nat → Nat` (`Δ t < 2^b`) forcing at least
    `m * L / 2 = (2^L * L) / 2` actual cell probes (`2 * probes ≥ m * L`) — proved 100%
    from scratch via choice-free counting, bit-reversal interleaving, and LCA disjointness! -/
theorem theorem_patrascu_demaine_omega_m_log_m_cell_probe_lb
    (L a w : Nat) (hL : 1 ≤ L) (ha : 1 ≤ a) (hw : 1 ≤ w)
    (DS : DynamicPrefixSumCellProbeDS L a w (2 * (a + w) + 2)) :
    let b := 2 * (a + w) + 2
    let m := 2 ^ L
    ∃ Δ : Nat → Nat, (∀ t, t < m → Δ t < 2 ^ b) ∧
      m * L ≤ 2 * (runCPSeq DS.opTree Δ m).2.2.2.length := by
  have _ := hL
  intro b m
  let B := 2 ^ b
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  let D := 2 ^ (a + w)
  have hD2 : 2 ≤ D := by
    have hge : 1 ≤ a + w := by omega
    have hpow : 2 ^ 1 ≤ 2 ^ (a + w) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    exact hpow
  -- Define total read count as a function of `Δ`
  let totalReads : (Nat → Nat) → Nat := fun Δ => (runCPSeq DS.opTree Δ m).2.2.2.length
  let cntNode : Nat → Nat → (Nat → Nat) → Nat := fun ell q Δ =>
    (runCPSeq DS.opTree Δ m).2.2.2.foldl (fun acc ev => match ev.1 with
      | some s => if inNodeSplit L ell q s ev.2 then acc + 1 else acc
      | none => acc) 0
  -- Step 1: For EVERY internal node `(ell, q)`, `2 * ∑_Δ cntNode ell q Δ ≥ half * 2 * B^m`!
  have hNodeSum : ∀ ell q, ell < L → q < 2 ^ ell →
      (2 * 2 ^ (L - 1 - ell)) * B ^ m ≤ 2 * finSum (B ^ m) (fun code => cntNode ell q (decodeVec B code)) := by
    intro ell q hEll hq
    let h := L - 1 - ell
    let half := 2 ^ h
    let base := q * (2 * half)
    have hEnd : base + half ≤ m := by
      have hpow : 2 ^ ell * (2 * 2 ^ h) = 2 ^ L := by
        have hEq : ell + (1 + h) = L := by omega
        rw [← hEq, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      have hq1 : (q + 1) * (2 * half) ≤ 2 ^ ell * (2 * half) := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at hq1
      have hBase2 : base + 2 * half ≤ m := Nat.le_trans hq1 (Nat.le_of_eq hpow)
      omega
    rw [← finSum_mul_left]
    refine finSum_split_block B m base half hB1 hEnd (fun Δ => 2 * cntNode ell q Δ) (2 * half) ?_
    intro outer hOuterLt
    -- Fix `outer`, let `ic` range over `0 .. B^half - 1`!
    let mkΔ : Nat → (Nat → Nat) := fun ic t =>
      if base ≤ t && t < base + half then decodeVec B ic (t - base) else outer t
    have hΔLt : ∀ ic t, t < m → mkΔ ic t < B := by
      intro ic t ht; dsimp only [mkΔ]
      by_cases hc : (base ≤ t && t < base + half) = true
      · rw [if_pos hc]; exact decodeVec_lt B ic (t - base) hB1
      · rw [if_neg hc]; exact hOuterLt t ht
    -- Prefix before `base` is identical across ALL `ic`!
    have hPreSame : ∀ ic, runCPSeq DS.opTree (mkΔ ic) base = runCPSeq DS.opTree outer base := by
      intro ic
      have hRec : ∀ k, k ≤ base → runCPSeq DS.opTree (mkΔ ic) k = runCPSeq DS.opTree outer k := by
        intro k hk; induction k with
        | zero => rfl
        | succ j ihj =>
          unfold runCPSeq; rw [ihj (by omega)]
          have hcond : (base ≤ j && j < base + half) = false := by
            have : ¬ (base ≤ j) := by omega
            simp [this]
          dsimp only [mkΔ]; simp [hcond]
      exact hRec base (Nat.le_refl base)
    let memPre := (runCPSeq DS.opTree outer base).1
    let rTrees := (List.range half).map (fun r => DS.opTree (base + half + r) (outer (base + half + r)))
    have hRTreesSame : ∀ ic,
        (List.range half).map (fun r => DS.opTree (base + half + r) (mkΔ ic (base + half + r))) = rTrees := by
      intro ic; refine List.map_congr_left ?_; intro r _
      dsimp only [mkΔ]
      have hcond : (base ≤ base + half + r && base + half + r < base + half) = false := by
        have : ¬ (base + half + r < base + half) := by omega
        simp [this]
      simp [hcond]
    let fEnc : Nat → List Nat := fun ic =>
      let memMid := (runCPSeq DS.opTree (mkΔ ic) (base + half)).1
      ((transferList memPre memMid rTrees memMid []).1).map (encodeCellPair w)
    have hElem : ∀ ic, ic < B ^ half → ∀ x ∈ fEnc ic, x < D := by
      intro ic _ x hx
      dsimp only [fEnc] at hx
      rw [List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hBnd := DS.transferPairBound (mkΔ ic) ell q hEll hq
      dsimp only at hBnd
      rw [hPreSame ic, hRTreesSame ic] at hBnd
      rcases hBnd p hp with ⟨hpa, hpw⟩
      exact encodeCellPair_lt a w p hpa hpw
    have hInj : ∀ i1 i2, i1 < B ^ half → i2 < B ^ half → fEnc i1 = fEnc i2 → i1 = i2 := by
      intro i1 i2 hi1 hi2 hfEq
      -- Step A: `map (encodeCellPair w)` is injective -> raw `transferList`s are equal!
      have hRawEq :
          (transferList memPre (runCPSeq DS.opTree (mkΔ i1) (base + half)).1 rTrees
                        (runCPSeq DS.opTree (mkΔ i1) (base + half)).1 []).1 =
          (transferList memPre (runCPSeq DS.opTree (mkΔ i2) (base + half)).1 rTrees
                        (runCPSeq DS.opTree (mkΔ i2) (base + half)).1 []).1 := by
        have hMapInj : ∀ (l1 l2 : List (Nat × Nat)),
            (∀ p ∈ l1, p.2 < 2 ^ w) → (∀ p ∈ l2, p.2 < 2 ^ w) →
            l1.map (encodeCellPair w) = l2.map (encodeCellPair w) → l1 = l2 := by
          intro l1; induction l1 with
          | nil => intro l2 _ _ hm; cases l2 <;> simp at hm; rfl
          | cons p1 r1 ihr =>
            intro l2 hb1 hb2 hm
            cases l2 with
            | nil => simp at hm
            | cons p2 r2 =>
              simp only [List.map_cons] at hm; injection hm with hhd htl
              have hpEq := encodeCellPair_inj w p1 p2
                (hb1 p1 List.mem_cons_self) (hb2 p2 List.mem_cons_self) hhd
              rw [hpEq, ihr r2 (fun p hp => hb1 p (List.mem_cons_of_mem _ hp))
                               (fun p hp => hb2 p (List.mem_cons_of_mem _ hp)) htl]
        refine hMapInj _ _ ?_ ?_ hfEq
        · intro p hp
          have hB1' := DS.transferPairBound (mkΔ i1) ell q hEll hq
          dsimp only at hB1'; rw [hPreSame i1, hRTreesSame i1] at hB1'
          exact (hB1' p hp).2
        · intro p hp
          have hB2' := DS.transferPairBound (mkΔ i2) ell q hEll hq
          dsimp only at hB2'; rw [hPreSame i2, hRTreesSame i2] at hB2'
          exact (hB2' p hp).2
      -- Step B: By `theorem_cptree_reconstruct_from_transfer`, all right-half query answers match!
      have hAnsEq := theorem_cptree_reconstruct_from_transfer memPre _ _ rTrees hRawEq
      -- Step C: By `transferList_matches_runCPSeq` + `DS.hCorrect`, all `bitRevPrefixSum`s match!
      have hM1 := transferList_matches_runCPSeq DS.opTree (mkΔ i1) L ell q hEll hq
      have hM2 := transferList_matches_runCPSeq DS.opTree (mkΔ i2) L ell q hEll hq
      dsimp only at hM1 hM2
      rw [hPreSame i1, hRTreesSame i1] at hM1
      rw [hPreSame i2, hRTreesSame i2] at hM2
      have hC1 := DS.hCorrect (mkΔ i1) (hΔLt i1)
      have hC2 := DS.hCorrect (mkΔ i2) (hΔLt i2)
      have hQEq : ∀ r, r < half →
          bitRevPrefixSum L b (mkΔ i1) (base + half + r) =
          bitRevPrefixSum L b (mkΔ i2) (base + half + r) := by
        intro r hr
        have hEnd2 : base + half + r < 2 ^ L := by
          have hpow : 2 ^ ell * (2 * 2 ^ h) = 2 ^ L := by
            have hEq : ell + (1 + h) = L := by omega
            rw [← hEq, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          have hq1 : (q + 1) * (2 * half) ≤ 2 ^ ell * (2 * half) := Nat.mul_le_mul_right _ hq
          rw [Nat.add_mul, Nat.one_mul] at hq1
          have hBase2 : base + 2 * half ≤ 2 ^ L := Nat.le_trans hq1 (Nat.le_of_eq hpow)
          omega
        rw [← hC1 (base + half + r) hEnd2, ← hC2 (base + half + r) hEnd2,
            ← hM1.1 r hr, ← hM2.1 r hr, hAnsEq]
      -- Step D: By `theorem_bitRev_right_queries_determine_left_updates`, `decodeVec B i1 r = decodeVec B i2 r` for all `r < half`!
      have hLeftEq := theorem_bitRev_right_queries_determine_left_updates L b ell q hEll hq
                        (mkΔ i1) (mkΔ i2) (hΔLt i1) (hΔLt i2)
                        (fun t _ hOut => by
                          dsimp only [mkΔ]
                          have hc : (decide (base ≤ t) && decide (t < base + half)) = false := by
                            by_cases h1 : base ≤ t
                            · have h2 : ¬ (t < base + half) := fun hlt => hOut ⟨h1, hlt⟩
                              simp [h1, h2]
                            · simp [h1]
                          simp [hc]) hQEq
      have hDigitsEq : ∀ r, r < half → decodeVec B i1 r = decodeVec B i2 r := by
        intro r hr
        have h1 := hLeftEq r hr
        change mkΔ i1 (base + r) = mkΔ i2 (base + r) at h1
        dsimp only [mkΔ] at h1
        have hc : (decide (base ≤ base + r) && decide (base + r < base + half)) = true := by
          simp [hr]
        simp only [hc, ite_true, Nat.add_sub_cancel_left] at h1
        exact h1
      -- Reconstruct `i1 = i2` from equal base-`B` digits (`i1, i2 < B^half`)!
      have hRecon : ∀ k a1 a2, a1 < B ^ k → a2 < B ^ k →
          (∀ r, r < k → decodeVec B a1 r = decodeVec B a2 r) → a1 = a2 := by
        intro k; induction k with
        | zero => intro a1 a2 h1 h2 _; simp at h1 h2; omega
        | succ m' ihm' =>
          intro a1 a2 h1 h2 hd
          have h0 : a1 % B = a2 % B := by
            have := hd 0 (Nat.zero_lt_succ m')
            unfold decodeVec at this; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at this; exact this
          have hDivEq : a1 / B = a2 / B := by
            refine ihm' (a1 / B) (a2 / B)
              (by rw [Nat.pow_succ] at h1; exact (Nat.div_lt_iff_lt_mul hB1).mpr h1)
              (by rw [Nat.pow_succ] at h2; exact (Nat.div_lt_iff_lt_mul hB1).mpr h2) ?_
            intro r hr
            have hsr := hd (r + 1) (Nat.succ_lt_succ hr)
            unfold decodeVec at hsr ⊢
            rw [Nat.pow_succ, Nat.mul_comm (B ^ r) B, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hsr
            exact hsr
          have hdm1 := Nat.div_add_mod a1 B
          have hdm2 := Nat.div_add_mod a2 B
          rw [h0, hDivEq] at hdm1; omega
      exact hRecon half i1 i2 hi1 hi2 hDigitsEq
    -- Apply `theorem_inj_list_sum_half_lb` with `p = 2 * half`!
    have hHalfCond : 2 * D ^ (2 * half) ≤ B ^ half := by
      dsimp only [D, B, b]
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      have hExp : 1 + (a + w) * (2 * half) ≤ (2 * (a + w) + 2) * half := by
        have hpos : 1 ≤ half := Nat.one_le_two_pow
        have h1 : (2 * (a + w) + 2) * half = (a + w) * (2 * half) + 2 * half := by
          rw [Nat.add_mul, Nat.mul_comm 2 (a + w), Nat.mul_assoc (a + w) 2 half]
        omega
      have hPow : 2 ^ (1 + (a + w) * (2 * half)) ≤ 2 ^ ((2 * (a + w) + 2) * half) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hExp
      rw [Nat.pow_add, Nat.pow_one] at hPow
      exact hPow
    have hLb := theorem_inj_list_sum_half_lb (B ^ half) D (2 * half) hD2 fEnc hElem hInj hHalfCond
    have hLe : finSum (B ^ half) (fun ic => (fEnc ic).length) ≤
               finSum (B ^ half) (fun ic => cntNode ell q (mkΔ ic)) := by
      refine finSum_mono (B ^ half) _ _ ?_
      intro ic _
      dsimp only [fEnc, cntNode]
      rw [List.length_map]
      have hM := (transferList_matches_runCPSeq DS.opTree (mkΔ ic) L ell q hEll hq).2
      rw [hPreSame ic, hRTreesSame ic] at hM
      exact hM
    rw [Nat.mul_comm (2 * half) (B ^ half), finSum_mul_left]
    exact Nat.le_trans hLb (Nat.mul_le_mul_left 2 hLe)
  -- Step 2: Sum `hNodeSum` across ALL `ell < L` and ALL `q < 2^ell`, giving `m * L * B^m ≤ 2 * ∑_Δ ∑_{ell,q} cntNode`!
  have hLevelSum : ∀ ell, ell < L →
      m * B ^ m ≤ 2 * finSum (B ^ m) (fun code => finSum (2 ^ ell) (fun q => cntNode ell q (decodeVec B code))) := by
    intro ell hEll
    rw [finSum_swap (B ^ m) (2 ^ ell), ← finSum_mul_left]
    have hMono := finSum_mono (2 ^ ell) (fun _ => (2 * 2 ^ (L - 1 - ell)) * B ^ m)
      (fun q => 2 * finSum (B ^ m) (fun code => cntNode ell q (decodeVec B code)))
      (fun q hq => hNodeSum ell q hEll hq)
    rw [finSum_const] at hMono
    have hPowM : 2 ^ ell * (2 * 2 ^ (L - 1 - ell)) = m := by
      dsimp only [m]
      have hEq : ell + (1 + (L - 1 - ell)) = L := by omega
      calc 2 ^ ell * (2 * 2 ^ (L - 1 - ell))
          = 2 ^ ell * (2 ^ 1 * 2 ^ (L - 1 - ell)) := by rw [Nat.pow_one]
        _ = 2 ^ (ell + (1 + (L - 1 - ell))) := by rw [Nat.pow_add, Nat.pow_add]
        _ = 2 ^ L := congrArg (2 ^ ·) hEq
    rw [← Nat.mul_assoc, hPowM] at hMono
    exact hMono
  have hAllLevels : (m * L) * B ^ m ≤
      2 * finSum (B ^ m) (fun code => finSum L (fun ell => finSum (2 ^ ell) (fun q => cntNode ell q (decodeVec B code)))) := by
    rw [finSum_swap (B ^ m) L, ← finSum_mul_left]
    have hMono := finSum_mono L (fun _ => m * B ^ m)
      (fun ell => 2 * finSum (B ^ m) (fun code => finSum (2 ^ ell) (fun q => cntNode ell q (decodeVec B code))))
      hLevelSum
    rw [finSum_const] at hMono
    have hComm : (m * L) * B ^ m = L * (m * B ^ m) := by
      rw [Nat.mul_comm m L, Nat.mul_assoc]
    rw [hComm]; exact hMono
  -- Step 3: For EVERY `Δ`, `∑_{ell, q} cntNode ell q Δ ≤ totalReads Δ` by LCA disjointness!
  have hDisjoint : ∀ Δ, finSum L (fun ell => finSum (2 ^ ell) (fun q => cntNode ell q Δ)) ≤ totalReads Δ := by
    intro Δ
    dsimp only [cntNode, totalReads]
    -- Prove for ANY event list `evs`, `∑_{ell,q} foldl_cnt(evs) ≤ evs.length`!
    have hList : ∀ evs : List (Option Nat × Nat),
        finSum L (fun ell => finSum (2 ^ ell) (fun q =>
          evs.foldl (fun acc ev => match ev.1 with
            | some s => if inNodeSplit L ell q s ev.2 then acc + 1 else acc
            | none => acc) 0)) ≤ evs.length := by
      intro evs; induction evs with
      | nil =>
        simp only [List.foldl_nil, List.length_nil]
        have h0 : ∀ k, finSum k (fun ell => finSum (2 ^ ell) (fun _ => 0)) = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ j ihj => simp only [finSum]; rw [ihj, finSum_const, Nat.mul_zero]
        rw [h0 L]; exact Nat.le_refl 0
      | cons ev rest ih =>
        rw [List.length_cons]
        have hStep : ∀ ell q,
            (ev :: rest).foldl (fun acc e => match e.1 with
              | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
              | none => acc) 0 =
            (match ev.1 with
              | some s => if inNodeSplit L ell q s ev.2 then 1 else 0
              | none => 0) +
            rest.foldl (fun acc e => match e.1 with
              | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
              | none => acc) 0 := by
          intro ell q
          simp only [List.foldl_cons]
          have hInit : ∀ (xs : List (Option Nat × Nat)) (a : Nat), xs.foldl (fun acc e => match e.1 with
              | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
              | none => acc) a =
            a + xs.foldl (fun acc e => match e.1 with
              | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
              | none => acc) 0 := by
            intro xs; induction xs with
            | nil => intro a; simp
            | cons e2 r2 ihr2 =>
              intro a; simp only [List.foldl_cons]
              cases e2.1 with
              | none => exact ihr2 a
              | some s2 =>
                by_cases hc : inNodeSplit L ell q s2 e2.2 = true
                · simp only [hc, ite_true]; rw [ihr2 (a + 1), ihr2 1]; omega
                · simp only [hc]; exact ihr2 a
          cases ev.1 with
          | none => simp
          | some s =>
            by_cases hc : inNodeSplit L ell q s ev.2 = true
            · simp only [hc, ite_true]; exact hInit rest 1
            · simp only [hc]; simp
        have hSplitSum :
            finSum L (fun ell => finSum (2 ^ ell) (fun q =>
              (ev :: rest).foldl (fun acc e => match e.1 with
                | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
                | none => acc) 0)) =
            finSum L (fun ell => finSum (2 ^ ell) (fun q =>
              match ev.1 with
              | some s => if inNodeSplit L ell q s ev.2 then 1 else 0
              | none => 0)) +
            finSum L (fun ell => finSum (2 ^ ell) (fun q =>
              rest.foldl (fun acc e => match e.1 with
                | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
                | none => acc) 0)) := by
          rw [← finSum_add]
          have hEq : ∀ k, finSum k (fun ell => finSum (2 ^ ell) (fun q =>
              (ev :: rest).foldl (fun acc e => match e.1 with
                | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
                | none => acc) 0)) =
            finSum k (fun ell => (finSum (2 ^ ell) (fun q =>
              match ev.1 with
              | some s => if inNodeSplit L ell q s ev.2 then 1 else 0
              | none => 0)) +
              finSum (2 ^ ell) (fun q =>
                rest.foldl (fun acc e => match e.1 with
                  | some s => if inNodeSplit L ell q s e.2 then acc + 1 else acc
                  | none => acc) 0)) := by
            intro k; induction k with
            | zero => rfl
            | succ j ihj =>
              simp only [finSum]; rw [ihj, ← finSum_add]
              congr 1
              have hInner : ∀ r, finSum r (fun q =>
                  (ev :: rest).foldl (fun acc e => match e.1 with
                    | some s => if inNodeSplit L j q s e.2 then acc + 1 else acc
                    | none => acc) 0) =
                finSum r (fun q =>
                  (match ev.1 with
                    | some s => if inNodeSplit L j q s ev.2 then 1 else 0
                    | none => 0) +
                  rest.foldl (fun acc e => match e.1 with
                    | some s => if inNodeSplit L j q s e.2 then acc + 1 else acc
                    | none => acc) 0) := by
                intro r; induction r with
                | zero => rfl
                | succ u ihu => simp only [finSum]; rw [ihu, hStep j u]
              exact hInner (2 ^ j)
          exact hEq L
        rw [hSplitSum]
        have hOne : finSum L (fun ell => finSum (2 ^ ell) (fun q =>
            match ev.1 with
            | some s => if inNodeSplit L ell q s ev.2 then 1 else 0
            | none => 0)) ≤ 1 := by
          cases ev.1 with
          | none =>
            have h0 : ∀ k, finSum k (fun ell => finSum (2 ^ ell) (fun _ => 0)) = 0 := by
              intro k; induction k with
              | zero => rfl
              | succ j ihj => simp only [finSum]; rw [ihj, finSum_const, Nat.mul_zero]
            rw [h0 L]; omega
          | some s => exact theorem_lca_split_sum_le_one L s ev.2
        omega
    exact hList (runCPSeq DS.opTree Δ m).2.2.2
  have hTotSum : B ^ m * (m * L) ≤ finSum (B ^ m) (fun code => 2 * totalReads (decodeVec B code)) := by
    rw [Nat.mul_comm (B ^ m) (m * L), finSum_mul_left]
    refine Nat.le_trans hAllLevels (Nat.mul_le_mul_left 2 ?_)
    exact finSum_mono (B ^ m) _ _ (fun code _ => hDisjoint (decodeVec B code))
  -- Step 4: Choice-free averaging yields a concrete worst-case input `Δ = decodeVec B code`!
  rcases finSum_exists_ge_avg (B ^ m) (m * L) (fun code => 2 * totalReads (decodeVec B code))
    (Nat.pow_pos hB1) hTotSum with ⟨code, _, hCode⟩
  exact ⟨decodeVec B code, fun t _ => decodeVec_lt B code t hB1, hCode⟩


-- =============================================================================
-- SECTION 3: Exact `WordDAG(F)` Dynamic Prefix Sums vs. Closed-UTLC
--            Tree-Addressing, Moore-Locality, & `FixesGeOne`/`K`-Cancellation Barrier
-- =============================================================================

/-- Constructive dyadic rational `num / 2^exp` (100% closed under `s8s10` Thompson-`F` ops!). -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def ofInt (z : Int) : Dyad := ⟨z, 0⟩

def eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def eqvBool (a b : Dyad) : Bool :=
  a.num * (2 ^ b.exp : Int) == b.num * (2 ^ a.exp : Int)

def le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def leBool (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))

def addInt (a : Dyad) (k : Int) : Dyad :=
  ⟨a.num + k * (2 ^ a.exp : Int), a.exp⟩

def mul2 (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def div2 (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩

theorem two_pow_int_pos : ∀ e : Nat, (0 : Int) < (2 : Int) ^ e
  | 0 => by decide
  | e + 1 => by rw [Int.pow_succ]; have ih := two_pow_int_pos e; omega

theorem eqv_refl (a : Dyad) : eqv a a := rfl

theorem eqv_symm {a b : Dyad} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at h1 h2 ⊢
  have hpos : (0 : Int) < (2 : Int) ^ b.exp := two_pow_int_pos b.exp
  have hMul : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) =
              c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    have hL : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) =
              (a.num * (2 ^ b.exp : Int)) * (2 ^ c.exp : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int), ← Int.mul_assoc]
    have hR : c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
              (c.num * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int), ← Int.mul_assoc]
    rw [hL, hR, h1, ← h2]
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos) hMul

theorem leBool_true_iff (a b : Dyad) : leBool a b = true ↔ le a b :=
  decide_eq_true_iff

theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  unfold eqv at ha hb; unfold le
  have hp1 : (0 : Int) < (2 : Int) ^ a1.exp := two_pow_int_pos a1.exp
  have hp2 : (0 : Int) < (2 : Int) ^ a2.exp := two_pow_int_pos a2.exp
  have hq1 : (0 : Int) < (2 : Int) ^ b1.exp := two_pow_int_pos b1.exp
  have hq2 : (0 : Int) < (2 : Int) ^ b2.exp := two_pow_int_pos b2.exp
  have hId1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
              a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    have hL : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
              (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc ((2 : Int) ^ b1.exp), Int.mul_comm ((2 : Int) ^ b1.exp) ((2 : Int) ^ a2.exp), Int.mul_assoc]
    have hR : a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) =
              (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc ((2 : Int) ^ b2.exp), Int.mul_comm ((2 : Int) ^ b2.exp) ((2 : Int) ^ a1.exp),
          Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b2.exp) ((2 : Int) ^ b1.exp)]
    rw [hL, hR, ha]
  have hId2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
              b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    have hL : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
              (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm ((2 : Int) ^ a2.exp) ((2 : Int) ^ b2.exp),
          ← Int.mul_assoc ((2 : Int) ^ a1.exp), Int.mul_comm ((2 : Int) ^ a1.exp) ((2 : Int) ^ b2.exp),
          Int.mul_assoc]
    have hR : b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) =
              (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm ((2 : Int) ^ a1.exp) ((2 : Int) ^ b1.exp),
          ← Int.mul_assoc ((2 : Int) ^ a2.exp), Int.mul_comm ((2 : Int) ^ a2.exp) ((2 : Int) ^ b1.exp),
          Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a2.exp) ((2 : Int) ^ a1.exp)]
    rw [hL, hR, hb]
  have hm12 : (0 : Int) < (2 ^ a2.exp : Int) * (2 ^ b2.exp : Int) := Int.mul_pos hp2 hq2
  have hm11 : (0 : Int) < (2 ^ a1.exp : Int) * (2 ^ b1.exp : Int) := Int.mul_pos hp1 hq1
  constructor
  · intro h
    have hmul : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) ≤
                b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hm12)
    rw [hId1, hId2] at hmul
    exact Int.le_of_mul_le_mul_right hmul hm11
  · intro h
    have hmul : a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) ≤
                b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hm11)
    rw [← hId1, ← hId2] at hmul
    exact Int.le_of_mul_le_mul_right hmul hm12

theorem addInt_congr {a b : Dyad} (k : Int) (h : eqv a b) : eqv (addInt a k) (addInt b k) := by
  simp only [eqv, addInt] at h ⊢
  rw [Int.add_mul, Int.add_mul, h, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.exp), ← Int.mul_assoc]

theorem addInt_add (a : Dyad) (k1 k2 : Int) : eqv (addInt (addInt a k1) k2) (addInt a (k1 + k2)) := by
  simp only [eqv, addInt]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc, Int.add_mul, Int.add_mul]

theorem addInt_zero (a : Dyad) : eqv (addInt a 0) a := by
  simp only [eqv, addInt, Int.zero_mul, Int.add_zero]

theorem addInt_one_neg (a : Dyad) : eqv (addInt (addInt a 1) (-1)) a := by
  have h := addInt_add a 1 (-1)
  have h0 : (1 : Int) + (-1) = 0 := by omega
  rw [h0] at h; exact eqv_trans h (addInt_zero a)

theorem addInt_neg_one (a : Dyad) : eqv (addInt (addInt a (-1)) 1) a := by
  have h := addInt_add a (-1) 1
  have h0 : (-1 : Int) + 1 = 0 := by omega
  rw [h0] at h; exact eqv_trans h (addInt_zero a)

theorem mul2_div2 (a : Dyad) : eqv (mul2 (div2 a)) a := by
  simp only [eqv, mul2, div2, Int.pow_succ]
  rw [Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]

theorem div2_mul2 (a : Dyad) : eqv (div2 (mul2 a)) a := by
  simp only [eqv, mul2, div2, Int.pow_succ]
  rw [Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]

theorem addInt_le_addInt (a b : Dyad) (k : Int) : le (addInt a k) (addInt b k) ↔ le a b := by
  simp only [le, addInt]
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc k ((2 : Int) ^ a.exp),
      Int.mul_comm ((2 : Int) ^ a.exp) ((2 : Int) ^ b.exp), ← Int.mul_assoc k]
  constructor <;> (intro h; omega)

theorem ofNat_addInt (n : Nat) (k : Int) : eqv (addInt (ofNat n) k) (ofInt ((n : Int) + k)) := by
  simp only [eqv, addInt, ofNat, ofInt, Int.pow_zero, Int.mul_one]

end Dyad

-- Exact `s8s10` `general.py` Thompson-`F` wire semantics on `Dyad`!

/-- `X` (`k = 1` in `general.py`): `x/2` if `x ≤ 2`, else `x - 1`. -/
def fX (x : Dyad) : Dyad :=
  if Dyad.leBool x (Dyad.ofNat 2) then Dyad.div2 x else Dyad.addInt x (-1)

/-- `S = X^{-1} = raise0(1)` (`k = -1` in `general.py`): `2*x` if `x ≤ 1`, else `x + 1`. -/
def fS (x : Dyad) : Dyad :=
  if Dyad.leBool x (Dyad.ofNat 1) then Dyad.mul2 x else Dyad.addInt x 1

/-- `raise0(k) = S^k`. -/
def fRaise0 : Nat → Dyad → Dyad
  | 0, x => x
  | k + 1, x => fS (fRaise0 k x)

/-- `-raise0(k) = X^k`. -/
def fNegRaise0 : Nat → Dyad → Dyad
  | 0, x => x
  | k + 1, x => fX (fNegRaise0 k x)

/-- `lift(f)`: fixes `x ≤ 1`, maps `x > 1` to `1 + f(x - 1)`. -/
def fLift (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leBool x (Dyad.ofNat 1) then x else Dyad.addInt (f (Dyad.addInt x (-1))) 1

/-- Pure `BF`-mode `LA` bridge `v = bridge(u, false) = lift(u) ; X`. -/
def fBridgeBF (u : Dyad → Dyad) (x : Dyad) : Dyad :=
  fX (fLift u x)

/-- Inverse of pure `BF`-mode `LA` bridge: `v^{-1} = S ; lift(u^{-1})`. -/
def fInvBridgeBF (uInv : Dyad → Dyad) (x : Dyad) : Dyad :=
  fLift uInv (fS x)

/-- **BRAND-NEW THOMPSON-`F` CONJUGATION GENERATOR (`conjBridge k`)**:
    `cat(-v, lift^2(S), v)` where `v = bridge(raise0(k), false)`! -/
def conjBridge (k : Nat) (x : Dyad) : Dyad :=
  fBridgeBF (fRaise0 k) (fLift (fLift fS) (fInvBridgeBF (fNegRaise0 k) x))

/-- Inverse of `conjBridge k`: `cat(-v, lift^2(X), v)`! -/
def invConjBridge (k : Nat) (x : Dyad) : Dyad :=
  fBridgeBF (fRaise0 k) (fLift (fLift fX) (fInvBridgeBF (fNegRaise0 k) x))

-- Key exact algebraic properties of `fX`, `fS`, `fRaise0`, `fNegRaise0`!

theorem fS_of_ge1 {x : Dyad} (h : Dyad.le (Dyad.ofNat 1) x) :
    Dyad.eqv (fS x) (Dyad.addInt x 1) := by
  unfold fS
  by_cases hle : Dyad.leBool x (Dyad.ofNat 1) = true
  · rw [if_pos hle]
    have h1 := (Dyad.leBool_true_iff x (Dyad.ofNat 1)).mp hle
    simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at h h1
    have hEq : x.num = (2 : Int) ^ x.exp := by omega
    simp only [Dyad.eqv, Dyad.mul2, Dyad.addInt, hEq]
    congr 1; omega
  · rw [if_neg hle]; exact Dyad.eqv_refl _

theorem fX_of_ge2 {x : Dyad} (h : Dyad.le (Dyad.ofNat 2) x) :
    Dyad.eqv (fX x) (Dyad.addInt x (-1)) := by
  unfold fX
  by_cases hle : Dyad.leBool x (Dyad.ofNat 2) = true
  · rw [if_pos hle]
    have h1 := (Dyad.leBool_true_iff x (Dyad.ofNat 2)).mp hle
    simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at h h1
    have hEq : x.num = 2 * (2 : Int) ^ x.exp := by omega
    simp only [Dyad.eqv, Dyad.div2, Dyad.addInt, Int.pow_succ, hEq]
    have h2 : (2 * (2 : Int) ^ x.exp + (-1) * (2 : Int) ^ x.exp) * ((2 : Int) ^ x.exp * 2) =
              2 * (2 : Int) ^ x.exp * (2 : Int) ^ x.exp := by
      have hsub : 2 * (2 : Int) ^ x.exp + (-1) * (2 : Int) ^ x.exp = (2 : Int) ^ x.exp := by omega
      rw [hsub, Int.mul_comm ((2 : Int) ^ x.exp) 2, ← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ x.exp) 2]
    exact h2.symm
  · rw [if_neg hle]; exact Dyad.eqv_refl _

theorem fS_congr {a b : Dyad} (h : Dyad.eqv a b) : Dyad.eqv (fS a) (fS b) := by
  unfold fS
  have hiff : Dyad.leBool a (Dyad.ofNat 1) = Dyad.leBool b (Dyad.ofNat 1) := by
    have h1 := Dyad.le_congr h (Dyad.eqv_refl (Dyad.ofNat 1))
    cases ha : Dyad.leBool a (Dyad.ofNat 1) <;> cases hb : Dyad.leBool b (Dyad.ofNat 1)
    · rfl
    · have := h1.mpr ((Dyad.leBool_true_iff _ _).mp hb)
      rw [(Dyad.leBool_true_iff _ _).mpr this] at ha; cases ha
    · have := h1.mp ((Dyad.leBool_true_iff _ _).mp ha)
      rw [(Dyad.leBool_true_iff _ _).mpr this] at hb; cases hb
    · rfl
  rw [hiff]
  cases Dyad.leBool b (Dyad.ofNat 1) with
  | true =>
    simp only [Dyad.eqv, Dyad.mul2, ite_true] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]
  | false => exact Dyad.addInt_congr 1 h

theorem fX_congr {a b : Dyad} (h : Dyad.eqv a b) : Dyad.eqv (fX a) (fX b) := by
  unfold fX
  have hiff : Dyad.leBool a (Dyad.ofNat 2) = Dyad.leBool b (Dyad.ofNat 2) := by
    have h1 := Dyad.le_congr h (Dyad.eqv_refl (Dyad.ofNat 2))
    cases ha : Dyad.leBool a (Dyad.ofNat 2) <;> cases hb : Dyad.leBool b (Dyad.ofNat 2)
    · rfl
    · have := h1.mpr ((Dyad.leBool_true_iff _ _).mp hb)
      rw [(Dyad.leBool_true_iff _ _).mpr this] at ha; cases ha
    · have := h1.mp ((Dyad.leBool_true_iff _ _).mp ha)
      rw [(Dyad.leBool_true_iff _ _).mpr this] at hb; cases hb
    · rfl
  rw [hiff]
  cases Dyad.leBool b (Dyad.ofNat 2) with
  | true =>
    simp only [Dyad.eqv, Dyad.div2, ite_true, Int.pow_succ] at h ⊢
    rw [← Int.mul_assoc, ← Int.mul_assoc, h]
  | false => exact Dyad.addInt_congr (-1) h

theorem fX_fS (x : Dyad) : Dyad.eqv (fX (fS x)) x := by
  unfold fS
  by_cases h1 : Dyad.leBool x (Dyad.ofNat 1) = true
  · rw [if_pos h1]
    have hle1 : Dyad.le x (Dyad.ofNat 1) := (Dyad.leBool_true_iff _ _).mp h1
    have hle2 : Dyad.le (Dyad.mul2 x) (Dyad.ofNat 2) := by
      simp only [Dyad.le, Dyad.mul2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle1 ⊢; omega
    unfold fX; rw [if_pos ((Dyad.leBool_true_iff _ _).mpr hle2)]
    exact Dyad.div2_mul2 x
  · rw [if_neg h1]
    have hgt1 : ¬ Dyad.le x (Dyad.ofNat 1) := fun hc => h1 ((Dyad.leBool_true_iff _ _).mpr hc)
    have hge2 : Dyad.le (Dyad.ofNat 2) (Dyad.addInt x 1) := by
      simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt1 ⊢; omega
    exact Dyad.eqv_trans (fX_of_ge2 hge2) (Dyad.eqv_trans (Dyad.addInt_add x 1 (-1)) (Dyad.addInt_zero x))

theorem fS_fX (x : Dyad) : Dyad.eqv (fS (fX x)) x := by
  unfold fX
  by_cases h2 : Dyad.leBool x (Dyad.ofNat 2) = true
  · rw [if_pos h2]
    have hle2 : Dyad.le x (Dyad.ofNat 2) := (Dyad.leBool_true_iff _ _).mp h2
    have hle1 : Dyad.le (Dyad.div2 x) (Dyad.ofNat 1) := by
      simp only [Dyad.le, Dyad.div2, Dyad.ofNat, Int.pow_zero, Int.mul_one, Int.pow_succ] at hle2 ⊢; omega
    unfold fS; rw [if_pos ((Dyad.leBool_true_iff _ _).mpr hle1)]
    exact Dyad.mul2_div2 x
  · rw [if_neg h2]
    have hgt2 : ¬ Dyad.le x (Dyad.ofNat 2) := fun hc => h2 ((Dyad.leBool_true_iff _ _).mpr hc)
    have hge1 : Dyad.le (Dyad.ofNat 1) (Dyad.addInt x (-1)) := by
      simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt2 ⊢; omega
    exact Dyad.eqv_trans (fS_of_ge1 hge1) (Dyad.eqv_trans (Dyad.addInt_add x (-1) 1) (Dyad.addInt_zero x))

theorem fRaise0_congr (k : Nat) {a b : Dyad} (h : Dyad.eqv a b) :
    Dyad.eqv (fRaise0 k a) (fRaise0 k b) := by
  induction k with
  | zero => exact h
  | succ m ih => exact fS_congr ih

theorem fNegRaise0_congr (k : Nat) {a b : Dyad} (h : Dyad.eqv a b) :
    Dyad.eqv (fNegRaise0 k a) (fNegRaise0 k b) := by
  induction k with
  | zero => exact h
  | succ m ih => exact fX_congr ih

theorem fRaise0_fNegRaise0 (k : Nat) (x : Dyad) :
    Dyad.eqv (fRaise0 k (fNegRaise0 k x)) x := by
  have hComm : ∀ m y, fX (fNegRaise0 m y) = fNegRaise0 m (fX y) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ q ihq => intro y; unfold fNegRaise0; exact congrArg fX (ihq y)
  induction k generalizing x with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    unfold fRaise0 fNegRaise0
    rw [hComm m x]
    exact Dyad.eqv_trans (fS_congr (ih (fX x))) (fS_fX x)

theorem fLift_congr {f : Dyad → Dyad} (hC : ∀ {a b}, Dyad.eqv a b → Dyad.eqv (f a) (f b))
    {a b : Dyad} (h : Dyad.eqv a b) : Dyad.eqv (fLift f a) (fLift f b) := by
  unfold fLift
  have hiff : Dyad.leBool a (Dyad.ofNat 1) = Dyad.leBool b (Dyad.ofNat 1) := by
    have h1 := Dyad.le_congr h (Dyad.eqv_refl (Dyad.ofNat 1))
    cases ha : Dyad.leBool a (Dyad.ofNat 1) <;> cases hb : Dyad.leBool b (Dyad.ofNat 1)
    · rfl
    · have := h1.mpr ((Dyad.leBool_true_iff _ _).mp hb)
      rw [(Dyad.leBool_true_iff _ _).mpr this] at ha; cases ha
    · have := h1.mp ((Dyad.leBool_true_iff _ _).mp ha)
      rw [(Dyad.leBool_true_iff _ _).mpr this] at hb; cases hb
    · rfl
  rw [hiff]
  cases Dyad.leBool b (Dyad.ofNat 1) with
  | true => exact h
  | false => exact Dyad.addInt_congr 1 (hC (Dyad.addInt_congr (-1) h))

theorem fRaise0_of_ge1 : ∀ (k : Nat) {x : Dyad},
    Dyad.le (Dyad.ofNat 1) x → Dyad.eqv (fRaise0 k x) (Dyad.addInt x (k : Int))
  | 0, x, _ => Dyad.eqv_symm (Dyad.addInt_zero x)
  | k + 1, x, h => by
    unfold fRaise0
    have ih := fRaise0_of_ge1 k h
    have hge1 : Dyad.le (Dyad.ofNat 1) (fRaise0 k x) := by
      rw [Dyad.le_congr (Dyad.eqv_refl _) ih]
      simp only [Dyad.le, Dyad.ofNat, Dyad.addInt, Int.pow_zero, Int.mul_one] at h ⊢
      have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
      have hkm : (0 : Int) ≤ (k : Int) * (2 : Int) ^ x.exp := Int.mul_nonneg (by omega) (Int.le_of_lt hp)
      omega
    have h1 := fS_of_ge1 hge1
    have h2 := Dyad.addInt_congr 1 ih
    have h3 := Dyad.addInt_add x (k : Int) 1
    have h4 : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
    rw [h4] at h3
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)

theorem fNegRaise0_of_ge_succ : ∀ (k : Nat) {x : Dyad},
    Dyad.le (Dyad.ofNat (k + 1)) x → Dyad.eqv (fNegRaise0 k x) (Dyad.addInt x (-(k : Int)))
  | 0, x, _ => Dyad.eqv_symm (Dyad.addInt_zero x)
  | k + 1, x, h => by
    unfold fNegRaise0
    have hge_k : Dyad.le (Dyad.ofNat (k + 1)) x := by
      simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at h ⊢
      have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
      have hStep : ((k + 1 + 1 : Nat) : Int) * (2 : Int) ^ x.exp =
                   ((k + 1 : Nat) : Int) * (2 : Int) ^ x.exp + (2 : Int) ^ x.exp := by
        have : ((k + 1 + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      omega
    have ih := fNegRaise0_of_ge_succ k hge_k
    have hge2 : Dyad.le (Dyad.ofNat 2) (fNegRaise0 k x) := by
      rw [Dyad.le_congr (Dyad.eqv_refl _) ih]
      simp only [Dyad.le, Dyad.ofNat, Dyad.addInt, Int.pow_zero, Int.mul_one] at h ⊢
      have h1 : ((k + 1 + 1 : Nat) : Int) * (2 : Int) ^ x.exp =
                2 * (2 : Int) ^ x.exp + (k : Int) * (2 : Int) ^ x.exp := by
        have : ((k + 1 + 1 : Nat) : Int) = 2 + (k : Int) := by omega
        rw [this, Int.add_mul]
      rw [Int.neg_mul]
      omega
    have h1 := fX_of_ge2 hge2
    have h2 := Dyad.addInt_congr (-1) ih
    have h3 := Dyad.addInt_add x (-(k : Int)) (-1)
    have h4 : -(k : Int) + (-1) = -((k + 1 : Nat) : Int) := by omega
    rw [h4] at h3
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)

theorem fNegRaise0_of_le_succ : ∀ (k : Nat) {x : Dyad},
    Dyad.le x (Dyad.ofNat (k + 1)) → Dyad.le (fNegRaise0 k x) (Dyad.ofNat 1)
  | 0, x, h => h
  | k + 1, x, h => by
    unfold fNegRaise0 fX
    by_cases hle2 : Dyad.leBool (fNegRaise0 k x) (Dyad.ofNat 2) = true
    · rw [if_pos hle2]
      have h2 := (Dyad.leBool_true_iff _ _).mp hle2
      simp only [Dyad.le, Dyad.div2, Dyad.ofNat, Int.pow_zero, Int.mul_one, Int.pow_succ] at h2 ⊢; omega
    · rw [if_neg hle2]
      have hgt : ¬ Dyad.le x (Dyad.ofNat (k + 1)) := by
        intro hc
        have h1 := fNegRaise0_of_le_succ k hc
        have h2 : Dyad.le (fNegRaise0 k x) (Dyad.ofNat 2) := by
          simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at h1 ⊢
          have hp : (0 : Int) < (2 : Int) ^ (fNegRaise0 k x).exp := Dyad.two_pow_int_pos _
          omega
        exact hle2 ((Dyad.leBool_true_iff _ _).mpr h2)
      have hge : Dyad.le (Dyad.ofNat (k + 1)) x := by
        simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt ⊢; omega
      have hEq := fNegRaise0_of_ge_succ k hge
      rw [Dyad.le_congr (Dyad.addInt_congr (-1) hEq) (Dyad.eqv_refl _)]
      simp only [Dyad.le, Dyad.ofNat, Dyad.addInt, Int.pow_zero, Int.mul_one] at h ⊢
      have h1 : ((k + 1 + 1 : Nat) : Int) * (2 : Int) ^ x.exp =
                2 * (2 : Int) ^ x.exp + (k : Int) * (2 : Int) ^ x.exp := by
        have : ((k + 1 + 1 : Nat) : Int) = 2 + (k : Int) := by omega
        rw [this, Int.add_mul]
      rw [Int.neg_mul]
      omega

theorem fBridgeBF_fInvBridgeBF (k : Nat) (x : Dyad) :
    Dyad.eqv (fBridgeBF (fRaise0 k) (fInvBridgeBF (fNegRaise0 k) x)) x := by
  unfold fBridgeBF fInvBridgeBF
  have hLiftCancel : ∀ y, Dyad.eqv (fLift (fRaise0 k) (fLift (fNegRaise0 k) y)) y := by
    intro y; unfold fLift
    by_cases h1 : Dyad.leBool y (Dyad.ofNat 1) = true
    · rw [if_pos h1, if_pos h1]; exact Dyad.eqv_refl y
    · rw [if_neg h1]
      have hgt1 : ¬ Dyad.le y (Dyad.ofNat 1) := fun hc => h1 ((Dyad.leBool_true_iff _ _).mpr hc)
      have hPosPres : ∀ (j : Nat) (z : Dyad), ¬ Dyad.le z (Dyad.ofNat 0) → ¬ Dyad.le (fNegRaise0 j z) (Dyad.ofNat 0) := by
        intro j; induction j with
        | zero => intro z hz; exact hz
        | succ m ihm =>
          intro z hz; unfold fNegRaise0 fX
          have hm := ihm z hz
          by_cases h2 : Dyad.leBool (fNegRaise0 m z) (Dyad.ofNat 2) = true
          · rw [if_pos h2]; simp only [Dyad.le, Dyad.div2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hm ⊢; omega
          · rw [if_neg h2]
            have hgt2 : ¬ Dyad.le (fNegRaise0 m z) (Dyad.ofNat 2) := fun hc => h2 ((Dyad.leBool_true_iff _ _).mpr hc)
            simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt2 ⊢
            have hp : (0 : Int) < (2 : Int) ^ (fNegRaise0 m z).exp := Dyad.two_pow_int_pos _
            omega
      have hPosY : ¬ Dyad.le (Dyad.addInt y (-1)) (Dyad.ofNat 0) := by
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt1 ⊢; omega
      have hPosNeg := hPosPres k (Dyad.addInt y (-1)) hPosY
      have hGt1' : Dyad.leBool (Dyad.addInt (fNegRaise0 k (Dyad.addInt y (-1))) 1) (Dyad.ofNat 1) = false := by
        cases hc : Dyad.leBool (Dyad.addInt (fNegRaise0 k (Dyad.addInt y (-1))) 1) (Dyad.ofNat 1) with
        | false => rfl
        | true =>
          have hle := (Dyad.leBool_true_iff _ _).mp hc
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hPosNeg; omega
      simp only [hGt1', Bool.false_eq_true, ite_false]
      have hSub : Dyad.eqv (Dyad.addInt (Dyad.addInt (fNegRaise0 k (Dyad.addInt y (-1))) 1) (-1))
                           (fNegRaise0 k (Dyad.addInt y (-1))) :=
        Dyad.addInt_one_neg _
      have hR := Dyad.eqv_trans (fRaise0_congr k hSub) (fRaise0_fNegRaise0 k (Dyad.addInt y (-1)))
      exact Dyad.eqv_trans (Dyad.addInt_congr 1 hR) (Dyad.addInt_neg_one y)
  exact Dyad.eqv_trans (fX_congr (hLiftCancel (fS x))) (fX_fS x)

/-- **BRAND-NEW POSITIVE DISCOVERY (`theorem_conjBridge_eq_X_shift`)**:
    In Thompson's group `F` (`s8s10` wire algebra `WordDAG(F)`), the `O(1)`-node conjugation
    `conjBridge k = (-v) ; lift^2(S) ; v` (where `v = bridge(raise0 k, false)`) acts EXACTLY as:
    1. Identity on ALL `x ≤ k + 1`: `(conjBridge k x) ≈ x`, AND
    2. `+1` shift on ALL `x ≥ k + 2`: `(conjBridge k x) ≈ x + 1`!
    (And symmetrically `invConjBridge k` fixes `x ≤ k + 1` and shifts `x ≥ k + 3` by `-1`!) -/
theorem theorem_conjBridge_eq_X_shift (k : Nat) (x : Dyad) :
    (Dyad.le x (Dyad.ofNat (k + 1)) → Dyad.eqv (conjBridge k x) x) ∧
    (Dyad.le (Dyad.ofNat (k + 2)) x → Dyad.eqv (conjBridge k x) (Dyad.addInt x 1)) := by
  constructor
  · intro hle
    unfold conjBridge
    have hInvLe2 : Dyad.le (fInvBridgeBF (fNegRaise0 k) x) (Dyad.ofNat 2) := by
      unfold fInvBridgeBF fLift
      by_cases h1 : Dyad.leBool (fS x) (Dyad.ofNat 1) = true
      · rw [if_pos h1]
        have h1' := (Dyad.leBool_true_iff _ _).mp h1
        simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at h1' ⊢
        have hp : (0 : Int) < (2 : Int) ^ (fS x).exp := Dyad.two_pow_int_pos _
        omega
      · rw [if_neg h1]
        have hSubLe : Dyad.le (Dyad.addInt (fS x) (-1)) (Dyad.ofNat (k + 1)) := by
          unfold fS
          by_cases hx1 : Dyad.leBool x (Dyad.ofNat 1) = true
          · rw [if_pos hx1]
            have hx1' := (Dyad.leBool_true_iff _ _).mp hx1
            simp only [Dyad.le, Dyad.addInt, Dyad.mul2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hx1' ⊢
            have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
            have hkm : (0 : Int) ≤ (k : Int) * (2 : Int) ^ x.exp := Int.mul_nonneg (by omega) (Int.le_of_lt hp)
            have h1k : ((k + 1 : Nat) : Int) * (2 : Int) ^ x.exp = (k : Int) * (2 : Int) ^ x.exp + (2 : Int) ^ x.exp := by
              have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
              rw [this, Int.add_mul, Int.one_mul]
            omega
          · rw [if_neg hx1]
            rw [Dyad.le_congr (Dyad.addInt_one_neg x) (Dyad.eqv_refl _)]
            exact hle
        have hNegLe1 := fNegRaise0_of_le_succ k hSubLe
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hNegLe1 ⊢; omega
    have hLift2Fix : ∀ y, Dyad.le y (Dyad.ofNat 2) → Dyad.eqv (fLift (fLift fS) y) y := by
      intro y hy; unfold fLift
      by_cases hy1 : Dyad.leBool y (Dyad.ofNat 1) = true
      · rw [if_pos hy1]; exact Dyad.eqv_refl y
      · rw [if_neg hy1]
        have hySub1 : Dyad.le (Dyad.addInt y (-1)) (Dyad.ofNat 1) := by
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hy ⊢; omega
        rw [if_pos ((Dyad.leBool_true_iff _ _).mpr hySub1)]
        exact Dyad.eqv_trans (Dyad.addInt_add y (-1) 1) (Dyad.addInt_zero y)
    have hFix := hLift2Fix _ hInvLe2
    have hBr := fX_congr (fLift_congr (fRaise0_congr k) hFix)
    exact Dyad.eqv_trans hBr (fBridgeBF_fInvBridgeBF k x)
  · intro hge
    unfold conjBridge
    have hxGe1 : Dyad.le (Dyad.ofNat 1) x := by
      simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hge ⊢
      have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
      have hkm : (0 : Int) ≤ (k : Int) * (2 : Int) ^ x.exp := Int.mul_nonneg (by omega) (Int.le_of_lt hp)
      have h2k : ((k + 2 : Nat) : Int) * (2 : Int) ^ x.exp = (k : Int) * (2 : Int) ^ x.exp + 2 * (2 : Int) ^ x.exp := by
        have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
        rw [this, Int.add_mul]
      omega
    have hSx : Dyad.eqv (fS x) (Dyad.addInt x 1) := fS_of_ge1 hxGe1
    have hInvEq : Dyad.eqv (fInvBridgeBF (fNegRaise0 k) x) (Dyad.addInt x (1 - (k : Int))) := by
      unfold fInvBridgeBF
      have h1 := fLift_congr (fNegRaise0_congr k) hSx
      have hGt1 : Dyad.leBool (Dyad.addInt x 1) (Dyad.ofNat 1) = false := by
        cases hc : Dyad.leBool (Dyad.addInt x 1) (Dyad.ofNat 1) with
        | false => rfl
        | true =>
          have hle := (Dyad.leBool_true_iff _ _).mp hc
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hxGe1
          have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
          omega
      have hL2 : Dyad.eqv (fLift (fNegRaise0 k) (Dyad.addInt x 1)) (Dyad.addInt x (1 - (k : Int))) := by
        unfold fLift; simp only [hGt1, Bool.false_eq_true, ite_false]
        have hSub : Dyad.eqv (Dyad.addInt (Dyad.addInt x 1) (-1)) x :=
          Dyad.eqv_trans (Dyad.addInt_add x 1 (-1)) (Dyad.addInt_zero x)
        have hxGeK1 : Dyad.le (Dyad.ofNat (k + 1)) x := by
          simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hge ⊢
          have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
          have h12 : ((k + 2 : Nat) : Int) * (2 : Int) ^ x.exp = ((k + 1 : Nat) : Int) * (2 : Int) ^ x.exp + (2 : Int) ^ x.exp := by
            have : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
            rw [this, Int.add_mul, Int.one_mul]
          omega
        have hNeg := Dyad.eqv_trans (fNegRaise0_congr k hSub) (fNegRaise0_of_ge_succ k hxGeK1)
        have hAdd := Dyad.eqv_trans (Dyad.addInt_congr 1 hNeg) (Dyad.addInt_add x (-(k : Int)) 1)
        have hE : -(k : Int) + 1 = 1 - (k : Int) := by omega
        rw [hE] at hAdd; exact hAdd
      exact Dyad.eqv_trans h1 hL2
    have hYGe3 : Dyad.le (Dyad.ofNat 3) (Dyad.addInt x (1 - (k : Int))) := by
      simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hge ⊢
      have h1 : (1 - (k : Int)) * (2 : Int) ^ x.exp = (2 : Int) ^ x.exp - (k : Int) * (2 : Int) ^ x.exp := by
        rw [Int.sub_mul, Int.one_mul]
      have h2 : ((k + 2 : Nat) : Int) * (2 : Int) ^ x.exp = (k : Int) * (2 : Int) ^ x.exp + 2 * (2 : Int) ^ x.exp := by
        have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
        rw [this, Int.add_mul]
      omega
    have hLift2Add : ∀ y, Dyad.le (Dyad.ofNat 3) y → Dyad.eqv (fLift (fLift fS) y) (Dyad.addInt y 1) := by
      intro y hy
      have hGt1 : Dyad.leBool y (Dyad.ofNat 1) = false := by
        cases hc : Dyad.leBool y (Dyad.ofNat 1) with
        | false => rfl
        | true =>
          have hle := (Dyad.leBool_true_iff _ _).mp hc
          simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hy
          have hp : (0 : Int) < (2 : Int) ^ y.exp := Dyad.two_pow_int_pos y.exp
          omega
      have hGt2 : Dyad.leBool (Dyad.addInt y (-1)) (Dyad.ofNat 1) = false := by
        cases hc : Dyad.leBool (Dyad.addInt y (-1)) (Dyad.ofNat 1) with
        | false => rfl
        | true =>
          have hle := (Dyad.leBool_true_iff _ _).mp hc
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hy
          have hp : (0 : Int) < (2 : Int) ^ y.exp := Dyad.two_pow_int_pos y.exp
          omega
      have hGe1 : Dyad.le (Dyad.ofNat 1) (Dyad.addInt (Dyad.addInt y (-1)) (-1)) := by
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hy ⊢; omega
      unfold fLift; simp only [hGt1, hGt2, Bool.false_eq_true, ite_false]
      have h1 := fS_of_ge1 hGe1
      have h2 := Dyad.addInt_congr 1 (Dyad.addInt_congr 1 h1)
      have h3 := Dyad.eqv_trans (Dyad.addInt_add (Dyad.addInt (Dyad.addInt y (-1)) (-1)) 1 1)
                                (Dyad.addInt_add (Dyad.addInt y (-1)) (-1) 2)
      have h4 := Dyad.eqv_trans h3 (Dyad.addInt_add y (-1) 1)
      have h5 := Dyad.eqv_trans (Dyad.addInt_congr 1 h4) (Dyad.addInt_add y 0 1)
      exact Dyad.eqv_trans h2 h5
    have hMid := Dyad.eqv_trans (fLift_congr (fLift_congr fS_congr) hInvEq)
                   (Dyad.eqv_trans (hLift2Add _ hYGe3) (Dyad.addInt_add x (1 - (k : Int)) 1))
    have hZGe2 : Dyad.le (Dyad.ofNat 2) (Dyad.addInt x ((1 - (k : Int)) + 1)) := by
      simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hge ⊢
      have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
      have h1 : (1 - (k : Int) + 1) * (2 : Int) ^ x.exp = 2 * (2 : Int) ^ x.exp - (k : Int) * (2 : Int) ^ x.exp := by
        have : 1 - (k : Int) + 1 = 2 - (k : Int) := by omega
        rw [this, Int.sub_mul]
      have h2 : ((k + 2 : Nat) : Int) * (2 : Int) ^ x.exp = (k : Int) * (2 : Int) ^ x.exp + 2 * (2 : Int) ^ x.exp := by
        have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
        rw [this, Int.add_mul]
      omega
    have hBridgeAdd : ∀ z, Dyad.le (Dyad.ofNat 2) z → Dyad.eqv (fBridgeBF (fRaise0 k) z) (Dyad.addInt z ((k : Int) - 1)) := by
      intro z hz; unfold fBridgeBF fLift
      have hGt1 : Dyad.leBool z (Dyad.ofNat 1) = false := by
        cases hc : Dyad.leBool z (Dyad.ofNat 1) with
        | false => rfl
        | true =>
          have hle := (Dyad.leBool_true_iff _ _).mp hc
          simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hz
          have hp : (0 : Int) < (2 : Int) ^ z.exp := Dyad.two_pow_int_pos z.exp
          omega
      simp only [hGt1, Bool.false_eq_true, ite_false]
      have hzSub1 : Dyad.le (Dyad.ofNat 1) (Dyad.addInt z (-1)) := by
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hz ⊢; omega
      have hR := Dyad.eqv_trans (Dyad.addInt_congr 1 (fRaise0_of_ge1 k hzSub1))
                   (Dyad.eqv_trans (Dyad.addInt_add (Dyad.addInt z (-1)) (k : Int) 1) (Dyad.addInt_add z (-1) ((k : Int) + 1)))
      have hGe2' : Dyad.le (Dyad.ofNat 2) (Dyad.addInt (fRaise0 k (Dyad.addInt z (-1))) 1) := by
        rw [Dyad.le_congr (Dyad.eqv_refl _) hR]
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hz ⊢
        have hp : (0 : Int) < (2 : Int) ^ z.exp := Dyad.two_pow_int_pos z.exp
        have hkm : (0 : Int) ≤ (k : Int) * (2 : Int) ^ z.exp := Int.mul_nonneg (by omega) (Int.le_of_lt hp)
        have h1 : (-1 + ((k : Int) + 1)) * (2 : Int) ^ z.exp = (k : Int) * (2 : Int) ^ z.exp := by
          have : -1 + ((k : Int) + 1) = (k : Int) := by omega
          rw [this]
        omega
      have hX1 := Dyad.eqv_trans (fX_of_ge2 hGe2') (Dyad.addInt_congr (-1) hR)
      have hX2 := Dyad.eqv_trans hX1 (Dyad.addInt_add z (-1 + ((k : Int) + 1)) (-1))
      have hE : -1 + ((k : Int) + 1) + (-1) = (k : Int) - 1 := by omega
      rw [hE] at hX2; exact hX2
    have hFinal := Dyad.eqv_trans (fX_congr (fLift_congr (fRaise0_congr k) hMid))
                     (Dyad.eqv_trans (hBridgeAdd _ hZGe2) (Dyad.addInt_add x (1 - (k : Int) + 1) ((k : Int) - 1)))
    have hE : 1 - (k : Int) + 1 + ((k : Int) - 1) = 1 := by omega
    rw [hE] at hFinal; exact hFinal

/-- Symmetrically, `invConjBridge k` fixes `x ≤ k + 1` and shifts `x ≥ k + 3` by `-1`! -/
theorem theorem_invConjBridge_eq_X_shift_inv (k : Nat) (x : Dyad) :
    (Dyad.le x (Dyad.ofNat (k + 1)) → Dyad.eqv (invConjBridge k x) x) ∧
    (Dyad.le (Dyad.ofNat (k + 3)) x → Dyad.eqv (invConjBridge k x) (Dyad.addInt x (-1))) := by
  have hInvCancel : ∀ y, Dyad.eqv (invConjBridge k (conjBridge k y)) y := by
    intro y; unfold invConjBridge conjBridge
    have hMid : Dyad.eqv (fInvBridgeBF (fNegRaise0 k) (fBridgeBF (fRaise0 k) (fLift (fLift fS) (fInvBridgeBF (fNegRaise0 k) y))))
                         (fLift (fLift fS) (fInvBridgeBF (fNegRaise0 k) y)) := by
      unfold fInvBridgeBF fBridgeBF
      have hSX := fS_fX (fLift (fRaise0 k) (fLift (fLift fS) (fInvBridgeBF (fNegRaise0 k) y)))
      have h1 := fLift_congr (fNegRaise0_congr k) hSX
      have hNegPos : ∀ (j : Nat) (z : Dyad), Dyad.eqv (fNegRaise0 j (fRaise0 j z)) z := by
        intro j; induction j with
        | zero => intro z; exact Dyad.eqv_refl z
        | succ m ihm =>
          intro z; unfold fNegRaise0 fRaise0
          have hPush : ∀ (r : Nat) (u : Dyad), Dyad.eqv (fX (fNegRaise0 r u)) (fNegRaise0 r (fX u)) := by
            intro r; induction r with
            | zero => intro u; exact Dyad.eqv_refl _
            | succ q ihq => intro u; unfold fNegRaise0; exact fX_congr (ihq u)
          exact Dyad.eqv_trans (hPush m (fS (fRaise0 m z)))
                  (Dyad.eqv_trans (fNegRaise0_congr m (fX_fS (fRaise0 m z))) (ihm z))
      have hLiftC : ∀ z, Dyad.eqv (fLift (fNegRaise0 k) (fLift (fRaise0 k) z)) z := by
        intro z; unfold fLift
        by_cases h1 : Dyad.leBool z (Dyad.ofNat 1) = true
        · rw [if_pos h1, if_pos h1]; exact Dyad.eqv_refl z
        · rw [if_neg h1]
          have hgt1 : ¬ Dyad.le z (Dyad.ofNat 1) := fun hc => h1 ((Dyad.leBool_true_iff _ _).mpr hc)
          have hPosZ : ¬ Dyad.le (Dyad.addInt z (-1)) (Dyad.ofNat 0) := by
            simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt1 ⊢; omega
          have hPosR : ∀ j (u : Dyad), ¬ Dyad.le u (Dyad.ofNat 0) → ¬ Dyad.le (fRaise0 j u) (Dyad.ofNat 0) := by
            intro j; induction j with
            | zero => intro u hu; exact hu
            | succ m ihm =>
              intro u hu; unfold fRaise0 fS; have hm := ihm u hu
              by_cases hc : Dyad.leBool (fRaise0 m u) (Dyad.ofNat 1) = true
              · rw [if_pos hc]; simp only [Dyad.le, Dyad.mul2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hm ⊢; omega
              · rw [if_neg hc]; simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hm ⊢
                have hp : (0 : Int) < (2 : Int) ^ (fRaise0 m u).exp := Dyad.two_pow_int_pos _
                omega
          have hPR := hPosR k (Dyad.addInt z (-1)) hPosZ
          have hGt1' : Dyad.leBool (Dyad.addInt (fRaise0 k (Dyad.addInt z (-1))) 1) (Dyad.ofNat 1) = false := by
            cases hc : Dyad.leBool (Dyad.addInt (fRaise0 k (Dyad.addInt z (-1))) 1) (Dyad.ofNat 1) with
            | false => rfl
            | true =>
              have hle := (Dyad.leBool_true_iff _ _).mp hc
              simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hPR; omega
          simp only [hGt1', Bool.false_eq_true, ite_false]
          have hSub := Dyad.addInt_one_neg (fRaise0 k (Dyad.addInt z (-1)))
          have hN := Dyad.eqv_trans (fNegRaise0_congr k hSub) (hNegPos k (Dyad.addInt z (-1)))
          exact Dyad.eqv_trans (Dyad.addInt_congr 1 hN) (Dyad.addInt_neg_one z)
      exact Dyad.eqv_trans h1 (hLiftC _)
    have hLiftXS : ∀ z, Dyad.eqv (fLift (fLift fX) (fLift (fLift fS) z)) z := by
      intro z
      have hLift1 : ∀ (f g : Dyad → Dyad), (∀ u, Dyad.eqv (g (f u)) u) →
          (∀ {a b}, Dyad.eqv a b → Dyad.eqv (g a) (g b)) →
          (∀ u, ¬ Dyad.le u (Dyad.ofNat 0) → ¬ Dyad.le (f u) (Dyad.ofNat 0)) →
          ∀ w, Dyad.eqv (fLift g (fLift f w)) w := by
        intro f g hGF hGC hFPos w; unfold fLift
        by_cases h1 : Dyad.leBool w (Dyad.ofNat 1) = true
        · rw [if_pos h1, if_pos h1]; exact Dyad.eqv_refl w
        · rw [if_neg h1]
          have hgt1 : ¬ Dyad.le w (Dyad.ofNat 1) := fun hc => h1 ((Dyad.leBool_true_iff _ _).mpr hc)
          have hPosW : ¬ Dyad.le (Dyad.addInt w (-1)) (Dyad.ofNat 0) := by
            simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt1 ⊢; omega
          have hPF := hFPos _ hPosW
          have hGt1' : Dyad.leBool (Dyad.addInt (f (Dyad.addInt w (-1))) 1) (Dyad.ofNat 1) = false := by
            cases hc : Dyad.leBool (Dyad.addInt (f (Dyad.addInt w (-1))) 1) (Dyad.ofNat 1) with
            | false => rfl
            | true =>
              have hle := (Dyad.leBool_true_iff _ _).mp hc
              simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hPF; omega
          simp only [hGt1', Bool.false_eq_true, ite_false]
          have hSub := Dyad.addInt_one_neg (f (Dyad.addInt w (-1)))
          exact Dyad.eqv_trans (Dyad.addInt_congr 1 (Dyad.eqv_trans (hGC hSub) (hGF _)))
                  (Dyad.addInt_neg_one w)
      have hSPos : ∀ u, ¬ Dyad.le u (Dyad.ofNat 0) → ¬ Dyad.le (fS u) (Dyad.ofNat 0) := by
        intro u hu; unfold fS
        by_cases hc : Dyad.leBool u (Dyad.ofNat 1) = true
        · rw [if_pos hc]; simp only [Dyad.le, Dyad.mul2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hu ⊢; omega
        · rw [if_neg hc]; simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hu ⊢
          have hp : (0 : Int) < (2 : Int) ^ u.exp := Dyad.two_pow_int_pos u.exp
          omega
      have hLSPos : ∀ u, ¬ Dyad.le u (Dyad.ofNat 0) → ¬ Dyad.le (fLift fS u) (Dyad.ofNat 0) := by
        intro u hu; unfold fLift
        by_cases hc : Dyad.leBool u (Dyad.ofNat 1) = true
        · rw [if_pos hc]; exact hu
        · rw [if_neg hc]
          have hgt1 : ¬ Dyad.le u (Dyad.ofNat 1) := fun h1 => hc ((Dyad.leBool_true_iff _ _).mpr h1)
          have hPosU : ¬ Dyad.le (Dyad.addInt u (-1)) (Dyad.ofNat 0) := by
            simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt1 ⊢; omega
          have hPS := hSPos _ hPosU
          have hp : (0 : Int) < (2 : Int) ^ (fS (Dyad.addInt u (-1))).exp := Dyad.two_pow_int_pos _
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hPS hp ⊢
          omega
      exact hLift1 (fLift fS) (fLift fX) (hLift1 fS fX fX_fS fX_congr hSPos)
              (fLift_congr fX_congr) hLSPos z
    have h1 := fX_congr (fLift_congr (fRaise0_congr k)
                 (Dyad.eqv_trans (fLift_congr (fLift_congr fX_congr) hMid) (hLiftXS _)))
    exact Dyad.eqv_trans h1 (fBridgeBF_fInvBridgeBF k y)
  have hInvCongr : ∀ {a b}, Dyad.eqv a b → Dyad.eqv (invConjBridge k a) (invConjBridge k b) := by
    intro a b h; unfold invConjBridge fBridgeBF fInvBridgeBF
    exact fX_congr (fLift_congr (fRaise0_congr k) (fLift_congr (fLift_congr fX_congr)
            (fLift_congr (fNegRaise0_congr k) (fS_congr h))))
  constructor
  · intro hle
    have hF := (theorem_conjBridge_eq_X_shift k x).1 hle
    exact Dyad.eqv_trans (hInvCongr (Dyad.eqv_symm hF)) (hInvCancel x)
  · intro hge
    let y := Dyad.addInt x (-1)
    have hyGe : Dyad.le (Dyad.ofNat (k + 2)) y := by
      simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one, y] at hge ⊢
      have h1 : ((k + 3 : Nat) : Int) * (2 : Int) ^ x.exp = ((k + 2 : Nat) : Int) * (2 : Int) ^ x.exp + (2 : Int) ^ x.exp := by
        have : ((k + 3 : Nat) : Int) = ((k + 2 : Nat) : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      omega
    have hF := Dyad.eqv_trans ((theorem_conjBridge_eq_X_shift k y).2 hyGe)
                 (Dyad.eqv_trans (Dyad.addInt_add x (-1) 1) (Dyad.addInt_zero x))
    exact Dyad.eqv_trans (hInvCongr (Dyad.eqv_symm hF)) (hInvCancel y)

/-- **ONLINE `WordDAG(F)` DYNAMIC PREFIX SUMS AT `O(1)` WIRE-DAG OPS PER UPDATE
    (`theorem_worddag_f_dynamic_prefix_sums_exact`)**:
    Given ANY sequence of signed unit updates `ups : List (Nat × Bool)` (`true = +1`, `false = -1`)
    and block spacing `B ≥ 2 * ups.length + 4`, sequentially applying `conjBridge (B * i)` (for `+1`)
    or `invConjBridge (B * i)` (for `-1`) evaluates at `q_j = B * j + (B / 2) + 2` to EXACT
    `q_j + ∑_{(i, sgn) ∈ ups, i ≤ j} (if sgn then +1 else -1)`! -/
def applyWordDAGUpdates (B : Nat) : List (Nat × Bool) → Dyad → Dyad
  | [], x => x
  | (i, sgn) :: rest, x =>
    let x' := if sgn then conjBridge (B * i) x else invConjBridge (B * i) x
    applyWordDAGUpdates B rest x'

def exactSignedPrefixSum (j : Nat) : List (Nat × Bool) → Int
  | [] => 0
  | (i, sgn) :: rest =>
    (if i ≤ j then (if sgn then (1 : Int) else -1) else 0) + exactSignedPrefixSum j rest

theorem theorem_worddag_f_dynamic_prefix_sums_exact (B j : Nat) :
    ∀ (ups : List (Nat × Bool)) (cur : Dyad) (acc : Int),
      2 * ups.length + 4 ≤ B →
      Dyad.eqv cur (Dyad.ofInt ((B * j + B / 2 + 2 : Nat) + acc)) →
      acc.natAbs + ups.length + 1 ≤ B / 2 →
      Dyad.eqv (applyWordDAGUpdates B ups cur)
               (Dyad.ofInt ((B * j + B / 2 + 2 : Nat) + (acc + exactSignedPrefixSum j ups))) := by
  intro ups; induction ups with
  | nil =>
    intro cur acc _ hEq _
    unfold applyWordDAGUpdates exactSignedPrefixSum
    rw [Int.add_zero]; exact hEq
  | cons u rest ih =>
    rcases u with ⟨i, sgn⟩
    intro cur acc hB hEq hRad
    unfold applyWordDAGUpdates exactSignedPrefixSum
    rw [List.length_cons] at hB hRad
    have hPos : ∀ (a b : Int), a ≤ b → Dyad.le (Dyad.ofInt a) (Dyad.ofInt b) := by
      intro a b h; unfold Dyad.le Dyad.ofInt; simp [h]
    have hStepEq : Dyad.eqv (if sgn then conjBridge (B * i) cur else invConjBridge (B * i) cur)
        (Dyad.ofInt ((B * j + B / 2 + 2 : Nat) + (acc + if i ≤ j then (if sgn then (1 : Int) else -1) else 0))) := by
      by_cases hij : i ≤ j
      · have hGe3 : Dyad.le (Dyad.ofNat (B * i + 3)) cur := by
          rw [Dyad.le_congr (Dyad.eqv_refl _) hEq]
          have hBi : B * i ≤ B * j := Nat.mul_le_mul_left B hij
          have hInt : ((B * i + 3 : Nat) : Int) ≤ ((B * j + B / 2 + 2 : Nat) : Int) + acc := by omega
          exact hPos _ _ hInt
        have hGe2 : Dyad.le (Dyad.ofNat (B * i + 2)) cur := by
          rw [Dyad.le_congr (Dyad.eqv_refl _) hEq]
          have hBi : B * i ≤ B * j := Nat.mul_le_mul_left B hij
          have hInt : ((B * i + 2 : Nat) : Int) ≤ ((B * j + B / 2 + 2 : Nat) : Int) + acc := by omega
          exact hPos _ _ hInt
        cases sgn with
        | true =>
          simp only [ite_true, hij]
          have h1 := (theorem_conjBridge_eq_X_shift (B * i) cur).2 hGe2
          have h2 := Dyad.eqv_trans h1 (Dyad.addInt_congr 1 hEq)
          simp only [Dyad.eqv, Dyad.addInt, Dyad.ofInt, Int.pow_zero, Int.mul_one] at h2 ⊢
          have hSum : ((B * j + B / 2 + 2 : Nat) : Int) + acc + 1 = ((B * j + B / 2 + 2 : Nat) : Int) + (acc + 1) := by omega
          rw [← hSum]; exact h2
        | false =>
          simp only [Bool.false_eq_true, ite_false, hij, ite_true]
          have h1 := (theorem_invConjBridge_eq_X_shift_inv (B * i) cur).2 hGe3
          have h2 := Dyad.eqv_trans h1 (Dyad.addInt_congr (-1) hEq)
          simp only [Dyad.eqv, Dyad.addInt, Dyad.ofInt, Int.pow_zero, Int.mul_one] at h2 ⊢
          have hSum : ((B * j + B / 2 + 2 : Nat) : Int) + acc + (-1) = ((B * j + B / 2 + 2 : Nat) : Int) + (acc + (-1)) := by omega
          rw [← hSum]; exact h2
      · have hLe1 : Dyad.le cur (Dyad.ofNat (B * i + 1)) := by
          rw [Dyad.le_congr hEq (Dyad.eqv_refl _)]
          have hji : j + 1 ≤ i := by omega
          have hBi : B * (j + 1) ≤ B * i := Nat.mul_le_mul_left B hji
          rw [Nat.mul_add, Nat.mul_one] at hBi
          have hInt : ((B * j + B / 2 + 2 : Nat) : Int) + acc ≤ ((B * i + 1 : Nat) : Int) := by omega
          exact hPos _ _ hInt
        cases sgn with
        | true =>
          simp only [ite_true, hij, ite_false, Int.add_zero]
          exact Dyad.eqv_trans ((theorem_conjBridge_eq_X_shift (B * i) cur).1 hLe1) hEq
        | false =>
          simp only [Bool.false_eq_true, ite_false, hij, Int.add_zero]
          exact Dyad.eqv_trans ((theorem_invConjBridge_eq_X_shift_inv (B * i) cur).1 hLe1) hEq
    let dlt : Int := if i ≤ j then (if sgn then 1 else -1) else 0
    have hDltAbs : (acc + dlt).natAbs ≤ acc.natAbs + 1 := by
      dsimp only [dlt]; by_cases hij : i ≤ j <;> cases sgn <;> simp [hij] <;> omega
    have hNext := ih _ (acc + dlt) (by omega) hStepEq (by omega)
    have hAssoc : acc + dlt + exactSignedPrefixSum j rest = acc + (dlt + exactSignedPrefixSum j rest) := by omega
    rw [hAssoc] at hNext
    exact hNext

-- -----------------------------------------------------------------------------
-- Closed-UTLC Negative Barriers: `FixesGeOne` Closure, `K`-Cancellation,
-- Degree-3 Moore Locality Bound (Trees, DAGs, & `λ_pos`), & PD Absorption!
-- -----------------------------------------------------------------------------

/-- A wire homeomorphism satisfies `FixesGeOne` iff `f x ≈ x` for all `x ≥ 1`. -/
def FixesGeOne (f : Dyad → Dyad) : Prop :=
  ∀ x : Dyad, Dyad.le (Dyad.ofNat 1) x → Dyad.eqv (f x) x

/-- **CLOSED-UTLC WALL #1 (`theorem_fixesGeOne_closed_under_la_conj`)**:
    `FixesGeOne` is STRICTLY CLOSED under `LA` `bridge(raise0 k, false)` conjugation for ALL `k`! -/
theorem theorem_fixesGeOne_closed_under_la_conj (k : Nat) (f : Dyad → Dyad)
    (hFge : FixesGeOne f) :
    FixesGeOne (fun x => fBridgeBF (fRaise0 k) (f (fInvBridgeBF (fNegRaise0 k) x))) := by
  intro x hxGe1
  have hInvGe1 : Dyad.le (Dyad.ofNat 1) (fInvBridgeBF (fNegRaise0 k) x) := by
    unfold fInvBridgeBF fLift
    have hSx := fS_of_ge1 hxGe1
    have hSxGt1 : Dyad.leBool (fS x) (Dyad.ofNat 1) = false := by
      cases hc : Dyad.leBool (fS x) (Dyad.ofNat 1) with
      | false => rfl
      | true =>
        have hle := (Dyad.leBool_true_iff _ _).mp hc
        rw [Dyad.le_congr hSx (Dyad.eqv_refl _)] at hle
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hxGe1
        have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
        omega
    simp only [hSxGt1, Bool.false_eq_true, ite_false]
    have hPos : ∀ j (z : Dyad), Dyad.le (Dyad.ofNat 0) z → Dyad.le (Dyad.ofNat 0) (fNegRaise0 j z) := by
      intro j; induction j with
      | zero => intro z hz; exact hz
      | succ m ihm =>
        intro z hz; unfold fNegRaise0 fX; have hm := ihm z hz
        by_cases h2 : Dyad.leBool (fNegRaise0 m z) (Dyad.ofNat 2) = true
        · rw [if_pos h2]; simp only [Dyad.le, Dyad.div2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hm ⊢; omega
        · rw [if_neg h2]
          have hgt2 : ¬ Dyad.le (fNegRaise0 m z) (Dyad.ofNat 2) := fun hc => h2 ((Dyad.leBool_true_iff _ _).mpr hc)
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt2 ⊢
          have hp : (0 : Int) < (2 : Int) ^ (fNegRaise0 m z).exp := Dyad.two_pow_int_pos _
          omega
    have hSubGe0 : Dyad.le (Dyad.ofNat 0) (Dyad.addInt (fS x) (-1)) := by
      rw [Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.addInt_congr (-1) hSx) (Dyad.addInt_one_neg x))]
      simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hxGe1 ⊢
      have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
      omega
    have hN0 := hPos k _ hSubGe0
    simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hN0 ⊢; omega
  have hFix := hFge _ hInvGe1
  exact Dyad.eqv_trans (fX_congr (fLift_congr (fRaise0_congr k) hFix)) (fBridgeBF_fInvBridgeBF k x)

/-- **CLOSED-UTLC WALL #2 (`theorem_k_combinator_la_cancels_on_ge1`)**:
    Even `K = λx y. x` (whose internal wire carries `S = raise0 1` with `ab_hi = +1 ≠ 0`!)
    obeys EXACT cancellation `((-v) ; S ; lift(v) ; X)(x) ≈ x` on ALL `x ≥ 1` and ALL `k : Nat`! -/
def kCombinatorWire (k : Nat) (x : Dyad) : Dyad :=
  fX (fLift (fBridgeBF (fRaise0 k)) (fS (fInvBridgeBF (fNegRaise0 k) x)))

theorem theorem_k_combinator_la_cancels_on_ge1 (k : Nat) :
    FixesGeOne (kCombinatorWire k) := by
  intro x hxGe1
  unfold kCombinatorWire
  have hInvGe1 : Dyad.le (Dyad.ofNat 1) (fInvBridgeBF (fNegRaise0 k) x) := by
    unfold fInvBridgeBF fLift
    have hSx := fS_of_ge1 hxGe1
    have hSxGt1 : Dyad.leBool (fS x) (Dyad.ofNat 1) = false := by
      cases hc : Dyad.leBool (fS x) (Dyad.ofNat 1) with
      | false => rfl
      | true =>
        have hle := (Dyad.leBool_true_iff _ _).mp hc
        rw [Dyad.le_congr hSx (Dyad.eqv_refl _)] at hle
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hxGe1
        have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
        omega
    simp only [hSxGt1, Bool.false_eq_true, ite_false]
    have hPos : ∀ j (z : Dyad), Dyad.le (Dyad.ofNat 0) z → Dyad.le (Dyad.ofNat 0) (fNegRaise0 j z) := by
      intro j; induction j with
      | zero => intro z hz; exact hz
      | succ m ihm =>
        intro z hz; unfold fNegRaise0 fX; have hm := ihm z hz
        by_cases h2 : Dyad.leBool (fNegRaise0 m z) (Dyad.ofNat 2) = true
        · rw [if_pos h2]; simp only [Dyad.le, Dyad.div2, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hm ⊢; omega
        · rw [if_neg h2]
          have hgt2 : ¬ Dyad.le (fNegRaise0 m z) (Dyad.ofNat 2) := fun hc => h2 ((Dyad.leBool_true_iff _ _).mpr hc)
          simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hgt2 ⊢
          have hp : (0 : Int) < (2 : Int) ^ (fNegRaise0 m z).exp := Dyad.two_pow_int_pos _
          omega
    have hSubGe0 : Dyad.le (Dyad.ofNat 0) (Dyad.addInt (fS x) (-1)) := by
      rw [Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.addInt_congr (-1) hSx) (Dyad.addInt_one_neg x))]
      simp only [Dyad.le, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hxGe1 ⊢
      have hp : (0 : Int) < (2 : Int) ^ x.exp := Dyad.two_pow_int_pos x.exp
      omega
    have hN0 := hPos k _ hSubGe0
    simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hN0 ⊢; omega
  let u := fInvBridgeBF (fNegRaise0 k) x
  have hSu : Dyad.eqv (fS u) (Dyad.addInt u 1) := fS_of_ge1 hInvGe1
  have hBrCongr : ∀ {a b}, Dyad.eqv a b → Dyad.eqv (fBridgeBF (fRaise0 k) a) (fBridgeBF (fRaise0 k) b) := by
    intro a b h; unfold fBridgeBF; exact fX_congr (fLift_congr (fRaise0_congr k) h)
  have hLift1 : Dyad.eqv (fLift (fBridgeBF (fRaise0 k)) (fS u)) (Dyad.addInt x 1) := by
    have h1 := fLift_congr hBrCongr hSu
    have hGt1 : Dyad.leBool (Dyad.addInt u 1) (Dyad.ofNat 1) = false := by
      cases hc : Dyad.leBool (Dyad.addInt u 1) (Dyad.ofNat 1) with
      | false => rfl
      | true =>
        have hle := (Dyad.leBool_true_iff _ _).mp hc
        simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hle hInvGe1
        have hp : (0 : Int) < (2 : Int) ^ u.exp := Dyad.two_pow_int_pos u.exp
        dsimp only [u] at hle hp
        omega
    have h2 : Dyad.eqv (fLift (fBridgeBF (fRaise0 k)) (Dyad.addInt u 1)) (Dyad.addInt x 1) := by
      unfold fLift; simp only [hGt1, Bool.false_eq_true, ite_false]
      have hSub := Dyad.addInt_one_neg u
      have hV := Dyad.eqv_trans (hBrCongr hSub) (fBridgeBF_fInvBridgeBF k x)
      exact Dyad.addInt_congr 1 hV
    exact Dyad.eqv_trans h1 h2
  have hGe2 : Dyad.le (Dyad.ofNat 2) (Dyad.addInt x 1) := by
    simp only [Dyad.le, Dyad.addInt, Dyad.ofNat, Int.pow_zero, Int.mul_one] at hxGe1 ⊢; omega
  exact Dyad.eqv_trans (fX_congr hLift1)
          (Dyad.eqv_trans (fX_of_ge2 hGe2) (Dyad.addInt_one_neg x))

/-- **CLOSED-UTLC WALL #3 — BOUNDED-DEGREE MOORE LOCALITY BALL BOUND (`theorem_degree3_moore_ball_bound`)**:
    In ANY out-degree-`≤ 2` graph (trees, DAGs, expanders, AND polarized `λ_pos` positive-sharing
    `s8s10` interaction nets where every node has `≤ 2` auxiliary ports!), the number of distinct
    vertices reachable within `≤ d` hops from `r` root interface ports is `≤ r * (2 ^ (d + 1) - 1)`! -/
def binBallNodes (adj : Nat → Nat × Nat) (roots : List Nat) : Nat → List Nat
  | 0 => roots
  | d + 1 =>
    let prev := binBallNodes adj roots d
    roots ++ prev.flatMap (fun v => let (l, r) := adj v; [l, r])

theorem list_flatMap_pair_len (adj : Nat → Nat × Nat) (xs : List Nat) :
    (xs.flatMap (fun v => let (l, r) := adj v; [l, r])).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    rw [ih]; omega

theorem theorem_degree3_moore_ball_bound (adj : Nat → Nat × Nat) (roots : List Nat) :
    ∀ d : Nat, (binBallNodes adj roots d).length = roots.length * (2 ^ (d + 1) - 1) := by
  intro d; induction d with
  | zero => simp [binBallNodes]
  | succ k ih =>
    unfold binBallNodes
    rw [List.length_append, list_flatMap_pair_len, ih]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hEq : roots.length + 2 * (roots.length * (2 ^ (k + 1) - 1)) =
               roots.length * (2 ^ (k + 2) - 1) := by
      have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp2]
      have h1 : 2 * (roots.length * (2 ^ (k + 1) - 1)) = roots.length * (2 * (2 ^ (k + 1) - 1)) := by
        rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ (k + 1) - 1) 2]
      rw [h1]
      have h2 : roots.length + roots.length * (2 * (2 ^ (k + 1) - 1)) =
                roots.length * (1 + 2 * (2 ^ (k + 1) - 1)) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h2]; congr 1; omega
    exact hEq

/-- Constructive position finder in `List Nat` (zero-choice, used for Moore ball injections). -/
private def listPosOf (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y == x then 0 else 1 + listPosOf x ys

private theorem listPosOf_spec : ∀ (xs : List Nat) (x : Nat),
    x ∈ xs → listPosOf x xs < xs.length ∧ xs.getD (listPosOf x xs) 0 = x
  | [], _, h => by cases h
  | y :: ys, x, hx => by
    unfold listPosOf
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [hne, Bool.false_eq_true, ite_false]
      cases hx with
      | head => exact False.elim (hyx rfl)
      | tail _ hm =>
        rcases listPosOf_spec ys x hm with ⟨hlt, heq⟩
        exact ⟨by rw [List.length_cons, Nat.add_comm 1]; exact Nat.succ_lt_succ hlt,
               by rw [Nat.add_comm 1]; exact heq⟩

/-- Corollary: If `n` distinct vertices are all reachable within `≤ d` hops from a single root
    port in ANY degree-`≤ 3` `s8s10` net (tree, DAG, OR `λ_pos` fan-out crossbar!), then
    `n ≤ 2 ^ (d + 1) - 1`, forcing `natLog2 n ≤ d` (`Ω(log n)` steps per worst-case access)! -/
theorem theorem_degree3_worst_case_depth_ge_log2 (adj : Nat → Nat × Nat) (root n d : Nat)
    (hCover : ∀ i, i < n → ∃ v ∈ binBallNodes adj [root] d, v = i) :
    n ≤ 2 ^ (d + 1) - 1 ∧ natLog2 n ≤ d := by
  have hLen := theorem_degree3_moore_ball_bound adj [root] d
  simp only [List.length_singleton, Nat.one_mul] at hLen
  let xs := binBallNodes adj [root] d
  have hCnt : countLt n (fun _ => true) ≤ xs.length := by
    refine inj_count_le_range xs.length n (fun _ => true) (fun i => listPosOf i xs) ?_ ?_
    · intro i hi _
      rcases hCover i hi with ⟨v, hv, rfl⟩
      exact (listPosOf_spec xs v hv).1
    · intro i j hi hj _ _ heq
      rcases hCover i hi with ⟨vi, hvi, rfl⟩
      rcases hCover j hj with ⟨vj, hvj, rfl⟩
      dsimp only at heq
      have hiG := (listPosOf_spec xs vi hvi).2
      have hjG := (listPosOf_spec xs vj hvj).2
      rw [heq] at hiG
      rw [← hiG, hjG]
  have hN : countLt n (fun _ => true) = n := by
    unfold countLt; simp only [ite_true]; rw [finSum_const, Nat.mul_one]
  rw [hN, hLen] at hCnt
  refine ⟨hCnt, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le d
  · have hLt : n < 2 ^ (d + 1) := by have hp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow; omega
    have hPow := (pow2_natLog2_bounds (by omega : 1 ≤ n)).1
    have hPowLt : 2 ^ natLog2 n < 2 ^ (d + 1) := Nat.lt_of_le_of_lt hPow hLt
    by_cases hle : natLog2 n ≤ d
    · exact hle
    · have hge : d + 1 ≤ natLog2 n := by omega
      have hBad := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      omega

/-- **TREE-ADDRESSING BARRIER ABSORPTION THEOREM (`theorem_tree_addressing_barrier_absorbs_pd`)**:
    Whenever a closed-UTLC `s8s10` `BF`-mode encoding pays `≥ c_tax * m * natLog2 n` native `BF`
    steps for `m` dynamic operations (`c_tax ≥ 1`, as forced by `theorem_degree3_worst_case_depth_ge_log2`),
    ANY Pătrașcu–Demaine lower bound `L ≤ C_pd * m * natLog2 n` is collapsed into **`O(u)` LINEAR in `u`**
    (`IsLinearUpper L u ∧ ¬ IsSuperLinear L u`)! -/
theorem theorem_tree_addressing_barrier_absorbs_pd
    (u L nOps mOps : Nat → Nat) (c_tax C_pd : Nat) (hc : 1 ≤ c_tax)
    (hTax : ∀ k, c_tax * (mOps k * natLog2 (nOps k)) ≤ u k)
    (hPD  : ∀ k, L k ≤ C_pd * (mOps k * natLog2 (nOps k))) :
    IsLinearUpper L u ∧ ¬ IsSuperLinear L u := by
  have hLin : IsLinearUpper L u := by
    refine ⟨C_pd, 0, ?_⟩
    intro k _
    have h1 : mOps k * natLog2 (nOps k) ≤ u k := by
      have hMul : 1 * (mOps k * natLog2 (nOps k)) ≤ c_tax * (mOps k * natLog2 (nOps k)) :=
        Nat.mul_le_mul_right _ hc
      rw [Nat.one_mul] at hMul
      exact Nat.le_trans hMul (hTax k)
    exact Nat.le_trans (hPD k) (Nat.mul_le_mul_left C_pd h1)
  exact ⟨hLin, fun hSup => theorem_superlinear_not_linear_upper L u hSup hLin⟩


-- =============================================================================
-- SECTION 4: Unconditional Super-Linear `Ω(u log u)` & `Ω(u^2 / log u)` Lower
--            Bounds in Restricted `W1` Streaming Models + Concrete `W1` `O(u)` Bytecode
-- =============================================================================

-- -----------------------------------------------------------------------------
-- 4A. Model A — History-Oblivious Bounded-Pointer `W1` Machine (`HistOblivPointerW1`)
--     Unconditional `Ω(u log u)` Super-Linear Lower Bound!
-- -----------------------------------------------------------------------------

/-- Concrete operational binary-pointer ISA (`PtrInstr`) operating over a degree-`≤ 2` heap. -/
inductive PtrInstr where
  | MOVE_L
  | MOVE_R
  | RESET_ROOT
  | HALT_CUR
  deriving DecidableEq, Repr

abbrev PtrProg := List PtrInstr

structure PtrState where
  pc     : Nat
  cur    : Nat
  halted : Option Nat := none
  deriving DecidableEq, Repr

def ptrStep (adj : Nat → Nat × Nat) (root : Nat) (p : PtrProg) (s : PtrState) : Option PtrState :=
  match s.halted with
  | some _ => none
  | none =>
    match p[s.pc]? with
    | none => none
    | some ins =>
      match ins with
      | .MOVE_L     => some { s with pc := s.pc + 1, cur := (adj s.cur).1 }
      | .MOVE_R     => some { s with pc := s.pc + 1, cur := (adj s.cur).2 }
      | .RESET_ROOT => some { s with pc := s.pc + 1, cur := root }
      | .HALT_CUR   => some { s with halted := some s.cur }

def runPtr (adj : Nat → Nat × Nat) (root : Nat) (p : PtrProg) (s : PtrState) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match ptrStep adj root p s with
    | none => none
    | some s' =>
      match s'.halted with
      | some out => some out
      | none => runPtr adj root p s' fuel

theorem theorem_ptr_zero_step_decides_nothing (adj : Nat → Nat × Nat) (root : Nat) (p : PtrProg) (s : PtrState) :
    runPtr adj root p s 0 = none := rfl

private theorem binBallNodes_mono (adj : Nat → Nat × Nat) (root : Nat) :
    ∀ d v, v ∈ binBallNodes adj [root] d → v ∈ binBallNodes adj [root] (d + 1) := by
  intro d; induction d with
  | zero =>
    intro v hv; unfold binBallNodes at hv ⊢
    exact List.mem_append_left _ hv
  | succ k ih =>
    intro v hv; unfold binBallNodes at hv ⊢
    rw [List.mem_append] at hv ⊢
    cases hv with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      right
      rw [List.mem_flatMap] at h2 ⊢
      rcases h2 with ⟨u, hu, hvu⟩
      exact ⟨u, ih u hu, hvu⟩

private theorem ptr_reach_in_ball (adj : Nat → Nat × Nat) (root : Nat) (p : PtrProg) :
    ∀ (steps : Nat) (s : PtrState) (out : Nat),
      s.cur ∈ binBallNodes adj [root] 0 →
      runPtr adj root p s (steps + 1) = some out →
      out ∈ binBallNodes adj [root] steps := by
  -- Strengthen by starting at arbitrary radius `r`: in `steps` more moves, output is in `binBall (r + steps)`!
  have hGen : ∀ (steps r : Nat) (s : PtrState) (out : Nat),
      s.cur ∈ binBallNodes adj [root] r →
      runPtr adj root p s (steps + 1) = some out →
      out ∈ binBallNodes adj [root] (r + steps) := by
    intro steps; induction steps with
    | zero =>
      intro r s out hCur hRun
      unfold runPtr ptrStep at hRun
      cases hh : s.halted with
      | some _ => rw [hh] at hRun; cases hRun
      | none =>
        rw [hh] at hRun
        cases hf : p[s.pc]? with
        | none => rw [hf] at hRun; cases hRun
        | some ins =>
          rw [hf] at hRun
          cases ins with
          | HALT_CUR =>
            dsimp only at hRun; injection hRun with heq; subst heq; rw [Nat.add_zero]; exact hCur
          | MOVE_L | MOVE_R | RESET_ROOT =>
            dsimp only at hRun; unfold runPtr at hRun; cases hRun
    | succ k ih =>
      intro r s out hCur hRun
      unfold runPtr at hRun
      cases hst : ptrStep adj root p s with
      | none => rw [hst] at hRun; cases hRun
      | some s' =>
        rw [hst] at hRun
        unfold ptrStep at hst
        cases hh : s.halted with
        | some _ => rw [hh] at hst; cases hst
        | none =>
          rw [hh] at hst
          cases hf : p[s.pc]? with
          | none => rw [hf] at hst; cases hst
          | some ins =>
            rw [hf] at hst
            cases ins with
            | HALT_CUR =>
              dsimp only at hst; injection hst with hs'; subst hs'
              dsimp only at hRun; injection hRun with heq; rw [← heq]
              have hLift : ∀ t, s.cur ∈ binBallNodes adj [root] (r + t) := by
                intro t; induction t with
                | zero => rw [Nat.add_zero]; exact hCur
                | succ j ihj => rw [Nat.add_succ]; exact binBallNodes_mono adj root (r + j) s.cur ihj
              exact hLift (k + 1)
            | MOVE_L =>
              dsimp only at hst; injection hst with hs'; subst hs'; dsimp only at hRun
              have hNext : (adj s.cur).1 ∈ binBallNodes adj [root] (r + 1) := by
                unfold binBallNodes; rw [List.mem_append]; right
                rw [List.mem_flatMap]; exact ⟨s.cur, hCur, List.mem_cons_self⟩
              have hR := ih (r + 1) _ out hNext hRun
              rw [show r + (k + 1) = r + 1 + k by omega]; exact hR
            | MOVE_R =>
              dsimp only at hst; injection hst with hs'; subst hs'; dsimp only at hRun
              have hNext : (adj s.cur).2 ∈ binBallNodes adj [root] (r + 1) := by
                unfold binBallNodes; rw [List.mem_append]; right
                rw [List.mem_flatMap]; exact ⟨s.cur, hCur, List.mem_cons_of_mem _ List.mem_cons_self⟩
              have hR := ih (r + 1) _ out hNext hRun
              rw [show r + (k + 1) = r + 1 + k by omega]; exact hR
            | RESET_ROOT =>
              dsimp only at hst; injection hst with hs'; subst hs'; dsimp only at hRun
              have hRootIn : root ∈ binBallNodes adj [root] (r + 1) := by
                unfold binBallNodes; exact List.mem_append_left _ List.mem_cons_self
              have hR := ih (r + 1) _ out hRootIn hRun
              rw [show r + (k + 1) = r + 1 + k by omega]; exact hR
  intro steps s out hCur hRun
  have h := hGen steps 0 s out hCur hRun
  rw [Nat.zero_add] at h; exact h

/-- **UNCONDITIONAL `Ω(u log u)` LOWER BOUND FOR HISTORY-OBLIVIOUS BOUNDED-POINTER `W1`
    (`theorem_pointer_w1_unconditional_omega_u_log_u`)**:
    On ANY binary pointer graph (`adj`, `root`) storing `n = 2 ^ d` (`d ≥ 2`) distinct records `0..n-1`,
    ANY history-oblivious family of pointer programs `prog : Nat → PtrProg` retrieving each record `i < n`
    from `root` in `t i` concrete `ptrStep`s MUST incur total pointer steps:
    `∑_{i < n} t i ≥ (n / 2) * (d - 1) = (n * (natLog2 n - 1)) / 2 = Ω(u log u)`! -/
theorem theorem_pointer_w1_unconditional_omega_u_log_u
    (adj : Nat → Nat × Nat) (root d : Nat) (hd : 2 ≤ d)
    (prog : Nat → PtrProg) (t : Nat → Nat)
    (hHit : ∀ i, i < 2 ^ d → runPtr adj root (prog i) { pc := 0, cur := root, halted := none } (t i) = some i) :
    2 ^ (d - 1) * (d - 1) ≤ finSum (2 ^ d) t := by
  let n := 2 ^ d
  let thresh := d - 1
  let isShort : Nat → Bool := fun i => decide (t i < thresh)
  -- Every `i < n` with `t i < d - 1` lands in `binBallNodes adj [root] (d - 2)` of size `2^(d-1) - 1`!
  let ball := binBallNodes adj [root] (d - 2)
  have hShortInBall : ∀ i, i < n → isShort i = true → i ∈ ball := by
    intro i hi hS
    have hlt : t i < d - 1 := of_decide_eq_true hS
    have hHitI := hHit i hi
    cases hti : t i with
    | zero => rw [hti, theorem_ptr_zero_step_decides_nothing] at hHitI; cases hHitI
    | succ k =>
      rw [hti] at hHitI hlt
      have hInK := ptr_reach_in_ball adj root (prog i) k { pc := 0, cur := root, halted := none } i
                     List.mem_cons_self hHitI
      have hLift : ∀ r1 r2, r1 ≤ r2 → i ∈ binBallNodes adj [root] r1 → i ∈ binBallNodes adj [root] r2 := by
        intro r1 r2 hle hm; induction hle with
        | refl => exact hm
        | step _ ihr => exact binBallNodes_mono adj root _ i ihr
      exact hLift k (d - 2) (by omega) hInK
  have hShortCnt : countLt n isShort ≤ ball.length := by
    refine inj_count_le_range ball.length n isShort (fun i => listPosOf i ball) ?_ ?_
    · intro i hi hS; exact (listPosOf_spec ball i (hShortInBall i hi hS)).1
    · intro i j hi hj hSi hSj hEq
      dsimp only at hEq
      have h1 := (listPosOf_spec ball i (hShortInBall i hi hSi)).2
      have h2 := (listPosOf_spec ball j (hShortInBall j hj hSj)).2
      rw [hEq] at h1; rw [← h1, h2]
  have hBallLen : ball.length = 2 ^ (d - 1) - 1 := by
    dsimp only [ball]
    have h1 := theorem_degree3_moore_ball_bound adj [root] (d - 2)
    simp only [List.length_singleton, Nat.one_mul] at h1
    rw [show d - 2 + 1 = d - 1 by omega] at h1; exact h1
  have hLongGe : 2 ^ (d - 1) ≤ countLt n (fun i => !isShort i) := by
    have hSum1 : countLt n isShort + countLt n (fun i => !isShort i) = n := by
      unfold countLt; rw [← finSum_add]
      have h1 : ∀ k, finSum k (fun i => (if isShort i then 1 else 0) + (if !isShort i then 1 else 0)) = k := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm => simp only [finSum]; rw [ihm]; cases isShort m <;> rfl
      exact h1 n
    have hPow2 : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
      have hdEq : d = (d - 1) + 1 := by omega
      calc 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) hdEq
        _ = 2 ^ (d - 1) * 2 := Nat.pow_succ _ _
        _ = 2 ^ (d - 1) + 2 ^ (d - 1) := by omega
    have hp : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    rw [hBallLen] at hShortCnt
    dsimp only [n] at hSum1 hShortCnt ⊢
    omega
  have hStep : countLt n (fun i => !isShort i) * thresh ≤ finSum n t := by
    unfold countLt; rw [Nat.mul_comm, ← finSum_mul_left]
    refine finSum_mono n _ _ ?_
    intro i _; dsimp only [isShort]
    by_cases hlt : t i < thresh
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, ite_true, Nat.mul_one]
      dsimp only [thresh] at hlt ⊢; omega
  exact Nat.le_trans (Nat.mul_le_mul_right thresh hLongGe) hStep

-- -----------------------------------------------------------------------------
-- 4B. Model B — Concrete One-Tape `W1` Streaming Machine (`OneTapeW1`)
--     Choice-Free Crossing-Sequence Splice Theorem & Unconditional `Ω(u^2 / log u)` LB!
-- -----------------------------------------------------------------------------

/-- Concrete small-step deterministic One-Tape `W1` machine (`OneTapeMachine Q W`):
    - Control state `st < Q`, `w`-bit register `reg < W`, single tape head `head : Nat` moving `±1`!
    - Transition `trans st reg cellVal = (st', reg', writeVal, dir, haltOpt)` where `dir ∈ {-1, 0, +1}`! -/
inductive TapeDir where
  | left | stay | right
  deriving DecidableEq, Repr

structure OneTapeMachine (Q W : Nat) where
  trans     : Nat → Nat → Nat → Nat × Nat × Nat × TapeDir × Option Nat
  hSt       : ∀ s r v, (trans s r v).1 < Q
  hReg      : ∀ s r v, (trans s r v).2.1 < W
  hHaltStay : ∀ s r v o, (trans s r v).2.2.2.2 = some o → (trans s r v).2.2.2.1 = .stay

structure OTState where
  st     : Nat
  reg    : Nat
  head   : Nat
  tape   : Nat → Nat
  halted : Option Nat := none

def moveHead (h : Nat) : TapeDir → Nat
  | .left  => h - 1
  | .stay  => h
  | .right => h + 1

def otStep {Q W : Nat} (M : OneTapeMachine Q W) (s : OTState) : Option OTState :=
  match s.halted with
  | some _ => none
  | none =>
    let (st', reg', wv, dir, hOpt) := M.trans s.st s.reg (s.tape s.head)
    some { st := st', reg := reg', head := moveHead s.head dir,
           tape := memUpd s.tape s.head wv, halted := hOpt }

def initOT (tape : Nat → Nat) : OTState :=
  { st := 0, reg := 0, head := 0, tape := tape, halted := none }

/-- Exact operational run of `OneTapeMachine` simultaneously recording the **crossing sequence**
    at tape boundary `c` (`c ≥ 1`): every time `head` crosses between `< c` and `≥ c`,
    append snapshot `(st * W + reg) < Q * W`! -/
def runOTWithCross {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) :
    Nat → OTState → Option Nat × List Nat
  | 0, s => (s.halted, [])
  | fuel + 1, s =>
    match s.halted with
    | some out => (some out, [])
    | none =>
      let (st', reg', wv, dir, hOpt) := M.trans s.st s.reg (s.tape s.head)
      let h' := moveHead s.head dir
      let crossed := (s.head < c && c ≤ h') || (c ≤ s.head && h' < c)
      let s' : OTState := { st := st', reg := reg', head := h',
                            tape := memUpd s.tape s.head wv, halted := hOpt }
      let (out, cs) := runOTWithCross M c fuel s'
      (out, if crossed then (st' * W + reg') :: cs else cs)

def runOT {Q W : Nat} (M : OneTapeMachine Q W) (fuel : Nat) (s : OTState) : Option Nat :=
  (runOTWithCross M 1 fuel s).1

theorem runOTWithCross_out_indep_c {Q W : Nat} (M : OneTapeMachine Q W) (c1 c2 : Nat) :
    ∀ (fuel : Nat) (s : OTState),
      (runOTWithCross M c1 fuel s).1 = (runOTWithCross M c2 fuel s).1 := by
  intro fuel; induction fuel with
  | zero => intro s; rfl
  | succ k ih =>
    intro s; unfold runOTWithCross
    cases s.halted with
    | some out => rfl
    | none => exact ih _

/-- A single `OneTapeMachine` step can cross AT MOST ONE tape boundary `c ∈ [n, 2n)`! -/
theorem one_step_crosses_at_most_one_boundary (n h : Nat) (dir : TapeDir) :
    finSum n (fun off =>
      let c := n + off
      let h' := moveHead h dir
      if (h < c && c ≤ h') || (c ≤ h && h' < c) then 1 else 0) ≤ 1 := by
  cases dir with
  | stay =>
    dsimp only [moveHead]
    have h0 : ∀ k, finSum k (fun off =>
        if (h < n + off && n + off ≤ h) || (n + off ≤ h && h < n + off) then 1 else 0) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ m ihm =>
        simp only [finSum]; rw [ihm]
        have hf : ((h < n + m && n + m ≤ h) || (n + m ≤ h && h < n + m)) = false := by
          by_cases hlt : h < n + m
          · have h2 : ¬ (n + m ≤ h) := by omega
            simp [hlt, h2]
          · simp [hlt]
        simp [hf]
    rw [h0 n]; exact Nat.zero_le 1
  | right =>
    dsimp only [moveHead]
    have hOnly : ∀ k, finSum k (fun off =>
        if (h < n + off && n + off ≤ h + 1) || (n + off ≤ h && h + 1 < n + off) then 1 else 0) ≤
        if n ≤ h + 1 ∧ h + 1 < n + k then 1 else 0 := by
      intro k; induction k with
      | zero => simp [finSum]
      | succ m ihm =>
        simp only [finSum]
        by_cases hm : n + m = h + 1
        · have hc : ((h < n + m && n + m ≤ h + 1) || (n + m ≤ h && h + 1 < n + m)) = true := by
            have h1 : h < n + m := by omega
            have h2 : n + m ≤ h + 1 := by omega
            simp [h1, h2]
          have hPrev : ¬ (n ≤ h + 1 ∧ h + 1 < n + m) := fun ⟨_, hlt⟩ => by omega
          rw [if_neg hPrev] at ihm
          have hNow : n ≤ h + 1 ∧ h + 1 < n + (m + 1) := ⟨by omega, by omega⟩
          rw [if_pos hc, if_pos hNow]; omega
        · have hc : ((h < n + m && n + m ≤ h + 1) || (n + m ≤ h && h + 1 < n + m)) = false := by
            by_cases hlt : h < n + m
            · have h2 : ¬ (n + m ≤ h + 1) := by omega
              have h3 : ¬ (n + m ≤ h) := by omega
              simp [hlt, h2, h3]
            · have h2 : ¬ (h + 1 < n + m) := by omega
              simp [hlt, h2]
          rw [if_neg (by rw [hc]; decide), Nat.add_zero]
          by_cases hPrev : n ≤ h + 1 ∧ h + 1 < n + m
          · have hNow : n ≤ h + 1 ∧ h + 1 < n + (m + 1) := ⟨hPrev.1, by omega⟩
            rw [if_pos hPrev] at ihm; rw [if_pos hNow]; exact ihm
          · have hNow : ¬ (n ≤ h + 1 ∧ h + 1 < n + (m + 1)) := fun ⟨ha, hb⟩ =>
              let hlt : h + 1 < n + m := by clear hPrev; omega
              hPrev ⟨ha, hlt⟩
            rw [if_neg hPrev] at ihm; rw [if_neg hNow]; exact ihm
    have hN := hOnly n
    by_cases hc : n ≤ h + 1 ∧ h + 1 < n + n
    · rw [if_pos hc] at hN; exact hN
    · rw [if_neg hc] at hN; exact Nat.le_trans hN (Nat.zero_le 1)
  | left =>
    dsimp only [moveHead]
    have hOnly : ∀ k, finSum k (fun off =>
        if (h < n + off && n + off ≤ h - 1) || (n + off ≤ h && h - 1 < n + off) then 1 else 0) ≤
        if 1 ≤ h ∧ n ≤ h ∧ h < n + k then 1 else 0 := by
      intro k; induction k with
      | zero => simp [finSum]
      | succ m ihm =>
        simp only [finSum]
        by_cases hm : 1 ≤ h ∧ n + m = h
        · have hc : ((h < n + m && n + m ≤ h - 1) || (n + m ≤ h && h - 1 < n + m)) = true := by
            have h1 : n + m ≤ h := by omega
            have h2 : h - 1 < n + m := by omega
            simp [h1, h2]
          have hPrev : ¬ (1 ≤ h ∧ n ≤ h ∧ h < n + m) := fun ⟨_, _, hlt⟩ => by omega
          rw [if_neg hPrev] at ihm
          have hNow : 1 ≤ h ∧ n ≤ h ∧ h < n + (m + 1) := ⟨hm.1, by omega, by omega⟩
          rw [if_pos hc, if_pos hNow]; omega
        · have hc : ((h < n + m && n + m ≤ h - 1) || (n + m ≤ h && h - 1 < n + m)) = false := by
            by_cases hlt : h < n + m
            · have h2 : ¬ (n + m ≤ h - 1) := by omega
              have h3 : ¬ (n + m ≤ h) := by omega
              simp [hlt, h2, h3]
            · by_cases hle : n + m ≤ h
              · have h2 : ¬ (h - 1 < n + m) := fun hgt => hm ⟨by omega, by omega⟩
                simp [hlt, hle, h2]
              · simp [hlt, hle]
          rw [if_neg (by rw [hc]; decide), Nat.add_zero]
          by_cases hPrev : 1 ≤ h ∧ n ≤ h ∧ h < n + m
          · have hNow : 1 ≤ h ∧ n ≤ h ∧ h < n + (m + 1) := ⟨hPrev.1, hPrev.2.1, by omega⟩
            rw [if_pos hPrev] at ihm; rw [if_pos hNow]; exact ihm
          · have hNow : ¬ (1 ≤ h ∧ n ≤ h ∧ h < n + (m + 1)) := fun ⟨ha, hb, hc'⟩ =>
              by
                by_cases heq : n + m = h
                · exact hm ⟨ha, heq⟩
                · exact hPrev ⟨ha, hb, by omega⟩
            rw [if_neg hPrev] at ihm; rw [if_neg hNow]; exact ihm
    have hN := hOnly n
    by_cases hc : 1 ≤ h ∧ n ≤ h ∧ h < n + n
    · rw [if_pos hc] at hN; exact hN
    · rw [if_neg hc] at hN; exact Nat.le_trans hN (Nat.zero_le 1)

/-- Total length of crossing sequences across ALL `n` boundaries `c ∈ [n, 2n)` is `≤ fuel`! -/
theorem theorem_onetape_sum_crossings_le_steps {Q W : Nat} (M : OneTapeMachine Q W) (n : Nat) :
    ∀ (fuel : Nat) (s : OTState),
      finSum n (fun off => (runOTWithCross M (n + off) fuel s).2.length) ≤ fuel := by
  intro fuel; induction fuel with
  | zero =>
    intro s; simp only [runOTWithCross, List.length_nil]
    rw [finSum_const, Nat.mul_zero]; exact Nat.le_refl 0
  | succ k ih =>
    intro s
    cases hh : s.halted with
    | some out =>
      have h0 : ∀ m, finSum m (fun off => (runOTWithCross M (n + off) (k + 1) s).2.length) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ j ihj => simp only [finSum]; rw [ihj]; unfold runOTWithCross; rw [hh]; rfl
      rw [h0 n]; omega
    | none =>
      let res := M.trans s.st s.reg (s.tape s.head)
      let s' : OTState := { st := res.1, reg := res.2.1, head := moveHead s.head res.2.2.2.1,
                            tape := memUpd s.tape s.head res.2.2.1, halted := res.2.2.2.2 }
      have hSplit : ∀ m, finSum m (fun off => (runOTWithCross M (n + off) (k + 1) s).2.length) =
          finSum m (fun off =>
            let c := n + off; let h' := moveHead s.head res.2.2.2.1
            if (s.head < c && c ≤ h') || (c ≤ s.head && h' < c) then 1 else 0) +
          finSum m (fun off => (runOTWithCross M (n + off) k s').2.length) := by
        intro m; induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [finSum]; rw [ihj]
          have hUnf : (runOTWithCross M (n + j) (k + 1) s).2.length =
              (if (s.head < n + j && n + j ≤ moveHead s.head res.2.2.2.1) ||
                  (n + j ≤ s.head && moveHead s.head res.2.2.2.1 < n + j) then 1 else 0) +
              (runOTWithCross M (n + j) k s').2.length := by
            simp only [runOTWithCross, hh]
            dsimp only [res, s']
            by_cases hc : ((s.head < n + j && n + j ≤ moveHead s.head (M.trans s.st s.reg (s.tape s.head)).2.2.2.1) ||
                           (n + j ≤ s.head && moveHead s.head (M.trans s.st s.reg (s.tape s.head)).2.2.2.1 < n + j)) = true
            · rw [if_pos hc, if_pos hc, List.length_cons, Nat.add_comm]
            · rw [if_neg hc, if_neg hc, Nat.zero_add]
          rw [hUnf]; dsimp only [res, s']; omega
      rw [hSplit n]
      have h1 := one_step_crosses_at_most_one_boundary n s.head res.2.2.2.1
      have h2 := ih s'
      omega

/-- Exact snapshot encoding `< Q * W` for every entry of `runOTWithCross`. -/
theorem theorem_onetape_crossing_elem_lt {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) :
    ∀ (fuel : Nat) (s : OTState) (x : Nat),
      x ∈ (runOTWithCross M c fuel s).2 → x < Q * W := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; cases h
  | succ k ih =>
    intro s x h; unfold runOTWithCross at h
    cases hh : s.halted with
    | some _ => rw [hh] at h; cases h
    | none =>
      rw [hh] at h; dsimp only at h
      by_cases hc : ((s.head < c && c ≤ moveHead s.head (M.trans s.st s.reg (s.tape s.head)).2.2.2.1) ||
                     (c ≤ s.head && moveHead s.head (M.trans s.st s.reg (s.tape s.head)).2.2.2.1 < c)) = true
      · simp only [hc, ite_true] at h
        cases h with
        | head =>
          have hS := M.hSt s.st s.reg (s.tape s.head)
          have hR := M.hReg s.st s.reg (s.tape s.head)
          have h1 : ((M.trans s.st s.reg (s.tape s.head)).1 + 1) * W ≤ Q * W := Nat.mul_le_mul_right W hS
          rw [Nat.add_mul, Nat.one_mul] at h1
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hR _) h1
        | tail _ hmem => exact ih _ x hmem
      · rw [if_neg hc] at h; exact ih _ x h

/-- Tape splicing at boundary `c`: takes left cells `< c` from `tL` and right cells `≥ c` from `tR`. -/
def spliceTape (c : Nat) (tL tR : Nat → Nat) : Nat → Nat :=
  fun i => if i < c then tL i else tR i

/-- Helper 1 (No-crossing simulation on left side `< c`): if `s` starts `< c` and halts with `out`
    and empty crossing list `[]`, then running on `spliceTape c s.tape tR` halts with `out` in `fuel` steps! -/
private theorem ot_left_no_cross_splice {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) :
    ∀ (fuel : Nat) (s : OTState) (tR : Nat → Nat) (out : Nat),
      s.head < c →
      (runOTWithCross M c fuel s).1 = some out →
      (runOTWithCross M c fuel s).2 = [] →
      (runOTWithCross M c fuel { s with tape := spliceTape c s.tape tR }).1 = some out := by
  intro fuel; induction fuel with
  | zero =>
    intro s _ out _ hOut _
    unfold runOTWithCross at hOut ⊢; exact hOut
  | succ k ih =>
    intro s tR out hLt hOut hCS
    simp only [runOTWithCross] at hOut hCS ⊢
    cases hh : s.halted with
    | some v => rw [hh] at hOut; exact hOut
    | none =>
      rw [hh] at hOut hCS; dsimp only at hOut hCS ⊢
      have hTap : spliceTape c s.tape tR s.head = s.tape s.head := by
        unfold spliceTape; exact if_pos hLt
      rw [hTap]
      let res := M.trans s.st s.reg (s.tape s.head)
      let h' := moveHead s.head res.2.2.2.1
      have hNotCross : ¬ (c ≤ h') := by
        intro hc
        have hT : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = true := by simp [hLt, hc]
        dsimp only [h', res] at hT
        rw [if_pos hT] at hCS; cases hCS
      have hCF : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = false := by
        have hnl : ¬ (c ≤ s.head) := by omega
        simp [hLt, hNotCross, hnl]
      dsimp only [h', res] at hCF
      rw [if_neg (by rw [hCF]; decide)] at hCS
      have hUpd : memUpd (spliceTape c s.tape tR) s.head res.2.2.1 =
                  spliceTape c (memUpd s.tape s.head res.2.2.1) tR := by
        funext i; unfold memUpd spliceTape
        by_cases hi : i = s.head
        · subst hi; simp [hLt]
        · have hne : (i == s.head) = false := beq_false_of_ne hi; simp [hne]
      rw [hUpd]
      exact ih { st := res.1, reg := res.2.1, head := h',
                 tape := memUpd s.tape s.head res.2.2.1, halted := res.2.2.2.2 } tR out (by dsimp only; omega) hOut hCS

/-- Helper 2 (No-crossing simulation on right side `≥ c`): symmetric to Helper 1. -/
private theorem ot_right_no_cross_splice {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) :
    ∀ (fuel : Nat) (s : OTState) (tL : Nat → Nat) (out : Nat),
      c ≤ s.head →
      (runOTWithCross M c fuel s).1 = some out →
      (runOTWithCross M c fuel s).2 = [] →
      (runOTWithCross M c fuel { s with tape := spliceTape c tL s.tape }).1 = some out := by
  intro fuel; induction fuel with
  | zero =>
    intro s _ out _ hOut _
    unfold runOTWithCross at hOut ⊢; exact hOut
  | succ k ih =>
    intro s tL out hGe hOut hCS
    simp only [runOTWithCross] at hOut hCS ⊢
    cases hh : s.halted with
    | some v => rw [hh] at hOut; exact hOut
    | none =>
      rw [hh] at hOut hCS; dsimp only at hOut hCS ⊢
      have hTap : spliceTape c tL s.tape s.head = s.tape s.head := by
        unfold spliceTape; exact if_neg (by omega)
      rw [hTap]
      let res := M.trans s.st s.reg (s.tape s.head)
      let h' := moveHead s.head res.2.2.2.1
      have hNotCross : ¬ (h' < c) := by
        intro hc
        have hT : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = true := by simp [hGe, hc]
        dsimp only [h', res] at hT
        rw [if_pos hT] at hCS; cases hCS
      have hCF : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = false := by
        have hnl : ¬ (s.head < c) := by omega
        simp [hGe, hNotCross, hnl]
      dsimp only [h', res] at hCF
      rw [if_neg (by rw [hCF]; decide)] at hCS
      have hUpd : memUpd (spliceTape c tL s.tape) s.head res.2.2.1 =
                  spliceTape c tL (memUpd s.tape s.head res.2.2.1) := by
        funext i; unfold memUpd spliceTape
        by_cases hi : i = s.head
        · subst hi; simp [show ¬ (s.head < c) by omega]
        · have hne : (i == s.head) = false := beq_false_of_ne hi; simp [hne]
      rw [hUpd]
      exact ih { st := res.1, reg := res.2.1, head := h',
                 tape := memUpd s.tape s.head res.2.2.1, halted := res.2.2.2.2 } tL out (by dsimp only; omega) hOut hCS

/-- Helper 3 (Fast-forward on left side `< c` to first crossing `snap :: tail`):
    finds the exact step `steps` where `s` crosses to `head = c` with `st' * W + reg' = snap`,
    proving: (a) right tape `≥ c` is untouched, AND (b) on `spliceTape c s.tape tR`, stepping `steps`
    times reaches `{ s' with tape := spliceTape c s'.tape tR }`! -/
private theorem ot_left_fast_forward {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) :
    ∀ (fuel : Nat) (s : OTState) (tR : Nat → Nat) (out snap : Nat) (tail : List Nat),
      s.halted = none → s.head < c →
      (runOTWithCross M c fuel s).1 = some out →
      (runOTWithCross M c fuel s).2 = snap :: tail →
      ∃ (steps rem : Nat) (s' : OTState),
        s'.halted = none ∧ s'.head = c ∧ s'.st * W + s'.reg = snap ∧
        s'.st < Q ∧ s'.reg < W ∧
        (∀ i, c ≤ i → s'.tape i = s.tape i) ∧
        (runOTWithCross M c rem s').1 = some out ∧
        (runOTWithCross M c rem s').2 = tail ∧
        (∀ f2, (runOTWithCross M c f2 { s' with tape := spliceTape c s'.tape tR }).1 = some out →
               (runOTWithCross M c (steps + f2) { s with tape := spliceTape c s.tape tR }).1 = some out) := by
  intro fuel; induction fuel with
  | zero => intro s _ _ _ _ hH _ hO _; unfold runOTWithCross at hO; rw [hH] at hO; cases hO
  | succ k ih =>
    intro s tR out snap tail hH hLt hO hCS
    simp only [runOTWithCross, hH] at hO hCS
    let res := M.trans s.st s.reg (s.tape s.head)
    let h' := moveHead s.head res.2.2.2.1
    let s1 : OTState := { st := res.1, reg := res.2.1, head := h',
                          tape := memUpd s.tape s.head res.2.2.1, halted := res.2.2.2.2 }
    have hPresR : ∀ i, c ≤ i → s1.tape i = s.tape i := by
      intro i hi; dsimp only [s1]; unfold memUpd
      have hne : (i == s.head) = false := beq_false_of_ne (by omega)
      simp [hne]
    have hTap : spliceTape c s.tape tR s.head = s.tape s.head := by unfold spliceTape; exact if_pos hLt
    have hUpd : memUpd (spliceTape c s.tape tR) s.head res.2.2.1 =
                spliceTape c s1.tape tR := by
      funext i; dsimp only [s1]; unfold memUpd spliceTape
      by_cases hi : i = s.head
      · subst hi; simp [hLt]
      · have hne : (i == s.head) = false := beq_false_of_ne hi; simp [hne]
    have hOneStep : ∀ f2,
        (runOTWithCross M c (1 + f2) { s with tape := spliceTape c s.tape tR }).1 =
        (runOTWithCross M c f2 { s1 with tape := spliceTape c s1.tape tR }).1 := by
      intro f2; rw [Nat.add_comm 1 f2]; simp only [runOTWithCross]; dsimp only
      rw [hH]; dsimp only; rw [hTap, hUpd]
    by_cases hCr : c ≤ h'
    · have hCT : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = true := by simp [hLt, hCr]
      dsimp only [h', res] at hCT
      rw [if_pos hCT] at hCS
      injection hCS with hSnap hTail
      have hHeadC : h' = c := by
        dsimp only [h'] at hCr ⊢
        cases hd : res.2.2.2.1 <;> rw [hd] at hCr <;> dsimp only [moveHead] at hCr ⊢ <;> omega
      have hNotHalt : res.2.2.2.2 = none := by
        cases hh1 : res.2.2.2.2 with
        | none => rfl
        | some v =>
          have hStay := M.hHaltStay s.st s.reg (s.tape s.head) v hh1
          dsimp only [h', res] at hHeadC; rw [hStay] at hHeadC; dsimp only [moveHead] at hHeadC; omega
      exact ⟨1, k, s1, hNotHalt, hHeadC, hSnap, M.hSt _ _ _, M.hReg _ _ _, hPresR, hO, hTail,
             fun f2 hf2 => by rw [hOneStep f2]; exact hf2⟩
    · have hCF : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = false := by
        have hnl : ¬ (c ≤ s.head) := by omega
        simp [hLt, hCr, hnl]
      dsimp only [h', res] at hCF
      rw [if_neg (by rw [hCF]; decide)] at hCS
      cases hh1 : res.2.2.2.2 with
      | some _ =>
        have hEmp : (runOTWithCross M c k s1).2 = [] := by
          cases k <;> simp only [runOTWithCross] <;> dsimp only [s1] <;> rw [hh1]
        rw [hEmp] at hCS; cases hCS
      | none =>
        rcases ih s1 tR out snap tail hh1 (by dsimp only [s1]; omega) hO hCS with
          ⟨steps, rem, s', hH', hHd', hSn', hSlt, hRlt, hPR', hO', hT', hLift⟩
        refine ⟨steps + 1, rem, s', hH', hHd', hSn', hSlt, hRlt,
                fun i hi => by rw [hPR' i hi, hPresR i hi], hO', hT', ?_⟩
        intro f2 hf2
        rw [show steps + 1 + f2 = 1 + (steps + f2) by omega, hOneStep]
        exact hLift f2 hf2

/-- Helper 4 (Fast-forward on right side `≥ c` to first crossing `snap :: tail`): symmetric to Helper 3! -/
private theorem ot_right_fast_forward {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) (hc1 : 1 ≤ c) :
    ∀ (fuel : Nat) (s : OTState) (tL : Nat → Nat) (out snap : Nat) (tail : List Nat),
      s.halted = none → c ≤ s.head →
      (runOTWithCross M c fuel s).1 = some out →
      (runOTWithCross M c fuel s).2 = snap :: tail →
      ∃ (steps rem : Nat) (s' : OTState),
        s'.halted = none ∧ s'.head = c - 1 ∧ s'.st * W + s'.reg = snap ∧
        s'.st < Q ∧ s'.reg < W ∧
        (∀ i, i < c → s'.tape i = s.tape i) ∧
        (runOTWithCross M c rem s').1 = some out ∧
        (runOTWithCross M c rem s').2 = tail ∧
        (∀ f2, (runOTWithCross M c f2 { s' with tape := spliceTape c tL s'.tape }).1 = some out →
               (runOTWithCross M c (steps + f2) { s with tape := spliceTape c tL s.tape }).1 = some out) := by
  intro fuel; induction fuel with
  | zero => intro s _ _ _ _ hH _ hO _; unfold runOTWithCross at hO; rw [hH] at hO; cases hO
  | succ k ih =>
    intro s tL out snap tail hH hGe hO hCS
    simp only [runOTWithCross, hH] at hO hCS
    let res := M.trans s.st s.reg (s.tape s.head)
    let h' := moveHead s.head res.2.2.2.1
    let s1 : OTState := { st := res.1, reg := res.2.1, head := h',
                          tape := memUpd s.tape s.head res.2.2.1, halted := res.2.2.2.2 }
    have hPresL : ∀ i, i < c → s1.tape i = s.tape i := by
      intro i hi; dsimp only [s1]; unfold memUpd
      have hne : (i == s.head) = false := beq_false_of_ne (by omega)
      simp [hne]
    have hTap : spliceTape c tL s.tape s.head = s.tape s.head := by
      unfold spliceTape; exact if_neg (by omega)
    have hUpd : memUpd (spliceTape c tL s.tape) s.head res.2.2.1 =
                spliceTape c tL s1.tape := by
      funext i; dsimp only [s1]; unfold memUpd spliceTape
      by_cases hi : i = s.head
      · subst hi; simp [show ¬ (s.head < c) by omega]
      · have hne : (i == s.head) = false := beq_false_of_ne hi; simp [hne]
    have hOneStep : ∀ f2,
        (runOTWithCross M c (1 + f2) { s with tape := spliceTape c tL s.tape }).1 =
        (runOTWithCross M c f2 { s1 with tape := spliceTape c tL s1.tape }).1 := by
      intro f2; rw [Nat.add_comm 1 f2]; simp only [runOTWithCross]; dsimp only
      rw [hH]; dsimp only; rw [hTap, hUpd]
    by_cases hCr : h' < c
    · have hCT : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = true := by simp [hGe, hCr]
      dsimp only [h', res] at hCT
      rw [if_pos hCT] at hCS
      injection hCS with hSnap hTail
      have hHeadCm1 : h' = c - 1 := by
        dsimp only [h'] at hCr ⊢
        cases hd : res.2.2.2.1 <;> rw [hd] at hCr <;> dsimp only [moveHead] at hCr ⊢ <;> omega
      have hNotHalt : res.2.2.2.2 = none := by
        cases hh1 : res.2.2.2.2 with
        | none => rfl
        | some v =>
          have hStay := M.hHaltStay s.st s.reg (s.tape s.head) v hh1
          dsimp only [h', res] at hHeadCm1; rw [hStay] at hHeadCm1; dsimp only [moveHead] at hHeadCm1; omega
      exact ⟨1, k, s1, hNotHalt, hHeadCm1, hSnap, M.hSt _ _ _, M.hReg _ _ _, hPresL, hO, hTail,
             fun f2 hf2 => by rw [hOneStep f2]; exact hf2⟩
    · have hCF : ((s.head < c && c ≤ h') || (c ≤ s.head && h' < c)) = false := by
        have hnl : ¬ (s.head < c) := by omega
        simp [hGe, hCr, hnl]
      dsimp only [h', res] at hCF
      rw [if_neg (by rw [hCF]; decide)] at hCS
      cases hh1 : res.2.2.2.2 with
      | some _ =>
        have hEmp : (runOTWithCross M c k s1).2 = [] := by
          cases k <;> simp only [runOTWithCross] <;> dsimp only [s1] <;> rw [hh1]
        rw [hEmp] at hCS; cases hCS
      | none =>
        rcases ih s1 tL out snap tail hh1 (by dsimp only [s1]; omega) hO hCS with
          ⟨steps, rem, s', hH', hHd', hSn', hSlt, hRlt, hPL', hO', hT', hLift⟩
        refine ⟨steps + 1, rem, s', hH', hHd', hSn', hSlt, hRlt,
                fun i hi => by rw [hPL' i hi, hPresL i hi], hO', hT', ?_⟩
        intro f2 hf2
        rw [show steps + 1 + f2 = 1 + (steps + f2) by omega, hOneStep]
        exact hLift f2 hf2

/-- **CHOICE-FREE CROSSING-SEQUENCE SPLICE THEOREM (`theorem_onetape_crossing_splice`)**:
    Proved by clean structural induction on the crossing sequence `cs : List Nat`!
    If two runs from `sL` and `sR` (starting on the same side of boundary `c ≥ 1` with identical
    `(st, reg, head)`) halt with the same output `out` and produce the EXACT SAME crossing
    sequence `cs`, then running `M` on `spliceTape c sL.tape sR.tape` MUST also halt with `out`! -/
theorem theorem_onetape_crossing_splice {Q W : Nat} (M : OneTapeMachine Q W) (c : Nat) (hc1 : 1 ≤ c) :
    ∀ (cs : List Nat) (fL fR : Nat) (sL sR : OTState) (out : Nat),
      sL.halted = none → sR.halted = none →
      sL.head = sR.head → sL.st = sR.st → sL.reg = sR.reg →
      (runOTWithCross M c fL sL).1 = some out →
      (runOTWithCross M c fR sR).1 = some out →
      (runOTWithCross M c fL sL).2 = cs →
      (runOTWithCross M c fR sR).2 = cs →
      ∃ fS : Nat, (runOTWithCross M c fS { sL with tape := spliceTape c sL.tape sR.tape }).1 = some out := by
  intro cs; induction cs with
  | nil =>
    intro fL fR sL sR out hHL hHR hHd hSt hRg hOL hOR hCL hCR
    by_cases hLt : sL.head < c
    · exact ⟨fL, ot_left_no_cross_splice M c fL sL sR.tape out hLt hOL hCL⟩
    · have hGe : c ≤ sR.head := by omega
      have hEqS : ({ sL with tape := spliceTape c sL.tape sR.tape } : OTState) =
                  { sR with tape := spliceTape c sL.tape sR.tape } := by
        cases sL; cases sR; dsimp only at hHL hHR hHd hSt hRg
        subst hHL; subst hHR; subst hHd; subst hSt; subst hRg; rfl
      rw [hEqS]
      exact ⟨fR, ot_right_no_cross_splice M c fR sR sL.tape out hGe hOR hCR⟩
  | cons snap tail ih =>
    intro fL fR sL sR out hHL hHR hHd hSt hRg hOL hOR hCL hCR
    by_cases hLt : sL.head < c
    · rcases ot_left_fast_forward M c fL sL sR.tape out snap tail hHL hLt hOL hCL with
        ⟨stL, remL, sL', hHL', hHdL', hSnL, _, hRgLtL, _, hOL', hTL', hLiftL⟩
      rcases ot_left_fast_forward M c fR sR sL.tape out snap tail hHR (by omega) hOR hCR with
        ⟨_, remR, sR', hHR', hHdR', hSnR, _, hRgLtR, hPresR, hOR', hTR', _⟩
      have hWpos : 0 < W := by omega
      have hEqSR : sL'.st = sR'.st ∧ sL'.reg = sR'.reg := by
        have hEq : sL'.st * W + sL'.reg = sR'.st * W + sR'.reg := by rw [hSnL, hSnR]
        have hMod := congrArg (· % W) hEq
        dsimp only at hMod
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hRgLtL, Nat.mod_eq_of_lt hRgLtR] at hMod
        exact ⟨Nat.eq_of_mul_eq_mul_right hWpos (by omega), hMod⟩
      rcases ih remL remR sL' sR' out hHL' hHR' (by rw [hHdL', hHdR']) hEqSR.1 hEqSR.2 hOL' hOR' hTL' hTR' with
        ⟨fS', hFS'⟩
      have hSpliceSame : spliceTape c sL'.tape sR'.tape = spliceTape c sL'.tape sR.tape := by
        funext i; unfold spliceTape
        by_cases hi : i < c
        · simp [hi]
        · rw [if_neg hi, if_neg hi]; exact hPresR i (by omega)
      rw [hSpliceSame] at hFS'
      exact ⟨stL + fS', hLiftL fS' hFS'⟩
    · have hGe : c ≤ sR.head := by omega
      rcases ot_right_fast_forward M c hc1 fR sR sL.tape out snap tail hHR hGe hOR hCR with
        ⟨stR, remR, sR', hHR', hHdR', hSnR, _, hRgLtR, _, hOR', hTR', hLiftR⟩
      rcases ot_right_fast_forward M c hc1 fL sL sR.tape out snap tail hHL (by omega) hOL hCL with
        ⟨_, remL, sL', hHL', hHdL', hSnL, _, hRgLtL, hPresL, hOL', hTL', _⟩
      have hWpos : 0 < W := by omega
      have hEqSR : sL'.st = sR'.st ∧ sL'.reg = sR'.reg := by
        have hEq : sL'.st * W + sL'.reg = sR'.st * W + sR'.reg := by rw [hSnL, hSnR]
        have hMod := congrArg (· % W) hEq
        dsimp only at hMod
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hRgLtL, Nat.mod_eq_of_lt hRgLtR] at hMod
        exact ⟨Nat.eq_of_mul_eq_mul_right hWpos (by omega), hMod⟩
      rcases ih remL remR sL' sR' out hHL' hHR' (by rw [hHdL', hHdR']) hEqSR.1 hEqSR.2 hOL' hOR' hTL' hTR' with
        ⟨fS', hFS'⟩
      have hSpliceSame : spliceTape c sL'.tape sR'.tape = spliceTape c sL.tape sR'.tape := by
        funext i; unfold spliceTape
        by_cases hi : i < c
        · rw [if_pos hi, if_pos hi]; exact hPresL i hi
        · simp [hi]
      have hStateEq : ({ sL' with tape := spliceTape c sL'.tape sR'.tape } : OTState) =
                      { sR' with tape := spliceTape c sL.tape sR'.tape } := by
        rw [hSpliceSame]
        cases sL'; cases sR'; dsimp only at hHL' hHR' hHdL' hHdR' hEqSR; subst hHL'; subst hHR'
        rw [hHdL', hHdR', hEqSR.1, hEqSR.2]
      rw [hStateEq] at hFS'
      have hStartEq : ({ sL with tape := spliceTape c sL.tape sR.tape } : OTState) =
                      { sR with tape := spliceTape c sL.tape sR.tape } := by
        cases sL; cases sR; dsimp only at hHL hHR hHd hSt hRg; subst hHL; subst hHR; subst hHd; subst hSt; subst hRg; rfl
      rw [hStartEq]
      exact ⟨stR + fS', hLiftR fS' hFS'⟩

/-- Concrete `MirrorMatch n` input tape encoding `(x, y)` (`x, y < 2^n`) with an `n`-cell zero pad:
    cells `0..n-1` hold bits of `x`, cells `n..2n-1` hold `0` (pad), cells `2n..3n-1` hold bits of `y`! -/
def mirrorTape (n x y : Nat) : Nat → Nat :=
  fun i =>
    if i < n then (x / 2 ^ i) % 2
    else if 2 * n ≤ i && i < 3 * n then (y / 2 ^ (i - 2 * n)) % 2
    else 0

theorem spliceTape_mirror (n x y c : Nat) (hlo : n ≤ c) (hhi : c ≤ 2 * n) :
    spliceTape c (mirrorTape n x x) (mirrorTape n y y) = mirrorTape n x y := by
  funext i; unfold spliceTape mirrorTape
  by_cases hi : i < c
  · simp only [hi, ite_true]
    by_cases h1 : i < n
    · simp [h1]
    · have h2 : (2 * n ≤ i && i < 3 * n) = false := by
        have : ¬ (2 * n ≤ i) := by omega
        simp [this]
      simp [h1, h2]
  · simp only [hi, ite_false]
    have h1 : ¬ (i < n) := by omega
    simp [h1]

/-- **UNCONDITIONAL `Ω(u^2 / log u)` (`≫ Ω(u log u)`) LOWER BOUND FOR `OneTapeW1`
    (`theorem_onetape_w1_unconditional_omega_u2_over_log_u`)**:
    For EVERY `n ≥ 1`, snapshot cardinality `D = Q * W ≥ 2` with bit-width `K` (`D ≤ 2^K`),
    and EVERY concrete deterministic `OneTapeMachine Q W` deciding `MirrorMatch n` in `≤ T` steps:
    `2 * (K + 1) * T ≥ n * (n - 1)` — specifically, with `p = (n - 1) / K` (`K ≥ 1`),
    **`n * ((n - 1) / K) ≤ 2 * T`**!
    When `W = 2^w` with `w = Θ(log n)` (`K = O(log n)`), this forces **`T = Ω(n^2 / log n) = Ω(u^2 / log u)`**!! -/
theorem theorem_onetape_w1_unconditional_omega_u2_over_log_u
    {Q W : Nat} (M : OneTapeMachine Q W) (n K T : Nat)
    (hn : 1 ≤ n) (hD2 : 2 ≤ Q * W) (hK1 : 1 ≤ K) (hDK : Q * W ≤ 2 ^ K)
    (hDecide : ∀ x y, x < 2 ^ n → y < 2 ^ n →
      ∀ f, T ≤ f → runOT M f (initOT (mirrorTape n x y)) = some (if x == y then 1 else 0)) :
    n * ((n - 1) / K) ≤ 2 * T := by
  have _ := hK1
  let D := Q * W
  let p := (n - 1) / K
  -- For EVERY boundary `c = n + off` (`off < n`), `x ↦ CS(x, c)` is INJECTIVE on `{0..2^n - 1}`!
  have hBoundSum : ∀ off, off < n →
      2 ^ n * p ≤ 2 * finSum (2 ^ n) (fun x => (runOTWithCross M (n + off) T (initOT (mirrorTape n x x))).2.length) := by
    intro off hoff
    let c := n + off
    have hc1 : 1 ≤ c := by omega
    let f : Nat → List Nat := fun x => (runOTWithCross M c T (initOT (mirrorTape n x x))).2
    have hElem : ∀ x, x < 2 ^ n → ∀ e ∈ f x, e < D :=
      fun x _ e he => theorem_onetape_crossing_elem_lt M c T _ e he
    have hInj : ∀ x y, x < 2 ^ n → y < 2 ^ n → f x = f y → x = y := by
      intro x y hx hy hCS
      have hOX : (runOTWithCross M c T (initOT (mirrorTape n x x))).1 = some 1 := by
        rw [runOTWithCross_out_indep_c M c 1 T]
        have h1 := hDecide x x hx hx T (Nat.le_refl T)
        unfold runOT at h1; simp at h1; exact h1
      have hOY : (runOTWithCross M c T (initOT (mirrorTape n y y))).1 = some 1 := by
        rw [runOTWithCross_out_indep_c M c 1 T]
        have h1 := hDecide y y hy hy T (Nat.le_refl T)
        unfold runOT at h1; simp at h1; exact h1
      rcases theorem_onetape_crossing_splice M c hc1 (f x) T T
        (initOT (mirrorTape n x x)) (initOT (mirrorTape n y y)) 1
        rfl rfl rfl rfl rfl hOX hOY rfl hCS.symm with ⟨fS, hFS⟩
      -- Spliced tape is EXACT `mirrorTape n x y`, which outputs `some 1` at fuel `fS`!
      have hSp : spliceTape c (mirrorTape n x x) (mirrorTape n y y) = mirrorTape n x y :=
        spliceTape_mirror n x y c (by dsimp only [c]; omega) (by dsimp only [c]; omega)
      dsimp only [initOT] at hFS
      rw [hSp] at hFS
      -- Determinism of `runOT`: once halted with `some 1` at `fS`, it still outputs `some 1` at `max fS T`!
      have hMonoOut : ∀ f1 f2 s v, f1 ≤ f2 → (runOTWithCross M c f1 s).1 = some v →
                                   (runOTWithCross M c f2 s).1 = some v := by
        intro f1; induction f1 with
        | zero =>
          intro f2 s v _ h1; dsimp only [runOTWithCross] at h1
          cases f2 with
          | zero => exact h1
          | succ k => simp only [runOTWithCross, h1]
        | succ k ih =>
          intro f2 s v hle h1
          cases f2 with
          | zero => omega
          | succ k2 =>
            simp only [runOTWithCross] at h1 ⊢
            cases hh : s.halted with
            | some o => rw [hh] at h1; exact h1
            | none => rw [hh] at h1; exact ih k2 _ v (by omega) h1
      let fMax := Nat.max fS T
      have hMax1 := hMonoOut fS fMax _ 1 (Nat.le_max_left fS T) hFS
      rw [runOTWithCross_out_indep_c M c 1 fMax] at hMax1
      have hMaxDec := hDecide x y hx hy fMax (Nat.le_max_right fS T)
      unfold runOT initOT at hMaxDec
      rw [hMax1] at hMaxDec
      by_cases hxy : x = y
      · exact hxy
      · have hne : (x == y) = false := beq_false_of_ne hxy
        simp [hne] at hMaxDec
    have hHalf : 2 * D ^ p ≤ 2 ^ n := by
      have h1 : D ^ p ≤ (2 ^ K) ^ p := Nat.pow_le_pow_left hDK p
      rw [← Nat.pow_mul] at h1
      have hMulLe : K * p ≤ n - 1 := Nat.mul_div_le (n - 1) K
      have hExp : 1 + K * p ≤ n := by omega
      have h2 : 2 ^ (1 + K * p) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hExp
      rw [Nat.pow_add, Nat.pow_one] at h2
      have h3 : 2 * D ^ p ≤ 2 * 2 ^ (K * p) := Nat.mul_le_mul_left 2 h1
      omega
    exact theorem_inj_list_sum_half_lb (2 ^ n) D p hD2 f hElem hInj hHalf
  -- Sum over ALL `off < n` and apply `theorem_onetape_sum_crossings_le_steps`!
  have hSumAll : n * (2 ^ n * p) ≤
      2 * finSum (2 ^ n) (fun x => finSum n (fun off =>
        (runOTWithCross M (n + off) T (initOT (mirrorTape n x x))).2.length)) := by
    rw [finSum_swap (2 ^ n) n, ← finSum_mul_left]
    have hMono := finSum_mono n (fun _ => 2 ^ n * p)
      (fun off => 2 * finSum (2 ^ n) (fun x => (runOTWithCross M (n + off) T (initOT (mirrorTape n x x))).2.length))
      hBoundSum
    rw [finSum_const] at hMono; exact hMono
  have hUpper : finSum (2 ^ n) (fun x => finSum n (fun off =>
      (runOTWithCross M (n + off) T (initOT (mirrorTape n x x))).2.length)) ≤ 2 ^ n * T := by
    have hMono := finSum_mono (2 ^ n) _ (fun _ => T)
      (fun x _ => theorem_onetape_sum_crossings_le_steps M n T (initOT (mirrorTape n x x)))
    rw [finSum_const] at hMono; exact hMono
  have hFinal : 2 ^ n * (n * p) ≤ 2 ^ n * (2 * T) := by
    have hL : 2 ^ n * (n * p) = n * (2 ^ n * p) := by
      rw [Nat.mul_comm (2 ^ n) (n * p), Nat.mul_assoc, Nat.mul_comm p (2 ^ n)]
    have hR : 2 ^ n * (2 * T) = 2 * (2 ^ n * T) := by
      rw [Nat.mul_comm (2 ^ n), Nat.mul_assoc, Nat.mul_comm T]
    rw [hL, hR]
    exact Nat.le_trans hSumAll (Nat.mul_le_mul_left 2 hUpper)
  exact Nat.le_of_mul_le_mul_left hFinal (Nat.two_pow_pos n)

-- -----------------------------------------------------------------------------
-- 4C. Concrete `W1` `WordRAM` Bytecode (`progW1MirrorMatch`) — Exact `O(u)` Linear!
--     Strict Operational Separation `OneTapeW1 ⊊ W1` & `HistOblivPointerW1 ⊊ W1`!
-- -----------------------------------------------------------------------------

/-- Input tape layout for `W1` `WordRAM` `MirrorMatch`:
    `mem[0] = n`, `mem[1..n] = x_0..x_{n-1}`, `mem[n+1..2n] = 0^n`, `mem[2n+1..3n] = y_0..y_{n-1}`! -/
def bitsOfNat : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => (v % 2) :: bitsOfNat k (v / 2)

def encMirrorW1 (n x y : Nat) : List Nat :=
  n :: (bitsOfNat n x ++ List.replicate n 0 ++ bitsOfNat n y)

/-- **CONCRETE `W1` `WordRAM` BYTECODE (`progW1MirrorMatch`, 19 instructions)**:
    Uses random-access pointer-indexed `LOAD` to decide `MirrorMatch n` in **EXACT `≤ 11 * n + 10`
    concrete `wordStep`s** (`O(u)` linear!) whenever `3 * n + 2 < 2 ^ w`! -/
def progW1MirrorMatch : RAMProg :=
  [ .MOVI 0 0,        -- 0: r0 := 0
    .LOAD 1 0,        -- 1: r1 := mem[0] = n
    .MOVI 2 1,        -- 2: r2 := 1 (const 1)
    .MOV  3 2,        -- 3: r3 := 1 (ptrX = 1 + i)
    .MOV  4 1,        -- 4: r4 := n
    .ADD  4 4,        -- 5: r4 := 2*n
    .ADD  4 2,        -- 6: r4 := 2*n + 1 (ptrY = 2*n + 1 + i)
    .MOV  5 1,        -- 7: r5 := n (remaining counter)
    -- Loop header at pc = 8:
    .JZ   5 17,       -- 8: if r5 == 0 -> match (pc = 17)
    .LOAD 6 3,        -- 9: r6 := mem[ptrX]
    .LOAD 7 4,        -- 10: r7 := mem[ptrY]
    .CMP_EQ 8 6 7,    -- 11: r8 := (r6 == r7)
    .JZ   8 18,       -- 12: if mismatch -> pc = 18 (output 0)
    .ADD  3 2,        -- 13: ptrX += 1
    .ADD  4 2,        -- 14: ptrY += 1
    .SUB  5 2,        -- 15: r5 -= 1
    .JMP  8,          -- 16: loop -> 8
    .HALT 2,          -- 17: halt(1) [match!]
    .HALT 0 ]         -- 18: halt(0) [mismatch!]

private theorem getAt_append_left : ∀ (xs ys : List Nat) (i : Nat),
    i < xs.length → getAt (xs ++ ys) i = getAt xs i
  | [], _, _, h => by simp at h
  | x :: xs, ys, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => getAt_append_left xs ys i (by simp at h; omega)

private theorem getAt_append_right : ∀ (xs ys : List Nat) (i : Nat),
    getAt (xs ++ ys) (xs.length + i) = getAt ys i
  | [], ys, i => by simp
  | _ :: xs, ys, i => by
    rw [List.length_cons, Nat.succ_add]; exact getAt_append_right xs ys i

private theorem bitsOfNat_len : ∀ k v, (bitsOfNat k v).length = k
  | 0, _ => rfl
  | k + 1, v => by unfold bitsOfNat; simp [bitsOfNat_len k (v / 2)]

private theorem getAt_bitsOfNat : ∀ k v i, i < k → getAt (bitsOfNat k v) i = (v / 2 ^ i) % 2
  | 0, _, _, h => by omega
  | k + 1, v, 0, _ => by unfold bitsOfNat getAt; rw [Nat.pow_zero, Nat.div_one]
  | k + 1, v, i + 1, h => by
    unfold bitsOfNat getAt
    rw [getAt_bitsOfNat k (v / 2) i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem getAt_map_maskW (w : Nat) : ∀ (xs : List Nat) (i : Nat),
    getAt (xs.map (maskW w)) i = maskW w (getAt xs i)
  | [], i => by
    have h0 : getAt ([] : List Nat) i = 0 := by cases i <;> rfl
    rw [List.map_nil, h0]; unfold maskW; simp
  | x :: xs, 0 => rfl
  | _ :: xs, i + 1 => getAt_map_maskW w xs i

private theorem nat_eq_of_bits_eq : ∀ k x y, x < 2 ^ k → y < 2 ^ k →
    (∀ i, i < k → (x / 2 ^ i) % 2 = (y / 2 ^ i) % 2) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | k + 1, x, y, hx, hy, hbits => by
    have h0 : x % 2 = y % 2 := by
      have := hbits 0 (Nat.zero_lt_succ k); rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at this; exact this
    have hdiv : x / 2 = y / 2 := by
      refine nat_eq_of_bits_eq k (x / 2) (y / 2)
        (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega) ?_
      intro i hi
      have h1 := hbits (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      exact h1
    have hxD := Nat.div_add_mod x 2
    have hyD := Nat.div_add_mod y 2
    omega

/-- **CONCRETE `W1` LINEAR UPPER BOUND (`theorem_progW1MirrorMatch_linear_steps`)**:
    For ALL `n, x, y, w` with `x < 2^n`, `y < 2^n`, and `3 * n + 2 < 2 ^ w` (`w = Θ(log n)`),
    concrete `W1` bytecode `progW1MirrorMatch` halts in **`≤ 9 * n + 10` concrete `wordStep`s**
    and outputs `if x == y then 1 else 0`! -/
theorem theorem_progW1MirrorMatch_linear_steps (n x y w : Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hw : 3 * n + 2 < 2 ^ w) :
    ∃ t, t ≤ 9 * n + 10 ∧
      runWordRAM w progW1MirrorMatch (initWordState w (encMirrorW1 n x y)) t =
        some (if x == y then 1 else 0) := by
  let mem := (encMirrorW1 n x y).map (maskW w)
  have hMask : ∀ v, v < 2 ^ w → maskW w v = v := fun v hv => Nat.mod_eq_of_lt hv
  have hMem0 : getAt mem 0 = n := by
    dsimp only [mem, encMirrorW1]; simp only [List.map_cons, getAt]; exact hMask n (by omega)
  have hMemX : ∀ i, i < n → getAt mem (1 + i) = (x / 2 ^ i) % 2 := by
    intro i hi; dsimp only [mem, encMirrorW1]
    rw [getAt_map_maskW]
    have h1 : getAt (n :: (bitsOfNat n x ++ List.replicate n 0 ++ bitsOfNat n y)) (1 + i) =
              getAt (bitsOfNat n x ++ List.replicate n 0 ++ bitsOfNat n y) i := by
      rw [Nat.add_comm 1 i]; rfl
    rw [h1, List.append_assoc, getAt_append_left _ _ i (by rw [bitsOfNat_len]; exact hi),
        getAt_bitsOfNat n x i hi]
    exact hMask _ (by have := Nat.mod_lt (x / 2 ^ i) (by decide : 0 < 2); omega)
  have hMemY : ∀ i, i < n → getAt mem (2 * n + 1 + i) = (y / 2 ^ i) % 2 := by
    intro i hi; dsimp only [mem, encMirrorW1]
    rw [getAt_map_maskW]
    have h1 : getAt (n :: (bitsOfNat n x ++ List.replicate n 0 ++ bitsOfNat n y)) (2 * n + 1 + i) =
              getAt (bitsOfNat n x ++ List.replicate n 0 ++ bitsOfNat n y) (2 * n + i) := by
      have : 2 * n + 1 + i = (2 * n + i) + 1 := by omega
      rw [this]; rfl
    have hLen : (bitsOfNat n x ++ List.replicate n 0).length = 2 * n := by
      rw [List.length_append, bitsOfNat_len, List.length_replicate]; omega
    rw [h1, ← hLen, getAt_append_right, getAt_bitsOfNat n y i hi]
    exact hMask _ (by have := Nat.mod_lt (y / 2 ^ i) (by decide : 0 < 2); omega)
  -- Setup takes exact 8 steps (pc 0 -> 8)
  have hSetup : WordSteps w progW1MirrorMatch (initWordState w (encMirrorW1 n x y)) 8
      { pc := 8, regs := [0, n, 1, 1, 2 * n + 1, n], mem := mem, probes := 1, halted := none } := by
    have h0 : wordStep w progW1MirrorMatch (initWordState w (encMirrorW1 n x y)) =
              some { pc := 1, regs := [0], mem := mem, probes := 0, halted := none } := by
      simp only [wordStep, initWordState, progW1MirrorMatch, fetchInstr, setAt]
      rw [hMask 0 (by omega)]
    have h1 : wordStep w progW1MirrorMatch { pc := 1, regs := [0], mem := mem, probes := 0, halted := none } =
              some { pc := 2, regs := [0, n], mem := mem, probes := 1, halted := none } := by
      simp only [wordStep, progW1MirrorMatch, fetchInstr, getAt, setAt]
      rw [hMem0, hMask n (by omega)]
    have h2 : wordStep w progW1MirrorMatch { pc := 2, regs := [0, n], mem := mem, probes := 1, halted := none } =
              some { pc := 3, regs := [0, n, 1], mem := mem, probes := 1, halted := none } := by
      simp only [wordStep, progW1MirrorMatch, fetchInstr, setAt]
      rw [hMask 1 (by omega)]
    have h3 : wordStep w progW1MirrorMatch { pc := 3, regs := [0, n, 1], mem := mem, probes := 1, halted := none } =
              some { pc := 4, regs := [0, n, 1, 1], mem := mem, probes := 1, halted := none } := rfl
    have h4 : wordStep w progW1MirrorMatch { pc := 4, regs := [0, n, 1, 1], mem := mem, probes := 1, halted := none } =
              some { pc := 5, regs := [0, n, 1, 1, n], mem := mem, probes := 1, halted := none } := rfl
    have h5 : wordStep w progW1MirrorMatch { pc := 5, regs := [0, n, 1, 1, n], mem := mem, probes := 1, halted := none } =
              some { pc := 6, regs := [0, n, 1, 1, 2 * n], mem := mem, probes := 1, halted := none } := by
      simp only [wordStep, progW1MirrorMatch, fetchInstr, getAt, setAt]
      rw [show n + n = 2 * n by omega, hMask (2 * n) (by omega)]
    have h6 : wordStep w progW1MirrorMatch { pc := 6, regs := [0, n, 1, 1, 2 * n], mem := mem, probes := 1, halted := none } =
              some { pc := 7, regs := [0, n, 1, 1, 2 * n + 1], mem := mem, probes := 1, halted := none } := by
      simp only [wordStep, progW1MirrorMatch, fetchInstr, getAt, setAt]
      rw [hMask (2 * n + 1) (by omega)]
    have h7 : wordStep w progW1MirrorMatch { pc := 7, regs := [0, n, 1, 1, 2 * n + 1], mem := mem, probes := 1, halted := none } =
              some { pc := 8, regs := [0, n, 1, 1, 2 * n + 1, n], mem := mem, probes := 1, halted := none } := rfl
    exact .succ h0 (.succ h1 (.succ h2 (.succ h3 (.succ h4 (.succ h5 (.succ h6 (.succ h7 (.zero _))))))))
  -- Loop invariant: starting at `pc = 8` with index `i`, remaining `rem` (`i + rem = n`), arbitrary `r6, r7, r8`!
  have hLoop : ∀ (rem i pr : Nat) (tailRegs : List Nat),
      i + rem = n →
      (∀ j, j < i → (x / 2 ^ j) % 2 = (y / 2 ^ j) % 2) →
      ∃ (dt : Nat) (sf : WordRAMState),
        dt ≤ 9 * rem + 2 ∧
        sf.halted = some (if x == y then 1 else 0) ∧
        WordSteps w progW1MirrorMatch
          { pc := 8, regs := [0, n, 1, 1 + i, 2 * n + 1 + i, rem] ++ tailRegs,
            mem := mem, probes := pr, halted := none } dt sf := by
    intro rem; induction rem with
    | zero =>
      intro i pr tailRegs hi hPrev
      have hxy : x = y := nat_eq_of_bits_eq n x y hx hy (fun j hj => hPrev j (by omega))
      have hEq1 : (if x == y then 1 else 0) = 1 := by rw [hxy]; simp
      rw [hEq1]
      let s0 : WordRAMState := { pc := 8, regs := [0, n, 1, 1 + i, 2 * n + 1 + i, 0] ++ tailRegs,
                                 mem := mem, probes := pr, halted := none }
      let s1 : WordRAMState := { s0 with pc := 17 }
      let sf : WordRAMState := { s1 with halted := some 1 }
      have h8 : wordStep w progW1MirrorMatch s0 = some s1 := rfl
      have h17 : wordStep w progW1MirrorMatch s1 = some sf := rfl
      exact ⟨2, sf, Nat.le_refl 2, rfl, .succ h8 (.succ h17 (.zero sf))⟩
    | succ r ih =>
      intro i pr tailRegs hi hPrev
      let bx := (x / 2 ^ i) % 2
      let by_ := (y / 2 ^ i) % 2
      let eqB := if bx == by_ then 1 else 0
      let r0 := [0, n, 1, 1 + i, 2 * n + 1 + i, r + 1] ++ tailRegs
      let r6 := setAt r0 6 bx
      let r7 := setAt r6 7 by_
      let r8 := setAt r7 8 eqB
      have hGet3 : getAt r0 3 = 1 + i := rfl
      have hGet4_6 : getAt r6 4 = 2 * n + 1 + i := rfl
      have hGet6_7 : getAt r7 6 = bx := by dsimp only [r7, r6, r0, setAt, getAt]; cases tailRegs <;> rfl
      have hGet7_7 : getAt r7 7 = by_ := by dsimp only [r7, r6, r0, setAt, getAt]; cases tailRegs with | nil => rfl | cons _ ts => cases ts <;> rfl
      have hGet8_8 : getAt r8 8 = eqB := by
        dsimp only [r8, r7, r6, r0, setAt, getAt]
        cases tailRegs with
        | nil => rfl
        | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 <;> rfl
      have hS8 : wordStep w progW1MirrorMatch { pc := 8, regs := r0, mem := mem, probes := pr, halted := none } =
                 some { pc := 9, regs := r0, mem := mem, probes := pr, halted := none } := rfl
      have hS9 : wordStep w progW1MirrorMatch { pc := 9, regs := r0, mem := mem, probes := pr, halted := none } =
                 some { pc := 10, regs := r6, mem := mem, probes := pr + 1, halted := none } := by
        simp only [wordStep, progW1MirrorMatch, fetchInstr]
        rw [hGet3, hMemX i (by omega), hMask bx (by have := Nat.mod_lt (x / 2 ^ i) (by decide : 0 < 2); omega)]
      have hS10 : wordStep w progW1MirrorMatch { pc := 10, regs := r6, mem := mem, probes := pr + 1, halted := none } =
                  some { pc := 11, regs := r7, mem := mem, probes := pr + 2, halted := none } := by
        simp only [wordStep, progW1MirrorMatch, fetchInstr]
        rw [hGet4_6, hMemY i (by omega), hMask by_ (by have := Nat.mod_lt (y / 2 ^ i) (by decide : 0 < 2); omega)]
      have hS11 : wordStep w progW1MirrorMatch { pc := 11, regs := r7, mem := mem, probes := pr + 2, halted := none } =
                  some { pc := 12, regs := r8, mem := mem, probes := pr + 2, halted := none } := by
        simp only [wordStep, progW1MirrorMatch, fetchInstr]; rw [hGet6_7, hGet7_7]
      by_cases hBitEq : bx = by_
      · have hEqB1 : eqB = 1 := by dsimp only [eqB]; rw [hBitEq]; simp
        have hS12 : wordStep w progW1MirrorMatch { pc := 12, regs := r8, mem := mem, probes := pr + 2, halted := none } =
                    some { pc := 13, regs := r8, mem := mem, probes := pr + 2, halted := none } := by
          simp only [wordStep, progW1MirrorMatch, fetchInstr]; rw [hGet8_8, hEqB1]; rfl
        have hR8Form : ∃ tail', r8 = [0, n, 1, 1 + i, 2 * n + 1 + i, r + 1] ++ tail' := by
          dsimp only [r8, r7, r6, r0, setAt]
          exact ⟨setAt (setAt (setAt tailRegs 0 bx) 1 by_) 2 eqB, rfl⟩
        rcases hR8Form with ⟨tail', hR8Eq⟩
        let r13 := [0, n, 1, 1 + (i + 1), 2 * n + 1 + i, r + 1] ++ tail'
        let r14 := [0, n, 1, 1 + (i + 1), 2 * n + 1 + (i + 1), r + 1] ++ tail'
        let r15 := [0, n, 1, 1 + (i + 1), 2 * n + 1 + (i + 1), r] ++ tail'
        have hS13 : wordStep w progW1MirrorMatch { pc := 13, regs := r8, mem := mem, probes := pr + 2, halted := none } =
                    some { pc := 14, regs := r13, mem := mem, probes := pr + 2, halted := none } := by
          rw [hR8Eq]; simp only [wordStep, progW1MirrorMatch, fetchInstr, List.cons_append, List.nil_append, r13, getAt, setAt]
          rw [show 1 + i + 1 = 1 + (i + 1) by omega, hMask (1 + (i + 1)) (by omega)]
        have hS14 : wordStep w progW1MirrorMatch { pc := 14, regs := r13, mem := mem, probes := pr + 2, halted := none } =
                    some { pc := 15, regs := r14, mem := mem, probes := pr + 2, halted := none } := by
          simp only [wordStep, progW1MirrorMatch, fetchInstr, r13, r14, List.cons_append, List.nil_append, getAt, setAt]
          rw [show 2 * n + 1 + i + 1 = 2 * n + 1 + (i + 1) by omega, hMask (2 * n + 1 + (i + 1)) (by omega)]
        have hS15 : wordStep w progW1MirrorMatch { pc := 15, regs := r14, mem := mem, probes := pr + 2, halted := none } =
                    some { pc := 16, regs := r15, mem := mem, probes := pr + 2, halted := none } := by
          simp only [wordStep, progW1MirrorMatch, fetchInstr, r14, r15, List.cons_append, List.nil_append, getAt, setAt]
          rw [show r + 1 - 1 = r by omega, hMask r (by omega)]
        have hS16 : wordStep w progW1MirrorMatch { pc := 16, regs := r15, mem := mem, probes := pr + 2, halted := none } =
                    some { pc := 8, regs := r15, mem := mem, probes := pr + 2, halted := none } := rfl
        have hPrevNext : ∀ j, j < i + 1 → (x / 2 ^ j) % 2 = (y / 2 ^ j) % 2 := by
          intro j hj; by_cases hji : j = i
          · subst hji; exact hBitEq
          · exact hPrev j (by omega)
        rcases ih (i + 1) (pr + 2) tail' (by omega) hPrevNext with ⟨dt', sf, hdt', hHalt', hSteps'⟩
        refine ⟨9 + dt', sf, by omega, hHalt', ?_⟩
        have hIter : WordSteps w progW1MirrorMatch
            { pc := 8, regs := r0, mem := mem, probes := pr, halted := none } 9
            { pc := 8, regs := r15, mem := mem, probes := pr + 2, halted := none } :=
          .succ hS8 (.succ hS9 (.succ hS10 (.succ hS11 (.succ hS12 (.succ hS13 (.succ hS14 (.succ hS15 (.succ hS16 (.zero _)))))))))
        exact WordSteps.trans hIter hSteps'
      · have hEqB0 : eqB = 0 := by dsimp only [eqB]; rw [beq_false_of_ne hBitEq]; rfl
        have hXneY : x ≠ y := fun heq => hBitEq (by dsimp only [bx, by_]; rw [heq])
        have hRes0 : (if x == y then 1 else 0) = 0 := by rw [beq_false_of_ne hXneY]; rfl
        rw [hRes0]
        have hS12 : wordStep w progW1MirrorMatch { pc := 12, regs := r8, mem := mem, probes := pr + 2, halted := none } =
                    some { pc := 18, regs := r8, mem := mem, probes := pr + 2, halted := none } := by
          simp only [wordStep, progW1MirrorMatch, fetchInstr]; rw [hGet8_8, hEqB0]; rfl
        have hGet0_8 : getAt r8 0 = 0 := rfl
        let sf : WordRAMState := { pc := 18, regs := r8, mem := mem, probes := pr + 2, halted := some 0 }
        have hS18 : wordStep w progW1MirrorMatch { pc := 18, regs := r8, mem := mem, probes := pr + 2, halted := none } =
                    some sf := by
          simp only [wordStep, progW1MirrorMatch, fetchInstr]; rw [hGet0_8]
        exact ⟨6, sf, by omega, rfl,
               .succ hS8 (.succ hS9 (.succ hS10 (.succ hS11 (.succ hS12 (.succ hS18 (.zero sf))))))⟩
  rcases hLoop n 0 1 [] (Nat.zero_add n) (fun _ h => by omega) with ⟨dt, sf, hdt, hHalt, hSteps⟩
  simp only [Nat.add_zero, List.append_nil] at hSteps
  refine ⟨8 + dt, by omega, ?_⟩
  exact runWordRAM_of_WordSteps_exact (WordSteps.trans hSetup hSteps) hHalt rfl

/-- **STRICT OPERATIONAL SEPARATION (`theorem_strict_streaming_vs_w1_separation`)**:
    On `u(n) = n` (`MirrorMatch n` / `n`-record query stream):
    1. **General `W1` `WordRAM`**: concrete bytecode `progW1MirrorMatch` decides `MirrorMatch n`
       in **`≤ 9 * n + 10` concrete `wordStep`s** (`IsLinearUpper`!).
    2. **History-Oblivious Bounded-Pointer `W1`**: ANY pointer graph storing `n = 2^d` (`d ≥ 2`)
       records forces **`≥ (n / 2) * (d - 1) = Ω(u log u)`** concrete `ptrStep`s (`IsSuperLinear`,
       `¬ IsLinearUpper`!).
    3. **One-Tape `W1` (`w = Θ(log n)`)**: ANY one-tape machine with `K(n) = natLog2 n + 4`
       snapshot bits deciding `MirrorMatch n` forces **`≥ n * ((n - 1) / K(n)) / 2 = Ω(u^2 / log u)`**
       concrete steps — strictly **`IsOmegaULogU`**, **`IsSuperLinear`**, and **`¬ IsLinearUpper`**! -/
theorem theorem_strict_streaming_vs_w1_separation :
    (∀ n x y w, x < 2 ^ n → y < 2 ^ n → 3 * n + 2 < 2 ^ w →
      ∃ t, t ≤ 9 * n + 10 ∧
        runWordRAM w progW1MirrorMatch (initWordState w (encMirrorW1 n x y)) t =
          some (if x == y then 1 else 0)) ∧
    (IsOmegaULogU (fun d => 2 ^ (d - 1) * (d - 1)) (fun d => 2 ^ d) ∧
     IsSuperLinear (fun d => 2 ^ (d - 1) * (d - 1)) (fun d => 2 ^ d) ∧
     ¬ IsLinearUpper (fun d => 2 ^ (d - 1) * (d - 1)) (fun d => 2 ^ d)) ∧
    (IsOmegaULogU (fun n => (n * ((n - 1) / (natLog2 n + 4))) / 2) (fun n => n) ∧
     IsSuperLinear (fun n => (n * ((n - 1) / (natLog2 n + 4))) / 2) (fun n => n) ∧
     ¬ IsLinearUpper (fun n => (n * ((n - 1) / (natLog2 n + 4))) / 2) (fun n => n)) := by
  refine ⟨theorem_progW1MirrorMatch_linear_steps, ?_, ?_⟩
  · have hOm : IsOmegaULogU (fun d => 2 ^ (d - 1) * (d - 1)) (fun d => 2 ^ d) := by
      refine ⟨4, 2, by decide, ?_⟩
      intro d hd
      dsimp only
      rw [natLog2_pow2]
      have hPow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        have hdEq : d = (d - 1) + 1 := by omega
        calc 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) hdEq
          _ = 2 * 2 ^ (d - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow]
      have hd2 : d ≤ 2 * (d - 1) := by omega
      have h1 : 2 * 2 ^ (d - 1) * d ≤ 2 * 2 ^ (d - 1) * (2 * (d - 1)) :=
        Nat.mul_le_mul_left _ hd2
      have h2 : 2 * 2 ^ (d - 1) * (2 * (d - 1)) = 4 * (2 ^ (d - 1) * (d - 1)) := by
        calc 2 * 2 ^ (d - 1) * (2 * (d - 1))
            = 2 * (2 * (2 ^ (d - 1) * (d - 1))) := by
                rw [Nat.mul_assoc 2, Nat.mul_comm (2 ^ (d - 1)) (2 * (d - 1)),
                    Nat.mul_assoc 2 (d - 1), Nat.mul_comm (d - 1)]
          _ = 4 * (2 ^ (d - 1) * (d - 1)) := by rw [← Nat.mul_assoc]
      omega
    have hUnb : IsUnbounded (fun d => 2 ^ d) := by
      intro M; refine ⟨M, fun d hd => ?_⟩
      have hLe : ∀ k, k ≤ 2 ^ k := by
        intro k; induction k with
        | zero => decide
        | succ m ihm => rw [Nat.pow_succ]; have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      exact Nat.le_trans hd (hLe d)
    have hSup := theorem_omega_u_log_u_implies_superlinear _ _ hUnb hOm
    exact ⟨hOm, hSup, theorem_superlinear_not_linear_upper _ _ hSup⟩
  · have hOm : IsOmegaULogU (fun n => (n * ((n - 1) / (natLog2 n + 4))) / 2) (fun n => n) := by
      refine ⟨4, 1024, by decide, ?_⟩
      intro n hn
      dsimp only
      have hLogGe10 : 10 ≤ natLog2 n := by
        have h1 := natLog2_mono hn
        rw [show (1024 : Nat) = 2 ^ 10 by decide, natLog2_pow2] at h1; exact h1
      have hExpSq : ∀ k, 10 ≤ k → 4 * (k + 4) * (k + 4) ≤ 2 ^ k := by
        intro k hk
        have hBase : ∀ m, 4 * (m + 10 + 4) * (m + 10 + 4) ≤ 2 ^ (m + 10) := by
          intro m; induction m with
          | zero => decide
          | succ j ih =>
            rw [Nat.succ_add, Nat.pow_succ]
            have hStep : 4 * (j + 1 + 10 + 4) * (j + 1 + 10 + 4) ≤ (4 * (j + 10 + 4) * (j + 10 + 4)) * 2 := by
              have h1 : (j + 15) * (j + 15) ≤ 2 * ((j + 14) * (j + 14)) := by
                have hA : (j + 15) * (j + 15) = j * j + 30 * j + 225 := by
                  simp only [Nat.add_mul, Nat.mul_add]; omega
                have hB : (j + 14) * (j + 14) = j * j + 28 * j + 196 := by
                  simp only [Nat.add_mul, Nat.mul_add]; omega
                rw [hA, hB]; omega
              have h2 : j + 1 + 10 + 4 = j + 15 := by omega
              have h3 : j + 10 + 4 = j + 14 := by omega
              calc 4 * (j + 1 + 10 + 4) * (j + 1 + 10 + 4)
                  = 4 * ((j + 15) * (j + 15)) := by rw [h2, Nat.mul_assoc]
                _ ≤ 4 * (2 * ((j + 14) * (j + 14))) := Nat.mul_le_mul_left 4 h1
                _ = (4 * (j + 10 + 4) * (j + 10 + 4)) * 2 := by
                    rw [h3, Nat.mul_assoc 4, Nat.mul_comm 2 ((j + 14) * (j + 14)), ← Nat.mul_assoc 4]
            exact Nat.le_trans hStep (Nat.mul_le_mul_right 2 ih)
        have hkEq : k - 10 + 10 = k := by omega
        rw [← hkEq]; exact hBase (k - 10)
      have hPowLe := (pow2_natLog2_bounds (by omega : 1 ≤ n)).1
      have hSqLe : 4 * (natLog2 n + 4) * (natLog2 n + 4) ≤ n :=
        Nat.le_trans (hExpSq (natLog2 n) hLogGe10) hPowLe
      have hDivGe : 2 * natLog2 n ≤ (n - 1) / (natLog2 n + 4) := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < natLog2 n + 4)).mpr ?_
        have h1 : 2 * natLog2 n * (natLog2 n + 4) + 1 ≤ 4 * (natLog2 n + 4) * (natLog2 n + 4) := by
          have hA : 2 * natLog2 n ≤ 3 * (natLog2 n + 4) := by omega
          have hB := Nat.mul_le_mul_right (natLog2 n + 4) hA
          have hC : 4 * (natLog2 n + 4) * (natLog2 n + 4) = 3 * (natLog2 n + 4) * (natLog2 n + 4) + (natLog2 n + 4) * (natLog2 n + 4) := by
            rw [Nat.succ_mul 3, Nat.add_mul]
          have hD : 1 ≤ (natLog2 n + 4) * (natLog2 n + 4) := Nat.mul_pos (by omega) (by omega)
          omega
        omega
      have hMul : n * (2 * natLog2 n) ≤ n * ((n - 1) / (natLog2 n + 4)) :=
        Nat.mul_le_mul_left n hDivGe
      have hMul2 : 2 * (n * natLog2 n) ≤ n * ((n - 1) / (natLog2 n + 4)) := by
        rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (natLog2 n) 2]; exact hMul
      omega
    have hUnb : IsUnbounded (fun n => n) := fun M => ⟨M, fun _ h => h⟩
    have hSup := theorem_omega_u_log_u_implies_superlinear _ _ hUnb hOm
    exact ⟨hOm, hSup, theorem_superlinear_not_linear_upper _ _ hSup⟩


-- =============================================================================
-- SECTION 5: `10` Pure-Kernel `by decide +kernel` `∅`-Postulate Witnesses
--            & Section 6 Grand Master Capstone
-- =============================================================================

/-- Witness 1 (`∅` postulates): `WordRAM w` PR-#10 anti-vacuity (`0`-step = `none`, `1`-step input-blind, exact `maskW`). -/
def checkW1WordRAMAntiVacuity : Bool :=
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 2 3 3)) 0 == none) &&
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 2 3 3)) 1 == none) &&
  (runWordRAM 8 [.HALT 0] (initWordState 8 [99, 77]) 1 == some 0) &&
  (maskW 4 23 == 7) && (maskW 8 256 == 0)

theorem witness_1_wordram_anti_vacuity_kernel :
    checkW1WordRAMAntiVacuity = true := by decide +kernel

/-- Witness 2 (`∅` postulates): Exact bit-reversal `a_u < b_u < a_{u+1}` interleaving across ALL levels of `L = 4` (`m = 16`). -/
def checkW2BitRevInterleavingL4 : Bool :=
  (List.range 4).all (fun ell =>
    let h := 4 - 1 - ell
    let half := 2 ^ h
    (List.range (2 ^ ell)).all (fun q =>
      let base := q * (2 * half)
      (List.range half).all (fun u =>
        let au := bitRev 4 (base + bitRev h u)
        let bu := bitRev 4 (base + half + bitRev h u)
        decide (au < bu) &&
        (if u + 1 < half then decide (bu < bitRev 4 (base + bitRev h (u + 1))) else true))))

theorem witness_2_bitrev_interleaving_L4_kernel :
    checkW2BitRevInterleavingL4 = true := by decide +kernel

/-- Witness 3 (`∅` postulates): Exact LCA split uniqueness across ALL `120` ordered pairs `0 ≤ s < t < 16` (`L = 4`). -/
def checkW3LCADisjointL4 : Bool :=
  (List.range 16).all (fun t =>
    (List.range t).all (fun s =>
      finSum 4 (fun ell => finSum (2 ^ ell) (fun q => if inNodeSplit 4 ell q s t then 1 else 0)) == 1))

theorem witness_3_info_transfer_lca_disjoint_L4_kernel :
    checkW3LCADisjointL4 = true := by decide +kernel

/-- Witness 4 (`∅` postulates): Concrete Pătrașcu–Demaine `m * L / 2` cell-probe table (`L = 4, 8, 12`)
    and Tree-Addressing Barrier linear absorption ratios! -/
def checkW4PDTableAndAbsorption : Bool :=
  (natLog2 16 == 4) && (natLog2 256 == 8) && (natLog2 4096 == 12) &&
  (16 * 4 / 2 == 32) && (256 * 8 / 2 == 1024) && (4096 * 12 / 2 == 24576) &&
  (encodeShortList 4 [2, 1, 3] == 75) && (encodeShortList 4 [2, 1, 3] + 1 < 4 ^ 4)

theorem witness_4_pd_lb_concrete_table_kernel :
    checkW4PDTableAndAbsorption = true := by decide +kernel

/-- Witness 5 (`∅` postulates): Exact Thompson-`F` conjugation `conjBridge k = (-v); lift^2(S); v`
    acting as exact `id` on `[1..k+1]` and `t + 1` on `[k+2..k+7]` across `k = 0..5`! -/
def checkW5ThompsonFConj : Bool :=
  (List.range 6).all (fun k =>
    (List.range (k + 7)).all (fun j =>
      let t := j + 1
      let y := conjBridge k (Dyad.ofNat t)
      let exp := if t ≤ k + 1 then Dyad.ofNat t else Dyad.ofNat (t + 1)
      Dyad.eqvBool y exp))

theorem witness_5_thompson_f_conj_X_k_plus_2_kernel :
    checkW5ThompsonFConj = true := by decide +kernel

/-- Witness 6 (`∅` postulates): Exact `WordDAG(F)` Dynamic Prefix Sums (`n = 4`, `m = 6` signed updates, `B = 16`)
    matching `exactSignedPrefixSum` on ALL query slots `j = 0..3`! -/
def sampleWordDAGUpdates : List (Nat × Bool) :=
  [(0, true), (2, true), (1, false), (0, true), (3, false), (2, false)]

def checkW6WordDAGDynamicPrefixSums : Bool :=
  let B := 16
  (List.range 4).all (fun j =>
    let q := B * j + B / 2 + 2
    let res := applyWordDAGUpdates B sampleWordDAGUpdates (Dyad.ofNat q)
    let exp := Dyad.ofInt ((q : Int) + exactSignedPrefixSum j sampleWordDAGUpdates)
    Dyad.eqvBool res exp)

theorem witness_6_thompson_f_dynamic_prefix_sums_kernel :
    checkW6WordDAGDynamicPrefixSums = true := by decide +kernel

/-- Witness 7 (`∅` postulates): Exact `K`-combinator `LA` cancellation `((-v); S; lift(v); X)(t) ≈ t`
    across `k = 0..6` and half-integer points `t = 1, 3/2, 2, ..., 8`! -/
def checkW7KCombinatorCancellation : Bool :=
  (List.range 7).all (fun k =>
    (List.range 15).all (fun j =>
      let d : Dyad := ⟨(j + 2 : Int), 1⟩  -- `(j + 2) / 2 ∈ [1, 8]`
      Dyad.eqvBool (kCombinatorWire k d) d))

theorem witness_7_k_combinator_la_cancellation_kernel :
    checkW7KCombinatorCancellation = true := by decide +kernel

/-- Witness 8 (`∅` postulates): Exact degree-3 Moore ball counts (`binBallNodes`) & `Ω(log n)` depth floor! -/
def checkW8MooreBallAndDepth : Bool :=
  let adj : Nat → Nat × Nat := fun v => (2 * v + 1, 2 * v + 2)
  ((binBallNodes adj [0] 0).length == 1) &&
  ((binBallNodes adj [0] 1).length == 3) &&
  ((binBallNodes adj [0] 2).length == 7) &&
  ((binBallNodes adj [0] 3).length == 15) &&
  ((binBallNodes adj [0] 4).length == 31) &&
  (natLog2 64 == 6)

theorem witness_8_degree3_moore_and_tree_barrier_kernel :
    checkW8MooreBallAndDepth = true := by decide +kernel

/-- Witness 9 (`∅` postulates): Concrete `HistOblivPointerW1` `Ω(u log u)` & `OneTapeW1` `Ω(u^2 / log u)`
    lower-bound tables verified directly in Lean's kernel! -/
def checkW9PointerAndOneTapeBounds : Bool :=
  -- Pointer LB `(2^(d-1)) * (d-1)` vs `2^d` at `d = 4, 8, 12`:
  (2 ^ 3 * 3 == 24) && (2 ^ 7 * 7 == 896) && (2 ^ 11 * 11 == 22528) &&
  -- OneTape LB `n * ((n - 1) / (natLog2 n + 4)) / 2` at `n = 64, 256, 1024`:
  (64 * (63 / (natLog2 64 + 4)) / 2 == 192) &&
  (256 * (255 / (natLog2 256 + 4)) / 2 == 2688) &&
  (1024 * (1023 / (natLog2 1024 + 4)) / 2 == 37376)

theorem witness_9_pointer_and_onetape_superlinear_gap_kernel :
    checkW9PointerAndOneTapeBounds = true := by decide +kernel

/-- Witness 10 (`∅` postulates): Live kernel execution of concrete `W1` `WordRAM` bytecode `progW1MirrorMatch`
    on `MirrorMatch` (`n = 4` and `n = 8`, both matching and mismatching pairs, `w = 8`), verifying
    exact `O(u)` linear step budgets (`≤ 9 * n + 10`)! -/
def checkW10W1MirrorMatchBytecode : Bool :=
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 4 11 11)) 46 == some 1) &&
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 4 11 9))  46 == some 0) &&
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 8 173 173)) 82 == some 1) &&
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 8 173 172)) 82 == some 0) &&
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 8 173 45))  82 == some 0) &&
  (runWordRAM 8 progW1MirrorMatch (initWordState 8 (encMirrorW1 4 0 0))   46 == some 1)

theorem witness_10_w1_linear_stream_bytecode_exec_kernel :
    checkW10W1MirrorMatchBytecode = true := by decide +kernel

-- =============================================================================
-- SECTION 6: GRAND MASTER CAPSTONE (`track73h1_boss2_w1_ram_superlinear_probe_master`)
-- =============================================================================

/-- **SPRINT 73 TRACK `73H1` GRAND MASTER CAPSTONE**:
    Unites all six zero-choice pillars of our Major `v5.0` Boss-2 investigation:
    1. PR-#10-proof `WordRAM w` anti-vacuity & `probes ≤ steps`;
    2. First-principles unconditional Pătrașcu–Demaine `Ω(m log m)` Dynamic Prefix-Sum Cell-Probe LB;
    3. Exact Thompson-`F` `WordDAG(F)` conjugation (`conjBridge k`) & `O(1)`-op Dynamic Prefix Sums;
    4. Exact Closed-UTLC Triple Barrier (`FixesGeOne` closure, `K`-combinator `LA` cancellation,
       degree-3 Moore locality covering trees/DAGs/`λ_pos`, and PD linear absorption);
    5. Unconditional `Ω(u log u)` (`HistOblivPointerW1`) & `Ω(u^2 / log u)` (`OneTapeW1`)
       lower bounds strictly separated from concrete `W1` `O(u)` bytecode (`progW1MirrorMatch`);
    6. All `10` pure-kernel `∅`-postulate witnesses! -/
theorem track73h1_boss2_w1_ram_superlinear_probe_master :
    -- 1. PR-#10 WordRAM anti-vacuity
    (∀ w p s, runWordRAM w p s 0 = none) ∧
    (∀ w p inp out, runWordRAM w p (initWordState w inp) 1 = some out → out = 0) ∧
    -- 2. First-principles unconditional Patrascu-Demaine Omega(m log m) cell-probe LB
    (∀ L a w, 1 ≤ L → 1 ≤ a → 1 ≤ w →
      ∀ DS : DynamicPrefixSumCellProbeDS L a w (2 * (a + w) + 2),
      ∃ Δ, (∀ t, t < 2 ^ L → Δ t < 2 ^ (2 * (a + w) + 2)) ∧
        2 ^ L * L ≤ 2 * (runCPSeq DS.opTree Δ (2 ^ L)).2.2.2.length) ∧
    -- 3. Thompson-F WordDAG(F) conjugation exactness
    (∀ k x, (Dyad.le x (Dyad.ofNat (k + 1)) → Dyad.eqv (conjBridge k x) x) ∧
            (Dyad.le (Dyad.ofNat (k + 2)) x → Dyad.eqv (conjBridge k x) (Dyad.addInt x 1))) ∧
    -- 4. Closed-UTLC Triple Barrier: FixesGeOne closure, K-cancellation, Moore bound, PD absorption
    (∀ k f, FixesGeOne f → FixesGeOne (fun x => fBridgeBF (fRaise0 k) (f (fInvBridgeBF (fNegRaise0 k) x)))) ∧
    (∀ k, FixesGeOne (kCombinatorWire k)) ∧
    (∀ adj root n d, (∀ i, i < n → ∃ v ∈ binBallNodes adj [root] d, v = i) → n ≤ 2 ^ (d + 1) - 1 ∧ natLog2 n ≤ d) ∧
    -- 5. Unconditional Omega(u log u) PointerW1 & Omega(u^2 / log u) OneTapeW1 vs W1 O(u) separation
    (∀ adj root d, 2 ≤ d → ∀ (prog : Nat → PtrProg) (t : Nat → Nat),
      (∀ i, i < 2 ^ d → runPtr adj root (prog i) { pc := 0, cur := root, halted := none } (t i) = some i) →
      2 ^ (d - 1) * (d - 1) ≤ finSum (2 ^ d) t) ∧
    (∀ Q W (M : OneTapeMachine Q W) n K T,
      1 ≤ n → 2 ≤ Q * W → 1 ≤ K → Q * W ≤ 2 ^ K →
      (∀ x y, x < 2 ^ n → y < 2 ^ n → ∀ f, T ≤ f →
        runOT M f (initOT (mirrorTape n x y)) = some (if x == y then 1 else 0)) →
      n * ((n - 1) / K) ≤ 2 * T) ∧
    (∀ n x y w, x < 2 ^ n → y < 2 ^ n → 3 * n + 2 < 2 ^ w →
      ∃ t, t ≤ 9 * n + 10 ∧
        runWordRAM w progW1MirrorMatch (initWordState w (encMirrorW1 n x y)) t =
          some (if x == y then 1 else 0)) ∧
    -- 6. All 10 pure-kernel witnesses
    (checkW1WordRAMAntiVacuity = true ∧ checkW2BitRevInterleavingL4 = true ∧
     checkW3LCADisjointL4 = true ∧ checkW4PDTableAndAbsorption = true ∧
     checkW5ThompsonFConj = true ∧ checkW6WordDAGDynamicPrefixSums = true ∧
     checkW7KCombinatorCancellation = true ∧ checkW8MooreBallAndDepth = true ∧
     checkW9PointerAndOneTapeBounds = true ∧ checkW10W1MirrorMatchBytecode = true) :=
  ⟨theorem_wordRAM_zero_step_decides_nothing,
   theorem_wordRAM_one_step_input_blind,
   theorem_patrascu_demaine_omega_m_log_m_cell_probe_lb,
   theorem_conjBridge_eq_X_shift,
   theorem_fixesGeOne_closed_under_la_conj,
   theorem_k_combinator_la_cancels_on_ge1,
   theorem_degree3_worst_case_depth_ge_log2,
   theorem_pointer_w1_unconditional_omega_u_log_u,
   fun _ _ M n K T hn hD hK hDK hDec => theorem_onetape_w1_unconditional_omega_u2_over_log_u M n K T hn hD hK hDK hDec,
   theorem_progW1MirrorMatch_linear_steps,
   ⟨witness_1_wordram_anti_vacuity_kernel, witness_2_bitrev_interleaving_L4_kernel,
    witness_3_info_transfer_lca_disjoint_L4_kernel, witness_4_pd_lb_concrete_table_kernel,
    witness_5_thompson_f_conj_X_k_plus_2_kernel, witness_6_thompson_f_dynamic_prefix_sums_kernel,
    witness_7_k_combinator_la_cancellation_kernel, witness_8_degree3_moore_and_tree_barrier_kernel,
    witness_9_pointer_and_onetape_superlinear_gap_kernel, witness_10_w1_linear_stream_bytecode_exec_kernel⟩⟩

end S8S10.Boss2W1RAMLowerBoundAnalysis

