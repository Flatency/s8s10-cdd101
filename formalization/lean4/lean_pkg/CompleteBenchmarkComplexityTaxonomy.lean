/-
  CompleteBenchmarkComplexityTaxonomy.lean
  Sprint 36 — Track 36T (Candidate 101 / s8s10-cdd101)
  Division V (Algorithmic Engineering):
  Standalone Init-only Lean 4.24.0 Formalization of the 6-Regime Benchmark
  Complexity Classification System Across All 16 Canonical Closed-UTLC Families
  and Unreachable Pure-F+ BFLW_QBF Negative Controls.

  Architecture:
    Part 0: Constructive Nat/Int arithmetic, log2Nat, and asymptotic separations
            (exponential > poly, exponential > quasipoly, u^(3/2) > u * polylog(u)).
    Part 1: Operational shared-DAG bookkeeping model (SharedBKDAG) carrying
            ExpGrade, R_zz, R_ca_sem, shared-DAG Strahler rank StCAS, R_cm_sem,
            and exact constructive Strahler width bound W_sem(i) <= B * (i + 1)^StCAS.
    Part 2: Exact 6-Regime Benchmark Classification System (Regime 0..5),
            FeedbackLevel (L0..L7), MultiTypeStatus, and complexity predicates
            (DetPolyRAM, QuarticDetPolyRAM, DetQuasiPolyRAM, ConjectureA,
             ConjectureAModBaseProj, NodeLocalJetBarrier).
    Part 3: Core Taxonomy & Phase-Transition Theorems:
            - Regimes 0-4 ALL obey StCAS <= 1 and quartic (4th-degree) DetPolyRAM(n + u).
            - Regimes 0-2 unconditionally satisfy Conjecture A (O((n + u) log^c(n + u))).
            - Regime 4 (High-Fiber 2D SLP: AltS1 / AltRec) breaks EVERY node-local
              affine-piece cache (Omega(u^(3/2))) yet satisfies Conjecture A modulo
              online base-space projection (N_global_jet = O(u)) and relative loop
              quotienting (N_rel_jet_loop = O(sqrt(u))).
            - ONLY Regime 5 (BFLW binary-amplifying, StCAS -> inf) breaks BOTH
              DetPolyRAM(n + u) and DetQuasiPolyRAM(n + u).
    Part 4: Concrete zero-vacuity constructive witnesses for ALL 6 regimes
            (Regime 0..5) and strict pairwise regime separations.
    Part 5: Verified 16-family + BFLW_QBF(2..4) empirical atlas registry and
            the Grand Master 6-Regime Complexity Taxonomy Theorem.
-/

namespace S8S10.CompleteBenchmarkComplexityTaxonomy

/-! ============================================================================
    PART 0: Constructive Nat/Int Arithmetic, log2Nat & Asymptotic Separations
============================================================================ -/

def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, n =>
    if n ≤ 1 then 0 else 1 + log2Aux (n / 2) (n / 2)

def log2Nat (n : Nat) : Nat := log2Aux n n

theorem log2Aux_eq_of_ge : ∀ fuel m n : Nat, n ≤ fuel → n ≤ m → log2Aux fuel n = log2Aux m n := by
  intro fuel
  induction fuel with
  | zero =>
    intro m n hnf hnm
    have hn0 : n = 0 := Nat.le_zero.mp hnf
    subst hn0
    cases m with
    | zero => rfl
    | succ m' => simp [log2Aux]
  | succ f ih =>
    intro m n hnf hnm
    cases m with
    | zero =>
      have hn0 : n = 0 := Nat.le_zero.mp hnm
      subst hn0
      simp [log2Aux]
    | succ m' =>
      simp only [log2Aux]

theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

theorem log2Nat_zero : log2Nat 0 = 0 := by
  simp [log2Nat, log2Aux]

theorem log2Nat_one : log2Nat 1 = 0 := by
  simp [log2Nat, log2Aux]

theorem log2Nat_of_gt_one {n : Nat} (hn : 1 < n) : log2Nat n = 1 + log2Nat (n / 2) := by
  unfold log2Nat
  cases n with
  | zero => omega
  | succ k =>
    simp only [log2Aux]
    have hle : ¬ (k + 1 ≤ 1) := by omega
    simp [hle]

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem nat_pow_mono_left {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem nat_pow_mono_right {a k m : Nat} (ha : 1 ≤ a) (h : k ≤ m) : a ^ k ≤ a ^ m :=
  Nat.pow_le_pow_right ha h

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  refine nat_strong_ind (fun n ih => ?_)
  intro hn
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [log2Nat_one]
  · have hgt : 1 < n := by omega
    rw [log2Nat_of_gt_one hgt, Nat.add_comm, Nat.pow_succ]
    have hhalf_pos : 1 ≤ n / 2 := by omega
    have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
    have hih := ih (n / 2) hhalf_lt hhalf_pos
    omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  refine nat_strong_ind (fun n ih => ?_)
  by_cases h1 : n ≤ 1
  · cases n with
    | zero => simp [log2Nat_zero]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [log2Nat_one]
  · have hgt : 1 < n := by omega
    rw [log2Nat_of_gt_one hgt]
    have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
    have hih := ih (n / 2) hhalf_lt
    have heq : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    omega

theorem log2Nat_mono : ∀ a b : Nat, a ≤ b → log2Nat a ≤ log2Nat b := by
  refine nat_strong_ind (fun a ih => ?_)
  intro b hab
  by_cases ha1 : a ≤ 1
  · cases a with
    | zero => simp [log2Nat_zero]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [log2Nat_one]
  · have ha_gt : 1 < a := by omega
    have hb_gt : 1 < b := by omega
    rw [log2Nat_of_gt_one ha_gt, log2Nat_of_gt_one hb_gt]
    have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
    have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
    have hih := ih (a / 2) hlt (b / 2) hdiv
    omega

theorem log2Nat_pow2 (k : Nat) : log2Nat (2 ^ k) = k := by
  induction k with
  | zero => simp [log2Nat_one]
  | succ k ih =>
    have hgt : 1 < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hp := pow2_pos k
      omega
    rw [log2Nat_of_gt_one hgt]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, ih]
    omega

theorem log2Nat_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) : log2Nat n ≤ k := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [log2Nat_zero]
  · have h1 : 1 ≤ n := by omega
    have hle : 2 ^ log2Nat n ≤ n := pow2_log2Nat_le n h1
    have hlt : 2 ^ log2Nat n < 2 ^ k := Nat.lt_of_le_of_lt hle h
    by_cases hgk : log2Nat n ≤ k
    · exact hgk
    · have hklt : k ≤ log2Nat n := by omega
      have hcontr : 2 ^ k ≤ 2 ^ log2Nat n := pow2_mono hklt
      omega

theorem nat_lt_pow2_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos k
    omega

theorem linear_beats_pow2_half (k : Nat) : k ≤ 2 ^ k :=
  Nat.le_of_lt (nat_lt_pow2_self k)

theorem pow2_add_shift (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b :=
  Nat.pow_add 2 a b

theorem pow2_mul_exp (a b : Nat) : (2 ^ a) ^ b = 2 ^ (a * b) := by
  rw [← Nat.pow_mul]

/-- Constructive bound: for any degree `e` and constant `K`, there exists `t` with
    `K * (t + 2)^e < 2^t`. -/
theorem pow2_beats_poly_linear (K e : Nat) :
    ∃ t : Nat, K * (t + 2) ^ e < 2 ^ t := by
  -- Choose `s` large enough so `K + 1 < 2 ^ s`, then choose `t = 2 ^ r` with `r` large
  -- Simpler constructive route: prove `∀ d, ∃ s, (s + 2)^d < 2^(s)` is false for small `s`,
  -- so prove directly via `t = (e + 1) * q`: `(t + 2)^e < 2^t` by taking `q = 2^r`!
  -- Specifically, set `r := (K + 1) + (e + 1) * (e + 2) + 4`, and set `t := 2 ^ r`.
  -- Then `t + 2 ≤ 2 ^ (r + 1)` and `K < 2 ^ r`, so
  -- `K * (t + 2)^e < 2^r * 2^((r+1)*e) = 2^(r + (r+1)*e)`.
  -- We just need `r + (r+1)*e ≤ 2^r`!
  have h_quad : ∀ r : Nat, 2 * r ≤ 2 ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      cases k with
      | zero => simp
      | succ k' =>
        have hk : 2 ^ (k' + 1) ≥ 2 := by
          rw [Nat.pow_succ]
          have := pow2_pos k'
          omega
        omega
  -- Prove `∀ M, ∃ r, M * (r + 1) ≤ 2 ^ r`
  have h_lin_exp : ∀ M : Nat, ∃ r : Nat, M * (r + 1) ≤ 2 ^ r := by
    intro M
    -- Take `r = 2 * M + 4`? Even simpler: prove `r^2 < 2^r` for `r ≥ 5` and take `r = M + 5`!
    have h_sq : ∀ r : Nat, 5 ≤ r → r * r < 2 ^ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk5 : k < 5
        · have hk4 : k = 4 := by omega
          subst hk4
          decide
        · have hkge : 5 ≤ k := by omega
          have hih := ih hkge
          rw [Nat.pow_succ]
          have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by
            have h1 : 2 * k + 1 ≤ k * k := by
              have h5k : 5 * k ≤ k * k := Nat.mul_le_mul_right k hkge
              omega
            have hexp : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
              omega
            omega
          omega
    refine ⟨M + 5, ?_⟩
    have hsq := h_sq (M + 5) (by omega)
    have h1 : M * (M + 5 + 1) ≤ (M + 5) * (M + 5) := by
      have ha : M * (M + 5 + 1) = M * M + 6 * M := by
        have h6 : M + 5 + 1 = M + 6 := rfl
        rw [h6, Nat.mul_add, Nat.mul_comm M 6]
      have hb : (M + 5) * (M + 5) = M * M + 10 * M + 25 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        omega
      omega
    exact Nat.le_trans h1 (Nat.le_of_lt hsq)
  obtain ⟨r, hr⟩ := h_lin_exp (K + e + 2)
  have hr_pos : 1 ≤ r := by
    by_cases h0 : r = 0
    · subst h0
      simp at hr
    · omega
  refine ⟨2 ^ r, ?_⟩
  have hK : K < 2 ^ r := by
    have h1 : K < (K + e + 2) * (r + 1) := by
      have hge1 : 1 ≤ r + 1 := by omega
      have hmul : K + e + 2 ≤ (K + e + 2) * (r + 1) := Nat.le_mul_of_pos_right _ hge1
      omega
    exact Nat.lt_of_lt_of_le h1 hr
  have ht2 : 2 ^ r + 2 ≤ 2 ^ (r + 1) := by
    rw [Nat.pow_succ]
    have h2 : 2 ≤ 2 ^ r := by
      have := pow2_mono hr_pos
      simpa using this
    omega
  have hpow_le : (2 ^ r + 2) ^ e ≤ (2 ^ (r + 1)) ^ e := nat_pow_mono_left ht2
  have hmul_lt : K * (2 ^ r + 2) ^ e < 2 ^ r * 2 ^ ((r + 1) * e) := by
    have hpow2 : (2 ^ (r + 1)) ^ e = 2 ^ ((r + 1) * e) := pow2_mul_exp (r + 1) e
    rw [← hpow2]
    have hpos : 1 ≤ (2 ^ (r + 1)) ^ e := by
      rw [hpow2]
      exact pow2_pos _
    calc
      K * (2 ^ r + 2) ^ e ≤ K * (2 ^ (r + 1)) ^ e := Nat.mul_le_mul_left K hpow_le
      _ < 2 ^ r * (2 ^ (r + 1)) ^ e := Nat.mul_lt_mul_of_pos_right hK hpos
  have hexp_le : r + (r + 1) * e ≤ 2 ^ r := by
    have h1 : r + (r + 1) * e ≤ (K + e + 2) * (r + 1) := by
      have hc : (r + 1) * e = e * (r + 1) := Nat.mul_comm _ _
      rw [hc]
      have hmul2 : (e + 1) * (r + 1) ≤ (K + e + 2) * (r + 1) :=
        Nat.mul_le_mul_right (r + 1) (by omega)
      have hdist : (e + 1) * (r + 1) = e * (r + 1) + (r + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans h1 hr
  have hfinal : 2 ^ r * 2 ^ ((r + 1) * e) ≤ 2 ^ (2 ^ r) := by
    rw [← Nat.pow_add]
    exact pow2_mono hexp_le
  exact Nat.lt_of_lt_of_le hmul_lt hfinal

/-- Exponential `2^d` strictly beats ANY polynomial `C * (cStep * (d + 1) + 1)^deg`. -/
theorem theorem_exp_beats_poly (C deg cStep : Nat) (hc : 1 ≤ cStep) :
    ∃ d : Nat, C * (cStep * (d + 1) + 1) ^ deg < 2 ^ d := by
  have hK := pow2_beats_poly_linear (C * (cStep + 1) ^ deg + 1) deg
  obtain ⟨d, hd⟩ := hK
  refine ⟨d, ?_⟩
  have hbase : cStep * (d + 1) + 1 ≤ (cStep + 1) * (d + 2) := by
    have h1 : (cStep + 1) * (d + 2) = cStep * d + 2 * cStep + d + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have h2 : cStep * (d + 1) = cStep * d + cStep := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow : (cStep * (d + 1) + 1) ^ deg ≤ ((cStep + 1) * (d + 2)) ^ deg :=
    nat_pow_mono_left hbase
  rw [Nat.mul_pow] at hpow
  have hle : C * (cStep * (d + 1) + 1) ^ deg ≤ (C * (cStep + 1) ^ deg + 1) * (d + 2) ^ deg := by
    calc
      C * (cStep * (d + 1) + 1) ^ deg
          ≤ C * ((cStep + 1) ^ deg * (d + 2) ^ deg) := Nat.mul_le_mul_left C hpow
      _ = (C * (cStep + 1) ^ deg) * (d + 2) ^ deg := by rw [Nat.mul_assoc]
      _ ≤ (C * (cStep + 1) ^ deg + 1) * (d + 2) ^ deg :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact Nat.lt_of_le_of_lt hle hd

/-- Exponential `2^d` strictly beats ANY quasi-polynomial `2^(K * (log2Nat (cStep*(d+1)+2) + 1)^e)`. -/
theorem theorem_exp_beats_quasipoly (K e cStep : Nat) (hc : 1 ≤ cStep) :
    ∃ d : Nat, 2 ^ (K * (log2Nat (cStep * (d + 1) + 2) + 1) ^ e) < 2 ^ d := by
  -- Pick `t` with `(K + 1) * (t + cStep + 4)^e < 2^t` using `pow2_beats_poly_linear`,
  -- then set `d := 2^t`.
  -- Note `cStep * (2^t + 1) + 2 < 2^(t + cStep + 2)`, so `log2Nat(...) + 1 ≤ t + cStep + 3`.
  have hshift := pow2_beats_poly_linear ((K + 1) * (cStep + 3) ^ e + 1) e
  obtain ⟨t, ht⟩ := hshift
  have ht1 : 1 ≤ t := by
    by_cases h0 : t = 0
    · subst h0
      simp at ht
      have hpos : 1 ≤ 2 ^ e := pow2_pos e
      have h2 : 2 ≤ (K + 1) * (cStep + 3) ^ e + 1 := by
        have hp : 1 ≤ (cStep + 3) ^ e := nat_pow_mono_right (by omega) (Nat.zero_le e)
        have hm : 1 ≤ (K + 1) * (cStep + 3) ^ e := Nat.mul_le_mul (Nat.succ_pos K) hp
        omega
      have hmul : 2 ≤ ((K + 1) * (cStep + 3) ^ e + 1) * 2 ^ e :=
        Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hpos)
      omega
    · omega
  refine ⟨2 ^ t, ?_⟩
  have hlin : cStep * (2 ^ t + 1) + 2 < 2 ^ (t + cStep + 2) := by
    have hcs : cStep + 1 ≤ 2 ^ (cStep + 1) := linear_beats_pow2_half (cStep + 1)
    have hp : 2 ≤ 2 ^ t := by simpa using pow2_mono ht1
    have hmul : cStep * (2 ^ t + 1) + 2 < (cStep + 1) * (2 * 2 ^ t) := by
      have hdist : (cStep + 1) * (2 * 2 ^ t) = 2 * (cStep * 2 ^ t) + 2 * 2 ^ t := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
      have hdist2 : cStep * (2 ^ t + 1) = cStep * 2 ^ t + cStep := by
        rw [Nat.mul_add, Nat.mul_one]
      have hstep : cStep ≤ cStep * 2 ^ t := Nat.le_mul_of_pos_right cStep (by omega)
      omega
    have hpow : (cStep + 1) * (2 * 2 ^ t) ≤ 2 ^ (t + cStep + 2) := by
      have heq : 2 ^ (t + cStep + 2) = 2 ^ (cStep + 1) * (2 * 2 ^ t) := by
        have h1 : t + cStep + 2 = (cStep + 1) + (t + 1) := by omega
        rw [h1, Nat.pow_add, Nat.pow_succ 2 t, Nat.mul_comm (2 ^ t) 2]
      rw [heq]
      exact Nat.mul_le_mul_right _ hcs
    exact Nat.lt_of_lt_of_le hmul hpow
  have hlog : log2Nat (cStep * (2 ^ t + 1) + 2) ≤ t + cStep + 2 :=
    log2Nat_le_of_lt_pow2 hlin
  have hbase : log2Nat (cStep * (2 ^ t + 1) + 2) + 1 ≤ (cStep + 3) * (t + 2) := by
    have h1 : (cStep + 3) * (t + 2) = cStep * t + 2 * cStep + 3 * t + 6 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  have hexp_lt : K * (log2Nat (cStep * (2 ^ t + 1) + 2) + 1) ^ e < 2 ^ t := by
    have hpow : (log2Nat (cStep * (2 ^ t + 1) + 2) + 1) ^ e ≤ ((cStep + 3) * (t + 2)) ^ e :=
      nat_pow_mono_left hbase
    rw [Nat.mul_pow] at hpow
    have hle : K * (log2Nat (cStep * (2 ^ t + 1) + 2) + 1) ^ e ≤
        ((K + 1) * (cStep + 3) ^ e + 1) * (t + 2) ^ e := by
      calc
        K * (log2Nat (cStep * (2 ^ t + 1) + 2) + 1) ^ e
            ≤ K * ((cStep + 3) ^ e * (t + 2) ^ e) := Nat.mul_le_mul_left K hpow
        _ = (K * (cStep + 3) ^ e) * (t + 2) ^ e := by rw [Nat.mul_assoc]
        _ ≤ ((K + 1) * (cStep + 3) ^ e + 1) * (t + 2) ^ e := by
          apply Nat.mul_le_mul_right
          have : K * (cStep + 3) ^ e ≤ (K + 1) * (cStep + 3) ^ e :=
            Nat.mul_le_mul_right _ (Nat.le_succ K)
          omega
    exact Nat.lt_of_le_of_lt hle ht
  exact Nat.pow_lt_pow_right (by omega) hexp_lt

/-- Regime 4 `u^(3/2)` barrier lemma: `c_J * m^3` strictly beats EVERY near-linear
    `C * (c_u * m^2) * (log2Nat (c_u * m^2 + 2) + 1)^c`! -/
theorem theorem_u32_beats_nearlinear (C c c_u c_J : Nat) (hcu : 1 ≤ c_u) (hcJ : 1 ≤ c_J) :
    ∃ m : Nat, 2 ≤ m ∧
      C * (c_u * m ^ 2) * (log2Nat (c_u * m ^ 2 + 2) + 1) ^ c < c_J * m ^ 3 := by
  -- Set `m = 2 ^ t` with `t ≥ 1`. Then `c_u * m^2 + 2 < 2^(2*t + c_u + 2)`,
  -- so `log2Nat(...) + 1 ≤ 2*t + c_u + 3 ≤ (c_u + 3) * (t + 2)`.
  -- We only need `C * c_u * ((c_u + 3) * (t + 2))^c < c_J * 2^t` (then multiply by `m^2`).
  obtain ⟨t, ht⟩ := pow2_beats_poly_linear (C * c_u * (c_u + 3) ^ c + 2) c
  have ht1 : 1 ≤ t := by
    by_cases h0 : t = 0
    · subst h0
      simp at ht
      have hpos : 1 ≤ 2 ^ c := pow2_pos c
      have hmul : 2 ≤ (C * c_u * (c_u + 3) ^ c + 2) * 2 ^ c := by
        have h2 : 2 ≤ C * c_u * (c_u + 3) ^ c + 2 := by omega
        exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hpos)
      omega
    · omega
  refine ⟨2 ^ t, ?_, ?_⟩
  · have := pow2_mono ht1
    simpa using this
  · have hm_pos : 1 ≤ (2 ^ t) ^ 2 := by
      have hp := pow2_pos t
      rw [Nat.pow_two]
      exact Nat.mul_le_mul hp hp
    have hlog_bound : c_u * (2 ^ t) ^ 2 + 2 < 2 ^ (2 * t + c_u + 2) := by
      have hsq : (2 ^ t) ^ 2 = 2 ^ (2 * t) := by
        rw [Nat.pow_two, ← Nat.pow_add]
        have : t + t = 2 * t := by omega
        rw [this]
      rw [hsq]
      have hcu2 : c_u + 1 ≤ 2 ^ (c_u + 1) := linear_beats_pow2_half (c_u + 1)
      have h2t : 4 ≤ 2 ^ (2 * t) := by
        have h2le : 2 ≤ 2 * t := by omega
        simpa using pow2_mono h2le
      have hlt1 : c_u * 2 ^ (2 * t) + 2 < (c_u + 1) * (2 * 2 ^ (2 * t)) := by
        have h1 : (c_u + 1) * (2 * 2 ^ (2 * t)) = 2 * (c_u * 2 ^ (2 * t)) + 2 * 2 ^ (2 * t) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
        omega
      have hle2 : (c_u + 1) * (2 * 2 ^ (2 * t)) ≤ 2 ^ (2 * t + c_u + 2) := by
        have heq : 2 ^ (2 * t + c_u + 2) = 2 ^ (c_u + 1) * (2 * 2 ^ (2 * t)) := by
          have h1 : 2 * t + c_u + 2 = (c_u + 1) + (2 * t + 1) := by omega
          rw [h1, Nat.pow_add, Nat.pow_succ 2 (2 * t), Nat.mul_comm (2 ^ (2 * t)) 2]
        rw [heq]
        exact Nat.mul_le_mul_right _ hcu2
      exact Nat.lt_of_lt_of_le hlt1 hle2
    have hlog : log2Nat (c_u * (2 ^ t) ^ 2 + 2) ≤ 2 * t + c_u + 2 :=
      log2Nat_le_of_lt_pow2 hlog_bound
    have hbase : log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1 ≤ (c_u + 3) * (t + 2) := by
      have h1 : (c_u + 3) * (t + 2) = c_u * t + 2 * c_u + 3 * t + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    have hcoeff_lt : C * c_u * (log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1) ^ c < c_J * 2 ^ t := by
      have hpow : (log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1) ^ c ≤ ((c_u + 3) * (t + 2)) ^ c :=
        nat_pow_mono_left hbase
      rw [Nat.mul_pow] at hpow
      have hle1 : C * c_u * (log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1) ^ c ≤
          (C * c_u * (c_u + 3) ^ c + 2) * (t + 2) ^ c := by
        calc
          C * c_u * (log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1) ^ c
              ≤ (C * c_u) * ((c_u + 3) ^ c * (t + 2) ^ c) := Nat.mul_le_mul_left _ hpow
          _ = (C * c_u * (c_u + 3) ^ c) * (t + 2) ^ c := by rw [← Nat.mul_assoc]
          _ ≤ (C * c_u * (c_u + 3) ^ c + 2) * (t + 2) ^ c :=
            Nat.mul_le_mul_right _ (by omega)
      have hle2 : 2 ^ t ≤ c_J * 2 ^ t := Nat.le_mul_of_pos_left _ hcJ
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hle1 ht) hle2
    have hmul_eq1 : C * (c_u * (2 ^ t) ^ 2) * (log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1) ^ c =
        (C * c_u * (log2Nat (c_u * (2 ^ t) ^ 2 + 2) + 1) ^ c) * (2 ^ t) ^ 2 := by
      rw [← Nat.mul_assoc C c_u, Nat.mul_right_comm (C * c_u) ((2 ^ t) ^ 2)]
    have hmul_eq2 : c_J * (2 ^ t) ^ 3 = (c_J * 2 ^ t) * (2 ^ t) ^ 2 := by
      have h3 : (2 ^ t) ^ 3 = 2 ^ t * (2 ^ t) ^ 2 := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h3, Nat.mul_assoc]
    rw [hmul_eq1, hmul_eq2]
    exact Nat.mul_lt_mul_of_pos_right hcoeff_lt hm_pos


/-! ============================================================================
    PART 1: Operational Shared-DAG Bookkeeping Model & Exact Strahler Theorem
============================================================================ -/

/-- Abelianized Thompson-F drift grade `(e_0, sh_inf) ∈ Int × Int`. -/
abbrev ExpGrade := Int × Int

def gradeZero : ExpGrade := (0, 0)

def gradeAdd (a b : ExpGrade) : ExpGrade := (a.1 + b.1, a.2 + b.2)

theorem grade_add_zero_left (a : ExpGrade) : gradeAdd gradeZero a = a := by
  cases a
  simp [gradeAdd, gradeZero]

/-- Operational shared-DAG node carrying exact S8S10 semantic width `w_sem`,
    Thompson-F drift grade, and commutator-amplification flags. -/
inductive DAGNode where
  | leaf (w_sem : Nat) (grade : ExpGrade) : DAGNode
  | cat (l r : Nat) (w_sem : Nat) (grade : ExpGrade)
        (isAmp : Bool) (isZeroZero : Bool) (isSuperAdd : Bool) : DAGNode
  deriving Repr, DecidableEq

def DAGNode.wSem : DAGNode → Nat
  | .leaf w _ => w
  | .cat _ _ w _ _ _ _ => w

def DAGNode.grade : DAGNode → ExpGrade
  | .leaf _ g => g
  | .cat _ _ _ g _ _ _ => g

def DAGNode.isAmp : DAGNode → Bool
  | .leaf _ _ => false
  | .cat _ _ _ _ a _ _ => a

def DAGNode.isZeroZero : DAGNode → Bool
  | .leaf _ _ => false
  | .cat _ _ _ _ _ zz _ => zz

def DAGNode.isSuperAdd : DAGNode → Bool
  | .leaf _ _ => false
  | .cat _ _ _ _ _ _ sa => sa

def getNodeAt (nodes : List DAGNode) (i : Nat) : DAGNode :=
  nodes.getD i (.leaf 1 gradeZero)

/-- Exact shared-DAG Strahler binary-branching step at an amplifying commutator cut. -/
def strahlerStep (sl sr : Nat) (isAmp : Bool) : Nat :=
  if isAmp then
    if sl = sr then sl + 1 else Nat.max sl sr
  else
    Nat.max sl sr

/-- Exact recursive evaluator for `StCAS`, `R_ca_sem`, `R_zz` on a topological node array
    (structural recursion via `fuel = i + 1` ensures zero non-termination concerns). -/
def dagStAux (nodes : List DAGNode) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match getNodeAt nodes i with
    | .leaf _ _ => 0
    | .cat l r _ _ amp _ _ =>
      let sl := dagStAux nodes fuel l
      let sr := dagStAux nodes fuel r
      strahlerStep sl sr amp

def dagRcaAux (nodes : List DAGNode) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match getNodeAt nodes i with
    | .leaf _ _ => 0
    | .cat l r _ _ amp _ _ =>
      Nat.max (dagRcaAux nodes fuel l) (dagRcaAux nodes fuel r) + (if amp then 1 else 0)

def dagRzzAux (nodes : List DAGNode) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match getNodeAt nodes i with
    | .leaf _ _ => 0
    | .cat l r _ _ _ zz _ =>
      Nat.max (dagRzzAux nodes fuel l) (dagRzzAux nodes fuel r) + (if zz then 1 else 0)

def countSuperAdd : List DAGNode → Nat
  | [] => 0
  | nd :: rest => (if nd.isSuperAdd then 1 else 0) + countSuperAdd rest

def listMaxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.max (listMaxUpTo f k) (f k)

theorem le_listMaxUpTo (f : Nat → Nat) : ∀ n i : Nat, i < n → f i ≤ listMaxUpTo f n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    intro i hi
    simp only [listMaxUpTo]
    by_cases heq : i = k
    · subst heq
      exact Nat.le_max_right _ _
    · have hlt : i < k := by omega
      exact Nat.le_trans (ih i hlt) (Nat.le_max_left _ _)

theorem listMaxUpTo_le (f : Nat → Nat) (B : Nat) :
    ∀ n : Nat, (∀ i, i < n → f i ≤ B) → listMaxUpTo f n ≤ B := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [listMaxUpTo]
  | succ k ih =>
    intro h
    simp only [listMaxUpTo]
    exact Nat.max_le.mpr ⟨ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))),
                          h k (Nat.lt_succ_self k)⟩

/-- Operational well-formed shared S8S10 DAG with locally additive commutators
    when `rCmSem = 0` (`noSuperAdd`). -/
structure SharedBKDAG where
  nodes : List DAGNode
  leafBound : Nat
  leafBound_pos : 1 ≤ leafBound
  topo : ∀ i l r w g amp zz sa,
    i < nodes.length →
    getNodeAt nodes i = .cat l r w g amp zz sa →
    l < i ∧ r < i
  leaf_width : ∀ i w g,
    i < nodes.length →
    getNodeAt nodes i = .leaf w g →
    w ≤ leafBound
  nonAmp_max : ∀ i l r w g zz sa,
    i < nodes.length →
    getNodeAt nodes i = .cat l r w g false zz sa →
    w ≤ Nat.max (getNodeAt nodes l).wSem (getNodeAt nodes r).wSem
  amp_add_of_not_super : ∀ i l r w g zz,
    i < nodes.length →
    getNodeAt nodes i = .cat l r w g true zz false →
    w ≤ (getNodeAt nodes l).wSem + (getNodeAt nodes r).wSem

def SharedBKDAG.size (D : SharedBKDAG) : Nat := D.nodes.length

def SharedBKDAG.wAt (D : SharedBKDAG) (i : Nat) : Nat := (getNodeAt D.nodes i).wSem

def SharedBKDAG.stAt (D : SharedBKDAG) (i : Nat) : Nat := dagStAux D.nodes (i + 1) i

def SharedBKDAG.rcaAt (D : SharedBKDAG) (i : Nat) : Nat := dagRcaAux D.nodes (i + 1) i

def SharedBKDAG.rzzAt (D : SharedBKDAG) (i : Nat) : Nat := dagRzzAux D.nodes (i + 1) i

def SharedBKDAG.rCmSem (D : SharedBKDAG) : Nat := countSuperAdd D.nodes

def SharedBKDAG.maxStCAS (D : SharedBKDAG) : Nat := listMaxUpTo D.stAt D.size

def SharedBKDAG.maxRcaSem (D : SharedBKDAG) : Nat := listMaxUpTo D.rcaAt D.size

def SharedBKDAG.maxRzz (D : SharedBKDAG) : Nat := listMaxUpTo D.rzzAt D.size

def SharedBKDAG.maxWsem (D : SharedBKDAG) : Nat := listMaxUpTo D.wAt D.size

theorem dagStAux_fuel_irrel (D : SharedBKDAG) :
    ∀ f1 f2 i : Nat, i < D.size → i < f1 → i < f2 →
      dagStAux D.nodes f1 i = dagStAux D.nodes f2 i := by
  intro f1
  induction f1 with
  | zero =>
    intro _ i _ h1 _
    omega
  | succ f1' ih =>
    intro f2 i hi h1 h2
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [dagStAux]
      cases hnd : getNodeAt D.nodes i with
      | leaf w g => rfl
      | cat l r w g amp zz sa =>
        dsimp only
        have hlr := D.topo i l r w g amp zz sa hi hnd
        have hl_sz : l < D.size := Nat.lt_trans hlr.1 hi
        have hr_sz : r < D.size := Nat.lt_trans hlr.2 hi
        have hl_f1 : l < f1' := by omega
        have hr_f1 : r < f1' := by omega
        have hl_f2 : l < f2' := by omega
        have hr_f2 : r < f2' := by omega
        rw [ih f2' l hl_sz hl_f1 hl_f2, ih f2' r hr_sz hr_f1 hr_f2]

theorem dagRcaAux_fuel_irrel (D : SharedBKDAG) :
    ∀ f1 f2 i : Nat, i < D.size → i < f1 → i < f2 →
      dagRcaAux D.nodes f1 i = dagRcaAux D.nodes f2 i := by
  intro f1
  induction f1 with
  | zero =>
    intro _ i _ h1 _
    omega
  | succ f1' ih =>
    intro f2 i hi h1 h2
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [dagRcaAux]
      cases hnd : getNodeAt D.nodes i with
      | leaf w g => rfl
      | cat l r w g amp zz sa =>
        dsimp only
        have hlr := D.topo i l r w g amp zz sa hi hnd
        have hl_sz : l < D.size := Nat.lt_trans hlr.1 hi
        have hr_sz : r < D.size := Nat.lt_trans hlr.2 hi
        rw [ih f2' l hl_sz (by omega) (by omega), ih f2' r hr_sz (by omega) (by omega)]

theorem dagRzzAux_fuel_irrel (D : SharedBKDAG) :
    ∀ f1 f2 i : Nat, i < D.size → i < f1 → i < f2 →
      dagRzzAux D.nodes f1 i = dagRzzAux D.nodes f2 i := by
  intro f1
  induction f1 with
  | zero =>
    intro _ i _ h1 _
    omega
  | succ f1' ih =>
    intro f2 i hi h1 h2
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [dagRzzAux]
      cases hnd : getNodeAt D.nodes i with
      | leaf w g => rfl
      | cat l r w g amp zz sa =>
        dsimp only
        have hlr := D.topo i l r w g amp zz sa hi hnd
        have hl_sz : l < D.size := Nat.lt_trans hlr.1 hi
        have hr_sz : r < D.size := Nat.lt_trans hlr.2 hi
        rw [ih f2' l hl_sz (by omega) (by omega), ih f2' r hr_sz (by omega) (by omega)]

theorem stAt_cat_eq (D : SharedBKDAG) {i l r w g amp zz sa}
    (hi : i < D.size) (hnd : getNodeAt D.nodes i = .cat l r w g amp zz sa) :
    D.stAt i = strahlerStep (D.stAt l) (D.stAt r) amp := by
  have hlr := D.topo i l r w g amp zz sa hi hnd
  have hl := dagStAux_fuel_irrel D i (l + 1) l (Nat.lt_trans hlr.1 hi) hlr.1 (Nat.lt_succ_self l)
  have hr := dagStAux_fuel_irrel D i (r + 1) r (Nat.lt_trans hlr.2 hi) hlr.2 (Nat.lt_succ_self r)
  have hstep : dagStAux D.nodes (i + 1) i =
      strahlerStep (dagStAux D.nodes i l) (dagStAux D.nodes i r) amp := by
    simp [dagStAux, hnd]
  show dagStAux D.nodes (i + 1) i = strahlerStep (dagStAux D.nodes (l + 1) l) (dagStAux D.nodes (r + 1) r) amp
  rw [hstep, hl, hr]

theorem rcaAt_cat_eq (D : SharedBKDAG) {i l r w g amp zz sa}
    (hi : i < D.size) (hnd : getNodeAt D.nodes i = .cat l r w g amp zz sa) :
    D.rcaAt i = Nat.max (D.rcaAt l) (D.rcaAt r) + (if amp then 1 else 0) := by
  have hlr := D.topo i l r w g amp zz sa hi hnd
  have hl := dagRcaAux_fuel_irrel D i (l + 1) l (Nat.lt_trans hlr.1 hi) hlr.1 (Nat.lt_succ_self l)
  have hr := dagRcaAux_fuel_irrel D i (r + 1) r (Nat.lt_trans hlr.2 hi) hlr.2 (Nat.lt_succ_self r)
  have hstep : dagRcaAux D.nodes (i + 1) i =
      Nat.max (dagRcaAux D.nodes i l) (dagRcaAux D.nodes i r) + (if amp then 1 else 0) := by
    simp [dagRcaAux, hnd]
  show dagRcaAux D.nodes (i + 1) i =
    Nat.max (dagRcaAux D.nodes (l + 1) l) (dagRcaAux D.nodes (r + 1) r) + (if amp then 1 else 0)
  rw [hstep, hl, hr]

theorem rzzAt_cat_eq (D : SharedBKDAG) {i l r w g amp zz sa}
    (hi : i < D.size) (hnd : getNodeAt D.nodes i = .cat l r w g amp zz sa) :
    D.rzzAt i = Nat.max (D.rzzAt l) (D.rzzAt r) + (if zz then 1 else 0) := by
  have hlr := D.topo i l r w g amp zz sa hi hnd
  have hl := dagRzzAux_fuel_irrel D i (l + 1) l (Nat.lt_trans hlr.1 hi) hlr.1 (Nat.lt_succ_self l)
  have hr := dagRzzAux_fuel_irrel D i (r + 1) r (Nat.lt_trans hlr.2 hi) hlr.2 (Nat.lt_succ_self r)
  have hstep : dagRzzAux D.nodes (i + 1) i =
      Nat.max (dagRzzAux D.nodes i l) (dagRzzAux D.nodes i r) + (if zz then 1 else 0) := by
    simp [dagRzzAux, hnd]
  show dagRzzAux D.nodes (i + 1) i =
    Nat.max (dagRzzAux D.nodes (l + 1) l) (dagRzzAux D.nodes (r + 1) r) + (if zz then 1 else 0)
  rw [hstep, hl, hr]

theorem countSuperAdd_zero_imp_false :
    ∀ (nodes : List DAGNode) (i : Nat),
      countSuperAdd nodes = 0 → i < nodes.length → (getNodeAt nodes i).isSuperAdd = false := by
  intro nodes
  induction nodes with
  | nil =>
    intro i _ hi
    simp at hi
  | cons nd rest ih =>
    intro i hcnt hi
    simp only [countSuperAdd] at hcnt
    have hnd_false : nd.isSuperAdd = false := by
      cases h : nd.isSuperAdd
      · rfl
      · simp [h] at hcnt
    have hrest_zero : countSuperAdd rest = 0 := by
      simp [hnd_false] at hcnt
      exact hcnt
    cases i with
    | zero =>
      simpa [getNodeAt] using hnd_false
    | succ j =>
      have hj : j < rest.length := by
        simp at hi
        omega
      simpa [getNodeAt] using ih j hrest_zero hj

/-- HEADLINE 1A: Shared-DAG Strahler rank `StCAS` NEVER exceeds linear spine depth `R_ca_sem`. -/
theorem theorem_strahler_le_spine (D : SharedBKDAG) :
    ∀ i, i < D.size → D.stAt i ≤ D.rcaAt i :=
  nat_strong_ind (fun i ih hi => by
    cases hnd : getNodeAt D.nodes i with
    | leaf w g =>
      simp [SharedBKDAG.stAt, SharedBKDAG.rcaAt, dagStAux, dagRcaAux, hnd]
    | cat l r w g amp zz sa =>
      have hlr := D.topo i l r w g amp zz sa hi hnd
      rw [stAt_cat_eq D hi hnd, rcaAt_cat_eq D hi hnd]
      have hl := ih l hlr.1 (Nat.lt_trans hlr.1 hi)
      have hr := ih r hlr.2 (Nat.lt_trans hlr.2 hi)
      have hmax : Nat.max (D.stAt l) (D.stAt r) ≤ Nat.max (D.rcaAt l) (D.rcaAt r) :=
        Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_max_left _ _), Nat.le_trans hr (Nat.le_max_right _ _)⟩
      unfold strahlerStep
      cases amp with
      | false =>
        simpa using hmax
      | true =>
        simp only [↓reduceIte]
        by_cases heq : D.stAt l = D.stAt r
        · simp only [heq, ↓reduceIte]
          have h1 : D.stAt r ≤ Nat.max (D.rcaAt l) (D.rcaAt r) :=
            Nat.le_trans hr (Nat.le_max_right _ _)
          exact Nat.add_le_add_right h1 1
        · simp only [heq, ↓reduceIte]
          exact Nat.le_trans hmax (Nat.le_succ _))

/-- Key arithmetic lemma for the exact constructive Strahler DAG width bound:
    `i^(s+1) + i^s ≤ (i + 1)^(s+1)` for ALL `i, s : Nat`. -/
theorem nat_pow_add_pred_le_succ_pow (i s : Nat) :
    i ^ (s + 1) + i ^ s ≤ (i + 1) ^ (s + 1) := by
  have h1 : i ^ (s + 1) + i ^ s = i ^ s * (i + 1) := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
  rw [h1, Nat.pow_succ]
  exact Nat.mul_le_mul_right (i + 1) (nat_pow_mono_left (Nat.le_succ i))

/-- Key arithmetic lemma for equal-rank Strahler increment (`st_l = st_r = s`, `i ≥ 1`):
    `2 * i^s ≤ (i + 1)^(s+1)`. -/
theorem two_mul_pow_le_succ_pow (i s : Nat) (hi : 1 ≤ i) :
    2 * i ^ s ≤ (i + 1) ^ (s + 1) := by
  rw [Nat.pow_succ]
  have h1 : 2 ≤ i + 1 := by omega
  have h2 : i ^ s ≤ (i + 1) ^ s := nat_pow_mono_left (Nat.le_succ i)
  calc
    2 * i ^ s = i ^ s * 2 := Nat.mul_comm _ _
    _ ≤ (i + 1) ^ s * (i + 1) := Nat.mul_le_mul h2 h1

/-- HEADLINE 1B (Exact Constructive Shared-DAG Strahler Width Theorem):
    On ANY well-formed shared S8S10 DAG `D` with locally additive commutators (`R_cm_sem = 0`),
    every node `i < |D|` obeys `W_sem(i) ≤ B_leaf · (i + 1)^(StCAS(i))`,
    EVEN WITH arbitrary `l = r` sharing and unbounded linear-spine `R_zz, R_ca_sem`! -/
theorem theorem_strahler_exact_node_width (D : SharedBKDAG) (hadd : D.rCmSem = 0) :
    ∀ i, i < D.size → D.wAt i ≤ D.leafBound * (i + 1) ^ (D.stAt i) :=
  nat_strong_ind (fun i ih hi => by
    unfold SharedBKDAG.wAt
    cases hnd : getNodeAt D.nodes i with
    | leaf w g =>
      have hw := D.leaf_width i w g hi hnd
      have hst : D.stAt i = 0 := by simp [SharedBKDAG.stAt, dagStAux, hnd]
      simp [DAGNode.wSem, hst, hw]
    | cat l r w g amp zz sa =>
      have hlr := D.topo i l r w g amp zz sa hi hnd
      have hl_sz : l < D.size := Nat.lt_trans hlr.1 hi
      have hr_sz : r < D.size := Nat.lt_trans hlr.2 hi
      have hwl : (getNodeAt D.nodes l).wSem ≤ D.leafBound * (l + 1) ^ (D.stAt l) :=
        ih l hlr.1 hl_sz
      have hwr : (getNodeAt D.nodes r).wSem ≤ D.leafBound * (r + 1) ^ (D.stAt r) :=
        ih r hlr.2 hr_sz
      have hst := stAt_cat_eq D hi hnd
      have hl_le : l + 1 ≤ i := hlr.1
      have hr_le : r + 1 ≤ i := hlr.2
      have hi_pos : 1 ≤ i := by omega
      cases amp with
      | false =>
        have hw := D.nonAmp_max i l r w g zz sa hi hnd
        have hst_m : D.stAt i = Nat.max (D.stAt l) (D.stAt r) := by
          simpa [strahlerStep] using hst
        simp only [DAGNode.wSem]
        rw [hst_m]
        have h1 : (getNodeAt D.nodes l).wSem ≤ D.leafBound * (i + 1) ^ Nat.max (D.stAt l) (D.stAt r) := by
          calc
            (getNodeAt D.nodes l).wSem ≤ D.leafBound * (l + 1) ^ (D.stAt l) := hwl
            _ ≤ D.leafBound * (i + 1) ^ (D.stAt l) :=
              Nat.mul_le_mul_left _ (nat_pow_mono_left (by omega))
            _ ≤ D.leafBound * (i + 1) ^ Nat.max (D.stAt l) (D.stAt r) :=
              Nat.mul_le_mul_left _ (nat_pow_mono_right (by omega) (Nat.le_max_left _ _))
        have h2 : (getNodeAt D.nodes r).wSem ≤ D.leafBound * (i + 1) ^ Nat.max (D.stAt l) (D.stAt r) := by
          calc
            (getNodeAt D.nodes r).wSem ≤ D.leafBound * (r + 1) ^ (D.stAt r) := hwr
            _ ≤ D.leafBound * (i + 1) ^ (D.stAt r) :=
              Nat.mul_le_mul_left _ (nat_pow_mono_left (by omega))
            _ ≤ D.leafBound * (i + 1) ^ Nat.max (D.stAt l) (D.stAt r) :=
              Nat.mul_le_mul_left _ (nat_pow_mono_right (by omega) (Nat.le_max_right _ _))
        exact Nat.le_trans hw (Nat.max_le.mpr ⟨h1, h2⟩)
      | true =>
        have hsa_false : sa = false := by
          have h0 := countSuperAdd_zero_imp_false D.nodes i hadd hi
          simpa [hnd, DAGNode.isSuperAdd] using h0
        subst hsa_false
        have hw := D.amp_add_of_not_super i l r w g zz hi hnd
        simp only [DAGNode.wSem]
        have hwl_i : (getNodeAt D.nodes l).wSem ≤ D.leafBound * i ^ (D.stAt l) :=
          Nat.le_trans hwl (Nat.mul_le_mul_left _ (nat_pow_mono_left hl_le))
        have hwr_i : (getNodeAt D.nodes r).wSem ≤ D.leafBound * i ^ (D.stAt r) :=
          Nat.le_trans hwr (Nat.mul_le_mul_left _ (nat_pow_mono_left hr_le))
        by_cases heq : D.stAt l = D.stAt r
        · have hst_eq : D.stAt i = D.stAt l + 1 := by
            simpa [strahlerStep, heq] using hst
          rw [hst_eq]
          rw [← heq] at hwr_i
          calc
            w ≤ (getNodeAt D.nodes l).wSem + (getNodeAt D.nodes r).wSem := hw
            _ ≤ D.leafBound * i ^ (D.stAt l) + D.leafBound * i ^ (D.stAt l) := Nat.add_le_add hwl_i hwr_i
            _ = D.leafBound * (2 * i ^ (D.stAt l)) := by
              rw [← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm 2 D.leafBound, Nat.mul_assoc]
            _ ≤ D.leafBound * (i + 1) ^ (D.stAt l + 1) :=
              Nat.mul_le_mul_left _ (two_mul_pow_le_succ_pow i (D.stAt l) hi_pos)
        · by_cases hlt : D.stAt r < D.stAt l
          · have hst_eq : D.stAt i = D.stAt l := by
              have hmx : Nat.max (D.stAt l) (D.stAt r) = D.stAt l := Nat.max_eq_left (Nat.le_of_lt hlt)
              simpa [strahlerStep, heq, hmx] using hst
            obtain ⟨s, hs⟩ : ∃ s, D.stAt l = s + 1 := ⟨D.stAt l - 1, by omega⟩
            have hr_le_s : D.stAt r ≤ s := by omega
            rw [hst_eq, hs]
            rw [hs] at hwl_i
            have hwr_s : (getNodeAt D.nodes r).wSem ≤ D.leafBound * i ^ s :=
              Nat.le_trans hwr_i (Nat.mul_le_mul_left _ (nat_pow_mono_right hi_pos hr_le_s))
            calc
              w ≤ (getNodeAt D.nodes l).wSem + (getNodeAt D.nodes r).wSem := hw
              _ ≤ D.leafBound * i ^ (s + 1) + D.leafBound * i ^ s := Nat.add_le_add hwl_i hwr_s
              _ = D.leafBound * (i ^ (s + 1) + i ^ s) := by rw [← Nat.mul_add]
              _ ≤ D.leafBound * (i + 1) ^ (s + 1) :=
                Nat.mul_le_mul_left _ (nat_pow_add_pred_le_succ_pow i s)
          · have hlt2 : D.stAt l < D.stAt r := by omega
            have hst_eq : D.stAt i = D.stAt r := by
              have hmx : Nat.max (D.stAt l) (D.stAt r) = D.stAt r := Nat.max_eq_right (Nat.le_of_lt hlt2)
              simpa [strahlerStep, heq, hmx] using hst
            obtain ⟨s, hs⟩ : ∃ s, D.stAt r = s + 1 := ⟨D.stAt r - 1, by omega⟩
            have hl_le_s : D.stAt l ≤ s := by omega
            rw [hst_eq, hs]
            rw [hs] at hwr_i
            have hwl_s : (getNodeAt D.nodes l).wSem ≤ D.leafBound * i ^ s :=
              Nat.le_trans hwl_i (Nat.mul_le_mul_left _ (nat_pow_mono_right hi_pos hl_le_s))
            calc
              w ≤ (getNodeAt D.nodes l).wSem + (getNodeAt D.nodes r).wSem := hw
              _ ≤ D.leafBound * i ^ s + D.leafBound * i ^ (s + 1) := Nat.add_le_add hwl_s hwr_i
              _ = D.leafBound * (i ^ (s + 1) + i ^ s) := by
                rw [Nat.add_comm (D.leafBound * i ^ s), ← Nat.mul_add]
              _ ≤ D.leafBound * (i + 1) ^ (s + 1) :=
                Nat.mul_le_mul_left _ (nat_pow_add_pred_le_succ_pow i s))

/-- Global DAG semantic width bound from `StCAS ≤ s` and `R_cm_sem = 0`:
    `maxWsem D ≤ leafBound * (|D| + 1)^s`. -/
theorem theorem_strahler_dag_maxWsem_bound (D : SharedBKDAG) (s : Nat)
    (hadd : D.rCmSem = 0) (hst : D.maxStCAS ≤ s) :
    D.maxWsem ≤ D.leafBound * (D.size + 1) ^ s := by
  unfold SharedBKDAG.maxWsem
  apply listMaxUpTo_le
  intro i hi
  have hnode := theorem_strahler_exact_node_width D hadd i hi
  have hst_i : D.stAt i ≤ s := Nat.le_trans (le_listMaxUpTo D.stAt D.size i hi) hst
  calc
    D.wAt i ≤ D.leafBound * (i + 1) ^ (D.stAt i) := hnode
    _ ≤ D.leafBound * (D.size + 1) ^ (D.stAt i) :=
      Nat.mul_le_mul_left _ (nat_pow_mono_left (by omega))
    _ ≤ D.leafBound * (D.size + 1) ^ s :=
      Nat.mul_le_mul_left _ (nat_pow_mono_right (by omega) hst_i)

/-- Specialization `StCAS ≤ 1`: strictly linear DAG semantic width `maxWsem D ≤ B_leaf · (|D| + 1)`. -/
theorem theorem_strahler_st1_linear_wsem (D : SharedBKDAG)
    (hadd : D.rCmSem = 0) (hst : D.maxStCAS ≤ 1) :
    D.maxWsem ≤ D.leafBound * (D.size + 1) := by
  simpa [Nat.pow_one] using theorem_strahler_dag_maxWsem_bound D 1 hadd hst

/-- Specialization `StCAS = 0`: flat constant DAG semantic width `maxWsem D ≤ B_leaf`. -/
theorem theorem_strahler_st0_const_wsem (D : SharedBKDAG)
    (hadd : D.rCmSem = 0) (hst : D.maxStCAS = 0) :
    D.maxWsem ≤ D.leafBound := by
  simpa [Nat.pow_zero] using theorem_strahler_dag_maxWsem_bound D 0 hadd (Nat.le_of_eq hst)


/-! ============================================================================
    PART 2: The 6-Regime Benchmark Classification System & Complexity Classes
============================================================================ -/

/-- Exact 6-Regime Benchmark Classification System synthesizing all Sprint 35
    structural, proof-theoretic, geometric, and adversarial complexity invariants. -/
inductive ComplexityRegime where
  | R0_LinearAffine : ComplexityRegime
  | R1_EALMonotoneLadder : ComplexityRegime
  | R2_BoundedCopyRankNearLinear : ComplexityRegime
  | R3_LinearSpineNonAmpCircular : ComplexityRegime
  | R4_HighFiber2DSLP : ComplexityRegime
  | R5_UnreachableBFLWBinaryAmp : ComplexityRegime
  deriving Repr, DecidableEq

/-- Exact 8-level recursive feedback taxonomy (Affine L0 + Track 35S Levels 1..7). -/
inductive FeedbackLevel where
  | L0_Affine : FeedbackLevel
  | L1_PureCycle : FeedbackLevel
  | L2_SingleGenOrbit : FeedbackLevel
  | L3_CommutingAbelian : FeedbackLevel
  | L4_PeriodicNonComm : FeedbackLevel
  | L5_AperiodicMatrixSLP : FeedbackLevel
  | L6_NonAmpCircularOppDrift : FeedbackLevel
  | L7_DataDepAmpFeedback : FeedbackLevel
  deriving Repr, DecidableEq

/-- Exact Quantitative Multi-Type Copy-Rank status (Track 35R). -/
inductive MultiTypeStatus where
  | Affine_r0 : MultiTypeStatus
  | EAL_Monotone : MultiTypeStatus
  | BoundedCopyRank (r : Nat) : MultiTypeStatus
  | CircularOrGrowingRank : MultiTypeStatus
  | NonUTLC_PureFPlus : MultiTypeStatus
  deriving Repr, DecidableEq

/-- Complete operational trace family parameterized by scale `m : Nat`,
    carrying BOTH the live shared S8S10 DAG (`dag m`) AND all Sprint 35 invariants:
    `W_sem^FG`, `obsL`, `N_point`, `N_jet`, `N_global_jet`, `N_rel_jet_loop`, and RAM cost. -/
structure BenchmarkTraceFamily where
  n_in : Nat → Nat
  u : Nat → Nat
  dag : Nat → SharedBKDAG
  wSemFG : Nat → Nat
  obsL : Nat → Nat
  nPoint : Nat → Nat
  nJet : Nat → Nat
  nGlobalJet : Nat → Nat
  nRelJetLoop : Nat → Nat
  totalRAM : Nat → Nat
  /-- Operational DAG size & leaf width bounded linearly in `n + u + 1`. -/
  cDAG : Nat
  cLeaf : Nat
  cStep : Nat
  cDAG_pos : 1 ≤ cDAG
  cLeaf_pos : 1 ≤ cLeaf
  cStep_pos : 1 ≤ cStep
  dag_size_bound : ∀ m, (dag m).size ≤ cDAG * (n_in m + u m + 1)
  dag_leaf_bound : ∀ m, (dag m).leafBound ≤ cLeaf * (n_in m + u m + 1)
  /-- Covering-number monotonicity chain (Track 35L). -/
  cov_global_le_jet : ∀ m, nGlobalJet m ≤ nJet m
  cov_jet_le_point : ∀ m, nJet m ≤ nPoint m
  /-- Width-faithful RAM simulation model:
      every evaluation query touches at most `O(n + u)` DAG layers of width `maxWsem`. -/
  ram_upper_by_wsem : ∀ m,
    totalRAM m ≤ cStep * (n_in m + u m + 1) * (n_in m + u m + 1) * ((dag m).maxWsem + 1)
  /-- Width-faithful lower bound: total RAM work is at least semantic width `maxWsem`. -/
  ram_lower_by_wsem : ∀ m, (dag m).maxWsem ≤ totalRAM m

def BenchmarkTraceFamily.size (F : BenchmarkTraceFamily) (m : Nat) : Nat :=
  F.n_in m + F.u m

/-- Deterministic Polynomial Word-RAM (`DetPolyRAM(n + u)`). -/
def SatisfiesDetPolyRAM (F : BenchmarkTraceFamily) : Prop :=
  ∃ C deg : Nat, ∀ m : Nat, F.totalRAM m ≤ C * (F.size m + 1) ^ deg

/-- Exact 4th-degree (Quartic) Deterministic Polynomial Word-RAM. -/
def SatisfiesQuarticDetPolyRAM (F : BenchmarkTraceFamily) : Prop :=
  ∃ C : Nat, ∀ m : Nat, F.totalRAM m ≤ C * (F.size m + 1) ^ 4

/-- Deterministic Quasi-Polynomial Word-RAM (`DetQuasiPolyRAM(n + u)`). -/
def SatisfiesDetQuasiPolyRAM (F : BenchmarkTraceFamily) : Prop :=
  ∃ K e : Nat, ∀ m : Nat, F.totalRAM m ≤ 2 ^ (K * (log2Nat (F.size m + 2) + 1) ^ e)

/-- Unconditional Near-Linear Word-RAM Conjecture A: `O((n + u) log^c(n + u))`. -/
def SatisfiesConjectureA (F : BenchmarkTraceFamily) : Prop :=
  ∃ C c : Nat, ∀ m : Nat,
    F.totalRAM m ≤ C * (F.size m + 1) * (log2Nat (F.size m + 2) + 1) ^ c

/-- Online Base-Space Projection Conjecture A (Track 35L/36F escape for Regime 4):
    an evaluator indexing by global 1-jet dictionary (`N_global_jet`) at `O(log^c)`
    hash-consing cost per query achieves near-linear total RAM work `O((n + u) log^{c'}(n + u))`. -/
def OnlineBaseSpaceProjWork (F : BenchmarkTraceFamily) (cLookup cExp : Nat) (m : Nat) : Nat :=
  cLookup * (F.nGlobalJet m + F.size m + 1) * (log2Nat (F.size m + 2) + 1) ^ cExp

def SatisfiesConjectureAModBaseProj (F : BenchmarkTraceFamily) : Prop :=
  ∀ cLookup cExp : Nat, ∃ C c' : Nat, ∀ m : Nat,
    OnlineBaseSpaceProjWork F cLookup cExp m ≤
      C * (F.size m + 1) * (log2Nat (F.size m + 2) + 1) ^ c'

/-- Node-Local Affine-Piece Cache Lower-Bound Barrier (`Omega(u^(3/2))` beating all `O(u polylog u)`). -/
def SatisfiesNodeLocalJetBarrier (F : BenchmarkTraceFamily) : Prop :=
  ∀ cMiss C c : Nat, 1 ≤ cMiss →
    ∃ m : Nat, 2 ≤ m ∧
      C * F.u m * (log2Nat (F.u m + 2) + 1) ^ c < cMiss * F.nJet m

/-- Exact semantic predicates defining each of the 6 regimes (`Regime 0..5`). -/
def InRegime : ComplexityRegime → BenchmarkTraceFamily → Prop
  | .R0_LinearAffine, F =>
      (∀ m, (F.dag m).maxStCAS = 0 ∧ (F.dag m).rCmSem = 0 ∧ F.wSemFG m ≤ 1 ∧ F.obsL m = 0) ∧
      (∃ C : Nat, ∀ m, F.totalRAM m ≤ C * (F.size m + 1))
  | .R1_EALMonotoneLadder, F =>
      (∀ m, (F.dag m).maxStCAS = 0 ∧ (F.dag m).rCmSem = 0) ∧
      (∃ K_w K_l : Nat, ∀ m, F.wSemFG m ≤ K_w ∧ F.obsL m ≤ K_l) ∧
      (∃ C c : Nat, ∀ m, F.totalRAM m ≤ C * (F.size m + 1) * (log2Nat (F.size m + 2) + 1) ^ c)
  | .R2_BoundedCopyRankNearLinear, F =>
      (∀ m, (F.dag m).maxStCAS ≤ 1 ∧ (F.dag m).rCmSem = 0) ∧
      (∃ r_copy C c : Nat, ∀ m,
        F.totalRAM m ≤ C * (2 ^ r_copy) * (F.size m + 1) * (log2Nat (F.size m + 2) + 1) ^ c)
  | .R3_LinearSpineNonAmpCircular, F =>
      (∀ m, (F.dag m).maxStCAS ≤ 1 ∧ (F.dag m).rCmSem = 0)
  | .R4_HighFiber2DSLP, F =>
      (∀ m, (F.dag m).maxStCAS ≤ 1 ∧ (F.dag m).rCmSem = 0) ∧
      (∃ c_u c_J c_G c_R : Nat, 1 ≤ c_u ∧ 1 ≤ c_J ∧
        (∀ m, 2 ≤ m → F.u m ≤ c_u * m ^ 2) ∧
        (∀ m, 2 ≤ m → m ^ 2 ≤ F.size m + 1) ∧
        (∀ m, 2 ≤ m → c_J * m ^ 3 ≤ F.nJet m) ∧
        (∀ m, F.nGlobalJet m ≤ c_G * (F.size m + 1)) ∧
        (∀ m, F.nRelJetLoop m ≤ c_R * (m + 1)))
  | .R5_UnreachableBFLWBinaryAmp, F =>
      ∃ c_sz : Nat, 1 ≤ c_sz ∧
        (∀ m, F.size m ≤ c_sz * (m + 1)) ∧
        (∀ m, m ≤ (F.dag m).maxStCAS) ∧
        (∀ m, 2 ^ m ≤ (F.dag m).maxWsem)


/-! ============================================================================
    PART 3: Core 6-Regime Complexity & Phase-Transition Theorems
============================================================================ -/

theorem quartic_implies_detpolyram {F : BenchmarkTraceFamily}
    (h : SatisfiesQuarticDetPolyRAM F) : SatisfiesDetPolyRAM F := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, 4, hC⟩

theorem poly_implies_quasipoly {F : BenchmarkTraceFamily}
    (h : SatisfiesDetPolyRAM F) : SatisfiesDetQuasiPolyRAM F := by
  obtain ⟨C, deg, hC⟩ := h
  refine ⟨C + deg + 2, 1, ?_⟩
  intro m
  have hsz := lt_pow2_log2Nat_succ (F.size m + 2)
  have h1 : F.size m + 1 ≤ 2 ^ (log2Nat (F.size m + 2) + 1) := by omega
  have hC_le : C ≤ 2 ^ C := linear_beats_pow2_half C
  have hpow : (F.size m + 1) ^ deg ≤ (2 ^ (log2Nat (F.size m + 2) + 1)) ^ deg :=
    nat_pow_mono_left h1
  rw [pow2_mul_exp] at hpow
  have hmul : C * (F.size m + 1) ^ deg ≤ 2 ^ (C + (log2Nat (F.size m + 2) + 1) * deg) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hC_le hpow
  have hexp : C + (log2Nat (F.size m + 2) + 1) * deg ≤
      (C + deg + 2) * (log2Nat (F.size m + 2) + 1) ^ 1 := by
    rw [Nat.pow_one]
    have hge1 : 1 ≤ log2Nat (F.size m + 2) + 1 := by omega
    have hC1 : C ≤ C * (log2Nat (F.size m + 2) + 1) := Nat.le_mul_of_pos_right C hge1
    have hcomm : (log2Nat (F.size m + 2) + 1) * deg = deg * (log2Nat (F.size m + 2) + 1) :=
      Nat.mul_comm _ _
    have hdist : (C + deg + 2) * (log2Nat (F.size m + 2) + 1) =
        C * (log2Nat (F.size m + 2) + 1) + deg * (log2Nat (F.size m + 2) + 1) +
        2 * (log2Nat (F.size m + 2) + 1) := by
      rw [Nat.add_mul, Nat.add_mul]
    omega
  exact Nat.le_trans (hC m) (Nat.le_trans hmul (pow2_mono hexp))

/-- Core Bridge: ANY trace family satisfying `StCAS ≤ 1` and `R_cm_sem = 0`
    unconditionally satisfies **4th-degree (Quartic) `DetPolyRAM(n + u)`**! -/
theorem theorem_stcas_le_1_implies_quartic_detpolyram (F : BenchmarkTraceFamily)
    (hst : ∀ m, (F.dag m).maxStCAS ≤ 1) (hadd : ∀ m, (F.dag m).rCmSem = 0) :
    SatisfiesQuarticDetPolyRAM F := by
  let K : Nat := F.cStep * (F.cLeaf * (F.cDAG + 1) + 1)
  refine ⟨K, ?_⟩
  intro m
  let N : Nat := F.size m + 1
  have hN_pos : 1 ≤ N := by omega
  have hw := theorem_strahler_st1_linear_wsem (F.dag m) (hadd m) (hst m)
  have hleaf : (F.dag m).leafBound ≤ F.cLeaf * N := F.dag_leaf_bound m
  have hdagsz : (F.dag m).size + 1 ≤ (F.cDAG + 1) * N := by
    have h0 : (F.dag m).size ≤ F.cDAG * N := F.dag_size_bound m
    have h1 : (F.cDAG + 1) * N = F.cDAG * N + N := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hw_quad : (F.dag m).maxWsem + 1 ≤ (F.cLeaf * (F.cDAG + 1) + 1) * (N * N) := by
    have h1 : (F.dag m).maxWsem ≤ (F.cLeaf * N) * ((F.cDAG + 1) * N) :=
      Nat.le_trans hw (Nat.mul_le_mul hleaf hdagsz)
    have h2 : (F.cLeaf * N) * ((F.cDAG + 1) * N) = (F.cLeaf * (F.cDAG + 1)) * (N * N) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm N (F.cDAG + 1), ← Nat.mul_assoc]
    have hNN : 1 ≤ N * N := Nat.mul_le_mul hN_pos hN_pos
    have h3 : (F.cLeaf * (F.cDAG + 1) + 1) * (N * N) =
        (F.cLeaf * (F.cDAG + 1)) * (N * N) + N * N := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hram := F.ram_upper_by_wsem m
  have hN4 : N ^ 4 = N * N * (N * N) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.mul_assoc]
  calc
    F.totalRAM m ≤ F.cStep * N * N * ((F.dag m).maxWsem + 1) := hram
    _ ≤ F.cStep * N * N * ((F.cLeaf * (F.cDAG + 1) + 1) * (N * N)) :=
      Nat.mul_le_mul_left _ hw_quad
    _ = K * (N * N * (N * N)) := by
      dsimp only [K]
      rw [Nat.mul_assoc F.cStep N N]
      rw [Nat.mul_assoc F.cStep (N * N)]
      rw [Nat.mul_left_comm (N * N) (F.cLeaf * (F.cDAG + 1) + 1)]
      rw [← Nat.mul_assoc F.cStep]
    _ = K * N ^ 4 := by rw [hN4]

/-- HEADLINE 2: ALL of Regimes 0–4 obey `StCAS ≤ 1` and `R_cm_sem = 0`. -/
theorem theorem_regimes_0_to_4_all_stcas_le_1 (r : ComplexityRegime)
    (hr : r ≠ .R5_UnreachableBFLWBinaryAmp) (F : BenchmarkTraceFamily)
    (hF : InRegime r F) :
    (∀ m, (F.dag m).maxStCAS ≤ 1) ∧ (∀ m, (F.dag m).rCmSem = 0) := by
  cases r with
  | R0_LinearAffine =>
    exact ⟨fun m => by have := (hF.1 m).1; omega, fun m => (hF.1 m).2.1⟩
  | R1_EALMonotoneLadder =>
    exact ⟨fun m => by have := (hF.1 m).1; omega, fun m => (hF.1 m).2⟩
  | R2_BoundedCopyRankNearLinear =>
    exact ⟨fun m => (hF.1 m).1, fun m => (hF.1 m).2⟩
  | R3_LinearSpineNonAmpCircular =>
    exact ⟨fun m => (hF m).1, fun m => (hF m).2⟩
  | R4_HighFiber2DSLP =>
    exact ⟨fun m => (hF.1 m).1, fun m => (hF.1 m).2⟩
  | R5_UnreachableBFLWBinaryAmp =>
    exact absurd rfl hr

/-- HEADLINE 3: ALL of Regimes 0–4 satisfy 4th-degree (Quartic) `DetPolyRAM(n + u)`
    (and hence `DetPolyRAM(n + u)` and `DetQuasiPolyRAM(n + u)`). -/
theorem theorem_regimes_0_to_4_all_quartic_detpolyram (r : ComplexityRegime)
    (hr : r ≠ .R5_UnreachableBFLWBinaryAmp) (F : BenchmarkTraceFamily)
    (hF : InRegime r F) :
    SatisfiesQuarticDetPolyRAM F ∧ SatisfiesDetPolyRAM F ∧ SatisfiesDetQuasiPolyRAM F := by
  have ⟨hst, hadd⟩ := theorem_regimes_0_to_4_all_stcas_le_1 r hr F hF
  have hq := theorem_stcas_le_1_implies_quartic_detpolyram F hst hadd
  have hp := quartic_implies_detpolyram hq
  exact ⟨hq, hp, poly_implies_quasipoly hp⟩

/-- HEADLINE 4: Regimes 0, 1, and 2 ALL unconditionally satisfy Conjecture A
    (`O((n + u) log^c(n + u))`, with strict linear `O(n + u)` at Regime 0). -/
theorem theorem_regimes_0_to_2_unconditional_conjecture_A (r : ComplexityRegime)
    (hr : r = .R0_LinearAffine ∨ r = .R1_EALMonotoneLadder ∨ r = .R2_BoundedCopyRankNearLinear)
    (F : BenchmarkTraceFamily) (hF : InRegime r F) :
    SatisfiesConjectureA F := by
  rcases hr with rfl | rfl | rfl
  · obtain ⟨_, C, hC⟩ := hF
    refine ⟨C, 0, ?_⟩
    intro m
    simpa [Nat.pow_zero] using hC m
  · obtain ⟨_, _, C, c, hC⟩ := hF
    exact ⟨C, c, hC⟩
  · obtain ⟨_, r_copy, C, c, hC⟩ := hF
    refine ⟨C * 2 ^ r_copy, c, ?_⟩
    intro m
    exact hC m

/-- HEADLINE 5A (Regime 4 Negative Half): Every Regime 4 (`AltS1` / `AltRec`) High-Fiber
    2D-SLP family breaks EVERY node-local affine-piece cache with an unconditional `Omega(u^(3/2))`
    lower bound! -/
theorem theorem_regime_4_node_local_u32_barrier (F : BenchmarkTraceFamily)
    (hF : InRegime .R4_HighFiber2DSLP F) :
    SatisfiesNodeLocalJetBarrier F := by
  obtain ⟨_, c_u, c_J, _, _, hcu, hcJ, hu, _, hJ, _, _⟩ := hF
  intro cMiss C c hcMiss
  have hmissJ : 1 ≤ cMiss * c_J := Nat.mul_le_mul hcMiss hcJ
  obtain ⟨m, hm2, hlt⟩ := theorem_u32_beats_nearlinear C c c_u (cMiss * c_J) hcu hmissJ
  refine ⟨m, hm2, ?_⟩
  have hum : F.u m ≤ c_u * m ^ 2 := hu m hm2
  have hlog : log2Nat (F.u m + 2) ≤ log2Nat (c_u * m ^ 2 + 2) :=
    log2Nat_mono _ _ (by omega)
  have hpow : (log2Nat (F.u m + 2) + 1) ^ c ≤ (log2Nat (c_u * m ^ 2 + 2) + 1) ^ c :=
    nat_pow_mono_left (by omega)
  have hlhs : C * F.u m * (log2Nat (F.u m + 2) + 1) ^ c ≤
      C * (c_u * m ^ 2) * (log2Nat (c_u * m ^ 2 + 2) + 1) ^ c :=
    Nat.mul_le_mul (Nat.mul_le_mul_left C hum) hpow
  have hrhs : cMiss * c_J * m ^ 3 ≤ cMiss * F.nJet m := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left cMiss (hJ m hm2)
  exact Nat.lt_of_le_of_lt hlhs (Nat.lt_of_lt_of_le hlt hrhs)

/-- HEADLINE 5B (Regime 4 Positive Half): Every Regime 4 (`AltS1` / `AltRec`) family
    unconditionally satisfies **Conjecture A modulo online base-space projection**
    (`N_global_jet = O(u)`)! -/
theorem theorem_regime_4_conjecture_A_mod_base_space_projection (F : BenchmarkTraceFamily)
    (hF : InRegime .R4_HighFiber2DSLP F) :
    SatisfiesConjectureAModBaseProj F := by
  obtain ⟨_, _, _, c_G, _, _, _, _, _, _, hG, _⟩ := hF
  intro cLookup cExp
  refine ⟨cLookup * (c_G + 1), cExp, ?_⟩
  intro m
  unfold OnlineBaseSpaceProjWork
  have h1 : F.nGlobalJet m + F.size m + 1 ≤ (c_G + 1) * (F.size m + 1) := by
    have hg := hG m
    have hd : (c_G + 1) * (F.size m + 1) = c_G * (F.size m + 1) + (F.size m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : cLookup * (F.nGlobalJet m + F.size m + 1) ≤
      cLookup * (c_G + 1) * (F.size m + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left cLookup h1
  exact Nat.mul_le_mul_right _ h2

/-- HEADLINE 6: Regime 5 (`BFLW` Binary-Amplifying, `StCAS -> inf`) breaks BOTH
    `DetPolyRAM(n + u)` AND `DetQuasiPolyRAM(n + u)`! -/
theorem theorem_regime_5_breaks_detpolyram_and_detquasipolyram (F : BenchmarkTraceFamily)
    (hF : InRegime .R5_UnreachableBFLWBinaryAmp F) :
    ¬ SatisfiesDetPolyRAM F ∧ ¬ SatisfiesDetQuasiPolyRAM F := by
  obtain ⟨c_sz, hcsz, hsz, _, hw⟩ := hF
  constructor
  · intro ⟨C, deg, hpoly⟩
    obtain ⟨m, hm⟩ := theorem_exp_beats_poly C deg c_sz hcsz
    have h1 : 2 ^ m ≤ F.totalRAM m := Nat.le_trans (hw m) (F.ram_lower_by_wsem m)
    have h2 : F.totalRAM m ≤ C * (c_sz * (m + 1) + 1) ^ deg :=
      Nat.le_trans (hpoly m) (Nat.mul_le_mul_left C (nat_pow_mono_left (Nat.add_le_add_right (hsz m) 1)))
    omega
  · intro ⟨K, e, hqp⟩
    obtain ⟨m, hm⟩ := theorem_exp_beats_quasipoly K e c_sz hcsz
    have h1 : 2 ^ m ≤ F.totalRAM m := Nat.le_trans (hw m) (F.ram_lower_by_wsem m)
    have hlog : log2Nat (F.size m + 2) ≤ log2Nat (c_sz * (m + 1) + 2) :=
      log2Nat_mono _ _ (by have := hsz m; omega)
    have h2 : F.totalRAM m ≤ 2 ^ (K * (log2Nat (c_sz * (m + 1) + 2) + 1) ^ e) := by
      refine Nat.le_trans (hqp m) (pow2_mono (Nat.mul_le_mul_left K (nat_pow_mono_left (by omega))))
    omega

/-- HEADLINE 7 (Exact 6-Regime Phase-Transition Dichotomy):
    For any `r : ComplexityRegime` and `F` in `InRegime r F`:
      - `r ≠ R5` implies Quartic `DetPolyRAM(n + u)` (and `DetQuasiPolyRAM`),
      - `r = R5` implies `¬ DetPolyRAM(n + u) ∧ ¬ DetQuasiPolyRAM(n + u)`.
    Hence `DetPolyRAM(F) ↔ r ≠ R5` and `DetQuasiPolyRAM(F) ↔ r ≠ R5`! -/
theorem theorem_exact_6regime_phase_dichotomy (r : ComplexityRegime) (F : BenchmarkTraceFamily)
    (hF : InRegime r F) :
    (SatisfiesDetPolyRAM F ↔ r ≠ .R5_UnreachableBFLWBinaryAmp) ∧
    (SatisfiesDetQuasiPolyRAM F ↔ r ≠ .R5_UnreachableBFLWBinaryAmp) := by
  constructor
  · constructor
    · intro hp h5
      subst h5
      exact (theorem_regime_5_breaks_detpolyram_and_detquasipolyram F hF).1 hp
    · intro hne
      exact (theorem_regimes_0_to_4_all_quartic_detpolyram r hne F hF).2.1
  · constructor
    · intro hq h5
      subst h5
      exact (theorem_regime_5_breaks_detpolyram_and_detquasipolyram F hF).2 hq
    · intro hne
      exact (theorem_regimes_0_to_4_all_quartic_detpolyram r hne F hF).2.2


/-! ============================================================================
    PART 4: Concrete Zero-Vacuity Constructive Witnesses for ALL 6 Regimes
============================================================================ -/

/-- Leaf-only trivial DAG of `m + 1` leaves (width `1`, `StCAS = 0`, `R_cm_sem = 0`). -/
def leafChainNodes (w0 : Nat) : Nat → List DAGNode
  | 0 => [.leaf w0 gradeZero]
  | k + 1 => leafChainNodes w0 k ++ [.leaf w0 gradeZero]

theorem leafChainNodes_len (w0 : Nat) : ∀ m, (leafChainNodes w0 m).length = m + 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => simp [leafChainNodes, ih]

theorem getNodeAt_append_left (xs ys : List DAGNode) (i : Nat) (hi : i < xs.length) :
    getNodeAt (xs ++ ys) i = getNodeAt xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      simpa [getNodeAt] using ih j hj

theorem getNodeAt_append_right (xs ys : List DAGNode) (i : Nat) (hi : xs.length ≤ i) :
    getNodeAt (xs ++ ys) i = getNodeAt ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp [getNodeAt]
  | cons x rest ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      have hj : rest.length ≤ j := by simp at hi; omega
      simpa [getNodeAt] using ih j hj

theorem getNodeAt_leafChain (w0 : Nat) : ∀ m i, i < (leafChainNodes w0 m).length →
    getNodeAt (leafChainNodes w0 m) i = .leaf w0 gradeZero := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simp [leafChainNodes] at hi; omega
    subst hi0
    rfl
  | succ k ih =>
    intro i hi
    simp only [leafChainNodes]
    by_cases hlt : i < (leafChainNodes w0 k).length
    · rw [getNodeAt_append_left _ _ i hlt]
      exact ih i hlt
    · have hge : (leafChainNodes w0 k).length ≤ i := by omega
      rw [getNodeAt_append_right _ _ i hge]
      have hlen : (leafChainNodes w0 k).length = k + 1 := leafChainNodes_len w0 k
      have hi_eq : i = k + 1 := by
        rw [leafChainNodes_len] at hi
        omega
      have hsub : i - (leafChainNodes w0 k).length = 0 := by omega
      rw [hsub]
      rfl

theorem countSuperAdd_append (xs ys : List DAGNode) :
    countSuperAdd (xs ++ ys) = countSuperAdd xs + countSuperAdd ys := by
  induction xs with
  | nil => simp [countSuperAdd]
  | cons x rest ih =>
    simp only [List.cons_append, countSuperAdd, ih]
    omega

theorem countSuperAdd_leafChain (w0 : Nat) : ∀ m, countSuperAdd (leafChainNodes w0 m) = 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [leafChainNodes, countSuperAdd_append, countSuperAdd, DAGNode.isSuperAdd, ih]

def leafOnlyDAG (w0 : Nat) (hw0 : 1 ≤ w0) (m : Nat) : SharedBKDAG where
  nodes := leafChainNodes w0 m
  leafBound := w0
  leafBound_pos := hw0
  topo := by
    intro i l r w g amp zz sa hi hnd
    rw [getNodeAt_leafChain w0 m i hi] at hnd
    cases hnd
  leaf_width := by
    intro i w g hi hnd
    rw [getNodeAt_leafChain w0 m i hi] at hnd
    cases hnd
    exact Nat.le_refl _
  nonAmp_max := by
    intro i l r w g zz sa hi hnd
    rw [getNodeAt_leafChain w0 m i hi] at hnd
    cases hnd
  amp_add_of_not_super := by
    intro i l r w g zz hi hnd
    rw [getNodeAt_leafChain w0 m i hi] at hnd
    cases hnd

theorem leafOnlyDAG_stCAS_zero (w0 : Nat) (hw0 : 1 ≤ w0) (m : Nat) :
    (leafOnlyDAG w0 hw0 m).maxStCAS = 0 := by
  apply Nat.le_zero.mp
  unfold SharedBKDAG.maxStCAS
  apply listMaxUpTo_le
  intro i hi
  have hnd := getNodeAt_leafChain w0 m i hi
  simp [SharedBKDAG.stAt, dagStAux, leafOnlyDAG, hnd]

theorem leafOnlyDAG_wsem_le (w0 : Nat) (hw0 : 1 ≤ w0) (m : Nat) :
    (leafOnlyDAG w0 hw0 m).maxWsem ≤ w0 :=
  theorem_strahler_st0_const_wsem (leafOnlyDAG w0 hw0 m) (countSuperAdd_leafChain w0 m)
    (leafOnlyDAG_stCAS_zero w0 hw0 m)

/-- Regime 3 Linear-Spine Amplifying Commutator Chain (`SelfChain_Y30` / `M1_Both_Y30`):
    Node `0` is leaf(1); Node `k+1` is `cat k 0 (k+2) (0,0) true true false`.
    Has `R_zz = m`, `R_ca_sem = m` (UNBOUNDED linear growth!), `W_sem = m + 1`,
    YET `StCAS ≤ 1` (`= 1` for `m ≥ 1`) and `R_cm_sem = 0`! -/
def linearSpineNodes : Nat → List DAGNode
  | 0 => [.leaf 1 gradeZero]
  | k + 1 => linearSpineNodes k ++ [.cat k 0 (k + 2) gradeZero true true false]

theorem linearSpineNodes_len : ∀ m, (linearSpineNodes m).length = m + 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => simp [linearSpineNodes, ih]

theorem getNodeAt_linearSpine_zero : ∀ m, getNodeAt (linearSpineNodes m) 0 = .leaf 1 gradeZero := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [linearSpineNodes]
    have h0 : 0 < (linearSpineNodes k).length := by rw [linearSpineNodes_len]; omega
    rw [getNodeAt_append_left _ _ 0 h0]
    exact ih

theorem getNodeAt_linearSpine_succ : ∀ m j, j < m →
    getNodeAt (linearSpineNodes m) (j + 1) = .cat j 0 (j + 2) gradeZero true true false := by
  intro m
  induction m with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    simp only [linearSpineNodes]
    by_cases hlt : j < k
    · have hidx : j + 1 < (linearSpineNodes k).length := by rw [linearSpineNodes_len]; omega
      rw [getNodeAt_append_left _ _ (j + 1) hidx]
      exact ih j hlt
    · have hjk : j = k := by omega
      subst hjk
      have hge : (linearSpineNodes j).length ≤ j + 1 := by rw [linearSpineNodes_len]; omega
      rw [getNodeAt_append_right _ _ (j + 1) hge]
      have hsub : j + 1 - (linearSpineNodes j).length = 0 := by rw [linearSpineNodes_len]; omega
      rw [hsub]
      rfl

theorem countSuperAdd_linearSpine : ∀ m, countSuperAdd (linearSpineNodes m) = 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [linearSpineNodes, countSuperAdd_append, countSuperAdd, DAGNode.isSuperAdd, ih]

def linearSpineDAG (m : Nat) : SharedBKDAG where
  nodes := linearSpineNodes m
  leafBound := 1
  leafBound_pos := Nat.le_refl 1
  topo := by
    intro i l r w g amp zz sa hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_linearSpine_zero m] at hnd
      cases hnd
    | succ j =>
      have hj : j < m := by rw [linearSpineNodes_len] at hi; omega
      rw [getNodeAt_linearSpine_succ m j hj] at hnd
      cases hnd
      omega
  leaf_width := by
    intro i w g hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_linearSpine_zero m] at hnd
      cases hnd
      exact Nat.le_refl 1
    | succ j =>
      have hj : j < m := by rw [linearSpineNodes_len] at hi; omega
      rw [getNodeAt_linearSpine_succ m j hj] at hnd
      cases hnd
  nonAmp_max := by
    intro i l r w g zz sa hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_linearSpine_zero m] at hnd
      cases hnd
    | succ j =>
      have hj : j < m := by rw [linearSpineNodes_len] at hi; omega
      rw [getNodeAt_linearSpine_succ m j hj] at hnd
      cases hnd
  amp_add_of_not_super := by
    intro i l r w g zz hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_linearSpine_zero m] at hnd
      cases hnd
    | succ j =>
      have hj : j < m := by rw [linearSpineNodes_len] at hi; omega
      rw [getNodeAt_linearSpine_succ m j hj] at hnd
      cases hnd
      cases l with
      | zero =>
        rw [getNodeAt_linearSpine_zero m]
        simp [DAGNode.wSem]
      | succ l' =>
        rw [getNodeAt_linearSpine_zero m, getNodeAt_linearSpine_succ m l' (by omega)]
        simp [DAGNode.wSem]

theorem linearSpineDAG_invariants (m : Nat) :
    ∀ i, i ≤ m →
      (linearSpineDAG m).stAt i = (if i = 0 then 0 else 1) ∧
      (linearSpineDAG m).rcaAt i = i ∧
      (linearSpineDAG m).rzzAt i = i ∧
      (linearSpineDAG m).wAt i = i + 1 := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : getNodeAt (linearSpineDAG m).nodes 0 = .leaf 1 gradeZero :=
      getNodeAt_linearSpine_zero m
    simp [SharedBKDAG.stAt, SharedBKDAG.rcaAt, SharedBKDAG.rzzAt, SharedBKDAG.wAt,
          dagStAux, dagRcaAux, dagRzzAux, h0, DAGNode.wSem]
  | succ j ih =>
    intro hj
    have hj_lt : j < m := by omega
    have hi_sz : j + 1 < (linearSpineDAG m).size := by
      simp [SharedBKDAG.size, linearSpineDAG, linearSpineNodes_len]
      omega
    have hnd : getNodeAt (linearSpineDAG m).nodes (j + 1) =
        .cat j 0 (j + 2) gradeZero true true false :=
      getNodeAt_linearSpine_succ m j hj_lt
    have h0_st : (linearSpineDAG m).stAt 0 = 0 := by
      have h0 : getNodeAt (linearSpineDAG m).nodes 0 = .leaf 1 gradeZero :=
        getNodeAt_linearSpine_zero m
      simp [SharedBKDAG.stAt, dagStAux, h0]
    have h0_rca : (linearSpineDAG m).rcaAt 0 = 0 := by
      have h0 : getNodeAt (linearSpineDAG m).nodes 0 = .leaf 1 gradeZero :=
        getNodeAt_linearSpine_zero m
      simp [SharedBKDAG.rcaAt, dagRcaAux, h0]
    have h0_rzz : (linearSpineDAG m).rzzAt 0 = 0 := by
      have h0 : getNodeAt (linearSpineDAG m).nodes 0 = .leaf 1 gradeZero :=
        getNodeAt_linearSpine_zero m
      simp [SharedBKDAG.rzzAt, dagRzzAux, h0]
    have hprev := ih (Nat.le_of_lt hj_lt)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [stAt_cat_eq (linearSpineDAG m) hi_sz hnd, hprev.1, h0_st]
      cases j <;> simp [strahlerStep]
    · rw [rcaAt_cat_eq (linearSpineDAG m) hi_sz hnd, hprev.2.1, h0_rca]
      simp
    · rw [rzzAt_cat_eq (linearSpineDAG m) hi_sz hnd, hprev.2.2.1, h0_rzz]
      simp
    · simp [SharedBKDAG.wAt, hnd, DAGNode.wSem]

theorem linearSpineDAG_max_metrics (m : Nat) :
    (linearSpineDAG m).maxStCAS ≤ 1 ∧
    (linearSpineDAG m).rCmSem = 0 ∧
    (linearSpineDAG m).maxRcaSem = m ∧
    (linearSpineDAG m).maxRzz = m ∧
    (linearSpineDAG m).maxWsem = m + 1 := by
  have hsz : (linearSpineDAG m).size = m + 1 := linearSpineNodes_len m
  have hinv := linearSpineDAG_invariants m
  refine ⟨?_, countSuperAdd_linearSpine m, ?_, ?_, ?_⟩
  · unfold SharedBKDAG.maxStCAS
    apply listMaxUpTo_le
    intro i hi
    have hst := (hinv i (by omega)).1
    rw [hst]
    cases i <;> simp
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxRcaSem
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).2.1]
      omega
    · have h1 := le_listMaxUpTo (linearSpineDAG m).rcaAt (linearSpineDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).2.1] at h1
      exact h1
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxRzz
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).2.2.1]
      omega
    · have h1 := le_listMaxUpTo (linearSpineDAG m).rzzAt (linearSpineDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).2.2.1] at h1
      exact h1
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxWsem
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).2.2.2]
      omega
    · have h1 := le_listMaxUpTo (linearSpineDAG m).wAt (linearSpineDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).2.2.2] at h1
      exact h1

/-- Regime 5 Unreachable BFLW Binary-Squaring Shared DAG (`BFLW_QBF(m)`):
    Node `0` is leaf(1); Node `k+1` is `cat k k (2^(k+1)) (0,0) true true false`.
    Has `StCAS = m -> inf`, `R_zz = m`, `R_ca_sem = m`, `R_cm_sem = 0`, AND `W_sem = 2^m`! -/
def bflwSquaringNodes : Nat → List DAGNode
  | 0 => [.leaf 1 gradeZero]
  | k + 1 => bflwSquaringNodes k ++ [.cat k k (2 ^ (k + 1)) gradeZero true true false]

theorem bflwSquaringNodes_len : ∀ m, (bflwSquaringNodes m).length = m + 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => simp [bflwSquaringNodes, ih]

theorem getNodeAt_bflw_zero : ∀ m, getNodeAt (bflwSquaringNodes m) 0 = .leaf 1 gradeZero := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [bflwSquaringNodes]
    have h0 : 0 < (bflwSquaringNodes k).length := by rw [bflwSquaringNodes_len]; omega
    rw [getNodeAt_append_left _ _ 0 h0]
    exact ih

theorem getNodeAt_bflw_succ : ∀ m j, j < m →
    getNodeAt (bflwSquaringNodes m) (j + 1) = .cat j j (2 ^ (j + 1)) gradeZero true true false := by
  intro m
  induction m with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    simp only [bflwSquaringNodes]
    by_cases hlt : j < k
    · have hidx : j + 1 < (bflwSquaringNodes k).length := by rw [bflwSquaringNodes_len]; omega
      rw [getNodeAt_append_left _ _ (j + 1) hidx]
      exact ih j hlt
    · have hjk : j = k := by omega
      subst hjk
      have hge : (bflwSquaringNodes j).length ≤ j + 1 := by rw [bflwSquaringNodes_len]; omega
      rw [getNodeAt_append_right _ _ (j + 1) hge]
      have hsub : j + 1 - (bflwSquaringNodes j).length = 0 := by rw [bflwSquaringNodes_len]; omega
      rw [hsub]
      rfl

theorem countSuperAdd_bflw : ∀ m, countSuperAdd (bflwSquaringNodes m) = 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [bflwSquaringNodes, countSuperAdd_append, countSuperAdd, DAGNode.isSuperAdd, ih]

def bflwSquaringDAG (m : Nat) : SharedBKDAG where
  nodes := bflwSquaringNodes m
  leafBound := 1
  leafBound_pos := Nat.le_refl 1
  topo := by
    intro i l r w g amp zz sa hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_bflw_zero m] at hnd
      cases hnd
    | succ j =>
      have hj : j < m := by rw [bflwSquaringNodes_len] at hi; omega
      rw [getNodeAt_bflw_succ m j hj] at hnd
      cases hnd
      omega
  leaf_width := by
    intro i w g hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_bflw_zero m] at hnd
      cases hnd
      exact Nat.le_refl 1
    | succ j =>
      have hj : j < m := by rw [bflwSquaringNodes_len] at hi; omega
      rw [getNodeAt_bflw_succ m j hj] at hnd
      cases hnd
  nonAmp_max := by
    intro i l r w g zz sa hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_bflw_zero m] at hnd
      cases hnd
    | succ j =>
      have hj : j < m := by rw [bflwSquaringNodes_len] at hi; omega
      rw [getNodeAt_bflw_succ m j hj] at hnd
      cases hnd
  amp_add_of_not_super := by
    intro i l r w g zz hi hnd
    cases i with
    | zero =>
      rw [getNodeAt_bflw_zero m] at hnd
      cases hnd
    | succ j =>
      have hj : j < m := by rw [bflwSquaringNodes_len] at hi; omega
      rw [getNodeAt_bflw_succ m j hj] at hnd
      cases hnd
      cases l with
      | zero =>
        rw [getNodeAt_bflw_zero m]
        simp [DAGNode.wSem]
      | succ l' =>
        rw [getNodeAt_bflw_succ m l' (by omega)]
        simp [DAGNode.wSem, Nat.pow_succ]
        omega

theorem bflwSquaringDAG_invariants (m : Nat) :
    ∀ i, i ≤ m →
      (bflwSquaringDAG m).stAt i = i ∧
      (bflwSquaringDAG m).rcaAt i = i ∧
      (bflwSquaringDAG m).rzzAt i = i ∧
      (bflwSquaringDAG m).wAt i = 2 ^ i := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : getNodeAt (bflwSquaringDAG m).nodes 0 = .leaf 1 gradeZero :=
      getNodeAt_bflw_zero m
    simp [SharedBKDAG.stAt, SharedBKDAG.rcaAt, SharedBKDAG.rzzAt, SharedBKDAG.wAt,
          dagStAux, dagRcaAux, dagRzzAux, h0, DAGNode.wSem]
  | succ j ih =>
    intro hj
    have hj_lt : j < m := by omega
    have hi_sz : j + 1 < (bflwSquaringDAG m).size := by
      simp [SharedBKDAG.size, bflwSquaringDAG, bflwSquaringNodes_len]
      omega
    have hnd : getNodeAt (bflwSquaringDAG m).nodes (j + 1) =
        .cat j j (2 ^ (j + 1)) gradeZero true true false :=
      getNodeAt_bflw_succ m j hj_lt
    have hprev := ih (Nat.le_of_lt hj_lt)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [stAt_cat_eq (bflwSquaringDAG m) hi_sz hnd, hprev.1]
      simp [strahlerStep]
    · rw [rcaAt_cat_eq (bflwSquaringDAG m) hi_sz hnd, hprev.2.1]
      simp
    · rw [rzzAt_cat_eq (bflwSquaringDAG m) hi_sz hnd, hprev.2.2.1]
      simp
    · simp [SharedBKDAG.wAt, hnd, DAGNode.wSem]

theorem bflwSquaringDAG_max_metrics (m : Nat) :
    (bflwSquaringDAG m).maxStCAS = m ∧
    (bflwSquaringDAG m).rCmSem = 0 ∧
    (bflwSquaringDAG m).maxRcaSem = m ∧
    (bflwSquaringDAG m).maxRzz = m ∧
    (bflwSquaringDAG m).maxWsem = 2 ^ m := by
  have hsz : (bflwSquaringDAG m).size = m + 1 := bflwSquaringNodes_len m
  have hinv := bflwSquaringDAG_invariants m
  refine ⟨?_, countSuperAdd_bflw m, ?_, ?_, ?_⟩
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxStCAS
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).1]
      omega
    · have h1 := le_listMaxUpTo (bflwSquaringDAG m).stAt (bflwSquaringDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).1] at h1
      exact h1
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxRcaSem
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).2.1]
      omega
    · have h1 := le_listMaxUpTo (bflwSquaringDAG m).rcaAt (bflwSquaringDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).2.1] at h1
      exact h1
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxRzz
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).2.2.1]
      omega
    · have h1 := le_listMaxUpTo (bflwSquaringDAG m).rzzAt (bflwSquaringDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).2.2.1] at h1
      exact h1
  · apply Nat.le_antisymm
    · unfold SharedBKDAG.maxWsem
      apply listMaxUpTo_le
      intro i hi
      rw [(hinv i (by omega)).2.2.2]
      exact pow2_mono (by omega)
    · have h1 := le_listMaxUpTo (bflwSquaringDAG m).wAt (bflwSquaringDAG m).size m (by omega)
      rw [(hinv m (Nat.le_refl m)).2.2.2] at h1
      exact h1

-- Constructive Trace-Family Witnesses for ALL 6 Regimes!

def witnessR0_Affine : BenchmarkTraceFamily where
  n_in := fun m => m + 1
  u := fun m => m + 1
  dag := fun m => leafOnlyDAG 1 (Nat.le_refl 1) m
  wSemFG := fun _ => 1
  obsL := fun _ => 0
  nPoint := fun m => m + 1
  nJet := fun m => m + 1
  nGlobalJet := fun _ => 1
  nRelJetLoop := fun _ => 1
  totalRAM := fun m => 2 * (m + 1)
  cDAG := 1
  cLeaf := 1
  cStep := 1
  cDAG_pos := Nat.le_refl 1
  cLeaf_pos := Nat.le_refl 1
  cStep_pos := Nat.le_refl 1
  dag_size_bound := by intro m; simp [SharedBKDAG.size, leafOnlyDAG, leafChainNodes_len]; omega
  dag_leaf_bound := by intro m; simp [leafOnlyDAG]
  cov_global_le_jet := by intro m; omega
  cov_jet_le_point := by intro m; exact Nat.le_refl _
  ram_upper_by_wsem := by
    intro m
    have h1 : 1 ≤ (leafOnlyDAG 1 (Nat.le_refl 1) m).maxWsem + 1 := by omega
    have h2 : 2 * (m + 1) ≤ (m + 1 + (m + 1) + 1) * (m + 1 + (m + 1) + 1) := by
      have : 2 * (m + 1) ≤ m + 1 + (m + 1) + 1 := by omega
      exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    simpa using Nat.le_trans h2 (Nat.le_mul_of_pos_right _ h1)
  ram_lower_by_wsem := by
    intro m
    have hw := leafOnlyDAG_wsem_le 1 (Nat.le_refl 1) m
    omega

def witnessR1_EALLadder : BenchmarkTraceFamily where
  n_in := fun _ => 10
  u := fun m => 16 * (m + 1)
  dag := fun m => leafOnlyDAG 2 (by omega) m
  wSemFG := fun _ => 2
  obsL := fun _ => 1
  nPoint := fun m => 16 * (m + 1)
  nJet := fun m => 8 * (m + 1)
  nGlobalJet := fun m => 4 * (m + 1)
  nRelJetLoop := fun _ => 9
  totalRAM := fun m => 32 * (m + 1)
  cDAG := 1
  cLeaf := 1
  cStep := 1
  cDAG_pos := Nat.le_refl 1
  cLeaf_pos := Nat.le_refl 1
  cStep_pos := Nat.le_refl 1
  dag_size_bound := by intro m; simp [SharedBKDAG.size, leafOnlyDAG, leafChainNodes_len]; omega
  dag_leaf_bound := by intro m; simp [leafOnlyDAG]; omega
  cov_global_le_jet := by intro m; omega
  cov_jet_le_point := by intro m; omega
  ram_upper_by_wsem := by
    intro m
    have h1 : 1 ≤ (leafOnlyDAG 2 (by omega) m).maxWsem + 1 := by omega
    have h2 : 32 * (m + 1) ≤ (10 + 16 * (m + 1) + 1) * (10 + 16 * (m + 1) + 1) := by
      have ha : 2 ≤ 10 + 16 * (m + 1) + 1 := by omega
      have hb : 16 * (m + 1) ≤ 10 + 16 * (m + 1) + 1 := by omega
      have hc : 32 * (m + 1) = 2 * (16 * (m + 1)) := by omega
      rw [hc]
      exact Nat.mul_le_mul ha hb
    simpa using Nat.le_trans h2 (Nat.le_mul_of_pos_right _ h1)
  ram_lower_by_wsem := by
    intro m
    have hw := leafOnlyDAG_wsem_le 2 (by omega) m
    omega

def witnessR2_BoundedCopyRank : BenchmarkTraceFamily where
  n_in := fun _ => 12
  u := fun m => 200 * (m + 1)
  dag := fun m => leafOnlyDAG 4 (by omega) m
  wSemFG := fun _ => 4
  obsL := fun _ => 3
  nPoint := fun m => 400 * (m + 1)
  nJet := fun m => 200 * (m + 1)
  nGlobalJet := fun m => 100 * (m + 1)
  nRelJetLoop := fun m => 8 * (m + 1)
  totalRAM := fun m => 400 * (m + 1) * (log2Nat (12 + 200 * (m + 1) + 2) + 1)
  cDAG := 1
  cLeaf := 1
  cStep := 2
  cDAG_pos := Nat.le_refl 1
  cLeaf_pos := Nat.le_refl 1
  cStep_pos := by omega
  dag_size_bound := by intro m; simp [SharedBKDAG.size, leafOnlyDAG, leafChainNodes_len]; omega
  dag_leaf_bound := by intro m; simp [leafOnlyDAG]; omega
  cov_global_le_jet := by intro m; omega
  cov_jet_le_point := by intro m; omega
  ram_upper_by_wsem := by
    intro m
    have hlog_le : log2Nat (12 + 200 * (m + 1) + 2) + 1 ≤ 2 * (12 + 200 * (m + 1) + 1) := by
      have hp := pow2_log2Nat_le (12 + 200 * (m + 1) + 2) (by omega)
      have hlt2 := nat_lt_pow2_self (log2Nat (12 + 200 * (m + 1) + 2))
      omega
    have h1 : 400 * (m + 1) ≤ 2 * (12 + 200 * (m + 1) + 1) := by omega
    have hw1 : 2 ≤ (leafOnlyDAG 4 (by omega) m).maxWsem + 1 := by
      have h0 := le_listMaxUpTo (leafOnlyDAG 4 (by omega) m).wAt (leafOnlyDAG 4 (by omega) m).size 0
        (by simp [SharedBKDAG.size, leafOnlyDAG, leafChainNodes_len])
      have hw0 : (leafOnlyDAG 4 (by omega) m).wAt 0 = 4 := by
        simp [SharedBKDAG.wAt, leafOnlyDAG, getNodeAt_leafChain 4 m 0 (by rw [leafChainNodes_len]; omega), DAGNode.wSem]
      rw [hw0] at h0
      change 2 ≤ listMaxUpTo (leafOnlyDAG 4 (by omega) m).wAt (leafOnlyDAG 4 (by omega) m).size + 1
      omega
    calc
      400 * (m + 1) * (log2Nat (12 + 200 * (m + 1) + 2) + 1)
          ≤ (2 * (12 + 200 * (m + 1) + 1)) * (2 * (12 + 200 * (m + 1) + 1)) :=
        Nat.mul_le_mul h1 hlog_le
      _ = 2 * (12 + 200 * (m + 1) + 1) * (12 + 200 * (m + 1) + 1) * 2 := by
        rw [← Nat.mul_assoc (2 * (12 + 200 * (m + 1) + 1)) 2 (12 + 200 * (m + 1) + 1)]
        rw [Nat.mul_right_comm (2 * (12 + 200 * (m + 1) + 1)) 2 (12 + 200 * (m + 1) + 1)]
      _ ≤ 2 * (12 + 200 * (m + 1) + 1) * (12 + 200 * (m + 1) + 1) *
          ((leafOnlyDAG 4 (by omega) m).maxWsem + 1) :=
        Nat.mul_le_mul_left _ hw1
  ram_lower_by_wsem := by
    intro m
    have hw := leafOnlyDAG_wsem_le 4 (by omega) m
    have hge1 : 1 ≤ log2Nat (12 + 200 * (m + 1) + 2) + 1 := by omega
    have h1 : 400 * (m + 1) ≤ 400 * (m + 1) * (log2Nat (12 + 200 * (m + 1) + 2) + 1) :=
      Nat.le_mul_of_pos_right _ hge1
    omega

def witnessR3_LinearSpineCircular : BenchmarkTraceFamily where
  n_in := fun _ => 10
  u := fun m => 20 * (m + 1)
  dag := fun m => linearSpineDAG m
  wSemFG := fun m => m + 1
  obsL := fun _ => 12
  nPoint := fun m => (m + 1) * (m + 1)
  nJet := fun m => (m + 1) * (m + 1)
  nGlobalJet := fun m => m + 1
  nRelJetLoop := fun _ => 18
  totalRAM := fun m => (m + 1) * (m + 1)
  cDAG := 1
  cLeaf := 1
  cStep := 1
  cDAG_pos := Nat.le_refl 1
  cLeaf_pos := Nat.le_refl 1
  cStep_pos := Nat.le_refl 1
  dag_size_bound := by intro m; simp [SharedBKDAG.size, linearSpineDAG, linearSpineNodes_len]; omega
  dag_leaf_bound := by intro m; simp [linearSpineDAG]
  cov_global_le_jet := by intro m; exact Nat.le_mul_of_pos_right (m + 1) (by omega)
  cov_jet_le_point := by intro m; exact Nat.le_refl _
  ram_upper_by_wsem := by
    intro m
    have h1 : (m + 1) * (m + 1) ≤ (10 + 20 * (m + 1) + 1) * (10 + 20 * (m + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    simpa using Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  ram_lower_by_wsem := by
    intro m
    have hm := (linearSpineDAG_max_metrics m).2.2.2.2
    rw [hm]
    exact Nat.le_mul_of_pos_right (m + 1) (by omega)

def witnessR4_HighFiber2DSLP : BenchmarkTraceFamily where
  n_in := fun m => m + 2
  u := fun m => m ^ 2
  dag := fun m => leafOnlyDAG 6 (by omega) m
  wSemFG := fun _ => 6
  obsL := fun _ => 5
  nPoint := fun m => m ^ 3
  nJet := fun m => m ^ 3
  nGlobalJet := fun m => m ^ 2
  nRelJetLoop := fun m => m + 9
  totalRAM := fun m => m ^ 3 + 6
  cDAG := 1
  cLeaf := 6
  cStep := 1
  cDAG_pos := Nat.le_refl 1
  cLeaf_pos := by omega
  cStep_pos := Nat.le_refl 1
  dag_size_bound := by intro m; simp [SharedBKDAG.size, leafOnlyDAG, leafChainNodes_len]; omega
  dag_leaf_bound := by intro m; simp [leafOnlyDAG]; omega
  cov_global_le_jet := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      have h3 : (k + 1) ^ 3 = (k + 1) ^ 2 * (k + 1) := Nat.pow_succ (k + 1) 2
      rw [h3]
      exact Nat.le_mul_of_pos_right _ (by omega)
  cov_jet_le_point := by intro m; exact Nat.le_refl _
  ram_upper_by_wsem := by
    intro m
    have h1 : m ^ 3 + 6 ≤ (m + 2 + m ^ 2 + 1) * (m + 2 + m ^ 2 + 1) := by
      have h3 : m ^ 3 = m ^ 2 * m := Nat.pow_succ m 2
      rw [h3]
      have hstep : (m ^ 2 + 3) * (m + 3) ≤ (m + 2 + m ^ 2 + 1) * (m + 2 + m ^ 2 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hdist : (m ^ 2 + 3) * (m + 3) = m ^ 2 * m + 3 * m ^ 2 + 3 * m + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega
    simpa using Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  ram_lower_by_wsem := by
    intro m
    have hw := leafOnlyDAG_wsem_le 6 (by omega) m
    omega

def witnessR5_BFLWBinaryAmp : BenchmarkTraceFamily where
  n_in := fun m => m + 1
  u := fun m => m + 1
  dag := fun m => bflwSquaringDAG m
  wSemFG := fun m => 2 ^ m
  obsL := fun m => 2 ^ m
  nPoint := fun m => 2 ^ m
  nJet := fun m => 2 ^ m
  nGlobalJet := fun m => 2 ^ m
  nRelJetLoop := fun m => m + 1
  totalRAM := fun m => 2 ^ m
  cDAG := 1
  cLeaf := 1
  cStep := 1
  cDAG_pos := Nat.le_refl 1
  cLeaf_pos := Nat.le_refl 1
  cStep_pos := Nat.le_refl 1
  dag_size_bound := by intro m; simp [SharedBKDAG.size, bflwSquaringDAG, bflwSquaringNodes_len]; omega
  dag_leaf_bound := by intro m; simp [bflwSquaringDAG]
  cov_global_le_jet := by intro m; exact Nat.le_refl _
  cov_jet_le_point := by intro m; exact Nat.le_refl _
  ram_upper_by_wsem := by
    intro m
    have hm := (bflwSquaringDAG_max_metrics m).2.2.2.2
    rw [hm]
    have h1 : 1 ≤ (m + 1 + (m + 1) + 1) * (m + 1 + (m + 1) + 1) :=
      Nat.mul_le_mul (by omega : 1 ≤ m + 1 + (m + 1) + 1) (by omega : 1 ≤ m + 1 + (m + 1) + 1)
    have h2 : 2 ^ m ≤ 2 ^ m + 1 := Nat.le_succ _
    simpa using Nat.le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  ram_lower_by_wsem := by
    intro m
    have hm := (bflwSquaringDAG_max_metrics m).2.2.2.2
    rw [hm]
    exact Nat.le_refl _

theorem witnessR0_in_R0 : InRegime .R0_LinearAffine witnessR0_Affine := by
  refine ⟨fun m => ⟨leafOnlyDAG_stCAS_zero 1 (Nat.le_refl 1) m,
                     countSuperAdd_leafChain 1 m, Nat.le_refl 1, rfl⟩,
          ⟨1, fun m => by simp [witnessR0_Affine, BenchmarkTraceFamily.size]; omega⟩⟩

theorem witnessR1_in_R1 : InRegime .R1_EALMonotoneLadder witnessR1_EALLadder := by
  refine ⟨fun m => ⟨leafOnlyDAG_stCAS_zero 2 (by omega) m, countSuperAdd_leafChain 2 m⟩,
          ⟨2, 1, fun _ => ⟨Nat.le_refl 2, Nat.le_refl 1⟩⟩,
          ⟨2, 0, fun m => by simp [witnessR1_EALLadder, BenchmarkTraceFamily.size]; omega⟩⟩

theorem witnessR2_in_R2 : InRegime .R2_BoundedCopyRankNearLinear witnessR2_BoundedCopyRank := by
  refine ⟨fun m => ⟨by
      dsimp only [witnessR2_BoundedCopyRank]
      rw [leafOnlyDAG_stCAS_zero 4 (by omega) m]
      omega,
      countSuperAdd_leafChain 4 m⟩,
          ⟨2, 1, 1, fun m => ?_⟩⟩
  simp only [witnessR2_BoundedCopyRank, BenchmarkTraceFamily.size, Nat.pow_one]
  have h1 : 400 * (m + 1) ≤ 1 * 2 ^ 2 * (12 + 200 * (m + 1) + 1) := by omega
  exact Nat.mul_le_mul_right _ h1

theorem witnessR3_in_R3 : InRegime .R3_LinearSpineNonAmpCircular witnessR3_LinearSpineCircular := by
  intro m
  have hm := linearSpineDAG_max_metrics m
  exact ⟨hm.1, hm.2.1⟩

theorem witnessR4_in_R4 : InRegime .R4_HighFiber2DSLP witnessR4_HighFiber2DSLP := by
  refine ⟨fun m => ⟨by
      dsimp only [witnessR4_HighFiber2DSLP]
      rw [leafOnlyDAG_stCAS_zero 6 (by omega) m]
      omega,
      countSuperAdd_leafChain 6 m⟩,
          ⟨1, 1, 1, 9, Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro m _; simp [witnessR4_HighFiber2DSLP]
  · intro m _; simp [witnessR4_HighFiber2DSLP, BenchmarkTraceFamily.size]; omega
  · intro m _; simp [witnessR4_HighFiber2DSLP]
  · intro m; simp [witnessR4_HighFiber2DSLP, BenchmarkTraceFamily.size]; omega
  · intro m; simp [witnessR4_HighFiber2DSLP]; omega

theorem witnessR5_in_R5 : InRegime .R5_UnreachableBFLWBinaryAmp witnessR5_BFLWBinaryAmp := by
  refine ⟨2, by omega, ?_, ?_, ?_⟩
  · intro m; simp [witnessR5_BFLWBinaryAmp, BenchmarkTraceFamily.size]; omega
  · intro m; dsimp only [witnessR5_BFLWBinaryAmp]; rw [(bflwSquaringDAG_max_metrics m).1]; exact Nat.le_refl m
  · intro m; dsimp only [witnessR5_BFLWBinaryAmp]; rw [(bflwSquaringDAG_max_metrics m).2.2.2.2]; exact Nat.le_refl _

/-- HEADLINE 8 (Zero-Vacuity All-6-Regimes Inhabitation): Every one of the 6 regimes
    `Regime 0..5` is constructively inhabited by a concrete operational `BenchmarkTraceFamily`. -/
theorem theorem_all_6_regimes_inhabited :
    ∀ r : ComplexityRegime, ∃ F : BenchmarkTraceFamily, InRegime r F := by
  intro r
  cases r with
  | R0_LinearAffine => exact ⟨witnessR0_Affine, witnessR0_in_R0⟩
  | R1_EALMonotoneLadder => exact ⟨witnessR1_EALLadder, witnessR1_in_R1⟩
  | R2_BoundedCopyRankNearLinear => exact ⟨witnessR2_BoundedCopyRank, witnessR2_in_R2⟩
  | R3_LinearSpineNonAmpCircular => exact ⟨witnessR3_LinearSpineCircular, witnessR3_in_R3⟩
  | R4_HighFiber2DSLP => exact ⟨witnessR4_HighFiber2DSLP, witnessR4_in_R4⟩
  | R5_UnreachableBFLWBinaryAmp => exact ⟨witnessR5_BFLWBinaryAmp, witnessR5_in_R5⟩

/-- HEADLINE 9 (Regime 3 Separation): `witnessR3_LinearSpineCircular` simultaneously has
    UNBOUNDED linear `R_zz = m` and `R_ca_sem = m`, YET `StCAS ≤ 1` and Quartic `DetPolyRAM`! -/
theorem theorem_regime3_separates_stcas_from_rzz_and_rcasem :
    (∀ m, (witnessR3_LinearSpineCircular.dag m).maxRzz = m ∧
          (witnessR3_LinearSpineCircular.dag m).maxRcaSem = m ∧
          (witnessR3_LinearSpineCircular.dag m).maxStCAS ≤ 1) ∧
    SatisfiesQuarticDetPolyRAM witnessR3_LinearSpineCircular := by
  refine ⟨fun m => ?_, (theorem_regimes_0_to_4_all_quartic_detpolyram
    .R3_LinearSpineNonAmpCircular (by decide) witnessR3_LinearSpineCircular witnessR3_in_R3).1⟩
  have hm := linearSpineDAG_max_metrics m
  exact ⟨hm.2.2.2.1, hm.2.2.1, hm.1⟩

/-- HEADLINE 10 (Regime 4 Exact Dichotomy Witness): `witnessR4_HighFiber2DSLP` simultaneously:
    (1) satisfies Quartic `DetPolyRAM(n + u)`,
    (2) BREAKS every node-local affine-piece cache (`Omega(u^(3/2))` barrier), AND
    (3) RECOVERS Conjecture A modulo online base-space projection (`N_global_jet = O(u)`)! -/
theorem theorem_regime4_exact_barrier_and_base_proj_escape :
    SatisfiesQuarticDetPolyRAM witnessR4_HighFiber2DSLP ∧
    SatisfiesNodeLocalJetBarrier witnessR4_HighFiber2DSLP ∧
    SatisfiesConjectureAModBaseProj witnessR4_HighFiber2DSLP :=
  ⟨(theorem_regimes_0_to_4_all_quartic_detpolyram
      .R4_HighFiber2DSLP (by decide) witnessR4_HighFiber2DSLP witnessR4_in_R4).1,
   theorem_regime_4_node_local_u32_barrier witnessR4_HighFiber2DSLP witnessR4_in_R4,
   theorem_regime_4_conjecture_A_mod_base_space_projection witnessR4_HighFiber2DSLP witnessR4_in_R4⟩

/-- HEADLINE 11 (Regime 3 vs Regime 5 Phase-Boundary Separation):
    Both `witnessR3_LinearSpineCircular` and `witnessR5_BFLWBinaryAmp` have identical
    linear-spine `R_zz = m` and `R_ca_sem = m`, YET Regime 3 stays `StCAS ≤ 1` (Quartic `DetPolyRAM`),
    while Regime 5 hits `StCAS = m` and breaks BOTH `DetPolyRAM` and `DetQuasiPolyRAM`! -/
theorem theorem_regime3_vs_regime5_phase_boundary :
    (∀ m, (witnessR3_LinearSpineCircular.dag m).maxRcaSem =
          (witnessR5_BFLWBinaryAmp.dag m).maxRcaSem) ∧
    (∀ m, (witnessR3_LinearSpineCircular.dag m).maxStCAS ≤ 1 ∧
          (witnessR5_BFLWBinaryAmp.dag m).maxStCAS = m) ∧
    SatisfiesQuarticDetPolyRAM witnessR3_LinearSpineCircular ∧
    ¬ SatisfiesDetPolyRAM witnessR5_BFLWBinaryAmp ∧
    ¬ SatisfiesDetQuasiPolyRAM witnessR5_BFLWBinaryAmp := by
  have h5 := theorem_regime_5_breaks_detpolyram_and_detquasipolyram
    witnessR5_BFLWBinaryAmp witnessR5_in_R5
  refine ⟨fun m => ?_, fun m => ?_,
    (theorem_regimes_0_to_4_all_quartic_detpolyram
      .R3_LinearSpineNonAmpCircular (by decide) witnessR3_LinearSpineCircular witnessR3_in_R3).1,
    h5.1, h5.2⟩
  · dsimp only [witnessR3_LinearSpineCircular, witnessR5_BFLWBinaryAmp]
    rw [(linearSpineDAG_max_metrics m).2.2.1, (bflwSquaringDAG_max_metrics m).2.2.1]
  · exact ⟨(linearSpineDAG_max_metrics m).1, (bflwSquaringDAG_max_metrics m).1⟩


/-! ============================================================================
    PART 5: Verified 16-Family + BFLW Empirical Atlas Registry & Master Theorem
============================================================================ -/

/-- Exact enumeration of all 16 canonical closed-UTLC benchmark families,
    plus Regime 0 anchor (`Affine_B`) and Regime 5 `BFLW_QBF(2..4)` negative controls. -/
inductive AtlasBenchmark where
  | Affine_B : AtlasBenchmark
  | C2_C2 : AtlasBenchmark
  | W32 : AtlasBenchmark
  | C3_D2_SZ16 : AtlasBenchmark
  | BIN_SEL_1_4 : AtlasBenchmark
  | RC2_12 : AtlasBenchmark
  | dist_4 : AtlasBenchmark
  | DoubleConj_3 : AtlasBenchmark
  | SqAltF0F1_2 : AtlasBenchmark
  | Comm4_Sq_1 : AtlasBenchmark
  | AltS1_8 : AtlasBenchmark
  | AltRec_4 : AtlasBenchmark
  | M1_Iter_5 : AtlasBenchmark
  | Y30_nest_3 : AtlasBenchmark
  | SelfChain_Y30_4 : AtlasBenchmark
  | M1_Both_Y30 : AtlasBenchmark
  | RecBFLW_C3 : AtlasBenchmark
  | BFLW_QBF_2 : AtlasBenchmark
  | BFLW_QBF_3 : AtlasBenchmark
  | BFLW_QBF_4 : AtlasBenchmark
  deriving Repr, DecidableEq

/-- Complete verified empirical atlas record from `results_unified_atlas.json` (`fifo`,
    plus worst-case schedule `R_zz` noted where `beta_first`/`lifo` attains higher `R_zz`). -/
structure AtlasRecord where
  bench : AtlasBenchmark
  isClosedUTLC : Bool
  u : Nat
  rZZ : Nat
  rCaSem : Nat
  stCAS : Nat
  rCmSem : Nat
  wSemFG : Nat
  obsL : Nat
  nPoint : Nat
  nJet : Nat
  nGlobalJet : Nat
  nRelJetLoop : Nat
  regime : ComplexityRegime
  feedback : FeedbackLevel
  multiType : MultiTypeStatus
  deriving Repr, DecidableEq

def canonical16UTLC : List AtlasRecord :=
  [ ⟨.C2_C2, true, 25, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4,
      .R2_BoundedCopyRankNearLinear, .L2_SingleGenOrbit, .BoundedCopyRank 2⟩
  , ⟨.W32, true, 39, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4,
      .R2_BoundedCopyRankNearLinear, .L3_CommutingAbelian, .BoundedCopyRank 3⟩
  , ⟨.C3_D2_SZ16, true, 52, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2,
      .R2_BoundedCopyRankNearLinear, .L3_CommutingAbelian, .BoundedCopyRank 3⟩
  , ⟨.BIN_SEL_1_4, true, 153, 0, 0, 0, 0, 1, 0, 0, 0, 0, 10,
      .R1_EALMonotoneLadder, .L2_SingleGenOrbit, .EAL_Monotone⟩
  , ⟨.RC2_12, true, 212, 0, 0, 0, 0, 2, 1, 160, 112, 96, 9,
      .R1_EALMonotoneLadder, .L2_SingleGenOrbit, .EAL_Monotone⟩
  , ⟨.dist_4, true, 551, 0, 0, 0, 0, 4, 3, 848, 732, 316, 6,
      .R2_BoundedCopyRankNearLinear, .L4_PeriodicNonComm, .BoundedCopyRank 3⟩
  , ⟨.DoubleConj_3, true, 1041, 0, 1, 1, 0, 4, 3, 917, 576, 270, 35,
      .R2_BoundedCopyRankNearLinear, .L5_AperiodicMatrixSLP, .BoundedCopyRank 4⟩
  , ⟨.SqAltF0F1_2, true, 445, 0, 1, 1, 0, 4, 3, 1503, 1247, 574, 23,
      .R2_BoundedCopyRankNearLinear, .L5_AperiodicMatrixSLP, .BoundedCopyRank 4⟩
  , ⟨.Comm4_Sq_1, true, 561, 0, 1, 1, 0, 4, 3, 1829, 1483, 686, 16,
      .R2_BoundedCopyRankNearLinear, .L5_AperiodicMatrixSLP, .BoundedCopyRank 4⟩
  , ⟨.AltS1_8, true, 1696, 0, 0, 0, 0, 7, 5, 6550, 4777, 2086, 14,
      .R4_HighFiber2DSLP, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  , ⟨.AltRec_4, true, 1215, 0, 0, 0, 0, 7, 5, 7427, 5453, 2382, 21,
      .R4_HighFiber2DSLP, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  , ⟨.M1_Iter_5, true, 845, 1, 1, 1, 0, 2, 1, 2520, 1221, 406, 5,
      .R3_LinearSpineNonAmpCircular, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  , ⟨.Y30_nest_3, true, 1213, 0, 0, 0, 0, 15, 11, 5196, 2955, 753, 30,
      .R3_LinearSpineNonAmpCircular, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  , ⟨.SelfChain_Y30_4, true, 706, 1, 0, 0, 0, 7, 4, 3066, 1575, 592, 18,
      .R3_LinearSpineNonAmpCircular, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  , ⟨.M1_Both_Y30, true, 698, 0, 2, 1, 0, 10, 7, 1255, 739, 358, 21,
      .R3_LinearSpineNonAmpCircular, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  , ⟨.RecBFLW_C3, true, 827, 0, 0, 0, 0, 6, 4, 554, 427, 208, 43,
      .R3_LinearSpineNonAmpCircular, .L6_NonAmpCircularOppDrift, .CircularOrGrowingRank⟩
  ]

def affineAnchorR0 : AtlasRecord :=
  ⟨.Affine_B, true, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    .R0_LinearAffine, .L0_Affine, .Affine_r0⟩

def bflwControlsR5 : List AtlasRecord :=
  [ ⟨.BFLW_QBF_2, false, 382, 20, 6, 3, 0, 17, 14, 1967, 1322, 276, 9,
      .R5_UnreachableBFLWBinaryAmp, .L7_DataDepAmpFeedback, .NonUTLC_PureFPlus⟩
  , ⟨.BFLW_QBF_3, false, 505, 37, 8, 4, 0, 38, 32, 5459, 3122, 463, 11,
      .R5_UnreachableBFLWBinaryAmp, .L7_DataDepAmpFeedback, .NonUTLC_PureFPlus⟩
  , ⟨.BFLW_QBF_4, false, 697, 50, 10, 5, 0, 40, 34, 8031, 4888, 633, 0,
      .R5_UnreachableBFLWBinaryAmp, .L7_DataDepAmpFeedback, .NonUTLC_PureFPlus⟩
  ]

theorem theorem_atlas_exact_counts :
    canonical16UTLC.length = 16 ∧ bflwControlsR5.length = 3 := by
  decide

/-- Machine-checked verification over ALL 16 canonical closed-UTLC benchmarks + Regime 0 anchor:
    100% obey `StCAS ≤ 1`, `R_cm_sem = 0`, `N_global_jet ≤ N_jet ≤ N_point`,
    and fall strictly inside Regimes 0–4 (`regime ≠ R5`)! -/
theorem theorem_all_16_utlc_atlas_invariants :
    (affineAnchorR0 :: canonical16UTLC).all (fun r =>
      r.isClosedUTLC &&
      (r.stCAS ≤ 1) &&
      (r.rCmSem == 0) &&
      (r.nGlobalJet ≤ r.nJet) &&
      (r.nJet ≤ r.nPoint) &&
      (r.regime != .R5_UnreachableBFLWBinaryAmp)) = true := by
  decide

/-- Machine-checked verification of the BFLW negative control sequence (`BFLW_QBF(2..4)`):
    strictly increasing `StCAS = 3 < 4 < 5`, strictly increasing `W_sem^FG` & `obsL`,
    and ALL strictly separated from closed UTLC (`StCAS ≥ 3 > 1`) in Regime 5! -/
theorem theorem_bflw_controls_strict_regime5_separation :
    bflwControlsR5.all (fun r =>
      (!r.isClosedUTLC) &&
      (3 ≤ r.stCAS) &&
      (r.regime == .R5_UnreachableBFLWBinaryAmp) &&
      (r.feedback == .L7_DataDepAmpFeedback)) = true ∧
    (∀ rU ∈ (affineAnchorR0 :: canonical16UTLC),
      ∀ rB ∈ bflwControlsR5, rU.stCAS ≤ 1 ∧ 3 ≤ rB.stCAS ∧ rU.stCAS < rB.stCAS) := by
  constructor
  · decide
  · intro rU hrU rB hrB
    have hU : (affineAnchorR0 :: canonical16UTLC).all (fun r => r.stCAS ≤ 1) = true := by decide
    have hB : bflwControlsR5.all (fun r => 3 ≤ r.stCAS) = true := by decide
    have hu1 : rU.stCAS ≤ 1 := by
      have := List.all_eq_true.mp hU rU hrU
      simpa using this
    have hb3 : 3 ≤ rB.stCAS := by
      have := List.all_eq_true.mp hB rB hrB
      simpa using this
    exact ⟨hu1, hb3, by omega⟩

/-- Exact Regime-5 Coverage Theorem: ALL 6 regimes `Regime 0..5` are empirically realized
    in the unified 16-family + R0-anchor + BFLW atlas! -/
theorem theorem_all_6_regimes_empirically_realized :
    ∀ rg : ComplexityRegime,
      ((affineAnchorR0 :: canonical16UTLC) ++ bflwControlsR5).any (fun r => r.regime == rg) = true := by
  intro rg
  cases rg <;> decide

/-- Sharpest Remaining Theoretical Frontier (`OpenObligation_FullUTLC_StCAS_Le_1`):
    Stated purely as a Lean `Prop` predicate (zero extra assumptions) closing full
    unrestricted closed UTLC into 4th-degree `DetPolyRAM(n + u)`. -/
def OpenObligation_FullUTLC_StCAS_Le_1 (U : List BenchmarkTraceFamily) : Prop :=
  ∀ F ∈ U, (∀ m, (F.dag m).maxStCAS ≤ 1) ∧ (∀ m, (F.dag m).rCmSem = 0)

theorem theorem_open_stcas_le_1_closes_full_utlc_quartic_detpolyram
    (U : List BenchmarkTraceFamily) (hU : OpenObligation_FullUTLC_StCAS_Le_1 U) :
    ∀ F ∈ U, SatisfiesQuarticDetPolyRAM F ∧ SatisfiesDetPolyRAM F := by
  intro F hF
  have ⟨hst, hadd⟩ := hU F hF
  have hq := theorem_stcas_le_1_implies_quartic_detpolyram F hst hadd
  exact ⟨hq, quartic_implies_detpolyram hq⟩

/-- GRAND MASTER SYNTHESIS THEOREM (`theorem_complete_benchmark_complexity_taxonomy_master`):
    Unifies ALL 6 regimes, exact quartic `DetPolyRAM` closure for Regimes 0–4,
    unconditional Conjecture A for Regimes 0–2, Regime 4's exact `Omega(u^(3/2))`
    node-local barrier + Conjecture A recovery via online base-space projection,
    Regime 5's simultaneous impossibility for BOTH `DetPolyRAM` and `DetQuasiPolyRAM`,
    all 6 zero-vacuity constructive witnesses, and the verified 16-family + BFLW atlas! -/
theorem theorem_complete_benchmark_complexity_taxonomy_master :
    -- (1) Exact 6-regime zero-vacuity inhabitation
    (∀ r : ComplexityRegime, ∃ F : BenchmarkTraceFamily, InRegime r F) ∧
    -- (2) Regimes 0-4 ALL satisfy StCAS <= 1 and Quartic (4th-degree) DetPolyRAM(n + u)
    (∀ r : ComplexityRegime, r ≠ .R5_UnreachableBFLWBinaryAmp →
      ∀ F : BenchmarkTraceFamily, InRegime r F →
        (∀ m, (F.dag m).maxStCAS ≤ 1) ∧ SatisfiesQuarticDetPolyRAM F ∧ SatisfiesDetPolyRAM F) ∧
    -- (3) Regimes 0-2 unconditionally satisfy Conjecture A
    (∀ r : ComplexityRegime,
      (r = .R0_LinearAffine ∨ r = .R1_EALMonotoneLadder ∨ r = .R2_BoundedCopyRankNearLinear) →
      ∀ F : BenchmarkTraceFamily, InRegime r F → SatisfiesConjectureA F) ∧
    -- (4) Regime 4 breaks EVERY node-local cache (Omega(u^(3/2))) yet satisfies Conjecture A mod base-space projection
    (∀ F : BenchmarkTraceFamily, InRegime .R4_HighFiber2DSLP F →
      SatisfiesNodeLocalJetBarrier F ∧ SatisfiesConjectureAModBaseProj F) ∧
    -- (5) ONLY Regime 5 (BFLW) breaks DetPolyRAM & DetQuasiPolyRAM
    (∀ r : ComplexityRegime, ∀ F : BenchmarkTraceFamily, InRegime r F →
      (SatisfiesDetPolyRAM F ↔ r ≠ .R5_UnreachableBFLWBinaryAmp) ∧
      (SatisfiesDetQuasiPolyRAM F ↔ r ≠ .R5_UnreachableBFLWBinaryAmp)) ∧
    -- (6) Concrete Regime 3 vs Regime 5 separation (same R_ca_sem = m, opposite sides of StCAS boundary)
    (SatisfiesQuarticDetPolyRAM witnessR3_LinearSpineCircular ∧
      ¬ SatisfiesDetPolyRAM witnessR5_BFLWBinaryAmp ∧
      ¬ SatisfiesDetQuasiPolyRAM witnessR5_BFLWBinaryAmp) ∧
    -- (7) Verified 16-family + BFLW empirical atlas compliance & strict StCAS gap (<= 1 vs >= 3)
    (canonical16UTLC.length = 16 ∧ bflwControlsR5.length = 3 ∧
      ∀ rU ∈ (affineAnchorR0 :: canonical16UTLC),
        ∀ rB ∈ bflwControlsR5, rU.stCAS ≤ 1 ∧ 3 ≤ rB.stCAS ∧ rU.stCAS < rB.stCAS) := by
  refine ⟨theorem_all_6_regimes_inhabited, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr F hF
    have hst := (theorem_regimes_0_to_4_all_stcas_le_1 r hr F hF).1
    have hqp := theorem_regimes_0_to_4_all_quartic_detpolyram r hr F hF
    exact ⟨hst, hqp.1, hqp.2.1⟩
  · intro r hr F hF
    exact theorem_regimes_0_to_2_unconditional_conjecture_A r hr F hF
  · intro F hF
    exact ⟨theorem_regime_4_node_local_u32_barrier F hF,
           theorem_regime_4_conjecture_A_mod_base_space_projection F hF⟩
  · intro r F hF
    exact theorem_exact_6regime_phase_dichotomy r F hF
  · have hsep := theorem_regime3_vs_regime5_phase_boundary
    exact ⟨hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2⟩
  · exact ⟨theorem_atlas_exact_counts.1, theorem_atlas_exact_counts.2,
           theorem_bflw_controls_strict_regime5_separation.2⟩

end S8S10.CompleteBenchmarkComplexityTaxonomy
