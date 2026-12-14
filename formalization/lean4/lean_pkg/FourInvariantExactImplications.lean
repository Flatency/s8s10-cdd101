/-
  FourInvariantExactImplications.lean
  Candidate 101 (`s8s10-cdd101`) — Sprint 35, Track 35Q
  Division V (Proof-Theoretic Unification):
  Exact Implication Web Between the 5 `DetPolyRAM` Structural Invariants
  on Operational S8S10 Nets.

  Standalone `Init`-only Lean 4.24.0 mechanization (zero Mathlib, zero external
  dependencies, zero custom postulates, zero unproven holes, strictly total).

  Contents:
  - Part 0 : Constructive pure-`Nat` / `Int` arithmetic, `log2Nat`, polynomial &
             quasi-polynomial dominance lemmas, and `ExpGrade := Int × Int` algebra.
  - Part 1 : Concrete Ladder-Compressed Free-Group Ropes (`CompressedRope`,
             `LadderBlock`, `LadderCompressed`) and first-principles exact two-sided
             duality between Division I's ladder-quotiented cocycle rank
             `ladRank` (`‖J̄_g‖_lad`) and Division V's ladder-compressed free-group
             semantic width `W_sem^FG`.
  - Part 2 : `UnifiedS8S10DAG` — ONE operational S8S10 shared rope DAG model
             carrying all 5 invariants simultaneously (`inv_GAL`, `d_align`,
             `R_zz` & `R_ca`, `ladRank`, `W_sem^FG`), the Girard zero-grade cut
             dichotomy, the unified `ampDepth` bottleneck law, and the inductive
             shared-DAG width envelope theorem.
  - Part 3 : Operational S8S10 Execution Traces (`S8S10OperationalTrace`) &
             Trace Universes (`S8S10TraceUniverse`), Exact Quantitative Dominance
             Theorems:
             - `gal92_levelInversions_bounds_WsemFG` (explicit exponent `2^(2 + L)`)
             - `fifo_dalign_bounds_WsemFG` (explicit exponent `2^D` and `2^(D + 1) - 1`)
             - `girard_rca_bounds_WsemFG` (explicit exponent `2^R`; **4th-degree
               `DetPolyRAM` at `R ≤ 1`** and **cubic `DetPolyRAM` at `R = 0`**!)
             - `ladder_cocycle_bounds_WsemFG` (`PolyBound(ladRank) ↔ PolyBound(W_sem^FG)`
               and `QuasiPolyBound(ladRank) ↔ QuasiPolyBound(W_sem^FG)`)
             - `wsemFG_poly_implies_det_polyram` (`PolyBound(W_sem^FG)` alone closes
               unconditional `FullUTLC_DetPolyRAM(n + u)`)
             - `quasipolyram_collapse_theorem` (`O(log log u)` on ANY of
               `(inv_GAL, d_align, R_ca)` ⇒ `QuasiPolyBound(W_sem^FG)`
               ⇔ `QuasiPolyBound(ladRank)` ⇒ `FullUTLC_DetQuasiPolyRAM(n + u)`).
  - Part 4 : Concrete Operational S8S10 DAG Witnesses (`UnifiedS8S10DAG` instances):
             - Linearly-chained super-additive spine (`linearAmplifyingSpineDAG`):
               `inv_GAL = d_align = R_ca = R_zz = d → ∞` while `W_sem^FG = O(u)`
               and `ladRank = O(u)`!
             - Parametrized additive operational spine (`additiveFlagSpineDAG`):
               realizes all 7 non-degenerate combinations of `(GAL, Align, Girard)`!
             - Stratified closed-UTLC DAG (`stratifiedUTLCDAG`): `R_zz = 0, R_ca = 1`,
               `inv_GAL = 0, d_align = 1`, linear `W_sem^FG`!
             - Two-way `R_zz` vs `R_ca` separation DAGs (`oppDriftAmpChainDAG` with
               `R_zz = 0, R_ca = d` vs `nonAmpZeroChainDAG` with `R_ca = 0, R_zz = d`).
             - Unstratified BFLW self-conjugation DAG (`bflwSelfConjDAG`):
               exponential `W_sem^FG = B * 2^d` beating every polynomial AND every
               quasi-polynomial bound!
  - Part 5 : Headline Unification & Complete Implication Web Theorems:
             - `weakest_sufficient_invariant_theorem`
             - `three_structural_invariants_pairwise_independent_on_s8s10`
             - `rzz_and_rca_incomparable_on_s8s10`
             - `triple_obstruction_necessity_theorem`
             - `bflw_exponential_nonvacuity_theorem`
             - `complete_16row_implication_truth_table`
             - `track35q_five_invariant_implication_web_master`.
-/

namespace S8S10.FourInvariantExactImplications

/-! ============================================================================
    PART 0: Constructive Pure-`Nat` / `Int` Arithmetic, `log2Nat`, & `ExpGrade`
    ============================================================================ -/

def log2Nat (n : Nat) : Nat :=
  if _h : n < 2 then 0
  else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by
  unfold log2Nat; rfl

theorem log2Nat_one : log2Nat 1 = 0 := by
  unfold log2Nat; rfl

theorem log2Nat_of_ge_two {n : Nat} (h : 2 ≤ n) :
    log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k :=
  Nat.pow_le_pow_left h k

theorem pow_mono_exp {a e₁ e₂ : Nat} (ha : 1 ≤ a) (h : e₁ ≤ e₂) : a ^ e₁ ≤ a ^ e₂ :=
  Nat.pow_le_pow_right ha h

theorem pow2_le_pow2_succ_sub_one (d : Nat) : 2 ^ d ≤ 2 ^ (d + 1) - 1 := by
  have hpos := pow2_pos d
  rw [Nat.pow_succ]
  omega

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this; simp [log2Nat_one]
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_of_ge_two hge, Nat.add_comm, Nat.pow_succ]
      have hdiv : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      have ih1 := ih (n / 2) hlt hdiv
      omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · have h0 : log2Nat n = 0 := by unfold log2Nat; simp [h2]
      rw [h0]; omega
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_of_ge_two hge]
      have hlt : n / 2 < n := by omega
      have ih1 := ih (n / 2) hlt
      have heq : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      omega

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a < 2
    · have h0 : log2Nat a = 0 := by unfold log2Nat; simp [ha]
      rw [h0]; exact Nat.zero_le _
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_of_ge_two ha2, log2Nat_of_ge_two hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have ih1 := ih (a / 2) (by omega) hdiv
      omega

theorem log2Nat_le_self : ∀ n : Nat, log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · have h0 : log2Nat n = 0 := by unfold log2Nat; simp [h2]
      omega
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_of_ge_two hge]
      have ih1 := ih (n / 2) (by omega)
      omega

theorem log2Nat_pow2 : ∀ k : Nat, log2Nat (2 ^ k) = k := by
  intro k
  induction k with
  | zero => simp [log2Nat_one]
  | succ k ih =>
    have hge : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have := pow2_pos k
      omega
    rw [log2Nat_of_ge_two hge]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, ih]
    omega

theorem log2Nat_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ (k + 1)) : log2Nat n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [log2Nat_zero]
  · have h1 : 1 ≤ n := by omega
    have hpow := pow2_log2Nat_le n h1
    by_cases hle : log2Nat n ≤ k
    · exact hle
    · exfalso
      have hgt : k + 1 ≤ log2Nat n := by omega
      have h2 := pow2_mono hgt
      omega

theorem id_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have := pow2_pos k
    omega

theorem lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have := pow2_pos k
    omega

theorem sq_le_pow2 : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 4
    · have : m = 3 := by omega
      subst this; decide
    · have hm4 : 4 ≤ m := by omega
      have ihm := ih hm4
      rw [Nat.pow_succ]
      have h2m : 2 * m + 1 ≤ m * m := by
        have h4m : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm4
        omega
      calc
        (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ ≤ m * m + m * m := Nat.add_le_add_left h2m (m * m)
        _ = m * m * 2 := by omega
        _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 ihm

theorem pow2_beats_any_poly (d C : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ C * m ^ d < 2 ^ m := by
  let s := d + C + 4
  let m := 2 ^ s
  refine ⟨m, ?_, ?_⟩
  · have hs : 1 ≤ s := by omega
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := pow2_mono hs
  · have hC : C < 2 ^ C := lt_pow2 C
    have hm_ge_sq : s * s ≤ m := sq_le_pow2 s (by omega)
    have hexp : C + s * d < s * s := by
      have h1 : s * d + s * (C + 4) = s * s := by
        rw [← Nat.mul_add]
        have : d + (C + 4) = s := by omega
        rw [this]
      have h2 : C < s * (C + 4) := by
        have hs4 : 4 ≤ s := by omega
        have h3 : 4 * (C + 4) ≤ s * (C + 4) := Nat.mul_le_mul_right (C + 4) hs4
        omega
      omega
    have hexp_lt : C + s * d < m := Nat.lt_of_lt_of_le hexp hm_ge_sq
    calc
      C * m ^ d < 2 ^ C * m ^ d := Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (pow2_pos s))
      _ = 2 ^ C * 2 ^ (s * d) := by rw [← Nat.pow_mul]
      _ = 2 ^ (C + s * d) := (Nat.pow_add 2 C (s * d)).symm
      _ < 2 ^ m := by
        have hpow : 2 ^ (C + s * d + 1) ≤ 2 ^ m := pow2_mono hexp_lt
        have hpos := pow2_pos (C + s * d)
        have hstrict : 2 ^ (C + s * d) < 2 ^ (C + s * d + 1) := by
          rw [Nat.pow_succ]; omega
        exact Nat.lt_of_lt_of_le hstrict hpow

theorem linear_beats_log (F : Nat) :
    ∃ d : Nat, 4 ≤ d ∧ F * (log2Nat (d + 3) + 2) < d := by
  obtain ⟨k, hk2, hgt⟩ := pow2_beats_any_poly 1 (F * 4 + 16)
  refine ⟨2 ^ k, ?_, ?_⟩
  · have hk2' : 2 ≤ k := hk2
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := pow2_mono hk2'
  · have hlt : 2 ^ k + 3 < 2 ^ (k + 2) := by
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := pow2_mono hk2
      have hpow : 2 ^ (k + 2) = 2 ^ k * 4 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      omega
    have hlog : log2Nat (2 ^ k + 3) ≤ k + 1 := log2Nat_le_of_lt_pow2 hlt
    have hk4 : log2Nat (2 ^ k + 3) + 2 ≤ 4 * k := by omega
    have hmul : F * (log2Nat (2 ^ k + 3) + 2) ≤ F * (4 * k) :=
      Nat.mul_le_mul_left F hk4
    have h2 : F * (4 * k) ≤ (F * 4 + 16) * k ^ 1 := by
      rw [Nat.pow_one, Nat.add_mul, Nat.mul_assoc]
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans hmul h2) hgt

theorem pow2_beats_quasipoly (C c : Nat) :
    ∃ d : Nat, 4 ≤ d ∧ 2 ^ (C * (log2Nat (d + 3) + 1) ^ c) < 2 ^ d := by
  obtain ⟨k, hk2, hgt⟩ := pow2_beats_any_poly c (C * 3 ^ c + 1)
  refine ⟨2 ^ k, ?_, ?_⟩
  · calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := pow2_mono hk2
  · have hlt : 2 ^ k + 3 < 2 ^ (k + 2) := by
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := pow2_mono hk2
      have hpow : 2 ^ (k + 2) = 2 ^ k * 4 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      omega
    have hlog : log2Nat (2 ^ k + 3) ≤ k + 1 := log2Nat_le_of_lt_pow2 hlt
    have h3k : log2Nat (2 ^ k + 3) + 1 ≤ 3 * k := by omega
    have hexp : C * (log2Nat (2 ^ k + 3) + 1) ^ c < 2 ^ k := by
      calc
        C * (log2Nat (2 ^ k + 3) + 1) ^ c
            ≤ C * (3 * k) ^ c := Nat.mul_le_mul_left C (pow_mono_base h3k)
        _ = C * (3 ^ c * k ^ c) := by rw [Nat.mul_pow]
        _ = (C * 3 ^ c) * k ^ c := (Nat.mul_assoc _ _ _).symm
        _ ≤ (C * 3 ^ c + 1) * k ^ c := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ k := hgt
    have hpow : 2 ^ (C * (log2Nat (2 ^ k + 3) + 1) ^ c + 1) ≤ 2 ^ (2 ^ k) :=
      pow2_mono hexp
    have hpos := pow2_pos (C * (log2Nat (2 ^ k + 3) + 1) ^ c)
    have hstrict : 2 ^ (C * (log2Nat (2 ^ k + 3) + 1) ^ c) <
        2 ^ (C * (log2Nat (2 ^ k + 3) + 1) ^ c + 1) := by
      rw [Nat.pow_succ]; omega
    exact Nat.lt_of_lt_of_le hstrict hpow

theorem pow2_of_loglog_bound {N d c d0 : Nat}
    (hd : d ≤ c * log2Nat (log2Nat (N + 2) + 2) + d0) :
    2 ^ d ≤ 2 ^ d0 * (log2Nat (N + 2) + 2) ^ c := by
  have h1 : 2 ^ d ≤ 2 ^ (c * log2Nat (log2Nat (N + 2) + 2) + d0) := pow2_mono hd
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (c * log2Nat (log2Nat (N + 2) + 2))) (2 ^ d0)] at h1
  have h2 : 2 ^ (c * log2Nat (log2Nat (N + 2) + 2)) ≤ (log2Nat (N + 2) + 2) ^ c := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact pow_mono_base (pow2_log2Nat_le (log2Nat (N + 2) + 2) (by omega))
  exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 ^ d0) h2)

theorem log2Nat_pow_bound (a d : Nat) :
    a ^ d ≤ 2 ^ (d * (log2Nat a + 1)) := by
  have h1 : a ≤ 2 ^ (log2Nat a + 1) := Nat.le_of_lt (lt_pow2_log2Nat_succ a)
  calc
    a ^ d ≤ (2 ^ (log2Nat a + 1)) ^ d := pow_mono_base h1
    _ = 2 ^ ((log2Nat a + 1) * d) := (Nat.pow_mul 2 (log2Nat a + 1) d).symm
    _ = 2 ^ (d * (log2Nat a + 1)) := by rw [Nat.mul_comm]

theorem poly_implies_quasipoly (C d N : Nat) :
    C * (N + 1) ^ d ≤ 2 ^ ((C + d + 2) * (log2Nat (N + 2) + 1)) := by
  have hC : C ≤ 2 ^ C := id_le_pow2 C
  have h1 : (N + 1) ^ d ≤ 2 ^ (d * (log2Nat (N + 1) + 1)) := log2Nat_pow_bound (N + 1) d
  have hlog : log2Nat (N + 1) ≤ log2Nat (N + 2) := log2Nat_mono (by omega)
  have h2 : d * (log2Nat (N + 1) + 1) ≤ d * (log2Nat (N + 2) + 1) :=
    Nat.mul_le_mul_left d (Nat.add_le_add_right hlog 1)
  have h3 : (N + 1) ^ d ≤ 2 ^ (d * (log2Nat (N + 2) + 1)) :=
    Nat.le_trans h1 (pow2_mono h2)
  have h4 : C * (N + 1) ^ d ≤ 2 ^ C * 2 ^ (d * (log2Nat (N + 2) + 1)) :=
    Nat.mul_le_mul hC h3
  rw [← Nat.pow_add] at h4
  have hexp : C + d * (log2Nat (N + 2) + 1) ≤ (C + d + 2) * (log2Nat (N + 2) + 1) := by
    have hl : 1 ≤ log2Nat (N + 2) + 1 := by omega
    have hCm : C ≤ C * (log2Nat (N + 2) + 1) := Nat.le_mul_of_pos_right C hl
    rw [Nat.add_mul, Nat.add_mul]
    omega
  exact Nat.le_trans h4 (pow2_mono hexp)

theorem poly_compose_bound (C1 C2 d1 d2 N : Nat) :
    (C1 * (N + 1) ^ d1 + 1) * (C2 * (N + 1) ^ d2 + 1) ≤
      (C1 + 1) * (C2 + 1) * (N + 1) ^ (d1 + d2) := by
  have hN1 : 1 ≤ (N + 1) ^ d1 := Nat.pow_pos (by omega)
  have hN2 : 1 ≤ (N + 1) ^ d2 := Nat.pow_pos (by omega)
  have h1 : C1 * (N + 1) ^ d1 + 1 ≤ (C1 + 1) * (N + 1) ^ d1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : C2 * (N + 1) ^ d2 + 1 ≤ (C2 + 1) * (N + 1) ^ d2 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc
    (C1 * (N + 1) ^ d1 + 1) * (C2 * (N + 1) ^ d2 + 1)
        ≤ ((C1 + 1) * (N + 1) ^ d1) * ((C2 + 1) * (N + 1) ^ d2) := Nat.mul_le_mul h1 h2
    _ = (C1 + 1) * (C2 + 1) * ((N + 1) ^ d1 * (N + 1) ^ d2) := by ac_rfl
    _ = (C1 + 1) * (C2 + 1) * (N + 1) ^ (d1 + d2) := by rw [← Nat.pow_add]

theorem base_pow_monotone {C C0 N E E0 : Nat}
    (hC : C ≤ C0) (hN : 1 ≤ N) (hE : E ≤ E0) :
    (C * N) ^ E ≤ (C0 + 1) ^ E0 * N ^ E0 := by
  have h1 : C * N ≤ (C0 + 1) * N := Nat.mul_le_mul_right N (by omega)
  have h2 : 1 ≤ (C0 + 1) * N := Nat.mul_pos (by omega) hN
  calc
    (C * N) ^ E ≤ ((C0 + 1) * N) ^ E := pow_mono_base h1
    _ ≤ ((C0 + 1) * N) ^ E0 := pow_mono_exp h2 hE
    _ = (C0 + 1) ^ E0 * N ^ E0 := Nat.mul_pow (C0 + 1) N E0

/-- Girard exponential-box grade (exact Thompson-F abelianization `ab = (a0, sh) ∈ Int × Int`). -/
abbrev ExpGrade := Int × Int

def gradeZero : ExpGrade := (0, 0)

def gradeAdd (g1 g2 : ExpGrade) : ExpGrade := (g1.1 + g2.1, g1.2 + g2.2)

def gradeNeg (g : ExpGrade) : ExpGrade := (-g.1, -g.2)

def gradeLift (m : Nat) (g : ExpGrade) : ExpGrade :=
  if m = 0 then g else (0, g.2)

def isZeroGrade (g : ExpGrade) : Bool := (g.1 == 0) && (g.2 == 0)

theorem isZeroGrade_iff (g : ExpGrade) : isZeroGrade g = true ↔ g = gradeZero := by
  rcases g with ⟨a, b⟩
  simp [isZeroGrade, gradeZero]

theorem isZeroGrade_zero : isZeroGrade gradeZero = true := rfl

theorem gradeAdd_comm (g1 g2 : ExpGrade) : gradeAdd g1 g2 = gradeAdd g2 g1 := by
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  simp only [gradeAdd, Prod.mk.injEq]
  exact ⟨Int.add_comm a1 a2, Int.add_comm b1 b2⟩

theorem gradeAdd_zero_left (g : ExpGrade) : gradeAdd gradeZero g = g := by
  rcases g with ⟨a, b⟩; simp [gradeAdd, gradeZero]

theorem gradeAdd_zero_right (g : ExpGrade) : gradeAdd g gradeZero = g := by
  rcases g with ⟨a, b⟩; simp [gradeAdd, gradeZero]

theorem gradeNeg_involutive (g : ExpGrade) : gradeNeg (gradeNeg g) = g := by
  rcases g with ⟨a, b⟩; simp [gradeNeg]

theorem gradeNeg_zero : gradeNeg gradeZero = gradeZero := rfl

theorem gradeNeg_ne_zero {g : ExpGrade} (h : g ≠ gradeZero) : gradeNeg g ≠ gradeZero := by
  intro heq
  apply h
  have h1 := congrArg gradeNeg heq
  rw [gradeNeg_involutive, gradeNeg_zero] at h1
  exact h1

theorem grade_add_eq_zero_iff (g1 g2 : ExpGrade) :
    gradeAdd g1 g2 = gradeZero ↔ g2 = gradeNeg g1 := by
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩


/-! ============================================================================
    PART 1: Concrete Ladder-Compressed Free-Group Ropes (`CompressedRope`) &
            First-Principles Exact Duality Between `ladRank` and `W_sem^FG`
    ============================================================================ -/

/-- A single block in a ladder-compressed free-group normal form of an S8S10 rope element:
    - `regularLadder shift mult`: periodic shift-ladder run (zero irregularity defect in the
      ladder-quotiented cocycle `J̄_g`, `1` compressed block in `W_sem^FG`);
    - `irregDefect weight hPos`: irreducible non-ladder cocycle defect with weight `1 ≤ weight`
      (contributes `weight` to `‖J̄_g‖_lad`, `1` compressed block in `W_sem^FG`). -/
inductive LadderBlock where
  | regularLadder (shift : Int) (mult : Nat)
  | irregDefect   (weight : Nat) (hPos : 1 ≤ weight)
  deriving DecidableEq, Repr

/-- Ladder-compressed free-group semantic width `W_sem^FG` of a block sequence (at least `1`
    for the identity wire). -/
def ropeWsemFG (bs : List LadderBlock) : Nat :=
  max 1 bs.length

/-- Ladder-quotiented irregularity cocycle rank `‖J̄_g‖_lad` of a block sequence:
    sums the weights of all irregular non-ladder defects while annihilating regular ladders. -/
def ropeLadRank : List LadderBlock → Nat
  | [] => 0
  | .regularLadder _ _ :: rest => ropeLadRank rest
  | .irregDefect w _ :: rest   => w + ropeLadRank rest

/-- Maximal ladder-compression normal-form invariant:
    at most `K_lad` consecutive `regularLadder` blocks appear without an intervening irregular
    defect (adjacent periodic runs of the same shift ladder are merged), and each irregular
    defect block carries weight at most `M_def`. -/
inductive LadderCompressed (K_lad M_def : Nat) : Nat → List LadderBlock → Prop where
  | nil {run : Nat} (hrun : run ≤ K_lad) :
      LadderCompressed K_lad M_def run []
  | cons_reg {run : Nat} (s : Int) (m : Nat) {rest : List LadderBlock}
      (hrun : run + 1 ≤ K_lad)
      (hrest : LadderCompressed K_lad M_def (run + 1) rest) :
      LadderCompressed K_lad M_def run (.regularLadder s m :: rest)
  | cons_def {run : Nat} (w : Nat) (hPos : 1 ≤ w) {rest : List LadderBlock}
      (hrun : run ≤ K_lad)
      (hw : w ≤ M_def)
      (hrest : LadderCompressed K_lad M_def 0 rest) :
      LadderCompressed K_lad M_def run (.irregDefect w hPos :: rest)

theorem ladderCompressed_ladRank_le_mul_len {K_lad M_def run : Nat} {bs : List LadderBlock}
    (hc : LadderCompressed K_lad M_def run bs) :
    ropeLadRank bs ≤ M_def * bs.length := by
  induction hc with
  | nil _ => simp [ropeLadRank]
  | @cons_reg run s m rest _ _ ih =>
    simp only [ropeLadRank, List.length_cons]
    have hmono : M_def * rest.length ≤ M_def * (rest.length + 1) := Nat.mul_le_mul_left M_def (by omega)
    exact Nat.le_trans ih hmono
  | cons_def w _ _ hw _ ih =>
    simp only [ropeLadRank, List.length_cons, Nat.mul_succ]
    omega

theorem ladderCompressed_len_add_run_le {K_lad M_def run : Nat} {bs : List LadderBlock}
    (hc : LadderCompressed K_lad M_def run bs) :
    bs.length + run ≤ (K_lad + 1) * ropeLadRank bs + K_lad := by
  induction hc with
  | nil hrun =>
    simp only [List.length_nil, ropeLadRank, Nat.mul_zero, Nat.zero_add]
    omega
  | cons_reg s m _ _ ih =>
    simp only [List.length_cons, ropeLadRank]
    omega
  | cons_def w hPos hrun _ _ ih =>
    simp only [List.length_cons, ropeLadRank, Nat.mul_add]
    have hmul : K_lad + 1 ≤ (K_lad + 1) * w := Nat.le_mul_of_pos_right (K_lad + 1) hPos
    omega

/-- **First-Principles Concrete Ladder-Cocycle Duality (`[机证]`):**
    For EVERY maximally ladder-compressed free-group rope `bs` (`LadderCompressed K_lad M_def 0 bs`),
    the ladder-quotiented irregularity cocycle rank `‖J̄_g‖_lad` and the ladder-compressed
    free-group semantic width `W_sem^FG` obey exact two-sided linear inequalities:
      `ropeLadRank bs ≤ M_def * ropeWsemFG bs`   AND
      `ropeWsemFG bs  ≤ (K_lad + 1) * ropeLadRank bs + (K_lad + 1)`! -/
theorem compressedRope_ladRank_WsemFG_exact_equiv
    {K_lad M_def : Nat} {bs : List LadderBlock}
    (hc : LadderCompressed K_lad M_def 0 bs) :
    ropeLadRank bs ≤ M_def * ropeWsemFG bs ∧
    ropeWsemFG bs ≤ (K_lad + 1) * ropeLadRank bs + (K_lad + 1) := by
  have h1 := ladderCompressed_ladRank_le_mul_len hc
  have h2 := ladderCompressed_len_add_run_le hc
  unfold ropeWsemFG
  constructor
  · exact Nat.le_trans h1 (Nat.mul_le_mul_left M_def (Nat.le_max_right 1 bs.length))
  · omega

/-- Constructive regular shift-ladder witness: a pure shift-ladder block has `ladRank = 0`
    and `W_sem^FG = 1` regardless of its shift exponent `mult`! -/
theorem pure_shift_ladder_zero_ladRank (s : Int) (mult : Nat) :
    LadderCompressed 1 1 0 [.regularLadder s mult] ∧
    ropeLadRank [.regularLadder s mult] = 0 ∧
    ropeWsemFG [.regularLadder s mult] = 1 := by
  refine ⟨?_, rfl, rfl⟩
  exact LadderCompressed.cons_reg s mult (by omega) (LadderCompressed.nil (by omega))

/-- Constructive `m`-defect compressed rope with exact `ladRank = m` and `W_sem^FG = max 1 m`. -/
def mkDefectRope : Nat → List LadderBlock
  | 0 => []
  | m + 1 => .irregDefect 1 (Nat.le_refl 1) :: mkDefectRope m

theorem mkDefectRope_compressed (m : Nat) :
    LadderCompressed 1 1 0 (mkDefectRope m) := by
  induction m with
  | zero => exact LadderCompressed.nil (by omega)
  | succ k ih => exact LadderCompressed.cons_def 1 (by omega) (by omega) (by omega) ih

theorem mkDefectRope_stats (m : Nat) :
    ropeLadRank (mkDefectRope m) = m ∧ ropeWsemFG (mkDefectRope m) = max 1 m := by
  have hlen : ∀ k : Nat, (mkDefectRope k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [mkDefectRope, ih]
  have hrk : ∀ k : Nat, ropeLadRank (mkDefectRope k) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [mkDefectRope, ropeLadRank, ih]
      omega
  exact ⟨hrk m, by unfold ropeWsemFG; rw [hlen m]⟩


/-! ============================================================================
    PART 2: `UnifiedS8S10DAG` — Unified Operational S8S10 Shared Rope DAG
            Carrying ALL 5 Invariants (`inv_GAL`, `d_align`, `R_zz`, `R_ca`,
            `ladRank`, `W_sem^FG`) & First-Principles Width Envelope Theorems
    ============================================================================ -/

/-- Exact operational metadata of a composition (`cut l r`) node in an S8S10 shared rope DAG. -/
structure CutMeta where
  isAmp       : Bool  -- super-additive width amplification (`≤ w(l)*w(r) + w(l) + w(r)`) vs additive (`≤ max + baseW`)
  galInv      : Bool  -- GAL92 box-level inversion event (`inv_GAL += 1`)
  galBaseStep : Bool  -- GAL92 monotone base box-phase step (at most 2 along any path)
  alignStrip  : Bool  -- FIFO / `beta_first` same-slot aligned stripping diamond (`d_align += 1`)
  girardRes   : Bool  -- Girard width-amplifying zero-grade resonance (`R_ca += 1`)
  deriving DecidableEq, Repr

/-- Node of a `UnifiedS8S10DAG` modeling an operational S8S10 shared rope combinator. -/
inductive S8S10DAGNode where
  | atom     (g : ExpGrade) (slot : Nat) (boxLvl : Nat) (wFG : Nat) (rk : Nat)
  | promote  (src : Nat) (liftSlots : Nat) (wFG : Nat) (rk : Nat)
  | dualNode (src : Nat) (wFG : Nat) (rk : Nat)
  | cut      (l r : Nat) (cm : CutMeta) (wFG : Nat) (rk : Nat)
  deriving DecidableEq, Repr

def S8S10DAGNode.wFG : S8S10DAGNode → Nat
  | .atom _ _ _ w _  => w
  | .promote _ _ w _ => w
  | .dualNode _ w _  => w
  | .cut _ _ _ w _   => w

def S8S10DAGNode.rk : S8S10DAGNode → Nat
  | .atom _ _ _ _ r  => r
  | .promote _ _ _ r => r
  | .dualNode _ _ r  => r
  | .cut _ _ _ _ r   => r

/-- Unified Operational S8S10 Shared Rope DAG carrying ALL 5 `DetPolyRAM` structural
    invariants simultaneously:
    (a) GAL92 box-level inversion count `inv_GAL`,
    (b) FIFO / `beta_first` same-slot aligned stripping depth `d_align`,
    (c) Girard direct zero-plus-zero count `R_zz` and width-amplifying resonance depth `R_ca`,
    (d) ladder-quotiented irregularity cocycle rank `ladRank` (`‖J̄_g‖_lad`),
    (e) ladder-compressed free-group semantic width `W_sem^FG`. -/
structure UnifiedS8S10DAG where
  size    : Nat
  baseW   : Nat
  hBaseW  : 1 ≤ baseW
  kLad    : Nat
  mDef    : Nat
  hMDef   : 1 ≤ mDef
  node    : Nat → S8S10DAGNode
  grade   : Nat → ExpGrade
  topOrd  : ∀ i, i < size → match node i with
    | .atom _ _ _ _ _  => True
    | .promote s _ _ _ => s < i
    | .dualNode s _ _  => s < i
    | .cut l r _ _ _   => l < i ∧ r < i
  gradeOk : ∀ i, i < size → match node i with
    | .atom g _ _ _ _  => grade i = g
    | .promote s m _ _ => grade i = gradeLift m (grade s)
    | .dualNode s _ _  => grade i = gradeNeg (grade s)
    | .cut l r _ _ _   => grade i = gradeAdd (grade l) (grade r)
  wFGPos  : ∀ i, i < size → 1 ≤ (node i).wFG
  widthOk : ∀ i, i < size → match node i with
    | .atom _ _ _ w _  => w ≤ baseW
    | .promote s _ w _ => w ≤ (node s).wFG
    | .dualNode s w _  => w ≤ (node s).wFG
    | .cut l r m w _   =>
      if m.isAmp then
        w ≤ (node l).wFG * (node r).wFG + (node l).wFG + (node r).wFG
      else
        w ≤ max (node l).wFG (node r).wFG + baseW
  /-- Operational Triple-Gate Soundness on S8S10 cuts:
      1. Any super-additive width-amplifying cut (`m.isAmp = true`) MUST pass all 3 structural
         gates: GAL92 (`galInv ∨ galBaseStep`), FIFO aligned stripping (`alignStrip`), and
         Girard zero-grade resonance (`grade = (0,0) ∧ girardRes`).
      2. Every `girardRes = true` cut is genuinely zero-grade (`ab = (0,0)`) AND strictly
         width-increasing (`max (w l) (w r) < w`). -/
  gateOk  : ∀ i, i < size → match node i with
    | .cut l r m w _ =>
      (m.isAmp = true →
        (m.galInv = true ∨ m.galBaseStep = true) ∧
        m.alignStrip = true ∧
        grade i = gradeZero ∧
        m.girardRes = true) ∧
      (m.girardRes = true →
        grade i = gradeZero ∧ max (node l).wFG (node r).wFG < w)
    | _ => True
  /-- GAL92 monotone base box-phase stratum (`≤ 2` along any root-to-leaf path). -/
  galBaseCap     : Nat → Nat
  galBaseCap_le2 : ∀ i, i < size → galBaseCap i ≤ 2
  galBaseCapOk   : ∀ i, i < size → match node i with
    | .atom _ _ _ _ _  => True
    | .promote s _ _ _ => galBaseCap s ≤ galBaseCap i
    | .dualNode s _ _  => galBaseCap s ≤ galBaseCap i
    | .cut l r m _ _   =>
      if m.galBaseStep then
        galBaseCap l + 1 ≤ galBaseCap i ∧ galBaseCap r + 1 ≤ galBaseCap i
      else
        galBaseCap l ≤ galBaseCap i ∧ galBaseCap r ≤ galBaseCap i
  /-- Exact Ladder-Quotiented Cocycle Duality (matching Part 1 `CompressedRope` theorem). -/
  ladderOk : ∀ i, i < size →
    (node i).rk ≤ mDef * (node i).wFG ∧
    (node i).wFG ≤ (kLad + 1) * (node i).rk + (kLad + 1)

def UnifiedS8S10DAG.wsemFGAt (D : UnifiedS8S10DAG) (i : Nat) : Nat := (D.node i).wFG
def UnifiedS8S10DAG.ladRankAt (D : UnifiedS8S10DAG) (i : Nat) : Nat := (D.node i).rk

/-- (a) GAL92 box-level inversion depth `inv_GAL(i)` along paths in `D`. -/
def UnifiedS8S10DAG.invGAL (D : UnifiedS8S10DAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ _ _ _ => 0
      | .promote s _ _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.invGAL s
      | .dualNode s _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.invGAL s
      | .cut l r m _ _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.invGAL l) (D.invGAL r) + (if m.galInv then 1 else 0)
    else 0
termination_by i => i

/-- (b) FIFO / `beta_first` same-slot aligned stripping depth `d_align(i)` along paths in `D`. -/
def UnifiedS8S10DAG.dAlign (D : UnifiedS8S10DAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ _ _ _ => 0
      | .promote s _ _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.dAlign s
      | .dualNode s _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.dAlign s
      | .cut l r m _ _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.dAlign l) (D.dAlign r) + (if m.alignStrip then 1 else 0)
    else 0
termination_by i => i

/-- (c1) Girard direct zero-plus-zero count/depth `R_zz(i)` (`grade l = (0,0) ∧ grade r = (0,0)`). -/
def UnifiedS8S10DAG.rZz (D : UnifiedS8S10DAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ _ _ _ => 0
      | .promote s _ _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rZz s
      | .dualNode s _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rZz s
      | .cut l r _ _ _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.rZz l) (D.rZz r) +
          (if isZeroGrade (D.grade l) && isZeroGrade (D.grade r) then 1 else 0)
    else 0
termination_by i => i

/-- (c2) Girard width-amplifying resonance depth `R_ca(i)` along paths in `D`. -/
def UnifiedS8S10DAG.rCa (D : UnifiedS8S10DAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ _ _ _ => 0
      | .promote s _ _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rCa s
      | .dualNode s _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rCa s
      | .cut l r m _ _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.rCa l) (D.rCa r) + (if m.girardRes then 1 else 0)
    else 0
termination_by i => i

/-- Internal super-additive width-amplification depth `ampDepth(i)` along paths in `D`. -/
def UnifiedS8S10DAG.ampDepth (D : UnifiedS8S10DAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ _ _ _ => 0
      | .promote s _ _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.ampDepth s
      | .dualNode s _ _ =>
        have _ : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.ampDepth s
      | .cut l r m _ _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.ampDepth l) (D.ampDepth r) + (if m.isAmp then 1 else 0)
    else 0
termination_by i => i

-- Unfolding lemmas for all 5 recursive DAG metrics
theorem invGAL_atom (D : UnifiedS8S10DAG) {i slot lvl w r : Nat} {g : ExpGrade}
    (hi : i < D.size) (hnd : D.node i = .atom g slot lvl w r) : D.invGAL i = 0 := by
  rw [UnifiedS8S10DAG.invGAL]; simp only [hi, dite_true]; split <;> simp_all

theorem invGAL_promote (D : UnifiedS8S10DAG) {i s m w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .promote s m w r) : D.invGAL i = D.invGAL s := by
  rw [UnifiedS8S10DAG.invGAL]; simp only [hi, dite_true]; split <;> simp_all

theorem invGAL_dualNode (D : UnifiedS8S10DAG) {i s w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .dualNode s w r) : D.invGAL i = D.invGAL s := by
  rw [UnifiedS8S10DAG.invGAL]; simp only [hi, dite_true]; split <;> simp_all

theorem invGAL_cut (D : UnifiedS8S10DAG) {i l r w rk : Nat} {m : CutMeta}
    (hi : i < D.size) (hnd : D.node i = .cut l r m w rk) :
    D.invGAL i = max (D.invGAL l) (D.invGAL r) + (if m.galInv then 1 else 0) := by
  rw [UnifiedS8S10DAG.invGAL]; simp only [hi, dite_true]; split <;> simp_all

theorem dAlign_atom (D : UnifiedS8S10DAG) {i slot lvl w r : Nat} {g : ExpGrade}
    (hi : i < D.size) (hnd : D.node i = .atom g slot lvl w r) : D.dAlign i = 0 := by
  rw [UnifiedS8S10DAG.dAlign]; simp only [hi, dite_true]; split <;> simp_all

theorem dAlign_promote (D : UnifiedS8S10DAG) {i s m w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .promote s m w r) : D.dAlign i = D.dAlign s := by
  rw [UnifiedS8S10DAG.dAlign]; simp only [hi, dite_true]; split <;> simp_all

theorem dAlign_dualNode (D : UnifiedS8S10DAG) {i s w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .dualNode s w r) : D.dAlign i = D.dAlign s := by
  rw [UnifiedS8S10DAG.dAlign]; simp only [hi, dite_true]; split <;> simp_all

theorem dAlign_cut (D : UnifiedS8S10DAG) {i l r w rk : Nat} {m : CutMeta}
    (hi : i < D.size) (hnd : D.node i = .cut l r m w rk) :
    D.dAlign i = max (D.dAlign l) (D.dAlign r) + (if m.alignStrip then 1 else 0) := by
  rw [UnifiedS8S10DAG.dAlign]; simp only [hi, dite_true]; split <;> simp_all

theorem rZz_atom (D : UnifiedS8S10DAG) {i slot lvl w r : Nat} {g : ExpGrade}
    (hi : i < D.size) (hnd : D.node i = .atom g slot lvl w r) : D.rZz i = 0 := by
  rw [UnifiedS8S10DAG.rZz]; simp only [hi, dite_true]; split <;> simp_all

theorem rZz_promote (D : UnifiedS8S10DAG) {i s m w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .promote s m w r) : D.rZz i = D.rZz s := by
  rw [UnifiedS8S10DAG.rZz]; simp only [hi, dite_true]; split <;> simp_all

theorem rZz_dualNode (D : UnifiedS8S10DAG) {i s w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .dualNode s w r) : D.rZz i = D.rZz s := by
  rw [UnifiedS8S10DAG.rZz]; simp only [hi, dite_true]; split <;> simp_all

theorem rZz_cut (D : UnifiedS8S10DAG) {i l r w rk : Nat} {m : CutMeta}
    (hi : i < D.size) (hnd : D.node i = .cut l r m w rk) :
    D.rZz i = max (D.rZz l) (D.rZz r) +
      (if isZeroGrade (D.grade l) && isZeroGrade (D.grade r) then 1 else 0) := by
  rw [UnifiedS8S10DAG.rZz]; simp only [hi, dite_true]; split <;> simp_all

theorem rCa_atom (D : UnifiedS8S10DAG) {i slot lvl w r : Nat} {g : ExpGrade}
    (hi : i < D.size) (hnd : D.node i = .atom g slot lvl w r) : D.rCa i = 0 := by
  rw [UnifiedS8S10DAG.rCa]; simp only [hi, dite_true]; split <;> simp_all

theorem rCa_promote (D : UnifiedS8S10DAG) {i s m w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .promote s m w r) : D.rCa i = D.rCa s := by
  rw [UnifiedS8S10DAG.rCa]; simp only [hi, dite_true]; split <;> simp_all

theorem rCa_dualNode (D : UnifiedS8S10DAG) {i s w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .dualNode s w r) : D.rCa i = D.rCa s := by
  rw [UnifiedS8S10DAG.rCa]; simp only [hi, dite_true]; split <;> simp_all

theorem rCa_cut (D : UnifiedS8S10DAG) {i l r w rk : Nat} {m : CutMeta}
    (hi : i < D.size) (hnd : D.node i = .cut l r m w rk) :
    D.rCa i = max (D.rCa l) (D.rCa r) + (if m.girardRes then 1 else 0) := by
  rw [UnifiedS8S10DAG.rCa]; simp only [hi, dite_true]; split <;> simp_all

theorem ampDepth_atom (D : UnifiedS8S10DAG) {i slot lvl w r : Nat} {g : ExpGrade}
    (hi : i < D.size) (hnd : D.node i = .atom g slot lvl w r) : D.ampDepth i = 0 := by
  rw [UnifiedS8S10DAG.ampDepth]; simp only [hi, dite_true]; split <;> simp_all

theorem ampDepth_promote (D : UnifiedS8S10DAG) {i s m w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .promote s m w r) : D.ampDepth i = D.ampDepth s := by
  rw [UnifiedS8S10DAG.ampDepth]; simp only [hi, dite_true]; split <;> simp_all

theorem ampDepth_dualNode (D : UnifiedS8S10DAG) {i s w r : Nat}
    (hi : i < D.size) (hnd : D.node i = .dualNode s w r) : D.ampDepth i = D.ampDepth s := by
  rw [UnifiedS8S10DAG.ampDepth]; simp only [hi, dite_true]; split <;> simp_all

theorem ampDepth_cut (D : UnifiedS8S10DAG) {i l r w rk : Nat} {m : CutMeta}
    (hi : i < D.size) (hnd : D.node i = .cut l r m w rk) :
    D.ampDepth i = max (D.ampDepth l) (D.ampDepth r) + (if m.isAmp then 1 else 0) := by
  rw [UnifiedS8S10DAG.ampDepth]; simp only [hi, dite_true]; split <;> simp_all

/-- **Exact Girard Zero-Grade Cut Dichotomy on `UnifiedS8S10DAG` (`[机证]`):**
    Every cut `cut l r` whose output lands in `[F, F]` (`grade i = (0,0)`) is EITHER
    a direct `(0,0) + (0,0)` cut OR an exact opposite-drift compensation
    `grade l ≠ (0,0) ∧ grade r = -grade l ≠ (0,0)` (mutually exclusive!). -/
theorem girard_zero_grade_dichotomy_on_dag (D : UnifiedS8S10DAG) {i l r w rk : Nat} {m : CutMeta}
    (hi : i < D.size) (hnd : D.node i = .cut l r m w rk) (hz : D.grade i = gradeZero) :
    ((D.grade l = gradeZero ∧ D.grade r = gradeZero) ∨
     (D.grade l ≠ gradeZero ∧ D.grade r ≠ gradeZero ∧ D.grade r = gradeNeg (D.grade l))) ∧
    ¬ ((D.grade l = gradeZero ∧ D.grade r = gradeZero) ∧
       (D.grade l ≠ gradeZero ∧ D.grade r ≠ gradeZero ∧ D.grade r = gradeNeg (D.grade l))) := by
  have hgr := D.gradeOk i hi
  rw [hnd] at hgr
  rw [hz] at hgr
  have hr : D.grade r = gradeNeg (D.grade l) := (grade_add_eq_zero_iff _ _).mp hgr.symm
  constructor
  · by_cases hl : D.grade l = gradeZero
    · left; exact ⟨hl, by rw [hr, hl, gradeNeg_zero]⟩
    · right; exact ⟨hl, by rw [hr]; exact gradeNeg_ne_zero hl, hr⟩
  · rintro ⟨⟨hl0, _⟩, ⟨hlne, _, _⟩⟩
    exact hlne hl0

/-- **Bottleneck Lemma 1 (GAL92 BoxTree Gate):** `ampDepth(i) ≤ galBaseCap(i) + inv_GAL(i) ≤ 2 + inv_GAL(i)`. -/
theorem ampDepth_le_galBase_add_invGAL (D : UnifiedS8S10DAG) :
    ∀ i, i < D.size → D.ampDepth i ≤ D.galBaseCap i + D.invGAL i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    have hgate := D.gateOk i hi
    have hcap := D.galBaseCapOk i hi
    cases hnd : D.node i with
    | atom g sl lv w r =>
      rw [ampDepth_atom D hi hnd]; exact Nat.zero_le _
    | promote s m w r =>
      rw [hnd] at htop hcap
      rw [ampDepth_promote D hi hnd, invGAL_promote D hi hnd]
      have ihs := ih s htop (Nat.lt_trans htop hi)
      omega
    | dualNode s w r =>
      rw [hnd] at htop hcap
      rw [ampDepth_dualNode D hi hnd, invGAL_dualNode D hi hnd]
      have ihs := ih s htop (Nat.lt_trans htop hi)
      omega
    | cut l r m w rk =>
      rw [hnd] at htop hgate hcap
      rw [ampDepth_cut D hi hnd, invGAL_cut D hi hnd]
      have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi)
      have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi)
      cases hamp : m.isAmp with
      | false =>
        cases hgb : m.galBaseStep with
        | false =>
          simp only [hgb, Bool.false_eq_true, ↓reduceIte] at hcap
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        | true =>
          simp only [hgb, ↓reduceIte] at hcap
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      | true =>
        have htr := hgate.1 hamp
        rcases htr.1 with hgi | hgb
        · simp only [hgi, ↓reduceIte]
          cases hgb' : m.galBaseStep with
          | false =>
            simp only [hgb', Bool.false_eq_true, ↓reduceIte] at hcap
            omega
          | true =>
            simp only [hgb', ↓reduceIte] at hcap
            omega
        · simp only [hgb, ↓reduceIte] at hcap
          cases hgi' : m.galInv <;> simp <;> omega

theorem ampDepth_le_two_add_invGAL (D : UnifiedS8S10DAG) {i : Nat} (hi : i < D.size) :
    D.ampDepth i ≤ 2 + D.invGAL i := by
  have h1 := ampDepth_le_galBase_add_invGAL D i hi
  have h2 := D.galBaseCap_le2 i hi
  omega

/-- **Bottleneck Lemma 2 (FIFO `beta_first` Gate):** `ampDepth(i) ≤ d_align(i)`. -/
theorem ampDepth_le_dAlign (D : UnifiedS8S10DAG) :
    ∀ i, i < D.size → D.ampDepth i ≤ D.dAlign i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    have hgate := D.gateOk i hi
    cases hnd : D.node i with
    | atom g sl lv w r =>
      rw [ampDepth_atom D hi hnd]; exact Nat.zero_le _
    | promote s m w r =>
      rw [hnd] at htop
      rw [ampDepth_promote D hi hnd, dAlign_promote D hi hnd]
      exact ih s htop (Nat.lt_trans htop hi)
    | dualNode s w r =>
      rw [hnd] at htop
      rw [ampDepth_dualNode D hi hnd, dAlign_dualNode D hi hnd]
      exact ih s htop (Nat.lt_trans htop hi)
    | cut l r m w rk =>
      rw [hnd] at htop hgate
      rw [ampDepth_cut D hi hnd, dAlign_cut D hi hnd]
      have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi)
      have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi)
      cases hamp : m.isAmp with
      | false =>
        cases m.alignStrip <;> simp <;> omega
      | true =>
        have hal : m.alignStrip = true := (hgate.1 hamp).2.1
        simp only [hal, ↓reduceIte]
        omega

/-- **Bottleneck Lemma 3 (Girard Drift-Barrier Gate):** `ampDepth(i) ≤ R_ca(i)`. -/
theorem ampDepth_le_rCa (D : UnifiedS8S10DAG) :
    ∀ i, i < D.size → D.ampDepth i ≤ D.rCa i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    have hgate := D.gateOk i hi
    cases hnd : D.node i with
    | atom g sl lv w r =>
      rw [ampDepth_atom D hi hnd]; exact Nat.zero_le _
    | promote s m w r =>
      rw [hnd] at htop
      rw [ampDepth_promote D hi hnd, rCa_promote D hi hnd]
      exact ih s htop (Nat.lt_trans htop hi)
    | dualNode s w r =>
      rw [hnd] at htop
      rw [ampDepth_dualNode D hi hnd, rCa_dualNode D hi hnd]
      exact ih s htop (Nat.lt_trans htop hi)
    | cut l r m w rk =>
      rw [hnd] at htop hgate
      rw [ampDepth_cut D hi hnd, rCa_cut D hi hnd]
      have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi)
      have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi)
      cases hamp : m.isAmp with
      | false =>
        cases m.girardRes <;> simp <;> omega
      | true =>
        have hgr : m.girardRes = true := (hgate.1 hamp).2.2.2
        simp only [hgr, ↓reduceIte]
        omega

/-- Exact constructive per-rank shared-DAG width envelope:
    - `dagWidthEnv B N 0 = B * (N + 1)`
    - `dagWidthEnv B N (r + 1) = p * p + p + p + B * (N + 1)` where `p = dagWidthEnv B N r`. -/
def dagWidthEnv (B N : Nat) : Nat → Nat
  | 0 => B * (N + 1)
  | r + 1 =>
    let p := dagWidthEnv B N r
    p * p + p + p + B * (N + 1)

theorem dagWidthEnv_ge_base (B N : Nat) : ∀ r : Nat, B * (N + 1) ≤ dagWidthEnv B N r := by
  intro r
  induction r with
  | zero => exact Nat.le_refl _
  | succ _ _ => simp only [dagWidthEnv]; omega

theorem four_mul_dagWidthEnv_le_pow (B N : Nat) (hB : 1 ≤ B) :
    ∀ r : Nat, 4 * dagWidthEnv B N r ≤ (4 * B * (N + 1)) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero =>
    simp only [dagWidthEnv, Nat.pow_zero, Nat.pow_one]
    rw [Nat.mul_assoc]
    exact Nat.le_refl _
  | succ k ih =>
    simp only [dagWidthEnv]
    let p := dagWidthEnv B N k
    have hp_ge_BN : B * (N + 1) ≤ p := dagWidthEnv_ge_base B N k
    have hp_ge1 : 1 ≤ p := by
      have hBN : 1 ≤ B * (N + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hp_le_sq : p ≤ p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp_ge1
    have hBN_le_sq : B * (N + 1) ≤ p * p := Nat.le_trans hp_ge_BN hp_le_sq
    have hstep : p * p + p + p + B * (N + 1) ≤ 4 * (p * p) := by omega
    have hmul4 : 4 * (p * p + p + p + B * (N + 1)) ≤ (4 * p) * (4 * p) := by
      have h16 : (4 * p) * (4 * p) = 4 * (4 * (p * p)) := by ac_rfl
      rw [h16]
      exact Nat.mul_le_mul_left 4 hstep
    have hsq : (4 * p) * (4 * p) ≤
        ((4 * B * (N + 1)) ^ (2 ^ k)) * ((4 * B * (N + 1)) ^ (2 ^ k)) :=
      Nat.mul_le_mul ih ih
    have hexp : ((4 * B * (N + 1)) ^ (2 ^ k)) * ((4 * B * (N + 1)) ^ (2 ^ k)) =
        (4 * B * (N + 1)) ^ (2 ^ (k + 1)) := by
      rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
    rw [hexp] at hsq
    exact Nat.le_trans hmul4 hsq

/-- Exact linear width bound at `ampDepth = 0` even under arbitrary `l = r` DAG sharing! -/
theorem dag_rank0_linear_wsemFG (D : UnifiedS8S10DAG) :
    ∀ i, i < D.size → D.ampDepth i = 0 → D.wsemFGAt i ≤ D.baseW * (i + 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi ha0
    have htop := D.topOrd i hi
    have hwid := D.widthOk i hi
    unfold UnifiedS8S10DAG.wsemFGAt
    cases hnd : D.node i with
    | atom g sl lv w r =>
      rw [hnd] at hwid
      simp only [S8S10DAGNode.wFG]
      have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      omega
    | promote s m w r =>
      rw [hnd] at htop hwid
      have has : D.ampDepth s = 0 := by rw [← ampDepth_promote D hi hnd]; exact ha0
      have ihs := ih s htop (Nat.lt_trans htop hi) has
      simp only [S8S10DAGNode.wFG]
      have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      exact Nat.le_trans hwid (Nat.le_trans ihs hmono)
    | dualNode s w r =>
      rw [hnd] at htop hwid
      have has : D.ampDepth s = 0 := by rw [← ampDepth_dualNode D hi hnd]; exact ha0
      have ihs := ih s htop (Nat.lt_trans htop hi) has
      simp only [S8S10DAGNode.wFG]
      have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      exact Nat.le_trans hwid (Nat.le_trans ihs hmono)
    | cut l r m w rk =>
      rw [hnd] at htop hwid
      have hcut := ampDepth_cut D hi hnd
      cases hamp : m.isAmp with
      | true =>
        simp only [hamp, ↓reduceIte] at hcut
        omega
      | false =>
        simp only [hamp, Bool.false_eq_true, ↓reduceIte] at hcut hwid
        have hal0 : D.ampDepth l = 0 := by omega
        have har0 : D.ampDepth r = 0 := by omega
        have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi) hal0
        have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi) har0
        simp only [S8S10DAGNode.wFG]
        have hl_le : (D.node l).wFG ≤ D.baseW * i :=
          Nat.le_trans ihl (Nat.mul_le_mul_left D.baseW (by omega))
        have hr_le : (D.node r).wFG ≤ D.baseW * i :=
          Nat.le_trans ihr (Nat.mul_le_mul_left D.baseW (by omega))
        have hmax : max (D.node l).wFG (D.node r).wFG ≤ D.baseW * i := Nat.max_le.mpr ⟨hl_le, hr_le⟩
        have hstep : D.baseW * i + D.baseW = D.baseW * (i + 1) := by rw [Nat.mul_succ]
        omega

/-- Per-rank shared-DAG width envelope theorem for `UnifiedS8S10DAG`. -/
theorem dag_wsemFG_by_ampDepth (D : UnifiedS8S10DAG) :
    ∀ r : Nat, ∀ i, i < D.size → D.ampDepth i ≤ r →
      match r with
      | 0 => D.wsemFGAt i ≤ D.baseW * (i + 1)
      | k + 1 =>
        let p := dagWidthEnv D.baseW D.size k
        D.wsemFGAt i ≤ p * p + p + p + D.baseW * (i + 1) := by
  intro r
  induction r with
  | zero =>
    intro i hi hr
    exact dag_rank0_linear_wsemFG D i hi (by omega)
  | succ k ihk =>
    have ihk_env : ∀ j, j < D.size → D.ampDepth j ≤ k → D.wsemFGAt j ≤ dagWidthEnv D.baseW D.size k := by
      intro j hj hrj
      have hsub := ihk j hj hrj
      cases k with
      | zero =>
        simp only [dagWidthEnv]
        exact Nat.le_trans hsub (Nat.mul_le_mul_left D.baseW (by omega))
      | succ k' =>
        simp only [dagWidthEnv]
        have hji : D.baseW * (j + 1) ≤ D.baseW * (D.size + 1) :=
          Nat.mul_le_mul_left D.baseW (by omega)
        omega
    intro i
    induction i using Nat.strongRecOn with
    | ind i ihi =>
      intro hi hri
      have htop := D.topOrd i hi
      have hwid := D.widthOk i hi
      unfold UnifiedS8S10DAG.wsemFGAt
      cases hnd : D.node i with
      | atom g sl lv w r =>
        rw [hnd] at hwid
        simp only [S8S10DAGNode.wFG]
        have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        omega
      | promote s m w r =>
        rw [hnd] at htop hwid
        have hrs : D.ampDepth s ≤ k + 1 := by rw [← ampDepth_promote D hi hnd]; exact hri
        have ihs : (D.node s).wFG ≤
            dagWidthEnv D.baseW D.size k * dagWidthEnv D.baseW D.size k +
            dagWidthEnv D.baseW D.size k + dagWidthEnv D.baseW D.size k + D.baseW * (s + 1) :=
          ihi s htop (Nat.lt_trans htop hi) hrs
        simp only [S8S10DAGNode.wFG]
        have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        omega
      | dualNode s w r =>
        rw [hnd] at htop hwid
        have hrs : D.ampDepth s ≤ k + 1 := by rw [← ampDepth_dualNode D hi hnd]; exact hri
        have ihs : (D.node s).wFG ≤
            dagWidthEnv D.baseW D.size k * dagWidthEnv D.baseW D.size k +
            dagWidthEnv D.baseW D.size k + dagWidthEnv D.baseW D.size k + D.baseW * (s + 1) :=
          ihi s htop (Nat.lt_trans htop hi) hrs
        simp only [S8S10DAGNode.wFG]
        have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        omega
      | cut l r m w rk =>
        rw [hnd] at htop hwid
        have hcut := ampDepth_cut D hi hnd
        cases hamp : m.isAmp with
        | false =>
          simp only [hamp, Bool.false_eq_true, ↓reduceIte] at hcut hwid
          have hrl : D.ampDepth l ≤ k + 1 := by omega
          have hrr : D.ampDepth r ≤ k + 1 := by omega
          have ihl : (D.node l).wFG ≤
              dagWidthEnv D.baseW D.size k * dagWidthEnv D.baseW D.size k +
              dagWidthEnv D.baseW D.size k + dagWidthEnv D.baseW D.size k + D.baseW * (l + 1) :=
            ihi l htop.1 (Nat.lt_trans htop.1 hi) hrl
          have ihr : (D.node r).wFG ≤
              dagWidthEnv D.baseW D.size k * dagWidthEnv D.baseW D.size k +
              dagWidthEnv D.baseW D.size k + dagWidthEnv D.baseW D.size k + D.baseW * (r + 1) :=
            ihi r htop.2 (Nat.lt_trans htop.2 hi) hrr
          simp only [S8S10DAGNode.wFG]
          have hl_mono : D.baseW * (l + 1) ≤ D.baseW * i := Nat.mul_le_mul_left D.baseW (by omega)
          have hr_mono : D.baseW * (r + 1) ≤ D.baseW * i := Nat.mul_le_mul_left D.baseW (by omega)
          have hstep : D.baseW * i + D.baseW = D.baseW * (i + 1) := by rw [Nat.mul_succ]
          omega
        | true =>
          simp only [hamp, ↓reduceIte] at hcut hwid
          have hrl : D.ampDepth l ≤ k := by omega
          have hrr : D.ampDepth r ≤ k := by omega
          have hwl : (D.node l).wFG ≤ dagWidthEnv D.baseW D.size k :=
            ihk_env l (Nat.lt_trans htop.1 hi) hrl
          have hwr : (D.node r).wFG ≤ dagWidthEnv D.baseW D.size k :=
            ihk_env r (Nat.lt_trans htop.2 hi) hrr
          have hmul : (D.node l).wFG * (D.node r).wFG ≤
              dagWidthEnv D.baseW D.size k * dagWidthEnv D.baseW D.size k :=
            Nat.mul_le_mul hwl hwr
          simp only [S8S10DAGNode.wFG]
          omega

/-- **Unified Master Bottleneck Theorem on `UnifiedS8S10DAG` (`[机证]`):**
    At EVERY node `i < D.size` of ANY operational S8S10 shared rope DAG `D`:
      1. `ampDepth(i) ≤ min (2 + inv_GAL(i)) (min (d_align(i)) (R_ca(i)))`,
      2. `W_sem^FG(i) ≤ (4 * B * (|D| + 1)) ^ (2 ^ ampDepth(i))`,
      3. `ladRank(i) ≤ mDef * W_sem^FG(i) ∧ W_sem^FG(i) ≤ (kLad + 1) * ladRank(i) + (kLad + 1)`. -/
theorem unified_dag_master_bottleneck (D : UnifiedS8S10DAG) {i : Nat} (hi : i < D.size) :
    D.ampDepth i ≤ min (2 + D.invGAL i) (min (D.dAlign i) (D.rCa i)) ∧
    D.wsemFGAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ D.ampDepth i) ∧
    (D.ladRankAt i ≤ D.mDef * D.wsemFGAt i ∧
     D.wsemFGAt i ≤ (D.kLad + 1) * D.ladRankAt i + (D.kLad + 1)) := by
  have hgal := ampDepth_le_two_add_invGAL D hi
  have hal  := ampDepth_le_dAlign D i hi
  have hrca := ampDepth_le_rCa D i hi
  have hrank := dag_wsemFG_by_ampDepth D (D.ampDepth i) i hi (Nat.le_refl _)
  have henv : D.wsemFGAt i ≤ dagWidthEnv D.baseW D.size (D.ampDepth i) := by
    cases ha : D.ampDepth i with
    | zero =>
      rw [ha] at hrank
      simp only [dagWidthEnv]
      exact Nat.le_trans hrank (Nat.mul_le_mul_left D.baseW (by omega))
    | succ k =>
      rw [ha] at hrank
      simp only [dagWidthEnv]
      have hiN : D.baseW * (i + 1) ≤ D.baseW * (D.size + 1) :=
        Nat.mul_le_mul_left D.baseW (by omega)
      omega
  have h4 := four_mul_dagWidthEnv_le_pow D.baseW D.size D.hBaseW (D.ampDepth i)
  refine ⟨by omega, by omega, D.ladderOk i hi⟩

/-- Node-level GAL92 bound: `inv_GAL(i) ≤ L ⇒ W_sem^FG(i) ≤ (4 * B * (|D| + 1)) ^ (2 ^ (2 + L))`. -/
theorem dag_gal92_bounds_wsemFG (D : UnifiedS8S10DAG) {i L : Nat}
    (hi : i < D.size) (hL : D.invGAL i ≤ L) :
    D.wsemFGAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ (2 + L)) := by
  have hm := unified_dag_master_bottleneck D hi
  have hbase : 1 ≤ 4 * D.baseW * (D.size + 1) := by
    have := D.hBaseW
    exact Nat.mul_pos (by omega) (by omega)
  have hexp : 2 ^ D.ampDepth i ≤ 2 ^ (2 + L) := pow2_mono (by omega)
  exact Nat.le_trans hm.2.1 (pow_mono_exp hbase hexp)

/-- Node-level FIFO `d_align` bound: `d_align(i) ≤ D_al ⇒ W_sem^FG(i) ≤ (4 * B * (|D| + 1)) ^ (2 ^ D_al)`
    (and hence also `≤ (4 * B * (|D| + 1)) ^ (2 ^ (D_al + 1) - 1)`). -/
theorem dag_dalign_bounds_wsemFG (D : UnifiedS8S10DAG) {i D_al : Nat}
    (hi : i < D.size) (hD : D.dAlign i ≤ D_al) :
    D.wsemFGAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ D_al) ∧
    D.wsemFGAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ (D_al + 1) - 1) := by
  have hm := unified_dag_master_bottleneck D hi
  have hbase : 1 ≤ 4 * D.baseW * (D.size + 1) := by
    have := D.hBaseW
    exact Nat.mul_pos (by omega) (by omega)
  have hexp1 : 2 ^ D.ampDepth i ≤ 2 ^ D_al := pow2_mono (by omega)
  have h1 := Nat.le_trans hm.2.1 (pow_mono_exp hbase hexp1)
  have h2 := Nat.le_trans h1 (pow_mono_exp hbase (pow2_le_pow2_succ_sub_one D_al))
  exact ⟨h1, h2⟩

/-- Node-level Girard `R_ca` bound: `R_ca(i) ≤ R ⇒ W_sem^FG(i) ≤ (4 * B * (|D| + 1)) ^ (2 ^ R)`. -/
theorem dag_girard_rca_bounds_wsemFG (D : UnifiedS8S10DAG) {i R : Nat}
    (hi : i < D.size) (hR : D.rCa i ≤ R) :
    D.wsemFGAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ R) := by
  have hm := unified_dag_master_bottleneck D hi
  have hbase : 1 ≤ 4 * D.baseW * (D.size + 1) := by
    have := D.hBaseW
    exact Nat.mul_pos (by omega) (by omega)
  have hexp : 2 ^ D.ampDepth i ≤ 2 ^ R := pow2_mono (by omega)
  exact Nat.le_trans hm.2.1 (pow_mono_exp hbase hexp)


/-! ============================================================================
    PART 3: Operational S8S10 Trace Universes, Quantitative Implication Chain,
            Exact `ladRank ↔ W_sem^FG` Equivalence, & `QuasiPolyRAM` Collapse
    ============================================================================ -/

/-- Operational S8S10 execution trace backed by a concrete `UnifiedS8S10DAG`.
    All 5 structural invariants are attained directly on `dag`! -/
structure S8S10OperationalTrace where
  n         : Nat
  u         : Nat
  b_silent  : Nat
  dag       : UnifiedS8S10DAG
  queries   : Nat
  H_gram    : Nat
  totalRAM  : Nat
  maxInvGAL : Nat
  maxDAlign : Nat
  maxRzz    : Nat
  maxRca    : Nat
  maxLadRk  : Nat
  maxWsemFG : Nat
  c_phys    : Nat
  c_eval    : Nat
  c_dag     : Nat
  hSilent   : b_silent ≤ 14 * u
  hDagSize  : dag.size ≤ c_dag * (n + u + 1)
  hQueries  : queries ≤ u
  hGram     : H_gram ≤ dag.size
  hInvGAL_ub  : ∀ i, i < dag.size → dag.invGAL i ≤ maxInvGAL
  hInvGAL_ach : dag.size = 0 ∧ maxInvGAL = 0 ∨ ∃ i, i < dag.size ∧ maxInvGAL = dag.invGAL i
  hDAlign_ub  : ∀ i, i < dag.size → dag.dAlign i ≤ maxDAlign
  hDAlign_ach : dag.size = 0 ∧ maxDAlign = 0 ∨ ∃ i, i < dag.size ∧ maxDAlign = dag.dAlign i
  hRzz_ub     : ∀ i, i < dag.size → dag.rZz i ≤ maxRzz
  hRzz_ach    : dag.size = 0 ∧ maxRzz = 0 ∨ ∃ i, i < dag.size ∧ maxRzz = dag.rZz i
  hRca_ub     : ∀ i, i < dag.size → dag.rCa i ≤ maxRca
  hRca_ach    : dag.size = 0 ∧ maxRca = 0 ∨ ∃ i, i < dag.size ∧ maxRca = dag.rCa i
  hLadRk_ub   : ∀ i, i < dag.size → dag.ladRankAt i ≤ maxLadRk
  hLadRk_ach  : dag.size = 0 ∧ maxLadRk = 0 ∨ ∃ i, i < dag.size ∧ maxLadRk = dag.ladRankAt i
  hWsem_ub    : ∀ i, i < dag.size → dag.wsemFGAt i ≤ maxWsemFG
  hWsem_ach   : dag.size = 0 ∧ maxWsemFG = 0 ∨ ∃ i, i < dag.size ∧ maxWsemFG = dag.wsemFGAt i
  hRAM        : totalRAM ≤ c_phys * (n + b_silent + u) +
                           c_eval * (dag.size + queries) * (maxWsemFG + 1) * (H_gram + 1)

/-- Uniform operational S8S10 trace universe (carrying uniform physical/DAG/ladder constants). -/
structure S8S10TraceUniverse where
  Mem    : S8S10OperationalTrace → Prop
  c_phys : Nat
  c_eval : Nat
  c_dag  : Nat
  B_max  : Nat
  K_lad  : Nat
  M_def  : Nat
  hConst : ∀ tr, Mem tr →
    tr.c_phys ≤ c_phys ∧ tr.c_eval ≤ c_eval ∧ tr.c_dag ≤ c_dag ∧
    tr.dag.baseW ≤ B_max ∧ tr.dag.kLad ≤ K_lad ∧ tr.dag.mDef ≤ M_def

-- The 5 Surviving `DetPolyRAM` Structural Invariants + `O(log log u)` Relaxations (pure `Prop`)
def GAL92_Bounded (U : S8S10TraceUniverse) : Prop :=
  ∃ L : Nat, ∀ tr, U.Mem tr → tr.maxInvGAL ≤ L

def FIFO_DAlign_Bounded (U : S8S10TraceUniverse) : Prop :=
  ∃ D : Nat, ∀ tr, U.Mem tr → tr.maxDAlign ≤ D

def Girard_Rca_Bounded (U : S8S10TraceUniverse) : Prop :=
  ∃ R : Nat, ∀ tr, U.Mem tr → tr.maxRca ≤ R

def Girard_Rzz0_Rca1 (U : S8S10TraceUniverse) : Prop :=
  ∀ tr, U.Mem tr → tr.maxRzz = 0 ∧ tr.maxRca ≤ 1

def Girard_Rzz_Bounded (U : S8S10TraceUniverse) : Prop :=
  ∃ Z : Nat, ∀ tr, U.Mem tr → tr.maxRzz ≤ Z

def PolyBound_LadRank (U : S8S10TraceUniverse) : Prop :=
  ∃ C d : Nat, ∀ tr, U.Mem tr → tr.maxLadRk ≤ C * (tr.n + tr.u + 1) ^ d

def PolyBound_WsemFG (U : S8S10TraceUniverse) : Prop :=
  ∃ C d : Nat, ∀ tr, U.Mem tr → tr.maxWsemFG ≤ C * (tr.n + tr.u + 1) ^ d

def FullUTLC_DetPolyRAM (U : S8S10TraceUniverse) : Prop :=
  ∃ C d : Nat, ∀ tr, U.Mem tr → tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ d

def GAL92_LogLog (U : S8S10TraceUniverse) : Prop :=
  ∃ c d0 : Nat, ∀ tr, U.Mem tr →
    tr.maxInvGAL ≤ c * log2Nat (log2Nat (tr.n + tr.u + 2) + 2) + d0

def FIFO_DAlign_LogLog (U : S8S10TraceUniverse) : Prop :=
  ∃ c d0 : Nat, ∀ tr, U.Mem tr →
    tr.maxDAlign ≤ c * log2Nat (log2Nat (tr.n + tr.u + 2) + 2) + d0

def Girard_Rca_LogLog (U : S8S10TraceUniverse) : Prop :=
  ∃ c r0 : Nat, ∀ tr, U.Mem tr →
    tr.maxRca ≤ c * log2Nat (log2Nat (tr.n + tr.u + 2) + 2) + r0

def QuasiPolyBound_LadRank (U : S8S10TraceUniverse) : Prop :=
  ∃ C c : Nat, ∀ tr, U.Mem tr →
    tr.maxLadRk ≤ 2 ^ (C * (log2Nat (tr.n + tr.u + 2) + 1) ^ c)

def QuasiPolyBound_WsemFG (U : S8S10TraceUniverse) : Prop :=
  ∃ C c : Nat, ∀ tr, U.Mem tr →
    tr.maxWsemFG ≤ 2 ^ (C * (log2Nat (tr.n + tr.u + 2) + 1) ^ c)

def FullUTLC_DetQuasiPolyRAM (U : S8S10TraceUniverse) : Prop :=
  ∃ C c : Nat, ∀ tr, U.Mem tr →
    tr.totalRAM ≤ 2 ^ (C * (log2Nat (tr.n + tr.u + 2) + 1) ^ c)

-- Trace-level helper: `4 * tr.dag.baseW * (tr.dag.size + 1) ≤ 4 * B_max * (c_dag + 1) * (n + u + 1)`
theorem trace_base_envelope_le (tr : S8S10OperationalTrace) {B_max c_d : Nat}
    (hB : tr.dag.baseW ≤ B_max) (hcd : tr.c_dag ≤ c_d) :
    4 * tr.dag.baseW * (tr.dag.size + 1) ≤ 4 * B_max * (c_d + 1) * (tr.n + tr.u + 1) := by
  have hsz : tr.dag.size + 1 ≤ (c_d + 1) * (tr.n + tr.u + 1) := by
    have h1 := tr.hDagSize
    have h2 : tr.c_dag * (tr.n + tr.u + 1) ≤ c_d * (tr.n + tr.u + 1) :=
      Nat.mul_le_mul_right _ hcd
    rw [Nat.succ_mul]
    omega
  calc
    4 * tr.dag.baseW * (tr.dag.size + 1)
        ≤ 4 * B_max * ((c_d + 1) * (tr.n + tr.u + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB) hsz
    _ = 4 * B_max * (c_d + 1) * (tr.n + tr.u + 1) := (Nat.mul_assoc _ _ _).symm

/-- Core Trace-Level Width-to-RAM Engine:
    `maxWsemFG ≤ C_w * (n + u + 1)^d_w` ⇒ `totalRAM ≤ K * (n + u + 1)^(d_w + 2)`! -/
theorem trace_wsemFG_poly_implies_ram (tr : S8S10OperationalTrace)
    {c_p c_e c_d C_w d_w : Nat}
    (hp : tr.c_phys ≤ c_p) (he : tr.c_eval ≤ c_e) (hcd : tr.c_dag ≤ c_d)
    (hW : tr.maxWsemFG ≤ C_w * (tr.n + tr.u + 1) ^ d_w) :
    tr.totalRAM ≤
      (15 * c_p + c_e * (c_d + 1) * (C_w + 1) * (c_d + 1)) * (tr.n + tr.u + 1) ^ (d_w + 2) := by
  let N := tr.n + tr.u + 1
  have hN1 : 1 ≤ N := by omega
  have hPhys : tr.c_phys * (tr.n + tr.b_silent + tr.u) ≤ 15 * c_p * N := by
    have hs : tr.n + tr.b_silent + tr.u ≤ 15 * N := by have := tr.hSilent; omega
    calc tr.c_phys * (tr.n + tr.b_silent + tr.u)
        ≤ c_p * (15 * N) := Nat.mul_le_mul hp hs
      _ = 15 * c_p * N := by ac_rfl
  have hPhysPow : 15 * c_p * N ≤ 15 * c_p * N ^ (d_w + 2) := by
    have hpow : N ^ 1 ≤ N ^ (d_w + 2) := pow_mono_exp hN1 (by omega)
    rw [Nat.pow_one] at hpow
    exact Nat.mul_le_mul_left (15 * c_p) hpow
  have hDQ : tr.dag.size + tr.queries ≤ (c_d + 1) * N := by
    have h1 : tr.dag.size ≤ tr.c_dag * N := tr.hDagSize
    have h2 := tr.hQueries
    have h3 : tr.c_dag * N ≤ c_d * N := Nat.mul_le_mul_right N hcd
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hH : tr.H_gram + 1 ≤ (c_d + 1) * N := by
    have h1 := tr.hGram
    have h2 : tr.dag.size ≤ tr.c_dag * N := tr.hDagSize
    have h3 : tr.c_dag * N ≤ c_d * N := Nat.mul_le_mul_right N hcd
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hW1 : tr.maxWsemFG + 1 ≤ (C_w + 1) * N ^ d_w := by
    have hW' : tr.maxWsemFG ≤ C_w * N ^ d_w := hW
    have hpos : 1 ≤ N ^ d_w := Nat.pow_pos hN1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hEval :
      tr.c_eval * (tr.dag.size + tr.queries) * (tr.maxWsemFG + 1) * (tr.H_gram + 1) ≤
      c_e * (c_d + 1) * (C_w + 1) * (c_d + 1) * N ^ (d_w + 2) := by
    have h1 : tr.c_eval * (tr.dag.size + tr.queries) ≤ c_e * (c_d + 1) * N := by
      calc tr.c_eval * (tr.dag.size + tr.queries)
          ≤ c_e * ((c_d + 1) * N) := Nat.mul_le_mul he hDQ
        _ = c_e * (c_d + 1) * N := (Nat.mul_assoc _ _ _).symm
    have h2 : (tr.maxWsemFG + 1) * (tr.H_gram + 1) ≤ (C_w + 1) * (c_d + 1) * N ^ (d_w + 1) := by
      calc (tr.maxWsemFG + 1) * (tr.H_gram + 1)
          ≤ ((C_w + 1) * N ^ d_w) * ((c_d + 1) * N) := Nat.mul_le_mul hW1 hH
        _ = (C_w + 1) * (c_d + 1) * (N ^ d_w * N) := by ac_rfl
        _ = (C_w + 1) * (c_d + 1) * N ^ (d_w + 1) := by rw [← Nat.pow_succ]
    calc tr.c_eval * (tr.dag.size + tr.queries) * (tr.maxWsemFG + 1) * (tr.H_gram + 1)
        = (tr.c_eval * (tr.dag.size + tr.queries)) * ((tr.maxWsemFG + 1) * (tr.H_gram + 1)) := by
            rw [Nat.mul_assoc]
      _ ≤ (c_e * (c_d + 1) * N) * ((C_w + 1) * (c_d + 1) * N ^ (d_w + 1)) := Nat.mul_le_mul h1 h2
      _ = c_e * (c_d + 1) * (C_w + 1) * (c_d + 1) * (N ^ (d_w + 1) * N) := by ac_rfl
      _ = c_e * (c_d + 1) * (C_w + 1) * (c_d + 1) * N ^ (d_w + 2) := by rw [← Nat.pow_succ]
  calc tr.totalRAM
      ≤ tr.c_phys * (tr.n + tr.b_silent + tr.u) +
        tr.c_eval * (tr.dag.size + tr.queries) * (tr.maxWsemFG + 1) * (tr.H_gram + 1) := tr.hRAM
    _ ≤ 15 * c_p * N ^ (d_w + 2) +
        c_e * (c_d + 1) * (C_w + 1) * (c_d + 1) * N ^ (d_w + 2) :=
          Nat.add_le_add (Nat.le_trans hPhys hPhysPow) hEval
    _ = (15 * c_p + c_e * (c_d + 1) * (C_w + 1) * (c_d + 1)) * N ^ (d_w + 2) :=
          (Nat.add_mul _ _ _).symm

/-- **HEADLINE DOMINANCE 1 (`gal92_levelInversions_bounds_WsemFG` `[机证]`):**
    GAL92 box-level inversion bound `inv_GAL ≤ L` bounds `W_sem^FG` polynomially with
    explicit exponent **`2 ^ (2 + L)`** (and closes `DetPolyRAM` of degree `2^(2 + L) + 2`;
    degree `6` at `L = 0`)! -/
theorem gal92_levelInversions_bounds_WsemFG (U : S8S10TraceUniverse) {L : Nat}
    (hGAL : ∀ tr, U.Mem tr → tr.maxInvGAL ≤ L) :
    (∀ tr, U.Mem tr →
      tr.maxWsemFG ≤ (4 * U.B_max * (U.c_dag + 1) + 1) ^ (2 ^ (2 + L)) *
        (tr.n + tr.u + 1) ^ (2 ^ (2 + L))) ∧
    PolyBound_WsemFG U ∧
    (∃ C : Nat, ∀ tr, U.Mem tr →
      tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ (2 ^ (2 + L) + 2)) := by
  let A := 4 * U.B_max * (U.c_dag + 1) + 1
  have hW : ∀ tr, U.Mem tr → tr.maxWsemFG ≤ A ^ (2 ^ (2 + L)) * (tr.n + tr.u + 1) ^ (2 ^ (2 + L)) := by
    intro tr hmem
    rcases U.hConst tr hmem with ⟨_, _, hcd, hB, _, _⟩
    rcases tr.hWsem_ach with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
    · rw [hw0]; exact Nat.zero_le _
    · rw [hweq]
      have hinv : tr.dag.invGAL i ≤ L := Nat.le_trans (tr.hInvGAL_ub i hi) (hGAL tr hmem)
      have hd := dag_gal92_bounds_wsemFG tr.dag hi hinv
      have hbase := trace_base_envelope_le tr hB hcd
      have hbase' : 4 * tr.dag.baseW * (tr.dag.size + 1) ≤ A * (tr.n + tr.u + 1) := by
        have h1 : 4 * U.B_max * (U.c_dag + 1) ≤ A := by omega
        exact Nat.le_trans hbase (Nat.mul_le_mul_right _ h1)
      have hpow : (4 * tr.dag.baseW * (tr.dag.size + 1)) ^ (2 ^ (2 + L)) ≤
          (A * (tr.n + tr.u + 1)) ^ (2 ^ (2 + L)) := pow_mono_base hbase'
      rw [Nat.mul_pow A] at hpow
      exact Nat.le_trans hd hpow
  refine ⟨hW, ⟨A ^ (2 ^ (2 + L)), 2 ^ (2 + L), hW⟩, ?_⟩
  refine ⟨15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (A ^ (2 ^ (2 + L)) + 1) * (U.c_dag + 1), ?_⟩
  intro tr hmem
  rcases U.hConst tr hmem with ⟨hp, he, hcd, _, _, _⟩
  exact trace_wsemFG_poly_implies_ram tr hp he hcd (hW tr hmem)

/-- **HEADLINE DOMINANCE 2 (`fifo_dalign_bounds_WsemFG` `[机证]`):**
    FIFO / `beta_first` same-slot aligned stripping bound `d_align ≤ D` bounds `W_sem^FG`
    polynomially with explicit exponent **`2 ^ D`** (and `2 ^ (D + 1) - 1`), closing
    `DetPolyRAM` of degree `2 ^ D + 2` (**cubic** at `D = 0`)! -/
theorem fifo_dalign_bounds_WsemFG (U : S8S10TraceUniverse) {D : Nat}
    (hAl : ∀ tr, U.Mem tr → tr.maxDAlign ≤ D) :
    (∀ tr, U.Mem tr →
      tr.maxWsemFG ≤ (4 * U.B_max * (U.c_dag + 1) + 1) ^ (2 ^ D) *
        (tr.n + tr.u + 1) ^ (2 ^ D)) ∧
    PolyBound_WsemFG U ∧
    (∃ C : Nat, ∀ tr, U.Mem tr →
      tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ (2 ^ D + 2)) := by
  let A := 4 * U.B_max * (U.c_dag + 1) + 1
  have hW : ∀ tr, U.Mem tr → tr.maxWsemFG ≤ A ^ (2 ^ D) * (tr.n + tr.u + 1) ^ (2 ^ D) := by
    intro tr hmem
    rcases U.hConst tr hmem with ⟨_, _, hcd, hB, _, _⟩
    rcases tr.hWsem_ach with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
    · rw [hw0]; exact Nat.zero_le _
    · rw [hweq]
      have hal : tr.dag.dAlign i ≤ D := Nat.le_trans (tr.hDAlign_ub i hi) (hAl tr hmem)
      have hd := (dag_dalign_bounds_wsemFG tr.dag hi hal).1
      have hbase := trace_base_envelope_le tr hB hcd
      have hbase' : 4 * tr.dag.baseW * (tr.dag.size + 1) ≤ A * (tr.n + tr.u + 1) := by
        have h1 : 4 * U.B_max * (U.c_dag + 1) ≤ A := by omega
        exact Nat.le_trans hbase (Nat.mul_le_mul_right _ h1)
      have hpow : (4 * tr.dag.baseW * (tr.dag.size + 1)) ^ (2 ^ D) ≤
          (A * (tr.n + tr.u + 1)) ^ (2 ^ D) := pow_mono_base hbase'
      rw [Nat.mul_pow A] at hpow
      exact Nat.le_trans hd hpow
  refine ⟨hW, ⟨A ^ (2 ^ D), 2 ^ D, hW⟩, ?_⟩
  refine ⟨15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (A ^ (2 ^ D) + 1) * (U.c_dag + 1), ?_⟩
  intro tr hmem
  rcases U.hConst tr hmem with ⟨hp, he, hcd, _, _, _⟩
  exact trace_wsemFG_poly_implies_ram tr hp he hcd (hW tr hmem)

/-- **HEADLINE DOMINANCE 3 (`girard_rca_bounds_WsemFG` `[机证]`):**
    Girard width-amplifying resonance bound `R_ca ≤ R` bounds `W_sem^FG` polynomially with
    explicit exponent **`2 ^ R`**, closing `DetPolyRAM` of degree `2 ^ R + 2`:
    - `R = 0` ⇒ linear `W_sem^FG` and **3rd-degree (cubic) `DetPolyRAM`**;
    - `R ≤ 1` (including empirical closed-UTLC `R_zz = 0 ∧ R_ca ≤ 1`) ⇒ quadratic `W_sem^FG`
      and **4th-degree (quartic) `DetPolyRAM`**! -/
theorem girard_rca_bounds_WsemFG (U : S8S10TraceUniverse) {R : Nat}
    (hRca : ∀ tr, U.Mem tr → tr.maxRca ≤ R) :
    (∀ tr, U.Mem tr →
      tr.maxWsemFG ≤ (4 * U.B_max * (U.c_dag + 1) + 1) ^ (2 ^ R) *
        (tr.n + tr.u + 1) ^ (2 ^ R)) ∧
    PolyBound_WsemFG U ∧
    (∃ C : Nat, ∀ tr, U.Mem tr →
      tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ (2 ^ R + 2)) := by
  let A := 4 * U.B_max * (U.c_dag + 1) + 1
  have hW : ∀ tr, U.Mem tr → tr.maxWsemFG ≤ A ^ (2 ^ R) * (tr.n + tr.u + 1) ^ (2 ^ R) := by
    intro tr hmem
    rcases U.hConst tr hmem with ⟨_, _, hcd, hB, _, _⟩
    rcases tr.hWsem_ach with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
    · rw [hw0]; exact Nat.zero_le _
    · rw [hweq]
      have hrca : tr.dag.rCa i ≤ R := Nat.le_trans (tr.hRca_ub i hi) (hRca tr hmem)
      have hd := dag_girard_rca_bounds_wsemFG tr.dag hi hrca
      have hbase := trace_base_envelope_le tr hB hcd
      have hbase' : 4 * tr.dag.baseW * (tr.dag.size + 1) ≤ A * (tr.n + tr.u + 1) := by
        have h1 : 4 * U.B_max * (U.c_dag + 1) ≤ A := by omega
        exact Nat.le_trans hbase (Nat.mul_le_mul_right _ h1)
      have hpow : (4 * tr.dag.baseW * (tr.dag.size + 1)) ^ (2 ^ R) ≤
          (A * (tr.n + tr.u + 1)) ^ (2 ^ R) := pow_mono_base hbase'
      rw [Nat.mul_pow A] at hpow
      exact Nat.le_trans hd hpow
  refine ⟨hW, ⟨A ^ (2 ^ R), 2 ^ R, hW⟩, ?_⟩
  refine ⟨15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (A ^ (2 ^ R) + 1) * (U.c_dag + 1), ?_⟩
  intro tr hmem
  rcases U.hConst tr hmem with ⟨hp, he, hcd, _, _, _⟩
  exact trace_wsemFG_poly_implies_ram tr hp he hcd (hW tr hmem)

/-- Exact Girard empirical frontier specialization:
    - `R_ca = 0` ⇒ linear `W_sem^FG` & **cubic `DetPolyRAM`** (`O((n+u)^3)`),
    - `R_zz = 0 ∧ R_ca ≤ 1` (indeed any `R_ca ≤ 1`) ⇒ quadratic `W_sem^FG` &
      **4th-degree (quartic) `DetPolyRAM`** (`O((n+u)^4)`)! -/
theorem girard_rzz0_rca1_quartic_and_rca0_cubic (U : S8S10TraceUniverse) :
    ((∀ tr, U.Mem tr → tr.maxRca = 0) →
      ∃ C : Nat, ∀ tr, U.Mem tr → tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ 3) ∧
    (Girard_Rzz0_Rca1 U →
      (∃ Cw : Nat, ∀ tr, U.Mem tr → tr.maxWsemFG ≤ Cw * (tr.n + tr.u + 1) ^ 2) ∧
      (∃ C : Nat, ∀ tr, U.Mem tr → tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ 4)) := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have h := (girard_rca_bounds_WsemFG U (R := 0) (fun tr hm => by rw [h0 tr hm]; exact Nat.le_refl 0)).2.2
    simpa using h
  · have h := girard_rca_bounds_WsemFG U (R := 1) (fun tr hm => (h1 tr hm).2)
    refine ⟨⟨(4 * U.B_max * (U.c_dag + 1) + 1) ^ 2, ?_⟩, ?_⟩
    · simpa using h.1
    · simpa using h.2.2

/-- Exact two-sided peak inequality on every trace `tr` in `U` between `maxLadRk` and `maxWsemFG`. -/
theorem trace_ladRank_WsemFG_two_sided (U : S8S10TraceUniverse) {tr : S8S10OperationalTrace}
    (hmem : U.Mem tr) :
    tr.maxLadRk ≤ U.M_def * tr.maxWsemFG ∧
    tr.maxWsemFG ≤ (U.K_lad + 1) * tr.maxLadRk + (U.K_lad + 1) := by
  rcases U.hConst tr hmem with ⟨_, _, _, _, hK, hM⟩
  constructor
  · rcases tr.hLadRk_ach with ⟨_, hr0⟩ | ⟨i, hi, hreq⟩
    · rw [hr0]; exact Nat.zero_le _
    · rw [hreq]
      have h1 := (tr.dag.ladderOk i hi).1
      have h2 : tr.dag.wsemFGAt i ≤ tr.maxWsemFG := tr.hWsem_ub i hi
      exact Nat.le_trans h1 (Nat.mul_le_mul hM h2)
  · rcases tr.hWsem_ach with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
    · rw [hw0]; exact Nat.zero_le _
    · rw [hweq]
      have h1 := (tr.dag.ladderOk i hi).2
      have h2 : tr.dag.ladRankAt i ≤ tr.maxLadRk := tr.hLadRk_ub i hi
      have h3 : (tr.dag.kLad + 1) * tr.dag.ladRankAt i ≤ (U.K_lad + 1) * tr.maxLadRk :=
        Nat.mul_le_mul (by omega) h2
      have h4 : tr.dag.kLad + 1 ≤ U.K_lad + 1 := by omega
      exact Nat.le_trans h1 (Nat.add_le_add h3 h4)

/-- **HEADLINE EQUIVALENCE 4 (`ladder_cocycle_bounds_WsemFG` `[机证]`):**
    EXACT polynomial equivalence AND exact quasi-polynomial equivalence between
    Division I's ladder-quotiented irregularity cocycle rank `ladRank` (`‖J̄_g‖_lad`)
    and Division V's ladder-compressed free-group semantic width `W_sem^FG`! -/
theorem ladder_cocycle_bounds_WsemFG (U : S8S10TraceUniverse) :
    (PolyBound_LadRank U ↔ PolyBound_WsemFG U) ∧
    (QuasiPolyBound_LadRank U ↔ QuasiPolyBound_WsemFG U) := by
  constructor
  · constructor
    · rintro ⟨C, d, hR⟩
      refine ⟨(U.K_lad + 1) * C + (U.K_lad + 1), d, fun tr hmem => ?_⟩
      have htw := (trace_ladRank_WsemFG_two_sided U hmem).2
      have hr := hR tr hmem
      have hpow : 1 ≤ (tr.n + tr.u + 1) ^ d := Nat.pow_pos (by omega)
      have h1 : (U.K_lad + 1) * tr.maxLadRk ≤ (U.K_lad + 1) * (C * (tr.n + tr.u + 1) ^ d) :=
        Nat.mul_le_mul_left _ hr
      have h2 : U.K_lad + 1 ≤ (U.K_lad + 1) * (tr.n + tr.u + 1) ^ d :=
        Nat.le_mul_of_pos_right _ hpow
      calc tr.maxWsemFG
          ≤ (U.K_lad + 1) * tr.maxLadRk + (U.K_lad + 1) := htw
        _ ≤ (U.K_lad + 1) * (C * (tr.n + tr.u + 1) ^ d) + (U.K_lad + 1) * (tr.n + tr.u + 1) ^ d :=
              Nat.add_le_add h1 h2
        _ = ((U.K_lad + 1) * C + (U.K_lad + 1)) * (tr.n + tr.u + 1) ^ d := by
              rw [← Nat.mul_assoc, ← Nat.add_mul]
    · rintro ⟨C, d, hW⟩
      refine ⟨U.M_def * C, d, fun tr hmem => ?_⟩
      have htw := (trace_ladRank_WsemFG_two_sided U hmem).1
      have hw := hW tr hmem
      calc tr.maxLadRk
          ≤ U.M_def * tr.maxWsemFG := htw
        _ ≤ U.M_def * (C * (tr.n + tr.u + 1) ^ d) := Nat.mul_le_mul_left _ hw
        _ = (U.M_def * C) * (tr.n + tr.u + 1) ^ d := (Nat.mul_assoc _ _ _).symm
  · constructor
    · rintro ⟨C, c, hR⟩
      refine ⟨C + (U.K_lad + 1) + 2, c, fun tr hmem => ?_⟩
      let L := log2Nat (tr.n + tr.u + 2) + 1
      have hL1 : 1 ≤ L ^ c := Nat.pow_pos (by omega)
      have htw := (trace_ladRank_WsemFG_two_sided U hmem).2
      have hr : tr.maxLadRk ≤ 2 ^ (C * L ^ c) := hR tr hmem
      have hpos : 1 ≤ 2 ^ (C * L ^ c) := pow2_pos _
      have hK : U.K_lad + 1 ≤ 2 ^ (U.K_lad + 1) := id_le_pow2 (U.K_lad + 1)
      have hsum : tr.maxWsemFG ≤ (U.K_lad + 1) * (tr.maxLadRk + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; exact htw
      have hr1 : tr.maxLadRk + 1 ≤ 2 ^ (C * L ^ c + 1) := by
        rw [Nat.pow_succ]; omega
      have hprod : tr.maxWsemFG ≤ 2 ^ ((U.K_lad + 1) + (C * L ^ c + 1)) := by
        rw [Nat.pow_add]
        exact Nat.le_trans hsum (Nat.mul_le_mul hK hr1)
      have hexp : (U.K_lad + 1) + (C * L ^ c + 1) ≤ (C + (U.K_lad + 1) + 2) * L ^ c := by
        have hK1 : U.K_lad + 1 + 1 ≤ (U.K_lad + 1 + 2) * L ^ c := by
          have := Nat.le_mul_of_pos_right (U.K_lad + 1 + 2) hL1
          omega
        have hdist : (C + (U.K_lad + 1) + 2) * L ^ c = C * L ^ c + (U.K_lad + 1 + 2) * L ^ c := by
          rw [Nat.add_assoc C (U.K_lad + 1) 2, Nat.add_mul]
        omega
      exact Nat.le_trans hprod (pow2_mono hexp)
    · rintro ⟨C, c, hW⟩
      refine ⟨C + U.M_def, c, fun tr hmem => ?_⟩
      let L := log2Nat (tr.n + tr.u + 2) + 1
      have hL1 : 1 ≤ L ^ c := Nat.pow_pos (by omega)
      have htw := (trace_ladRank_WsemFG_two_sided U hmem).1
      have hw := hW tr hmem
      have hM : U.M_def ≤ 2 ^ U.M_def := id_le_pow2 U.M_def
      have hprod : tr.maxLadRk ≤ 2 ^ (U.M_def + C * L ^ c) := by
        rw [Nat.pow_add]
        exact Nat.le_trans htw (Nat.mul_le_mul hM hw)
      have hexp : U.M_def + C * L ^ c ≤ (C + U.M_def) * L ^ c := by
        have hM1 : U.M_def ≤ U.M_def * L ^ c := Nat.le_mul_of_pos_right U.M_def hL1
        rw [Nat.add_mul]; omega
      exact Nat.le_trans hprod (pow2_mono hexp)

/-- **Sufficiency of `PolyBound(W_sem^FG)` (and `PolyBound(ladRank)`) ALONE (`[机证]`):**
    `PolyBound_WsemFG U → FullUTLC_DetPolyRAM U` (without needing ANY bound on
    `inv_GAL`, `d_align`, `R_zz`, or `R_ca`!). -/
theorem wsemFG_poly_implies_det_polyram (U : S8S10TraceUniverse)
    (hW : PolyBound_WsemFG U) : FullUTLC_DetPolyRAM U := by
  rcases hW with ⟨C_w, d_w, hW⟩
  refine ⟨15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (C_w + 1) * (U.c_dag + 1), d_w + 2, ?_⟩
  intro tr hmem
  rcases U.hConst tr hmem with ⟨hp, he, hcd, _, _, _⟩
  exact trace_wsemFG_poly_implies_ram tr hp he hcd (hW tr hmem)

theorem ladRank_poly_implies_det_polyram (U : S8S10TraceUniverse)
    (hR : PolyBound_LadRank U) : FullUTLC_DetPolyRAM U :=
  wsemFG_poly_implies_det_polyram U ((ladder_cocycle_bounds_WsemFG U).1.mp hR)

/-- Core Quasi-Polynomial Width-to-RAM Bridge:
    `QuasiPolyBound_WsemFG U → FullUTLC_DetQuasiPolyRAM U`! -/
theorem wsemFG_quasipoly_implies_det_quasipolyram (U : S8S10TraceUniverse)
    (hQ : QuasiPolyBound_WsemFG U) : FullUTLC_DetQuasiPolyRAM U := by
  rcases hQ with ⟨C_w, c_w, hW⟩
  let K_pre := 15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1) + 4
  refine ⟨K_pre + C_w + 2, max c_w 1, ?_⟩
  intro tr hmem
  rcases U.hConst tr hmem with ⟨hp, he, hcd, _, _, _⟩
  let N := tr.n + tr.u + 1
  let L := log2Nat (tr.n + tr.u + 2) + 1
  have hL1 : 1 ≤ L := by omega
  have hLpow1 : 1 ≤ L ^ max c_w 1 := Nat.pow_pos hL1
  have hL_le_pow : L ≤ L ^ max c_w 1 := by
    have h1 := pow_mono_exp (a := L) (e₁ := 1) (e₂ := max c_w 1) hL1 (Nat.le_max_right c_w 1)
    simpa using h1
  have hLcw_le : L ^ c_w ≤ L ^ max c_w 1 := pow_mono_exp hL1 (Nat.le_max_left c_w 1)
  have hN_le_pow2L : N ≤ 2 ^ L := by
    have hlt := lt_pow2_log2Nat_succ (tr.n + tr.u + 2)
    change tr.n + tr.u + 1 ≤ 2 ^ (log2Nat (tr.n + tr.u + 2) + 1)
    omega
  have hPhys : tr.c_phys * (tr.n + tr.b_silent + tr.u) ≤ 15 * U.c_phys * N := by
    have hs : tr.n + tr.b_silent + tr.u ≤ 15 * N := by have := tr.hSilent; omega
    calc tr.c_phys * (tr.n + tr.b_silent + tr.u)
        ≤ U.c_phys * (15 * N) := Nat.mul_le_mul hp hs
      _ = 15 * U.c_phys * N := by ac_rfl
  have hDQ : tr.dag.size + tr.queries ≤ (U.c_dag + 1) * N := by
    have h1 : tr.dag.size ≤ tr.c_dag * N := tr.hDagSize
    have h2 := tr.hQueries
    have h3 : tr.c_dag * N ≤ U.c_dag * N := Nat.mul_le_mul_right N hcd
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hH : tr.H_gram + 1 ≤ (U.c_dag + 1) * N := by
    have h1 := tr.hGram
    have h2 : tr.dag.size ≤ tr.c_dag * N := tr.hDagSize
    have h3 : tr.c_dag * N ≤ U.c_dag * N := Nat.mul_le_mul_right N hcd
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hN1 : 1 ≤ N := by omega
  have hN_le_sq : N ≤ N * N := Nat.le_mul_of_pos_right N hN1
  have hWpos : 1 ≤ tr.maxWsemFG + 1 := by omega
  have hTotal :
      tr.totalRAM ≤ (15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) * (N * N) *
        (tr.maxWsemFG + 1) := by
    have hP1 : tr.c_phys * (tr.n + tr.b_silent + tr.u) ≤ 15 * U.c_phys * (N * N) * (tr.maxWsemFG + 1) := by
      calc tr.c_phys * (tr.n + tr.b_silent + tr.u)
          ≤ 15 * U.c_phys * N := hPhys
        _ ≤ 15 * U.c_phys * (N * N) := Nat.mul_le_mul_left _ hN_le_sq
        _ ≤ 15 * U.c_phys * (N * N) * (tr.maxWsemFG + 1) := Nat.le_mul_of_pos_right _ hWpos
    have hP2 :
        tr.c_eval * (tr.dag.size + tr.queries) * (tr.maxWsemFG + 1) * (tr.H_gram + 1) ≤
        U.c_eval * (U.c_dag + 1) * (U.c_dag + 1) * (N * N) * (tr.maxWsemFG + 1) := by
      have h1 : tr.c_eval * (tr.dag.size + tr.queries) ≤ U.c_eval * (U.c_dag + 1) * N := by
        calc tr.c_eval * (tr.dag.size + tr.queries)
            ≤ U.c_eval * ((U.c_dag + 1) * N) := Nat.mul_le_mul he hDQ
          _ = U.c_eval * (U.c_dag + 1) * N := (Nat.mul_assoc _ _ _).symm
      calc tr.c_eval * (tr.dag.size + tr.queries) * (tr.maxWsemFG + 1) * (tr.H_gram + 1)
          = (tr.c_eval * (tr.dag.size + tr.queries)) * (tr.H_gram + 1) * (tr.maxWsemFG + 1) := by ac_rfl
        _ ≤ (U.c_eval * (U.c_dag + 1) * N) * ((U.c_dag + 1) * N) * (tr.maxWsemFG + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hH)
        _ = U.c_eval * (U.c_dag + 1) * (U.c_dag + 1) * (N * N) * (tr.maxWsemFG + 1) := by ac_rfl
    calc tr.totalRAM
        ≤ tr.c_phys * (tr.n + tr.b_silent + tr.u) +
          tr.c_eval * (tr.dag.size + tr.queries) * (tr.maxWsemFG + 1) * (tr.H_gram + 1) := tr.hRAM
      _ ≤ 15 * U.c_phys * (N * N) * (tr.maxWsemFG + 1) +
          U.c_eval * (U.c_dag + 1) * (U.c_dag + 1) * (N * N) * (tr.maxWsemFG + 1) :=
            Nat.add_le_add hP1 hP2
      _ = (15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) * (N * N) * (tr.maxWsemFG + 1) := by
            rw [← Nat.add_mul, ← Nat.add_mul]
  have hCoef : 15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1) ≤
      2 ^ (15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) :=
    id_le_pow2 _
  have hNN : N * N ≤ 2 ^ (2 * L) := by
    have h2 : N * N ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hN_le_pow2L hN_le_pow2L
    rw [← Nat.pow_add] at h2
    have heq : L + L = 2 * L := by omega
    rwa [heq] at h2
  have hW1 : tr.maxWsemFG + 1 ≤ 2 ^ (C_w * L ^ c_w + 1) := by
    have hw : tr.maxWsemFG ≤ 2 ^ (C_w * L ^ c_w) := hW tr hmem
    have hpos := pow2_pos (C_w * L ^ c_w)
    rw [Nat.pow_succ]; omega
  have hComb : tr.totalRAM ≤
      2 ^ ((15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) + 2 * L + (C_w * L ^ c_w + 1)) := by
    have h1 := Nat.mul_le_mul hCoef hNN
    rw [← Nat.pow_add] at h1
    have h2 := Nat.mul_le_mul h1 hW1
    rw [← Nat.pow_add] at h2
    exact Nat.le_trans hTotal h2
  have hexp :
      (15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) + 2 * L + (C_w * L ^ c_w + 1) ≤
      (K_pre + C_w + 2) * L ^ max c_w 1 := by
    have hA : 15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1) ≤
        (15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) * L ^ max c_w 1 :=
      Nat.le_mul_of_pos_right _ hLpow1
    have hB : 2 * L ≤ 2 * L ^ max c_w 1 := Nat.mul_le_mul_left 2 hL_le_pow
    have hC : C_w * L ^ c_w ≤ C_w * L ^ max c_w 1 := Nat.mul_le_mul_left C_w hLcw_le
    have hdist : (K_pre + C_w + 2) * L ^ max c_w 1 =
        (15 * U.c_phys + U.c_eval * (U.c_dag + 1) * (U.c_dag + 1)) * L ^ max c_w 1 +
        4 * L ^ max c_w 1 + C_w * L ^ max c_w 1 + 2 * L ^ max c_w 1 := by
      dsimp only [K_pre]
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  exact Nat.le_trans hComb (pow2_mono hexp)

/-- Helper: if `ampDepth ≤ c * log₂(log₂(n + u + 2) + 2) + d0` uniformly on `U`,
    then `QuasiPolyBound_WsemFG U` holds! -/
theorem loglog_ampDepth_implies_quasipoly_WsemFG (U : S8S10TraceUniverse)
    {c d0 : Nat}
    (hAmp : ∀ tr, U.Mem tr → ∀ i, i < tr.dag.size →
      tr.dag.ampDepth i ≤ c * log2Nat (log2Nat (tr.n + tr.u + 2) + 2) + d0) :
    QuasiPolyBound_WsemFG U := by
  let A := 4 * U.B_max * (U.c_dag + 1) + 1
  refine ⟨(A + 2) * (2 ^ d0 * 2 ^ c), c + 1, fun tr hmem => ?_⟩
  rcases U.hConst tr hmem with ⟨_, _, hcd, hB, _, _⟩
  let N := tr.n + tr.u + 1
  let L := log2Nat (tr.n + tr.u + 2) + 1
  have hL1 : 1 ≤ L := by omega
  rcases tr.hWsem_ach with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
  · rw [hw0]; exact Nat.zero_le _
  · rw [hweq]
    have hraw := (unified_dag_master_bottleneck tr.dag hi).2.1
    have hbase := trace_base_envelope_le tr hB hcd
    have hbase' : 4 * tr.dag.baseW * (tr.dag.size + 1) ≤ A * N := by
      have h1 : 4 * U.B_max * (U.c_dag + 1) ≤ A := by omega
      exact Nat.le_trans hbase (Nat.mul_le_mul_right _ h1)
    have hN_le_pow2L : N ≤ 2 ^ L := by
      have hlt := lt_pow2_log2Nat_succ (tr.n + tr.u + 2)
      change tr.n + tr.u + 1 ≤ 2 ^ (log2Nat (tr.n + tr.u + 2) + 1)
      omega
    have hBasePow : A * N ≤ 2 ^ ((A + 2) * L) := by
      have hA : A ≤ 2 ^ A := id_le_pow2 A
      calc A * N ≤ 2 ^ A * 2 ^ L := Nat.mul_le_mul hA hN_le_pow2L
        _ = 2 ^ (A + L) := (Nat.pow_add 2 A L).symm
        _ ≤ 2 ^ ((A + 2) * L) := by
            apply pow2_mono
            have hAL : A ≤ A * L := Nat.le_mul_of_pos_right A hL1
            rw [Nat.add_mul]; omega
    have hE1 : 2 ^ tr.dag.ampDepth i ≤ 2 ^ d0 * (log2Nat (tr.n + tr.u + 2) + 2) ^ c :=
      pow2_of_loglog_bound (hAmp tr hmem i hi)
    have hL2 : log2Nat (tr.n + tr.u + 2) + 2 ≤ 2 * L := by omega
    have hE : 2 ^ tr.dag.ampDepth i ≤ (2 ^ d0 * 2 ^ c) * L ^ c := by
      calc 2 ^ tr.dag.ampDepth i
          ≤ 2 ^ d0 * (log2Nat (tr.n + tr.u + 2) + 2) ^ c := hE1
        _ ≤ 2 ^ d0 * (2 * L) ^ c := Nat.mul_le_mul_left _ (pow_mono_base hL2)
        _ = 2 ^ d0 * (2 ^ c * L ^ c) := by rw [Nat.mul_pow]
        _ = (2 ^ d0 * 2 ^ c) * L ^ c := (Nat.mul_assoc _ _ _).symm
    calc tr.dag.wsemFGAt i
        ≤ (4 * tr.dag.baseW * (tr.dag.size + 1)) ^ (2 ^ tr.dag.ampDepth i) := hraw
      _ ≤ (A * N) ^ (2 ^ tr.dag.ampDepth i) := pow_mono_base hbase'
      _ ≤ (2 ^ ((A + 2) * L)) ^ (2 ^ tr.dag.ampDepth i) := pow_mono_base hBasePow
      _ = 2 ^ (((A + 2) * L) * (2 ^ tr.dag.ampDepth i)) := (Nat.pow_mul 2 _ _).symm
      _ ≤ 2 ^ (((A + 2) * (2 ^ d0 * 2 ^ c)) * L ^ (c + 1)) := by
          apply pow2_mono
          calc ((A + 2) * L) * (2 ^ tr.dag.ampDepth i)
              ≤ ((A + 2) * L) * ((2 ^ d0 * 2 ^ c) * L ^ c) := Nat.mul_le_mul_left _ hE
            _ = ((A + 2) * (2 ^ d0 * 2 ^ c)) * (L ^ c * L) := by ac_rfl
            _ = ((A + 2) * (2 ^ d0 * 2 ^ c)) * L ^ (c + 1) := by rw [← Nat.pow_succ]

/-- **HEADLINE QUASIPOLYRAM COLLAPSE THEOREM (`quasipolyram_collapse_theorem` `[机证]`):**
    `O(log log u)` on ANY ONE of `(inv_GAL, d_align, R_ca)` collapses directly into
    `QuasiPolyBound(W_sem^FG)` (equivalently `QuasiPolyBound(ladRank)`), which
    unconditionally closes `FullUTLC_DetQuasiPolyRAM(n + u)`! -/
theorem quasipolyram_collapse_theorem (U : S8S10TraceUniverse) :
    ((GAL92_LogLog U ∨ FIFO_DAlign_LogLog U ∨ Girard_Rca_LogLog U) →
      QuasiPolyBound_WsemFG U ∧ QuasiPolyBound_LadRank U ∧ FullUTLC_DetQuasiPolyRAM U) ∧
    (PolyBound_WsemFG U → QuasiPolyBound_WsemFG U) ∧
    (FullUTLC_DetPolyRAM U → FullUTLC_DetQuasiPolyRAM U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h3
    have hQ : QuasiPolyBound_WsemFG U := by
      rcases h3 with ⟨c, d0, hGAL⟩ | ⟨c, d0, hAl⟩ | ⟨c, r0, hRca⟩
      · exact loglog_ampDepth_implies_quasipoly_WsemFG U (c := c) (d0 := d0 + 2) (fun tr hmem i hi => by
          have h1 := ampDepth_le_two_add_invGAL tr.dag hi
          have h2 := tr.hInvGAL_ub i hi
          have h3 := hGAL tr hmem
          omega)
      · exact loglog_ampDepth_implies_quasipoly_WsemFG U (c := c) (d0 := d0) (fun tr hmem i hi => by
          have h1 := ampDepth_le_dAlign tr.dag i hi
          have h2 := tr.hDAlign_ub i hi
          have h3 := hAl tr hmem
          omega)
      · exact loglog_ampDepth_implies_quasipoly_WsemFG U (c := c) (d0 := r0) (fun tr hmem i hi => by
          have h1 := ampDepth_le_rCa tr.dag i hi
          have h2 := tr.hRca_ub i hi
          have h3 := hRca tr hmem
          omega)
    exact ⟨hQ, (ladder_cocycle_bounds_WsemFG U).2.mpr hQ, wsemFG_quasipoly_implies_det_quasipolyram U hQ⟩
  · rintro ⟨C, d, hW⟩
    refine ⟨C + d + 2, 1, fun tr hmem => ?_⟩
    rw [Nat.pow_one]
    exact Nat.le_trans (hW tr hmem) (poly_implies_quasipoly C d (tr.n + tr.u))
  · rintro ⟨C, d, hR⟩
    refine ⟨C + d + 2, 1, fun tr hmem => ?_⟩
    rw [Nat.pow_one]
    exact Nat.le_trans (hR tr hmem) (poly_implies_quasipoly C d (tr.n + tr.u))


/-! ============================================================================
    PART 4: Concrete Operational S8S10 DAG Witnesses (`UnifiedS8S10DAG` Families)
            Realizing ALL 9 Consistent Implication Profiles + `R_zz`/`R_ca` Splits
    ============================================================================ -/

/-! ### 4.1 Witness Family A: `linearAmplifyingSpineDAG`
    Linearly-chained SUPER-ADDITIVE zero-grade inverted-level aligned-stripping spine!
    - EVERY step `i + 1` composes `cut i 0` with `isAmp = true`, `w(i+1) = w(i) + B + 1`
      (genuinely exceeding `max(w i, w 0) + B` at EVERY step!),
    - `inv_GAL(d) = d`, `d_align(d) = d`, `R_ca(d) = d`, `R_zz(d) = d`, `ampDepth(d) = d` (ALL `Θ(u)`!),
    - YET `W_sem^FG(d) = B + d * (B + 1) = O(u)` and `ladRank(d) = O(u)` (STRICTLY LINEAR)! -/

def linAmpMeta : CutMeta :=
  { isAmp := true, galInv := true, galBaseStep := false, alignStrip := true, girardRes := true }

def linAmpNode (B : Nat) : Nat → S8S10DAGNode
  | 0     => .atom gradeZero 0 0 B B
  | i + 1 => .cut i 0 linAmpMeta (B + (i + 1) * (B + 1)) (B + (i + 1) * (B + 1))

theorem linAmpNode_wFG (B i : Nat) : (linAmpNode B i).wFG = B + i * (B + 1) := by
  cases i <;> simp [linAmpNode, S8S10DAGNode.wFG]

theorem linAmpNode_rk (B i : Nat) : (linAmpNode B i).rk = B + i * (B + 1) := by
  cases i <;> simp [linAmpNode, S8S10DAGNode.rk]

def linearAmplifyingSpineDAG (d B : Nat) (hB : 1 ≤ B) : UnifiedS8S10DAG where
  size := d + 1
  baseW := B
  hBaseW := hB
  kLad := 1
  mDef := 1
  hMDef := Nat.le_refl 1
  node := linAmpNode B
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    cases i with
    | zero => trivial
    | succ k => simp [linAmpNode]
  gradeOk := by
    intro i _
    cases i with
    | zero => rfl
    | succ k => simp [linAmpNode, gradeAdd_zero_left]
  wFGPos := by
    intro i _
    rw [linAmpNode_wFG]; omega
  widthOk := by
    intro i _
    cases i with
    | zero => simp [linAmpNode]
    | succ k =>
      change B + (k + 1) * (B + 1) ≤
        (linAmpNode B k).wFG * (linAmpNode B 0).wFG + (linAmpNode B k).wFG + (linAmpNode B 0).wFG
      rw [linAmpNode_wFG, linAmpNode_wFG]
      simp only [Nat.zero_mul, Nat.add_zero]
      have hpos : 1 ≤ (B + k * (B + 1)) * B := Nat.mul_pos (by omega) hB
      have hstep : B + (k + 1) * (B + 1) = (B + k * (B + 1)) + B + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hstep]
      omega
  gateOk := by
    intro i _
    cases i with
    | zero => trivial
    | succ k =>
      change
        (linAmpMeta.isAmp = true →
          (linAmpMeta.galInv = true ∨ linAmpMeta.galBaseStep = true) ∧
          linAmpMeta.alignStrip = true ∧
          gradeZero = gradeZero ∧
          linAmpMeta.girardRes = true) ∧
        (linAmpMeta.girardRes = true →
          gradeZero = gradeZero ∧
          max (linAmpNode B k).wFG (linAmpNode B 0).wFG < B + (k + 1) * (B + 1))
      refine ⟨fun _ => ⟨Or.inl rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, ?_⟩⟩
      rw [linAmpNode_wFG, linAmpNode_wFG]
      have hstep : B + (k + 1) * (B + 1) = (B + k * (B + 1)) + B + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
  galBaseCap := fun _ => 0
  galBaseCap_le2 := by intro _ _; omega
  galBaseCapOk := by
    intro i _
    cases i with
    | zero => trivial
    | succ k => simp [linAmpNode, linAmpMeta]
  ladderOk := by
    intro i _
    rw [linAmpNode_rk, linAmpNode_wFG]; omega

theorem linearAmplifyingSpine_metrics (d B : Nat) (hB : 1 ≤ B) :
    ∀ i, i ≤ d →
      (linearAmplifyingSpineDAG d B hB).invGAL i = i ∧
      (linearAmplifyingSpineDAG d B hB).dAlign i = i ∧
      (linearAmplifyingSpineDAG d B hB).rCa i = i ∧
      (linearAmplifyingSpineDAG d B hB).rZz i = i ∧
      (linearAmplifyingSpineDAG d B hB).ampDepth i = i := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : 0 < (linearAmplifyingSpineDAG d B hB).size := by simp [linearAmplifyingSpineDAG]
    refine ⟨invGAL_atom _ h0 rfl, dAlign_atom _ h0 rfl, rCa_atom _ h0 rfl,
            rZz_atom _ h0 rfl, ampDepth_atom _ h0 rfl⟩
  | succ k ih =>
    intro hk
    have hi : k + 1 < (linearAmplifyingSpineDAG d B hB).size := by simp [linearAmplifyingSpineDAG]; omega
    have h0 : 0 < (linearAmplifyingSpineDAG d B hB).size := by simp [linearAmplifyingSpineDAG]
    have ihk := ih (by omega)
    have h0inv : (linearAmplifyingSpineDAG d B hB).invGAL 0 = 0 := invGAL_atom _ h0 rfl
    have h0al  : (linearAmplifyingSpineDAG d B hB).dAlign 0 = 0 := dAlign_atom _ h0 rfl
    have h0rca : (linearAmplifyingSpineDAG d B hB).rCa 0 = 0 := rCa_atom _ h0 rfl
    have h0rzz : (linearAmplifyingSpineDAG d B hB).rZz 0 = 0 := rZz_atom _ h0 rfl
    have h0amp : (linearAmplifyingSpineDAG d B hB).ampDepth 0 = 0 := ampDepth_atom _ h0 rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [invGAL_cut _ hi rfl, ihk.1, h0inv]; simp [linAmpMeta]
    · rw [dAlign_cut _ hi rfl, ihk.2.1, h0al]; simp [linAmpMeta]
    · rw [rCa_cut _ hi rfl, ihk.2.2.1, h0rca]; simp [linAmpMeta]
    · rw [rZz_cut _ hi rfl, ihk.2.2.2.1, h0rzz]
      simp [linearAmplifyingSpineDAG, isZeroGrade_zero]
    · rw [ampDepth_cut _ hi rfl, ihk.2.2.2.2, h0amp]; simp [linAmpMeta]

def mkLinAmpTrace (d : Nat) : S8S10OperationalTrace where
  n := 1
  u := d
  b_silent := 0
  dag := linearAmplifyingSpineDAG d 1 (Nat.le_refl 1)
  queries := d
  H_gram := d + 1
  totalRAM := 2 * (d + 2)
  maxInvGAL := d
  maxDAlign := d
  maxRzz := d
  maxRca := d
  maxLadRk := 1 + 2 * d
  maxWsemFG := 1 + 2 * d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  hSilent := Nat.zero_le _
  hDagSize := by simp [linearAmplifyingSpineDAG]
  hQueries := Nat.le_refl d
  hGram := by simp [linearAmplifyingSpineDAG]
  hInvGAL_ub := by
    intro i hi
    have hle : i ≤ d := by simp [linearAmplifyingSpineDAG] at hi; omega
    rw [(linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) i hle).1]; omega
  hInvGAL_ach := Or.inr ⟨d, by simp [linearAmplifyingSpineDAG],
    (linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) d (Nat.le_refl d)).1.symm⟩
  hDAlign_ub := by
    intro i hi
    have hle : i ≤ d := by simp [linearAmplifyingSpineDAG] at hi; omega
    rw [(linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) i hle).2.1]; omega
  hDAlign_ach := Or.inr ⟨d, by simp [linearAmplifyingSpineDAG],
    (linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) d (Nat.le_refl d)).2.1.symm⟩
  hRzz_ub := by
    intro i hi
    have hle : i ≤ d := by simp [linearAmplifyingSpineDAG] at hi; omega
    rw [(linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) i hle).2.2.2.1]; omega
  hRzz_ach := Or.inr ⟨d, by simp [linearAmplifyingSpineDAG],
    (linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) d (Nat.le_refl d)).2.2.2.1.symm⟩
  hRca_ub := by
    intro i hi
    have hle : i ≤ d := by simp [linearAmplifyingSpineDAG] at hi; omega
    rw [(linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) i hle).2.2.1]; omega
  hRca_ach := Or.inr ⟨d, by simp [linearAmplifyingSpineDAG],
    (linearAmplifyingSpine_metrics d 1 (Nat.le_refl 1) d (Nat.le_refl d)).2.2.1.symm⟩
  hLadRk_ub := by
    intro i hi
    have hle : i ≤ d := by simp [linearAmplifyingSpineDAG] at hi; omega
    change (linAmpNode 1 i).rk ≤ 1 + 2 * d
    rw [linAmpNode_rk]; omega
  hLadRk_ach := Or.inr ⟨d, by simp [linearAmplifyingSpineDAG], by
    change 1 + 2 * d = (linAmpNode 1 d).rk; rw [linAmpNode_rk]; omega⟩
  hWsem_ub := by
    intro i hi
    have hle : i ≤ d := by simp [linearAmplifyingSpineDAG] at hi; omega
    change (linAmpNode 1 i).wFG ≤ 1 + 2 * d
    rw [linAmpNode_wFG]; omega
  hWsem_ach := Or.inr ⟨d, by simp [linearAmplifyingSpineDAG], by
    change 1 + 2 * d = (linAmpNode 1 d).wFG; rw [linAmpNode_wFG]; omega⟩
  hRAM := by
    simp only [linearAmplifyingSpineDAG, Nat.one_mul, Nat.add_zero]
    have h1 : 2 ≤ (d + 1 + d) * (1 + 2 * d + 1) := by
      have ha : 1 ≤ d + 1 + d := by omega
      have hb : 2 ≤ 1 + 2 * d + 1 := by omega
      calc 2 = 1 * 2 := rfl
        _ ≤ (d + 1 + d) * (1 + 2 * d + 1) := Nat.mul_le_mul ha hb
    have h2 : 2 * (d + 2) ≤ (d + 1 + d) * (1 + 2 * d + 1) * (d + 1 + 1) := by
      have heq : d + 1 + 1 = d + 2 := by omega
      rw [heq]
      exact Nat.mul_le_mul_right (d + 2) h1
    omega

def U_linAmpSpine : S8S10TraceUniverse where
  Mem := fun tr => ∃ d : Nat, tr = mkLinAmpTrace d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  B_max := 1
  K_lad := 1
  M_def := 1
  hConst := by
    intro tr ⟨d, hd⟩; subst hd
    exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩


/-! ### 4.2 Witness Family B: Parametrized Operational Additive Spine `additiveFlagSpineDAG`
    For ANY Boolean triple `(bGAL, bAlign, bGirard : Bool)`:
    - If `bGirard = true`: zero-grade spine `grade = (0, 0)`, `w(i) = 1 + i` (strictly increasing `+1`
      at every cut, satisfying `max(w i, w 0) < w (i+1)` AND `w(i+1) ≤ max + baseW` with `baseW = 1`!).
    - If `bGirard = false`: drifted spine `grade(i) = (i + 1, i + 1) ≠ (0, 0)` (Girard drift barrier
      forces `R_ca = 0` AND `R_zz = 0`!), `w(i) = 1 + i`.
    - `inv_GAL(d) = if bGAL then d else 0`, `d_align(d) = if bAlign then d else 0`,
      `R_ca(d) = if bGirard then d else 0`, `W_sem^FG(d) = d + 1 = O(u)`!
    This SINGLE clean operational DAG family constructively realizes ALL 8 Boolean combinations
    of `(GAL92_Bounded, FIFO_DAlign_Bounded, Girard_Rca_Bounded)` with `PolyBound(W_sem^FG)`! -/

def flagMeta (bG bA bR : Bool) : CutMeta :=
  { isAmp := false, galInv := bG, galBaseStep := false, alignStrip := bA, girardRes := bR }

def flagAtomGrade (bR : Bool) : ExpGrade :=
  if bR then gradeZero else (1, 1)

def flagGrade (bR : Bool) (i : Nat) : ExpGrade :=
  if bR then gradeZero else ((i + 1 : Nat), (i + 1 : Nat))

def flagNode (bG bA bR : Bool) : Nat → S8S10DAGNode
  | 0     => .atom (flagAtomGrade bR) 0 0 1 1
  | i + 1 => .cut i 0 (flagMeta bG bA bR) (i + 2) (i + 2)

theorem flagNode_wFG (bG bA bR : Bool) (i : Nat) : (flagNode bG bA bR i).wFG = i + 1 := by
  cases i <;> simp [flagNode, S8S10DAGNode.wFG]

theorem flagNode_rk (bG bA bR : Bool) (i : Nat) : (flagNode bG bA bR i).rk = i + 1 := by
  cases i <;> simp [flagNode, S8S10DAGNode.rk]

def additiveFlagSpineDAG (bG bA bR : Bool) (d : Nat) : UnifiedS8S10DAG where
  size := d + 1
  baseW := 1
  hBaseW := Nat.le_refl 1
  kLad := 1
  mDef := 1
  hMDef := Nat.le_refl 1
  node := flagNode bG bA bR
  grade := flagGrade bR
  topOrd := by
    intro i _
    cases i with
    | zero => trivial
    | succ k => simp [flagNode]
  gradeOk := by
    intro i _
    cases i with
    | zero =>
      cases bR <;> simp [flagNode, flagGrade, flagAtomGrade]
    | succ k =>
      cases bR
      · simp only [flagNode, flagGrade, Bool.false_eq_true, ↓reduceIte, gradeAdd, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
      · simp [flagNode, flagGrade, gradeAdd_zero_left]
  wFGPos := by
    intro i _
    rw [flagNode_wFG]; omega
  widthOk := by
    intro i _
    cases i with
    | zero => simp [flagNode]
    | succ k =>
      change k + 2 ≤ max (flagNode bG bA bR k).wFG (flagNode bG bA bR 0).wFG + 1
      rw [flagNode_wFG, flagNode_wFG]
      omega
  gateOk := by
    intro i _
    cases i with
    | zero => trivial
    | succ k =>
      change
        ((flagMeta bG bA bR).isAmp = true →
          ((flagMeta bG bA bR).galInv = true ∨ (flagMeta bG bA bR).galBaseStep = true) ∧
          (flagMeta bG bA bR).alignStrip = true ∧
          flagGrade bR (k + 1) = gradeZero ∧
          (flagMeta bG bA bR).girardRes = true) ∧
        ((flagMeta bG bA bR).girardRes = true →
          flagGrade bR (k + 1) = gradeZero ∧
          max (flagNode bG bA bR k).wFG (flagNode bG bA bR 0).wFG < k + 2)
      refine ⟨(fun h => by cases h), fun h => ?_⟩
      have hbR : bR = true := h
      subst hbR
      refine ⟨rfl, ?_⟩
      rw [flagNode_wFG, flagNode_wFG]
      omega
  galBaseCap := fun _ => 0
  galBaseCap_le2 := by intro _ _; omega
  galBaseCapOk := by
    intro i _
    cases i with
    | zero => trivial
    | succ k => simp [flagNode, flagMeta]
  ladderOk := by
    intro i _
    rw [flagNode_rk, flagNode_wFG]; omega

theorem additiveFlagSpine_metrics (bG bA bR : Bool) (d : Nat) :
    ∀ i, i ≤ d →
      (additiveFlagSpineDAG bG bA bR d).invGAL i = (if bG then i else 0) ∧
      (additiveFlagSpineDAG bG bA bR d).dAlign i = (if bA then i else 0) ∧
      (additiveFlagSpineDAG bG bA bR d).rCa i = (if bR then i else 0) ∧
      (additiveFlagSpineDAG bG bA bR d).rZz i = (if bR then i else 0) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : 0 < (additiveFlagSpineDAG bG bA bR d).size := by simp [additiveFlagSpineDAG]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invGAL_atom _ h0 rfl]; cases bG <;> rfl
    · rw [dAlign_atom _ h0 rfl]; cases bA <;> rfl
    · rw [rCa_atom _ h0 rfl]; cases bR <;> rfl
    · rw [rZz_atom _ h0 rfl]; cases bR <;> rfl
  | succ k ih =>
    intro hk
    have hi : k + 1 < (additiveFlagSpineDAG bG bA bR d).size := by simp [additiveFlagSpineDAG]; omega
    have h0 : 0 < (additiveFlagSpineDAG bG bA bR d).size := by simp [additiveFlagSpineDAG]
    have ihk := ih (by omega)
    have h0inv : (additiveFlagSpineDAG bG bA bR d).invGAL 0 = 0 := invGAL_atom _ h0 rfl
    have h0al  : (additiveFlagSpineDAG bG bA bR d).dAlign 0 = 0 := dAlign_atom _ h0 rfl
    have h0rca : (additiveFlagSpineDAG bG bA bR d).rCa 0 = 0 := rCa_atom _ h0 rfl
    have h0rzz : (additiveFlagSpineDAG bG bA bR d).rZz 0 = 0 := rZz_atom _ h0 rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invGAL_cut _ hi rfl, ihk.1, h0inv]
      cases bG <;> simp [flagMeta]
    · rw [dAlign_cut _ hi rfl, ihk.2.1, h0al]
      cases bA <;> simp [flagMeta]
    · rw [rCa_cut _ hi rfl, ihk.2.2.1, h0rca]
      cases bR <;> simp [flagMeta]
    · rw [rZz_cut _ hi rfl, ihk.2.2.2, h0rzz]
      cases bR
      · have hnz : isZeroGrade ((additiveFlagSpineDAG bG bA false d).grade 0) = false := by
          simp [additiveFlagSpineDAG, flagGrade, isZeroGrade]
        simp [hnz]
      · simp [additiveFlagSpineDAG, flagGrade, isZeroGrade_zero]

def mkFlagTrace (bG bA bR : Bool) (d : Nat) : S8S10OperationalTrace where
  n := 1
  u := d
  b_silent := 0
  dag := additiveFlagSpineDAG bG bA bR d
  queries := d
  H_gram := d + 1
  totalRAM := 2 * (d + 2)
  maxInvGAL := if bG then d else 0
  maxDAlign := if bA then d else 0
  maxRzz := if bR then d else 0
  maxRca := if bR then d else 0
  maxLadRk := d + 1
  maxWsemFG := d + 1
  c_phys := 1
  c_eval := 1
  c_dag := 1
  hSilent := Nat.zero_le _
  hDagSize := by simp [additiveFlagSpineDAG]
  hQueries := Nat.le_refl d
  hGram := by simp [additiveFlagSpineDAG]
  hInvGAL_ub := by
    intro i hi
    have hle : i ≤ d := by simp [additiveFlagSpineDAG] at hi; omega
    rw [(additiveFlagSpine_metrics bG bA bR d i hle).1]
    cases bG <;> simp; omega
  hInvGAL_ach := Or.inr ⟨d, by simp [additiveFlagSpineDAG],
    (additiveFlagSpine_metrics bG bA bR d d (Nat.le_refl d)).1.symm⟩
  hDAlign_ub := by
    intro i hi
    have hle : i ≤ d := by simp [additiveFlagSpineDAG] at hi; omega
    rw [(additiveFlagSpine_metrics bG bA bR d i hle).2.1]
    cases bA <;> simp; omega
  hDAlign_ach := Or.inr ⟨d, by simp [additiveFlagSpineDAG],
    (additiveFlagSpine_metrics bG bA bR d d (Nat.le_refl d)).2.1.symm⟩
  hRzz_ub := by
    intro i hi
    have hle : i ≤ d := by simp [additiveFlagSpineDAG] at hi; omega
    rw [(additiveFlagSpine_metrics bG bA bR d i hle).2.2.2]
    cases bR <;> simp; omega
  hRzz_ach := Or.inr ⟨d, by simp [additiveFlagSpineDAG],
    (additiveFlagSpine_metrics bG bA bR d d (Nat.le_refl d)).2.2.2.symm⟩
  hRca_ub := by
    intro i hi
    have hle : i ≤ d := by simp [additiveFlagSpineDAG] at hi; omega
    rw [(additiveFlagSpine_metrics bG bA bR d i hle).2.2.1]
    cases bR <;> simp; omega
  hRca_ach := Or.inr ⟨d, by simp [additiveFlagSpineDAG],
    (additiveFlagSpine_metrics bG bA bR d d (Nat.le_refl d)).2.2.1.symm⟩
  hLadRk_ub := by
    intro i hi
    have hle : i ≤ d := by simp [additiveFlagSpineDAG] at hi; omega
    change (flagNode bG bA bR i).rk ≤ d + 1
    rw [flagNode_rk]; omega
  hLadRk_ach := Or.inr ⟨d, by simp [additiveFlagSpineDAG], by
    change d + 1 = (flagNode bG bA bR d).rk; rw [flagNode_rk]⟩
  hWsem_ub := by
    intro i hi
    have hle : i ≤ d := by simp [additiveFlagSpineDAG] at hi; omega
    change (flagNode bG bA bR i).wFG ≤ d + 1
    rw [flagNode_wFG]; omega
  hWsem_ach := Or.inr ⟨d, by simp [additiveFlagSpineDAG], by
    change d + 1 = (flagNode bG bA bR d).wFG; rw [flagNode_wFG]⟩
  hRAM := by
    simp only [additiveFlagSpineDAG, Nat.one_mul, Nat.add_zero]
    have h1 : 2 ≤ (d + 1 + d) * (d + 1 + 1) := by
      have ha : 1 ≤ d + 1 + d := by omega
      have hb : 2 ≤ d + 1 + 1 := by omega
      calc 2 = 1 * 2 := rfl
        _ ≤ (d + 1 + d) * (d + 1 + 1) := Nat.mul_le_mul ha hb
    have h2 : 2 * (d + 2) ≤ (d + 1 + d) * (d + 1 + 1) * (d + 1 + 1) := by
      have heq : d + 1 + 1 = d + 2 := by omega
      calc 2 * (d + 2) ≤ (d + 1 + d) * (d + 1 + 1) * (d + 2) := Nat.mul_le_mul_right (d + 2) h1
        _ = (d + 1 + d) * (d + 1 + 1) * (d + 1 + 1) := by rw [heq]
    omega

def U_flag (bG bA bR : Bool) : S8S10TraceUniverse where
  Mem := fun tr => ∃ d : Nat, tr = mkFlagTrace bG bA bR d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  B_max := 1
  K_lad := 1
  M_def := 1
  hConst := by
    intro tr ⟨d, hd⟩; subst hd
    exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

theorem U_flag_characterization (bG bA bR : Bool) :
    (GAL92_Bounded (U_flag bG bA bR) ↔ bG = false) ∧
    (FIFO_DAlign_Bounded (U_flag bG bA bR) ↔ bA = false) ∧
    (Girard_Rca_Bounded (U_flag bG bA bR) ↔ bR = false) ∧
    PolyBound_WsemFG (U_flag bG bA bR) ∧
    PolyBound_LadRank (U_flag bG bA bR) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro ⟨L, hL⟩
      cases bG with
      | false => rfl
      | true =>
        have h := hL (mkFlagTrace true bA bR (L + 1)) ⟨L + 1, rfl⟩
        simp [mkFlagTrace] at h; omega
    · intro hb; subst hb
      exact ⟨0, by intro tr ⟨d, hd⟩; subst hd; simp [mkFlagTrace]⟩
  · constructor
    · intro ⟨D, hD⟩
      cases bA with
      | false => rfl
      | true =>
        have h := hD (mkFlagTrace bG true bR (D + 1)) ⟨D + 1, rfl⟩
        simp [mkFlagTrace] at h; omega
    · intro hb; subst hb
      exact ⟨0, by intro tr ⟨d, hd⟩; subst hd; simp [mkFlagTrace]⟩
  · constructor
    · intro ⟨R, hR⟩
      cases bR with
      | false => rfl
      | true =>
        have h := hR (mkFlagTrace bG bA true (R + 1)) ⟨R + 1, rfl⟩
        simp [mkFlagTrace] at h; omega
    · intro hb; subst hb
      exact ⟨0, by intro tr ⟨d, hd⟩; subst hd; simp [mkFlagTrace]⟩
  · refine ⟨1, 1, fun tr ⟨d, hd⟩ => ?_⟩
    subst hd; simp [mkFlagTrace]
  · refine ⟨1, 1, fun tr ⟨d, hd⟩ => ?_⟩
    subst hd; simp [mkFlagTrace]


/-! ### 4.3 Witness Family C: Two-Way Operational Separation of `R_zz` vs `R_ca`
    - `oppDriftAmpChainDAG d`: repeated opposite-drift compensations `(-1,0)+(+1,0)=(0,0)`
      with `+1` width growth: **`R_zz = 0` everywhere**, yet **`R_ca = d → ∞`**!
    - `nonAmpZeroChainDAG d`: repeated non-amplifying `(0,0)+(0,0)` compositions with
      constant width `W_sem^FG = 1`: **`R_ca = 0` everywhere**, yet **`R_zz = d → ∞`**! -/

def oppAmpEvenMeta : CutMeta :=
  { isAmp := false, galInv := false, galBaseStep := false, alignStrip := false, girardRes := true }

def oppAmpOddMeta : CutMeta :=
  { isAmp := false, galInv := false, galBaseStep := false, alignStrip := false, girardRes := false }

def oppDriftAmpNode : Nat → S8S10DAGNode
  | 0 => .atom (1, 0) 0 0 1 1
  | 1 => .atom (-1, 0) 0 0 1 1
  | i + 2 =>
    if i % 2 = 0 then
      .cut (i + 1) 0 oppAmpEvenMeta (i / 2 + 2) (i / 2 + 2)
    else
      .cut (i + 1) 1 oppAmpOddMeta (i / 2 + 2) (i / 2 + 2)

def oppDriftAmpGrade : Nat → ExpGrade
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | i + 2 => if i % 2 = 0 then gradeZero else (-1, 0)

theorem oppDriftAmpNode_wFG (i : Nat) :
    (oppDriftAmpNode i).wFG = match i with | 0 => 1 | 1 => 1 | k + 2 => k / 2 + 2 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    unfold oppDriftAmpNode
    by_cases h : k % 2 = 0 <;> simp [h, S8S10DAGNode.wFG]

theorem oppDriftAmpNode_rk (i : Nat) :
    (oppDriftAmpNode i).rk = (oppDriftAmpNode i).wFG := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    unfold oppDriftAmpNode
    by_cases h : k % 2 = 0 <;> simp [h, S8S10DAGNode.wFG, S8S10DAGNode.rk]

def oppDriftAmpChainDAG (d : Nat) : UnifiedS8S10DAG where
  size := 2 * d + 2
  baseW := 1
  hBaseW := Nat.le_refl 1
  kLad := 1
  mDef := 1
  hMDef := Nat.le_refl 1
  node := oppDriftAmpNode
  grade := oppDriftAmpGrade
  topOrd := by
    intro i _
    match i with
    | 0 => trivial
    | 1 => trivial
    | k + 2 =>
      unfold oppDriftAmpNode
      by_cases h : k % 2 = 0 <;> simp [h] <;> omega
  gradeOk := by
    intro i _
    match i with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      unfold oppDriftAmpNode oppDriftAmpGrade
      by_cases h : k % 2 = 0
      · simp only [h, ↓reduceIte]
        match k with
        | 0 => simp [gradeAdd, gradeZero]
        | m + 1 =>
          have hm : m % 2 ≠ 0 := by omega
          simp [hm, gradeAdd, gradeZero]
      · simp only [h, ↓reduceIte]
        match k with
        | 0 => omega
        | m + 1 =>
          have hm : m % 2 = 0 := by omega
          simp [hm, gradeAdd, gradeZero]
  wFGPos := by
    intro i _
    rw [oppDriftAmpNode_wFG]
    match i with | 0 => dsimp only; omega | 1 => dsimp only; omega | k + 2 => dsimp only; omega
  widthOk := by
    intro i _
    match i with
    | 0 => simp [oppDriftAmpNode]
    | 1 => simp [oppDriftAmpNode]
    | k + 2 =>
      by_cases h : k % 2 = 0
      · have hnd : oppDriftAmpNode (k + 2) = .cut (k + 1) 0 oppAmpEvenMeta (k / 2 + 2) (k / 2 + 2) := by
          simp [oppDriftAmpNode, h]
        rw [hnd]
        change k / 2 + 2 ≤ max (oppDriftAmpNode (k + 1)).wFG (oppDriftAmpNode 0).wFG + 1
        rw [oppDriftAmpNode_wFG, oppDriftAmpNode_wFG]
        match k with
        | 0 => dsimp only; omega
        | m + 1 => dsimp only; omega
      · have hnd : oppDriftAmpNode (k + 2) = .cut (k + 1) 1 oppAmpOddMeta (k / 2 + 2) (k / 2 + 2) := by
          simp [oppDriftAmpNode, h]
        rw [hnd]
        change k / 2 + 2 ≤ max (oppDriftAmpNode (k + 1)).wFG (oppDriftAmpNode 1).wFG + 1
        rw [oppDriftAmpNode_wFG, oppDriftAmpNode_wFG]
        match k with
        | 0 => dsimp only; omega
        | m + 1 => dsimp only; omega
  gateOk := by
    intro i _
    match i with
    | 0 => trivial
    | 1 => trivial
    | k + 2 =>
      by_cases h : k % 2 = 0
      · have hnd : oppDriftAmpNode (k + 2) = .cut (k + 1) 0 oppAmpEvenMeta (k / 2 + 2) (k / 2 + 2) := by
          simp [oppDriftAmpNode, h]
        rw [hnd]
        refine ⟨(fun hc => by cases hc), fun _ => ⟨by simp [oppDriftAmpGrade, h], ?_⟩⟩
        rw [oppDriftAmpNode_wFG, oppDriftAmpNode_wFG]
        match k with
        | 0 => dsimp only; omega
        | m + 1 => dsimp only; omega
      · have hnd : oppDriftAmpNode (k + 2) = .cut (k + 1) 1 oppAmpOddMeta (k / 2 + 2) (k / 2 + 2) := by
          simp [oppDriftAmpNode, h]
        rw [hnd]
        exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
  galBaseCap := fun _ => 0
  galBaseCap_le2 := by intro _ _; omega
  galBaseCapOk := by
    intro i _
    match i with
    | 0 => trivial
    | 1 => trivial
    | k + 2 =>
      unfold oppDriftAmpNode
      by_cases h : k % 2 = 0 <;> simp [h, oppAmpEvenMeta, oppAmpOddMeta]
  ladderOk := by
    intro i _
    rw [oppDriftAmpNode_rk]; omega

theorem oppDriftAmpChain_rZz_zero (d : Nat) :
    ∀ i, i < (oppDriftAmpChainDAG d).size → (oppDriftAmpChainDAG d).rZz i = 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match i with
    | 0 => exact rZz_atom (oppDriftAmpChainDAG d) hi rfl
    | 1 => exact rZz_atom (oppDriftAmpChainDAG d) hi rfl
    | k + 2 =>
      by_cases h : k % 2 = 0
      · have hnd : (oppDriftAmpChainDAG d).node (k + 2) =
            .cut (k + 1) 0 oppAmpEvenMeta (k / 2 + 2) (k / 2 + 2) := by
          simp [oppDriftAmpChainDAG, oppDriftAmpNode, h]
        rw [rZz_cut _ hi hnd]
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih 0 (by omega) (by omega)
        have hnz : isZeroGrade ((oppDriftAmpChainDAG d).grade 0) = false := by
          simp [oppDriftAmpChainDAG, oppDriftAmpGrade, isZeroGrade]
        rw [ih1, ih0, hnz]; simp
      · have hnd : (oppDriftAmpChainDAG d).node (k + 2) =
            .cut (k + 1) 1 oppAmpOddMeta (k / 2 + 2) (k / 2 + 2) := by
          simp [oppDriftAmpChainDAG, oppDriftAmpNode, h]
        rw [rZz_cut _ hi hnd]
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih 1 (by omega) (by omega)
        have hnz : isZeroGrade ((oppDriftAmpChainDAG d).grade 1) = false := by
          simp [oppDriftAmpChainDAG, oppDriftAmpGrade, isZeroGrade]
        rw [ih1, ih0, hnz]; simp

theorem oppDriftAmpChain_rCa_at (d : Nat) :
    ∀ k, k ≤ d →
      (oppDriftAmpChainDAG d).rCa (2 * k + 1) = k ∧
      (∀ j, j ≤ 2 * k + 1 → (oppDriftAmpChainDAG d).rCa j ≤ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : (oppDriftAmpChainDAG d).rCa 0 = 0 :=
      rCa_atom _ (by simp [oppDriftAmpChainDAG]) rfl
    have h1 : (oppDriftAmpChainDAG d).rCa 1 = 0 :=
      rCa_atom _ (by simp [oppDriftAmpChainDAG]) rfl
    refine ⟨h1, fun j hj => ?_⟩
    match j with
    | 0 => rw [h0]; exact Nat.le_refl 0
    | 1 => rw [h1]; exact Nat.le_refl 0
    | _ + 2 => omega
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have h0 : (oppDriftAmpChainDAG d).rCa 0 = 0 :=
      rCa_atom _ (by simp [oppDriftAmpChainDAG]) rfl
    have h1 : (oppDriftAmpChainDAG d).rCa 1 = 0 :=
      rCa_atom _ (by simp [oppDriftAmpChainDAG]) rfl
    have h2m2_lt : 2 * m + 2 < (oppDriftAmpChainDAG d).size := by
      simp [oppDriftAmpChainDAG]; omega
    have h2m3_lt : 2 * (m + 1) + 1 < (oppDriftAmpChainDAG d).size := by
      simp [oppDriftAmpChainDAG]; omega
    have hnd2 : (oppDriftAmpChainDAG d).node (2 * m + 2) =
        .cut (2 * m + 1) 0 oppAmpEvenMeta ((2 * m) / 2 + 2) ((2 * m) / 2 + 2) := by
      simp [oppDriftAmpChainDAG, oppDriftAmpNode]
    have hrca2 : (oppDriftAmpChainDAG d).rCa (2 * m + 2) = m + 1 := by
      rw [rCa_cut _ h2m2_lt hnd2, ihm.1, h0]
      simp [oppAmpEvenMeta]
    have hnd3 : (oppDriftAmpChainDAG d).node (2 * (m + 1) + 1) =
        .cut (2 * m + 2) 1 oppAmpOddMeta ((2 * m + 1) / 2 + 2) ((2 * m + 1) / 2 + 2) := by
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [heq]
      simp [oppDriftAmpChainDAG, oppDriftAmpNode]
    have hrca3 : (oppDriftAmpChainDAG d).rCa (2 * (m + 1) + 1) = m + 1 := by
      rw [rCa_cut _ h2m3_lt hnd3, hrca2, h1]
      simp [oppAmpOddMeta]
    refine ⟨hrca3, fun j hj => ?_⟩
    by_cases hj1 : j ≤ 2 * m + 1
    · exact Nat.le_trans (ihm.2 j hj1) (by omega)
    · by_cases hj2 : j = 2 * m + 2
      · rw [hj2, hrca2]; exact Nat.le_refl _
      · have hj3 : j = 2 * (m + 1) + 1 := by omega
        rw [hj3, hrca3]; exact Nat.le_refl _

def mkOppDriftAmpTrace (d : Nat) : S8S10OperationalTrace where
  n := 1
  u := 2 * d + 1
  b_silent := 0
  dag := oppDriftAmpChainDAG d
  queries := d
  H_gram := 2 * d + 2
  totalRAM := 2 * (2 * d + 3)
  maxInvGAL := 0
  maxDAlign := 0
  maxRzz := 0
  maxRca := d
  maxLadRk := d + 1
  maxWsemFG := d + 1
  c_phys := 1
  c_eval := 1
  c_dag := 1
  hSilent := Nat.zero_le _
  hDagSize := by simp [oppDriftAmpChainDAG]
  hQueries := by omega
  hGram := by simp [oppDriftAmpChainDAG]
  hInvGAL_ub := by
    intro i hi
    have hall : ∀ j, j < (oppDriftAmpChainDAG d).size → (oppDriftAmpChainDAG d).invGAL j = 0 := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro hj
        match j with
        | 0 => exact invGAL_atom _ hj rfl
        | 1 => exact invGAL_atom _ hj rfl
        | k + 2 =>
          by_cases h : k % 2 = 0
          · have hnd : (oppDriftAmpChainDAG d).node (k + 2) =
                .cut (k + 1) 0 oppAmpEvenMeta (k / 2 + 2) (k / 2 + 2) := by
              simp [oppDriftAmpChainDAG, oppDriftAmpNode, h]
            rw [invGAL_cut _ hj hnd, ihj (k + 1) (by omega) (by omega), ihj 0 (by omega) (by omega)]
            simp [oppAmpEvenMeta]
          · have hnd : (oppDriftAmpChainDAG d).node (k + 2) =
                .cut (k + 1) 1 oppAmpOddMeta (k / 2 + 2) (k / 2 + 2) := by
              simp [oppDriftAmpChainDAG, oppDriftAmpNode, h]
            rw [invGAL_cut _ hj hnd, ihj (k + 1) (by omega) (by omega), ihj 1 (by omega) (by omega)]
            simp [oppAmpOddMeta]
    rw [hall i hi]; exact Nat.le_refl 0
  hInvGAL_ach := Or.inr ⟨0, by simp [oppDriftAmpChainDAG],
    (invGAL_atom (oppDriftAmpChainDAG d) (by simp [oppDriftAmpChainDAG]) rfl).symm⟩
  hDAlign_ub := by
    intro i hi
    have hall : ∀ j, j < (oppDriftAmpChainDAG d).size → (oppDriftAmpChainDAG d).dAlign j = 0 := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro hj
        match j with
        | 0 => exact dAlign_atom _ hj rfl
        | 1 => exact dAlign_atom _ hj rfl
        | k + 2 =>
          by_cases h : k % 2 = 0
          · have hnd : (oppDriftAmpChainDAG d).node (k + 2) =
                .cut (k + 1) 0 oppAmpEvenMeta (k / 2 + 2) (k / 2 + 2) := by
              simp [oppDriftAmpChainDAG, oppDriftAmpNode, h]
            rw [dAlign_cut _ hj hnd, ihj (k + 1) (by omega) (by omega), ihj 0 (by omega) (by omega)]
            simp [oppAmpEvenMeta]
          · have hnd : (oppDriftAmpChainDAG d).node (k + 2) =
                .cut (k + 1) 1 oppAmpOddMeta (k / 2 + 2) (k / 2 + 2) := by
              simp [oppDriftAmpChainDAG, oppDriftAmpNode, h]
            rw [dAlign_cut _ hj hnd, ihj (k + 1) (by omega) (by omega), ihj 1 (by omega) (by omega)]
            simp [oppAmpOddMeta]
    rw [hall i hi]; exact Nat.le_refl 0
  hDAlign_ach := Or.inr ⟨0, by simp [oppDriftAmpChainDAG],
    (dAlign_atom (oppDriftAmpChainDAG d) (by simp [oppDriftAmpChainDAG]) rfl).symm⟩
  hRzz_ub := by intro i hi; rw [oppDriftAmpChain_rZz_zero d i hi]; exact Nat.le_refl 0
  hRzz_ach := Or.inr ⟨0, by simp [oppDriftAmpChainDAG],
    (oppDriftAmpChain_rZz_zero d 0 (by simp [oppDriftAmpChainDAG])).symm⟩
  hRca_ub := by
    intro i hi
    have hle : i ≤ 2 * d + 1 := by simp [oppDriftAmpChainDAG] at hi; omega
    exact (oppDriftAmpChain_rCa_at d d (Nat.le_refl d)).2 i hle
  hRca_ach := Or.inr ⟨2 * d + 1, by simp [oppDriftAmpChainDAG],
    (oppDriftAmpChain_rCa_at d d (Nat.le_refl d)).1.symm⟩
  hLadRk_ub := by
    intro i hi
    have hle : i < 2 * d + 2 := hi
    change (oppDriftAmpNode i).rk ≤ d + 1
    rw [oppDriftAmpNode_rk, oppDriftAmpNode_wFG]
    match i with | 0 => dsimp only; omega | 1 => dsimp only; omega | k + 2 => dsimp only; omega
  hLadRk_ach := by
    cases d with
    | zero =>
      exact Or.inr ⟨0, by simp [oppDriftAmpChainDAG], rfl⟩
    | succ d' =>
      exact Or.inr ⟨2 * (d' + 1) + 1, by simp [oppDriftAmpChainDAG], by
        change d' + 1 + 1 = (oppDriftAmpNode (2 * (d' + 1) + 1)).rk
        rw [oppDriftAmpNode_rk, oppDriftAmpNode_wFG]
        have heq : 2 * (d' + 1) + 1 = (2 * d' + 1) + 2 := by omega
        rw [heq]; dsimp only; omega⟩
  hWsem_ub := by
    intro i hi
    have hle : i < 2 * d + 2 := hi
    change (oppDriftAmpNode i).wFG ≤ d + 1
    rw [oppDriftAmpNode_wFG]
    match i with | 0 => dsimp only; omega | 1 => dsimp only; omega | k + 2 => dsimp only; omega
  hWsem_ach := by
    cases d with
    | zero =>
      exact Or.inr ⟨0, by simp [oppDriftAmpChainDAG], rfl⟩
    | succ d' =>
      exact Or.inr ⟨2 * (d' + 1) + 1, by simp [oppDriftAmpChainDAG], by
        change d' + 1 + 1 = (oppDriftAmpNode (2 * (d' + 1) + 1)).wFG
        rw [oppDriftAmpNode_wFG]
        have heq : 2 * (d' + 1) + 1 = (2 * d' + 1) + 2 := by omega
        rw [heq]; dsimp only; omega⟩
  hRAM := by
    simp only [oppDriftAmpChainDAG, Nat.one_mul, Nat.add_zero]
    have h1 : 2 ≤ (2 * d + 2 + d) * (d + 1 + 1) := by
      have ha : 1 ≤ 2 * d + 2 + d := by omega
      have hb : 2 ≤ d + 1 + 1 := by omega
      calc 2 = 1 * 2 := rfl
        _ ≤ (2 * d + 2 + d) * (d + 1 + 1) := Nat.mul_le_mul ha hb
    have h2 : 2 * (2 * d + 3) ≤ (2 * d + 2 + d) * (d + 1 + 1) * (2 * d + 2 + 1) := by
      have heq : 2 * d + 2 + 1 = 2 * d + 3 := by omega
      rw [heq]
      exact Nat.mul_le_mul_right (2 * d + 3) h1
    omega

/-- Second half of `R_zz` vs `R_ca` separation: non-amplifying `(0,0)+(0,0)` chain
    having **`R_ca = 0` everywhere** while **`R_zz = d → ∞`** and `W_sem^FG = 1`! -/
def nonAmpZeroNode : Nat → S8S10DAGNode
  | 0     => .atom gradeZero 0 0 1 1
  | i + 1 => .cut i 0 oppAmpOddMeta 1 1

def nonAmpZeroChainDAG (d : Nat) : UnifiedS8S10DAG where
  size := d + 1
  baseW := 1
  hBaseW := Nat.le_refl 1
  kLad := 1
  mDef := 1
  hMDef := Nat.le_refl 1
  node := nonAmpZeroNode
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    cases i with | zero => trivial | succ k => simp [nonAmpZeroNode]
  gradeOk := by
    intro i _
    cases i with | zero => rfl | succ k => simp [nonAmpZeroNode, gradeAdd_zero_left]
  wFGPos := by
    intro i _
    cases i <;> simp [nonAmpZeroNode, S8S10DAGNode.wFG]
  widthOk := by
    intro i _
    cases i with
    | zero => simp [nonAmpZeroNode]
    | succ k => simp [nonAmpZeroNode, oppAmpOddMeta]
  gateOk := by
    intro i _
    cases i with
    | zero => trivial
    | succ k => simp [nonAmpZeroNode, oppAmpOddMeta]
  galBaseCap := fun _ => 0
  galBaseCap_le2 := by intro _ _; omega
  galBaseCapOk := by
    intro i _
    cases i with | zero => trivial | succ k => simp [nonAmpZeroNode, oppAmpOddMeta]
  ladderOk := by
    intro i _
    cases i <;> simp [nonAmpZeroNode, S8S10DAGNode.wFG, S8S10DAGNode.rk]

theorem nonAmpZeroChain_metrics (d : Nat) :
    ∀ i, i ≤ d →
      (nonAmpZeroChainDAG d).invGAL i = 0 ∧
      (nonAmpZeroChainDAG d).dAlign i = 0 ∧
      (nonAmpZeroChainDAG d).rCa i = 0 ∧
      (nonAmpZeroChainDAG d).rZz i = i := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : 0 < (nonAmpZeroChainDAG d).size := by simp [nonAmpZeroChainDAG]
    exact ⟨invGAL_atom _ h0 rfl, dAlign_atom _ h0 rfl, rCa_atom _ h0 rfl, rZz_atom _ h0 rfl⟩
  | succ k ih =>
    intro hk
    have hi : k + 1 < (nonAmpZeroChainDAG d).size := by simp [nonAmpZeroChainDAG]; omega
    have h0 : 0 < (nonAmpZeroChainDAG d).size := by simp [nonAmpZeroChainDAG]
    have ihk := ih (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invGAL_cut _ hi rfl, ihk.1, invGAL_atom _ h0 rfl]; simp [oppAmpOddMeta]
    · rw [dAlign_cut _ hi rfl, ihk.2.1, dAlign_atom _ h0 rfl]; simp [oppAmpOddMeta]
    · rw [rCa_cut _ hi rfl, ihk.2.2.1, rCa_atom _ h0 rfl]; simp [oppAmpOddMeta]
    · rw [rZz_cut _ hi rfl, ihk.2.2.2, rZz_atom _ h0 rfl]
      simp [nonAmpZeroChainDAG, isZeroGrade_zero]

def mkNonAmpZeroTrace (d : Nat) : S8S10OperationalTrace where
  n := 1
  u := d
  b_silent := 0
  dag := nonAmpZeroChainDAG d
  queries := d
  H_gram := 1
  totalRAM := 2 * (d + 2)
  maxInvGAL := 0
  maxDAlign := 0
  maxRzz := d
  maxRca := 0
  maxLadRk := 1
  maxWsemFG := 1
  c_phys := 1
  c_eval := 1
  c_dag := 1
  hSilent := Nat.zero_le _
  hDagSize := by simp [nonAmpZeroChainDAG]
  hQueries := Nat.le_refl d
  hGram := by simp [nonAmpZeroChainDAG]
  hInvGAL_ub := by
    intro i hi
    have hle : i ≤ d := by simp [nonAmpZeroChainDAG] at hi; omega
    rw [(nonAmpZeroChain_metrics d i hle).1]; exact Nat.le_refl 0
  hInvGAL_ach := Or.inr ⟨0, by simp [nonAmpZeroChainDAG],
    (nonAmpZeroChain_metrics d 0 (Nat.zero_le d)).1.symm⟩
  hDAlign_ub := by
    intro i hi
    have hle : i ≤ d := by simp [nonAmpZeroChainDAG] at hi; omega
    rw [(nonAmpZeroChain_metrics d i hle).2.1]; exact Nat.le_refl 0
  hDAlign_ach := Or.inr ⟨0, by simp [nonAmpZeroChainDAG],
    (nonAmpZeroChain_metrics d 0 (Nat.zero_le d)).2.1.symm⟩
  hRzz_ub := by
    intro i hi
    have hle : i ≤ d := by simp [nonAmpZeroChainDAG] at hi; omega
    rw [(nonAmpZeroChain_metrics d i hle).2.2.2]; omega
  hRzz_ach := Or.inr ⟨d, by simp [nonAmpZeroChainDAG],
    (nonAmpZeroChain_metrics d d (Nat.le_refl d)).2.2.2.symm⟩
  hRca_ub := by
    intro i hi
    have hle : i ≤ d := by simp [nonAmpZeroChainDAG] at hi; omega
    rw [(nonAmpZeroChain_metrics d i hle).2.2.1]; exact Nat.le_refl 0
  hRca_ach := Or.inr ⟨0, by simp [nonAmpZeroChainDAG],
    (nonAmpZeroChain_metrics d 0 (Nat.zero_le d)).2.2.1.symm⟩
  hLadRk_ub := by
    intro i _
    cases i <;> simp [nonAmpZeroChainDAG, UnifiedS8S10DAG.ladRankAt, nonAmpZeroNode, S8S10DAGNode.rk]
  hLadRk_ach := Or.inr ⟨0, by simp [nonAmpZeroChainDAG], rfl⟩
  hWsem_ub := by
    intro i _
    cases i <;> simp [nonAmpZeroChainDAG, UnifiedS8S10DAG.wsemFGAt, nonAmpZeroNode, S8S10DAGNode.wFG]
  hWsem_ach := Or.inr ⟨0, by simp [nonAmpZeroChainDAG], rfl⟩
  hRAM := by
    simp only [nonAmpZeroChainDAG]
    omega


/-! ### 4.3b Witness Family C2: Stratified Closed-UTLC Frontier DAG (`stratifiedUTLCDAG`)
    Matches the exact empirical closed-UTLC frontier (`R_zz = 0 ∧ R_ca = 1`, `inv_GAL = 0`,
    `d_align = 1`, linear `W_sem^FG = 2*(d + 1)`), witnessing non-vacuity of `Girard_Rzz0_Rca1`! -/

def stratOuterMeta : CutMeta :=
  { isAmp := true, galInv := false, galBaseStep := true, alignStrip := true, girardRes := true }

def stratNode (d i : Nat) : S8S10DAGNode :=
  if i = 0 then .atom (1, 1) 0 0 1 1
  else if i ≤ d then .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1)
  else if i = d + 1 then .dualNode d (d + 1) (d + 1)
  else .cut d (d + 1) stratOuterMeta (2 * (d + 1)) (2 * (d + 1))

def stratGrade (d i : Nat) : ExpGrade :=
  if i = 0 then (1, 1)
  else if i ≤ d then ((2 ^ i : Nat), (2 ^ i : Nat))
  else if i = d + 1 then (-((2 ^ d : Nat) : Int), -((2 ^ d : Nat) : Int))
  else gradeZero

theorem stratNode_d1 (d : Nat) : stratNode d (d + 1) = .dualNode d (d + 1) (d + 1) := by
  unfold stratNode
  simp [show ¬ d + 1 ≤ d by omega]

theorem stratNode_d2 (d : Nat) :
    stratNode d (d + 2) = .cut d (d + 1) stratOuterMeta (2 * (d + 1)) (2 * (d + 1)) := by
  unfold stratNode
  simp [show ¬ d + 2 ≤ d by omega]

theorem stratGrade_d2 (d : Nat) : stratGrade d (d + 2) = gradeZero := by
  unfold stratGrade
  simp [show ¬ d + 2 ≤ d by omega]

theorem stratNode_wFG_le (d i : Nat) (hi : i ≤ d) : (stratNode d i).wFG = i + 1 := by
  unfold stratNode
  by_cases h0 : i = 0
  · subst h0; rfl
  · simp [h0, hi, S8S10DAGNode.wFG]

theorem stratNode_rk_eq_wFG (d i : Nat) : (stratNode d i).rk = (stratNode d i).wFG := by
  by_cases h0 : i = 0
  · subst h0; rfl
  · by_cases hle : i ≤ d
    · unfold stratNode; simp [h0, hle, S8S10DAGNode.rk, S8S10DAGNode.wFG]
    · by_cases heq : i = d + 1
      · subst heq; rw [stratNode_d1]; rfl
      · unfold stratNode; simp [h0, hle, heq, S8S10DAGNode.rk, S8S10DAGNode.wFG]

theorem stratGrade_nz_le (d i : Nat) (hi : i ≤ d + 1) : isZeroGrade (stratGrade d i) = false := by
  cases hz : isZeroGrade (stratGrade d i) with
  | false => rfl
  | true =>
    exfalso
    have h0 := (isZeroGrade_iff _).mp hz
    unfold stratGrade at h0
    by_cases hi0 : i = 0
    · simp [hi0, gradeZero] at h0
    · by_cases hle : i ≤ d
      · simp only [hi0, hle, ↓reduceIte, gradeZero, Prod.mk.injEq] at h0
        have := pow2_pos i; omega
      · have heq : i = d + 1 := by omega
        subst heq
        simp only [show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceIte,
                   gradeZero, Prod.mk.injEq] at h0
        have := pow2_pos d; omega

def stratifiedUTLCDAG (d : Nat) : UnifiedS8S10DAG where
  size := d + 3
  baseW := 1
  hBaseW := Nat.le_refl 1
  kLad := 1
  mDef := 1
  hMDef := Nat.le_refl 1
  node := stratNode d
  grade := stratGrade d
  topOrd := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [stratNode]
    · by_cases hle : i ≤ d
      · have hnd : stratNode d i = .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1) := by
          unfold stratNode; simp [h0, hle]
        rw [hnd]; omega
      · by_cases heq : i = d + 1
        · subst heq; rw [stratNode_d1]; omega
        · have hi2 : i = d + 2 := by omega
          subst hi2; rw [stratNode_d2]; omega
  gradeOk := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases hle : i ≤ d
      · have hnd : stratNode d i = .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1) := by
          unfold stratNode; simp [h0, hle]
        rw [hnd]
        simp only [stratGrade, h0, hle, ↓reduceIte]
        by_cases hp0 : i - 1 = 0
        · have hi1 : i = 1 := by omega
          subst hi1; simp [gradeAdd]
        · have hple : i - 1 ≤ d := by omega
          simp only [hp0, hple, ↓reduceIte, gradeAdd, Prod.mk.injEq]
          have hpow : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
            have heq : i = (i - 1) + 1 := by omega
            conv => lhs; rw [heq]
            rw [Nat.pow_succ, Nat.mul_two]
          omega
      · by_cases heq : i = d + 1
        · subst heq
          rw [stratNode_d1]
          simp only [stratGrade, show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceIte]
          by_cases hd0 : d = 0
          · subst hd0; simp [gradeNeg]
          · simp [hd0, gradeNeg]
        · have hi2 : i = d + 2 := by omega
          subst hi2
          rw [stratNode_d2, stratGrade_d2]
          simp only [stratGrade, show d + 1 ≠ 0 by omega, show ¬ d + 1 ≤ d by omega, ↓reduceIte]
          by_cases hd0 : d = 0
          · subst hd0; simp [gradeAdd, gradeZero]
          · simp only [hd0, Nat.le_refl, ↓reduceIte, gradeAdd, gradeZero, Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
  wFGPos := by
    intro i hi
    by_cases hle : i ≤ d
    · rw [stratNode_wFG_le d i hle]; omega
    · by_cases heq : i = d + 1
      · subst heq; rw [stratNode_d1]; simp [S8S10DAGNode.wFG]
      · have hi2 : i = d + 2 := by omega
        subst hi2; rw [stratNode_d2]; simp [S8S10DAGNode.wFG]; omega
  widthOk := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [stratNode]
    · by_cases hle : i ≤ d
      · have hnd : stratNode d i = .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1) := by
          unfold stratNode; simp [h0, hle]
        rw [hnd]
        change i + 1 ≤ max (stratNode d (i - 1)).wFG (stratNode d (i - 1)).wFG + 1
        rw [stratNode_wFG_le d (i - 1) (by omega), Nat.max_self]; omega
      · by_cases heq : i = d + 1
        · subst heq
          rw [stratNode_d1]
          change d + 1 ≤ (stratNode d d).wFG
          rw [stratNode_wFG_le d d (Nat.le_refl d)]
          exact Nat.le_refl _
        · have hi2 : i = d + 2 := by omega
          subst hi2
          rw [stratNode_d2]
          change 2 * (d + 1) ≤ (stratNode d d).wFG * (stratNode d (d + 1)).wFG +
            (stratNode d d).wFG + (stratNode d (d + 1)).wFG
          rw [stratNode_wFG_le d d (Nat.le_refl d), stratNode_d1]
          simp only [S8S10DAGNode.wFG]; omega
  gateOk := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [stratNode]
    · by_cases hle : i ≤ d
      · have hnd : stratNode d i = .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1) := by
          unfold stratNode; simp [h0, hle]
        rw [hnd]
        exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
      · by_cases heq : i = d + 1
        · subst heq; rw [stratNode_d1]; trivial
        · have hi2 : i = d + 2 := by omega
          subst hi2
          rw [stratNode_d2]
          have hgr0 : stratGrade d (d + 2) = gradeZero := stratGrade_d2 d
          refine ⟨fun _ => ⟨Or.inr rfl, rfl, hgr0, rfl⟩, fun _ => ⟨hgr0, ?_⟩⟩
          rw [stratNode_wFG_le d d (Nat.le_refl d), stratNode_d1]
          simp only [S8S10DAGNode.wFG]; omega
  galBaseCap := fun i => if i ≤ d + 1 then 0 else 1
  galBaseCap_le2 := by intro i _; by_cases h : i ≤ d + 1 <;> simp [h]
  galBaseCapOk := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [stratNode]
    · by_cases hle : i ≤ d
      · have hnd : stratNode d i = .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1) := by
          unfold stratNode; simp [h0, hle]
        rw [hnd]; simp [oppAmpOddMeta, show i - 1 ≤ d + 1 by omega, show i ≤ d + 1 by omega]
      · by_cases heq : i = d + 1
        · subst heq
          rw [stratNode_d1]; simp [show d ≤ d + 1 by omega]
        · have hi2 : i = d + 2 := by omega
          subst hi2
          rw [stratNode_d2]; simp [stratOuterMeta, show d ≤ d + 1 by omega, show ¬ d + 2 ≤ d + 1 by omega]
  ladderOk := by
    intro i _
    rw [stratNode_rk_eq_wFG]; omega

theorem stratifiedUTLC_metrics (d : Nat) :
    (∀ i, i ≤ d + 1 →
      (stratifiedUTLCDAG d).invGAL i = 0 ∧
      (stratifiedUTLCDAG d).dAlign i = 0 ∧
      (stratifiedUTLCDAG d).rZz i = 0 ∧
      (stratifiedUTLCDAG d).rCa i = 0) ∧
    ((stratifiedUTLCDAG d).invGAL (d + 2) = 0 ∧
     (stratifiedUTLCDAG d).dAlign (d + 2) = 1 ∧
     (stratifiedUTLCDAG d).rZz (d + 2) = 0 ∧
     (stratifiedUTLCDAG d).rCa (d + 2) = 1) := by
  have hbase : ∀ i, i ≤ d + 1 →
      (stratifiedUTLCDAG d).invGAL i = 0 ∧
      (stratifiedUTLCDAG d).dAlign i = 0 ∧
      (stratifiedUTLCDAG d).rZz i = 0 ∧
      (stratifiedUTLCDAG d).rCa i = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hle
      have hi : i < (stratifiedUTLCDAG d).size := by simp [stratifiedUTLCDAG]; omega
      by_cases h0 : i = 0
      · subst h0
        have hnd : (stratifiedUTLCDAG d).node 0 = .atom (1, 1) 0 0 1 1 := rfl
        exact ⟨invGAL_atom _ hi hnd, dAlign_atom _ hi hnd, rZz_atom _ hi hnd, rCa_atom _ hi hnd⟩
      · by_cases hd : i ≤ d
        · have hnd : (stratifiedUTLCDAG d).node i =
              .cut (i - 1) (i - 1) oppAmpOddMeta (i + 1) (i + 1) := by
            change stratNode d i = _; unfold stratNode; simp [h0, hd]
          have ihp := ih (i - 1) (by omega) (by omega)
          have hnz := stratGrade_nz_le d (i - 1) (by omega)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [invGAL_cut _ hi hnd, ihp.1]; simp [oppAmpOddMeta]
          · rw [dAlign_cut _ hi hnd, ihp.2.1]; simp [oppAmpOddMeta]
          · rw [rZz_cut _ hi hnd, ihp.2.2.1]
            change max 0 0 + (if isZeroGrade (stratGrade d (i - 1)) && isZeroGrade (stratGrade d (i - 1)) then 1 else 0) = 0
            simp [hnz]
          · rw [rCa_cut _ hi hnd, ihp.2.2.2]; simp [oppAmpOddMeta]
        · have heq : i = d + 1 := by omega
          subst heq
          have hnd : (stratifiedUTLCDAG d).node (d + 1) = .dualNode d (d + 1) (d + 1) := stratNode_d1 d
          have ihd := ih d (by omega) (by omega)
          exact ⟨by rw [invGAL_dualNode _ hi hnd, ihd.1],
                 by rw [dAlign_dualNode _ hi hnd, ihd.2.1],
                 by rw [rZz_dualNode _ hi hnd, ihd.2.2.1],
                 by rw [rCa_dualNode _ hi hnd, ihd.2.2.2]⟩
  refine ⟨hbase, ?_⟩
  have hi2 : d + 2 < (stratifiedUTLCDAG d).size := by simp [stratifiedUTLCDAG]
  have hnd2 : (stratifiedUTLCDAG d).node (d + 2) =
      .cut d (d + 1) stratOuterMeta (2 * (d + 1)) (2 * (d + 1)) := stratNode_d2 d
  have hd0 := hbase d (by omega)
  have hd1 := hbase (d + 1) (Nat.le_refl _)
  have hnz_d := stratGrade_nz_le d d (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [invGAL_cut _ hi2 hnd2, hd0.1, hd1.1]; simp [stratOuterMeta]
  · rw [dAlign_cut _ hi2 hnd2, hd0.2.1, hd1.2.1]; simp [stratOuterMeta]
  · rw [rZz_cut _ hi2 hnd2, hd0.2.2.1, hd1.2.2.1]
    change max 0 0 + (if isZeroGrade (stratGrade d d) && isZeroGrade (stratGrade d (d + 1)) then 1 else 0) = 0
    simp [hnz_d]
  · rw [rCa_cut _ hi2 hnd2, hd0.2.2.2, hd1.2.2.2]; simp [stratOuterMeta]

def mkStratifiedUTLCTrace (d : Nat) : S8S10OperationalTrace where
  n := 1
  u := d + 2
  b_silent := 0
  dag := stratifiedUTLCDAG d
  queries := d + 2
  H_gram := d + 3
  totalRAM := 2 * (d + 4)
  maxInvGAL := 0
  maxDAlign := 1
  maxRzz := 0
  maxRca := 1
  maxLadRk := 2 * (d + 1)
  maxWsemFG := 2 * (d + 1)
  c_phys := 1
  c_eval := 1
  c_dag := 1
  hSilent := Nat.zero_le _
  hDagSize := by simp [stratifiedUTLCDAG]
  hQueries := Nat.le_refl _
  hGram := by simp [stratifiedUTLCDAG]
  hInvGAL_ub := by
    intro i hi
    have hle : i ≤ d + 2 := by simp [stratifiedUTLCDAG] at hi; omega
    by_cases h1 : i ≤ d + 1
    · rw [(stratifiedUTLC_metrics d).1 i h1 |>.1]; exact Nat.le_refl 0
    · have h2 : i = d + 2 := by omega
      subst h2; rw [(stratifiedUTLC_metrics d).2.1]; exact Nat.le_refl 0
  hInvGAL_ach := Or.inr ⟨d + 2, by simp [stratifiedUTLCDAG], (stratifiedUTLC_metrics d).2.1.symm⟩
  hDAlign_ub := by
    intro i hi
    have hle : i ≤ d + 2 := by simp [stratifiedUTLCDAG] at hi; omega
    by_cases h1 : i ≤ d + 1
    · rw [(stratifiedUTLC_metrics d).1 i h1 |>.2.1]; omega
    · have h2 : i = d + 2 := by omega
      subst h2; rw [(stratifiedUTLC_metrics d).2.2.1]; exact Nat.le_refl 1
  hDAlign_ach := Or.inr ⟨d + 2, by simp [stratifiedUTLCDAG], (stratifiedUTLC_metrics d).2.2.1.symm⟩
  hRzz_ub := by
    intro i hi
    have hle : i ≤ d + 2 := by simp [stratifiedUTLCDAG] at hi; omega
    by_cases h1 : i ≤ d + 1
    · rw [(stratifiedUTLC_metrics d).1 i h1 |>.2.2.1]; exact Nat.le_refl 0
    · have h2 : i = d + 2 := by omega
      subst h2; rw [(stratifiedUTLC_metrics d).2.2.2.1]; exact Nat.le_refl 0
  hRzz_ach := Or.inr ⟨d + 2, by simp [stratifiedUTLCDAG], (stratifiedUTLC_metrics d).2.2.2.1.symm⟩
  hRca_ub := by
    intro i hi
    have hle : i ≤ d + 2 := by simp [stratifiedUTLCDAG] at hi; omega
    by_cases h1 : i ≤ d + 1
    · rw [(stratifiedUTLC_metrics d).1 i h1 |>.2.2.2]; omega
    · have h2 : i = d + 2 := by omega
      subst h2; rw [(stratifiedUTLC_metrics d).2.2.2.2]; exact Nat.le_refl 1
  hRca_ach := Or.inr ⟨d + 2, by simp [stratifiedUTLCDAG], (stratifiedUTLC_metrics d).2.2.2.2.symm⟩
  hLadRk_ub := by
    intro i hi
    have hle : i ≤ d + 2 := by simp [stratifiedUTLCDAG] at hi; omega
    change (stratNode d i).rk ≤ 2 * (d + 1)
    rw [stratNode_rk_eq_wFG]
    by_cases h1 : i ≤ d
    · rw [stratNode_wFG_le d i h1]; omega
    · by_cases h2 : i = d + 1
      · subst h2; rw [stratNode_d1]; simp [S8S10DAGNode.wFG]; omega
      · have h3 : i = d + 2 := by omega
        subst h3; rw [stratNode_d2]; simp [S8S10DAGNode.wFG]
  hLadRk_ach := Or.inr ⟨d + 2, by simp [stratifiedUTLCDAG], by
    change 2 * (d + 1) = (stratNode d (d + 2)).rk
    rw [stratNode_rk_eq_wFG, stratNode_d2]; rfl⟩
  hWsem_ub := by
    intro i hi
    have hle : i ≤ d + 2 := by simp [stratifiedUTLCDAG] at hi; omega
    change (stratNode d i).wFG ≤ 2 * (d + 1)
    by_cases h1 : i ≤ d
    · rw [stratNode_wFG_le d i h1]; omega
    · by_cases h2 : i = d + 1
      · subst h2; rw [stratNode_d1]; simp [S8S10DAGNode.wFG]; omega
      · have h3 : i = d + 2 := by omega
        subst h3; rw [stratNode_d2]; simp [S8S10DAGNode.wFG]
  hWsem_ach := Or.inr ⟨d + 2, by simp [stratifiedUTLCDAG], by
    change 2 * (d + 1) = (stratNode d (d + 2)).wFG
    rw [stratNode_d2]; rfl⟩
  hRAM := by
    simp only [stratifiedUTLCDAG, Nat.one_mul, Nat.add_zero]
    have h1 : 2 ≤ (d + 3 + (d + 2)) * (2 * (d + 1) + 1) := by
      have ha : 1 ≤ d + 3 + (d + 2) := by omega
      have hb : 2 ≤ 2 * (d + 1) + 1 := by omega
      calc 2 = 1 * 2 := rfl
        _ ≤ (d + 3 + (d + 2)) * (2 * (d + 1) + 1) := Nat.mul_le_mul ha hb
    have h2 : 2 * (d + 4) ≤ (d + 3 + (d + 2)) * (2 * (d + 1) + 1) * (d + 3 + 1) := by
      have heq : d + 3 + 1 = d + 4 := by omega
      rw [heq]
      exact Nat.mul_le_mul_right (d + 4) h1
    omega

def U_stratifiedUTLC : S8S10TraceUniverse where
  Mem := fun tr => ∃ d : Nat, tr = mkStratifiedUTLCTrace d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  B_max := 1
  K_lad := 1
  M_def := 1
  hConst := by
    intro tr ⟨d, hd⟩; subst hd
    exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

/-- Concrete non-vacuity of the empirical closed-UTLC frontier `R_zz = 0 ∧ R_ca ≤ 1`
    (with actual `R_ca = 1` achieved on every trace!) + quartic `DetPolyRAM` closure! -/
theorem stratified_utlc_frontier_witness :
    Girard_Rzz0_Rca1 U_stratifiedUTLC ∧
    (∀ tr, U_stratifiedUTLC.Mem tr → tr.maxRca = 1 ∧ tr.maxInvGAL = 0 ∧ tr.maxDAlign = 1) ∧
    (∃ C : Nat, ∀ tr, U_stratifiedUTLC.Mem tr → tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ 4) := by
  have h1 : Girard_Rzz0_Rca1 U_stratifiedUTLC := by
    intro tr ⟨d, hd⟩; subst hd; exact ⟨rfl, Nat.le_refl 1⟩
  refine ⟨h1, ?_, ((girard_rzz0_rca1_quartic_and_rca0_cubic U_stratifiedUTLC).2 h1).2⟩
  intro tr ⟨d, hd⟩; subst hd; exact ⟨rfl, rfl, rfl⟩


/-! ### 4.4 Witness Family D: Unstratified BFLW Self-Conjugation DAG (`bflwSelfConjDAG`)
    Realizes the 9th consistent truth-table row `(F, F, F, F)`:
    - Every step `i + 1` self-conjugates `cut i i` with `W_sem^FG(i) = 2^i`, `ladRank(i) = 2^i`,
    - Violates `PolyBound(W_sem^FG)`, `PolyBound(ladRank)`, `QuasiPolyBound(W_sem^FG)`,
      `QuasiPolyBound(ladRank)`, `FullUTLC_DetPolyRAM`, AND `FullUTLC_DetQuasiPolyRAM`! -/

def bflwNode : Nat → S8S10DAGNode
  | 0     => .atom gradeZero 0 0 1 1
  | i + 1 => .cut i i linAmpMeta (2 ^ (i + 1)) (2 ^ (i + 1))

theorem bflwNode_wFG (i : Nat) : (bflwNode i).wFG = 2 ^ i := by
  cases i <;> simp [bflwNode, S8S10DAGNode.wFG]

theorem bflwNode_rk (i : Nat) : (bflwNode i).rk = 2 ^ i := by
  cases i <;> simp [bflwNode, S8S10DAGNode.rk]

def bflwSelfConjDAG (d : Nat) : UnifiedS8S10DAG where
  size := d + 1
  baseW := 1
  hBaseW := Nat.le_refl 1
  kLad := 1
  mDef := 1
  hMDef := Nat.le_refl 1
  node := bflwNode
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    cases i with | zero => trivial | succ k => simp [bflwNode]
  gradeOk := by
    intro i _
    cases i with | zero => rfl | succ k => simp [bflwNode, gradeAdd_zero_left]
  wFGPos := by
    intro i _
    rw [bflwNode_wFG]; exact pow2_pos i
  widthOk := by
    intro i _
    cases i with
    | zero => simp [bflwNode]
    | succ k =>
      change 2 ^ (k + 1) ≤ (bflwNode k).wFG * (bflwNode k).wFG + (bflwNode k).wFG + (bflwNode k).wFG
      rw [bflwNode_wFG, Nat.pow_succ]; omega
  gateOk := by
    intro i _
    cases i with
    | zero => trivial
    | succ k =>
      change
        (linAmpMeta.isAmp = true →
          (linAmpMeta.galInv = true ∨ linAmpMeta.galBaseStep = true) ∧
          linAmpMeta.alignStrip = true ∧
          gradeZero = gradeZero ∧
          linAmpMeta.girardRes = true) ∧
        (linAmpMeta.girardRes = true →
          gradeZero = gradeZero ∧
          max (bflwNode k).wFG (bflwNode k).wFG < 2 ^ (k + 1))
      refine ⟨fun _ => ⟨Or.inl rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, ?_⟩⟩
      rw [bflwNode_wFG, Nat.max_self, Nat.pow_succ]
      have := pow2_pos k; omega
  galBaseCap := fun _ => 0
  galBaseCap_le2 := by intro _ _; omega
  galBaseCapOk := by
    intro i _
    cases i with | zero => trivial | succ k => simp [bflwNode, linAmpMeta]
  ladderOk := by
    intro i _
    rw [bflwNode_rk, bflwNode_wFG]; omega

theorem bflwSelfConj_metrics (d : Nat) :
    ∀ i, i ≤ d →
      (bflwSelfConjDAG d).invGAL i = i ∧
      (bflwSelfConjDAG d).dAlign i = i ∧
      (bflwSelfConjDAG d).rCa i = i ∧
      (bflwSelfConjDAG d).rZz i = i := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : 0 < (bflwSelfConjDAG d).size := by simp [bflwSelfConjDAG]
    exact ⟨invGAL_atom _ h0 rfl, dAlign_atom _ h0 rfl, rCa_atom _ h0 rfl, rZz_atom _ h0 rfl⟩
  | succ k ih =>
    intro hk
    have hi : k + 1 < (bflwSelfConjDAG d).size := by simp [bflwSelfConjDAG]; omega
    have ihk := ih (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invGAL_cut _ hi rfl, ihk.1, Nat.max_self]; simp [linAmpMeta]
    · rw [dAlign_cut _ hi rfl, ihk.2.1, Nat.max_self]; simp [linAmpMeta]
    · rw [rCa_cut _ hi rfl, ihk.2.2.1, Nat.max_self]; simp [linAmpMeta]
    · rw [rZz_cut _ hi rfl, ihk.2.2.2, Nat.max_self]
      simp [bflwSelfConjDAG, isZeroGrade_zero]

def mkBflwTrace (d : Nat) : S8S10OperationalTrace where
  n := 1
  u := d
  b_silent := 0
  dag := bflwSelfConjDAG d
  queries := d
  H_gram := 1
  totalRAM := 2 ^ d
  maxInvGAL := d
  maxDAlign := d
  maxRzz := d
  maxRca := d
  maxLadRk := 2 ^ d
  maxWsemFG := 2 ^ d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  hSilent := Nat.zero_le _
  hDagSize := by simp [bflwSelfConjDAG]
  hQueries := Nat.le_refl d
  hGram := by simp [bflwSelfConjDAG]
  hInvGAL_ub := by
    intro i hi
    have hle : i ≤ d := by simp [bflwSelfConjDAG] at hi; omega
    rw [(bflwSelfConj_metrics d i hle).1]; omega
  hInvGAL_ach := Or.inr ⟨d, by simp [bflwSelfConjDAG],
    (bflwSelfConj_metrics d d (Nat.le_refl d)).1.symm⟩
  hDAlign_ub := by
    intro i hi
    have hle : i ≤ d := by simp [bflwSelfConjDAG] at hi; omega
    rw [(bflwSelfConj_metrics d i hle).2.1]; omega
  hDAlign_ach := Or.inr ⟨d, by simp [bflwSelfConjDAG],
    (bflwSelfConj_metrics d d (Nat.le_refl d)).2.1.symm⟩
  hRzz_ub := by
    intro i hi
    have hle : i ≤ d := by simp [bflwSelfConjDAG] at hi; omega
    rw [(bflwSelfConj_metrics d i hle).2.2.2]; omega
  hRzz_ach := Or.inr ⟨d, by simp [bflwSelfConjDAG],
    (bflwSelfConj_metrics d d (Nat.le_refl d)).2.2.2.symm⟩
  hRca_ub := by
    intro i hi
    have hle : i ≤ d := by simp [bflwSelfConjDAG] at hi; omega
    rw [(bflwSelfConj_metrics d i hle).2.2.1]; omega
  hRca_ach := Or.inr ⟨d, by simp [bflwSelfConjDAG],
    (bflwSelfConj_metrics d d (Nat.le_refl d)).2.2.1.symm⟩
  hLadRk_ub := by
    intro i hi
    have hle : i ≤ d := by simp [bflwSelfConjDAG] at hi; omega
    change (bflwNode i).rk ≤ 2 ^ d
    rw [bflwNode_rk]; exact pow2_mono hle
  hLadRk_ach := Or.inr ⟨d, by simp [bflwSelfConjDAG], by
    change 2 ^ d = (bflwNode d).rk; rw [bflwNode_rk]⟩
  hWsem_ub := by
    intro i hi
    have hle : i ≤ d := by simp [bflwSelfConjDAG] at hi; omega
    change (bflwNode i).wFG ≤ 2 ^ d
    rw [bflwNode_wFG]; exact pow2_mono hle
  hWsem_ach := Or.inr ⟨d, by simp [bflwSelfConjDAG], by
    change 2 ^ d = (bflwNode d).wFG; rw [bflwNode_wFG]⟩
  hRAM := by
    simp only [bflwSelfConjDAG, Nat.one_mul, Nat.add_zero]
    have h1 : 1 ≤ d + 1 + d := by omega
    have h2 : 2 ^ d ≤ (d + 1 + d) * (2 ^ d + 1) := by
      have := Nat.le_mul_of_pos_left (2 ^ d + 1) h1
      omega
    have h3 : (d + 1 + d) * (2 ^ d + 1) ≤ (d + 1 + d) * (2 ^ d + 1) * 2 := by omega
    omega

def U_bflw : S8S10TraceUniverse where
  Mem := fun tr => ∃ d : Nat, tr = mkBflwTrace d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  B_max := 1
  K_lad := 1
  M_def := 1
  hConst := by
    intro tr ⟨d, hd⟩; subst hd
    exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩


/-! ============================================================================
    PART 5: Headline Unification Theorems — Weakest Sufficient Invariant,
            Pairwise Independence, Triple-Obstruction Necessity, & Complete
            16-Row Truth-Table Classification on Operational S8S10 Nets
    ============================================================================ -/

/-- **HEADLINE 5 (`weakest_sufficient_invariant_theorem` `[机证]`):**
    **`PolyBound(W_sem^FG)` (equivalently `PolyBound(ladRank)`) IS THE SINGLE STRICTLY
    WEAKEST SUFFICIENT INVARIANT FOR UNCONDITIONAL FULL-UTLC `DetPolyRAM(n + u)`:**
      1. **Dominated by ALL THREE structural depth invariants:**
         `(GAL92_Bounded U ∨ FIFO_DAlign_Bounded U ∨ Girard_Rca_Bounded U) → PolyBound_WsemFG U`;
      2. **Exact polynomial equivalence with Division I's ladder cocycle:**
         `PolyBound_WsemFG U ↔ PolyBound_LadRank U`;
      3. **Alone unconditionally suffices for Full-UTLC `DetPolyRAM(n + u)`:**
         `PolyBound_WsemFG U → FullUTLC_DetPolyRAM U`;
      4. **STRICTLY WEAKER (No Reverse Implication, even at `O(log log u)`!):**
         There exists a concrete operational S8S10 trace universe `U_sep` (`U_linAmpSpine`,
         built from linearly-chained super-additive `UnifiedS8S10DAG`s) such that:
           - `PolyBound_WsemFG U_sep` (linear `W_sem^FG = O(u)`!) AND
           - `PolyBound_LadRank U_sep` (linear `ladRank = O(u)`!) AND
           - `FullUTLC_DetPolyRAM U_sep`,
         YET ALL THREE structural depth invariants FAIL simultaneously — not only `O(1)`
         (`¬ GAL92_Bounded ∧ ¬ FIFO_DAlign_Bounded ∧ ¬ Girard_Rca_Bounded`),
         AND `¬ Girard_Rzz_Bounded`,
         but EVEN their `O(log log u)` relaxations FAIL
         (`¬ GAL92_LogLog ∧ ¬ FIFO_DAlign_LogLog ∧ ¬ Girard_Rca_LogLog`)! -/
theorem weakest_sufficient_invariant_theorem :
    (∀ U : S8S10TraceUniverse,
      (GAL92_Bounded U ∨ FIFO_DAlign_Bounded U ∨ Girard_Rca_Bounded U) → PolyBound_WsemFG U) ∧
    (∀ U : S8S10TraceUniverse, PolyBound_WsemFG U ↔ PolyBound_LadRank U) ∧
    (∀ U : S8S10TraceUniverse, PolyBound_WsemFG U → FullUTLC_DetPolyRAM U) ∧
    (∃ U_sep : S8S10TraceUniverse,
      PolyBound_WsemFG U_sep ∧
      PolyBound_LadRank U_sep ∧
      FullUTLC_DetPolyRAM U_sep ∧
      ¬ GAL92_Bounded U_sep ∧
      ¬ FIFO_DAlign_Bounded U_sep ∧
      ¬ Girard_Rca_Bounded U_sep ∧
      ¬ Girard_Rzz_Bounded U_sep ∧
      ¬ GAL92_LogLog U_sep ∧
      ¬ FIFO_DAlign_LogLog U_sep ∧
      ¬ Girard_Rca_LogLog U_sep) := by
  refine ⟨?_, ?_, ?_, ⟨U_linAmpSpine, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro U h3
    rcases h3 with ⟨L, hL⟩ | ⟨D, hD⟩ | ⟨R, hR⟩
    · exact (gal92_levelInversions_bounds_WsemFG U hL).2.1
    · exact (fifo_dalign_bounds_WsemFG U hD).2.1
    · exact (girard_rca_bounds_WsemFG U hR).2.1
  · intro U; exact (ladder_cocycle_bounds_WsemFG U).1.symm
  · intro U; exact wsemFG_poly_implies_det_polyram U
  -- Witness `U_linAmpSpine`:
  · refine ⟨2, 1, fun tr ⟨d, hd⟩ => ?_⟩
    subst hd; simp [mkLinAmpTrace]; omega
  · refine ⟨2, 1, fun tr ⟨d, hd⟩ => ?_⟩
    subst hd; simp [mkLinAmpTrace]; omega
  · refine ⟨2, 1, fun tr ⟨d, hd⟩ => ?_⟩
    subst hd; simp [mkLinAmpTrace]; omega
  · rintro ⟨L, hL⟩
    have h := hL (mkLinAmpTrace (L + 1)) ⟨L + 1, rfl⟩
    simp [mkLinAmpTrace] at h; omega
  · rintro ⟨D, hD⟩
    have h := hD (mkLinAmpTrace (D + 1)) ⟨D + 1, rfl⟩
    simp [mkLinAmpTrace] at h; omega
  · rintro ⟨R, hR⟩
    have h := hR (mkLinAmpTrace (R + 1)) ⟨R + 1, rfl⟩
    simp [mkLinAmpTrace] at h; omega
  · rintro ⟨Z, hZ⟩
    have h := hZ (mkLinAmpTrace (Z + 1)) ⟨Z + 1, rfl⟩
    simp [mkLinAmpTrace] at h; omega
  · rintro ⟨c, d0, hll⟩
    obtain ⟨d, _, hlt⟩ := linear_beats_log (c + d0 + 1)
    have h := hll (mkLinAmpTrace d) ⟨d, rfl⟩
    simp only [mkLinAmpTrace] at h
    have hlog_le : log2Nat (log2Nat (1 + d + 2) + 2) ≤ log2Nat (d + 3) + 2 := by
      have heq : 1 + d + 2 = d + 3 := by omega
      rw [heq]; exact log2Nat_le_self _
    have h1 : c * log2Nat (log2Nat (1 + d + 2) + 2) + d0 ≤ (c + d0 + 1) * (log2Nat (d + 3) + 2) := by
      have hm1 : c * log2Nat (log2Nat (1 + d + 2) + 2) ≤ c * (log2Nat (d + 3) + 2) :=
        Nat.mul_le_mul_left c hlog_le
      have hm2 : d0 ≤ (d0 + 1) * (log2Nat (d + 3) + 2) := by
        have := Nat.le_mul_of_pos_right (d0 + 1) (by omega : 1 ≤ log2Nat (d + 3) + 2)
        omega
      have hdist : (c + d0 + 1) * (log2Nat (d + 3) + 2) =
          c * (log2Nat (d + 3) + 2) + (d0 + 1) * (log2Nat (d + 3) + 2) := by
        rw [Nat.add_assoc c d0 1, Nat.add_mul]
      omega
    omega
  · rintro ⟨c, d0, hll⟩
    obtain ⟨d, _, hlt⟩ := linear_beats_log (c + d0 + 1)
    have h := hll (mkLinAmpTrace d) ⟨d, rfl⟩
    simp only [mkLinAmpTrace] at h
    have hlog_le : log2Nat (log2Nat (1 + d + 2) + 2) ≤ log2Nat (d + 3) + 2 := by
      have heq : 1 + d + 2 = d + 3 := by omega
      rw [heq]; exact log2Nat_le_self _
    have h1 : c * log2Nat (log2Nat (1 + d + 2) + 2) + d0 ≤ (c + d0 + 1) * (log2Nat (d + 3) + 2) := by
      have hm1 : c * log2Nat (log2Nat (1 + d + 2) + 2) ≤ c * (log2Nat (d + 3) + 2) :=
        Nat.mul_le_mul_left c hlog_le
      have hm2 : d0 ≤ (d0 + 1) * (log2Nat (d + 3) + 2) := by
        have := Nat.le_mul_of_pos_right (d0 + 1) (by omega : 1 ≤ log2Nat (d + 3) + 2)
        omega
      have hdist : (c + d0 + 1) * (log2Nat (d + 3) + 2) =
          c * (log2Nat (d + 3) + 2) + (d0 + 1) * (log2Nat (d + 3) + 2) := by
        rw [Nat.add_assoc c d0 1, Nat.add_mul]
      omega
    omega
  · rintro ⟨c, r0, hll⟩
    obtain ⟨d, _, hlt⟩ := linear_beats_log (c + r0 + 1)
    have h := hll (mkLinAmpTrace d) ⟨d, rfl⟩
    simp only [mkLinAmpTrace] at h
    have hlog_le : log2Nat (log2Nat (1 + d + 2) + 2) ≤ log2Nat (d + 3) + 2 := by
      have heq : 1 + d + 2 = d + 3 := by omega
      rw [heq]; exact log2Nat_le_self _
    have h1 : c * log2Nat (log2Nat (1 + d + 2) + 2) + r0 ≤ (c + r0 + 1) * (log2Nat (d + 3) + 2) := by
      have hm1 : c * log2Nat (log2Nat (1 + d + 2) + 2) ≤ c * (log2Nat (d + 3) + 2) :=
        Nat.mul_le_mul_left c hlog_le
      have hm2 : r0 ≤ (r0 + 1) * (log2Nat (d + 3) + 2) := by
        have := Nat.le_mul_of_pos_right (r0 + 1) (by omega : 1 ≤ log2Nat (d + 3) + 2)
        omega
      have hdist : (c + r0 + 1) * (log2Nat (d + 3) + 2) =
          c * (log2Nat (d + 3) + 2) + (r0 + 1) * (log2Nat (d + 3) + 2) := by
        rw [Nat.add_assoc c r0 1, Nat.add_mul]
      omega
    omega

/-- **3-Way Operational Mutual Independence (`[机证]`):**
    Even on ACTUAL operational `UnifiedS8S10DAG` universes (not merely abstract records!),
    the three structural depth invariants `GAL92_Bounded`, `FIFO_DAlign_Bounded`, and
    `Girard_Rca_Bounded` are pairwise incomparable! -/
theorem three_structural_invariants_pairwise_independent_on_s8s10 :
    (∃ U1, GAL92_Bounded U1 ∧ ¬ FIFO_DAlign_Bounded U1 ∧ ¬ Girard_Rca_Bounded U1) ∧
    (∃ U2, ¬ GAL92_Bounded U2 ∧ FIFO_DAlign_Bounded U2 ∧ ¬ Girard_Rca_Bounded U2) ∧
    (∃ U3, ¬ GAL92_Bounded U3 ∧ ¬ FIFO_DAlign_Bounded U3 ∧ Girard_Rca_Bounded U3) := by
  refine ⟨⟨U_flag false true true, ?_⟩, ⟨U_flag true false true, ?_⟩, ⟨U_flag true true false, ?_⟩⟩
  · have h := U_flag_characterization false true true
    exact ⟨h.1.mpr rfl, (fun hc => by cases (h.2.1.mp hc)), (fun hc => by cases (h.2.2.1.mp hc))⟩
  · have h := U_flag_characterization true false true
    exact ⟨(fun hc => by cases (h.1.mp hc)), h.2.1.mpr rfl, (fun hc => by cases (h.2.2.1.mp hc))⟩
  · have h := U_flag_characterization true true false
    exact ⟨(fun hc => by cases (h.1.mp hc)), (fun hc => by cases (h.2.1.mp hc)), h.2.2.1.mpr rfl⟩

/-- **Exact Two-Way Separation of `R_zz` and `R_ca` on Operational S8S10 DAGs (`[机证]`):**
    - `U_oppDriftAmp`: `R_zz = 0` everywhere, YET `R_ca` is unbounded (`¬ Girard_Rca_Bounded`);
    - `U_nonAmpZero`: `R_ca = 0` everywhere, YET `R_zz` is unbounded (`¬ Girard_Rzz_Bounded`). -/
def U_oppDriftAmp : S8S10TraceUniverse where
  Mem := fun tr => ∃ d : Nat, tr = mkOppDriftAmpTrace d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  B_max := 1
  K_lad := 1
  M_def := 1
  hConst := by
    intro tr ⟨d, hd⟩; subst hd
    exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

def U_nonAmpZero : S8S10TraceUniverse where
  Mem := fun tr => ∃ d : Nat, tr = mkNonAmpZeroTrace d
  c_phys := 1
  c_eval := 1
  c_dag := 1
  B_max := 1
  K_lad := 1
  M_def := 1
  hConst := by
    intro tr ⟨d, hd⟩; subst hd
    exact ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

theorem rzz_and_rca_incomparable_on_s8s10 :
    (∃ Ua, (∀ tr, Ua.Mem tr → tr.maxRzz = 0) ∧ ¬ Girard_Rca_Bounded Ua) ∧
    (∃ Ub, (∀ tr, Ub.Mem tr → tr.maxRca = 0) ∧ ¬ Girard_Rzz_Bounded Ub) := by
  refine ⟨⟨U_oppDriftAmp, ?_, ?_⟩, ⟨U_nonAmpZero, ?_, ?_⟩⟩
  · intro tr ⟨d, hd⟩; subst hd; rfl
  · rintro ⟨R, hR⟩
    have h := hR (mkOppDriftAmpTrace (R + 1)) ⟨R + 1, rfl⟩
    simp [mkOppDriftAmpTrace] at h; omega
  · intro tr ⟨d, hd⟩; subst hd; rfl
  · rintro ⟨Z, hZ⟩
    have h := hZ (mkNonAmpZeroTrace (Z + 1)) ⟨Z + 1, rfl⟩
    simp [mkNonAmpZeroTrace] at h; omega

/-- **Triple-Obstruction Necessity Theorem (`[机证]`):**
    Contrapositive of the 3 dominance laws:
      1. Any super-polynomial width blowup (`¬ PolyBound_WsemFG U`, equivalently `¬ PolyBound_LadRank U`)
         MUST simultaneously break ALL THREE depth bounds (`¬ GAL92_Bounded ∧ ¬ FIFO_DAlign_Bounded ∧ ¬ Girard_Rca_Bounded`);
      2. Any super-quasi-polynomial width blowup (`¬ QuasiPolyBound_WsemFG U`) MUST simultaneously
         break ALL THREE `O(log log u)` bounds (`¬ GAL92_LogLog ∧ ¬ FIFO_DAlign_LogLog ∧ ¬ Girard_Rca_LogLog`)! -/
theorem triple_obstruction_necessity_theorem (U : S8S10TraceUniverse) :
    (¬ PolyBound_WsemFG U →
      ¬ PolyBound_LadRank U ∧
      ¬ GAL92_Bounded U ∧ ¬ FIFO_DAlign_Bounded U ∧ ¬ Girard_Rca_Bounded U) ∧
    (¬ QuasiPolyBound_WsemFG U →
      ¬ QuasiPolyBound_LadRank U ∧
      ¬ GAL92_LogLog U ∧ ¬ FIFO_DAlign_LogLog U ∧ ¬ Girard_Rca_LogLog U) := by
  refine ⟨fun hnp => ?_, fun hnq => ?_⟩
  · refine ⟨fun hr => hnp ((ladder_cocycle_bounds_WsemFG U).1.mp hr),
            fun ⟨L, hL⟩ => hnp (gal92_levelInversions_bounds_WsemFG U hL).2.1,
            fun ⟨D, hD⟩ => hnp (fifo_dalign_bounds_WsemFG U hD).2.1,
            fun ⟨R, hR⟩ => hnp (girard_rca_bounds_WsemFG U hR).2.1⟩
  · have hcol := (quasipolyram_collapse_theorem U).1
    refine ⟨fun hr => hnq ((ladder_cocycle_bounds_WsemFG U).2.mp hr),
            fun hg => hnq (hcol (Or.inl hg)).1,
            fun ha => hnq (hcol (Or.inr (Or.inl ha))).1,
            fun hr => hnq (hcol (Or.inr (Or.inr hr))).1⟩

/-- **Non-Vacuity & Sharpness (`bflw_exponential_nonvacuity_theorem` `[机证]`):**
    On the operational unstratified BFLW self-conjugation universe `U_bflw`,
    `W_sem^FG = 2^d` beats EVERY polynomial AND EVERY quasi-polynomial bound!
    Consequently, `PolyBound_WsemFG`, `QuasiPolyBound_WsemFG`, `PolyBound_LadRank`,
    `QuasiPolyBound_LadRank`, `FullUTLC_DetPolyRAM`, `FullUTLC_DetQuasiPolyRAM`, and
    all three `O(1)` and `O(log log u)` structural bounds FAIL on `U_bflw`! -/
theorem bflw_exponential_nonvacuity_theorem :
    ¬ QuasiPolyBound_WsemFG U_bflw ∧
    ¬ PolyBound_WsemFG U_bflw ∧
    ¬ QuasiPolyBound_LadRank U_bflw ∧
    ¬ PolyBound_LadRank U_bflw ∧
    ¬ FullUTLC_DetQuasiPolyRAM U_bflw ∧
    ¬ FullUTLC_DetPolyRAM U_bflw ∧
    ¬ GAL92_Bounded U_bflw ∧
    ¬ FIFO_DAlign_Bounded U_bflw ∧
    ¬ Girard_Rca_Bounded U_bflw ∧
    ¬ GAL92_LogLog U_bflw ∧
    ¬ FIFO_DAlign_LogLog U_bflw ∧
    ¬ Girard_Rca_LogLog U_bflw := by
  have hnq : ¬ QuasiPolyBound_WsemFG U_bflw := by
    rintro ⟨C, c, hQ⟩
    obtain ⟨d, _, hgt⟩ := pow2_beats_quasipoly C c
    have h := hQ (mkBflwTrace d) ⟨d, rfl⟩
    simp only [mkBflwTrace] at h
    have heq : 1 + d + 2 = d + 3 := by omega
    rw [heq] at h
    omega
  have hnp : ¬ PolyBound_WsemFG U_bflw := fun hp => hnq ((quasipolyram_collapse_theorem U_bflw).2.1 hp)
  have hnqRAM : ¬ FullUTLC_DetQuasiPolyRAM U_bflw := by
    rintro ⟨C, c, hQ⟩
    obtain ⟨d, _, hgt⟩ := pow2_beats_quasipoly C c
    have h := hQ (mkBflwTrace d) ⟨d, rfl⟩
    simp only [mkBflwTrace] at h
    have heq : 1 + d + 2 = d + 3 := by omega
    rw [heq] at h
    omega
  have hnpRAM : ¬ FullUTLC_DetPolyRAM U_bflw := fun hp => hnqRAM ((quasipolyram_collapse_theorem U_bflw).2.2 hp)
  have htr1 := (triple_obstruction_necessity_theorem U_bflw).1 hnp
  have htr2 := (triple_obstruction_necessity_theorem U_bflw).2 hnq
  exact ⟨hnq, hnp, htr2.1, htr1.1, hnqRAM, hnpRAM, htr1.2.1, htr1.2.2.1, htr1.2.2.2,
         htr2.2.1, htr2.2.2.1, htr2.2.2.2⟩

/-- **COMPLETE 16-ROW TRUTH-TABLE CLASSIFICATION (`complete_16row_implication_truth_table` `[机证]`):**
    Out of all `2^4 = 16` truth assignments to
      `(GAL92_Bounded, FIFO_DAlign_Bounded, Girard_Rca_Bounded, PolyBound_WsemFG)`
    on operational `UnifiedS8S10DAG` trace universes:
    - **7 rows are IMPOSSIBLE** (whenever `bG ∨ bA ∨ bR` is true and `bW` is false),
    - **9 rows are REALIZABLE** (all 8 rows with `bW = true`, plus `(false, false, false, false)`
      via `U_bflw`)!
    In short: `(bG, bA, bR, bW)` is realizable on operational S8S10 nets IF AND ONLY IF
      `(bG = true ∨ bA = true ∨ bR = true) → bW = true`! -/
def RealizesProfile (bG bA bR bW : Bool) (U : S8S10TraceUniverse) : Prop :=
  (if bG then GAL92_Bounded U else ¬ GAL92_Bounded U) ∧
  (if bA then FIFO_DAlign_Bounded U else ¬ FIFO_DAlign_Bounded U) ∧
  (if bR then Girard_Rca_Bounded U else ¬ Girard_Rca_Bounded U) ∧
  (if bW then PolyBound_WsemFG U else ¬ PolyBound_WsemFG U)

theorem complete_16row_implication_truth_table (bG bA bR bW : Bool) :
    (∃ U : S8S10TraceUniverse, RealizesProfile bG bA bR bW U) ↔
      ((bG = true ∨ bA = true ∨ bR = true) → bW = true) := by
  constructor
  · rintro ⟨U, hG, hA, hR, hW⟩ hor
    cases bW with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hW
      exfalso
      apply hW
      rcases hor with rfl | rfl | rfl
      · simp only [↓reduceIte] at hG
        exact (weakest_sufficient_invariant_theorem.1 U (Or.inl hG))
      · simp only [↓reduceIte] at hA
        exact (weakest_sufficient_invariant_theorem.1 U (Or.inr (Or.inl hA)))
      · simp only [↓reduceIte] at hR
        exact (weakest_sufficient_invariant_theorem.1 U (Or.inr (Or.inr hR)))
  · intro himp
    cases bW with
    | true =>
      -- All 8 rows with `bW = true` are constructively realized by `U_flag (!bG) (!bA) (!bR)`!
      refine ⟨U_flag (!bG) (!bA) (!bR), ?_⟩
      have hc := U_flag_characterization (!bG) (!bA) (!bR)
      refine ⟨?_, ?_, ?_, hc.2.2.2.1⟩
      · cases bG
        · simp only [Bool.false_eq_true, ↓reduceIte]; intro h; have := hc.1.mp h; cases this
        · simp only [↓reduceIte]; exact hc.1.mpr rfl
      · cases bA
        · simp only [Bool.false_eq_true, ↓reduceIte]; intro h; have := hc.2.1.mp h; cases this
        · simp only [↓reduceIte]; exact hc.2.1.mpr rfl
      · cases bR
        · simp only [Bool.false_eq_true, ↓reduceIte]; intro h; have := hc.2.2.1.mp h; cases this
        · simp only [↓reduceIte]; exact hc.2.2.1.mpr rfl
    | false =>
      -- Only `(false, false, false, false)` satisfies `himp`, constructively realized by `U_bflw`!
      have hbG : bG = false := by cases bG with | false => rfl | true => cases himp (Or.inl rfl)
      have hbA : bA = false := by cases bA with | false => rfl | true => cases himp (Or.inr (Or.inl rfl))
      have hbR : bR = false := by cases bR with | false => rfl | true => cases himp (Or.inr (Or.inr rfl))
      subst hbG; subst hbA; subst hbR
      have hb := bflw_exponential_nonvacuity_theorem
      exact ⟨U_bflw, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.1⟩

/-- **GRAND SYNTHESIS MASTER THEOREM (`track35q_five_invariant_implication_web_master` `[机证]`):**
    Synthesizes the complete Exact 5-Invariant Implication Web on operational S8S10 nets:
      1. Concrete Ladder-Compressed Rope Duality (`ladRank ↔ W_sem^FG` on `CompressedRope`);
      2. Unified Operational DAG Bottleneck (`ampDepth ≤ min(2 + inv_GAL, d_align, R_ca)`);
      3. All 3 Quantitative Dominance Bridges (`inv_GAL ≤ L ⇒ 2^(2+L)`, `d_align ≤ D ⇒ 2^D`,
         `R_ca ≤ R ⇒ 2^R` with **quartic `DetPolyRAM` at `R_zz = 0 ∧ R_ca ≤ 1`**);
      4. Exact Polynomial & Quasi-Polynomial Equivalence `ladRank ⟺ W_sem^FG`;
      5. Single Strictly Weakest Sufficient Invariant Theorem (`PolyBound(W_sem^FG)` ⇔
         `PolyBound(ladRank)` strictly weaker than all three structural depth invariants,
         even at `O(log log u)`, yet alone closes unconditional Full-UTLC `DetPolyRAM(n + u)`);
      6. `O(log log u)` `QuasiPolyRAM` Collapse;
      7. Exact Complete 16-Row Truth-Table Classification (7 impossible, 9 realized) +
         2-way `R_zz` vs `R_ca` incomparability. -/
theorem track35q_five_invariant_implication_web_master :
    -- (1) Concrete CompressedRope two-sided duality
    (∀ {K_lad M_def : Nat} {bs : List LadderBlock},
      LadderCompressed K_lad M_def 0 bs →
        ropeLadRank bs ≤ M_def * ropeWsemFG bs ∧
        ropeWsemFG bs ≤ (K_lad + 1) * ropeLadRank bs + (K_lad + 1)) ∧
    -- (2) Unified operational DAG master bottleneck
    (∀ (D : UnifiedS8S10DAG) {i : Nat}, i < D.size →
      D.ampDepth i ≤ min (2 + D.invGAL i) (min (D.dAlign i) (D.rCa i)) ∧
      D.wsemFGAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ D.ampDepth i)) ∧
    -- (3) Girard empirical frontier `R_zz = 0 ∧ R_ca ≤ 1` ⇒ quartic `DetPolyRAM`
    (∀ U : S8S10TraceUniverse, Girard_Rzz0_Rca1 U →
      ∃ C : Nat, ∀ tr, U.Mem tr → tr.totalRAM ≤ C * (tr.n + tr.u + 1) ^ 4) ∧
    -- (4) Exact polynomial & quasi-polynomial equivalence `ladRank ↔ W_sem^FG`
    (∀ U : S8S10TraceUniverse,
      (PolyBound_LadRank U ↔ PolyBound_WsemFG U) ∧
      (QuasiPolyBound_LadRank U ↔ QuasiPolyBound_WsemFG U)) ∧
    -- (5) Weakest sufficient invariant + strict separation + DetPolyRAM closure
    (∀ U : S8S10TraceUniverse,
      ((GAL92_Bounded U ∨ FIFO_DAlign_Bounded U ∨ Girard_Rca_Bounded U) → PolyBound_WsemFG U) ∧
      (PolyBound_WsemFG U → FullUTLC_DetPolyRAM U)) ∧
    (∃ U_sep : S8S10TraceUniverse,
      PolyBound_WsemFG U_sep ∧ PolyBound_LadRank U_sep ∧ FullUTLC_DetPolyRAM U_sep ∧
      ¬ GAL92_Bounded U_sep ∧ ¬ FIFO_DAlign_Bounded U_sep ∧ ¬ Girard_Rca_Bounded U_sep ∧
      ¬ GAL92_LogLog U_sep ∧ ¬ FIFO_DAlign_LogLog U_sep ∧ ¬ Girard_Rca_LogLog U_sep) ∧
    -- (6) `O(log log u)` QuasiPolyRAM collapse
    (∀ U : S8S10TraceUniverse,
      (GAL92_LogLog U ∨ FIFO_DAlign_LogLog U ∨ Girard_Rca_LogLog U) →
        QuasiPolyBound_WsemFG U ∧ QuasiPolyBound_LadRank U ∧ FullUTLC_DetQuasiPolyRAM U) ∧
    -- (7) Exact 16-row truth-table classification + `R_zz` vs `R_ca` incomparability
    (∀ bG bA bR bW : Bool,
      (∃ U : S8S10TraceUniverse, RealizesProfile bG bA bR bW U) ↔
        ((bG = true ∨ bA = true ∨ bR = true) → bW = true)) ∧
    ((∃ Ua, (∀ tr, Ua.Mem tr → tr.maxRzz = 0) ∧ ¬ Girard_Rca_Bounded Ua) ∧
     (∃ Ub, (∀ tr, Ub.Mem tr → tr.maxRca = 0) ∧ ¬ Girard_Rzz_Bounded Ub)) := by
  have hw := weakest_sufficient_invariant_theorem
  refine ⟨fun hc => compressedRope_ladRank_WsemFG_exact_equiv hc,
          fun D _ hi => ⟨(unified_dag_master_bottleneck D hi).1, (unified_dag_master_bottleneck D hi).2.1⟩,
          fun U h1 => ((girard_rzz0_rca1_quartic_and_rca0_cubic U).2 h1).2,
          fun U => ladder_cocycle_bounds_WsemFG U,
          fun U => ⟨hw.1 U, hw.2.2.1 U⟩,
          ?_,
          fun U => (quasipolyram_collapse_theorem U).1,
          complete_16row_implication_truth_table,
          rzz_and_rca_incomparable_on_s8s10⟩
  rcases hw.2.2.2 with ⟨U_sep, h1, h2, h3, h4, h5, h6, _, h8, h9, h10⟩
  exact ⟨U_sep, h1, h2, h3, h4, h5, h6, h8, h9, h10⟩

end S8S10.FourInvariantExactImplications
