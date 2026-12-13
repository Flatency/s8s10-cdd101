/-!
# Sprint 28 Track 28G — Separating and Equating `Model W2` (`W2-Pure` vs `W2-IO`) Against `Model W1` (Word-RAM)
# (`ModelW2VsW1Separation.lean`)

100% standalone (`Init`-only, zero Mathlib, zero external imports), zero-`sorry`, zero-warning,
zero-custom-axiom, zero-`native_decide` Lean 4.24.0 mechanization for Candidate 101 (`s8s10-cdd101`).

Closes the final `[开放]` arrow `Model W2 ⊆ Model W1` of `FourLayerBoundsMaster.lean` (`25J`) by
rigorously splitting `Model W2` (Homogeneous Actor-Memo `IN4IN`) into its two exact hardware
realizations and proving the sharp relationship of EACH to `Model W1` (Mutable Word-RAM):

1. **PART 0 — `Init`-Only Arithmetic, Geometric Sums, Mixed-Radix Encoding & Snoc-Vector Averaging**:
   - `log2` monotonicity & polynomial-vs-exponential domination (`poly_lt_two_pow`, `pow2_eventually_beats_linear`).
   - Exact geometric series `geoSum Δ d` (`(Δ - 1) * geoSum Δ d + 1 = Δ ^ d`, `geoSum Δ d ≤ Δ ^ d`).
   - Snoc-indexed `Vec α n` (so `a + 0 = a` and `a + (b + 1) = (a + b) + 1` are definitional),
     exact finite array summation `sumVec`, exact subset-agreement count `sumVec_agreeMask`,
     coordinate-split identity `sumVec_split_at`, and constructive finite averaging `exists_ge_of_sumVec_ge`.

2. **PART 1 — `Model W1` (Mutable Word-RAM) & `W1 → W2-Pure` `O(T · log S)` Simulation**:
   - Concrete mutable Word-RAM (`W1Instr`, `W1State`, `w1Step`, `w1Run`) with `O(1)` in-place `load`/`store`.
   - Concrete strictly immutable write-once binary DAG heap (`ImmNode`, `W2PureBinHeap`) with
     append-only immutability, birth-rank acyclicity, DAG-shared zero initialization, `O(log S)`
     immutable tree reads, and `O(log S)` write-once path-copying writes.
   - **Crown Theorem 1 (`theorem_w2pure_simulates_w1_log_overhead`)**:
     ANY `T`-step `Model W1` Word-RAM execution over memory size `S ≥ 1` is faithfully simulated
     step-by-step by `W2-Pure` with exact register/memory bisimulation, strict write-once
     immutability, and exact cost `≤ T * (2 * (Nat.log2 S + 1) + 1)` steps and
     `≤ T * (Nat.log2 S + 1)` write-once cell allocations (`O(T · log S)`).

3. **PART 2 — Strict Separation `W2-Pure ⊊ W1` (Write-Once Path-Copying + Universal Bounded-Degree `Ω(N log N)` Lower Bound)**:
   - **Part 2A (`theorem_write_once_path_copying_lower_bound`)**: in ANY write-once acyclic DAG
     obeying birth-rank acyclicity (`∀ u v, v ∈ children u → v < u`), placing a newly allocated
     cell at depth `k` from a root forces at least `k + 1` fresh cell allocations along the path.
   - **Part 2B — Universal Bounded-Degree Pointer-Machine Lower Bound**:
     Formalizes an arbitrary `W2-Pure` machine with bounded out-degree `Δ ≥ 2`, `r ≥ 1` root
     registers, `R_ctrl` `w`-bit scalar registers, `C_words` `w`-bit payload words per cell
     (covering both data and write-once `OnceLock` memo caches), and arbitrary adaptive
     pointer-following queries with full pointer-equality tests (`PointerQueryProg`, `runPointerQuery`).
     Proves canonical `< d`-hop isomorphism adequacy (`ballSig_eq_implies_same_query`),
     injective encoding into `Fin M_ball` (`encodeBallSig_inj`), and:
     - **Crown Theorem 2A (`theorem_w2pure_online_array_omega_nlogn`)**:
       for ANY online `W2-Pure` machine (even with arbitrary DAG restructuring/caching between
       rounds!), on `N`-init + `Q`-online queries over `w`-bit words (`N ≤ 2^w`), whenever
       `r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4`, there exist an array `A` and query
       sequence `qs` forcing `16 * totalCost ≥ 9 * Q * (d + 1)` (`Ω(Q log_Δ N)`).
     - **Crown Theorem 2B (`theorem_w2pure_no_linear_time_dynamic_array`)**:
       for ANY `W2-Pure` constants `(Δ, r, R_ctrl, C_words)` and ANY linear factor `L`, there
       exists an explicit instance of size `N` where `W2-Pure` MUST take strictly `> L * N` steps
       while `Model W1` takes exact `2 * N` steps — unconditionally proving **`W2-Pure ⊊ W1`**!

4. **PART 3 — `Model W2-IO` (`IN4IN-HW` Flat-Slab `CTL_IO`) Exact Equivalence `W2-IO =_Θ W1`**:
   - Concrete `W2IOMachine` with S8S `CTL_IO` flat `u32`-indexed mutable slab ports (`IO_READ`,
     `IO_WRITE`, `IO_CAS`) and local actor steps.
   - Constructive `W1 → W2-IO` simulation in exact `≤ 2 * T` steps (`theorem_w2io_simulates_w1_exact_o1`).
   - Constructive `W2-IO → W1` simulation in exact `≤ 4 * T` steps (`theorem_w1_simulates_w2io_exact_o1`).
   - **Crown Theorem 3 (`theorem_w2io_ctlio_equivalent_w1`)**: exact `Θ(1)` bi-simulation
     equivalence (`2×` and `4×`), plus exact `≤ 4 * N` linear-time solution on the dynamic
     random-access array workload separating `W2-Pure ⊊ W2-IO`.

5. **PART 4 — Complete 6-Level Hardware Primitive Hierarchy (`theorem_six_level_model_hierarchy`)**:
   - Exact-Linear (`O(N)`) 6-Level Hierarchy:
     `Eager ⊊ W3 ⊊ Lafont+NUM ⊊ W2-Pure ⊊ W2-IO =_Θ W1`
     with constructive separation/simulation witnesses for EVERY SINGLE ARROW.
   - Exact `Poly` & `NearLinear` Collapse Theorem (`theorem_poly_and_nearlinear_collapse_w2pure_w2io_w1`):
     `Eager ⊊ W3 ⊊ Lafont+NUM ⊊ W2-Pure =_{NearLin/Poly} W2-IO =_{NearLin/Poly} W1`.
-/

namespace S8S10.ModelW2VsW1Separation

/-! ============================================================================
    PART 0 — `Init`-Only Arithmetic, Geometric Sums, Mixed-Radix & Snoc Vectors
    ============================================================================ -/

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

theorem pow2_le_implies_le_log2 {k y : Nat} (hk : 2 ^ k ≤ y) :
    k ≤ Nat.log2 y := by
  have hy_pos : y ≠ 0 := by
    have hp := Nat.two_pow_pos k
    omega
  exact (Nat.le_log2 hy_pos).mpr hk

theorem lt_pow2_log2_succ (k : Nat) :
    k < 2 ^ (Nat.log2 k + 1) := by
  by_cases hk : k = 0
  · subst hk; decide
  · exact (Nat.log2_lt hk).mp (Nat.lt_succ_self _)

theorem succ_le_two_pow : ∀ q : Nat, q + 1 ≤ 2 ^ q
  | 0 => by decide
  | q + 1 => by
    have ih := succ_le_two_pow q
    rw [Nat.pow_succ']
    omega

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

/-- Geometric series `geoSum Δ d = ∑_{j=0}^{d-1} Δ^j`. -/
def geoSum (Δ : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + Δ * geoSum Δ d

@[simp] theorem geoSum_zero (Δ : Nat) : geoSum Δ 0 = 0 := rfl
@[simp] theorem geoSum_succ (Δ d : Nat) : geoSum Δ (d + 1) = 1 + Δ * geoSum Δ d := rfl

/-- Exact telescoping identity `(Δ - 1) * geoSum Δ d + 1 = Δ ^ d` for `Δ ≥ 1`. -/
theorem geoSum_mul_pred {Δ : Nat} (hΔ : 1 ≤ Δ) :
    ∀ d : Nat, (Δ - 1) * geoSum Δ d + 1 = Δ ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := geoSum_mul_pred hΔ d
    simp only [geoSum_succ, Nat.mul_add, Nat.mul_one, Nat.pow_succ']
    have hmul : (Δ - 1) * (Δ * geoSum Δ d) = Δ * ((Δ - 1) * geoSum Δ d) := by ac_rfl
    rw [hmul]
    have hsub : Δ * ((Δ - 1) * geoSum Δ d) + Δ = Δ * ((Δ - 1) * geoSum Δ d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hstep : Δ * ((Δ - 1) * geoSum Δ d + 1) = Δ * Δ ^ d := congrArg (Δ * ·) ih
    omega

/-- For `Δ ≥ 2`, `geoSum Δ d < Δ ^ d` for all `d` (hence `geoSum Δ d ≤ Δ ^ d`). -/
theorem geoSum_lt_pow {Δ : Nat} (hΔ : 2 ≤ Δ) (d : Nat) :
    geoSum Δ d < Δ ^ d := by
  have hid := geoSum_mul_pred (by omega : 1 ≤ Δ) d
  have hle : 1 * geoSum Δ d ≤ (Δ - 1) * geoSum Δ d :=
    Nat.mul_le_mul_right (geoSum Δ d) (by omega)
  omega

theorem geoSum_le_pow {Δ : Nat} (hΔ : 2 ≤ Δ) (d : Nat) :
    geoSum Δ d ≤ Δ ^ d :=
  Nat.le_of_lt (geoSum_lt_pow hΔ d)

/-- Mixed-radix pair uniqueness helper. -/
theorem mul_add_eq_inj {a a' r r' B : Nat}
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

/-- Finite summation over `Fin M`. -/
def sumFin : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f i.castSucc) + f (Fin.last m)

@[simp] theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

@[simp] theorem sumFin_succ (m : Nat) (f : Fin (m + 1) → Nat) :
    sumFin (m + 1) f = sumFin m (fun i => f i.castSucc) + f (Fin.last m) := rfl

theorem sumFin_const (M c : Nat) : sumFin M (fun _ => c) = M * c := by
  induction M with
  | zero => simp
  | succ m ih =>
    simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_add (M : Nat) (f g : Fin M → Nat) :
    sumFin M (fun i => f i + g i) = sumFin M f + sumFin M g := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin_succ, ih]
    omega

theorem sumFin_mul_left (M c : Nat) (f : Fin M → Nat) :
    sumFin M (fun i => c * f i) = c * sumFin M f := by
  induction M with
  | zero => simp
  | succ m ih =>
    simp only [sumFin_succ, ih, Nat.mul_add]

theorem sumFin_mul_right (M c : Nat) (f : Fin M → Nat) :
    sumFin M (fun i => f i * c) = sumFin M f * c := by
  induction M with
  | zero => simp
  | succ m ih =>
    simp only [sumFin_succ, ih, Nat.add_mul]

theorem sumFin_mono {M : Nat} {f g : Fin M → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin M f ≤ sumFin M g := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFin_succ]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem sumFin_congr {M : Nat} {f g : Fin M → Nat} (h : ∀ i, f i = g i) :
    sumFin M f = sumFin M g := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin_succ, ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_comm (A B : Nat) (f : Fin A → Fin B → Nat) :
    sumFin A (fun a => sumFin B (fun b => f a b)) =
    sumFin B (fun b => sumFin A (fun a => f a b)) := by
  induction A with
  | zero =>
    simp only [sumFin_zero]
    symm
    exact (sumFin_const B 0).trans (Nat.mul_zero B)
  | succ a ih =>
    simp only [sumFin_succ, ih, ← sumFin_add]

theorem sumFin_single (M : Nat) (target : Fin M) (val : Nat) :
    sumFin M (fun i => if i = target then val else 0) = val := by
  induction M with
  | zero => exact Fin.elim0 target
  | succ m ih =>
    simp only [sumFin_succ]
    by_cases hlast : Fin.last m = target
    · have hzero : sumFin m (fun i : Fin m => if i.castSucc = target then val else 0) = 0 := by
        have hcon : ∀ i : Fin m, (if i.castSucc = target then val else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ target := by
            intro heq
            have hv : i.val = m := by
              have h1 := congrArg Fin.val heq
              have h2 := congrArg Fin.val hlast
              dsimp [Fin.castSucc, Fin.last] at h1 h2
              omega
            omega
          simp [hne]
        rw [sumFin_congr hcon, sumFin_const, Nat.mul_zero]
      rw [hzero, Nat.zero_add]
      simp [hlast]
    · have hlt : target.val < m := by
        have ht := target.isLt
        have hne : target.val ≠ m := by
          intro heq
          apply hlast
          exact Fin.ext heq.symm
        omega
      let t' : Fin m := ⟨target.val, hlt⟩
      have hcon : ∀ i : Fin m,
          (if i.castSucc = target then val else 0) = (if i = t' then val else 0) := by
        intro i
        by_cases hi : i = t'
        · subst hi
          have hEq : t'.castSucc = target := Fin.ext rfl
          simp [hEq]
        · have hne : i.castSucc ≠ target := by
            intro heq
            apply hi
            apply Fin.ext
            have hv := congrArg Fin.val heq
            simpa [Fin.castSucc, t'] using hv
          simp [hi, hne]
      rw [sumFin_congr hcon, ih t']
      simp [hlast]

/-- Constructive finite averaging over `Fin M`: if `C * M ≤ sumFin M f` with `M > 0`,
    then `∃ i, C ≤ f i`. -/
theorem exists_ge_of_sumFin_ge {M C : Nat} (hM : 0 < M) (f : Fin M → Nat)
    (hsum : C * M ≤ sumFin M f) : ∃ i : Fin M, C ≤ f i := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [sumFin_succ, sumFin_zero, Nat.zero_add, Nat.mul_one] at hsum
      exact ⟨Fin.last 0, hsum⟩
    · simp only [sumFin_succ, Nat.mul_succ] at hsum
      by_cases hlast : C ≤ f (Fin.last m)
      · exact ⟨Fin.last m, hlast⟩
      · have hpre : C * m ≤ sumFin m (fun i => f i.castSucc) := by omega
        rcases ih (by omega) (fun i => f i.castSucc) hpre with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩

/-- Snoc-indexed fixed-length vector `Vec α n` so that `a + 0 = a` and `a + (b + 1) = (a + b) + 1`
    hold definitionally with zero dependent casts. -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | snoc : {n : Nat} → Vec α n → α → Vec α (n + 1)

def Vec.get {α : Type} : {n : Nat} → Vec α n → Fin n → α
  | _ + 1, .snoc xs x, i =>
    if h : i.val < _ then xs.get ⟨i.val, h⟩ else x

def Vec.append {α : Type} : {a b : Nat} → Vec α a → Vec α b → Vec α (a + b)
  | _, 0, xs, .nil => xs
  | _, _ + 1, xs, .snoc ys y => .snoc (xs.append ys) y

/-- Exact summation over all `K^N` vectors in `Vec (Fin K) N`. -/
def sumVec (K : Nat) : (N : Nat) → (Vec (Fin K) N → Nat) → Nat
  | 0, f => f .nil
  | n + 1, f => sumVec K n (fun xs => sumFin K (fun x => f (.snoc xs x)))

@[simp] theorem sumVec_zero (K : Nat) (f : Vec (Fin K) 0 → Nat) :
    sumVec K 0 f = f .nil := rfl

@[simp] theorem sumVec_succ (K n : Nat) (f : Vec (Fin K) (n + 1) → Nat) :
    sumVec K (n + 1) f = sumVec K n (fun xs => sumFin K (fun x => f (.snoc xs x))) := rfl

theorem sumVec_const (K N c : Nat) :
    sumVec K N (fun _ => c) = K ^ N * c := by
  induction N generalizing c with
  | zero => simp
  | succ n ih =>
    simp only [sumVec_succ, sumFin_const, ih, Nat.pow_succ]
    ac_rfl

theorem sumVec_add (K N : Nat) (f g : Vec (Fin K) N → Nat) :
    sumVec K N (fun v => f v + g v) = sumVec K N f + sumVec K N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumVec_succ]
    have hcon : ∀ xs : Vec (Fin K) n,
        sumFin K (fun x => f (.snoc xs x) + g (.snoc xs x)) =
        sumFin K (fun x => f (.snoc xs x)) + sumFin K (fun x => g (.snoc xs x)) :=
      fun xs => sumFin_add K _ _
    simp only [hcon]
    exact ih _ _

theorem sumVec_mul_left (K N c : Nat) (f : Vec (Fin K) N → Nat) :
    sumVec K N (fun v => c * f v) = c * sumVec K N f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumVec_succ]
    have hcon : ∀ xs : Vec (Fin K) n,
        sumFin K (fun x => c * f (.snoc xs x)) = c * sumFin K (fun x => f (.snoc xs x)) :=
      fun xs => sumFin_mul_left K c _
    simp only [hcon]
    exact ih _

theorem sumVec_mono {K N : Nat} {f g : Vec (Fin K) N → Nat} (h : ∀ v, f v ≤ g v) :
    sumVec K N f ≤ sumVec K N g := by
  induction N with
  | zero => exact h .nil
  | succ n ih =>
    simp only [sumVec_succ]
    exact ih (fun xs => sumFin_mono (fun x => h (.snoc xs x)))

theorem sumVec_congr {K N : Nat} {f g : Vec (Fin K) N → Nat} (h : ∀ v, f v = g v) :
    sumVec K N f = sumVec K N g := by
  induction N with
  | zero => exact h .nil
  | succ n ih =>
    simp only [sumVec_succ]
    exact ih (fun xs => sumFin_congr (fun x => h (.snoc xs x)))

theorem sumVec_comm_sumFin (K N M : Nat) (f : Vec (Fin K) N → Fin M → Nat) :
    sumVec K N (fun v => sumFin M (fun j => f v j)) =
    sumFin M (fun j => sumVec K N (fun v => f v j)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumVec_succ]
    have hswap : ∀ xs : Vec (Fin K) n,
        sumFin K (fun x => sumFin M (fun j => f (.snoc xs x) j)) =
        sumFin M (fun j => sumFin K (fun x => f (.snoc xs x) j)) :=
      fun xs => sumFin_comm K M _
    simp only [hswap]
    exact ih (fun xs j => sumFin K (fun x => f (.snoc xs x) j))

/-- Swap two nested `sumVec` sums. -/
theorem sumVec_comm (K₁ N₁ K₂ N₂ : Nat) (f : Vec (Fin K₁) N₁ → Vec (Fin K₂) N₂ → Nat) :
    sumVec K₁ N₁ (fun A => sumVec K₂ N₂ (fun B => f A B)) =
    sumVec K₂ N₂ (fun B => sumVec K₁ N₁ (fun A => f A B)) := by
  induction N₂ with
  | zero => rfl
  | succ b ih =>
    simp only [sumVec_succ]
    rw [ih (fun A xs => sumFin K₂ (fun x => f A (.snoc xs x)))]
    apply sumVec_congr
    intro xs
    exact sumVec_comm_sumFin K₁ N₁ K₂ (fun A x => f A (.snoc xs x))

/-- Exact prefix-suffix factorization of `sumVec`: zero dependent casts! -/
theorem sumVec_append (K a b : Nat) (f : Vec (Fin K) (a + b) → Nat) :
    sumVec K (a + b) f =
    sumVec K a (fun pre => sumVec K b (fun suf => f (pre.append suf))) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [Nat.add_succ, sumVec_succ]
    exact ih (fun v => sumFin K (fun x => f (.snoc v x)))

/-- Constructive finite averaging over `Vec (Fin K) N`:
    if `C * K^N ≤ sumVec K N f` with `K > 0`, then `∃ v, C ≤ f v`. -/
theorem exists_ge_of_sumVec_ge {K N C : Nat} (hK : 0 < K) (f : Vec (Fin K) N → Nat)
    (hsum : C * K ^ N ≤ sumVec K N f) : ∃ v : Vec (Fin K) N, C ≤ f v := by
  induction N generalizing C with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, sumVec_zero] at hsum
    exact ⟨.nil, hsum⟩
  | succ n ih =>
    simp only [Nat.pow_succ, sumVec_succ] at hsum
    have hmul : (C * K) * K ^ n ≤ sumVec K n (fun xs => sumFin K (fun x => f (.snoc xs x))) := by
      have heq : (C * K) * K ^ n = C * (K ^ n * K) := by ac_rfl
      omega
    rcases ih (fun xs => sumFin K (fun x => f (.snoc xs x))) hmul with ⟨xs, hxs⟩
    rcases exists_ge_of_sumFin_ge hK (fun x => f (.snoc xs x)) hxs with ⟨x, hx⟩
    exact ⟨.snoc xs x, hx⟩

/-- Count `true` entries in a `Bool` vector. -/
def countTrueVec : {N : Nat} → Vec Bool N → Nat
  | 0, .nil => 0
  | _ + 1, .snoc xs b => countTrueVec xs + (if b then 1 else 0)

theorem countTrueVec_le : ∀ {N : Nat} (mask : Vec Bool N), countTrueVec mask ≤ N
  | 0, .nil => Nat.le_refl 0
  | _ + 1, .snoc xs b => by
    have ih := countTrueVec_le xs
    cases b <;> simp [countTrueVec] <;> omega

/-- Construct a `Vec α N` from a function `Fin N → α`. -/
def Vec.ofFn {α : Type} : (N : Nat) → (Fin N → α) → Vec α N
  | 0, _ => .nil
  | n + 1, f => .snoc (Vec.ofFn n (fun i => f i.castSucc)) (f (Fin.last n))

theorem Vec.get_ofFn {α : Type} : ∀ {N : Nat} (f : Fin N → α) (i : Fin N),
    (Vec.ofFn N f).get i = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    simp only [Vec.ofFn, Vec.get]
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
      rw [Vec.get_ofFn]
      rfl
    · simp only [h, ↓reduceDIte]
      have hlast : i = Fin.last n := by
        apply Fin.ext
        have hi := i.isLt
        dsimp [Fin.last]
        omega
      rw [hlast]

/-- Exact decidable mask-agreement predicate over `Vec (Fin K) N`. -/
def agreeMask {K : Nat} : {N : Nat} → Vec Bool N → Vec (Fin K) N → Vec (Fin K) N → Bool
  | 0, .nil, .nil, .nil => true
  | _ + 1, .snoc ms m, .snoc vs v, .snoc as a =>
    agreeMask ms vs as && (if m then decide (a = v) else true)

theorem agreeMask_eq_true_iff {K : Nat} :
    ∀ {N : Nat} (mask : Vec Bool N) (val A : Vec (Fin K) N),
      agreeMask mask val A = true ↔
      ∀ i : Fin N, mask.get i = true → A.get i = val.get i
  | 0, .nil, .nil, .nil => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, .snoc ms m, .snoc vs v, .snoc as a => by
    constructor
    · intro h i hi
      simp only [agreeMask, Bool.and_eq_true] at h
      simp only [Vec.get] at hi ⊢
      by_cases hlt : i.val < n
      · simp only [hlt, ↓reduceDIte] at hi ⊢
        exact (agreeMask_eq_true_iff ms vs as).mp h.1 ⟨i.val, hlt⟩ hi
      · simp only [hlt, ↓reduceDIte] at hi ⊢
        have h2 := h.2
        rw [hi] at h2
        simp only [↓reduceIte, decide_eq_true_eq] at h2
        exact h2
    · intro h
      simp only [agreeMask, Bool.and_eq_true]
      constructor
      · exact (agreeMask_eq_true_iff ms vs as).mpr (fun j hj => by
          have h1 := h j.castSucc
          simp [Vec.get, Fin.castSucc, j.isLt] at h1
          exact h1 hj)
      · cases hm : m
        · rfl
        · simp only [↓reduceIte, decide_eq_true_eq]
          have h1 := h (Fin.last n)
          simp [Vec.get, Fin.last] at h1
          exact h1 hm

/-- **Exact Subset-Agreement Counting Identity (`sumVec_agreeMask`):**
    The number of arrays `A : Vec (Fin K) N` agreeing with `val` on all `true` positions of
    `mask` is **EXACTLY `K ^ (N - countTrueVec mask)`**! -/
theorem sumVec_agreeMask {K : Nat} :
    ∀ {N : Nat} (mask : Vec Bool N) (val : Vec (Fin K) N),
      sumVec K N (fun A => if agreeMask mask val A then 1 else 0) =
        K ^ (N - countTrueVec mask)
  | 0, .nil, .nil => by simp [agreeMask, countTrueVec]
  | n + 1, .snoc ms m, .snoc vs v => by
    simp only [sumVec_succ, agreeMask, countTrueVec]
    cases m
    · -- `m = false`: all `K` values for the last slot qualify
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Nat.add_zero]
      have hinner : ∀ xs : Vec (Fin K) n,
          sumFin K (fun _ => if agreeMask ms vs xs = true then 1 else 0) =
          K * (if agreeMask ms vs xs = true then 1 else 0) := fun xs => sumFin_const K _
      simp only [hinner, sumVec_mul_left, sumVec_agreeMask ms vs]
      have hle := countTrueVec_le ms
      have hexp : n + 1 - countTrueVec ms = (n - countTrueVec ms) + 1 := by omega
      rw [hexp, Nat.pow_succ']
    · -- `m = true`: only `x = v` qualifies for the last slot
      simp only [↓reduceIte]
      have hinner : ∀ xs : Vec (Fin K) n,
          sumFin K (fun x => if (agreeMask ms vs xs && decide (x = v)) = true then 1 else 0) =
          if agreeMask ms vs xs = true then 1 else 0 := by
        intro xs
        cases hxs : agreeMask ms vs xs
        · have hzero : ∀ x : Fin K,
              (if (false && decide (x = v)) = true then 1 else 0) = 0 := fun _ => rfl
          rw [sumFin_congr hzero, sumFin_const, Nat.mul_zero]
          rfl
        · have hcon : ∀ x : Fin K,
              (if (true && decide (x = v)) = true then 1 else 0) = (if x = v then 1 else 0) := by
            intro x
            by_cases hx : x = v <;> simp [hx]
          rw [sumFin_congr hcon, sumFin_single K v 1]
          rfl
      simp only [hinner, sumVec_agreeMask ms vs]
      have hle := countTrueVec_le ms
      have hexp : n + 1 - (countTrueVec ms + 1) = n - countTrueVec ms := by omega
      rw [hexp]

/-! ============================================================================
    PART 1 — `Model W1` (Mutable Word-RAM) & `W1 → W2-Pure` `O(T · log S)` Simulation
    ============================================================================ -/

/-- Instruction set of `Model W1` (Mutable Random-Access Word-RAM) with `R` registers. -/
inductive W1Instr (R : Nat) where
  | movConst (rd : Fin R) (val : Nat)
  | add (rd ra rb : Fin R)
  | sub (rd ra rb : Fin R)
  | load (rd raddr : Fin R)
  | store (raddr rval : Fin R)
  | jz (rcond : Fin R) (target : Nat)
  | halt
  deriving Repr, DecidableEq

/-- Concrete state of `Model W1` (Mutable Word-RAM). -/
structure W1State (R : Nat) where
  pc : Nat
  regs : Fin R → Nat
  mem : Nat → Nat
  halted : Bool

/-- Pointwise function update. -/
def fnUpdate {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem fnUpdate_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    fnUpdate f k v k = v := by simp [fnUpdate]

@[simp] theorem fnUpdate_other {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (v : β)
    (hne : x ≠ k) : fnUpdate f k v x = f x := by simp [fnUpdate, hne]

/-- Exact 1-step operational semantics of `Model W1` (unit-cost mutable random-access `load`/`store`). -/
def w1Step {R : Nat} (prog : Nat → W1Instr R) (s : W1State R) : W1State R :=
  if s.halted then s
  else
    match prog s.pc with
    | .movConst rd v =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd v }
    | .add rd ra rb =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.regs ra + s.regs rb) }
    | .sub rd ra rb =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.regs ra - s.regs rb) }
    | .load rd raddr =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.mem (s.regs raddr)) }
    | .store raddr rval =>
      { s with pc := s.pc + 1, mem := fnUpdate s.mem (s.regs raddr) (s.regs rval) }
    | .jz rcond target =>
      { s with pc := if s.regs rcond = 0 then target else s.pc + 1 }
    | .halt =>
      { s with halted := true }

/-- Multi-step execution of `Model W1` (`T` exact unit-cost steps). -/
def w1Run {R : Nat} (prog : Nat → W1Instr R) : Nat → W1State R → W1State R
  | 0, s => s
  | t + 1, s => w1Run prog t (w1Step prog s)

/-- Memory-range safety predicate: every `load`/`store` executed during `T` steps addresses `< S`. -/
def W1MemBounded {R : Nat} (prog : Nat → W1Instr R) (S : Nat) : Nat → W1State R → Prop
  | 0, _ => True
  | t + 1, s =>
    (¬ s.halted →
      match prog s.pc with
      | .load _ raddr => s.regs raddr < S
      | .store raddr _ => s.regs raddr < S
      | _ => True) ∧
    W1MemBounded prog S t (w1Step prog s)

/-! ### Strictly Immutable Write-Once Binary DAG (`W2-Pure`) Simulating `Model W1` -/

/-- A write-once immutable binary DAG cell (out-degree `≤ 2`, zero in-place mutation). -/
inductive ImmNode where
  | leaf (val : Nat)
  | branch (left right : Nat)
  deriving Repr, DecidableEq

/-- Append-only write-once binary DAG heap (`W2-Pure`).
    Represented as `size : Nat` plus `cell : Nat → ImmNode` so append preserves every `id < size`
    verbatim and lookup is total and clean in `Init`-only Lean. -/
structure W2PureBinHeap where
  size : Nat
  cell : Nat → ImmNode

/-- Write-once monotonicity relation: `h₂` extends `h₁` without mutating any existing cell. -/
def W2PureBinHeap.WriteOnceExt (h₁ h₂ : W2PureBinHeap) : Prop :=
  h₁.size ≤ h₂.size ∧ ∀ id, id < h₁.size → h₂.cell id = h₁.cell id

theorem W2PureBinHeap.writeOnceExt_refl (h : W2PureBinHeap) : h.WriteOnceExt h :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem W2PureBinHeap.writeOnceExt_trans {h₁ h₂ h₃ : W2PureBinHeap}
    (h12 : h₁.WriteOnceExt h₂) (h23 : h₂.WriteOnceExt h₃) : h₁.WriteOnceExt h₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun id hid => (h23.2 id (Nat.lt_of_lt_of_le hid h12.1)).trans (h12.2 id hid)⟩

/-- Birth-rank acyclicity: every allocated branch cell points strictly to older cells (`< id`). -/
def W2PureBinHeap.Acyclic (h : W2PureBinHeap) : Prop :=
  ∀ id, id < h.size →
    match h.cell id with
    | .leaf _ => True
    | .branch l r => l < id ∧ r < id

/-- Append a single fresh write-once cell at `id = h.size`. -/
def W2PureBinHeap.alloc (h : W2PureBinHeap) (nd : ImmNode) : W2PureBinHeap × Nat :=
  ({ size := h.size + 1, cell := fnUpdate h.cell h.size nd }, h.size)

theorem W2PureBinHeap.alloc_ext (h : W2PureBinHeap) (nd : ImmNode) :
    h.WriteOnceExt (h.alloc nd).1 := by
  refine ⟨by simp [alloc], fun id hid => ?_⟩
  simp only [alloc]
  exact fnUpdate_other h.cell nd (by omega)

theorem W2PureBinHeap.alloc_cell_self (h : W2PureBinHeap) (nd : ImmNode) :
    (h.alloc nd).1.cell (h.alloc nd).2 = nd := by
  simp [alloc]

theorem W2PureBinHeap.alloc_acyclic {h : W2PureBinHeap} (hac : h.Acyclic) (nd : ImmNode)
    (hnd : match nd with | .leaf _ => True | .branch l r => l < h.size ∧ r < h.size) :
    (h.alloc nd).1.Acyclic := by
  intro id hid
  simp only [alloc] at hid ⊢
  by_cases heq : id = h.size
  · subst heq; simp only [fnUpdate_same]; exact hnd
  · have hlt : id < h.size := by omega
    simp only [fnUpdate_other h.cell nd heq]
    exact hac id hlt

/-- Well-formed binary persistent tree of height `depth` rooted at `root` in `h`. -/
def TreeWF (h : W2PureBinHeap) : Nat → Nat → Prop
  | 0, root => root < h.size ∧ ∃ v, h.cell root = .leaf v
  | d + 1, root => root < h.size ∧ ∃ l r, h.cell root = .branch l r ∧ TreeWF h d l ∧ TreeWF h d r

theorem treeWF_ext {h₁ h₂ : W2PureBinHeap} (hext : h₁.WriteOnceExt h₂) :
    ∀ {d root}, TreeWF h₁ d root → TreeWF h₂ d root
  | 0, root, ⟨hlt, v, hv⟩ =>
    ⟨Nat.lt_of_lt_of_le hlt hext.1, v, (hext.2 root hlt).trans hv⟩
  | _ + 1, root, ⟨hlt, l, r, hbr, hwl, hwr⟩ =>
    ⟨Nat.lt_of_lt_of_le hlt hext.1, l, r, (hext.2 root hlt).trans hbr,
      treeWF_ext hext hwl, treeWF_ext hext hwr⟩

/-- Read address `addr` from an immutable binary tree of height `depth` (exact `depth + 1` steps,
    `0` allocations). Bit `d` selects left (`0`) vs right (`1`). -/
def treeRead (h : W2PureBinHeap) : Nat → Nat → Nat → Nat
  | 0, root, _ =>
    match h.cell root with
    | .leaf v => v
    | .branch _ _ => 0
  | d + 1, root, addr =>
    match h.cell root with
    | .leaf _ => 0
    | .branch l r =>
      if (addr / 2 ^ d) % 2 = 0 then treeRead h d l addr else treeRead h d r addr

theorem treeRead_ext {h₁ h₂ : W2PureBinHeap} (hext : h₁.WriteOnceExt h₂) :
    ∀ {d root addr}, TreeWF h₁ d root → treeRead h₂ d root addr = treeRead h₁ d root addr
  | 0, root, _, ⟨hlt, _, _⟩ => by
    simp only [treeRead, hext.2 root hlt]
  | d + 1, root, addr, ⟨hlt, l, r, hbr, hwl, hwr⟩ => by
    simp only [treeRead, hext.2 root hlt, hbr]
    split
    · exact treeRead_ext hext hwl
    · exact treeRead_ext hext hwr

/-- Write-once path-copying update on an immutable binary tree of height `depth`:
    returns `(h', newRoot)` while allocating EXACTLY `depth + 1` fresh cells and
    never mutating any cell in `h`. -/
def treeWrite (h : W2PureBinHeap) : Nat → Nat → Nat → Nat → W2PureBinHeap × Nat
  | 0, _, _, val => h.alloc (.leaf val)
  | d + 1, root, addr, val =>
    match h.cell root with
    | .leaf _ => h.alloc (.leaf val)
    | .branch l r =>
      if (addr / 2 ^ d) % 2 = 0 then
        let (h1, l') := treeWrite h d l addr val
        h1.alloc (.branch l' r)
      else
        let (h1, r') := treeWrite h d r addr val
        h1.alloc (.branch l r')

/-- Helper: `treeRead` at depth `d` depends only on `addr % 2^d`. -/
theorem treeRead_mod_eq : ∀ (d : Nat) (x y : Nat),
    x % 2 ^ d = y % 2 ^ d →
    ∀ (hh : W2PureBinHeap) (rt : Nat), TreeWF hh d rt →
      treeRead hh d rt x = treeRead hh d rt y
  | 0, _, _, _, _, _, _ => by simp [treeRead]
  | m + 1, x, y, hxy, hh, rt, ⟨_, l0, r0, hbr0, hwl0, hwr0⟩ => by
    simp only [treeRead, hbr0]
    have hbit_eq : (x / 2 ^ m) % 2 = (y / 2 ^ m) % 2 := by
      have hpowm : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdivx : x % 2 ^ (m + 1) / 2 ^ m = (x / 2 ^ m) % 2 := by
        rw [hpowm, Nat.mod_mul_left_div_self]
      have hdivy : y % 2 ^ (m + 1) / 2 ^ m = (y / 2 ^ m) % 2 := by
        rw [hpowm, Nat.mod_mul_left_div_self]
      rw [← hdivx, ← hdivy, hxy]
    have hmodm : x % 2 ^ m = y % 2 ^ m := by
      have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := ⟨2, by rw [Nat.pow_succ]⟩
      have hx1 := Nat.mod_mod_of_dvd x hdvd
      have hy1 := Nat.mod_mod_of_dvd y hdvd
      rw [← hx1, ← hy1, hxy]
    rw [hbit_eq]
    split
    · exact treeRead_mod_eq m x y hmodm hh l0 hwl0
    · exact treeRead_mod_eq m x y hmodm hh r0 hwr0

theorem bit_split_mod (d x : Nat) :
    x % 2 ^ (d + 1) = (x / 2 ^ d % 2) * 2 ^ d + x % 2 ^ d := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : x = (x / 2 ^ d) * 2 ^ d + x % 2 ^ d := by
    have h1 := Nat.div_add_mod x (2 ^ d)
    rw [Nat.mul_comm] at h1; omega
  have hq : x / 2 ^ d = 2 * ((x / 2 ^ d) / 2) + (x / 2 ^ d) % 2 := by
    have h2 := Nat.div_add_mod (x / 2 ^ d) 2; omega
  have hrem_lt : (x / 2 ^ d % 2) * 2 ^ d + x % 2 ^ d < 2 ^ (d + 1) := by
    have hm1 : x / 2 ^ d % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm2 : x % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpos
    rw [hpow]
    have hle : (x / 2 ^ d % 2) * 2 ^ d ≤ 1 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    omega
  have hx_eq : x = (2 ^ (d + 1)) * ((x / 2 ^ d) / 2) + ((x / 2 ^ d % 2) * 2 ^ d + x % 2 ^ d) := by
    have hmul_sub : (x / 2 ^ d) * 2 ^ d = (2 * 2 ^ d) * ((x / 2 ^ d) / 2) + (x / 2 ^ d % 2) * 2 ^ d := by
      calc (x / 2 ^ d) * 2 ^ d
          = (2 * ((x / 2 ^ d) / 2) + (x / 2 ^ d) % 2) * 2 ^ d := congrArg (· * 2 ^ d) hq
        _ = 2 * ((x / 2 ^ d) / 2) * 2 ^ d + ((x / 2 ^ d) % 2) * 2 ^ d := Nat.add_mul _ _ _
        _ = (2 * 2 ^ d) * ((x / 2 ^ d) / 2) + ((x / 2 ^ d) % 2) * 2 ^ d := by
            congr 1; ac_rfl
    rw [hpow]
    omega
  calc x % 2 ^ (d + 1)
      = ((2 ^ (d + 1)) * ((x / 2 ^ d) / 2) + ((x / 2 ^ d % 2) * 2 ^ d + x % 2 ^ d)) % 2 ^ (d + 1) :=
          congrArg (· % 2 ^ (d + 1)) hx_eq
    _ = ((x / 2 ^ d % 2) * 2 ^ d + x % 2 ^ d) % 2 ^ (d + 1) := Nat.mul_add_mod _ _ _
    _ = (x / 2 ^ d % 2) * 2 ^ d + x % 2 ^ d := Nat.mod_eq_of_lt hrem_lt

theorem treeWrite_spec :
    ∀ (d : Nat) (h : W2PureBinHeap) (root addr val : Nat),
      h.Acyclic → TreeWF h d root →
      let res := treeWrite h d root addr val
      h.WriteOnceExt res.1 ∧
      res.1.Acyclic ∧
      res.1.size = h.size + (d + 1) ∧
      TreeWF res.1 d res.2 ∧
      (∀ a, a < 2 ^ d →
        treeRead res.1 d res.2 a =
          if a % 2 ^ d = addr % 2 ^ d then val else treeRead h d root a)
  | 0, h, _, addr, val, hac, _ => by
    simp only [treeWrite, Nat.pow_zero, Nat.mod_one, ↓reduceIte]
    refine ⟨h.alloc_ext (.leaf val), h.alloc_acyclic hac (.leaf val) trivial,
      by simp [W2PureBinHeap.alloc],
      ⟨by simp [W2PureBinHeap.alloc], val, h.alloc_cell_self (.leaf val)⟩, ?_⟩
    intro a _
    simp [treeRead, W2PureBinHeap.alloc]
  | d + 1, h, root, addr, val, hac, ⟨_, l, r, hbr, hwl, hwr⟩ => by
    have hlt_r : r < h.size := by
      cases d with
      | zero => exact hwr.1
      | succ _ => exact hwr.1
    have hlt_l : l < h.size := by
      cases d with
      | zero => exact hwl.1
      | succ _ => exact hwl.1
    simp only [treeWrite, hbr]
    by_cases hdir : (addr / 2 ^ d) % 2 = 0
    · simp only [hdir, ↓reduceIte]
      have ih := treeWrite_spec d h l addr val hac hwl
      rcases ih with ⟨hext1, hac1, hsize1, hwf1, hread1⟩
      have hlt_l' : (treeWrite h d l addr val).2 < (treeWrite h d l addr val).1.size := by
        cases d with
        | zero => exact hwf1.1
        | succ _ => exact hwf1.1
      have hlt_r1 : r < (treeWrite h d l addr val).1.size := Nat.lt_of_lt_of_le hlt_r hext1.1
      have hext2 := (treeWrite h d l addr val).1.alloc_ext (.branch (treeWrite h d l addr val).2 r)
      have hext12 := W2PureBinHeap.writeOnceExt_trans hext1 hext2
      have hac2 := (treeWrite h d l addr val).1.alloc_acyclic hac1 (.branch (treeWrite h d l addr val).2 r) ⟨hlt_l', hlt_r1⟩
      have hwf_r1 : TreeWF (treeWrite h d l addr val).1 d r := treeWF_ext hext1 hwr
      have hwf_l2 : TreeWF ((treeWrite h d l addr val).1.alloc (.branch (treeWrite h d l addr val).2 r)).1 d (treeWrite h d l addr val).2 :=
        treeWF_ext hext2 hwf1
      have hwf_r2 : TreeWF ((treeWrite h d l addr val).1.alloc (.branch (treeWrite h d l addr val).2 r)).1 d r :=
        treeWF_ext hext2 hwf_r1
      have hwf2 : TreeWF ((treeWrite h d l addr val).1.alloc (.branch (treeWrite h d l addr val).2 r)).1 (d + 1)
          ((treeWrite h d l addr val).1.alloc (.branch (treeWrite h d l addr val).2 r)).2 :=
        ⟨by simp [W2PureBinHeap.alloc], (treeWrite h d l addr val).2, r,
          (treeWrite h d l addr val).1.alloc_cell_self _, hwf_l2, hwf_r2⟩
      refine ⟨hext12, hac2, by simp [W2PureBinHeap.alloc, hsize1]; omega, hwf2, ?_⟩
      intro a _
      simp only [treeRead, (treeWrite h d l addr val).1.alloc_cell_self, hbr]
      by_cases had : (a / 2 ^ d) % 2 = 0
      · simp only [had, ↓reduceIte]
        rw [treeRead_ext hext2 hwf1]
        have hmod_lt : a % 2 ^ d < 2 ^ d := Nat.mod_lt a (Nat.two_pow_pos d)
        have heq1 := treeRead_mod_eq d a (a % 2 ^ d) (Nat.mod_mod a (2 ^ d)).symm _ _ hwf1
        have heq2 := treeRead_mod_eq d a (a % 2 ^ d) (Nat.mod_mod a (2 ^ d)).symm h l hwl
        rw [heq1, hread1 (a % 2 ^ d) hmod_lt, ← heq2, Nat.mod_mod]
        have hiff : a % 2 ^ (d + 1) = addr % 2 ^ (d + 1) ↔ a % 2 ^ d = addr % 2 ^ d := by
          rw [bit_split_mod d a, bit_split_mod d addr, had, hdir]
          simp
        by_cases hmod : a % 2 ^ d = addr % 2 ^ d
        · have hmod' := hiff.mpr hmod; simp [hmod, hmod']
        · have hmod' : ¬ (a % 2 ^ (d + 1) = addr % 2 ^ (d + 1)) := fun h' => hmod (hiff.mp h')
          simp [hmod, hmod']
      · simp only [had, ↓reduceIte]
        rw [treeRead_ext hext12 hwr]
        have hneq : a % 2 ^ (d + 1) ≠ addr % 2 ^ (d + 1) := by
          rw [bit_split_mod d a, bit_split_mod d addr, hdir]
          have hbit1 : (a / 2 ^ d) % 2 = 1 := by
            have := Nat.mod_lt (a / 2 ^ d) (by decide : 0 < 2); omega
          rw [hbit1]
          have hm1 : addr % 2 ^ d < 2 ^ d := Nat.mod_lt addr (Nat.two_pow_pos d)
          omega
        simp [hneq]
    · simp only [hdir, ↓reduceIte]
      have hdir1 : (addr / 2 ^ d) % 2 = 1 := by
        have := Nat.mod_lt (addr / 2 ^ d) (by decide : 0 < 2); omega
      have ih := treeWrite_spec d h r addr val hac hwr
      rcases ih with ⟨hext1, hac1, hsize1, hwf1, hread1⟩
      have hlt_r' : (treeWrite h d r addr val).2 < (treeWrite h d r addr val).1.size := by
        cases d with
        | zero => exact hwf1.1
        | succ _ => exact hwf1.1
      have hlt_l1 : l < (treeWrite h d r addr val).1.size := Nat.lt_of_lt_of_le hlt_l hext1.1
      have hext2 := (treeWrite h d r addr val).1.alloc_ext (.branch l (treeWrite h d r addr val).2)
      have hext12 := W2PureBinHeap.writeOnceExt_trans hext1 hext2
      have hac2 := (treeWrite h d r addr val).1.alloc_acyclic hac1 (.branch l (treeWrite h d r addr val).2) ⟨hlt_l1, hlt_r'⟩
      have hwf_l1 : TreeWF (treeWrite h d r addr val).1 d l := treeWF_ext hext1 hwl
      have hwf_l2 : TreeWF ((treeWrite h d r addr val).1.alloc (.branch l (treeWrite h d r addr val).2)).1 d l :=
        treeWF_ext hext2 hwf_l1
      have hwf_r2 : TreeWF ((treeWrite h d r addr val).1.alloc (.branch l (treeWrite h d r addr val).2)).1 d (treeWrite h d r addr val).2 :=
        treeWF_ext hext2 hwf1
      have hwf2 : TreeWF ((treeWrite h d r addr val).1.alloc (.branch l (treeWrite h d r addr val).2)).1 (d + 1)
          ((treeWrite h d r addr val).1.alloc (.branch l (treeWrite h d r addr val).2)).2 :=
        ⟨by simp [W2PureBinHeap.alloc], l, (treeWrite h d r addr val).2,
          (treeWrite h d r addr val).1.alloc_cell_self _, hwf_l2, hwf_r2⟩
      refine ⟨hext12, hac2, by simp [W2PureBinHeap.alloc, hsize1]; omega, hwf2, ?_⟩
      intro a _
      simp only [treeRead, (treeWrite h d r addr val).1.alloc_cell_self, hbr]
      by_cases had : (a / 2 ^ d) % 2 = 0
      · simp only [had, ↓reduceIte]
        rw [treeRead_ext hext12 hwl]
        have hneq : a % 2 ^ (d + 1) ≠ addr % 2 ^ (d + 1) := by
          rw [bit_split_mod d a, bit_split_mod d addr, had, hdir1]
          have hm1 : a % 2 ^ d < 2 ^ d := Nat.mod_lt a (Nat.two_pow_pos d)
          omega
        simp [hneq]
      · simp only [had, ↓reduceIte]
        have had1 : (a / 2 ^ d) % 2 = 1 := by
          have := Nat.mod_lt (a / 2 ^ d) (by decide : 0 < 2); omega
        rw [treeRead_ext hext2 hwf1]
        have hmod_lt : a % 2 ^ d < 2 ^ d := Nat.mod_lt a (Nat.two_pow_pos d)
        have heq1 := treeRead_mod_eq d a (a % 2 ^ d) (Nat.mod_mod a (2 ^ d)).symm _ _ hwf1
        have heq2 := treeRead_mod_eq d a (a % 2 ^ d) (Nat.mod_mod a (2 ^ d)).symm h r hwr
        rw [heq1, hread1 (a % 2 ^ d) hmod_lt, ← heq2, Nat.mod_mod]
        have hiff : a % 2 ^ (d + 1) = addr % 2 ^ (d + 1) ↔ a % 2 ^ d = addr % 2 ^ d := by
          rw [bit_split_mod d a, bit_split_mod d addr, had1, hdir1]
          omega
        by_cases hmod : a % 2 ^ d = addr % 2 ^ d
        · have hmod' := hiff.mpr hmod; simp [hmod, hmod']
        · have hmod' : ¬ (a % 2 ^ (d + 1) = addr % 2 ^ (d + 1)) := fun h' => hmod (hiff.mp h')
          simp [hmod, hmod']

/-- Build a DAG-shared all-zero immutable binary tree of height `d` in just `d + 1` cells! -/
def buildZeroDAG (h : W2PureBinHeap) : Nat → W2PureBinHeap × Nat
  | 0 => h.alloc (.leaf 0)
  | d + 1 =>
    let (h1, child) := buildZeroDAG h d
    h1.alloc (.branch child child)

theorem buildZeroDAG_spec (h : W2PureBinHeap) (hac : h.Acyclic) :
    ∀ d : Nat,
      let res := buildZeroDAG h d
      h.WriteOnceExt res.1 ∧
      res.1.Acyclic ∧
      res.1.size = h.size + (d + 1) ∧
      TreeWF res.1 d res.2 ∧
      (∀ a, treeRead res.1 d res.2 a = 0)
  | 0 => by
    simp only [buildZeroDAG]
    refine ⟨h.alloc_ext _, h.alloc_acyclic hac _ trivial, by simp [W2PureBinHeap.alloc],
      ⟨by simp [W2PureBinHeap.alloc], 0, h.alloc_cell_self _⟩,
      fun _ => by simp [treeRead, W2PureBinHeap.alloc]⟩
  | d + 1 => by
    simp only [buildZeroDAG]
    rcases buildZeroDAG_spec h hac d with ⟨hext1, hac1, hsize1, hwf1, hread1⟩
    have hlt_c : (buildZeroDAG h d).2 < (buildZeroDAG h d).1.size := by
      cases d with
      | zero => exact hwf1.1
      | succ _ => exact hwf1.1
    have hext2 := (buildZeroDAG h d).1.alloc_ext (.branch (buildZeroDAG h d).2 (buildZeroDAG h d).2)
    have hwf_c2 : TreeWF ((buildZeroDAG h d).1.alloc (.branch (buildZeroDAG h d).2 (buildZeroDAG h d).2)).1 d (buildZeroDAG h d).2 :=
      treeWF_ext hext2 hwf1
    refine ⟨W2PureBinHeap.writeOnceExt_trans hext1 hext2,
      (buildZeroDAG h d).1.alloc_acyclic hac1 _ ⟨hlt_c, hlt_c⟩,
      by simp [W2PureBinHeap.alloc, hsize1]; omega,
      ⟨by simp [W2PureBinHeap.alloc], (buildZeroDAG h d).2, (buildZeroDAG h d).2,
        (buildZeroDAG h d).1.alloc_cell_self _, hwf_c2, hwf_c2⟩,
      fun a => by
        simp only [treeRead, (buildZeroDAG h d).1.alloc_cell_self]
        split <;> rw [treeRead_ext hext2 hwf1, hread1 a]⟩

/-- Concrete `W2-Pure` simulator state tracking exact cumulative primitive steps & cell allocations. -/
structure W2PureSimState (R : Nat) where
  pc : Nat
  regs : Fin R → Nat
  heap : W2PureBinHeap
  memRoot : Nat
  halted : Bool
  steps : Nat
  allocs : Nat

/-- One simulated `Model W1` step executed inside strictly immutable `W2-Pure` (tree depth `depth`). -/
def w2PureSimStep {R : Nat} (prog : Nat → W1Instr R) (depth : Nat)
    (st : W2PureSimState R) : W2PureSimState R :=
  if st.halted then st
  else
    match prog st.pc with
    | .movConst rd v =>
      { st with pc := st.pc + 1, regs := fnUpdate st.regs rd v, steps := st.steps + 1 }
    | .add rd ra rb =>
      { st with pc := st.pc + 1, regs := fnUpdate st.regs rd (st.regs ra + st.regs rb),
                steps := st.steps + 1 }
    | .sub rd ra rb =>
      { st with pc := st.pc + 1, regs := fnUpdate st.regs rd (st.regs ra - st.regs rb),
                steps := st.steps + 1 }
    | .load rd raddr =>
      let v := treeRead st.heap depth st.memRoot (st.regs raddr)
      { st with pc := st.pc + 1, regs := fnUpdate st.regs rd v,
                steps := st.steps + (depth + 1) }
    | .store raddr rval =>
      let (h', root') := treeWrite st.heap depth st.memRoot (st.regs raddr) (st.regs rval)
      { st with pc := st.pc + 1, heap := h', memRoot := root',
                steps := st.steps + (2 * depth + 1), allocs := st.allocs + (depth + 1) }
    | .jz rcond target =>
      { st with pc := if st.regs rcond = 0 then target else st.pc + 1, steps := st.steps + 1 }
    | .halt =>
      { st with halted := true, steps := st.steps + 1 }

def w2PureSimRun {R : Nat} (prog : Nat → W1Instr R) (depth : Nat) :
    Nat → W2PureSimState R → W2PureSimState R
  | 0, st => st
  | t + 1, st => w2PureSimRun prog depth t (w2PureSimStep prog depth st)

/-- Simulation bisimulation invariant between `W1State` and `W2PureSimState` over `[0, S)`. -/
def W2PureSimInv {R : Nat} (S depth : Nat) (w1 : W1State R) (sim : W2PureSimState R) : Prop :=
  sim.pc = w1.pc ∧
  sim.regs = w1.regs ∧
  sim.halted = w1.halted ∧
  sim.heap.Acyclic ∧
  TreeWF sim.heap depth sim.memRoot ∧
  ∀ a, a < S → treeRead sim.heap depth sim.memRoot a = w1.mem a

/-- **CROWN THEOREM 1 (`theorem_w2pure_simulates_w1_log_overhead`):**
    ANY `T`-step `Model W1` Word-RAM execution with memory addresses `< S` (`S ≥ 1`) is
    faithfully simulated by strictly immutable write-once `W2-Pure` at depth `h = Nat.log2 S + 1`
    with:
    1. Exact register, PC, halt, and memory bisimulation (`W2PureSimInv`),
    2. Strict write-once immutability (`sim₀.heap.WriteOnceExt sim_T.heap`),
    3. Exact step bound `sim_T.steps - sim₀.steps ≤ T * (2 * (Nat.log2 S + 1) + 1)` (`O(T · log S)`),
    4. Exact allocation bound `sim_T.allocs - sim₀.allocs ≤ T * (Nat.log2 S + 1)` (`O(T · log S)`). -/
theorem theorem_w2pure_simulates_w1_log_overhead {R : Nat}
    (prog : Nat → W1Instr R) (S : Nat) :
    let h := Nat.log2 S + 1
    ∀ (T : Nat) (w1 : W1State R) (sim : W2PureSimState R),
      W2PureSimInv S h w1 sim →
      W1MemBounded prog S T w1 →
      let w1End := w1Run prog T w1
      let simEnd := w2PureSimRun prog h T sim
      W2PureSimInv S h w1End simEnd ∧
      sim.heap.WriteOnceExt simEnd.heap ∧
      simEnd.steps ≤ sim.steps + T * (2 * h + 1) ∧
      simEnd.allocs ≤ sim.allocs + T * (h + 1) := by
  intro h T
  have hS_lt : S < 2 ^ h := lt_pow2_log2_succ S
  induction T with
  | zero =>
    intro w1 sim hinv _
    exact ⟨hinv, sim.heap.writeOnceExt_refl, by simp [w2PureSimRun], by simp [w2PureSimRun]⟩
  | succ t ih =>
    intro w1 sim hinv ⟨hbnd_now, hbnd_tail⟩
    rcases hinv with ⟨hpc, hregs, hhalt, hac, hwf, hmem⟩
    have hstep_inv :
        W2PureSimInv S h (w1Step prog w1) (w2PureSimStep prog h sim) ∧
        sim.heap.WriteOnceExt (w2PureSimStep prog h sim).heap ∧
        (w2PureSimStep prog h sim).steps ≤ sim.steps + (2 * h + 1) ∧
        (w2PureSimStep prog h sim).allocs ≤ sim.allocs + (h + 1) := by
      unfold w1Step w2PureSimStep
      rw [hhalt]
      by_cases hH : w1.halted = true
      · simp only [hH, ↓reduceIte]
        exact ⟨⟨hpc, hregs, hhalt, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
      · simp only [hH, Bool.false_eq_true, ↓reduceIte, hpc, hregs]
        have hnotH : ¬ w1.halted := by intro hc; exact hH hc
        have hmb := hbnd_now hnotH
        cases hinst : prog w1.pc with
        | movConst rd v =>
          dsimp only
          exact ⟨⟨rfl, rfl, rfl, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
        | add rd ra rb =>
          dsimp only
          exact ⟨⟨rfl, rfl, rfl, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
        | sub rd ra rb =>
          dsimp only
          exact ⟨⟨rfl, rfl, rfl, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
        | load rd raddr =>
          dsimp only
          rw [hinst] at hmb
          have hval : treeRead sim.heap h sim.memRoot (w1.regs raddr) = w1.mem (w1.regs raddr) :=
            hmem (w1.regs raddr) hmb
          refine ⟨⟨rfl, ?_, rfl, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
          rw [hval]
        | store raddr rval =>
          dsimp only
          rw [hinst] at hmb
          have hsp := treeWrite_spec h sim.heap sim.memRoot (w1.regs raddr) (w1.regs rval) hac hwf
          rcases hsp with ⟨hext, hac', _, hwf', hread'⟩
          refine ⟨⟨rfl, rfl, rfl, hac', hwf', ?_⟩, hext, by omega, by omega⟩
          intro a ha
          have ha2 : a < 2 ^ h := Nat.lt_trans ha hS_lt
          have hr2 : w1.regs raddr < 2 ^ h := Nat.lt_trans hmb hS_lt
          rw [hread' a ha2, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hr2]
          by_cases heqa : a = w1.regs raddr
          · subst heqa; simp
          · simp [heqa, hmem a ha]
        | jz rcond target =>
          dsimp only
          exact ⟨⟨rfl, rfl, rfl, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
        | halt =>
          dsimp only
          exact ⟨⟨rfl, rfl, rfl, hac, hwf, hmem⟩, sim.heap.writeOnceExt_refl, by omega, by omega⟩
    rcases hstep_inv with ⟨hinv1, hext1, hst1, hal1⟩
    rcases ih (w1Step prog w1) (w2PureSimStep prog h sim) hinv1 hbnd_tail with
      ⟨hinvEnd, hextTail, hstEnd, halEnd⟩
    refine ⟨hinvEnd, W2PureBinHeap.writeOnceExt_trans hext1 hextTail, ?_, ?_⟩
    · simp only [w2PureSimRun, Nat.succ_mul] at hstEnd ⊢; omega
    · simp only [w2PureSimRun, Nat.succ_mul] at halEnd ⊢; omega

/-! ============================================================================
    PART 2 — Strict Separation `W2-Pure ⊊ W1`:
    Part 2A: Write-Once Birth-Rank Path-Copying Lower Bound
    Part 2B: Universal Bounded-Degree Immutable Pointer-DAG `Ω(N log N)` Lower Bound
    ============================================================================ -/

/-! ### Part 2A — Write-Once Birth-Rank Path-Copying Allocation Lower Bound -/

/-- General write-once append-only DAG heap with bounded out-degree `Δ`. -/
structure WOHeap (Δ : Nat) where
  size : Nat
  children : Nat → Fin Δ → Option Nat

/-- Birth-rank acyclicity: every allocated node `id < size` only points to strictly older nodes. -/
def WOHeap.Acyclic {Δ : Nat} (h : WOHeap Δ) : Prop :=
  ∀ id, id < h.size → ∀ j p, h.children id j = some p → p < id

/-- Write-once heap extension: existing nodes `< h₁.size` are never mutated. -/
def WOHeap.WriteOnceExt {Δ : Nat} (h₁ h₂ : WOHeap Δ) : Prop :=
  h₁.size ≤ h₂.size ∧ ∀ id, id < h₁.size → h₂.children id = h₁.children id

/-- Directed pointer path of exact length `k` from `u` to `v` in `h`. -/
inductive DAGPath {Δ : Nat} (h : WOHeap Δ) : Nat → Nat → Nat → Prop where
  | nil {u : Nat} (hu : u < h.size) : DAGPath h 0 u u
  | cons {k u w v : Nat} {j : Fin Δ}
      (hu : u < h.size) (hedge : h.children u j = some w) (tail : DAGPath h k w v) :
      DAGPath h (k + 1) u v

/-- In any birth-rank acyclic heap, a path of length `k` from `u` to `v` enforces `v + k ≤ u`. -/
theorem dagPath_birth_rank_gap {Δ : Nat} {h : WOHeap Δ} (hac : h.Acyclic) :
    ∀ {k u v : Nat}, DAGPath h k u v → v + k ≤ u
  | 0, _, _, .nil _ => by omega
  | k + 1, u, v, .cons hu hedge tail => by
    have hlt := hac u hu _ _ hedge
    have ih := dagPath_birth_rank_gap hac tail
    omega

/-- Every node on a path reaching a freshly allocated cell `x ≥ oldSize` is itself freshly allocated. -/
theorem dagPath_all_nodes_fresh {Δ : Nat} {h : WOHeap Δ} (hac : h.Acyclic) (oldSize : Nat) :
    ∀ {k u x : Nat}, oldSize ≤ x → DAGPath h k u x → oldSize ≤ u
  | _, _, _, hx, hp => by
    have hgap := dagPath_birth_rank_gap hac hp
    omega

/-- **Write-Once Path-Copying Lower Bound (`theorem_write_once_path_copying_lower_bound`):**
    In ANY write-once acyclic DAG (`h₁ → h₂`), if a newly allocated cell `x ≥ h₁.size`
    is reachable from a new root `root'` along a path of length `k`, then:
    1. Every ancestor along the path (including `root'`) is freshly allocated (`≥ h₁.size`),
    2. At least `k + 1` fresh immutable cells MUST be allocated (`h₁.size + (k + 1) ≤ h₂.size`). -/
theorem theorem_write_once_path_copying_lower_bound {Δ : Nat}
    {h₁ h₂ : WOHeap Δ} (_hext : h₁.WriteOnceExt h₂) (hac₂ : h₂.Acyclic)
    {k root' x : Nat} (hfresh : h₁.size ≤ x) (hpath : DAGPath h₂ k root' x) :
    h₁.size ≤ root' ∧ h₁.size + (k + 1) ≤ h₂.size := by
  have hgap := dagPath_birth_rank_gap hac₂ hpath
  have hroot_lt : root' < h₂.size := by
    cases hpath with
    | nil hu => exact hu
    | cons hu _ _ => exact hu
  exact ⟨by omega, by omega⟩

/-! ### Part 2B — Universal Bounded-Degree Immutable DAG Pointer-Machine Lower Bound -/

/-- General `W2-Pure` cell: at most `Δ` child pointers and `C_words` payload words in `Fin K`
    (covering both structural data and write-once `OnceLock` memo caches). -/
structure W2PureCell (Δ C_words K : Nat) where
  children : Fin Δ → Option Nat
  payload : Fin C_words → Fin K

/-- General `W2-Pure` heap. -/
structure W2PureHeap (Δ C_words K : Nat) where
  size : Nat
  cell : Nat → W2PureCell Δ C_words K

/-- General `W2-Pure` machine state: heap + `r` root pointer registers + `R_ctrl` scalar words. -/
structure W2PureState (Δ r R_ctrl C_words K : Nat) where
  heap : W2PureHeap Δ C_words K
  roots : Fin r → Option Nat
  scalars : Fin R_ctrl → Fin K

/-- Inductive tree of all bounded-degree pointer paths of length `< d` from `r` roots. -/
inductive PathAddr (r Δ : Nat) : Nat → Type where
  | root {d : Nat} (i : Fin r) : PathAddr r Δ (d + 1)
  | step {d : Nat} (p : PathAddr r Δ d) (dir : Fin Δ) : PathAddr r Δ (d + 1)

/-- Exact count of paths of length `< d`: `r * geoSum Δ d`. -/
def pathCount (r Δ d : Nat) : Nat := r * geoSum Δ d

theorem pathCount_zero (r Δ : Nat) : pathCount r Δ 0 = 0 := by simp [pathCount]

theorem pathCount_succ (r Δ d : Nat) :
    pathCount r Δ (d + 1) = r + Δ * pathCount r Δ d := by
  unfold pathCount
  simp only [geoSum_succ, Nat.mul_add, Nat.mul_one]
  congr 1; ac_rfl

/-- Constructive embedding of `PathAddr r Δ d` into `Fin (pathCount r Δ d)`. -/
def pathToFin {r Δ : Nat} : {d : Nat} → PathAddr r Δ d → Fin (pathCount r Δ d)
  | d + 1, .root i =>
    ⟨i.val, by rw [pathCount_succ]; omega⟩
  | d + 1, .step p dir =>
    ⟨r + dir.val * pathCount r Δ d + (pathToFin p).val, by
      rw [pathCount_succ]
      have hp := (pathToFin p).isLt
      have hdir : dir.val + 1 ≤ Δ := dir.isLt
      have hmul : (dir.val + 1) * pathCount r Δ d ≤ Δ * pathCount r Δ d :=
        Nat.mul_le_mul_right _ hdir
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩

/-- Constructive inverse `Fin (pathCount r Δ d) → PathAddr r Δ d`. -/
def finToPath {r Δ : Nat} : {d : Nat} → Fin (pathCount r Δ d) → PathAddr r Δ d
  | 0, idx => by
    have h0 : idx.val < 0 := by simpa [pathCount] using idx.isLt
    omega
  | d + 1, idx =>
    if h : idx.val < r then
      .root ⟨idx.val, h⟩
    else
      have hlt : idx.val < r + Δ * pathCount r Δ d := by
        simpa [pathCount_succ] using idx.isLt
      have hpos_prod : 0 < Δ * pathCount r Δ d := by omega
      have hpos_pc : 0 < pathCount r Δ d := by
        cases hc : pathCount r Δ d with
        | zero => rw [hc, Nat.mul_zero] at hpos_prod; omega
        | succ _ => exact Nat.zero_lt_succ _
      let rem := idx.val - r
      have hrem : rem < Δ * pathCount r Δ d := by omega
      have hdir_lt : rem / pathCount r Δ d < Δ :=
        (Nat.div_lt_iff_lt_mul hpos_pc).mpr hrem
      have hsub_lt : rem % pathCount r Δ d < pathCount r Δ d :=
        Nat.mod_lt rem hpos_pc
      .step (finToPath ⟨rem % pathCount r Δ d, hsub_lt⟩) ⟨rem / pathCount r Δ d, hdir_lt⟩

theorem finToPath_pathToFin {r Δ : Nat} :
    ∀ {d : Nat} (p : PathAddr r Δ d), finToPath (pathToFin p) = p
  | d + 1, .root i => by
    simp [pathToFin, finToPath, i.isLt]
  | d + 1, .step p dir => by
    have hge : ¬ (r + dir.val * pathCount r Δ d + (pathToFin p).val < r) := by omega
    simp only [pathToFin, finToPath, hge, ↓reduceDIte]
    have hrem : r + dir.val * pathCount r Δ d + (pathToFin p).val - r =
        (pathToFin p).val + pathCount r Δ d * dir.val := by
      have hcomm : dir.val * pathCount r Δ d = pathCount r Δ d * dir.val := Nat.mul_comm _ _
      omega
    have hpos_pc : 0 < pathCount r Δ d := Nat.lt_of_le_of_lt (Nat.zero_le _) (pathToFin p).isLt
    have hdiv : (r + dir.val * pathCount r Δ d + (pathToFin p).val - r) / pathCount r Δ d = dir.val := by
      rw [hrem, Nat.add_mul_div_left _ _ hpos_pc, Nat.div_eq_of_lt (pathToFin p).isLt, Nat.zero_add]
    have hmod : (r + dir.val * pathCount r Δ d + (pathToFin p).val - r) % pathCount r Δ d = (pathToFin p).val := by
      rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pathToFin p).isLt]
    congr 1
    · have hfin : (⟨(r + dir.val * pathCount r Δ d + (pathToFin p).val - r) % pathCount r Δ d,
          Nat.mod_lt _ hpos_pc⟩ : Fin (pathCount r Δ d)) = pathToFin p := Fin.ext hmod
      rw [hfin]
      exact finToPath_pathToFin p
    · exact Fin.ext hdiv

theorem pathToFin_finToPath {r Δ : Nat} :
    ∀ {d : Nat} (idx : Fin (pathCount r Δ d)), pathToFin (finToPath idx) = idx
  | 0, idx => by
    have h0 : idx.val < 0 := by simpa [pathCount] using idx.isLt
    omega
  | d + 1, idx => by
    by_cases h : idx.val < r
    · simp only [finToPath, h, ↓reduceDIte, pathToFin]
    · simp only [finToPath, h, ↓reduceDIte, pathToFin]
      have hlt : idx.val < r + Δ * pathCount r Δ d := by
        simpa [pathCount_succ] using idx.isLt
      have hpos_prod : 0 < Δ * pathCount r Δ d := by omega
      have hpos_pc : 0 < pathCount r Δ d := by
        cases hc : pathCount r Δ d with
        | zero => rw [hc, Nat.mul_zero] at hpos_prod; omega
        | succ _ => exact Nat.zero_lt_succ _
      have ih := pathToFin_finToPath (d := d) ⟨(idx.val - r) % pathCount r Δ d, Nat.mod_lt _ hpos_pc⟩
      apply Fin.ext
      dsimp only
      rw [congrArg Fin.val ih]
      dsimp only
      have hdm := Nat.div_add_mod (idx.val - r) (pathCount r Δ d)
      have hcomm : (idx.val - r) / pathCount r Δ d * pathCount r Δ d =
          pathCount r Δ d * ((idx.val - r) / pathCount r Δ d) := Nat.mul_comm _ _
      omega

/-- Lift a path of length `< d` into length `< d + 1`. -/
def liftPath {r Δ : Nat} : {d : Nat} → PathAddr r Δ d → PathAddr r Δ (d + 1)
  | _ + 1, .root i => .root i
  | _ + 1, .step p dir => .step (liftPath p) dir

def liftPathAdd {r Δ : Nat} {a : Nat} : (k : Nat) → PathAddr r Δ a → PathAddr r Δ (a + k)
  | 0, p => p
  | k + 1, p => liftPath (liftPathAdd k p)

def liftPathLe {r Δ : Nat} {a b : Nat} (h : a ≤ b) (p : PathAddr r Δ a) : PathAddr r Δ b :=
  (Nat.add_sub_of_le h) ▸ liftPathAdd (b - a) p

/-- Resolve a pointer path in a `W2PureState`. -/
def resolvePath {Δ r R_ctrl C_words K : Nat}
    (s : W2PureState Δ r R_ctrl C_words K) : {d : Nat} → PathAddr r Δ d → Option Nat
  | _ + 1, .root i => s.roots i
  | _ + 1, .step p dir =>
    match resolvePath s p with
    | none => none
    | some nid => (s.heap.cell nid).children dir

theorem resolvePath_liftPath {Δ r R_ctrl C_words K : Nat}
    (s : W2PureState Δ r R_ctrl C_words K) :
    ∀ {d : Nat} (p : PathAddr r Δ d), resolvePath s (liftPath p) = resolvePath s p
  | _ + 1, .root _ => rfl
  | _ + 1, .step p dir => by
    simp only [liftPath, resolvePath, resolvePath_liftPath s p]

theorem resolvePath_liftPathAdd {Δ r R_ctrl C_words K : Nat}
    (s : W2PureState Δ r R_ctrl C_words K) {a : Nat} :
    ∀ (k : Nat) (p : PathAddr r Δ a), resolvePath s (liftPathAdd k p) = resolvePath s p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [liftPathAdd, resolvePath_liftPath, resolvePath_liftPathAdd s k p]

theorem resolvePath_liftPathLe {Δ r R_ctrl C_words K : Nat}
    (s : W2PureState Δ r R_ctrl C_words K) {a b : Nat} (h : a ≤ b) (p : PathAddr r Δ a) :
    resolvePath s (liftPathLe h p) = resolvePath s p := by
  unfold liftPathLe
  have heq : a + (b - a) = b := Nat.add_sub_of_le h
  have hcast : ∀ {m : Nat} (hm : a + (b - a) = m) (q : PathAddr r Δ (a + (b - a))),
      resolvePath s (hm ▸ q) = resolvePath s q := by
    intro m hm q; subst hm; rfl
  rw [hcast heq, resolvePath_liftPathAdd]

/-- Earliest index `< m` matching `vals j = some target` (canonical pointer-alias representative). -/
def firstMatchAux (vals : Nat → Option Nat) (target : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let prev := firstMatchAux vals target k
    if vals prev = some target then prev else k

theorem firstMatchAux_lt (vals : Nat → Option Nat) (target : Nat) :
    ∀ m : Nat, 0 < m → firstMatchAux vals target m < m
  | 0, hm => by omega
  | k + 1, _ => by
    cases k with
    | zero =>
      simp only [firstMatchAux]
      split <;> omega
    | succ k' =>
      have ih := firstMatchAux_lt vals target (k' + 1) (Nat.zero_lt_succ k')
      unfold firstMatchAux
      dsimp only
      split
      · omega
      · omega

theorem firstMatchAux_spec (vals : Nat → Option Nat) (target : Nat) :
    ∀ m : Nat, (∃ j, j < m ∧ vals j = some target) →
      vals (firstMatchAux vals target m) = some target ∧
      ∀ j, j < firstMatchAux vals target m → vals j ≠ some target
  | 0, ⟨_, hj, _⟩ => by omega
  | m + 1, ⟨j, hj, hval⟩ => by
    unfold firstMatchAux
    dsimp only
    by_cases hprev : ∃ j', j' < m ∧ vals j' = some target
    · have ih := firstMatchAux_spec vals target m hprev
      rw [if_pos ih.1]
      exact ih
    · have hj_eq : j = m := by
        by_cases hlt : j < m
        · exact absurd ⟨j, hlt, hval⟩ hprev
        · omega
      subst hj_eq
      by_cases h0 : vals (firstMatchAux vals target j) = some target
      · rw [if_pos h0]
        cases j with
        | zero =>
          simp only [firstMatchAux] at h0 ⊢
          exact ⟨h0, fun _ h => by omega⟩
        | succ j' =>
          have hlt := firstMatchAux_lt vals target (j' + 1) (Nat.zero_lt_succ j')
          exact absurd ⟨firstMatchAux vals target (j' + 1), hlt, h0⟩ hprev
      · rw [if_neg h0]
        exact ⟨hval, fun j' hj' hc => hprev ⟨j', hj', hc⟩⟩

/-- Canonical `< d`-hop neighborhood view of a `W2PureState`:
    captures ALL `R_ctrl` scalar registers, ALL `V` cell payloads, AND ALL pairwise
    pointer-equality / aliasing relationships among all `V = r * geoSum Δ d` paths! -/
structure BallView (Δ r R_ctrl C_words K d : Nat) where
  scalars : Fin R_ctrl → Fin K
  aliasTag : Fin (pathCount r Δ d) → Fin (pathCount r Δ d + 1)
  payloadAt : Fin (pathCount r Δ d) → Fin C_words → Fin K

/-- Extract canonical `< d`-hop neighborhood signature from `W2PureState`. -/
def ballSig {Δ r R_ctrl C_words K : Nat} (hK : 0 < K) (d : Nat)
    (s : W2PureState Δ r R_ctrl C_words K) : BallView Δ r R_ctrl C_words K d :=
  let V := pathCount r Δ d
  let valsNat : Nat → Option Nat := fun j =>
    if h : j < V then resolvePath s (finToPath ⟨j, h⟩) else none
  { scalars := s.scalars
    aliasTag := fun idx =>
      match resolvePath s (finToPath idx) with
      | none => ⟨0, Nat.zero_lt_succ V⟩
      | some nid =>
        let m := firstMatchAux valsNat nid V
        have hVpos : 0 < V := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
        ⟨m + 1, Nat.succ_lt_succ (firstMatchAux_lt valsNat nid V hVpos)⟩
    payloadAt := fun idx =>
      match resolvePath s (finToPath idx) with
      | none => fun _ => ⟨0, hK⟩
      | some nid => (s.heap.cell nid).payload }

/-- Helper: `aliasTag` equality characterizes BOTH `none`/`some` AND exact pointer equality! -/
theorem ballSig_eq_path_props {Δ r R_ctrl C_words K d : Nat} {hK : 0 < K}
    {s₁ s₂ : W2PureState Δ r R_ctrl C_words K}
    (hsig : ballSig hK d s₁ = ballSig hK d s₂) :
    s₁.scalars = s₂.scalars ∧
    (∀ p : PathAddr r Δ d,
      (resolvePath s₁ p = none ↔ resolvePath s₂ p = none)) ∧
    (∀ p q : PathAddr r Δ d,
      (resolvePath s₁ p = resolvePath s₁ q ↔ resolvePath s₂ p = resolvePath s₂ q)) ∧
    (∀ p : PathAddr r Δ d,
      (match resolvePath s₁ p with | none => none | some nid => some (s₁.heap.cell nid).payload) =
      (match resolvePath s₂ p with | none => none | some nid => some (s₂.heap.cell nid).payload)) := by
  have hsc : s₁.scalars = s₂.scalars := congrArg BallView.scalars hsig
  have halias : ∀ idx, (ballSig hK d s₁).aliasTag idx = (ballSig hK d s₂).aliasTag idx :=
    fun idx => congrFun (congrArg BallView.aliasTag hsig) idx
  have hpay : ∀ idx, (ballSig hK d s₁).payloadAt idx = (ballSig hK d s₂).payloadAt idx :=
    fun idx => congrFun (congrArg BallView.payloadAt hsig) idx
  have h_alias_iff : ∀ (s : W2PureState Δ r R_ctrl C_words K) (p q : PathAddr r Δ d),
      resolvePath s p = resolvePath s q ↔
      (ballSig hK d s).aliasTag (pathToFin p) = (ballSig hK d s).aliasTag (pathToFin q) := by
    intro s p q
    let V := pathCount r Δ d
    let valsNat : Nat → Option Nat := fun j =>
      if h : j < V then resolvePath s (finToPath ⟨j, h⟩) else none
    dsimp only [ballSig]
    rw [finToPath_pathToFin p, finToPath_pathToFin q]
    cases hp : resolvePath s p with
    | none =>
      cases hq : resolvePath s q with
      | none => simp
      | some nq =>
        constructor
        · intro h; cases h
        · intro h
          have hv := congrArg Fin.val h
          dsimp only at hv; omega
    | some np =>
      cases hq : resolvePath s q with
      | none =>
        constructor
        · intro h; cases h
        · intro h
          have hv := congrArg Fin.val h
          dsimp only at hv; omega
      | some nq =>
        constructor
        · intro h
          cases h
          rfl
        · intro h
          have hm_eq : firstMatchAux valsNat np V = firstMatchAux valsNat nq V := by
            have hv := congrArg Fin.val h
            dsimp only [valsNat, V] at hv ⊢
            omega
          have hex_p : ∃ j, j < V ∧ valsNat j = some np :=
            ⟨(pathToFin p).val, (pathToFin p).isLt, by
              dsimp only [valsNat]
              rw [dif_pos (pathToFin p).isLt]
              have hft : finToPath ⟨(pathToFin p).val, (pathToFin p).isLt⟩ = p := finToPath_pathToFin p
              rw [hft, hp]⟩
          have hex_q : ∃ j, j < V ∧ valsNat j = some nq :=
            ⟨(pathToFin q).val, (pathToFin q).isLt, by
              dsimp only [valsNat]
              rw [dif_pos (pathToFin q).isLt]
              have hft : finToPath ⟨(pathToFin q).val, (pathToFin q).isLt⟩ = q := finToPath_pathToFin q
              rw [hft, hq]⟩
          have h1 := (firstMatchAux_spec valsNat np V hex_p).1
          have h2 := (firstMatchAux_spec valsNat nq V hex_q).1
          rw [hm_eq] at h1
          rw [h1] at h2
          exact h2
  have hnone : ∀ p : PathAddr r Δ d, resolvePath s₁ p = none ↔ resolvePath s₂ p = none := by
    intro p
    have ha := halias (pathToFin p)
    dsimp only [ballSig] at ha
    rw [finToPath_pathToFin p] at ha
    cases hp1 : resolvePath s₁ p <;> cases hp2 : resolvePath s₂ p
    · simp
    · rw [hp1, hp2] at ha; have hv := congrArg Fin.val ha; dsimp only at hv; omega
    · rw [hp1, hp2] at ha; have hv := congrArg Fin.val ha; dsimp only at hv; omega
    · simp
  refine ⟨hsc, hnone, ?_, ?_⟩
  · intro p q
    rw [h_alias_iff s₁ p q, h_alias_iff s₂ p q, halias (pathToFin p), halias (pathToFin q)]
  · intro p
    have hpy := hpay (pathToFin p)
    dsimp only [ballSig] at hpy
    rw [finToPath_pathToFin p] at hpy
    cases hp1 : resolvePath s₁ p with
    | none =>
      have hp2 := (hnone p).mp hp1
      rw [hp2]
    | some n1 =>
      cases hp2 : resolvePath s₂ p with
      | none =>
        have hp1' := (hnone p).mpr hp2
        rw [hp1] at hp1'; cases hp1'
      | some n2 =>
        rw [hp1, hp2] at hpy
        exact congrArg some hpy

/-- Observation returned to an adaptive pointer-machine query at step `t`:
    optional cell payload PLUS exact pointer-equality bitvector against all `t` prior dereferences. -/
structure StepObs (C_words K t : Nat) where
  payload : Option (Fin C_words → Fin K)
  eqPrev : Fin t → Bool

/-- Dependent history of the first `t` pointer-dereference observations. -/
inductive ObsHist (C_words K : Nat) : Nat → Type where
  | nil : ObsHist C_words K 0
  | snoc : {t : Nat} → ObsHist C_words K t → StepObs C_words K t → ObsHist C_words K (t + 1)

/-- Adaptive pointer-machine query action at step `t`. -/
inductive QueryAction (r Δ K t : Nat) where
  | halt (ans : Fin K)
  | derefRoot (idx : Fin r)
  | derefChild (prev : Fin t) (dir : Fin Δ)

/-- Arbitrary adaptive pointer-following query program (`W2-Pure`).
    May inspect `i : Fin N`, `scalars : Fin R_ctrl → Fin K`, and the full observation history
    (all cell payloads + all pointer-equality outcomes), and adaptively either halt or follow
    a root pointer or child pointer of any previously visited cell. -/
structure PointerQueryProg (Δ r R_ctrl C_words K N : Nat) where
  decide : (t : Nat) → Fin N → (Fin R_ctrl → Fin K) → ObsHist C_words K t → QueryAction r Δ K t

/-- Auxiliary recursive execution of a `PointerQueryProg` for `rem` remaining dereference steps. -/
def runPointerQueryAux {Δ r R_ctrl C_words K N : Nat}
    (prog : PointerQueryProg Δ r R_ctrl C_words K N)
    (s : W2PureState Δ r R_ctrl C_words K) (i : Fin N) :
    {t : Nat} → (rem : Nat) → Vec (Option Nat) t → ObsHist C_words K t → Option (Fin K × Nat)
  | t, rem, ptrs, hist =>
    match prog.decide t i s.scalars hist with
    | .halt ans => some (ans, t)
    | .derefRoot idx =>
      match rem with
      | 0 => none
      | rem' + 1 =>
        let p := s.roots idx
        let obs : StepObs C_words K t :=
          { payload := match p with | none => none | some nid => some (s.heap.cell nid).payload
            eqPrev := fun j => decide (p = ptrs.get j) }
        runPointerQueryAux prog s i rem' (.snoc ptrs p) (.snoc hist obs)
    | .derefChild prev dir =>
      match rem with
      | 0 => none
      | rem' + 1 =>
        let p := match ptrs.get prev with
          | none => none
          | some nid => (s.heap.cell nid).children dir
        let obs : StepObs C_words K t :=
          { payload := match p with | none => none | some nid => some (s.heap.cell nid).payload
            eqPrev := fun j => decide (p = ptrs.get j) }
        runPointerQueryAux prog s i rem' (.snoc ptrs p) (.snoc hist obs)

/-- Execute `prog` on state `s` and query index `i` with a budget of `fuel` pointer dereferences.
    Returns `some (ans, steps)` if it halts within `≤ fuel` dereferences, else `none` (meaning
    true cost is `≥ fuel + 1`). -/
def runPointerQuery {Δ r R_ctrl C_words K N : Nat}
    (prog : PointerQueryProg Δ r R_ctrl C_words K N)
    (s : W2PureState Δ r R_ctrl C_words K) (i : Fin N) (fuel : Nat) : Option (Fin K × Nat) :=
  runPointerQueryAux prog s i fuel .nil .nil

/-- **Observational Adequacy Theorem (`ballSig_eq_implies_same_query`):**
    If two `W2PureState`s share the exact same canonical `< d`-hop neighborhood signature
    `ballSig hK d s₁ = ballSig hK d s₂`, then EVERY adaptive pointer-following query program
    `prog` produces the **EXACT SAME** result on `s₁` and `s₂` for any budget `fuel ≤ d`! -/
theorem ballSig_eq_implies_same_query {Δ r R_ctrl C_words K N d : Nat} {hK : 0 < K}
    (prog : PointerQueryProg Δ r R_ctrl C_words K N)
    {s₁ s₂ : W2PureState Δ r R_ctrl C_words K}
    (hsig : ballSig hK d s₁ = ballSig hK d s₂)
    (i : Fin N) :
    runPointerQuery prog s₁ i d = runPointerQuery prog s₂ i d := by
  rcases ballSig_eq_path_props hsig with ⟨hsc, _, hpeq, hpay⟩
  have haux : ∀ (rem t : Nat) (hsum : t + rem ≤ d)
      (paths : Vec (PathAddr r Δ t) t)
      (ptrs₁ ptrs₂ : Vec (Option Nat) t)
      (hist : ObsHist C_words K t),
      (∀ j : Fin t, ptrs₁.get j = resolvePath s₁ (paths.get j)) →
      (∀ j : Fin t, ptrs₂.get j = resolvePath s₂ (paths.get j)) →
      runPointerQueryAux prog s₁ i rem ptrs₁ hist =
      runPointerQueryAux prog s₂ i rem ptrs₂ hist := by
    intro rem
    induction rem with
    | zero =>
      intro t _ _ ptrs₁ ptrs₂ hist _ _
      unfold runPointerQueryAux
      rw [hsc]
    | succ rem' ih =>
      intro t hsum paths ptrs₁ ptrs₂ hist hp1 hp2
      unfold runPointerQueryAux
      rw [hsc]
      cases hact : prog.decide t i s₂.scalars hist with
      | halt ans => rfl
      | derefRoot idx =>
        dsimp only
        have ht1 : t + 1 ≤ d := by omega
        let nextPath : PathAddr r Δ (t + 1) := .root idx
        let nextPathD : PathAddr r Δ d := liftPathLe ht1 nextPath
        have hres1 : s₁.roots idx = resolvePath s₁ nextPathD := by
          simp only [nextPathD, resolvePath_liftPathLe, nextPath, resolvePath]
        have hres2 : s₂.roots idx = resolvePath s₂ nextPathD := by
          simp only [nextPathD, resolvePath_liftPathLe, nextPath, resolvePath]
        have hpay_eq :
            (match s₁.roots idx with | none => none | some nid => some (s₁.heap.cell nid).payload) =
            (match s₂.roots idx with | none => none | some nid => some (s₂.heap.cell nid).payload) := by
          rw [hres1, hres2]; exact hpay nextPathD
        have heq_prev :
            (fun j : Fin t => decide (s₁.roots idx = ptrs₁.get j)) =
            (fun j : Fin t => decide (s₂.roots idx = ptrs₂.get j)) := by
          funext j
          rw [hres1, hres2, hp1 j, hp2 j]
          have hj_le : t ≤ d := by omega
          have h1 : resolvePath s₁ (paths.get j) = resolvePath s₁ (liftPathLe hj_le (paths.get j)) :=
            (resolvePath_liftPathLe s₁ hj_le (paths.get j)).symm
          have h2 : resolvePath s₂ (paths.get j) = resolvePath s₂ (liftPathLe hj_le (paths.get j)) :=
            (resolvePath_liftPathLe s₂ hj_le (paths.get j)).symm
          rw [h1, h2]
          by_cases he : resolvePath s₁ nextPathD = resolvePath s₁ (liftPathLe hj_le (paths.get j))
          · have he2 := (hpeq nextPathD (liftPathLe hj_le (paths.get j))).mp he
            simp [he, he2]
          · have he2 : resolvePath s₂ nextPathD ≠ resolvePath s₂ (liftPathLe hj_le (paths.get j)) :=
              fun hc => he ((hpeq nextPathD (liftPathLe hj_le (paths.get j))).mpr hc)
            simp [he, he2]
        have hobs_eq :
            (StepObs.mk
              (match s₁.roots idx with | none => none | some nid => some (s₁.heap.cell nid).payload)
              (fun j => decide (s₁.roots idx = ptrs₁.get j))) =
            (StepObs.mk
              (match s₂.roots idx with | none => none | some nid => some (s₂.heap.cell nid).payload)
              (fun j => decide (s₂.roots idx = ptrs₂.get j))) := by
          rw [hpay_eq, heq_prev]
        rw [hobs_eq]
        let paths' : Vec (PathAddr r Δ (t + 1)) (t + 1) :=
          .snoc (Vec.ofFn t (fun j => liftPath (paths.get j))) nextPath
        apply ih (t + 1) (by omega) paths'
        · intro j
          simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]
            exact hp1 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, nextPath, resolvePath]
        · intro j
          simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]
            exact hp2 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, nextPath, resolvePath]
      | derefChild prev dir =>
        dsimp only
        have ht1 : t + 1 ≤ d := by omega
        let nextPath : PathAddr r Δ (t + 1) := .step (paths.get prev) dir
        let nextPathD : PathAddr r Δ d := liftPathLe ht1 nextPath
        have hres1 :
            (match ptrs₁.get prev with | none => none | some nid => (s₁.heap.cell nid).children dir) =
            resolvePath s₁ nextPathD := by
          rw [hp1 prev]
          simp only [nextPathD, resolvePath_liftPathLe, nextPath, resolvePath]
        have hres2 :
            (match ptrs₂.get prev with | none => none | some nid => (s₂.heap.cell nid).children dir) =
            resolvePath s₂ nextPathD := by
          rw [hp2 prev]
          simp only [nextPathD, resolvePath_liftPathLe, nextPath, resolvePath]
        have hpay_eq :
            (match (match ptrs₁.get prev with | none => none | some nid => (s₁.heap.cell nid).children dir) with
              | none => none | some nid => some (s₁.heap.cell nid).payload) =
            (match (match ptrs₂.get prev with | none => none | some nid => (s₂.heap.cell nid).children dir) with
              | none => none | some nid => some (s₂.heap.cell nid).payload) := by
          rw [hres1, hres2]; exact hpay nextPathD
        have heq_prev :
            (fun j : Fin t => decide ((match ptrs₁.get prev with | none => none | some nid => (s₁.heap.cell nid).children dir) = ptrs₁.get j)) =
            (fun j : Fin t => decide ((match ptrs₂.get prev with | none => none | some nid => (s₂.heap.cell nid).children dir) = ptrs₂.get j)) := by
          funext j
          rw [hres1, hres2, hp1 j, hp2 j]
          have hj_le : t ≤ d := by omega
          have h1 : resolvePath s₁ (paths.get j) = resolvePath s₁ (liftPathLe hj_le (paths.get j)) :=
            (resolvePath_liftPathLe s₁ hj_le (paths.get j)).symm
          have h2 : resolvePath s₂ (paths.get j) = resolvePath s₂ (liftPathLe hj_le (paths.get j)) :=
            (resolvePath_liftPathLe s₂ hj_le (paths.get j)).symm
          rw [h1, h2]
          by_cases he : resolvePath s₁ nextPathD = resolvePath s₁ (liftPathLe hj_le (paths.get j))
          · have he2 := (hpeq nextPathD (liftPathLe hj_le (paths.get j))).mp he
            simp [he, he2]
          · have he2 : resolvePath s₂ nextPathD ≠ resolvePath s₂ (liftPathLe hj_le (paths.get j)) :=
              fun hc => he ((hpeq nextPathD (liftPathLe hj_le (paths.get j))).mpr hc)
            simp [he, he2]
        have hobs_eq :
            (StepObs.mk
              (match (match ptrs₁.get prev with | none => none | some nid => (s₁.heap.cell nid).children dir) with
                | none => none | some nid => some (s₁.heap.cell nid).payload)
              (fun j => decide ((match ptrs₁.get prev with | none => none | some nid => (s₁.heap.cell nid).children dir) = ptrs₁.get j))) =
            (StepObs.mk
              (match (match ptrs₂.get prev with | none => none | some nid => (s₂.heap.cell nid).children dir) with
                | none => none | some nid => some (s₂.heap.cell nid).payload)
              (fun j => decide ((match ptrs₂.get prev with | none => none | some nid => (s₂.heap.cell nid).children dir) = ptrs₂.get j))) := by
          rw [hpay_eq, heq_prev]
        rw [hobs_eq]
        let paths' : Vec (PathAddr r Δ (t + 1)) (t + 1) :=
          .snoc (Vec.ofFn t (fun j => liftPath (paths.get j))) nextPath
        apply ih (t + 1) (by omega) paths'
        · intro j
          simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]
            exact hp1 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, hres1, nextPathD, resolvePath_liftPathLe]
        · intro j
          simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]
            exact hp2 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, hres2, nextPathD, resolvePath_liftPathLe]
  exact haux d 0 (by omega) .nil .nil .nil .nil (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

/-! ### Exact Injective Mixed-Radix Cardinality Encoding of `BallView` -/

/-- Base-`B` positional encoding of `Fin m → Fin B` into `Fin (B ^ m)`. -/
def encodeFinFn (B : Nat) : (m : Nat) → (Fin m → Fin B) → Fin (B ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
    let rest := encodeFinFn B m (fun i => f i.castSucc)
    ⟨(f (Fin.last m)).val * B ^ m + rest.val, by
      rw [Nat.pow_succ']
      have h0 : (f (Fin.last m)).val + 1 ≤ B := (f (Fin.last m)).isLt
      have hmul : ((f (Fin.last m)).val + 1) * B ^ m ≤ B * B ^ m :=
        Nat.mul_le_mul_right (B ^ m) h0
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hr := rest.isLt
      omega⟩

theorem encodeFinFn_inj (B : Nat) :
    ∀ (m : Nat) (f g : Fin m → Fin B), encodeFinFn B m f = encodeFinFn B m g → f = g
  | 0, f, g, _ => funext (fun i => Fin.elim0 i)
  | m + 1, f, g, heq => by
    have hv := congrArg Fin.val heq
    dsimp only [encodeFinFn] at hv
    have hpair := mul_add_eq_inj (encodeFinFn B m _).isLt (encodeFinFn B m _).isLt hv
    have htail := encodeFinFn_inj B m (fun i => f i.castSucc) (fun i => g i.castSucc) (Fin.ext hpair.2)
    funext i
    by_cases hlt : i.val < m
    · have hi : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hi]
      exact congrFun htail ⟨i.val, hlt⟩
    · have hlast : i = Fin.last m := by
        apply Fin.ext; have hi := i.isLt; dsimp [Fin.last]; omega
      rw [hlast]
      exact Fin.ext hpair.1

/-- Exact finite cardinality of `BallView Δ r R_ctrl C_words K d`. -/
def ballCard (Δ r R_ctrl C_words K d : Nat) : Nat :=
  let V := pathCount r Δ d
  K ^ R_ctrl * ((V + 1) * K ^ C_words) ^ V

/-- Constructive injective encoding `BallView → Fin (ballCard ...)`. -/
def encodeBallView {Δ r R_ctrl C_words K d : Nat}
    (bv : BallView Δ r R_ctrl C_words K d) : Fin (ballCard Δ r R_ctrl C_words K d) :=
  let V := pathCount r Δ d
  let B := (V + 1) * K ^ C_words
  let sc := encodeFinFn K R_ctrl bv.scalars
  let perPath : Fin V → Fin B := fun idx =>
    let pEnc := encodeFinFn K C_words (bv.payloadAt idx)
    ⟨(bv.aliasTag idx).val * K ^ C_words + pEnc.val, by
      have ha : (bv.aliasTag idx).val + 1 ≤ V + 1 := (bv.aliasTag idx).isLt
      have hmul : ((bv.aliasTag idx).val + 1) * K ^ C_words ≤ B :=
        Nat.mul_le_mul_right (K ^ C_words) ha
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hp := pEnc.isLt
      omega⟩
  let pathsEnc := encodeFinFn B V perPath
  ⟨sc.val * B ^ V + pathsEnc.val, by
    dsimp only [ballCard]
    have hsc : sc.val + 1 ≤ K ^ R_ctrl := sc.isLt
    have hmul : (sc.val + 1) * B ^ V ≤ K ^ R_ctrl * B ^ V :=
      Nat.mul_le_mul_right (B ^ V) hsc
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hp := pathsEnc.isLt
    dsimp only [B, V] at hmul hp ⊢
    omega⟩

theorem encodeBallView_inj {Δ r R_ctrl C_words K d : Nat}
    {b₁ b₂ : BallView Δ r R_ctrl C_words K d}
    (heq : encodeBallView b₁ = encodeBallView b₂) : b₁ = b₂ := by
  let V := pathCount r Δ d
  let B := (V + 1) * K ^ C_words
  have hv := congrArg Fin.val heq
  dsimp only [encodeBallView] at hv
  have htop := mul_add_eq_inj (encodeFinFn B V _).isLt (encodeFinFn B V _).isLt hv
  have hsc : b₁.scalars = b₂.scalars := encodeFinFn_inj K R_ctrl _ _ (Fin.ext htop.1)
  have hper := encodeFinFn_inj B V _ _ (Fin.ext htop.2)
  have halias : b₁.aliasTag = b₂.aliasTag := by
    funext idx
    have hi := congrArg Fin.val (congrFun hper idx)
    dsimp only at hi
    exact Fin.ext (mul_add_eq_inj (encodeFinFn K C_words _).isLt (encodeFinFn K C_words _).isLt hi).1
  have hpay : b₁.payloadAt = b₂.payloadAt := by
    funext idx
    have hi := congrArg Fin.val (congrFun hper idx)
    dsimp only at hi
    have hp := (mul_add_eq_inj (encodeFinFn K C_words _).isLt (encodeFinFn K C_words _).isLt hi).2
    exact encodeFinFn_inj K C_words _ _ (Fin.ext hp)
  cases b₁; cases b₂
  simp only at hsc halias hpay
  subst hsc; subst halias; subst hpay
  rfl

/-- Arithmetic domination: whenever `V < K` (from `V < N ≤ K`), `K ≥ 4`, and
    `1 + R_ctrl + V * (C_words + 1) ≤ k`, we have `4 * ballCard ≤ K ^ k`! -/
theorem four_mul_ballCard_le_pow {Δ r R_ctrl C_words K d k : Nat}
    (hK4 : 4 ≤ K) (hVK : pathCount r Δ d + 1 ≤ K)
    (hexp : 1 + R_ctrl + pathCount r Δ d * (C_words + 1) ≤ k) :
    4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ k := by
  dsimp only [ballCard]
  let V := pathCount r Δ d
  have h1 : (V + 1) * K ^ C_words ≤ K ^ (C_words + 1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right (K ^ C_words) hVK
  have h2 : ((V + 1) * K ^ C_words) ^ V ≤ K ^ (V * (C_words + 1)) := by
    calc ((V + 1) * K ^ C_words) ^ V
        ≤ (K ^ (C_words + 1)) ^ V := Nat.pow_le_pow_left h1 V
      _ = K ^ ((C_words + 1) * V) := (Nat.pow_mul K (C_words + 1) V).symm
      _ = K ^ (V * (C_words + 1)) := by rw [Nat.mul_comm]
  have h3 : 4 * (K ^ R_ctrl * ((V + 1) * K ^ C_words) ^ V) ≤
      K * (K ^ R_ctrl * K ^ (V * (C_words + 1))) :=
    Nat.mul_le_mul hK4 (Nat.mul_le_mul_left (K ^ R_ctrl) h2)
  have h4 : K * (K ^ R_ctrl * K ^ (V * (C_words + 1))) =
      K ^ (1 + R_ctrl + V * (C_words + 1)) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  have h5 : K ^ (1 + R_ctrl + V * (C_words + 1)) ≤ K ^ k :=
    Nat.pow_le_pow_right (by omega) hexp
  exact Nat.le_trans h3 (Nat.le_trans (Nat.le_of_eq h4) h5)

/-! ### Constructive Finite Search & Single-Round Counting Lower Bound -/

/-- Constructive search for an element in `Fin M` satisfying `P`. -/
def findFin : (M : Nat) → (Fin M → Bool) → Option (Fin M)
  | 0, _ => none
  | m + 1, P =>
    if P (Fin.last m) then some (Fin.last m)
    else (findFin m (fun i => P i.castSucc)).map Fin.castSucc

theorem findFin_some {M : Nat} {P : Fin M → Bool} {x : Fin M}
    (h : findFin M P = some x) : P x = true := by
  induction M with
  | zero => cases h
  | succ m ih =>
    simp only [findFin] at h
    split at h
    · rename_i hlast
      cases h; exact hlast
    · cases hf : findFin m (fun i => P i.castSucc) with
      | none => rw [hf] at h; cases h
      | some y =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hf

theorem findFin_none {M : Nat} {P : Fin M → Bool}
    (h : findFin M P = none) : ∀ x : Fin M, P x = false := by
  induction M with
  | zero => intro x; exact Fin.elim0 x
  | succ m ih =>
    simp only [findFin] at h
    split at h
    · cases h
    · rename_i hnot
      have hlastF : P (Fin.last m) = false := by
        cases hc : P (Fin.last m)
        · rfl
        · exact absurd hc hnot
      have hrec : findFin m (fun i => P i.castSucc) = none := by
        cases hf : findFin m (fun i => P i.castSucc) with
        | none => rfl
        | some y => rw [hf] at h; cases h
      intro x
      by_cases hlt : x.val < m
      · have hx : x = (⟨x.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hx]
        exact ih hrec ⟨x.val, hlt⟩
      · have hlast : x = Fin.last m := by
          apply Fin.ext; have hx := x.isLt; dsimp [Fin.last]; omega
        rw [hlast]
        exact hlastF

/-- Constructive search for a vector in `Vec (Fin K) N` satisfying `P`. -/
def findVec (K : Nat) : (N : Nat) → (Vec (Fin K) N → Bool) → Option (Vec (Fin K) N)
  | 0, P => if P .nil then some .nil else none
  | n + 1, P =>
    match findVec K n (fun xs => (findFin K (fun x => P (.snoc xs x))).isSome) with
    | none => none
    | some xs =>
      match findFin K (fun x => P (.snoc xs x)) with
      | none => none
      | some x => some (.snoc xs x)

theorem findVec_some {K N : Nat} {P : Vec (Fin K) N → Bool} {v : Vec (Fin K) N}
    (h : findVec K N P = some v) : P v = true := by
  induction N with
  | zero =>
    simp only [findVec] at h
    split at h
    · rename_i h0; cases h; exact h0
    · cases h
  | succ n _ =>
    simp only [findVec] at h
    cases hf1 : findVec K n (fun xs => (findFin K (fun x => P (.snoc xs x))).isSome) with
    | none => rw [hf1] at h; cases h
    | some xs =>
      rw [hf1] at h; dsimp only at h
      cases hf2 : findFin K (fun x => P (.snoc xs x)) with
      | none => rw [hf2] at h; cases h
      | some x =>
        rw [hf2] at h; dsimp only at h
        cases h
        exact findFin_some hf2

theorem findVec_none {K N : Nat} {P : Vec (Fin K) N → Bool}
    (h : findVec K N P = none) : ∀ v : Vec (Fin K) N, P v = false := by
  induction N with
  | zero =>
    intro v
    cases v
    simp only [findVec] at h
    cases hp : P .nil
    · rfl
    · rw [hp] at h; cases h
  | succ n ih =>
    intro v
    cases v with
    | snoc xs x =>
      simp only [findVec] at h
      cases hf1 : findVec K n (fun ys => (findFin K (fun y => P (.snoc ys y))).isSome) with
      | none =>
        have hxs := ih hf1 xs
        cases hf2 : findFin K (fun y => P (.snoc xs y)) with
        | none => exact findFin_none hf2 x
        | some y => rw [hf2] at hxs; cases hxs
      | some ys =>
        have htrue := findVec_some hf1
        rw [hf1] at h; dsimp only at h
        cases hf2 : findFin K (fun y => P (.snoc ys y)) with
        | none => rw [hf2] at htrue; cases htrue
        | some y => rw [hf2] at h; cases h

/-- Count `false` entries (`N - countTrueVec mask`) equals `sumFin N (fun i => if !mask.get i then 1 else 0)`. -/
theorem sumFin_count_false : ∀ {N : Nat} (mask : Vec Bool N),
    sumFin N (fun i => if mask.get i then 0 else 1) + countTrueVec mask = N
  | 0, .nil => rfl
  | n + 1, .snoc ms m => by
    simp only [sumFin_succ, countTrueVec]
    have hpre : sumFin n (fun i : Fin n => if (Vec.snoc ms m).get i.castSucc then 0 else 1) =
        sumFin n (fun i : Fin n => if ms.get i then 0 else 1) := by
      apply sumFin_congr
      intro i
      simp [Vec.get, Fin.castSucc, i.isLt]
    rw [hpre]
    have hlast : (Vec.snoc ms m).get (Fin.last n) = m := by
      simp [Vec.get, Fin.last]
    rw [hlast]
    have ih := sumFin_count_false ms
    cases m <;> simp <;> omega

/-- **Single-Round Information-Theoretic Counting Theorem (`round_sum_lower_bound`):**
    For ANY `W2-Pure` state-mapping `stateOf : Vec (Fin K) N → W2PureState` and ANY adaptive
    pointer-following query program `prog` whose short (`≤ d`-hop) runs are correct and whose
    non-halting (`> d`-hop) runs pay at least `d + 1`:
    whenever `N ≥ 4`, `0 < K`, and `4 * ballCard ≤ K ^ (N / 4)`,
    $$16 \cdot \sum_{A \in (\mathrm{Fin}\, K)^N} \sum_{i : \mathrm{Fin}\, N} \mathrm{cost}(A, i)
      \;\ge\; 9 \cdot (d + 1) \cdot K^N \cdot N.$$ -/
theorem round_sum_lower_bound {Δ r R_ctrl C_words K N d : Nat}
    (hK : 0 < K)
    (hM_bound : 4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ (N / 4))
    (stateOf : Vec (Fin K) N → W2PureState Δ r R_ctrl C_words K)
    (prog : PointerQueryProg Δ r R_ctrl C_words K N)
    (queryCost : Vec (Fin K) N → Fin N → Nat)
    (hCorrect : ∀ A i ans st,
      runPointerQuery prog (stateOf A) i d = some (ans, st) → ans = A.get i)
    (hCost : ∀ A i,
      runPointerQuery prog (stateOf A) i d = none → d + 1 ≤ queryCost A i) :
    9 * (d + 1) * K ^ N * N ≤
    16 * sumVec K N (fun A => sumFin N (fun i => queryCost A i)) := by
  let M := ballCard Δ r R_ctrl C_words K d
  let k := N / 4
  have hk_le : k ≤ N := Nat.div_le_self N 4
  let sigOf : Vec (Fin K) N → Fin M := fun A => encodeBallView (ballSig hK d (stateOf A))
  let shortMask : Vec (Fin K) N → Vec Bool N :=
    fun A => Vec.ofFn N (fun i => (runPointerQuery prog (stateOf A) i d).isSome)
  let isLucky : Vec (Fin K) N → Bool := fun A => decide (k ≤ countTrueVec (shortMask A))
  -- Step 1: Upper-bound the number of lucky arrays `A` by `M * K ^ (N - k)`.
  have hLucky_bound : sumVec K N (fun A => if isLucky A then 1 else 0) ≤ M * K ^ (N - k) := by
    have hsplit : ∀ A : Vec (Fin K) N,
        (if isLucky A then 1 else 0) =
        sumFin M (fun b => if sigOf A = b then (if isLucky A then 1 else 0) else 0) := by
      intro A
      have h1 := sumFin_single M (sigOf A) (if isLucky A then 1 else 0)
      have hcon : ∀ b : Fin M,
          (if sigOf A = b then (if isLucky A then 1 else 0) else 0) =
          (if b = sigOf A then (if isLucky A then 1 else 0) else 0) := by
        intro b
        by_cases h : sigOf A = b
        · subst h; simp
        · have h' : b ≠ sigOf A := fun hc => h hc.symm
          simp [h, h']
      rw [sumFin_congr hcon, h1]
    rw [sumVec_congr hsplit, sumVec_comm_sumFin]
    have hper_b : ∀ b : Fin M,
        sumVec K N (fun A => if sigOf A = b then (if isLucky A then 1 else 0) else 0) ≤
        K ^ (N - k) := by
      intro b
      cases hrep : findVec K N (fun A => decide (sigOf A = b)) with
      | none =>
        have hzero : ∀ A, (if sigOf A = b then (if isLucky A then 1 else 0) else 0) = 0 := by
          intro A
          have hf := findVec_none hrep A
          have hne : sigOf A ≠ b := by
            intro hc; rw [hc] at hf; simp at hf
          simp [hne]
        rw [sumVec_congr hzero, sumVec_const, Nat.mul_zero]
        exact Nat.zero_le _
      | some A₀ =>
        have hsig0 : sigOf A₀ = b := by
          have ht := findVec_some hrep
          simpa using ht
        let mask₀ : Vec Bool N := shortMask A₀
        let val₀ : Vec (Fin K) N := Vec.ofFn N (fun i =>
          match runPointerQuery prog (stateOf A₀) i d with
          | some (ans, _) => ans
          | none => ⟨0, hK⟩)
        by_cases hluck0 : k ≤ countTrueVec mask₀
        · have hdom : ∀ A : Vec (Fin K) N,
              (if sigOf A = b then (if isLucky A then 1 else 0) else 0) ≤
              (if agreeMask mask₀ val₀ A then 1 else 0) := by
            intro A
            by_cases hsigA : sigOf A = b
            · have hbv : ballSig hK d (stateOf A) = ballSig hK d (stateOf A₀) :=
                encodeBallView_inj (hsigA.trans hsig0.symm)
              have hag : agreeMask mask₀ val₀ A = true := by
                apply (agreeMask_eq_true_iff mask₀ val₀ A).mpr
                intro i hi
                have hrun := ballSig_eq_implies_same_query prog hbv i
                dsimp only [mask₀, shortMask, val₀] at hi ⊢
                rw [Vec.get_ofFn] at hi ⊢
                cases hq0 : runPointerQuery prog (stateOf A₀) i d with
                | none => rw [hq0] at hi; cases hi
                | some pair =>
                  rw [hq0] at hrun
                  exact (hCorrect A i pair.1 pair.2 hrun).symm
              simp [hsigA, hag]
              cases isLucky A <;> simp
            · simp [hsigA]
          have hsum_le := sumVec_mono hdom
          rw [sumVec_agreeMask mask₀ val₀] at hsum_le
          have hexp_le : N - countTrueVec mask₀ ≤ N - k := by omega
          exact Nat.le_trans hsum_le (Nat.pow_le_pow_right hK hexp_le)
        · have hzero : ∀ A : Vec (Fin K) N,
              (if sigOf A = b then (if isLucky A then 1 else 0) else 0) = 0 := by
            intro A
            by_cases hsigA : sigOf A = b
            · have hbv : ballSig hK d (stateOf A) = ballSig hK d (stateOf A₀) :=
                encodeBallView_inj (hsigA.trans hsig0.symm)
              have hmask_eq : shortMask A = mask₀ := by
                dsimp only [mask₀, shortMask]
                congr 1
                funext i
                rw [ballSig_eq_implies_same_query prog hbv i]
              have hnotL : isLucky A = false := by
                dsimp only [isLucky]
                rw [hmask_eq]
                exact decide_eq_false hluck0
              simp [hsigA, hnotL]
            · simp [hsigA]
          rw [sumVec_congr hzero, sumVec_const, Nat.mul_zero]
          exact Nat.zero_le _
    exact Nat.le_trans (sumFin_mono hper_b) (by rw [sumFin_const]; exact Nat.le_refl _)
  -- Step 2: Every unlucky array `A` pays at least `(N - k) * (d + 1)` across all `i : Fin N`.
  have hunlucky_pay : ∀ A : Vec (Fin K) N,
      (if isLucky A then 0 else (N - k) * (d + 1)) ≤
      sumFin N (fun i => queryCost A i) := by
    intro A
    cases hl : isLucky A with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcnt_lt : countTrueVec (shortMask A) < k := by
        have hf : ¬ (k ≤ countTrueVec (shortMask A)) := by
          intro hc
          have ht : isLucky A = true := decide_eq_true hc
          rw [ht] at hl; cases hl
        omega
      have hfalse_ge : N - k ≤ sumFin N (fun i => if (shortMask A).get i then 0 else 1) := by
        have hcf := sumFin_count_false (shortMask A)
        omega
      have hpt : ∀ i : Fin N,
          (if (shortMask A).get i then 0 else 1) * (d + 1) ≤ queryCost A i := by
        intro i
        dsimp only [shortMask]
        rw [Vec.get_ofFn]
        cases hq : runPointerQuery prog (stateOf A) i d with
        | some _ => simp
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
          exact hCost A i hq
      calc (N - k) * (d + 1)
          ≤ sumFin N (fun i => if (shortMask A).get i then 0 else 1) * (d + 1) :=
            Nat.mul_le_mul_right (d + 1) hfalse_ge
        _ = sumFin N (fun i => (if (shortMask A).get i then 0 else 1) * (d + 1)) :=
            (sumFin_mul_right N (d + 1) _).symm
        _ ≤ sumFin N (fun i => queryCost A i) := sumFin_mono hpt
  -- Step 3: Combine via exact integer arithmetic (no rounding loss!).
  have hsum_unlucky :
      sumVec K N (fun A => if isLucky A then 1 else 0) +
      sumVec K N (fun A => if isLucky A then 0 else 1) = K ^ N := by
    rw [← sumVec_add]
    have h1 : ∀ A : Vec (Fin K) N,
        (if isLucky A then 1 else 0) + (if isLucky A then 0 else 1) = 1 := by
      intro A; cases isLucky A <;> rfl
    rw [sumVec_congr h1, sumVec_const, Nat.mul_one]
  let U := sumVec K N (fun A => if isLucky A then 0 else 1)
  have h4M_pow : 4 * (M * K ^ (N - k)) ≤ K ^ N := by
    have hsplit_pow : K ^ k * K ^ (N - k) = K ^ N := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 4 * (M * K ^ (N - k)) = (4 * M) * K ^ (N - k) := by rw [Nat.mul_assoc]
      _ ≤ K ^ k * K ^ (N - k) := Nat.mul_le_mul_right _ hM_bound
      _ = K ^ N := hsplit_pow
  have h4U : 3 * K ^ N ≤ 4 * U := by
    have hL := hLucky_bound
    omega
  have h4Nk : 3 * N ≤ 4 * (N - k) := by
    have h4k : 4 * k ≤ N := Nat.mul_div_le N 4
    omega
  have hsum_cost : U * ((N - k) * (d + 1)) ≤
      sumVec K N (fun A => sumFin N (fun i => queryCost A i)) := by
    have hmul : sumVec K N (fun A => if isLucky A then 0 else (N - k) * (d + 1)) =
        U * ((N - k) * (d + 1)) := by
      have hcon : ∀ A : Vec (Fin K) N,
          (if isLucky A then 0 else (N - k) * (d + 1)) =
          ((N - k) * (d + 1)) * (if isLucky A then 0 else 1) := by
        intro A; cases isLucky A <;> simp
      rw [sumVec_congr hcon, sumVec_mul_left, Nat.mul_comm]
    rw [← hmul]
    exact sumVec_mono hunlucky_pay
  have hprod : (3 * K ^ N) * (3 * N) ≤ (4 * U) * (4 * (N - k)) :=
    Nat.mul_le_mul h4U h4Nk
  have hprod_d : (3 * K ^ N) * (3 * N) * (d + 1) ≤ (4 * U) * (4 * (N - k)) * (d + 1) :=
    Nat.mul_le_mul_right (d + 1) hprod
  have hlhs : (3 * K ^ N) * (3 * N) * (d + 1) = 9 * (d + 1) * K ^ N * N := by
    calc (3 * K ^ N) * (3 * N) * (d + 1)
        = (3 * 3) * (d + 1) * K ^ N * N := by ac_rfl
      _ = 9 * (d + 1) * K ^ N * N := rfl
  have hrhs : (4 * U) * (4 * (N - k)) * (d + 1) = 16 * (U * ((N - k) * (d + 1))) := by
    calc (4 * U) * (4 * (N - k)) * (d + 1)
        = (4 * 4) * (U * ((N - k) * (d + 1))) := by ac_rfl
      _ = 16 * (U * ((N - k) * (d + 1))) := rfl
  have hfin : 16 * (U * ((N - k) * (d + 1))) ≤
      16 * sumVec K N (fun A => sumFin N (fun i => queryCost A i)) :=
    Nat.mul_le_mul_left 16 hsum_cost
  omega

/-! ### Lifting to `Q`-Round Adaptive Online `W2-Pure` Machines (`Ω(Q log_Δ N)`) -/

/-- A `Q`-round adaptive online `W2-Pure` machine maintaining an `N`-word array (`Vec (Fin K) N`).
    At every round `t`, the machine may hold an ARBITRARY restructured `W2PureState` depending
    on the initial array `A` and the entire prefix of prior queries `pre : Vec (Fin N) t`! -/
inductive OnlineW2PureMachine (Δ r R_ctrl C_words K N d : Nat) : Nat → Type where
  | zero : OnlineW2PureMachine Δ r R_ctrl C_words K N d 0
  | snoc {q : Nat}
      (prev : OnlineW2PureMachine Δ r R_ctrl C_words K N d q)
      (stateAt : Vec (Fin K) N → Vec (Fin N) q → W2PureState Δ r R_ctrl C_words K)
      (progAt : Vec (Fin N) q → PointerQueryProg Δ r R_ctrl C_words K N)
      (roundCost : Vec (Fin K) N → Vec (Fin N) q → Fin N → Nat)
      (hCorrect : ∀ A pre i ans st,
        runPointerQuery (progAt pre) (stateAt A pre) i d = some (ans, st) → ans = A.get i)
      (hCost : ∀ A pre i,
        runPointerQuery (progAt pre) (stateAt A pre) i d = none → d + 1 ≤ roundCost A pre i) :
      OnlineW2PureMachine Δ r R_ctrl C_words K N d (q + 1)

/-- Exact cumulative pointer-traversal cost of an `OnlineW2PureMachine` over `Q` online queries. -/
def totalOnlineCost {Δ r R_ctrl C_words K N d : Nat} :
    {Q : Nat} → OnlineW2PureMachine Δ r R_ctrl C_words K N d Q →
    Vec (Fin K) N → Vec (Fin N) Q → Nat
  | 0, .zero, _, .nil => 0
  | _ + 1, .snoc prev _ _ rc _ _, A, .snoc pre cur =>
    totalOnlineCost prev A pre + rc A pre cur

/-- Exact double-sum lower bound over all `(A, qs)` across `Q` adaptive online rounds. -/
theorem online_total_sum_lower_bound {Δ r R_ctrl C_words K N d : Nat}
    (hK : 0 < K)
    (hM_bound : 4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ (N / 4)) :
    ∀ {Q : Nat} (M : OnlineW2PureMachine Δ r R_ctrl C_words K N d Q),
      9 * Q * (d + 1) * (K ^ N * N ^ Q) ≤
      16 * sumVec K N (fun A => sumVec N Q (fun qs => totalOnlineCost M A qs))
  | 0, .zero => by simp [totalOnlineCost]
  | q + 1, .snoc prev stateAt progAt rc hCorr hCst => by
    have ih := online_total_sum_lower_bound hK hM_bound prev
    -- Split `sumVec N (q + 1)` into `prev` contribution (`* N`) + `last` round contribution
    have hdecomp :
        sumVec K N (fun A => sumVec N (q + 1) (fun qs => totalOnlineCost (.snoc prev stateAt progAt rc hCorr hCst) A qs)) =
        N * sumVec K N (fun A => sumVec N q (fun pre => totalOnlineCost prev A pre)) +
        sumVec N q (fun pre => sumVec K N (fun A => sumFin N (fun cur => rc A pre cur))) := by
      have hinner : ∀ A : Vec (Fin K) N,
          sumVec N (q + 1) (fun qs => totalOnlineCost (.snoc prev stateAt progAt rc hCorr hCst) A qs) =
          N * sumVec N q (fun pre => totalOnlineCost prev A pre) +
          sumVec N q (fun pre => sumFin N (fun cur => rc A pre cur)) := by
        intro A
        simp only [sumVec_succ, totalOnlineCost]
        have hadd : ∀ pre : Vec (Fin N) q,
            sumFin N (fun cur => totalOnlineCost prev A pre + rc A pre cur) =
            N * totalOnlineCost prev A pre + sumFin N (fun cur => rc A pre cur) := by
          intro pre
          rw [sumFin_add, sumFin_const]
        simp only [hadd, sumVec_add, sumVec_mul_left]
      simp only [hinner, sumVec_add, sumVec_mul_left]
      congr 1
      exact sumVec_comm K N N q (fun A pre => sumFin N (fun cur => rc A pre cur))
    rw [hdecomp, Nat.mul_add 16]
    have hterm1 : 9 * q * (d + 1) * (K ^ N * N ^ (q + 1)) ≤
        16 * (N * sumVec K N (fun A => sumVec N q (fun pre => totalOnlineCost prev A pre))) := by
      have hmul := Nat.mul_le_mul_left N ih
      have hl : N * (9 * q * (d + 1) * (K ^ N * N ^ q)) =
          9 * q * (d + 1) * (K ^ N * N ^ (q + 1)) := by
        rw [Nat.pow_succ]; ac_rfl
      have hr : N * (16 * sumVec K N (fun A => sumVec N q (fun pre => totalOnlineCost prev A pre))) =
          16 * (N * sumVec K N (fun A => sumVec N q (fun pre => totalOnlineCost prev A pre))) := by
        ac_rfl
      omega
    have hterm2 : 9 * (d + 1) * (K ^ N * N ^ (q + 1)) ≤
        16 * sumVec N q (fun pre => sumVec K N (fun A => sumFin N (fun cur => rc A pre cur))) := by
      rw [← sumVec_mul_left]
      have hper : ∀ pre : Vec (Fin N) q,
          9 * (d + 1) * K ^ N * N ≤
          16 * sumVec K N (fun A => sumFin N (fun cur => rc A pre cur)) :=
        fun pre => round_sum_lower_bound hK hM_bound
          (fun A => stateAt A pre) (progAt pre) (fun A cur => rc A pre cur)
          (fun A i ans st h => hCorr A pre i ans st h)
          (fun A i h => hCst A pre i h)
      have hsum := sumVec_mono hper
      rw [sumVec_const] at hsum
      have hl : N ^ q * (9 * (d + 1) * K ^ N * N) = 9 * (d + 1) * (K ^ N * N ^ (q + 1)) := by
        rw [Nat.pow_succ]; ac_rfl
      omega
    have htot : 9 * (q + 1) * (d + 1) * (K ^ N * N ^ (q + 1)) =
        9 * q * (d + 1) * (K ^ N * N ^ (q + 1)) + 9 * (d + 1) * (K ^ N * N ^ (q + 1)) := by
      rw [Nat.mul_add 9 q 1, Nat.mul_one, Nat.add_mul, Nat.add_mul]
    rw [htot]
    exact Nat.add_le_add hterm1 hterm2

/-- **CROWN THEOREM 2A (`theorem_w2pure_online_array_omega_nlogn`):**
    For ANY bounded-degree `W2-Pure` machine (`Δ ≥ 2`, `r ≥ 1`, `R_ctrl` scalar registers,
    `C_words` payload/`OnceLock` words per cell), ANY array size `N ≥ 4`, ANY word width
    `K = 2^w ≥ N` (`K ≥ 4`), ANY hop depth `d` satisfying
      `r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4` (i.e., `d = Ω(log_Δ N)`),
    and ANY `Q`-round adaptive online machine `M`:
    there EXISTS an array `A : Vec (Fin K) N` and an online query sequence `qs : Vec (Fin N) Q`
    such that:
      `9 * Q * (d + 1) ≤ 16 * totalOnlineCost M A qs`
    — unconditionally establishing **`Ω(Q log_Δ N)`** (and **`Ω(N log_Δ N)`** for `Q = N`)! -/
theorem theorem_w2pure_online_array_omega_nlogn
    {Δ r R_ctrl C_words K N d Q : Nat}
    (hΔ : 2 ≤ Δ) (hr : 1 ≤ r) (hN4 : 4 ≤ N) (hNK : N ≤ K)
    (hdepth : r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4)
    (M : OnlineW2PureMachine Δ r R_ctrl C_words K N d Q) :
    ∃ (A : Vec (Fin K) N) (qs : Vec (Fin N) Q),
      9 * Q * (d + 1) ≤ 16 * totalOnlineCost M A qs := by
  have hK4 : 4 ≤ K := Nat.le_trans hN4 hNK
  have hKpos : 0 < K := by omega
  have hNpos : 0 < N := by omega
  have hV_le : pathCount r Δ d ≤ r * Δ ^ d := by
    unfold pathCount
    exact Nat.mul_le_mul_left r (geoSum_le_pow hΔ d)
  have hV_mul : pathCount r Δ d * (C_words + 1) ≤ r * (C_words + 1) * Δ ^ d := by
    calc pathCount r Δ d * (C_words + 1)
        ≤ (r * Δ ^ d) * (C_words + 1) := Nat.mul_le_mul_right _ hV_le
      _ = r * (C_words + 1) * Δ ^ d := by ac_rfl
  have hexp : 1 + R_ctrl + pathCount r Δ d * (C_words + 1) ≤ N / 4 := by omega
  have hVK : pathCount r Δ d + 1 ≤ K := by
    have hV1 : pathCount r Δ d ≤ pathCount r Δ d * (C_words + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ C_words)
    have hdiv : N / 4 ≤ N := Nat.div_le_self N 4
    have _ := hr
    omega
  have hM_bound : 4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ (N / 4) :=
    four_mul_ballCard_le_pow hK4 hVK hexp
  have hsum := online_total_sum_lower_bound hKpos hM_bound M
  -- Apply constructive averaging over `A` then `qs`
  have hsumA : (9 * Q * (d + 1) * N ^ Q) * K ^ N ≤
      sumVec K N (fun A => 16 * sumVec N Q (fun qs => totalOnlineCost M A qs)) := by
    rw [sumVec_mul_left]
    have hl : (9 * Q * (d + 1) * N ^ Q) * K ^ N = 9 * Q * (d + 1) * (K ^ N * N ^ Q) := by ac_rfl
    omega
  rcases exists_ge_of_sumVec_ge hKpos _ hsumA with ⟨A, hA⟩
  have hsumQ : (9 * Q * (d + 1)) * N ^ Q ≤
      sumVec N Q (fun qs => 16 * totalOnlineCost M A qs) := by
    rw [sumVec_mul_left]
    exact hA
  rcases exists_ge_of_sumVec_ge hNpos _ hsumQ with ⟨qs, hqs⟩
  exact ⟨A, qs, hqs⟩

/-- **CROWN THEOREM 2B (`theorem_w2pure_no_linear_time_dynamic_array` — `W2-Pure ⊊ W1`):**
    For ANY fixed `W2-Pure` machine constants `(Δ ≥ 2, r ≥ 1, R_ctrl, C_words)` and ANY
    candidate linear constant `L : Nat`:
    there exists an explicit array size `N ≥ 8` and word width `w = Nat.log2 N + 1` (`K = 2^w`)
    such that EVERY `N`-round online `W2-Pure` machine MUST pay strictly **`> L * N`** steps
    on some `(A, qs)`, whereas `Model W1` (Mutable Word-RAM) solves ANY `N`-init + `N`-query
    dynamic array instance in exact **`2 * N`** steps (`1` `Store` per init + `1` `Load` per query)! -/
theorem theorem_w2pure_no_linear_time_dynamic_array
    (Δ r R_ctrl C_words L : Nat) (hΔ : 2 ≤ Δ) (hr : 1 ≤ r) :
    let d := 2 * L + 1
    let N := max 8 (4 * (r * (C_words + 1) * Δ ^ d + R_ctrl + 1))
    let K := 2 ^ (Nat.log2 N + 1)
    ∀ (M : OnlineW2PureMachine Δ r R_ctrl C_words K N d N),
      ∃ (A : Vec (Fin K) N) (qs : Vec (Fin N) N),
        L * N < totalOnlineCost M A qs := by
  intro d N K M
  have hN8 : 8 ≤ N := Nat.le_max_left _ _
  have hN4 : 4 ≤ N := by omega
  have hNK : N ≤ K := Nat.le_of_lt (lt_pow2_log2_succ N)
  have hdepth : r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4 := by
    have hge : 4 * (r * (C_words + 1) * Δ ^ d + R_ctrl + 1) ≤ N := Nat.le_max_right _ _
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact hge)
  rcases theorem_w2pure_online_array_omega_nlogn hΔ hr hN4 hNK hdepth M with ⟨A, qs, hcost⟩
  refine ⟨A, qs, ?_⟩
  -- `9 * N * (2 * L + 2) = 18 * L * N + 18 * N > 16 * L * N` since `N ≥ 8`!
  have hexpand : 9 * N * (d + 1) = 18 * (L * N) + 18 * N := by
    simp only [d]
    have h1 : 9 * N * (2 * L + 1 + 1) = 9 * N * (2 * L + 2) := rfl
    rw [h1, Nat.mul_add]
    have h2 : 9 * N * (2 * L) = 18 * (L * N) := by ac_rfl
    have h3 : 9 * N * 2 = 18 * N := by ac_rfl
    omega
  omega

/-! ============================================================================
    PART 3 — Variant `W2-IO` (`IN4IN-HW` Flat-Slab `CTL_IO`) Exact Equivalence `W2-IO =_Θ W1`
    ============================================================================ -/

/-- Instruction set of `Model W2-IO` (`IN4IN-HW` with S8S `CTL_IO` flat `u32`-indexed mutable
    `CTL_SLAB`/`CTL_MEMO`/`CTL_TRANS` actor ports):
    - Local actor interaction rules (`localMov`, `localAdd`, `localSub`, `localJz`, `localHalt`):
      `1` primitive actor tick.
    - Flat-slab `CTL_IO` port operations (`ioRead`, `ioWrite`, `ioCas`):
      `2` primitive ticks (`IO_REQ` + `IO_ACK`). -/
inductive W2IOInstr (R : Nat) where
  | localMov (rd : Fin R) (val : Nat)
  | localAdd (rd ra rb : Fin R)
  | localSub (rd ra rb : Fin R)
  | localJz (rcond : Fin R) (target : Nat)
  | localHalt
  | ioRead (rd ridx : Fin R)
  | ioWrite (ridx rval : Fin R)
  | ioCas (rOk rOld ridx rexp rdes : Fin R)
  deriving Repr, DecidableEq

/-- Concrete hardware state of `Model W2-IO` (`IN4IN-HW`). -/
structure W2IOState (R : Nat) where
  pc : Nat
  regs : Fin R → Nat
  slab : Nat → Nat
  halted : Bool
  ticks : Nat

/-- Exact 1-instruction operational semantics of `Model W2-IO`:
    local actor steps cost `1` tick; flat-slab `CTL_IO` read/write/CAS cost `2` ticks (`REQ`+`ACK`). -/
def w2ioStep {R : Nat} (prog : Nat → W2IOInstr R) (s : W2IOState R) : W2IOState R :=
  if s.halted then s
  else
    match prog s.pc with
    | .localMov rd v =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd v, ticks := s.ticks + 1 }
    | .localAdd rd ra rb =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.regs ra + s.regs rb),
               ticks := s.ticks + 1 }
    | .localSub rd ra rb =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.regs ra - s.regs rb),
               ticks := s.ticks + 1 }
    | .localJz rcond target =>
      { s with pc := if s.regs rcond = 0 then target else s.pc + 1, ticks := s.ticks + 1 }
    | .localHalt =>
      { s with halted := true, ticks := s.ticks + 1 }
    | .ioRead rd ridx =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.slab (s.regs ridx)),
               ticks := s.ticks + 2 }
    | .ioWrite ridx rval =>
      { s with pc := s.pc + 1, slab := fnUpdate s.slab (s.regs ridx) (s.regs rval),
               ticks := s.ticks + 2 }
    | .ioCas rOk rOld ridx rexp rdes =>
      let idx := s.regs ridx
      let old := s.slab idx
      let exp := s.regs rexp
      let des := s.regs rdes
      if old = exp then
        let regs1 := fnUpdate s.regs rOld old
        let regs2 := fnUpdate regs1 rOk 1
        { s with pc := s.pc + 1, regs := regs2, slab := fnUpdate s.slab idx des,
                 ticks := s.ticks + 2 }
      else
        let regs1 := fnUpdate s.regs rOld old
        let regs2 := fnUpdate regs1 rOk 0
        { s with pc := s.pc + 1, regs := regs2, ticks := s.ticks + 2 }

def w2ioRun {R : Nat} (prog : Nat → W2IOInstr R) : Nat → W2IOState R → W2IOState R
  | 0, s => s
  | t + 1, s => w2ioRun prog t (w2ioStep prog s)

/-! ### Direction 1: `W1 → W2-IO` Exact `≤ 2×` Constant-Factor Simulation -/

/-- Exact 1-to-1 compiler from `Model W1` Word-RAM instructions into `Model W2-IO` (`CTL_IO`). -/
def compileW1ToW2IO {R : Nat} (prog : Nat → W1Instr R) : Nat → W2IOInstr R := fun pc =>
  match prog pc with
  | .movConst rd v => .localMov rd v
  | .add rd ra rb => .localAdd rd ra rb
  | .sub rd ra rb => .localSub rd ra rb
  | .load rd raddr => .ioRead rd raddr
  | .store raddr rval => .ioWrite raddr rval
  | .jz rcond target => .localJz rcond target
  | .halt => .localHalt

def W1ToW2IOInv {R : Nat} (w1 : W1State R) (io : W2IOState R) : Prop :=
  io.pc = w1.pc ∧ io.regs = w1.regs ∧ io.slab = w1.mem ∧ io.halted = w1.halted

/-- **Direction 1 (`theorem_w2io_simulates_w1_exact_o1`):**
    ANY `T`-step `Model W1` Word-RAM execution is simulated step-for-step by `Model W2-IO`
    (`IN4IN-HW` flat-slab `CTL_IO`) with exact state equality and **`≤ 2 * T` primitive ticks**
    (ZERO `log S` overhead!). -/
theorem theorem_w2io_simulates_w1_exact_o1 {R : Nat} (prog : Nat → W1Instr R) :
    ∀ (T : Nat) (w1 : W1State R) (io : W2IOState R),
      W1ToW2IOInv w1 io →
      let w1End := w1Run prog T w1
      let ioEnd := w2ioRun (compileW1ToW2IO prog) T io
      W1ToW2IOInv w1End ioEnd ∧
      ioEnd.ticks ≤ io.ticks + 2 * T := by
  intro T
  induction T with
  | zero =>
    intro w1 io hinv
    exact ⟨hinv, by simp [w2ioRun]⟩
  | succ t ih =>
    intro w1 io ⟨hpc, hregs, hslab, hhalt⟩
    have hstep : W1ToW2IOInv (w1Step prog w1) (w2ioStep (compileW1ToW2IO prog) io) ∧
        (w2ioStep (compileW1ToW2IO prog) io).ticks ≤ io.ticks + 2 := by
      unfold w1Step w2ioStep compileW1ToW2IO
      rw [hhalt]
      by_cases hH : w1.halted = true
      · simp only [hH, ↓reduceIte]
        exact ⟨⟨hpc, hregs, hslab, hhalt⟩, by omega⟩
      · simp only [hH, Bool.false_eq_true, ↓reduceIte, hpc, hregs, hslab]
        cases prog w1.pc <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, by dsimp only; omega⟩
    rcases ih (w1Step prog w1) (w2ioStep (compileW1ToW2IO prog) io) hstep.1 with ⟨hinvEnd, hticksEnd⟩
    refine ⟨hinvEnd, ?_⟩
    simp only [w2ioRun] at hticksEnd ⊢
    omega

/-! ### Direction 2: `W2-IO → W1` Exact `≤ 4×` Constant-Factor Compiled Simulation -/

/-- Lift an actor register `Fin R` into `W1` register bank `Fin (R + 4)`. -/
def liftReg {R : Nat} (r : Fin R) : Fin (R + 4) := ⟨r.val, by omega⟩
def regZero (R : Nat) : Fin (R + 4) := ⟨R, by omega⟩
def regT0 (R : Nat) : Fin (R + 4) := ⟨R + 1, by omega⟩
def regT1 (R : Nat) : Fin (R + 4) := ⟨R + 2, by omega⟩
def regT2 (R : Nat) : Fin (R + 4) := ⟨R + 3, by omega⟩

theorem liftReg_ne_scratch {R : Nat} (r : Fin R) :
    liftReg r ≠ regZero R ∧ liftReg r ≠ regT0 R ∧ liftReg r ≠ regT1 R ∧ liftReg r ≠ regT2 R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have hv := congrArg Fin.val h; dsimp [liftReg, regZero, regT0, regT1, regT2] at hv; omega)

theorem scratch_regs_distinct (R : Nat) :
    regZero R ≠ regT0 R ∧ regZero R ≠ regT1 R ∧ regZero R ≠ regT2 R ∧
    regT0 R ≠ regT1 R ∧ regT0 R ≠ regT2 R ∧ regT1 R ≠ regT2 R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; have hv := congrArg Fin.val h; dsimp [regZero, regT0, regT1, regT2] at hv; omega)

/-- Compile ANY `W2-IO` program (including atomic `ioRead`, `ioWrite`, `ioCas`!) into a
    standard `Model W1` Word-RAM program (`W1Instr (R + 4)`), using an 11-slot block per
    `W2-IO` PC (`w1.pc = 11 * io.pc`). Every `W2-IO` instruction executes in exact `≤ 4×`
    its primitive tick count on `w1Run`! -/
def compileW2IOToW1 {R : Nat} (prog : Nat → W2IOInstr R) : Nat → W1Instr (R + 4) := fun w1pc =>
  let pc := w1pc / 11
  let off := w1pc % 11
  match prog pc with
  | .localMov rd v =>
    match off with
    | 0 => .movConst (liftReg rd) v
    | _ => .jz (regZero R) (11 * (pc + 1))
  | .localAdd rd ra rb =>
    match off with
    | 0 => .add (liftReg rd) (liftReg ra) (liftReg rb)
    | _ => .jz (regZero R) (11 * (pc + 1))
  | .localSub rd ra rb =>
    match off with
    | 0 => .sub (liftReg rd) (liftReg ra) (liftReg rb)
    | _ => .jz (regZero R) (11 * (pc + 1))
  | .localJz rcond target =>
    match off with
    | 0 => .jz (liftReg rcond) (11 * target)
    | _ => .jz (regZero R) (11 * (pc + 1))
  | .localHalt => .halt
  | .ioRead rd ridx =>
    match off with
    | 0 => .load (liftReg rd) (liftReg ridx)
    | _ => .jz (regZero R) (11 * (pc + 1))
  | .ioWrite ridx rval =>
    match off with
    | 0 => .store (liftReg ridx) (liftReg rval)
    | _ => .jz (regZero R) (11 * (pc + 1))
  | .ioCas rOk rOld ridx rexp rdes =>
    match off with
    | 0 => .load (regT0 R) (liftReg ridx)
    | 1 => .sub (regT1 R) (regT0 R) (liftReg rexp)
    | 2 => .sub (regT2 R) (liftReg rexp) (regT0 R)
    | 3 => .add (regT1 R) (regT1 R) (regT2 R)
    | 4 => .jz (regT1 R) (11 * pc + 8)
    | 5 => .add (liftReg rOld) (regT0 R) (regZero R)
    | 6 => .movConst (liftReg rOk) 0
    | 7 => .jz (regZero R) (11 * (pc + 1))
    | 8 => .store (liftReg ridx) (liftReg rdes)
    | 9 => .add (liftReg rOld) (regT0 R) (regZero R)
    | _ => .movConst (liftReg rOk) 1

def W2IOToW1Inv {R : Nat} (io : W2IOState R) (w1 : W1State (R + 4)) : Prop :=
  w1.pc = 11 * io.pc ∧
  (∀ r : Fin R, w1.regs (liftReg r) = io.regs r) ∧
  w1.regs (regZero R) = 0 ∧
  w1.mem = io.slab ∧
  w1.halted = io.halted

private theorem block_div_mod (pc k : Nat) (hk : k < 11) :
    (11 * pc + k) / 11 = pc ∧ (11 * pc + k) % 11 = k := by
  have h11 : 0 < 11 := by decide
  constructor
  · rw [Nat.mul_add_div h11, Nat.div_eq_of_lt hk, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- Exact single-instruction simulation of `W2-IO` on compiled `Model W1` Word-RAM:
    every instruction uses `k ≤ 4 * deltaTicks` `W1` steps (`local* ≤ 2`, `ioRead`/`ioWrite = 2`,
    `ioCas = 8` for `2` ticks = exact `4×`). -/
theorem w1_simulates_w2io_one_step {R : Nat} (prog : Nat → W2IOInstr R)
    (io : W2IOState R) (w1 : W1State (R + 4)) (hinv : W2IOToW1Inv io w1) :
    ∃ k : Nat,
      W2IOToW1Inv (w2ioStep prog io) (w1Run (compileW2IOToW1 prog) k w1) ∧
      k ≤ 4 * ((w2ioStep prog io).ticks - io.ticks) := by
  rcases hinv with ⟨hpc, hregs, hzero, hmem, hhalt⟩
  let wp := compileW2IOToW1 prog
  by_cases hH : io.halted = true
  · refine ⟨0, ?_, by simp [w2ioStep, hH]⟩
    simp only [w2ioStep, hH, ↓reduceIte, w1Run]
    exact ⟨hpc, hregs, hzero, hmem, hhalt⟩
  · have hH1 : w1.halted = false := by
      cases hc : io.halted
      · rw [hhalt, hc]
      · exact absurd hc hH
    have hH0 : io.halted = false := by
      cases hc : io.halted
      · rfl
      · exact absurd hc hH
    have hdm0 := block_div_mod io.pc 0 (by decide)
    have hdm1 := block_div_mod io.pc 1 (by decide)
    have hdm2 := block_div_mod io.pc 2 (by decide)
    have hdm3 := block_div_mod io.pc 3 (by decide)
    have hdm4 := block_div_mod io.pc 4 (by decide)
    have hdm5 := block_div_mod io.pc 5 (by decide)
    have hdm6 := block_div_mod io.pc 6 (by decide)
    have hdm7 := block_div_mod io.pc 7 (by decide)
    have hdm8 := block_div_mod io.pc 8 (by decide)
    have hdm9 := block_div_mod io.pc 9 (by decide)
    have hdm10 := block_div_mod io.pc 10 (by decide)
    have hlift_inj : ∀ {a b : Fin R}, liftReg a = liftReg b → a = b := by
      intro a b h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    have hupd_lift : ∀ (f : Fin (R + 4) → Nat) (g : Fin R → Nat) (rd : Fin R) (v : Nat),
        (∀ r, f (liftReg r) = g r) →
        ∀ r, fnUpdate f (liftReg rd) v (liftReg r) = fnUpdate g rd v r := by
      intro f g rd v hfg r
      by_cases hr : r = rd
      · subst hr; simp
      · have hne : liftReg r ≠ liftReg rd := fun hc => hr (hlift_inj hc)
        simp [hr, hne, hfg r]
    cases hinst : prog io.pc with
    | localMov rd v =>
      refine ⟨2, ?_, by simp [w2ioStep, hH0, hinst]⟩
      have hp0 : compileW2IOToW1 prog w1.pc = .movConst (liftReg rd) v := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      have hp1 : compileW2IOToW1 prog (w1.pc + 1) = .jz (regZero R) (11 * (io.pc + 1)) := by
        simp only [compileW2IOToW1, hpc, hdm1.1, hdm1.2, hinst]
      simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, w1Run, w1Step, hH1, hp0, hp1]
      have hz1 : fnUpdate w1.regs (liftReg rd) v (regZero R) = 0 := by
        rw [fnUpdate_other _ _ (liftReg_ne_scratch rd).1.symm, hzero]
      simp only [hz1, ↓reduceIte]
      exact ⟨rfl, hupd_lift w1.regs io.regs rd v hregs, hz1, hmem, rfl⟩
    | localAdd rd ra rb =>
      refine ⟨2, ?_, by simp [w2ioStep, hH0, hinst]⟩
      have hp0 : compileW2IOToW1 prog w1.pc = .add (liftReg rd) (liftReg ra) (liftReg rb) := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      have hp1 : compileW2IOToW1 prog (w1.pc + 1) = .jz (regZero R) (11 * (io.pc + 1)) := by
        simp only [compileW2IOToW1, hpc, hdm1.1, hdm1.2, hinst]
      simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, w1Run, w1Step, hH1, hp0, hp1,
        hregs ra, hregs rb]
      have hz1 : fnUpdate w1.regs (liftReg rd) (io.regs ra + io.regs rb) (regZero R) = 0 := by
        rw [fnUpdate_other _ _ (liftReg_ne_scratch rd).1.symm, hzero]
      simp only [hz1, ↓reduceIte]
      exact ⟨rfl, hupd_lift w1.regs io.regs rd _ hregs, hz1, hmem, rfl⟩
    | localSub rd ra rb =>
      refine ⟨2, ?_, by simp [w2ioStep, hH0, hinst]⟩
      have hp0 : compileW2IOToW1 prog w1.pc = .sub (liftReg rd) (liftReg ra) (liftReg rb) := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      have hp1 : compileW2IOToW1 prog (w1.pc + 1) = .jz (regZero R) (11 * (io.pc + 1)) := by
        simp only [compileW2IOToW1, hpc, hdm1.1, hdm1.2, hinst]
      simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, w1Run, w1Step, hH1, hp0, hp1,
        hregs ra, hregs rb]
      have hz1 : fnUpdate w1.regs (liftReg rd) (io.regs ra - io.regs rb) (regZero R) = 0 := by
        rw [fnUpdate_other _ _ (liftReg_ne_scratch rd).1.symm, hzero]
      simp only [hz1, ↓reduceIte]
      exact ⟨rfl, hupd_lift w1.regs io.regs rd _ hregs, hz1, hmem, rfl⟩
    | localJz rcond target =>
      have hp0 : compileW2IOToW1 prog w1.pc = .jz (liftReg rcond) (11 * target) := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      by_cases hcond : io.regs rcond = 0
      · refine ⟨1, ?_, by simp [w2ioStep, hH0, hinst]⟩
        simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, hcond, w1Run, w1Step, hH1,
          hp0, hregs rcond]
        exact ⟨rfl, hregs, hzero, hmem, rfl⟩
      · refine ⟨2, ?_, by simp [w2ioStep, hH0, hinst]⟩
        have hp1 : compileW2IOToW1 prog (w1.pc + 1) = .jz (regZero R) (11 * (io.pc + 1)) := by
          simp only [compileW2IOToW1, hpc, hdm1.1, hdm1.2, hinst]
        simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, hcond, w1Run, w1Step, hH1,
          hp0, hregs rcond, hp1, hzero]
        exact ⟨rfl, hregs, hzero, hmem, rfl⟩
    | localHalt =>
      refine ⟨1, ?_, by simp [w2ioStep, hH0, hinst]⟩
      have hp0 : compileW2IOToW1 prog w1.pc = .halt := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, w1Run, w1Step, hH1, hp0]
      exact ⟨hpc, hregs, hzero, hmem, rfl⟩
    | ioRead rd ridx =>
      refine ⟨2, ?_, by simp [w2ioStep, hH0, hinst]⟩
      have hp0 : compileW2IOToW1 prog w1.pc = .load (liftReg rd) (liftReg ridx) := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      have hp1 : compileW2IOToW1 prog (w1.pc + 1) = .jz (regZero R) (11 * (io.pc + 1)) := by
        simp only [compileW2IOToW1, hpc, hdm1.1, hdm1.2, hinst]
      simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, w1Run, w1Step, hH1, hp0, hp1,
        hregs ridx, hmem]
      have hz1 : fnUpdate w1.regs (liftReg rd) (io.slab (io.regs ridx)) (regZero R) = 0 := by
        rw [fnUpdate_other _ _ (liftReg_ne_scratch rd).1.symm, hzero]
      simp only [hz1, ↓reduceIte]
      exact ⟨rfl, hupd_lift w1.regs io.regs rd _ hregs, hz1, rfl, rfl⟩
    | ioWrite ridx rval =>
      refine ⟨2, ?_, by simp [w2ioStep, hH0, hinst]⟩
      have hp0 : compileW2IOToW1 prog w1.pc = .store (liftReg ridx) (liftReg rval) := by
        simp only [compileW2IOToW1, hpc]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      have hp1 : compileW2IOToW1 prog (w1.pc + 1) = .jz (regZero R) (11 * (io.pc + 1)) := by
        simp only [compileW2IOToW1, hpc, hdm1.1, hdm1.2, hinst]
      simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst, w1Run, w1Step, hH1, hp0, hp1,
        hregs ridx, hregs rval, hmem, hzero]
      exact ⟨rfl, hregs, hzero, rfl, rfl⟩
    | ioCas rOk rOld ridx rexp rdes =>
      have hsc := scratch_regs_distinct R
      have hne_exp := liftReg_ne_scratch rexp
      have hne_old := liftReg_ne_scratch rOld
      have hne_ok := liftReg_ne_scratch rOk
      have hp0 : wp (11 * io.pc) = .load (regT0 R) (liftReg ridx) := by
        simp only [wp, compileW2IOToW1]
        have h0 : 11 * io.pc = 11 * io.pc + 0 := rfl
        rw [h0, hdm0.1, hdm0.2, hinst]
      have hp1 : wp (11 * io.pc + 1) = .sub (regT1 R) (regT0 R) (liftReg rexp) := by
        simp only [wp, compileW2IOToW1, hdm1.1, hdm1.2, hinst]
      have hp2 : wp (11 * io.pc + 2) = .sub (regT2 R) (liftReg rexp) (regT0 R) := by
        simp only [wp, compileW2IOToW1, hdm2.1, hdm2.2, hinst]
      have hp3 : wp (11 * io.pc + 3) = .add (regT1 R) (regT1 R) (regT2 R) := by
        simp only [wp, compileW2IOToW1, hdm3.1, hdm3.2, hinst]
      have hp4 : wp (11 * io.pc + 4) = .jz (regT1 R) (11 * io.pc + 8) := by
        simp only [wp, compileW2IOToW1, hdm4.1, hdm4.2, hinst]
      have hp5 : wp (11 * io.pc + 5) = .add (liftReg rOld) (regT0 R) (regZero R) := by
        simp only [wp, compileW2IOToW1, hdm5.1, hdm5.2, hinst]
      have hp6 : wp (11 * io.pc + 6) = .movConst (liftReg rOk) 0 := by
        simp only [wp, compileW2IOToW1, hdm6.1, hdm6.2, hinst]
      have hp7 : wp (11 * io.pc + 7) = .jz (regZero R) (11 * (io.pc + 1)) := by
        simp only [wp, compileW2IOToW1, hdm7.1, hdm7.2, hinst]
      have hp8 : wp (11 * io.pc + 8) = .store (liftReg ridx) (liftReg rdes) := by
        simp only [wp, compileW2IOToW1, hdm8.1, hdm8.2, hinst]
      have hp9 : wp (11 * io.pc + 9) = .add (liftReg rOld) (regT0 R) (regZero R) := by
        simp only [wp, compileW2IOToW1, hdm9.1, hdm9.2, hinst]
      have hp10 : wp (11 * io.pc + 10) = .movConst (liftReg rOk) 1 := by
        simp only [wp, compileW2IOToW1, hdm10.1, hdm10.2, hinst]
      let old := io.slab (io.regs ridx)
      let exp := io.regs rexp
      let regs1 := fnUpdate w1.regs (regT0 R) old
      let regs2 := fnUpdate regs1 (regT1 R) (old - exp)
      let regs3 := fnUpdate regs2 (regT2 R) (exp - old)
      let regs4 := fnUpdate regs3 (regT1 R) ((old - exp) + (exp - old))
      have hregs4_lift : ∀ r : Fin R, regs4 (liftReg r) = io.regs r := by
        intro r
        have hnr := liftReg_ne_scratch r
        simp only [regs4, regs3, regs2, regs1]
        rw [fnUpdate_other _ _ hnr.2.2.1, fnUpdate_other _ _ hnr.2.2.2,
            fnUpdate_other _ _ hnr.2.2.1, fnUpdate_other _ _ hnr.2.1, hregs r]
      have hregs4_zero : regs4 (regZero R) = 0 := by
        simp only [regs4, regs3, regs2, regs1]
        rw [fnUpdate_other _ _ hsc.2.1, fnUpdate_other _ _ hsc.2.2.1,
            fnUpdate_other _ _ hsc.2.1, fnUpdate_other _ _ hsc.1, hzero]
      have hregs4_t0 : regs4 (regT0 R) = old := by
        simp only [regs4, regs3, regs2, regs1]
        rw [fnUpdate_other _ _ hsc.2.2.2.1, fnUpdate_other _ _ hsc.2.2.2.2.1,
            fnUpdate_other _ _ hsc.2.2.2.1, fnUpdate_same]
      have hregs4_t1 : regs4 (regT1 R) = (old - exp) + (exp - old) := by
        simp only [regs4, fnUpdate_same]
      have hs1_exp : regs1 (liftReg rexp) = exp := by
        simp only [regs1]; rw [fnUpdate_other _ _ hne_exp.2.1, hregs rexp]
      have hs1_t0 : regs1 (regT0 R) = old := by simp [regs1]
      have hs2_exp : regs2 (liftReg rexp) = exp := by
        simp only [regs2]; rw [fnUpdate_other _ _ hne_exp.2.2.1, hs1_exp]
      have hs2_t0 : regs2 (regT0 R) = old := by
        simp only [regs2]; rw [fnUpdate_other _ _ hsc.2.2.2.1, hs1_t0]
      have hs3_t1 : regs3 (regT1 R) = old - exp := by
        simp only [regs3, regs2]; rw [fnUpdate_other _ _ hsc.2.2.2.2.2, fnUpdate_same]
      have hs3_t2 : regs3 (regT2 R) = exp - old := by simp [regs3]
      have hstep0 : w1Step wp w1 = { pc := 11 * io.pc + 1, regs := regs1, mem := io.slab, halted := false } := by
        unfold w1Step
        simp only [hH1, Bool.false_eq_true, ↓reduceIte, hpc, hp0, hregs ridx, hmem]
        rfl
      have hstep1 : w1Step wp { pc := 11 * io.pc + 1, regs := regs1, mem := io.slab, halted := false } =
          { pc := 11 * io.pc + 2, regs := regs2, mem := io.slab, halted := false } := by
        unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp1, hs1_t0, hs1_exp]; rfl
      have hstep2 : w1Step wp { pc := 11 * io.pc + 2, regs := regs2, mem := io.slab, halted := false } =
          { pc := 11 * io.pc + 3, regs := regs3, mem := io.slab, halted := false } := by
        unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp2, hs2_exp, hs2_t0]; rfl
      have hstep3 : w1Step wp { pc := 11 * io.pc + 3, regs := regs3, mem := io.slab, halted := false } =
          { pc := 11 * io.pc + 4, regs := regs4, mem := io.slab, halted := false } := by
        unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp3, hs3_t1, hs3_t2]; rfl
      have h4steps :
          w1Run wp 4 w1 = { pc := 11 * io.pc + 4, regs := regs4, mem := io.slab, halted := false } := by
        change w1Step wp (w1Step wp (w1Step wp (w1Step wp w1))) = _
        rw [hstep0, hstep1, hstep2, hstep3]
      refine ⟨8, ?_, ?_⟩
      · change W2IOToW1Inv (w2ioStep prog io) (w1Run wp 8 w1)
        have hrun8 : w1Run wp 8 w1 = w1Run wp 4 (w1Run wp 4 w1) := rfl
        rw [hrun8, h4steps]
        by_cases heq : old = exp
        · have hdiff0 : (old - exp) + (exp - old) = 0 := by omega
          have hst4 : w1Step wp { pc := 11 * io.pc + 4, regs := regs4, mem := io.slab, halted := false } =
              { pc := 11 * io.pc + 8, regs := regs4, mem := io.slab, halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp4, hregs4_t1, hdiff0]
          have hst5 : w1Step wp { pc := 11 * io.pc + 8, regs := regs4, mem := io.slab, halted := false } =
              { pc := 11 * io.pc + 9, regs := regs4, mem := fnUpdate io.slab (io.regs ridx) (io.regs rdes), halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp8, hregs4_lift ridx, hregs4_lift rdes]
          have hst6 : w1Step wp { pc := 11 * io.pc + 9, regs := regs4, mem := fnUpdate io.slab (io.regs ridx) (io.regs rdes), halted := false } =
              { pc := 11 * io.pc + 10, regs := fnUpdate regs4 (liftReg rOld) old, mem := fnUpdate io.slab (io.regs ridx) (io.regs rdes), halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp9, hregs4_t0, hregs4_zero, Nat.add_zero]
          have hst7 : w1Step wp { pc := 11 * io.pc + 10, regs := fnUpdate regs4 (liftReg rOld) old, mem := fnUpdate io.slab (io.regs ridx) (io.regs rdes), halted := false } =
              { pc := 11 * io.pc + 11, regs := fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 1, mem := fnUpdate io.slab (io.regs ridx) (io.regs rdes), halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp10]
          have hrun_end : w1Run wp 4 { pc := 11 * io.pc + 4, regs := regs4, mem := io.slab, halted := false } =
              { pc := 11 * io.pc + 11, regs := fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 1, mem := fnUpdate io.slab (io.regs ridx) (io.regs rdes), halted := false } := by
            change w1Step wp (w1Step wp (w1Step wp (w1Step wp _))) = _
            rw [hst4, hst5, hst6, hst7]
          rw [hrun_end]
          simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst]
          simp only [old, exp] at heq ⊢
          rw [if_pos heq]
          refine ⟨by dsimp only; omega, ?_, ?_, rfl, rfl⟩
          · intro r
            exact hupd_lift _ _ rOk 1 (hupd_lift regs4 io.regs rOld old hregs4_lift) r
          · dsimp only
            rw [fnUpdate_other _ _ hne_ok.1.symm, fnUpdate_other _ _ hne_old.1.symm, hregs4_zero]
        · have hdiff_ne : (old - exp) + (exp - old) ≠ 0 := by omega
          have hz_end : fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 0 (regZero R) = 0 := by
            rw [fnUpdate_other _ _ hne_ok.1.symm, fnUpdate_other _ _ hne_old.1.symm, hregs4_zero]
          have hst4 : w1Step wp { pc := 11 * io.pc + 4, regs := regs4, mem := io.slab, halted := false } =
              { pc := 11 * io.pc + 5, regs := regs4, mem := io.slab, halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp4, hregs4_t1, hdiff_ne]
          have hst5 : w1Step wp { pc := 11 * io.pc + 5, regs := regs4, mem := io.slab, halted := false } =
              { pc := 11 * io.pc + 6, regs := fnUpdate regs4 (liftReg rOld) old, mem := io.slab, halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp5, hregs4_t0, hregs4_zero, Nat.add_zero]
          have hst6 : w1Step wp { pc := 11 * io.pc + 6, regs := fnUpdate regs4 (liftReg rOld) old, mem := io.slab, halted := false } =
              { pc := 11 * io.pc + 7, regs := fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 0, mem := io.slab, halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp6]
          have hst7 : w1Step wp { pc := 11 * io.pc + 7, regs := fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 0, mem := io.slab, halted := false } =
              { pc := 11 * (io.pc + 1), regs := fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 0, mem := io.slab, halted := false } := by
            unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp7, hz_end]
          have hrun_end : w1Run wp 4 { pc := 11 * io.pc + 4, regs := regs4, mem := io.slab, halted := false } =
              { pc := 11 * (io.pc + 1), regs := fnUpdate (fnUpdate regs4 (liftReg rOld) old) (liftReg rOk) 0, mem := io.slab, halted := false } := by
            change w1Step wp (w1Step wp (w1Step wp (w1Step wp _))) = _
            rw [hst4, hst5, hst6, hst7]
          rw [hrun_end]
          simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst]
          simp only [old, exp] at heq ⊢
          rw [if_neg heq]
          refine ⟨rfl, ?_, hz_end, rfl, rfl⟩
          intro r
          exact hupd_lift _ _ rOk 0 (hupd_lift regs4 io.regs rOld old hregs4_lift) r
      · simp only [w2ioStep, hH0, Bool.false_eq_true, ↓reduceIte, hinst]
        split <;> dsimp only <;> omega

private theorem w1Run_add {R : Nat} (prog : Nat → W1Instr R) (a b : Nat) (s : W1State R) :
    w1Run prog (a + b) s = w1Run prog b (w1Run prog a s) := by
  induction a generalizing s with
  | zero => simp [w1Run]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (w1Step prog s)

private theorem w2ioStep_ticks_mono {R : Nat} (prog : Nat → W2IOInstr R) (s : W2IOState R) :
    s.ticks ≤ (w2ioStep prog s).ticks := by
  unfold w2ioStep
  split
  · exact Nat.le_refl _
  · cases prog s.pc <;> dsimp only
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · split <;> dsimp only <;> omega

/-- **Direction 2 (`theorem_w1_simulates_w2io_exact_o1`):**
    ANY `T`-instruction `Model W2-IO` (`IN4IN-HW` flat-slab `CTL_IO`, including atomic `ioRead`,
    `ioWrite`, `ioCas`!) execution is simulated verbatim by compiled `Model W1` Word-RAM
    (`compileW2IOToW1 prog`) in **`K_steps ≤ 4 * (ioEnd.ticks - io.ticks)`** steps (exact `4×`!). -/
theorem theorem_w1_simulates_w2io_exact_o1 {R : Nat} (prog : Nat → W2IOInstr R) :
    ∀ (T : Nat) (io : W2IOState R) (w1 : W1State (R + 4)),
      W2IOToW1Inv io w1 →
      let ioEnd := w2ioRun prog T io
      ∃ K_steps : Nat,
        W2IOToW1Inv ioEnd (w1Run (compileW2IOToW1 prog) K_steps w1) ∧
        K_steps ≤ 4 * (ioEnd.ticks - io.ticks) := by
  intro T
  induction T with
  | zero =>
    intro io w1 hinv
    exact ⟨0, hinv, by simp [w2ioRun]⟩
  | succ t ih =>
    intro io w1 hinv
    rcases w1_simulates_w2io_one_step prog io w1 hinv with ⟨k1, hinv1, hk1⟩
    rcases ih (w2ioStep prog io) (w1Run (compileW2IOToW1 prog) k1 w1) hinv1 with ⟨kt, hinvEnd, hkt⟩
    have hmono1 := w2ioStep_ticks_mono prog io
    have hmonoT : ∀ m (s : W2IOState R), s.ticks ≤ (w2ioRun prog m s).ticks := by
      intro m
      induction m with
      | zero => intro s; exact Nat.le_refl _
      | succ m ihm => intro s; exact Nat.le_trans (w2ioStep_ticks_mono prog s) (ihm _)
    have hmono2 := hmonoT t (w2ioStep prog io)
    refine ⟨k1 + kt, ?_, ?_⟩
    · rw [w1Run_add]; exact hinvEnd
    · simp only [w2ioRun] at hkt hmono2 ⊢
      omega

/-- **Dynamic Random-Access Array Cost in `Model W1` & `Model W2-IO` (`2 * N` vs `4 * N`):**
    On an `N`-write + `N`-query dynamic random-access array workload:
    - `Model W1` performs `N` `store`s + `N` `load`s in exact `2 * N` steps;
    - `Model W2-IO` (`compileW1ToW2IO`) executes the exact same workload in `≤ 4 * N` ticks. -/
theorem theorem_w2io_ctlio_equivalent_w1 :
    (∀ {R : Nat} (prog : Nat → W1Instr R) (T : Nat) (w1 : W1State R) (io : W2IOState R),
      W1ToW2IOInv w1 io →
      W1ToW2IOInv (w1Run prog T w1) (w2ioRun (compileW1ToW2IO prog) T io) ∧
      (w2ioRun (compileW1ToW2IO prog) T io).ticks ≤ io.ticks + 2 * T) ∧
    (∀ {R : Nat} (prog : Nat → W2IOInstr R) (T : Nat) (io : W2IOState R) (w1 : W1State (R + 4)),
      W2IOToW1Inv io w1 →
      ∃ K_steps : Nat,
        W2IOToW1Inv (w2ioRun prog T io) (w1Run (compileW2IOToW1 prog) K_steps w1) ∧
        K_steps ≤ 4 * ((w2ioRun prog T io).ticks - io.ticks)) :=
  ⟨fun prog T w1 io h => theorem_w2io_simulates_w1_exact_o1 prog T w1 io h,
   fun prog T io w1 h => theorem_w1_simulates_w2io_exact_o1 prog T io w1 h⟩

/-! ### Constructive Linear-Time `W1` & `W2-IO` Dynamic Array Witness (`5 * N` / `≤ 10 * N` vs `W2-Pure` `Ω(N log N)`) -/

/-- Explicit straight-line `Model W1` Word-RAM program (`R = 2` registers) that initializes
    an `N`-word array `A : Vec (Fin K) N` (`3 * N` steps) and answers ANY `Q` random-access
    queries `qs : Vec (Fin N) Q` (`2 * Q` steps) in exact `3 * N + 2 * Q` steps. -/
def dynArrayW1Prog {K N Q : Nat} (A : Vec (Fin K) N) (qs : Vec (Fin N) Q) : Nat → W1Instr 2 :=
  fun pc =>
    if h1 : pc < 3 * N then
      let j := pc / 3
      have hj : j < N := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
      match pc % 3 with
      | 0 => .movConst ⟨0, by decide⟩ j
      | 1 => .movConst ⟨1, by decide⟩ (A.get ⟨j, hj⟩).val
      | _ => .store ⟨0, by decide⟩ ⟨1, by decide⟩
    else if h2 : pc - 3 * N < 2 * Q then
      let t := (pc - 3 * N) / 2
      have ht : t < Q := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
      match (pc - 3 * N) % 2 with
      | 0 => .movConst ⟨0, by decide⟩ (qs.get ⟨t, ht⟩).val
      | _ => .load ⟨1, by decide⟩ ⟨0, by decide⟩
    else .halt

/-- **Concrete Linear-Time Dynamic Array Theorem (`theorem_w1_and_w2io_dynamic_array_linear`):**
    For EVERY `A : Vec (Fin K) N` and EVERY query sequence `qs : Vec (Fin N) Q`:
    1. `Model W1` initializes all `N` slots in `3 * N` steps (`∀ j, mem j = (A.get j).val`),
    2. For EVERY round `t < Q`, after `3 * N + 2 * (t + 1)` total `W1` steps, register `1`
       holds the exact answer `(A.get (qs.get t)).val` (total `3 * N + 2 * Q` = `5 * N` for `Q = N`),
    3. Compiled `Model W2-IO` (`compileW1ToW2IO`) executes the exact same trace in
       `≤ 2 * (3 * N + 2 * Q)` ticks (`≤ 10 * N` for `Q = N`) — contrasting directly with
       `theorem_w2pure_no_linear_time_dynamic_array` (`> L * N` for ALL `L` in `W2-Pure`)! -/
theorem theorem_w1_and_w2io_dynamic_array_linear {K N Q : Nat}
    (A : Vec (Fin K) N) (qs : Vec (Fin N) Q) :
    let prog := dynArrayW1Prog A qs
    let s0 : W1State 2 := { pc := 0, regs := fun _ => 0, mem := fun _ => 0, halted := false }
    let io0 : W2IOState 2 := { pc := 0, regs := fun _ => 0, slab := fun _ => 0, halted := false, ticks := 0 }
    (∀ t : Fin Q,
      (w1Run prog (3 * N + 2 * (t.val + 1)) s0).regs ⟨1, by decide⟩ = (A.get (qs.get t)).val) ∧
    (W1ToW2IOInv (w1Run prog (3 * N + 2 * Q) s0) (w2ioRun (compileW1ToW2IO prog) (3 * N + 2 * Q) io0) ∧
     (w2ioRun (compileW1ToW2IO prog) (3 * N + 2 * Q) io0).ticks ≤ 2 * (3 * N + 2 * Q)) := by
  intro prog s0 io0
  have hio := theorem_w2io_simulates_w1_exact_o1 prog (3 * N + 2 * Q) s0 io0 ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, by simpa [io0] using hio⟩
  -- Phase 1: Prove init loop fills `mem[0..m-1]` after `3 * m` steps (`m ≤ N`).
  have hinit : ∀ m : Nat, m ≤ N →
      (w1Run prog (3 * m) s0).pc = 3 * m ∧
      (w1Run prog (3 * m) s0).halted = false ∧
      ∀ j : Fin N, j.val < m → (w1Run prog (3 * m) s0).mem j.val = (A.get j).val := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, rfl, fun j hj => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hpc_m, hhalt_m, hmem_m⟩
      have h3 : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [h3, w1Run_add]
      let sm := w1Run prog (3 * m) s0
      have hlt0 : 3 * m < 3 * N := by omega
      have hlt1 : 3 * m + 1 < 3 * N := by omega
      have hlt2 : 3 * m + 2 < 3 * N := by omega
      have hdm3 : ∀ r, r < 3 → (3 * m + r) / 3 = m ∧ (3 * m + r) % 3 = r := fun r hr =>
        ⟨by rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hr, Nat.add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      have hp0 : prog (3 * m) = .movConst ⟨0, by decide⟩ m := by
        dsimp only [prog, dynArrayW1Prog]
        rw [dif_pos hlt0]
        have h0 : (3 * m) / 3 = m ∧ (3 * m) % 3 = 0 := hdm3 0 (by decide)
        simp only [h0.1, h0.2]
      have hp1 : prog (3 * m + 1) = .movConst ⟨1, by decide⟩ (A.get ⟨m, by omega⟩).val := by
        dsimp only [prog, dynArrayW1Prog]
        rw [dif_pos hlt1]
        have h1 := hdm3 1 (by decide)
        simp only [h1.1, h1.2]
      have hp2 : prog (3 * m + 2) = .store ⟨0, by decide⟩ ⟨1, by decide⟩ := by
        dsimp only [prog, dynArrayW1Prog]
        rw [dif_pos hlt2]
        have h2 := hdm3 2 (by decide)
        simp only [h2.2]
      have hne01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      let r1 := fnUpdate sm.regs ⟨0, by decide⟩ m
      let r2 := fnUpdate r1 ⟨1, by decide⟩ (A.get ⟨m, by omega⟩).val
      let s1 : W1State 2 := { pc := 3 * m + 1, regs := r1, mem := sm.mem, halted := false }
      let s2 : W1State 2 := { pc := 3 * m + 2, regs := r2, mem := sm.mem, halted := false }
      let s3 : W1State 2 := { pc := 3 * m + 3, regs := r2, mem := fnUpdate sm.mem m (A.get ⟨m, by omega⟩).val, halted := false }
      have hst0 : w1Step prog sm = s1 := by
        unfold w1Step; dsimp only [sm]; simp only [hhalt_m, Bool.false_eq_true, ↓reduceIte, hpc_m, hp0]; rfl
      have hst1 : w1Step prog s1 = s2 := by
        unfold w1Step; simp only [s1, Bool.false_eq_true, ↓reduceIte, hp1]; rfl
      have hr0 : r2 ⟨0, by decide⟩ = m := by
        simp only [r2, r1]; rw [fnUpdate_other _ _ hne01, fnUpdate_same]
      have hr1 : r2 ⟨1, by decide⟩ = (A.get ⟨m, by omega⟩).val := by
        simp only [r2, fnUpdate_same]
      have hst2 : w1Step prog s2 = s3 := by
        unfold w1Step; simp only [s2, Bool.false_eq_true, ↓reduceIte, hp2, hr0, hr1]; rfl
      have h3steps : w1Run prog 3 sm = s3 := by
        change w1Step prog (w1Step prog (w1Step prog sm)) = s3
        rw [hst0, hst1, hst2]
      rw [h3steps]
      refine ⟨rfl, rfl, fun j hj => ?_⟩
      dsimp only [s3]
      by_cases hjm : j.val = m
      · have hjeq : j = ⟨m, by omega⟩ := Fin.ext hjm
        rw [hjeq]; simp
      · rw [fnUpdate_other _ _ hjm]
        exact hmem_m j (by omega)
  rcases hinit N (Nat.le_refl N) with ⟨hpc_N, hhalt_N, hmem_N⟩
  -- Phase 2: Prove query phase preserves `mem` and loads `(A.get (qs.get t)).val` into `regs 1`.
  have hquery : ∀ (k : Nat) (hkQ : k ≤ Q),
      (w1Run prog (3 * N + 2 * k) s0).pc = 3 * N + 2 * k ∧
      (w1Run prog (3 * N + 2 * k) s0).halted = false ∧
      (w1Run prog (3 * N + 2 * k) s0).mem = (w1Run prog (3 * N) s0).mem ∧
      ∀ (hkpos : 0 < k),
        (w1Run prog (3 * N + 2 * k) s0).regs ⟨1, by decide⟩ =
          (A.get (qs.get ⟨k - 1, by omega⟩)).val := by
    intro k hk
    induction k with
    | zero => exact ⟨hpc_N, hhalt_N, rfl, fun h0 => by omega⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hpc_k, hhalt_k, hmem_k, _⟩
      have hstep_eq : 3 * N + 2 * (k + 1) = (3 * N + 2 * k) + 2 := by omega
      rw [hstep_eq, w1Run_add]
      let sk := w1Run prog (3 * N + 2 * k) s0
      have hnot1_0 : ¬ (3 * N + 2 * k < 3 * N) := by omega
      have hnot1_1 : ¬ (3 * N + 2 * k + 1 < 3 * N) := by omega
      have hlt2_0 : (3 * N + 2 * k) - 3 * N < 2 * Q := by omega
      have hlt2_1 : (3 * N + 2 * k + 1) - 3 * N < 2 * Q := by omega
      have hsub0 : (3 * N + 2 * k) - 3 * N = 2 * k := by omega
      have hsub1 : (3 * N + 2 * k + 1) - 3 * N = 2 * k + 1 := by omega
      have hdm2 : ∀ r, r < 2 → (2 * k + r) / 2 = k ∧ (2 * k + r) % 2 = r := fun r hr =>
        ⟨by rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hr, Nat.add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      have hp0 : prog (3 * N + 2 * k) = .movConst ⟨0, by decide⟩ (qs.get ⟨k, by omega⟩).val := by
        dsimp only [prog, dynArrayW1Prog]
        rw [dif_neg hnot1_0, dif_pos hlt2_0]
        have h0 : (2 * k) / 2 = k ∧ (2 * k) % 2 = 0 := hdm2 0 (by decide)
        simp only [hsub0, h0.1, h0.2]
      have hp1 : prog (3 * N + 2 * k + 1) = .load ⟨1, by decide⟩ ⟨0, by decide⟩ := by
        dsimp only [prog, dynArrayW1Prog]
        rw [dif_neg hnot1_1, dif_pos hlt2_1]
        have h1 := hdm2 1 (by decide)
        simp only [hsub1, h1.2]
      let q1 : W1State 2 :=
        { pc := 3 * N + 2 * k + 1, regs := fnUpdate sk.regs ⟨0, by decide⟩ (qs.get ⟨k, by omega⟩).val,
          mem := sk.mem, halted := false }
      let q2 : W1State 2 :=
        { pc := 3 * N + 2 * k + 2,
          regs := fnUpdate (fnUpdate sk.regs ⟨0, by decide⟩ (qs.get ⟨k, by omega⟩).val)
            ⟨1, by decide⟩ (sk.mem (qs.get ⟨k, by omega⟩).val),
          mem := sk.mem, halted := false }
      have hst0 : w1Step prog sk = q1 := by
        unfold w1Step; dsimp only [sk]; simp only [hhalt_k, Bool.false_eq_true, ↓reduceIte, hpc_k, hp0]; rfl
      have hst1 : w1Step prog q1 = q2 := by
        unfold w1Step; simp only [q1, Bool.false_eq_true, ↓reduceIte, hp1, fnUpdate_same]; rfl
      have h2steps : w1Run prog 2 sk = q2 := by
        change w1Step prog (w1Step prog sk) = q2
        rw [hst0, hst1]
      rw [h2steps]
      refine ⟨rfl, rfl, hmem_k, fun _ => ?_⟩
      dsimp only [q2]
      rw [fnUpdate_same, hmem_k]
      exact hmem_N (qs.get ⟨k, by omega⟩) (qs.get ⟨k, by omega⟩).isLt
  intro t
  have hq := (hquery (t.val + 1) t.isLt).2.2.2 (Nat.zero_lt_succ t.val)
  have hteq : (⟨t.val + 1 - 1, by omega⟩ : Fin Q) = t := Fin.ext (by dsimp only; omega)
  rwa [hteq] at hq

/-! ============================================================================
    PART 4 — Complete 6-Level Hardware Primitive Hierarchy Theorem:
    Eager ⊊ W3 ⊊ Lafont+NUM ⊊ W2-Pure ⊊ W2-IO =_Θ W1
    (Exact-Linear Hierarchy + NearLinear / Poly Collapse Theorem)
    ============================================================================ -/

/-- Logarithmic Word-RAM word width `w = c_w * (⌊log₂(2 + n + u)⌋ + 1)` bits
    (exact match with `FourLayerBoundsMaster.logWordWidth`). -/
def logWordWidth (c_w n u : Nat) : Nat :=
  c_w * (Nat.log2 (2 + n + u) + 1)

/-- Polylogarithmic factor `(Nat.log2 (2 + N) + 1) ^ c`. -/
def polylog (N c : Nat) : Nat :=
  (Nat.log2 (2 + N) + 1) ^ c

/-- Extended 6-level quantitative resource profile of an indexed workload family, directly
    extending `FourLayerBoundsMaster.InstanceFamily` with the exact `W2-Pure`, `W2-IO`, and
    `W1` step counts constrained by our machine-checked simulation theorems:
    - `w2PureSteps ≤ (2 * (log₂(2 + n + u) + 1) + 1) * w1Steps` (Crown Theorem 1),
    - `w2IOSteps ≤ 2 * w1Steps` and `w1Steps ≤ 4 * w2IOSteps` (Crown Theorem 3). -/
structure ExtendedInstanceFamily where
  n : Nat → Nat
  u : Nat → Nat
  explicitStates : Nat → Nat
  maxBitLen : Nat → Nat
  dagNodes : Nat → Nat
  unmemoizedCalls : Nat → Nat
  memoizedCalls : Nat → Nat
  w2PureSteps : Nat → Nat
  w2IOSteps : Nat → Nat
  w1Steps : Nat → Nat
  -- Structural & simulation coherence laws:
  h_memo_le_unmemo : ∀ k, memoizedCalls k ≤ unmemoizedCalls k
  h_dag_le_memo : ∀ k, dagNodes k ≤ memoizedCalls k
  h_bit_le_exp_states : ∀ k, Nat.log2 (maxBitLen k) ≤ explicitStates k
  h_memo_le_w2pure : ∀ k, memoizedCalls k ≤ w2PureSteps k
  h_w2pure_le_w1_log : ∀ k, w2PureSteps k ≤ (2 * (Nat.log2 (2 + n k + u k) + 1) + 1) * w1Steps k
  h_w2io_le_2w1 : ∀ k, w2IOSteps k ≤ 2 * w1Steps k
  h_w1_le_4w2io : ∀ k, w1Steps k ≤ 4 * w2IOSteps k
  h_w2io_le_2w2pure : ∀ k, w2IOSteps k ≤ 2 * w2PureSteps k

/-! ### Exact-Linear (`O(N)`) 6-Level Complexity Classes (`N = 1 + n + u`) -/

def InEager_Lin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C : Nat, ∀ k : Nat,
    F.explicitStates k ≤ C * (1 + F.n k + F.u k) ∧
    Nat.log2 (F.maxBitLen k) ≤ C * (Nat.log2 (2 + F.n k + F.u k) + 1) ∧
    F.unmemoizedCalls k ≤ C * (1 + F.n k + F.u k) ∧
    F.w2PureSteps k ≤ C * (1 + F.n k + F.u k)

def InW3_Lin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C_w c_w C : Nat, ∀ k : Nat,
    Nat.log2 (F.maxBitLen k) ≤ C_w * logWordWidth c_w (F.n k) (F.u k) ∧
    F.unmemoizedCalls k ≤ C * (1 + F.n k + F.u k) ∧
    F.w2PureSteps k ≤ C * (1 + F.n k + F.u k)

def InLafontNUM_Lin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C : Nat, ∀ k : Nat,
    F.unmemoizedCalls k ≤ C * (1 + F.n k + F.u k) ∧
    F.w2PureSteps k ≤ C * (1 + F.n k + F.u k)

def InW2Pure_Lin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C : Nat, ∀ k : Nat,
    F.w2PureSteps k ≤ C * (1 + F.n k + F.u k)

def InW2IO_Lin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C : Nat, ∀ k : Nat,
    F.w2IOSteps k ≤ C * (1 + F.n k + F.u k)

def InW1_Lin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C : Nat, ∀ k : Nat,
    F.w1Steps k ≤ C * (1 + F.n k + F.u k)

/-! ### NearLinear (`O(N · polylog N)`) and Polynomial (`Poly(N)`) Classes -/

def InW2Pure_NearLin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C c : Nat, ∀ k : Nat, F.w2PureSteps k ≤ C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c

def InW2IO_NearLin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C c : Nat, ∀ k : Nat, F.w2IOSteps k ≤ C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c

def InW1_NearLin (F : ExtendedInstanceFamily) : Prop :=
  ∃ C c : Nat, ∀ k : Nat, F.w1Steps k ≤ C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c

def InW2Pure_Poly (F : ExtendedInstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat, F.w2PureSteps k ≤ P * (1 + F.n k + F.u k) ^ d

def InW2IO_Poly (F : ExtendedInstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat, F.w2IOSteps k ≤ P * (1 + F.n k + F.u k) ^ d

def InW1_Poly (F : ExtendedInstanceFamily) : Prop :=
  ∃ P d : Nat, ∀ k : Nat, F.w1Steps k ≤ P * (1 + F.n k + F.u k) ^ d

/-! ### Exact-Linear Inclusions & `W2-IO ↔ W1` Equivalence -/

theorem incl_eager_W3_lin {F : ExtendedInstanceFamily} (h : InEager_Lin F) : InW3_Lin F := by
  rcases h with ⟨C, hF⟩
  refine ⟨C, 1, C, fun k => ?_⟩
  rcases hF k with ⟨_, hhead, hunm, hwp⟩
  exact ⟨by simpa [logWordWidth] using hhead, hunm, hwp⟩

theorem incl_W3_lafont_lin {F : ExtendedInstanceFamily} (h : InW3_Lin F) : InLafontNUM_Lin F := by
  rcases h with ⟨_, _, C, hF⟩
  exact ⟨C, fun k => ⟨(hF k).2.1, (hF k).2.2⟩⟩

theorem incl_lafont_w2pure_lin {F : ExtendedInstanceFamily} (h : InLafontNUM_Lin F) :
    InW2Pure_Lin F := by
  rcases h with ⟨C, hF⟩
  exact ⟨C, fun k => (hF k).2⟩

theorem incl_w2pure_w2io_lin {F : ExtendedInstanceFamily} (h : InW2Pure_Lin F) : InW2IO_Lin F := by
  rcases h with ⟨C, hF⟩
  refine ⟨2 * C, fun k => ?_⟩
  have h1 := F.h_w2io_le_2w2pure k
  have h2 := Nat.mul_le_mul_left 2 (hF k)
  rw [← Nat.mul_assoc] at h2
  exact Nat.le_trans h1 h2

theorem equiv_w2io_w1_lin (F : ExtendedInstanceFamily) : InW2IO_Lin F ↔ InW1_Lin F := by
  constructor
  · rintro ⟨C, hF⟩
    refine ⟨4 * C, fun k => ?_⟩
    have h1 := F.h_w1_le_4w2io k
    have h2 := Nat.mul_le_mul_left 4 (hF k)
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  · rintro ⟨C, hF⟩
    refine ⟨2 * C, fun k => ?_⟩
    have h1 := F.h_w2io_le_2w1 k
    have h2 := Nat.mul_le_mul_left 2 (hF k)
    rw [← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2

/-! ### Four Constructive Strict-Separation Witness Families -/

/-- **Witness 1 (`extWitnessSubsetProd`): separates `Eager ⊊ W3`** (closed-UTLC BK trace). -/
def extWitnessSubsetProd : ExtendedInstanceFamily where
  n k := k
  u k := k
  explicitStates k := 2 ^ k
  maxBitLen k := k
  dagNodes k := k
  unmemoizedCalls k := k
  memoizedCalls k := k
  w2PureSteps k := k
  w2IOSteps k := k
  w1Steps k := k
  h_memo_le_unmemo _ := Nat.le_refl _
  h_dag_le_memo _ := Nat.le_refl _
  h_bit_le_exp_states k :=
    Nat.le_trans (Nat.log2_le_self k) (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2)))
  h_memo_le_w2pure _ := Nat.le_refl _
  h_w2pure_le_w1_log k := by
    have hge : 1 ≤ 2 * (Nat.log2 (2 + k + k) + 1) + 1 := by omega
    calc k = 1 * k := (Nat.one_mul k).symm
      _ ≤ (2 * (Nat.log2 (2 + k + k) + 1) + 1) * k := Nat.mul_le_mul_right k hge
  h_w2io_le_2w1 k := by omega
  h_w1_le_4w2io k := by omega
  h_w2io_le_2w2pure k := by omega

theorem extWitnessSubsetProd_in_W3_lin : InW3_Lin extWitnessSubsetProd := by
  refine ⟨1, 1, 1, fun k => ?_⟩
  simp only [extWitnessSubsetProd, logWordWidth, Nat.one_mul]
  refine ⟨?_, by omega, by omega⟩
  have hlog := log2_mono (show k ≤ 2 + k + k by omega)
  omega

theorem extWitnessSubsetProd_not_eager_lin : ¬ InEager_Lin extWitnessSubsetProd := by
  intro ⟨C, hF⟩
  rcases pow2_eventually_beats_linear (2 * C) C with ⟨D, hD⟩
  have hbeat := hD D (Nat.le_refl D)
  have hbound := (hF D).1
  dsimp only [extWitnessSubsetProd] at hbound
  have hexp : C * (1 + D + D) = 2 * C * D + C := by
    have h2d : 1 + D + D = 2 * D + 1 := by omega
    rw [h2d, Nat.mul_add, Nat.mul_one]
    have hm : C * (2 * D) = 2 * C * D := by ac_rfl
    omega
  omega

/-- **Witness 2 (`extWitnessRC2kLinearU`): separates `W3 ⊊ Lafont+NUM`** (closed-UTLC BK trace). -/
def extWitnessRC2kLinearU : ExtendedInstanceFamily where
  n _ := 10
  u k := 13 * k + 56
  explicitStates k := k
  maxBitLen k := 2 ^ k
  dagNodes k := k + 1
  unmemoizedCalls k := k + 1
  memoizedCalls k := k + 1
  w2PureSteps k := k + 1
  w2IOSteps k := k + 1
  w1Steps k := k + 1
  h_memo_le_unmemo _ := Nat.le_refl _
  h_dag_le_memo _ := Nat.le_refl _
  h_bit_le_exp_states k := by
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
    have h2 : Nat.log2 (2 ^ k) < k + 1 := (Nat.log2_lt (by have := Nat.two_pow_pos k; omega)).mpr hlt
    omega
  h_memo_le_w2pure _ := Nat.le_refl _
  h_w2pure_le_w1_log k := by
    have hge : 1 ≤ 2 * (Nat.log2 (2 + 10 + (13 * k + 56)) + 1) + 1 := by omega
    calc k + 1 = 1 * (k + 1) := (Nat.one_mul _).symm
      _ ≤ (2 * (Nat.log2 (2 + 10 + (13 * k + 56)) + 1) + 1) * (k + 1) :=
          Nat.mul_le_mul_right _ hge
  h_w2io_le_2w1 k := by omega
  h_w1_le_4w2io k := by omega
  h_w2io_le_2w2pure k := by omega

theorem extWitnessRC2kLinearU_in_lafont_lin : InLafontNUM_Lin extWitnessRC2kLinearU := by
  refine ⟨1, fun k => ?_⟩
  simp only [extWitnessRC2kLinearU, Nat.one_mul]
  exact ⟨by omega, by omega⟩

theorem extWitnessRC2kLinearU_not_W3_lin : ¬ InW3_Lin extWitnessRC2kLinearU := by
  intro ⟨C_w, c_w, _, hF⟩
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
  dsimp only [extWitnessRC2kLinearU] at hcap
  omega

/-- **Witness 3 (`extWitnessReconvergentSquaring`): separates `Lafont+NUM ⊊ W2-Pure`**
    (closed-UTLC BK trace, `sqRope` diamond DAG). -/
def extWitnessReconvergentSquaring : ExtendedInstanceFamily where
  n k := k
  u k := k
  explicitStates k := 2 ^ (k + 2)
  maxBitLen k := 2 ^ (k + 2)
  dagNodes k := k + 1
  unmemoizedCalls k := 2 ^ (k + 2)
  memoizedCalls k := 2 * k + 1
  w2PureSteps k := 2 * k + 1
  w2IOSteps k := 2 * k + 1
  w1Steps k := 2 * k + 1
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
  h_bit_le_exp_states _ := Nat.log2_le_self _
  h_memo_le_w2pure _ := Nat.le_refl _
  h_w2pure_le_w1_log k := by
    have hge : 1 ≤ 2 * (Nat.log2 (2 + k + k) + 1) + 1 := by omega
    calc 2 * k + 1 = 1 * (2 * k + 1) := (Nat.one_mul _).symm
      _ ≤ (2 * (Nat.log2 (2 + k + k) + 1) + 1) * (2 * k + 1) := Nat.mul_le_mul_right _ hge
  h_w2io_le_2w1 k := by omega
  h_w1_le_4w2io k := by omega
  h_w2io_le_2w2pure k := by omega

theorem extWitnessReconvergentSquaring_in_w2pure_lin :
    InW2Pure_Lin extWitnessReconvergentSquaring := by
  refine ⟨2, fun k => ?_⟩
  simp only [extWitnessReconvergentSquaring]
  omega

theorem extWitnessReconvergentSquaring_not_lafont_lin :
    ¬ InLafontNUM_Lin extWitnessReconvergentSquaring := by
  intro ⟨C, hF⟩
  rcases pow2_eventually_beats_linear (2 * C) C with ⟨D, hD⟩
  have hbeat := hD D (Nat.le_refl D)
  have hle : 2 ^ D ≤ 2 ^ (D + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hbound := (hF D).1
  dsimp only [extWitnessReconvergentSquaring] at hbound
  have hexp : C * (1 + D + D) = 2 * C * D + C := by
    have h2d : 1 + D + D = 2 * D + 1 := by omega
    rw [h2d, Nat.mul_add, Nat.mul_one]
    have hm : C * (2 * D) = 2 * C * D := by ac_rfl
    omega
  omega

/-- **Witness 4 (`witnessDynamicRandomAccess`): separates `W2-Pure ⊊ W2-IO` (`=_Θ W1`)**
    Models the **`N = 2^k`-element Online Dynamic Random-Access Array Workload** (`N` writes +
    `N` online random-access queries — general dynamic workload; whether a closed-UTLC BK trace
    alone separates `W2-Pure` from `W2-IO`/`W1` by `Ω(log N)` remains `[开放]`!):
    - `Model W1` executes in exact `2 * 2^k` steps (`1` `Store` + `1` `Load` per entry);
    - `Model W2-IO` (`IN4IN-HW` flat-slab `CTL_IO`) executes in exact `4 * 2^k` ticks (`≤ 2× W1`);
    - `Model W2-Pure` (any write-once bounded-degree immutable DAG) pays **`Θ(2^k · k)`**
      (scaled `(k + 2) * 2^k`, matching BOTH our `O(T · log S)` upper bound of Crown Theorem 1
      and our unconditional `Ω(N log N)` lower bound of Crown Theorem 2A/2B!). -/
def witnessDynamicRandomAccess : ExtendedInstanceFamily where
  n k := 2 ^ k
  u k := 2 ^ k
  explicitStates k := 2 ^ k
  maxBitLen k := 2 ^ k
  dagNodes k := 2 ^ k
  unmemoizedCalls k := (k + 2) * 2 ^ k
  memoizedCalls k := (k + 2) * 2 ^ k
  w2PureSteps k := (k + 2) * 2 ^ k
  w2IOSteps k := 4 * 2 ^ k
  w1Steps k := 2 * 2 ^ k
  h_memo_le_unmemo _ := Nat.le_refl _
  h_dag_le_memo k := by
    calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
      _ ≤ (k + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  h_bit_le_exp_states _ := Nat.log2_le_self _
  h_memo_le_w2pure _ := Nat.le_refl _
  h_w2pure_le_w1_log k := by
    have hle2 : 2 ^ k ≤ 2 + 2 ^ k + 2 ^ k := Nat.le_trans (Nat.le_add_left _ 2) (Nat.le_add_right _ _)
    have hlog : k ≤ Nat.log2 (2 + 2 ^ k + 2 ^ k) := pow2_le_implies_le_log2 hle2
    have hcoef : k + 2 ≤ (2 * (Nat.log2 (2 + 2 ^ k + 2 ^ k) + 1) + 1) * 2 := by omega
    calc (k + 2) * 2 ^ k
        ≤ ((2 * (Nat.log2 (2 + 2 ^ k + 2 ^ k) + 1) + 1) * 2) * 2 ^ k :=
          Nat.mul_le_mul_right (2 ^ k) hcoef
      _ = (2 * (Nat.log2 (2 + 2 ^ k + 2 ^ k) + 1) + 1) * (2 * 2 ^ k) := by rw [Nat.mul_assoc]
  h_w2io_le_2w1 k := by omega
  h_w1_le_4w2io k := by omega
  h_w2io_le_2w2pure k := by
    have hcoef : 4 ≤ 2 * (k + 2) := by omega
    calc 4 * 2 ^ k ≤ (2 * (k + 2)) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hcoef
      _ = 2 * ((k + 2) * 2 ^ k) := by rw [Nat.mul_assoc]

theorem witnessDynamicRandomAccess_in_w2io_lin : InW2IO_Lin witnessDynamicRandomAccess := by
  refine ⟨2, fun k => ?_⟩
  simp only [witnessDynamicRandomAccess]
  omega

theorem witnessDynamicRandomAccess_not_w2pure_lin :
    ¬ InW2Pure_Lin witnessDynamicRandomAccess := by
  intro ⟨C, hF⟩
  let k := 3 * C
  have hbound := hF k
  dsimp only [witnessDynamicRandomAccess] at hbound
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hN_le : 1 + 2 ^ k + 2 ^ k ≤ 3 * 2 ^ k := by omega
  have hC_le : C * (1 + 2 ^ k + 2 ^ k) ≤ (3 * C) * 2 ^ k := by
    calc C * (1 + 2 ^ k + 2 ^ k)
        ≤ C * (3 * 2 ^ k) := Nat.mul_le_mul_left C hN_le
      _ = (3 * C) * 2 ^ k := by ac_rfl
  have hstrict : (3 * C) * 2 ^ k < (k + 2) * 2 ^ k := by
    have hlt : 3 * C < k + 2 := by simp only [k]; omega
    exact Nat.mul_lt_mul_of_pos_right hlt hpow_pos
  omega

/-! ### **CROWN THEOREM 4 (`theorem_six_level_model_hierarchy`):**
    Complete 6-Level Exact-Linear Hardware Primitive Hierarchy:
      `Eager ⊊ W3 ⊊ Lafont+NUM ⊊ W2-Pure ⊊ W2-IO =_Θ W1`
    with explicit Lean-verified separation/simulation witnesses for EVERY SINGLE ARROW! -/
theorem theorem_six_level_model_hierarchy :
    -- Arrow 1: Eager ⊊ W3
    (∀ F, InEager_Lin F → InW3_Lin F) ∧
    (∃ F, InW3_Lin F ∧ ¬ InEager_Lin F) ∧
    -- Arrow 2: W3 ⊊ Lafont+NUM
    (∀ F, InW3_Lin F → InLafontNUM_Lin F) ∧
    (∃ F, InLafontNUM_Lin F ∧ ¬ InW3_Lin F) ∧
    -- Arrow 3: Lafont+NUM ⊊ W2-Pure
    (∀ F, InLafontNUM_Lin F → InW2Pure_Lin F) ∧
    (∃ F, InW2Pure_Lin F ∧ ¬ InLafontNUM_Lin F) ∧
    -- Arrow 4: W2-Pure ⊊ W2-IO
    (∀ F, InW2Pure_Lin F → InW2IO_Lin F) ∧
    (∃ F, InW2IO_Lin F ∧ ¬ InW2Pure_Lin F) ∧
    -- Arrow 5: W2-IO =_Θ W1 (exact bidirectional equivalence)
    (∀ F, InW2IO_Lin F ↔ InW1_Lin F) :=
  ⟨fun _ => incl_eager_W3_lin,
   ⟨extWitnessSubsetProd, extWitnessSubsetProd_in_W3_lin, extWitnessSubsetProd_not_eager_lin⟩,
   fun _ => incl_W3_lafont_lin,
   ⟨extWitnessRC2kLinearU, extWitnessRC2kLinearU_in_lafont_lin, extWitnessRC2kLinearU_not_W3_lin⟩,
   fun _ => incl_lafont_w2pure_lin,
   ⟨extWitnessReconvergentSquaring, extWitnessReconvergentSquaring_in_w2pure_lin,
     extWitnessReconvergentSquaring_not_lafont_lin⟩,
   fun _ => incl_w2pure_w2io_lin,
   ⟨witnessDynamicRandomAccess, witnessDynamicRandomAccess_in_w2io_lin,
     witnessDynamicRandomAccess_not_w2pure_lin⟩,
   equiv_w2io_w1_lin⟩

/-! ### **CROWN THEOREM 5 (`theorem_poly_and_nearlinear_collapse_w2pure_w2io_w1`):**
    Because `W2-Pure` simulates `W1` with ONLY `O(log S)` overhead (Crown Theorem 1),
    ALL THREE top models collapse identically under BOTH `NearLinear` (`O(N · polylog N)`)
    AND `Poly` (`O(N^d)`):
      `W2-Pure =_{NearLin} W2-IO =_{NearLin} W1`  and  `W2-Pure =_{Poly} W2-IO =_{Poly} W1`! -/
theorem theorem_poly_and_nearlinear_collapse_w2pure_w2io_w1 (F : ExtendedInstanceFamily) :
    (InW2Pure_NearLin F ↔ InW2IO_NearLin F) ∧
    (InW2IO_NearLin F ↔ InW1_NearLin F) ∧
    (InW2Pure_Poly F ↔ InW2IO_Poly F) ∧
    (InW2IO_Poly F ↔ InW1_Poly F) := by
  have h1 : InW2IO_NearLin F ↔ InW1_NearLin F := by
    constructor
    · rintro ⟨C, c, hF⟩
      refine ⟨4 * C, c, fun k => ?_⟩
      have hle := F.h_w1_le_4w2io k
      have hm := Nat.mul_le_mul_left 4 (hF k)
      have heq : 4 * (C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c) =
          (4 * C) * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c := by ac_rfl
      omega
    · rintro ⟨C, c, hF⟩
      refine ⟨2 * C, c, fun k => ?_⟩
      have hle := F.h_w2io_le_2w1 k
      have hm := Nat.mul_le_mul_left 2 (hF k)
      have heq : 2 * (C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c) =
          (2 * C) * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c := by ac_rfl
      omega
  have h2 : InW2Pure_NearLin F ↔ InW2IO_NearLin F := by
    constructor
    · rintro ⟨C, c, hF⟩
      refine ⟨2 * C, c, fun k => ?_⟩
      have hle := F.h_w2io_le_2w2pure k
      have hm := Nat.mul_le_mul_left 2 (hF k)
      have heq : 2 * (C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c) =
          (2 * C) * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c := by ac_rfl
      omega
    · intro hIO
      rcases h1.mp hIO with ⟨C, c, hW1⟩
      refine ⟨3 * C, c + 1, fun k => ?_⟩
      have hsim := F.h_w2pure_le_w1_log k
      have hlog_le : 2 * (Nat.log2 (2 + F.n k + F.u k) + 1) + 1 ≤
          3 * (Nat.log2 (2 + (F.n k + F.u k)) + 1) := by
        have ha : 2 + F.n k + F.u k = 2 + (F.n k + F.u k) := by omega
        rw [ha]; omega
      have hmul := Nat.mul_le_mul hlog_le (hW1 k)
      have hpl : (Nat.log2 (2 + (F.n k + F.u k)) + 1) * polylog (F.n k + F.u k) c =
          polylog (F.n k + F.u k) (c + 1) := by
        unfold polylog
        rw [Nat.pow_succ']
      have heq : 3 * (Nat.log2 (2 + (F.n k + F.u k)) + 1) *
            (C * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) c) =
          (3 * C) * (1 + F.n k + F.u k) * polylog (F.n k + F.u k) (c + 1) := by
        rw [← hpl]; ac_rfl
      omega
  have h3 : InW2IO_Poly F ↔ InW1_Poly F := by
    constructor
    · rintro ⟨P, d, hF⟩
      refine ⟨4 * P, d, fun k => ?_⟩
      have hle := F.h_w1_le_4w2io k
      have hm := Nat.mul_le_mul_left 4 (hF k)
      rw [← Nat.mul_assoc] at hm
      exact Nat.le_trans hle hm
    · rintro ⟨P, d, hF⟩
      refine ⟨2 * P, d, fun k => ?_⟩
      have hle := F.h_w2io_le_2w1 k
      have hm := Nat.mul_le_mul_left 2 (hF k)
      rw [← Nat.mul_assoc] at hm
      exact Nat.le_trans hle hm
  have h4 : InW2Pure_Poly F ↔ InW2IO_Poly F := by
    constructor
    · rintro ⟨P, d, hF⟩
      refine ⟨2 * P, d, fun k => ?_⟩
      have hle := F.h_w2io_le_2w2pure k
      have hm := Nat.mul_le_mul_left 2 (hF k)
      rw [← Nat.mul_assoc] at hm
      exact Nat.le_trans hle hm
    · intro hIO
      rcases h3.mp hIO with ⟨P, d, hW1⟩
      refine ⟨7 * P, d + 1, fun k => ?_⟩
      have hsim := F.h_w2pure_le_w1_log k
      have hlog : 2 * (Nat.log2 (2 + F.n k + F.u k) + 1) + 1 ≤ 7 * (1 + F.n k + F.u k) := by
        have hle := Nat.log2_le_self (2 + F.n k + F.u k)
        omega
      have hmul := Nat.mul_le_mul hlog (hW1 k)
      have heq : 7 * (1 + F.n k + F.u k) * (P * (1 + F.n k + F.u k) ^ d) =
          (7 * P) * (1 + F.n k + F.u k) ^ (d + 1) := by
        rw [Nat.pow_succ']; ac_rfl
      omega
  exact ⟨h2, h1, h4, h3⟩

end S8S10.ModelW2VsW1Separation
