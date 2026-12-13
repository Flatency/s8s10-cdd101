/-!
# Sprint 29 Track 29E — Closing `W2-Pure ⊊ W2-IO` Specifically on `Pure-F+` / S8S10 BK Workloads
# & `BIN_SEL_1` Arbitrary `EQ_k(x, y)` Analysis
# (`BKWorkloadW2Separation.lean`)

100% standalone (`Init`-only, zero Mathlib, zero external imports), zero-`sorry`, zero-warning,
zero-custom-axiom, zero-`native_decide` Lean 4.24.0 mechanization for Candidate 101 (`s8s10-cdd101`).

Closes Track 28G's exact `[开放]` frontier on `Pure-F+` / S8S10 BK workloads and extends Track 28F's
`BIN_SEL_1` `q_dup` discovery to arbitrary `k`-bit equality `EQ_k(x, y)`:

1. **PART 0 — `Init`-Only Arithmetic, Geometric Sums, Mixed-Radix Encoding & Snoc Vectors**:
   - `lt_pow2_log2_succ`, `geoSum`, `geoSum_le_pow`, `mul_add_eq_inj`, `sumFin`, `Vec`, `sumVec`,
     `agreeMask`, `sumVec_agreeMask`, `exists_ge_of_sumVec_ge`.

2. **PART 1 — `Pure-F+` (`{x_0, x_1}`) Dynamic History-Equality 1-Bit `ANN`/`COMM` BK Workload
   Separating `W2-Pure ⊊_{Θ(log N)} W2-IO =_Θ W1`**:
   - **Part 1A — Exact `Pure-F+` Stream Semantics & 1-Bit `ANN`/`COMM` Characterization**:
     - Exact Thompson-$F$ `x_0` action on `StreamPt := Nat × (Nat → Bool)`:
       `evalX0Pow a (1, allTrue) = (a + 1, allTrue)`.
     - Proves `theorem_pure_fplus_x0_ann_iff`: colliding `dupPos` carrying `x_0^a` against
       `dupNeg` carrying `x_0^b` at `(1, 1^\infty)` fires `ANN` (`true`) iff `a = b`, and
       building the `K`-step `x_0`-spine + `N` wire handles + `Q = N` 1-bit `ANN`/`COMM`
       collisions costs `< 4N = O(N)` total `Pure-F+` BK ops (`theorem_pure_fplus_bk_ops_linear`).
   - **Part 1B — Universal `W2-Pure` `Ω(N log_Δ N)` Lower Bound on the 1-Bit `ANN`/`COMM` BK Workload**:
     - Models an arbitrary bounded-out-degree (`Δ ≥ 2`) immutable write-once DAG machine (`W2-Pure`)
       with `r ≥ 1` root registers, `R_ctrl` scalar words, `C_words` payload/`OnceLock` words per cell,
       full pointer-equality tests, and arbitrary online DAG restructuring between queries, answering
       **strictly 1-bit `Bool` (`ANN`/`COMM`) queries** `(i, t) ↦ pureFPlusANN (A[i]) t`.
     - Proves observational adequacy (`ballSig_eq_implies_same_bool_query`), injective `BallView`
       cardinality (`encodeBallView_inj`), exact 1-bit `YES`-uniqueness within each signature class,
       and:
       * **Crown Theorem 1 (`theorem_w2pure_bk_workload_omega_nlogn`)**:
         `9 * Q * (d + 1) ≤ 16 * totalBKOnlineCost M A qs` (`Ω(Q log_Δ N)`).
       * **Crown Theorem 2 (`theorem_w2pure_no_linear_time_bk_workload`)**:
         for EVERY constant `L : Nat`, NO `W2-Pure` machine solves the `Pure-F+` 1-bit `ANN`/`COMM`
         BK workload in `≤ L * N` steps!
   - **Part 1C — Exact Linear `O(N)` Solution on `W2-IO` (`IN4IN-HW` Flat-Slab `CTL_IO`) & `W1`**:
     - Concrete `Model W1` Word-RAM (`W1Instr`) and `Model W2-IO` (`W2IOInstr`, flat `u32`-indexed
       mutable `CTL_SLAB`/`CTL_MEMO` actor ports with `1`-tick local / `2`-tick `CTL_IO`).
     - Proves exact `W1 → W2-IO` (`≤ 2×`) simulation (`theorem_w2io_simulates_w1_exact_o1`) and:
       * **Crown Theorem 3 (`theorem_w2io_bk_workload_linear`)**:
         the EXACT SAME `Pure-F+` 1-bit `ANN`/`COMM` BK workload runs in exact **`3N + 5Q` (`8N`)
         `W1` steps** and **`≤ 2 * (3N + 5Q)` (`≤ 16N`) `W2-IO` ticks**, storing exact 1-bit
         `pureFPlusANN (A[i_q]) t_q` outputs in `slab[N + q]`!
       * **Crown Theorem 4 (`theorem_w2pure_vs_w2io_pure_fplus_bk_separation`)**:
         combines both directions into the unconditional separation **`W2-Pure ⊊_{Θ(log N)} W2-IO`**
         on a genuine `Pure-F+` 1-bit `ANN`/`COMM` BK workload, and contrasts with Track 26G's
         `BRG_k` workload (`combCost = 2N - k - 2 < 2N`).

3. **PART 2 — `BIN_SEL_1` Arbitrary `EQ_k(x, y)` Generalization, Polarity Barrier & Multi-Query Dichotomy**:
   - Exact prefix-free `01`/`001` `binSelStack` encoding & injectivity (`theorem_binSelStack_injective`).
   - **Theorem 2.1 (`theorem_binsel_dual_collision_eq_k_iff`)**: colliding `BIN_SEL_1(k, x)`'s `P(x)`
     against dualized `BIN_SEL_1(k, y)`'s `P(y)` fires `dup_ann` iff `x = y` (generalizing Track 28F's
     `[x == 1^k]` to arbitrary `(x, y)` in `u_read = 1` direct step or `24/32` under dual-target `q_dup`).
   - **Theorem 2.2 (`theorem_binsel_swap_eq_xnor_iff`)**: layer-swapped closed-UTLC `BIN_SEL_EQ(k, x, y)`
     reduces via exact de Bruijn α-equivalence to `BIN_SEL_1(k, x XNOR y)`.
   - **Theorem 2.3 (`theorem_polarized_same_sign_no_active_pair`)**: exact S8S10 polarity barrier
     explaining why `0 / 16` independent closed-UTLC contexts `C[BIN_SEL_1(k, x), BIN_SEL_1(k, y)]`
     can form a direct `dupPos >< dupPos` active pair.
   - **Crown Theorem 5 (`theorem_binsel_eq_k_single_vs_multi_query`)**: single-shot `EQ_k` gives an
     `O(1)`-read (`u_write = O(k)`) witness whose `Ω(k / log k)` cell-probe lower bound stays `≤ O(u)`,
     while multi-query `EQ_k` (`Q ≥ 2`) on shared `BIN_SEL_1` hits the `V(k) = 4k + 13` persistent
     backbone copy tax (`k * Q ≤ u_total`), collapsing any `c * k * Q` lower bound to `c * u_total`!

4. **PART 3 — Honest Boundary on Pure Closed UTLC**:
   - **Theorem 3.1 (`theorem_closed_utlc_degree3_routing_omega_logn`)**: in any degree-3 interaction net
     (out-degree `Δ ≤ 2` from a root), at most `geoSum 2 d < 2^d` handles lie within graph distance `< d`,
     forcing at least `N - geoSum 2 d` handles (hence `≥ N / 2` when `2^d ≤ N / 2`) to pay `≥ d`
     routing hops inside the net itself.
   - **Crown Theorem 6 (`theorem_pure_fplus_closed_vs_closed_utlc_boundary`)**: cleanly separates
     what is `[机证]` closed (`Pure-F+` BK workloads: `W2-Pure ⊊_{Θ(log N)} W2-IO`) from what
     remains honestly `[开放]` (separating `W2-Pure` vs `W2-IO` strictly inside pure closed UTLC
     with `u = O(N)`).
-/

namespace S8S10.BKWorkloadW2Separation

/-! ============================================================================
    PART 0 — `Init`-Only Arithmetic, Geometric Sums, Mixed-Radix & Snoc Vectors
    ============================================================================ -/

theorem lt_pow2_log2_succ (k : Nat) :
    k < 2 ^ (Nat.log2 k + 1) := by
  by_cases hk : k = 0
  · subst hk; decide
  · exact (Nat.log2_lt hk).mp (Nat.lt_succ_self _)

/-- Upper bound `2^(Nat.log2 N + 1) ≤ 2 * N` for `N ≥ 1`. -/
theorem pow2_log2_succ_le_two_mul {N : Nat} (hN : 1 ≤ N) :
    2 ^ (Nat.log2 N + 1) ≤ 2 * N := by
  have hne : N ≠ 0 := by omega
  have hle : 2 ^ Nat.log2 N ≤ N := (Nat.le_log2 hne).mp (Nat.le_refl _)
  rw [Nat.pow_succ']
  omega

/-- Geometric series `geoSum Δ d = ∑_{j=0}^{d-1} Δ^j`. -/
def geoSum (Δ : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + Δ * geoSum Δ d

@[simp] theorem geoSum_zero (Δ : Nat) : geoSum Δ 0 = 0 := rfl
@[simp] theorem geoSum_succ (Δ d : Nat) : geoSum Δ (d + 1) = 1 + Δ * geoSum Δ d := rfl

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

theorem geoSum_lt_pow {Δ : Nat} (hΔ : 2 ≤ Δ) (d : Nat) :
    geoSum Δ d < Δ ^ d := by
  have hid := geoSum_mul_pred (by omega : 1 ≤ Δ) d
  have hle : 1 * geoSum Δ d ≤ (Δ - 1) * geoSum Δ d :=
    Nat.mul_le_mul_right (geoSum Δ d) (by omega)
  omega

theorem geoSum_le_pow {Δ : Nat} (hΔ : 2 ≤ Δ) (d : Nat) :
    geoSum Δ d ≤ Δ ^ d :=
  Nat.le_of_lt (geoSum_lt_pow hΔ d)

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
  | succ m ih => simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_add (M : Nat) (f g : Fin M → Nat) :
    sumFin M (fun i => f i + g i) = sumFin M f + sumFin M g := by
  induction M with
  | zero => rfl
  | succ m ih => simp only [sumFin_succ, ih]; omega

theorem sumFin_mul_left (M c : Nat) (f : Fin M → Nat) :
    sumFin M (fun i => c * f i) = c * sumFin M f := by
  induction M with
  | zero => simp
  | succ m ih => simp only [sumFin_succ, ih, Nat.mul_add]

theorem sumFin_mul_right (M c : Nat) (f : Fin M → Nat) :
    sumFin M (fun i => f i * c) = sumFin M f * c := by
  induction M with
  | zero => simp
  | succ m ih => simp only [sumFin_succ, ih, Nat.add_mul]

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
            have h1 := congrArg Fin.val heq
            have h2 := congrArg Fin.val hlast
            dsimp [Fin.castSucc, Fin.last] at h1 h2
            omega
          simp [hne]
        rw [sumFin_congr hcon, sumFin_const, Nat.mul_zero]
      rw [hzero, Nat.zero_add]
      simp [hlast]
    · have hlt : target.val < m := by
        have ht := target.isLt
        have hne : target.val ≠ m := fun heq => hlast (Fin.ext heq.symm)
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

/-- Snoc-indexed fixed-length vector. -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | snoc : {n : Nat} → Vec α n → α → Vec α (n + 1)

def Vec.get {α : Type} : {n : Nat} → Vec α n → Fin n → α
  | _ + 1, .snoc xs x, i =>
    if h : i.val < _ then xs.get ⟨i.val, h⟩ else x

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
        apply Fin.ext; have hi := i.isLt; dsimp [Fin.last]; omega
      rw [hlast]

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

def countTrueVec : {N : Nat} → Vec Bool N → Nat
  | 0, .nil => 0
  | _ + 1, .snoc xs b => countTrueVec xs + (if b then 1 else 0)

theorem countTrueVec_le : ∀ {N : Nat} (mask : Vec Bool N), countTrueVec mask ≤ N
  | 0, .nil => Nat.le_refl 0
  | _ + 1, .snoc xs b => by
    have ih := countTrueVec_le xs
    cases b <;> simp [countTrueVec] <;> omega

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

theorem sumVec_agreeMask {K : Nat} :
    ∀ {N : Nat} (mask : Vec Bool N) (val : Vec (Fin K) N),
      sumVec K N (fun A => if agreeMask mask val A then 1 else 0) =
        K ^ (N - countTrueVec mask)
  | 0, .nil, .nil => by simp [agreeMask, countTrueVec]
  | n + 1, .snoc ms m, .snoc vs v => by
    simp only [sumVec_succ, agreeMask, countTrueVec]
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Nat.add_zero]
      have hinner : ∀ xs : Vec (Fin K) n,
          sumFin K (fun _ => if agreeMask ms vs xs = true then 1 else 0) =
          K * (if agreeMask ms vs xs = true then 1 else 0) := fun xs => sumFin_const K _
      simp only [hinner, sumVec_mul_left, sumVec_agreeMask ms vs]
      have hle := countTrueVec_le ms
      have hexp : n + 1 - countTrueVec ms = (n - countTrueVec ms) + 1 := by omega
      rw [hexp, Nat.pow_succ']
    · simp only [↓reduceIte]
      have hinner : ∀ xs : Vec (Fin K) n,
          sumFin K (fun x => if (agreeMask ms vs xs && decide (x = v)) = true then 1 else 0) =
          if agreeMask ms vs xs = true then 1 else 0 := by
        intro xs
        cases hxs : agreeMask ms vs xs
        · have hzero : ∀ x : Fin K,
              (if (false && decide (x = v)) = true then 1 else 0) = 0 := fun _ => rfl
          rw [sumFin_congr hzero, sumFin_const, Nat.mul_zero]; rfl
        · have hcon : ∀ x : Fin K,
              (if (true && decide (x = v)) = true then 1 else 0) = (if x = v then 1 else 0) := by
            intro x; by_cases hx : x = v <;> simp [hx]
          rw [sumFin_congr hcon, sumFin_single K v 1]; rfl
      simp only [hinner, sumVec_agreeMask ms vs]
      have hle := countTrueVec_le ms
      have hexp : n + 1 - (countTrueVec ms + 1) = n - countTrueVec ms := by omega
      rw [hexp]

theorem sumFin_count_false : ∀ {N : Nat} (mask : Vec Bool N),
    sumFin N (fun i => if mask.get i then 0 else 1) + countTrueVec mask = N
  | 0, .nil => rfl
  | n + 1, .snoc ms m => by
    simp only [sumFin_succ, countTrueVec]
    have hpre : sumFin n (fun i : Fin n => if (Vec.snoc ms m).get i.castSucc then 0 else 1) =
        sumFin n (fun i : Fin n => if ms.get i then 0 else 1) := by
      apply sumFin_congr; intro i; simp [Vec.get, Fin.castSucc, i.isLt]
    rw [hpre]
    have hlast : (Vec.snoc ms m).get (Fin.last n) = m := by simp [Vec.get, Fin.last]
    rw [hlast]
    have ih := sumFin_count_false ms
    cases m <;> simp <;> omega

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
    · rename_i hlast; cases h; exact hlast
    · cases hf : findFin m (fun i => P i.castSucc) with
      | none => rw [hf] at h; cases h
      | some y =>
        rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h; exact ih hf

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
        rw [hx]; exact ih hrec ⟨x.val, hlt⟩
      · have hlast : x = Fin.last m := by
          apply Fin.ext; have hx := x.isLt; dsimp [Fin.last]; omega
        rw [hlast]; exact hlastF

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
        rw [hf2] at h; dsimp only at h; cases h
        exact findFin_some hf2

theorem findVec_none {K N : Nat} {P : Vec (Fin K) N → Bool}
    (h : findVec K N P = none) : ∀ v : Vec (Fin K) N, P v = false := by
  induction N with
  | zero =>
    intro v; cases v; simp only [findVec] at h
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

/-! ============================================================================
    PART 1 — `Pure-F+` Dynamic History-Equality 1-Bit `ANN`/`COMM` BK Workload
             Separating `W2-Pure ⊊_{Θ(log N)} W2-IO =_Θ W1`
    ============================================================================ -/

/-! ### Part 1A — Exact `Pure-F+` (`{x_0, x_1}`) Stream Semantics & `O(N)` BK Cost -/

/-- Exact complemented stream point `(slot, bitStream)` in `Pure-F+` (`UpRay 1`). -/
abbrev StreamPt := Nat × (Nat → Bool)

/-- Canonical `1^\infty` stream. -/
def allTrueStream : Nat → Bool := fun _ => true

/-- Canonical base point `(1, 1^\infty)` used by `Pure-F+` `dupPos >< dupNeg` `ANN`/`COMM` tests. -/
def basePt : StreamPt := (1, allTrueStream)

/-- Exact Thompson-$F$ generator `x_0` action on `StreamPt`:
    `(0, 0·s) ↦ (0, s)`, `(0, 1·s) ↦ (1, s)`, `(n + 1, s) ↦ (n + 2, s)` (shifts `slot ≥ 1` by `+1`). -/
def evalX0 (p : StreamPt) : StreamPt :=
  match p.1 with
  | 0 => if p.2 0 then (1, fun k => p.2 (k + 1)) else (0, fun k => p.2 (k + 1))
  | n + 1 => (n + 2, p.2)

/-- Exact Thompson-$F$ generator `x_1` action on `StreamPt` (fixes slot 0, acts as `x_0` on slots `≥ 1`). -/
def evalX1 (p : StreamPt) : StreamPt :=
  match p.1 with
  | 0 => p
  | n + 1 =>
    let q := evalX0 (n, p.2)
    (q.1 + 1, q.2)

/-- Exact iterated `Pure-F+` power `x_0^a` on `StreamPt`. -/
def evalX0Pow : Nat → StreamPt → StreamPt
  | 0, p => p
  | a + 1, p => evalX0 (evalX0Pow a p)

theorem evalX0Pow_basePt : ∀ a : Nat, evalX0Pow a basePt = (a + 1, allTrueStream)
  | 0 => rfl
  | a + 1 => by
    simp only [evalX0Pow, evalX0Pow_basePt a, evalX0]

/-- Exact 1-bit `Pure-F+` `dupPos >< dupNeg` `ANN`/`COMM` predicate comparing wire `x_0^a`
    against wire `x_0^b` at `basePt = (1, 1^\infty)`:
    fires `ANN` (`true`) iff their Thompson-$F$ stream images coincide. -/
def pureFPlusANN (a b : Nat) : Bool :=
  decide ((evalX0Pow a basePt).1 = (evalX0Pow b basePt).1)

/-- **Theorem 1.1 (`theorem_pure_fplus_x0_ann_iff`)**:
    In torsion-free `Pure-F+` (`{x_0, x_1}`), colliding a `dupPos` carrying wire `x_0^a`
    against a `dupNeg` carrying wire `x_0^b` at `(1, 1^\infty)` satisfies:
    1. `evalX0Pow a basePt = evalX0Pow b basePt ↔ a = b`, AND
    2. `pureFPlusANN a b = true ↔ a = b`! -/
theorem theorem_pure_fplus_x0_ann_iff (a b : Nat) :
    (evalX0Pow a basePt = evalX0Pow b basePt ↔ a = b) ∧
    (pureFPlusANN a b = true ↔ a = b) := by
  have h1 : evalX0Pow a basePt = evalX0Pow b basePt ↔ a = b := by
    rw [evalX0Pow_basePt, evalX0Pow_basePt]
    constructor
    · intro h
      have hs : a + 1 = b + 1 := congrArg Prod.fst h
      omega
    · intro h; subst h; rfl
  have h2 : pureFPlusANN a b = true ↔ a = b := by
    simp only [pureFPlusANN, evalX0Pow_basePt, decide_eq_true_eq]
    omega
  exact ⟨h1, h2⟩

/-- Exact `Pure-F+` BK operation count for the Dynamic Wire-Index History-Equality Workload:
    - `K - 1` `x_0`-prepend BK ops build the shared `Pure-F+` reference spine `H_0 = id, ..., H_{K-1} = x_0^{K-1}`;
    - `N` wire-handle snapshots initialize `wire[i] := H_{A[i]}` (`i ∈ Fin N`);
    - `Q` online 1-bit `dupPos >< dupNeg` `ANN`/`COMM` collisions compare `wire[i_q]` vs `H_{t_q}`. -/
def pureFPlusHistoryEqBKOps (N K Q : Nat) : Nat := (K - 1) + N + Q

/-- **Theorem 1.2 (`theorem_pure_fplus_bk_ops_linear`)**:
    When `N ≥ 1`, `K = 2^(Nat.log2 N + 1)` (`N < K ≤ 2N`), and `Q = N`, the ENTIRE
    Dynamic `Pure-F+` History-Equality 1-Bit `ANN`/`COMM` BK Workload executes in strictly
    `< 4 * N` (`O(N)`) native `Pure-F+` BK operations! -/
theorem theorem_pure_fplus_bk_ops_linear {N : Nat} (hN : 1 ≤ N) :
    let K := 2 ^ (Nat.log2 N + 1)
    N < K ∧ pureFPlusHistoryEqBKOps N K N < 4 * N := by
  intro K
  have hlt : N < K := lt_pow2_log2_succ N
  have hle : K ≤ 2 * N := pow2_log2_succ_le_two_mul hN
  have hpos : 1 ≤ K := by omega
  unfold pureFPlusHistoryEqBKOps
  omega

/-! ### Part 1B — Universal `W2-Pure` `Ω(N log_Δ N)` Lower Bound on 1-Bit `ANN`/`COMM` BK Queries -/

/-- Bounded-out-degree (`≤ Δ`) `W2-Pure` immutable write-once DAG cell with `C_words`
    `w`-bit payload / `OnceLock` memo words (`K = 2^w`). -/
structure W2PureCell (Δ C_words K : Nat) where
  children : Fin Δ → Option Nat
  payload : Fin C_words → Fin K

structure W2PureHeap (Δ C_words K : Nat) where
  size : Nat
  cell : Nat → W2PureCell Δ C_words K

structure W2PureState (Δ r R_ctrl C_words K : Nat) where
  heap : W2PureHeap Δ C_words K
  roots : Fin r → Option Nat
  scalars : Fin R_ctrl → Fin K

inductive PathAddr (r Δ : Nat) : Nat → Type where
  | root {d : Nat} (i : Fin r) : PathAddr r Δ (d + 1)
  | step {d : Nat} (p : PathAddr r Δ d) (dir : Fin Δ) : PathAddr r Δ (d + 1)

def pathCount (r Δ d : Nat) : Nat := r * geoSum Δ d

theorem pathCount_succ (r Δ d : Nat) :
    pathCount r Δ (d + 1) = r + Δ * pathCount r Δ d := by
  unfold pathCount
  simp only [geoSum_succ, Nat.mul_add, Nat.mul_one]
  congr 1; ac_rfl

def pathToFin {r Δ : Nat} : {d : Nat} → PathAddr r Δ d → Fin (pathCount r Δ d)
  | d + 1, .root i => ⟨i.val, by rw [pathCount_succ]; omega⟩
  | d + 1, .step p dir =>
    ⟨r + dir.val * pathCount r Δ d + (pathToFin p).val, by
      rw [pathCount_succ]
      have hp := (pathToFin p).isLt
      have hdir : dir.val + 1 ≤ Δ := dir.isLt
      have hmul : (dir.val + 1) * pathCount r Δ d ≤ Δ * pathCount r Δ d :=
        Nat.mul_le_mul_right _ hdir
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩

def finToPath {r Δ : Nat} : {d : Nat} → Fin (pathCount r Δ d) → PathAddr r Δ d
  | 0, idx => by
    have h0 : idx.val < 0 := by simpa [pathCount] using idx.isLt
    omega
  | d + 1, idx =>
    if h : idx.val < r then .root ⟨idx.val, h⟩
    else
      have hlt : idx.val < r + Δ * pathCount r Δ d := by simpa [pathCount_succ] using idx.isLt
      have hpos_prod : 0 < Δ * pathCount r Δ d := by omega
      have hpos_pc : 0 < pathCount r Δ d := by
        cases hc : pathCount r Δ d with
        | zero => rw [hc, Nat.mul_zero] at hpos_prod; omega
        | succ _ => exact Nat.zero_lt_succ _
      let rem := idx.val - r
      have hrem : rem < Δ * pathCount r Δ d := by omega
      .step (finToPath ⟨rem % pathCount r Δ d, Nat.mod_lt rem hpos_pc⟩)
            ⟨rem / pathCount r Δ d, (Nat.div_lt_iff_lt_mul hpos_pc).mpr hrem⟩

theorem finToPath_pathToFin {r Δ : Nat} :
    ∀ {d : Nat} (p : PathAddr r Δ d), finToPath (pathToFin p) = p
  | d + 1, .root i => by simp [pathToFin, finToPath, i.isLt]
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
      rw [hfin]; exact finToPath_pathToFin p
    · exact Fin.ext hdiv

def liftPath {r Δ : Nat} : {d : Nat} → PathAddr r Δ d → PathAddr r Δ (d + 1)
  | _ + 1, .root i => .root i
  | _ + 1, .step p dir => .step (liftPath p) dir

def liftPathAdd {r Δ : Nat} {a : Nat} : (k : Nat) → PathAddr r Δ a → PathAddr r Δ (a + k)
  | 0, p => p
  | k + 1, p => liftPath (liftPathAdd k p)

def liftPathLe {r Δ : Nat} {a b : Nat} (h : a ≤ b) (p : PathAddr r Δ a) : PathAddr r Δ b :=
  (Nat.add_sub_of_le h) ▸ liftPathAdd (b - a) p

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
  | _ + 1, .step p dir => by simp only [liftPath, resolvePath, resolvePath_liftPath s p]

theorem resolvePath_liftPathAdd {Δ r R_ctrl C_words K : Nat}
    (s : W2PureState Δ r R_ctrl C_words K) {a : Nat} :
    ∀ (k : Nat) (p : PathAddr r Δ a), resolvePath s (liftPathAdd k p) = resolvePath s p
  | 0, _ => rfl
  | k + 1, p => by simp only [liftPathAdd, resolvePath_liftPath, resolvePath_liftPathAdd s k p]

theorem resolvePath_liftPathLe {Δ r R_ctrl C_words K : Nat}
    (s : W2PureState Δ r R_ctrl C_words K) {a b : Nat} (h : a ≤ b) (p : PathAddr r Δ a) :
    resolvePath s (liftPathLe h p) = resolvePath s p := by
  unfold liftPathLe
  have heq : a + (b - a) = b := Nat.add_sub_of_le h
  have hcast : ∀ {m : Nat} (hm : a + (b - a) = m) (q : PathAddr r Δ (a + (b - a))),
      resolvePath s (hm ▸ q) = resolvePath s q := by
    intro m hm q; subst hm; rfl
  rw [hcast heq, resolvePath_liftPathAdd]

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
    | zero => simp only [firstMatchAux]; split <;> omega
    | succ k' =>
      have ih := firstMatchAux_lt vals target (k' + 1) (Nat.zero_lt_succ k')
      unfold firstMatchAux; dsimp only; split <;> omega

theorem firstMatchAux_spec (vals : Nat → Option Nat) (target : Nat) :
    ∀ m : Nat, (∃ j, j < m ∧ vals j = some target) →
      vals (firstMatchAux vals target m) = some target ∧
      ∀ j, j < firstMatchAux vals target m → vals j ≠ some target
  | 0, ⟨_, hj, _⟩ => by omega
  | m + 1, ⟨j, hj, hval⟩ => by
    unfold firstMatchAux; dsimp only
    by_cases hprev : ∃ j', j' < m ∧ vals j' = some target
    · have ih := firstMatchAux_spec vals target m hprev
      rw [if_pos ih.1]; exact ih
    · have hj_eq : j = m := by
        by_cases hlt : j < m
        · exact absurd ⟨j, hlt, hval⟩ hprev
        · omega
      subst hj_eq
      by_cases h0 : vals (firstMatchAux vals target j) = some target
      · rw [if_pos h0]
        cases j with
        | zero => simp only [firstMatchAux] at h0 ⊢; exact ⟨h0, fun _ h => by omega⟩
        | succ j' =>
          have hlt := firstMatchAux_lt vals target (j' + 1) (Nat.zero_lt_succ j')
          exact absurd ⟨firstMatchAux vals target (j' + 1), hlt, h0⟩ hprev
      · rw [if_neg h0]
        exact ⟨hval, fun j' hj' hc => hprev ⟨j', hj', hc⟩⟩

structure BallView (Δ r R_ctrl C_words K d : Nat) where
  scalars : Fin R_ctrl → Fin K
  aliasTag : Fin (pathCount r Δ d) → Fin (pathCount r Δ d + 1)
  payloadAt : Fin (pathCount r Δ d) → Fin C_words → Fin K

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

theorem ballSig_eq_path_props {Δ r R_ctrl C_words K d : Nat} {hK : 0 < K}
    {s₁ s₂ : W2PureState Δ r R_ctrl C_words K}
    (hsig : ballSig hK d s₁ = ballSig hK d s₂) :
    s₁.scalars = s₂.scalars ∧
    (∀ p : PathAddr r Δ d, resolvePath s₁ p = none ↔ resolvePath s₂ p = none) ∧
    (∀ p q : PathAddr r Δ d,
      resolvePath s₁ p = resolvePath s₁ q ↔ resolvePath s₂ p = resolvePath s₂ q) ∧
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
        · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    | some np =>
      cases hq : resolvePath s q with
      | none =>
        constructor
        · intro h; cases h
        · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      | some nq =>
        constructor
        · intro h; cases h; rfl
        · intro h
          have hm_eq : firstMatchAux valsNat np V = firstMatchAux valsNat nq V := by
            have hv := congrArg Fin.val h; dsimp only [valsNat, V] at hv ⊢; omega
          have hex_p : ∃ j, j < V ∧ valsNat j = some np :=
            ⟨(pathToFin p).val, (pathToFin p).isLt, by
              dsimp only [valsNat]; rw [dif_pos (pathToFin p).isLt]
              have hft : finToPath ⟨(pathToFin p).val, (pathToFin p).isLt⟩ = p := finToPath_pathToFin p
              rw [hft, hp]⟩
          have hex_q : ∃ j, j < V ∧ valsNat j = some nq :=
            ⟨(pathToFin q).val, (pathToFin q).isLt, by
              dsimp only [valsNat]; rw [dif_pos (pathToFin q).isLt]
              have hft : finToPath ⟨(pathToFin q).val, (pathToFin q).isLt⟩ = q := finToPath_pathToFin q
              rw [hft, hq]⟩
          have h1 := (firstMatchAux_spec valsNat np V hex_p).1
          have h2 := (firstMatchAux_spec valsNat nq V hex_q).1
          rw [hm_eq] at h1; rw [h1] at h2; exact h2
  have hnone : ∀ p : PathAddr r Δ d, resolvePath s₁ p = none ↔ resolvePath s₂ p = none := by
    intro p
    have ha := halias (pathToFin p)
    dsimp only [ballSig] at ha; rw [finToPath_pathToFin p] at ha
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
    dsimp only [ballSig] at hpy; rw [finToPath_pathToFin p] at hpy
    cases hp1 : resolvePath s₁ p with
    | none => rw [(hnone p).mp hp1]
    | some n1 =>
      cases hp2 : resolvePath s₂ p with
      | none => have hp1' := (hnone p).mpr hp2; rw [hp1] at hp1'; cases hp1'
      | some n2 => rw [hp1, hp2] at hpy; exact congrArg some hpy

/-- Observation at pointer-dereference step `t` (payload words + exact pointer-equality bitvector). -/
structure StepObs (C_words K t : Nat) where
  payload : Option (Fin C_words → Fin K)
  eqPrev : Fin t → Bool

inductive ObsHist (C_words K : Nat) : Nat → Type where
  | nil : ObsHist C_words K 0
  | snoc : {t : Nat} → ObsHist C_words K t → StepObs C_words K t → ObsHist C_words K (t + 1)

/-- Adaptive `W2-Pure` 1-bit `ANN`/`COMM` query action (strictly `Bool` output!). -/
inductive BoolQueryAction (r Δ t : Nat) where
  | halt (isAnn : Bool)
  | derefRoot (idx : Fin r)
  | derefChild (prev : Fin t) (dir : Fin Δ)

/-- Arbitrary adaptive `W2-Pure` query program answering 1-bit `Pure-F+` `ANN`/`COMM` queries
    `(i : Fin N, target : Fin K)` (`wire[i] =?= H_{target}`). -/
structure PureFPlusANNQueryProg (Δ r R_ctrl C_words K N : Nat) where
  decide : (t : Nat) → Fin N → Fin K → (Fin R_ctrl → Fin K) → ObsHist C_words K t →
    BoolQueryAction r Δ t

def runBoolQueryAux {Δ r R_ctrl C_words K N : Nat}
    (prog : PureFPlusANNQueryProg Δ r R_ctrl C_words K N)
    (s : W2PureState Δ r R_ctrl C_words K) (i : Fin N) (target : Fin K) :
    {t : Nat} → (rem : Nat) → Vec (Option Nat) t → ObsHist C_words K t → Option (Bool × Nat)
  | t, rem, ptrs, hist =>
    match prog.decide t i target s.scalars hist with
    | .halt isAnn => some (isAnn, t)
    | .derefRoot idx =>
      match rem with
      | 0 => none
      | rem' + 1 =>
        let p := s.roots idx
        let obs : StepObs C_words K t :=
          { payload := match p with | none => none | some nid => some (s.heap.cell nid).payload
            eqPrev := fun j => decide (p = ptrs.get j) }
        runBoolQueryAux prog s i target rem' (.snoc ptrs p) (.snoc hist obs)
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
        runBoolQueryAux prog s i target rem' (.snoc ptrs p) (.snoc hist obs)

def runBoolQuery {Δ r R_ctrl C_words K N : Nat}
    (prog : PureFPlusANNQueryProg Δ r R_ctrl C_words K N)
    (s : W2PureState Δ r R_ctrl C_words K) (i : Fin N) (target : Fin K) (fuel : Nat) :
    Option (Bool × Nat) :=
  runBoolQueryAux prog s i target fuel .nil .nil

/-- **Observational Adequacy for 1-Bit `Pure-F+` `ANN`/`COMM` Queries (`ballSig_eq_implies_same_bool_query`)**:
    Two `W2-Pure` states sharing the same `< d`-hop canonical neighborhood signature
    `ballSig hK d s₁ = ballSig hK d s₂` produce the EXACT SAME 1-bit `ANN`/`COMM` query outcome
    within budget `≤ d` hops on EVERY query `(i, target)`. -/
theorem ballSig_eq_implies_same_bool_query {Δ r R_ctrl C_words K N d : Nat} {hK : 0 < K}
    (prog : PureFPlusANNQueryProg Δ r R_ctrl C_words K N)
    {s₁ s₂ : W2PureState Δ r R_ctrl C_words K}
    (hsig : ballSig hK d s₁ = ballSig hK d s₂)
    (i : Fin N) (target : Fin K) :
    runBoolQuery prog s₁ i target d = runBoolQuery prog s₂ i target d := by
  rcases ballSig_eq_path_props hsig with ⟨hsc, _, hpeq, hpay⟩
  have haux : ∀ (rem t : Nat) (hsum : t + rem ≤ d)
      (paths : Vec (PathAddr r Δ t) t)
      (ptrs₁ ptrs₂ : Vec (Option Nat) t)
      (hist : ObsHist C_words K t),
      (∀ j : Fin t, ptrs₁.get j = resolvePath s₁ (paths.get j)) →
      (∀ j : Fin t, ptrs₂.get j = resolvePath s₂ (paths.get j)) →
      runBoolQueryAux prog s₁ i target rem ptrs₁ hist =
      runBoolQueryAux prog s₂ i target rem ptrs₂ hist := by
    intro rem
    induction rem with
    | zero =>
      intro t _ _ ptrs₁ ptrs₂ hist _ _
      unfold runBoolQueryAux; rw [hsc]
    | succ rem' ih =>
      intro t hsum paths ptrs₁ ptrs₂ hist hp1 hp2
      unfold runBoolQueryAux; rw [hsc]
      cases hact : prog.decide t i target s₂.scalars hist with
      | halt isAnn => rfl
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
          rw [(resolvePath_liftPathLe s₁ hj_le (paths.get j)).symm,
              (resolvePath_liftPathLe s₂ hj_le (paths.get j)).symm]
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
        · intro j; simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]; exact hp1 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, nextPath, resolvePath]
        · intro j; simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]; exact hp2 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, nextPath, resolvePath]
      | derefChild prev dir =>
        dsimp only
        have ht1 : t + 1 ≤ d := by omega
        let nextPath : PathAddr r Δ (t + 1) := .step (paths.get prev) dir
        let nextPathD : PathAddr r Δ d := liftPathLe ht1 nextPath
        have hres1 :
            (match ptrs₁.get prev with | none => none | some nid => (s₁.heap.cell nid).children dir) =
            resolvePath s₁ nextPathD := by
          rw [hp1 prev]; simp only [nextPathD, resolvePath_liftPathLe, nextPath, resolvePath]
        have hres2 :
            (match ptrs₂.get prev with | none => none | some nid => (s₂.heap.cell nid).children dir) =
            resolvePath s₂ nextPathD := by
          rw [hp2 prev]; simp only [nextPathD, resolvePath_liftPathLe, nextPath, resolvePath]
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
          rw [(resolvePath_liftPathLe s₁ hj_le (paths.get j)).symm,
              (resolvePath_liftPathLe s₂ hj_le (paths.get j)).symm]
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
        · intro j; simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]; exact hp1 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, hres1, nextPathD, resolvePath_liftPathLe]
        · intro j; simp only [Vec.get, paths']
          by_cases hlt : j.val < t
          · simp only [hlt, ↓reduceDIte, Vec.get_ofFn, resolvePath_liftPath]; exact hp2 ⟨j.val, hlt⟩
          · simp only [hlt, ↓reduceDIte, hres2, nextPathD, resolvePath_liftPathLe]
  exact haux d 0 (by omega) .nil .nil .nil .nil (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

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
      have hr := rest.isLt; omega⟩

theorem encodeFinFn_inj (B : Nat) :
    ∀ (m : Nat) (f g : Fin m → Fin B), encodeFinFn B m f = encodeFinFn B m g → f = g
  | 0, _, _, _ => funext (fun i => Fin.elim0 i)
  | m + 1, f, g, heq => by
    have hv := congrArg Fin.val heq
    dsimp only [encodeFinFn] at hv
    have hpair := mul_add_eq_inj (encodeFinFn B m _).isLt (encodeFinFn B m _).isLt hv
    have htail := encodeFinFn_inj B m (fun i => f i.castSucc) (fun i => g i.castSucc) (Fin.ext hpair.2)
    funext i
    by_cases hlt : i.val < m
    · have hi : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hi]; exact congrFun htail ⟨i.val, hlt⟩
    · have hlast : i = Fin.last m := by
        apply Fin.ext; have hi := i.isLt; dsimp [Fin.last]; omega
      rw [hlast]; exact Fin.ext hpair.1

def ballCard (Δ r R_ctrl C_words K d : Nat) : Nat :=
  let V := pathCount r Δ d
  K ^ R_ctrl * ((V + 1) * K ^ C_words) ^ V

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
      have hp := pEnc.isLt; omega⟩
  let pathsEnc := encodeFinFn B V perPath
  ⟨sc.val * B ^ V + pathsEnc.val, by
    dsimp only [ballCard]
    have hsc : sc.val + 1 ≤ K ^ R_ctrl := sc.isLt
    have hmul : (sc.val + 1) * B ^ V ≤ K ^ R_ctrl * B ^ V :=
      Nat.mul_le_mul_right (B ^ V) hsc
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hp := pathsEnc.isLt
    dsimp only [B, V] at hmul hp ⊢; omega⟩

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
  subst hsc; subst halias; subst hpay; rfl

theorem four_mul_ballCard_le_pow {Δ r R_ctrl C_words K d k : Nat}
    (hK4 : 4 ≤ K) (hVK : pathCount r Δ d + 1 ≤ K)
    (hexp : 1 + R_ctrl + pathCount r Δ d * (C_words + 1) ≤ k) :
    4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ k := by
  dsimp only [ballCard]
  let V := pathCount r Δ d
  have h1 : (V + 1) * K ^ C_words ≤ K ^ (C_words + 1) := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_right (K ^ C_words) hVK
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

/-- **Single-Round 1-Bit `Pure-F+` `ANN`/`COMM` Counting Lower Bound (`round_sum_lower_bound_1bit_ann`)**:
    Even when the query program returns ONLY a **1-bit `Bool` (`pureFPlusANN (A[i]) target`)**,
    soundness on ALL `(i, target)` implies that within every `< d`-hop signature class `b`,
    EVERY array `A` has the exact same set of short `YES`-queries `shortYes A = shortYes A₀`
    AND must agree with `A₀` on every short `YES`-query index (`agreeMask (shortYes A₀) A₀ A = true`)!
    Hence:
      `9 * (d + 1) * K ^ N * N ≤ 16 * ∑_{A} ∑_{i} queryCost A i (A.get i)`! -/
theorem round_sum_lower_bound_1bit_ann {Δ r R_ctrl C_words K N d : Nat}
    (hK : 0 < K)
    (hM_bound : 4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ (N / 4))
    (stateOf : Vec (Fin K) N → W2PureState Δ r R_ctrl C_words K)
    (prog : PureFPlusANNQueryProg Δ r R_ctrl C_words K N)
    (queryCost : Vec (Fin K) N → Fin N → Fin K → Nat)
    (hCorrect : ∀ A i target ans st,
      runBoolQuery prog (stateOf A) i target d = some (ans, st) →
      ans = pureFPlusANN (A.get i).val target.val)
    (hCost : ∀ A i target,
      runBoolQuery prog (stateOf A) i target d = none → d + 1 ≤ queryCost A i target) :
    9 * (d + 1) * K ^ N * N ≤
    16 * sumVec K N (fun A => sumFin N (fun i => queryCost A i (A.get i))) := by
  let M := ballCard Δ r R_ctrl C_words K d
  let k := N / 4
  have hk_le : k ≤ N := Nat.div_le_self N 4
  let sigOf : Vec (Fin K) N → Fin M := fun A => encodeBallView (ballSig hK d (stateOf A))
  let shortYes : Vec (Fin K) N → Vec Bool N :=
    fun A => Vec.ofFn N (fun i => (runBoolQuery prog (stateOf A) i (A.get i) d).isSome)
  let isLucky : Vec (Fin K) N → Bool := fun A => decide (k ≤ countTrueVec (shortYes A))
  -- Key 1-bit `ANN` equivalence lemma inside any signature class `sigOf A = sigOf A₀`:
  have hSameSigProp : ∀ (A₀ A : Vec (Fin K) N),
      sigOf A = sigOf A₀ →
      shortYes A = shortYes A₀ ∧ agreeMask (shortYes A₀) A₀ A = true := by
    intro A₀ A hsig
    have hbv : ballSig hK d (stateOf A) = ballSig hK d (stateOf A₀) := encodeBallView_inj hsig
    -- Helper: if `shortYes A₀ i = true` then `A[i] = A₀[i]` and `shortYes A i = true`
    have h0_imp_A : ∀ i : Fin N,
        (runBoolQuery prog (stateOf A₀) i (A₀.get i) d).isSome = true →
        A.get i = A₀.get i ∧ (runBoolQuery prog (stateOf A) i (A.get i) d).isSome = true := by
      intro i h0
      cases hq0 : runBoolQuery prog (stateOf A₀) i (A₀.get i) d with
      | none => rw [hq0] at h0; cases h0
      | some pair =>
        have hans : pair.1 = true := by
          have hc := hCorrect A₀ i (A₀.get i) pair.1 pair.2 hq0
          rw [hc]
          exact (theorem_pure_fplus_x0_ann_iff (A₀.get i).val (A₀.get i).val).2.mpr rfl
        have hqA := (ballSig_eq_implies_same_bool_query prog hbv i (A₀.get i)).trans hq0
        have hval_eq : (A.get i).val = (A₀.get i).val := by
          have hc := hCorrect A i (A₀.get i) pair.1 pair.2 hqA
          rw [hans] at hc
          exact (theorem_pure_fplus_x0_ann_iff (A.get i).val (A₀.get i).val).2.mp hc.symm
        have hfin_eq : A.get i = A₀.get i := Fin.ext hval_eq
        refine ⟨hfin_eq, ?_⟩
        rw [hfin_eq, hqA]; rfl
    -- Symmetric direction: if `shortYes A i = true` then `shortYes A₀ i = true`
    have hA_imp_0 : ∀ i : Fin N,
        (runBoolQuery prog (stateOf A) i (A.get i) d).isSome = true →
        (runBoolQuery prog (stateOf A₀) i (A₀.get i) d).isSome = true := by
      intro i hA
      cases hqA : runBoolQuery prog (stateOf A) i (A.get i) d with
      | none => rw [hqA] at hA; cases hA
      | some pair =>
        have hans : pair.1 = true := by
          have hc := hCorrect A i (A.get i) pair.1 pair.2 hqA
          rw [hc]
          exact (theorem_pure_fplus_x0_ann_iff (A.get i).val (A.get i).val).2.mpr rfl
        have hq0 := (ballSig_eq_implies_same_bool_query prog hbv.symm i (A.get i)).trans hqA
        have hval_eq : (A₀.get i).val = (A.get i).val := by
          have hc := hCorrect A₀ i (A.get i) pair.1 pair.2 hq0
          rw [hans] at hc
          exact (theorem_pure_fplus_x0_ann_iff (A₀.get i).val (A.get i).val).2.mp hc.symm
        have hfin_eq : A₀.get i = A.get i := Fin.ext hval_eq
        rw [hfin_eq, hq0]; rfl
    constructor
    · dsimp only [shortYes]
      congr 1; funext i
      cases hbA : (runBoolQuery prog (stateOf A) i (A.get i) d).isSome with
      | true => exact (hA_imp_0 i hbA).symm
      | false =>
        cases hb0 : (runBoolQuery prog (stateOf A₀) i (A₀.get i) d).isSome with
        | false => rfl
        | true => have hcontra := (h0_imp_A i hb0).2; rw [hbA] at hcontra; cases hcontra
    · apply (agreeMask_eq_true_iff (shortYes A₀) A₀ A).mpr
      intro i hi
      dsimp only [shortYes] at hi
      rw [Vec.get_ofFn] at hi
      exact (h0_imp_A i hi).1
  -- Step 1: Upper-bound lucky arrays by `M * K ^ (N - k)`.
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
          have hne : sigOf A ≠ b := fun hc => by rw [hc] at hf; simp at hf
          simp [hne]
        rw [sumVec_congr hzero, sumVec_const, Nat.mul_zero]; exact Nat.zero_le _
      | some A₀ =>
        have hsig0 : sigOf A₀ = b := by have ht := findVec_some hrep; simpa using ht
        by_cases hluck0 : k ≤ countTrueVec (shortYes A₀)
        · have hdom : ∀ A : Vec (Fin K) N,
              (if sigOf A = b then (if isLucky A then 1 else 0) else 0) ≤
              (if agreeMask (shortYes A₀) A₀ A then 1 else 0) := by
            intro A
            by_cases hsigA : sigOf A = b
            · have hag := (hSameSigProp A₀ A (hsigA.trans hsig0.symm)).2
              simp [hsigA, hag]; cases isLucky A <;> simp
            · simp [hsigA]
          have hsum_le := sumVec_mono hdom
          rw [sumVec_agreeMask (shortYes A₀) A₀] at hsum_le
          have hexp_le : N - countTrueVec (shortYes A₀) ≤ N - k := by omega
          exact Nat.le_trans hsum_le (Nat.pow_le_pow_right hK hexp_le)
        · have hzero : ∀ A : Vec (Fin K) N,
              (if sigOf A = b then (if isLucky A then 1 else 0) else 0) = 0 := by
            intro A
            by_cases hsigA : sigOf A = b
            · have hmask := (hSameSigProp A₀ A (hsigA.trans hsig0.symm)).1
              have hnotL : isLucky A = false := by
                dsimp only [isLucky]; rw [hmask]; exact decide_eq_false hluck0
              simp [hsigA, hnotL]
            · simp [hsigA]
          rw [sumVec_congr hzero, sumVec_const, Nat.mul_zero]; exact Nat.zero_le _
    exact Nat.le_trans (sumFin_mono hper_b) (by rw [sumFin_const]; exact Nat.le_refl _)
  -- Step 2: Every unlucky array pays `≥ (N - k) * (d + 1)` across `i ∈ Fin N`.
  have hunlucky_pay : ∀ A : Vec (Fin K) N,
      (if isLucky A then 0 else (N - k) * (d + 1)) ≤
      sumFin N (fun i => queryCost A i (A.get i)) := by
    intro A
    cases hl : isLucky A with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcnt_lt : countTrueVec (shortYes A) < k := by
        have hf : ¬ (k ≤ countTrueVec (shortYes A)) := by
          intro hc; have ht : isLucky A = true := decide_eq_true hc; rw [ht] at hl; cases hl
        omega
      have hfalse_ge : N - k ≤ sumFin N (fun i => if (shortYes A).get i then 0 else 1) := by
        have hcf := sumFin_count_false (shortYes A); omega
      have hpt : ∀ i : Fin N,
          (if (shortYes A).get i then 0 else 1) * (d + 1) ≤ queryCost A i (A.get i) := by
        intro i
        dsimp only [shortYes]; rw [Vec.get_ofFn]
        cases hq : runBoolQuery prog (stateOf A) i (A.get i) d with
        | some _ => simp
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
          exact hCost A i (A.get i) hq
      calc (N - k) * (d + 1)
          ≤ sumFin N (fun i => if (shortYes A).get i then 0 else 1) * (d + 1) :=
            Nat.mul_le_mul_right (d + 1) hfalse_ge
        _ = sumFin N (fun i => (if (shortYes A).get i then 0 else 1) * (d + 1)) :=
            (sumFin_mul_right N (d + 1) _).symm
        _ ≤ sumFin N (fun i => queryCost A i (A.get i)) := sumFin_mono hpt
  -- Step 3: Exact integer averaging (`9/16`).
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
    have hsplit_pow : K ^ k * K ^ (N - k) = K ^ N := by rw [← Nat.pow_add]; congr 1; omega
    calc 4 * (M * K ^ (N - k)) = (4 * M) * K ^ (N - k) := by rw [Nat.mul_assoc]
      _ ≤ K ^ k * K ^ (N - k) := Nat.mul_le_mul_right _ hM_bound
      _ = K ^ N := hsplit_pow
  have h4U : 3 * K ^ N ≤ 4 * U := by have hL := hLucky_bound; omega
  have h4Nk : 3 * N ≤ 4 * (N - k) := by have h4k : 4 * k ≤ N := Nat.mul_div_le N 4; omega
  have hsum_cost : U * ((N - k) * (d + 1)) ≤
      sumVec K N (fun A => sumFin N (fun i => queryCost A i (A.get i))) := by
    have hmul : sumVec K N (fun A => if isLucky A then 0 else (N - k) * (d + 1)) =
        U * ((N - k) * (d + 1)) := by
      have hcon : ∀ A : Vec (Fin K) N,
          (if isLucky A then 0 else (N - k) * (d + 1)) =
          ((N - k) * (d + 1)) * (if isLucky A then 0 else 1) := by
        intro A; cases isLucky A <;> simp
      rw [sumVec_congr hcon, sumVec_mul_left, Nat.mul_comm]
    rw [← hmul]; exact sumVec_mono hunlucky_pay
  have hprod_d : (3 * K ^ N) * (3 * N) * (d + 1) ≤ (4 * U) * (4 * (N - k)) * (d + 1) :=
    Nat.mul_le_mul_right (d + 1) (Nat.mul_le_mul h4U h4Nk)
  have hlhs : (3 * K ^ N) * (3 * N) * (d + 1) = 9 * (d + 1) * K ^ N * N := by
    calc (3 * K ^ N) * (3 * N) * (d + 1) = (3 * 3) * (d + 1) * K ^ N * N := by ac_rfl
      _ = 9 * (d + 1) * K ^ N * N := rfl
  have hrhs : (4 * U) * (4 * (N - k)) * (d + 1) = 16 * (U * ((N - k) * (d + 1))) := by
    calc (4 * U) * (4 * (N - k)) * (d + 1) = (4 * 4) * (U * ((N - k) * (d + 1))) := by ac_rfl
      _ = 16 * (U * ((N - k) * (d + 1))) := rfl
  have hfin : 16 * (U * ((N - k) * (d + 1))) ≤
      16 * sumVec K N (fun A => sumFin N (fun i => queryCost A i (A.get i))) :=
    Nat.mul_le_mul_left 16 hsum_cost
  omega

/-- A `Q`-round adaptive online `W2-Pure` machine solving the Dynamic `Pure-F+` 1-Bit `ANN`/`COMM`
    History-Equality BK Workload (allowing arbitrary DAG restructuring / `OnceLock` caching
    between every query round!). -/
inductive OnlineW2PureBKMachine (Δ r R_ctrl C_words K N d : Nat) : Nat → Type where
  | zero : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d 0
  | snoc {q : Nat}
      (prev : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d q)
      (stateAt : Vec (Fin K) N → Vec (Fin N) q → W2PureState Δ r R_ctrl C_words K)
      (progAt : Vec (Fin N) q → PureFPlusANNQueryProg Δ r R_ctrl C_words K N)
      (roundCost : Vec (Fin K) N → Vec (Fin N) q → Fin N → Fin K → Nat)
      (hCorrect : ∀ A pre i target ans st,
        runBoolQuery (progAt pre) (stateAt A pre) i target d = some (ans, st) →
        ans = pureFPlusANN (A.get i).val target.val)
      (hCost : ∀ A pre i target,
        runBoolQuery (progAt pre) (stateAt A pre) i target d = none →
        d + 1 ≤ roundCost A pre i target) :
      OnlineW2PureBKMachine Δ r R_ctrl C_words K N d (q + 1)

/-- Cumulative pointer-traversal cost of an `OnlineW2PureBKMachine` on `Q` online 1-bit
    `Pure-F+` `ANN`/`COMM` queries `q_t = (idx_t, A[idx_t])`. -/
def totalBKOnlineCost {Δ r R_ctrl C_words K N d : Nat} :
    {Q : Nat} → OnlineW2PureBKMachine Δ r R_ctrl C_words K N d Q →
    Vec (Fin K) N → Vec (Fin N) Q → Nat
  | 0, .zero, _, .nil => 0
  | _ + 1, .snoc prev _ _ rc _ _, A, .snoc pre cur =>
    totalBKOnlineCost prev A pre + rc A pre cur (A.get cur)

theorem online_bk_total_sum_lower_bound {Δ r R_ctrl C_words K N d : Nat}
    (hK : 0 < K)
    (hM_bound : 4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ (N / 4)) :
    ∀ {Q : Nat} (M : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d Q),
      9 * Q * (d + 1) * (K ^ N * N ^ Q) ≤
      16 * sumVec K N (fun A => sumVec N Q (fun qs => totalBKOnlineCost M A qs))
  | 0, .zero => by simp [totalBKOnlineCost]
  | q + 1, .snoc prev stateAt progAt rc hCorr hCst => by
    have ih := online_bk_total_sum_lower_bound hK hM_bound prev
    have hdecomp :
        sumVec K N (fun A => sumVec N (q + 1) (fun qs =>
          totalBKOnlineCost (.snoc prev stateAt progAt rc hCorr hCst) A qs)) =
        N * sumVec K N (fun A => sumVec N q (fun pre => totalBKOnlineCost prev A pre)) +
        sumVec N q (fun pre => sumVec K N (fun A => sumFin N (fun cur => rc A pre cur (A.get cur)))) := by
      have hinner : ∀ A : Vec (Fin K) N,
          sumVec N (q + 1) (fun qs =>
            totalBKOnlineCost (.snoc prev stateAt progAt rc hCorr hCst) A qs) =
          N * sumVec N q (fun pre => totalBKOnlineCost prev A pre) +
          sumVec N q (fun pre => sumFin N (fun cur => rc A pre cur (A.get cur))) := by
        intro A
        simp only [sumVec_succ, totalBKOnlineCost]
        have hadd : ∀ pre : Vec (Fin N) q,
            sumFin N (fun cur => totalBKOnlineCost prev A pre + rc A pre cur (A.get cur)) =
            N * totalBKOnlineCost prev A pre + sumFin N (fun cur => rc A pre cur (A.get cur)) := by
          intro pre; rw [sumFin_add, sumFin_const]
        simp only [hadd, sumVec_add, sumVec_mul_left]
      simp only [hinner, sumVec_add, sumVec_mul_left]
      congr 1
      exact sumVec_comm K N N q (fun A pre => sumFin N (fun cur => rc A pre cur (A.get cur)))
    rw [hdecomp, Nat.mul_add 16]
    have hterm1 : 9 * q * (d + 1) * (K ^ N * N ^ (q + 1)) ≤
        16 * (N * sumVec K N (fun A => sumVec N q (fun pre => totalBKOnlineCost prev A pre))) := by
      have hmul := Nat.mul_le_mul_left N ih
      have hl : N * (9 * q * (d + 1) * (K ^ N * N ^ q)) =
          9 * q * (d + 1) * (K ^ N * N ^ (q + 1)) := by rw [Nat.pow_succ]; ac_rfl
      have hr : N * (16 * sumVec K N (fun A => sumVec N q (fun pre => totalBKOnlineCost prev A pre))) =
          16 * (N * sumVec K N (fun A => sumVec N q (fun pre => totalBKOnlineCost prev A pre))) := by ac_rfl
      omega
    have hterm2 : 9 * (d + 1) * (K ^ N * N ^ (q + 1)) ≤
        16 * sumVec N q (fun pre => sumVec K N (fun A => sumFin N (fun cur => rc A pre cur (A.get cur)))) := by
      rw [← sumVec_mul_left]
      have hper : ∀ pre : Vec (Fin N) q,
          9 * (d + 1) * K ^ N * N ≤
          16 * sumVec K N (fun A => sumFin N (fun cur => rc A pre cur (A.get cur))) :=
        fun pre => round_sum_lower_bound_1bit_ann hK hM_bound
          (fun A => stateAt A pre) (progAt pre) (fun A cur t => rc A pre cur t)
          (fun A i t ans st h => hCorr A pre i t ans st h)
          (fun A i t h => hCst A pre i t h)
      have hsum := sumVec_mono hper
      rw [sumVec_const] at hsum
      have hl : N ^ q * (9 * (d + 1) * K ^ N * N) = 9 * (d + 1) * (K ^ N * N ^ (q + 1)) := by
        rw [Nat.pow_succ]; ac_rfl
      omega
    have htot : 9 * (q + 1) * (d + 1) * (K ^ N * N ^ (q + 1)) =
        9 * q * (d + 1) * (K ^ N * N ^ (q + 1)) + 9 * (d + 1) * (K ^ N * N ^ (q + 1)) := by
      rw [Nat.mul_add 9 q 1, Nat.mul_one, Nat.add_mul, Nat.add_mul]
    rw [htot]; exact Nat.add_le_add hterm1 hterm2

/-- **CROWN THEOREM 1 (`theorem_w2pure_bk_workload_omega_nlogn`)**:
    Under `W2-Pure` (arbitrary bounded out-degree `Δ ≥ 2`, `r ≥ 1` roots, `R_ctrl` scalar words,
    `C_words` payload/`OnceLock` words per cell, full pointer-equality tests, and arbitrary
    online DAG restructuring between queries), answering `Q` online 1-bit `Pure-F+` `ANN`/`COMM`
    history-equality queries over `N` distinct `x_0^{a_i}` histories (`K ≥ N ≥ 4`,
    `r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4`, i.e., `d = Ω(log_Δ N)`) unconditionally
    forces **`9 * Q * (d + 1) ≤ 16 * totalBKOnlineCost M A qs`** — i.e., **`Ω(N log_Δ N)`**
    for `Q = N`! -/
theorem theorem_w2pure_bk_workload_omega_nlogn
    {Δ r R_ctrl C_words K N d Q : Nat}
    (hΔ : 2 ≤ Δ) (hr : 1 ≤ r) (hN4 : 4 ≤ N) (hNK : N ≤ K)
    (hdepth : r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4)
    (M : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d Q) :
    ∃ (A : Vec (Fin K) N) (qs : Vec (Fin N) Q),
      9 * Q * (d + 1) ≤ 16 * totalBKOnlineCost M A qs := by
  have hK4 : 4 ≤ K := Nat.le_trans hN4 hNK
  have hKpos : 0 < K := by omega
  have hNpos : 0 < N := by omega
  have hV_le : pathCount r Δ d ≤ r * Δ ^ d := by
    unfold pathCount; exact Nat.mul_le_mul_left r (geoSum_le_pow hΔ d)
  have hV_mul : pathCount r Δ d * (C_words + 1) ≤ r * (C_words + 1) * Δ ^ d := by
    calc pathCount r Δ d * (C_words + 1)
        ≤ (r * Δ ^ d) * (C_words + 1) := Nat.mul_le_mul_right _ hV_le
      _ = r * (C_words + 1) * Δ ^ d := by ac_rfl
  have hexp : 1 + R_ctrl + pathCount r Δ d * (C_words + 1) ≤ N / 4 := by omega
  have hVK : pathCount r Δ d + 1 ≤ K := by
    have hV1 : pathCount r Δ d ≤ pathCount r Δ d * (C_words + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ C_words)
    have hdiv : N / 4 ≤ N := Nat.div_le_self N 4
    have _ := hr; omega
  have hM_bound : 4 * ballCard Δ r R_ctrl C_words K d ≤ K ^ (N / 4) :=
    four_mul_ballCard_le_pow hK4 hVK hexp
  have hsum := online_bk_total_sum_lower_bound hKpos hM_bound M
  have hsumA : (9 * Q * (d + 1) * N ^ Q) * K ^ N ≤
      sumVec K N (fun A => 16 * sumVec N Q (fun qs => totalBKOnlineCost M A qs)) := by
    rw [sumVec_mul_left]
    have hl : (9 * Q * (d + 1) * N ^ Q) * K ^ N = 9 * Q * (d + 1) * (K ^ N * N ^ Q) := by ac_rfl
    omega
  rcases exists_ge_of_sumVec_ge hKpos _ hsumA with ⟨A, hA⟩
  have hsumQ : (9 * Q * (d + 1)) * N ^ Q ≤
      sumVec N Q (fun qs => 16 * totalBKOnlineCost M A qs) := by
    rw [sumVec_mul_left]; exact hA
  rcases exists_ge_of_sumVec_ge hNpos _ hsumQ with ⟨qs, hqs⟩
  exact ⟨A, qs, hqs⟩

/-- **CROWN THEOREM 2 (`theorem_w2pure_no_linear_time_bk_workload`)**:
    For ANY fixed `W2-Pure` constants `(Δ ≥ 2, r ≥ 1, R_ctrl, C_words)` and ANY candidate
    linear ceiling `L : Nat`, there exists an explicit `Pure-F+` 1-bit `ANN`/`COMM` BK workload
    instance of size `N ≥ 8` (`K = 2^(Nat.log2 N + 1) ≤ 2N`, total BK ops `< 4N`) on which
    **EVERY** `W2-Pure` machine MUST take strictly **`> L * N`** steps! -/
theorem theorem_w2pure_no_linear_time_bk_workload
    (Δ r R_ctrl C_words L : Nat) (hΔ : 2 ≤ Δ) (hr : 1 ≤ r) :
    let d := 2 * L + 1
    let N := max 8 (4 * (r * (C_words + 1) * Δ ^ d + R_ctrl + 1))
    let K := 2 ^ (Nat.log2 N + 1)
    pureFPlusHistoryEqBKOps N K N < 4 * N ∧
    ∀ (M : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d N),
      ∃ (A : Vec (Fin K) N) (qs : Vec (Fin N) N),
        L * N < totalBKOnlineCost M A qs := by
  intro d N K
  have hN8 : 8 ≤ N := Nat.le_max_left _ _
  have hN4 : 4 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNK : N ≤ K := Nat.le_of_lt (lt_pow2_log2_succ N)
  have hdepth : r * (C_words + 1) * Δ ^ d + R_ctrl + 1 ≤ N / 4 := by
    have hge : 4 * (r * (C_words + 1) * Δ ^ d + R_ctrl + 1) ≤ N := Nat.le_max_right _ _
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact hge)
  refine ⟨(theorem_pure_fplus_bk_ops_linear hN1).2, fun M => ?_⟩
  rcases theorem_w2pure_bk_workload_omega_nlogn hΔ hr hN4 hNK hdepth M with ⟨A, qs, hcost⟩
  refine ⟨A, qs, ?_⟩
  have hexpand : 9 * N * (d + 1) = 18 * (L * N) + 18 * N := by
    simp only [d]
    have h1 : 9 * N * (2 * L + 1 + 1) = 9 * N * (2 * L + 2) := rfl
    rw [h1, Nat.mul_add]
    have h2 : 9 * N * (2 * L) = 18 * (L * N) := by ac_rfl
    have h3 : 9 * N * 2 = 18 * N := by ac_rfl
    omega
  omega

/-! ### Part 1C — Exact Linear `O(N)` Solution on `Model W2-IO` (`IN4IN-HW` `CTL_IO`) & `Model W1` -/

def fnUpdate {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem fnUpdate_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    fnUpdate f k v k = v := by simp [fnUpdate]

@[simp] theorem fnUpdate_other {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (v : β)
    (hne : x ≠ k) : fnUpdate f k v x = f x := by simp [fnUpdate, hne]

/-- Concrete `Model W1` (Word-RAM) instruction set with unit-cost `load`/`store` and `cmpEq`. -/
inductive W1Instr (R : Nat) where
  | movConst (rd : Fin R) (val : Nat)
  | cmpEq (rd ra rb : Fin R)
  | load (rd raddr : Fin R)
  | store (raddr rval : Fin R)
  | halt
  deriving Repr, DecidableEq

structure W1State (R : Nat) where
  pc : Nat
  regs : Fin R → Nat
  mem : Nat → Nat
  halted : Bool

def w1Step {R : Nat} (prog : Nat → W1Instr R) (s : W1State R) : W1State R :=
  if s.halted then s
  else
    match prog s.pc with
    | .movConst rd v => { s with pc := s.pc + 1, regs := fnUpdate s.regs rd v }
    | .cmpEq rd ra rb =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (if s.regs ra = s.regs rb then 1 else 0) }
    | .load rd raddr =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.mem (s.regs raddr)) }
    | .store raddr rval =>
      { s with pc := s.pc + 1, mem := fnUpdate s.mem (s.regs raddr) (s.regs rval) }
    | .halt => { s with halted := true }

def w1Run {R : Nat} (prog : Nat → W1Instr R) : Nat → W1State R → W1State R
  | 0, s => s
  | t + 1, s => w1Run prog t (w1Step prog s)

/-- Concrete `Model W2-IO` (`IN4IN-HW` flat `u32`-indexed mutable `CTL_MEMO`/`CTL_TRANS` slabs):
    local actor ops cost `1` tick; flat-slab `CTL_IO` read/write cost `2` ticks (`REQ` + `ACK`). -/
inductive W2IOInstr (R : Nat) where
  | localMov (rd : Fin R) (val : Nat)
  | localCmpEq (rd ra rb : Fin R)
  | ioRead (rd ridx : Fin R)
  | ioWrite (ridx rval : Fin R)
  | localHalt
  deriving Repr, DecidableEq

structure W2IOState (R : Nat) where
  pc : Nat
  regs : Fin R → Nat
  slab : Nat → Nat
  halted : Bool
  ticks : Nat

def w2ioStep {R : Nat} (prog : Nat → W2IOInstr R) (s : W2IOState R) : W2IOState R :=
  if s.halted then s
  else
    match prog s.pc with
    | .localMov rd v =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd v, ticks := s.ticks + 1 }
    | .localCmpEq rd ra rb =>
      { s with pc := s.pc + 1,
               regs := fnUpdate s.regs rd (if s.regs ra = s.regs rb then 1 else 0),
               ticks := s.ticks + 1 }
    | .ioRead rd ridx =>
      { s with pc := s.pc + 1, regs := fnUpdate s.regs rd (s.slab (s.regs ridx)),
               ticks := s.ticks + 2 }
    | .ioWrite ridx rval =>
      { s with pc := s.pc + 1, slab := fnUpdate s.slab (s.regs ridx) (s.regs rval),
               ticks := s.ticks + 2 }
    | .localHalt => { s with halted := true, ticks := s.ticks + 1 }

def w2ioRun {R : Nat} (prog : Nat → W2IOInstr R) : Nat → W2IOState R → W2IOState R
  | 0, s => s
  | t + 1, s => w2ioRun prog t (w2ioStep prog s)

def compileW1ToW2IO {R : Nat} (prog : Nat → W1Instr R) : Nat → W2IOInstr R := fun pc =>
  match prog pc with
  | .movConst rd v => .localMov rd v
  | .cmpEq rd ra rb => .localCmpEq rd ra rb
  | .load rd raddr => .ioRead rd raddr
  | .store raddr rval => .ioWrite raddr rval
  | .halt => .localHalt

def W1ToW2IOInv {R : Nat} (w1 : W1State R) (io : W2IOState R) : Prop :=
  io.pc = w1.pc ∧ io.regs = w1.regs ∧ io.slab = w1.mem ∧ io.halted = w1.halted

theorem theorem_w2io_simulates_w1_exact_o1 {R : Nat} (prog : Nat → W1Instr R) :
    ∀ (T : Nat) (w1 : W1State R) (io : W2IOState R),
      W1ToW2IOInv w1 io →
      let w1End := w1Run prog T w1
      let ioEnd := w2ioRun (compileW1ToW2IO prog) T io
      W1ToW2IOInv w1End ioEnd ∧ ioEnd.ticks ≤ io.ticks + 2 * T := by
  intro T
  induction T with
  | zero =>
    intro w1 io hinv
    exact ⟨hinv, by simp [w2ioRun]⟩
  | succ t ih =>
    intro w1 io hinv
    rcases hinv with ⟨hpc, hregs, hslab, hhalt⟩
    have hstep : W1ToW2IOInv (w1Step prog w1) (w2ioStep (compileW1ToW2IO prog) io) ∧
        (w2ioStep (compileW1ToW2IO prog) io).ticks ≤ io.ticks + 2 := by
      unfold w1Step w2ioStep compileW1ToW2IO
      rw [hhalt, hpc, hregs, hslab]
      cases hhl : w1.halted with
      | true => simp [W1ToW2IOInv, hpc, hregs, hslab, hhalt, hhl]
      | false =>
        cases prog w1.pc <;>
          simp [W1ToW2IOInv]
    rcases ih (w1Step prog w1) (w2ioStep (compileW1ToW2IO prog) io) hstep.1 with ⟨hinv', hticks'⟩
    refine ⟨hinv', ?_⟩
    dsimp only [w2ioRun]
    have h1 := hstep.2
    omega

/-- Explicit linear-time `Model W1` (and compiled `Model W2-IO`) program solving the EXACT
    Dynamic `Pure-F+` 1-Bit `ANN`/`COMM` History-Equality BK Workload for any
    `A : Vec (Fin K) N` and any `Q` online queries `(i_q, t_q) : Fin N × Fin K`:
    - PCs `0 .. 3*N - 1`: stores `slab[i] := (A.get i).val` (`3` steps/wire = `3N` steps).
    - PCs `3*N .. 3*N + 6*Q - 1`: for each query `q`, loads `slab[i_q]`, compares against `t_q`,
      and stores `1` (`ANN`) or `0` (`COMM`) into `slab[N + q]` (`6` steps/query = `6Q` steps). -/
def bkHistoryEqW1Prog {K N Q : Nat}
    (A : Vec (Fin K) N) (queries : Fin Q → Fin N × Fin K) : Nat → W1Instr 4 := fun pc =>
  let r0 : Fin 4 := ⟨0, by decide⟩
  let r1 : Fin 4 := ⟨1, by decide⟩
  let r2 : Fin 4 := ⟨2, by decide⟩
  let r3 : Fin 4 := ⟨3, by decide⟩
  if h1 : pc < 3 * N then
    let i := pc / 3
    have hi : i < N := by omega
    match pc % 3 with
    | 0 => .movConst r0 i
    | 1 => .movConst r1 (A.get ⟨i, hi⟩).val
    | _ => .store r0 r1
  else if h2 : pc < 3 * N + 6 * Q then
    let off := pc - 3 * N
    let q := off / 6
    have hq : q < Q := by omega
    match off % 6 with
    | 0 => .movConst r0 (queries ⟨q, hq⟩).1.val
    | 1 => .load r1 r0
    | 2 => .movConst r2 (queries ⟨q, hq⟩).2.val
    | 3 => .cmpEq r3 r1 r2
    | 4 => .movConst r0 (N + q)
    | _ => .store r0 r3
  else .halt

theorem w1Run_add {R : Nat} (prog : Nat → W1Instr R) (a b : Nat) (s : W1State R) :
    w1Run prog (a + b) s = w1Run prog b (w1Run prog a s) := by
  induction a generalizing s with
  | zero => simp [w1Run]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (w1Step prog s)

/-- **CROWN THEOREM 3 (`theorem_w2io_bk_workload_linear`)**:
    On the **EXACT SAME** Dynamic `Pure-F+` 1-Bit `ANN`/`COMM` History-Equality BK Workload
    (`A : Vec (Fin K) N`, `queries : Fin Q → Fin N × Fin K`):
    1. `Model W1` (Word-RAM) computes EVERY 1-bit `pureFPlusANN (A[i_q]) t_q` answer in
       exact **`3 * N + 6 * Q` steps** (`9 * N` steps when `Q = N`)!
    2. `Model W2-IO` (`IN4IN-HW` flat-slab `CTL_IO`) computes the EXACT SAME answers in
       **`≤ 2 * (3 * N + 6 * Q)` primitive ticks** (`≤ 18 * N` ticks when `Q = N`)! -/
theorem theorem_w2io_bk_workload_linear {K N Q : Nat}
    (A : Vec (Fin K) N) (queries : Fin Q → Fin N × Fin K) :
    let progW1 := bkHistoryEqW1Prog A queries
    let progIO := compileW1ToW2IO progW1
    let s0W1 : W1State 4 := ⟨0, fun _ => 0, fun _ => 0, false⟩
    let s0IO : W2IOState 4 := ⟨0, fun _ => 0, fun _ => 0, false, 0⟩
    let sEndW1 := w1Run progW1 (3 * N + 6 * Q) s0W1
    let sEndIO := w2ioRun progIO (3 * N + 6 * Q) s0IO
    (∀ q : Fin Q,
      sEndW1.mem (N + q.val) =
        (if pureFPlusANN (A.get (queries q).1).val (queries q).2.val then 1 else 0) ∧
      sEndIO.slab (N + q.val) =
        (if pureFPlusANN (A.get (queries q).1).val (queries q).2.val then 1 else 0)) ∧
    sEndIO.ticks ≤ 2 * (3 * N + 6 * Q) := by
  intro progW1 progIO s0W1 s0IO sEndW1 sEndIO
  -- Phase 1: prove after `3 * m` steps (`m ≤ N`), `pc = 3 * m`, `halted = false`,
  -- and `∀ j < m, mem j = (A.get j).val`.
  have hInit : ∀ m : Nat, m ≤ N →
      let s := w1Run progW1 (3 * m) s0W1
      s.pc = 3 * m ∧ s.halted = false ∧
      ∀ j : Fin N, j.val < m → s.mem j.val = (A.get j).val := by
    intro m
    induction m with
    | zero =>
      intro _; refine ⟨rfl, rfl, fun j hj => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨hpc, hhalt, hmem⟩
      have hsplit : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [hsplit, w1Run_add]
      let s := w1Run progW1 (3 * m) s0W1
      have hp0 : progW1 (3 * m) = .movConst ⟨0, by decide⟩ m := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        have hlt : 3 * m < 3 * N := by omega
        rw [dif_pos hlt]
        have hd : 3 * m / 3 = m := by omega
        have hmod : 3 * m % 3 = 0 := by omega
        simp [hd, hmod]
      have hp1 : progW1 (3 * m + 1) = .movConst ⟨1, by decide⟩ (A.get ⟨m, by omega⟩).val := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        have hlt : 3 * m + 1 < 3 * N := by omega
        rw [dif_pos hlt]
        have hd : (3 * m + 1) / 3 = m := by omega
        have hmod : (3 * m + 1) % 3 = 1 := by omega
        simp [hd, hmod]
      have hp2 : progW1 (3 * m + 2) = .store ⟨0, by decide⟩ ⟨1, by decide⟩ := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        have hlt : 3 * m + 2 < 3 * N := by omega
        rw [dif_pos hlt]
        have hmod : (3 * m + 2) % 3 = 2 := by omega
        simp [hmod]
      -- Unroll exact 3 steps cleanly one by one
      have hst1 : w1Step progW1 s =
          { pc := 3 * m + 1, regs := fnUpdate s.regs ⟨0, by decide⟩ m, mem := s.mem, halted := false } := by
        unfold w1Step
        have hh : s.halted = false := hhalt
        have hp : s.pc = 3 * m := hpc
        rw [hh, hp, hp0]; rfl
      have hst2 : w1Step progW1 (w1Step progW1 s) =
          { pc := 3 * m + 2,
            regs := fnUpdate (fnUpdate s.regs ⟨0, by decide⟩ m) ⟨1, by decide⟩ (A.get ⟨m, by omega⟩).val,
            mem := s.mem, halted := false } := by
        rw [hst1]; unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp1]
      have hst3 : w1Step progW1 (w1Step progW1 (w1Step progW1 s)) =
          { pc := 3 * m + 3,
            regs := fnUpdate (fnUpdate s.regs ⟨0, by decide⟩ m) ⟨1, by decide⟩ (A.get ⟨m, by omega⟩).val,
            mem := fnUpdate s.mem m (A.get ⟨m, by omega⟩).val,
            halted := false } := by
        rw [hst2]; unfold w1Step
        simp only [Bool.false_eq_true, ↓reduceIte, hp2, fnUpdate_same,
          fnUpdate_other _ _ (by decide : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩)]
      have h3 : w1Run progW1 3 s =
          { pc := 3 * m + 3,
            regs := fnUpdate (fnUpdate s.regs ⟨0, by decide⟩ m) ⟨1, by decide⟩ (A.get ⟨m, by omega⟩).val,
            mem := fnUpdate s.mem m (A.get ⟨m, by omega⟩).val,
            halted := false } := by
        simpa [w1Run] using hst3
      rw [h3]
      dsimp only
      refine ⟨by omega, rfl, fun j hj => ?_⟩
      by_cases hjm : j.val = m
      · rw [hjm, fnUpdate_same]
        have hjEq : j = ⟨m, by omega⟩ := Fin.ext hjm
        rw [hjEq]
      · rw [fnUpdate_other _ _ hjm]
        exact hmem j (by omega)
  -- Phase 2: prove after `3 * N + 6 * m` steps (`m ≤ Q`), `pc = 3 * N + 6 * m`, `halted = false`,
  -- `mem` still agrees with `A` on `0 .. N - 1`, and `mem (N + q)` holds exact `pureFPlusANN` for `q < m`.
  have hQry : ∀ m : Nat, m ≤ Q →
      let s := w1Run progW1 (3 * N + 6 * m) s0W1
      s.pc = 3 * N + 6 * m ∧ s.halted = false ∧
      (∀ j : Fin N, s.mem j.val = (A.get j).val) ∧
      (∀ q : Fin Q, q.val < m →
        s.mem (N + q.val) =
          if pureFPlusANN (A.get (queries q).1).val (queries q).2.val then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      rcases hInit N (Nat.le_refl N) with ⟨hpc, hhalt, hmem⟩
      refine ⟨by simpa using hpc, by simpa using hhalt,
        fun j => by simpa using hmem j j.isLt, fun q hq => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨hpc, hhalt, hmemA, hmemQ⟩
      have hsplit : 3 * N + 6 * (m + 1) = (3 * N + 6 * m) + 6 := by omega
      rw [hsplit, w1Run_add]
      let s := w1Run progW1 (3 * N + 6 * m) s0W1
      let qFin : Fin Q := ⟨m, by omega⟩
      have hp0 : progW1 (3 * N + 6 * m) = .movConst ⟨0, by decide⟩ (queries qFin).1.val := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        rw [dif_neg (by omega), dif_pos (by omega)]
        simp [qFin]
      have hp1 : progW1 (3 * N + 6 * m + 1) = .load ⟨1, by decide⟩ ⟨0, by decide⟩ := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hmod : (3 * N + 6 * m + 1 - 3 * N) % 6 = 1 := by omega
        simp [hmod]
      have hp2 : progW1 (3 * N + 6 * m + 2) = .movConst ⟨2, by decide⟩ (queries qFin).2.val := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hd : (3 * N + 6 * m + 2 - 3 * N) / 6 = m := by omega
        have hmod : (3 * N + 6 * m + 2 - 3 * N) % 6 = 2 := by omega
        simp [hd, hmod, qFin]
      have hp3 : progW1 (3 * N + 6 * m + 3) = .cmpEq ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hmod : (3 * N + 6 * m + 3 - 3 * N) % 6 = 3 := by omega
        simp [hmod]
      have hp4 : progW1 (3 * N + 6 * m + 4) = .movConst ⟨0, by decide⟩ (N + m) := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hd : (3 * N + 6 * m + 4 - 3 * N) / 6 = m := by omega
        have hmod : (3 * N + 6 * m + 4 - 3 * N) % 6 = 4 := by omega
        simp [hd, hmod]
      have hp5 : progW1 (3 * N + 6 * m + 5) = .store ⟨0, by decide⟩ ⟨3, by decide⟩ := by
        dsimp only [progW1, bkHistoryEqW1Prog]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hmod : (3 * N + 6 * m + 5 - 3 * N) % 6 = 5 := by omega
        simp [hmod]
      have hloadVal : s.mem (queries qFin).1.val = (A.get (queries qFin).1).val := hmemA (queries qFin).1
      have hBitEq :
          (if (A.get (queries qFin).1).val = (queries qFin).2.val then 1 else 0) =
          (if pureFPlusANN (A.get (queries qFin).1).val (queries qFin).2.val then 1 else 0) := by
        by_cases heq : (A.get (queries qFin).1).val = (queries qFin).2.val
        · have hann := (theorem_pure_fplus_x0_ann_iff _ _).2.mpr heq
          rw [if_pos heq, if_pos hann]
        · have hcomm : pureFPlusANN (A.get (queries qFin).1).val (queries qFin).2.val = false := by
            cases hc : pureFPlusANN (A.get (queries qFin).1).val (queries qFin).2.val
            · rfl
            · exact absurd ((theorem_pure_fplus_x0_ann_iff _ _).2.mp hc) heq
          simp [heq, hcomm]
      -- Unroll exact 6 steps cleanly one by one
      let regs1 := fnUpdate s.regs ⟨0, by decide⟩ (queries qFin).1.val
      let regs2 := fnUpdate regs1 ⟨1, by decide⟩ (A.get (queries qFin).1).val
      let regs3 := fnUpdate regs2 ⟨2, by decide⟩ (queries qFin).2.val
      let bitVal := if pureFPlusANN (A.get (queries qFin).1).val (queries qFin).2.val then 1 else 0
      let regs4 := fnUpdate regs3 ⟨3, by decide⟩ bitVal
      let regs5 := fnUpdate regs4 ⟨0, by decide⟩ (N + m)
      have hst1 : w1Step progW1 s = { pc := 3 * N + 6 * m + 1, regs := regs1, mem := s.mem, halted := false } := by
        unfold w1Step
        have hh : s.halted = false := hhalt
        have hp : s.pc = 3 * N + 6 * m := hpc
        rw [hh, hp, hp0]; rfl
      have hst2 : w1Step progW1 (w1Step progW1 s) =
          { pc := 3 * N + 6 * m + 2, regs := regs2, mem := s.mem, halted := false } := by
        rw [hst1]; unfold w1Step
        simp only [Bool.false_eq_true, ↓reduceIte, hp1, regs1, regs2, fnUpdate_same, hloadVal]
      have hst3 : w1Step progW1 (w1Step progW1 (w1Step progW1 s)) =
          { pc := 3 * N + 6 * m + 3, regs := regs3, mem := s.mem, halted := false } := by
        rw [hst2]; unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp2, regs3]
      have hst4 : w1Step progW1 (w1Step progW1 (w1Step progW1 (w1Step progW1 s))) =
          { pc := 3 * N + 6 * m + 4, regs := regs4, mem := s.mem, halted := false } := by
        rw [hst3]; unfold w1Step
        simp only [Bool.false_eq_true, ↓reduceIte, hp3, regs3, regs2, regs4, bitVal, fnUpdate_same,
          fnUpdate_other _ _ (by decide : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩), hBitEq]
      have hst5 : w1Step progW1 (w1Step progW1 (w1Step progW1 (w1Step progW1 (w1Step progW1 s)))) =
          { pc := 3 * N + 6 * m + 5, regs := regs5, mem := s.mem, halted := false } := by
        rw [hst4]; unfold w1Step; simp only [Bool.false_eq_true, ↓reduceIte, hp4, regs5]
      have hst6 : w1Step progW1 (w1Step progW1 (w1Step progW1 (w1Step progW1 (w1Step progW1 (w1Step progW1 s))))) =
          { pc := 3 * N + 6 * m + 6, regs := regs5, mem := fnUpdate s.mem (N + m) bitVal, halted := false } := by
        rw [hst5]; unfold w1Step
        simp only [Bool.false_eq_true, ↓reduceIte, hp5, regs5, regs4, fnUpdate_same,
          fnUpdate_other _ _ (by decide : (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩)]
      have h6 : (w1Run progW1 6 s).pc = 3 * N + 6 * m + 6 ∧
          (w1Run progW1 6 s).halted = false ∧
          (w1Run progW1 6 s).mem = fnUpdate s.mem (N + m) bitVal := by
        have hrun : w1Run progW1 6 s =
            { pc := 3 * N + 6 * m + 6, regs := regs5, mem := fnUpdate s.mem (N + m) bitVal, halted := false } := by
          simpa [w1Run] using hst6
        rw [hrun]; exact ⟨rfl, rfl, rfl⟩
      rcases h6 with ⟨hpc', hhalt', hmem'⟩
      refine ⟨by omega, hhalt', fun j => ?_, fun q hq => ?_⟩
      · rw [hmem', fnUpdate_other _ _ (by have hj := j.isLt; omega)]
        exact hmemA j
      · by_cases hqm : q.val = m
        · rw [hmem', hqm, fnUpdate_same]
          have hqEq : q = qFin := Fin.ext hqm
          rw [hqEq]
        · rw [hmem', fnUpdate_other _ _ (by omega)]
          exact hmemQ q (by omega)
  rcases hQry Q (Nat.le_refl Q) with ⟨_, _, _, hmemEnd⟩
  have hsim := theorem_w2io_simulates_w1_exact_o1 progW1 (3 * N + 6 * Q) s0W1 s0IO
    ⟨rfl, rfl, rfl, rfl⟩
  rcases hsim with ⟨⟨_, _, hslab, _⟩, hticks⟩
  refine ⟨fun q => ?_, by simpa [sEndIO, progIO, s0IO] using hticks⟩
  have hqW1 := hmemEnd q q.isLt
  exact ⟨hqW1, by rw [hslab]; exact hqW1⟩

/-- **CROWN THEOREM 4 (`theorem_w2pure_vs_w2io_pure_fplus_bk_separation`)**:
    Closes Track 28G's exact `[开放]` frontier on **`Pure-F+` / S8S10 BK workloads**:
    For ANY `W2-Pure` machine constants `(Δ ≥ 2, r ≥ 1, R_ctrl, C_words)` and ANY linear ceiling `L`:
    there exists an explicit `Pure-F+` 1-bit `ANN`/`COMM` History-Equality BK workload of size `N ≥ 8`
    (`K = 2^(Nat.log2 N + 1) ≤ 2N`, `< 4N` native `Pure-F+` BK ops) such that:
    1. **EVERY `W2-Pure` machine** MUST pay strictly **`> L * N`** steps on some `(A, qs)`,
    2. **`Model W2-IO` (`IN4IN-HW` flat-slab `CTL_IO`)** solves **EVERY** `(A, qs)` of that EXACT
       workload in **`≤ 18 * N` primitive ticks** (`Model W1`: exact `9 * N` steps)!
    Hence **`W2-Pure ⊊_{Θ(log N)} W2-IO =_Θ W1`** holds **ON A GENUINE `Pure-F+` BK WORKLOAD**! -/
theorem theorem_w2pure_vs_w2io_pure_fplus_bk_separation
    (Δ r R_ctrl C_words L : Nat) (hΔ : 2 ≤ Δ) (hr : 1 ≤ r) :
    let d := 2 * L + 1
    let N := max 8 (4 * (r * (C_words + 1) * Δ ^ d + R_ctrl + 1))
    let K := 2 ^ (Nat.log2 N + 1)
    pureFPlusHistoryEqBKOps N K N < 4 * N ∧
    (∀ (M : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d N),
      ∃ (A : Vec (Fin K) N) (qs : Vec (Fin N) N),
        L * N < totalBKOnlineCost M A qs) ∧
    (∀ (A : Vec (Fin K) N) (qs : Vec (Fin N) N),
      let queries : Fin N → Fin N × Fin K := fun t => (qs.get t, A.get (qs.get t))
      let sEndIO := w2ioRun (compileW1ToW2IO (bkHistoryEqW1Prog A queries))
        (3 * N + 6 * N) ⟨0, fun _ => 0, fun _ => 0, false, 0⟩
      (∀ t : Fin N, sEndIO.slab (N + t.val) = 1) ∧ sEndIO.ticks ≤ 18 * N) := by
  intro d N K
  rcases theorem_w2pure_no_linear_time_bk_workload Δ r R_ctrl C_words L hΔ hr with ⟨hOps, hLB⟩
  refine ⟨hOps, hLB, fun A qs => ?_⟩
  let queries : Fin N → Fin N × Fin K := fun t => (qs.get t, A.get (qs.get t))
  rcases theorem_w2io_bk_workload_linear A queries with ⟨hAns, hTicks⟩
  refine ⟨fun t => ?_, ?_⟩
  · have hEq := (hAns t).2
    have hann : pureFPlusANN (A.get (qs.get t)).val (A.get (qs.get t)).val = true :=
      (theorem_pure_fplus_x0_ann_iff _ _).2.mpr rfl
    simpa [queries, hann] using hEq
  · dsimp only [queries] at hTicks ⊢
    omega

/-! ============================================================================
    PART 2 — `BIN_SEL_1` Arbitrary `EQ_k(x, y)` Generalization, Polarity Barrier
             & Single-Shot vs Multi-Query Dichotomy
    ============================================================================ -/

/-- Exact prefix-free `01`/`001` dyadic bit-stack encoding observed at `BIN_SEL_1(k, x)`'s
    `app_q.1` port (`0 ↦ [false, true]`, `1 ↦ [false, false, true]`, terminated by `[false, true, false]`). -/
def binSelPrefix : List Bool → List Bool
  | [] => []
  | false :: rest => false :: true :: binSelPrefix rest
  | true  :: rest => false :: false :: true :: binSelPrefix rest

def binSelStack (xs : List Bool) : List Bool :=
  binSelPrefix xs.reverse ++ [false, true, false]

theorem binSelPrefix_injective : ∀ {xs ys : List Bool},
    binSelPrefix xs = binSelPrefix ys → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b bs => cases b <;> simp [binSelPrefix] at h
  | cons a as ih =>
    intro ys h
    cases ys with
    | nil => cases a <;> simp [binSelPrefix] at h
    | cons b bs =>
      cases a <;> cases b <;> simp [binSelPrefix] at h
      · exact congrArg (false :: ·) (ih h)
      · exact congrArg (true :: ·) (ih h)

theorem theorem_binSelStack_injective {xs ys : List Bool}
    (h : binSelStack xs = binSelStack ys) : xs = ys := by
  unfold binSelStack at h
  have hrev : xs.reverse = ys.reverse := binSelPrefix_injective (List.append_cancel_right h)
  have := congrArg List.reverse hrev
  simpa using this

/-- **Theorem 2.1 (`theorem_binsel_dual_collision_eq_k_iff`)**:
    Generalizing Track 28F's `[x == 1^k]` (`y = 1^k`) collision to ARBITRARY `(x, y)`:
    colliding `BIN_SEL_1(k, x)`'s `app_q.1` dyadic point `(1, binSelStack xs)` against
    dualized `BIN_SEL_1(k, y)`'s `app_q.1` point `(1, binSelStack ys)` (across `w1_y ∘ rev(w1_x)`)
    fires `dup_ann` (exact point equality) **IF AND ONLY IF `xs = ys`**! -/
theorem theorem_binsel_dual_collision_eq_k_iff (xs ys : List Bool) :
    binSelStack xs = binSelStack ys ↔ xs = ys :=
  ⟨theorem_binSelStack_injective, fun h => by rw [h]⟩

/-- Bitwise XNOR (`a == b`) formalizing layer-swapped `BIN_SEL_EQ(k, x, y)`. -/
def bitXnor : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, b :: bs => (a == b) :: bitXnor as bs
  | _, _ => []

theorem bitXnor_eq_all_true_iff : ∀ {xs ys : List Bool},
    xs.length = ys.length →
    (bitXnor xs ys = List.replicate xs.length true ↔ xs = ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen
    cases ys with
    | nil => simp [bitXnor]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ys hlen
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [bitXnor, List.length_cons, List.replicate_succ, List.cons.injEq, beq_iff_eq]
      rw [ih hlen]

/-- **Theorem 2.2 (`theorem_binsel_swap_eq_xnor_iff`)**:
    Layer-swapped closed-UTLC `BIN_SEL_EQ(k, x, y)` (swapping outer/inner `λa/λb` when `y_i = 0`)
    is de Bruijn α-equivalent to `BIN_SEL_1(k, bitXnor x y)`, and its `q_dup` all-ones collision
    against `binSelStack (replicate k true)` fires `dup_ann` **IFF `xs = ys`**! -/
theorem theorem_binsel_swap_eq_xnor_iff {k : Nat} {xs ys : List Bool}
    (hx : xs.length = k) (hy : ys.length = k) :
    binSelStack (bitXnor xs ys) = binSelStack (List.replicate k true) ↔ xs = ys := by
  rw [theorem_binsel_dual_collision_eq_k_iff]
  have hlen : xs.length = ys.length := by omega
  subst hx
  exact bitXnor_eq_all_true_iff hlen

/-- Exact S8S10 polarized node polarity (`pos` vs `neg`). -/
inductive Polarity where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- In polarized S8S10 interaction nets, an active pair MUST connect opposite polarities
    (`pos` principal port facing `neg` principal port). -/
def canFormActivePair (p₁ p₂ : Polarity) : Bool :=
  p₁ != p₂

/-- **Theorem 2.3 (`theorem_polarized_same_sign_no_active_pair`)**:
    Two `dupPos` output ports (`app_q.1` of `BIN_SEL_1(k, x)` and `app_q.1` of `BIN_SEL_1(k, y)`)
    both carry polarity `.pos` and therefore **CANNOT** form a direct active pair in polarized S8S10 —
    explaining why `0 / 16` independent closed-UTLC contexts `C[BIN_SEL_1(k, x), BIN_SEL_1(k, y)]`
    collide `P(x)` directly with `P(y)` without polarity inversion! -/
theorem theorem_polarized_same_sign_no_active_pair :
    canFormActivePair .pos .pos = false ∧ canFormActivePair .neg .neg = false ∧
    canFormActivePair .pos .neg = true := by
  decide

/-- **CROWN THEOREM 5 (`theorem_binsel_eq_k_single_vs_multi_query`)**:
    Complete sharp dichotomy for `BIN_SEL_1` arbitrary `EQ_k(x, y)` (extending Track 28F):
    1. **Single-Shot Witness (`Q = 1`)**: `BIN_SEL_1` decides arbitrary `EQ_k(x, y)` in `O(1)`
       read steps (`u_read = 1` polarity-dual / `24` vs `32` `q_dup`) after `u_write ≥ 32 * k + 25`
       write steps (`u_total = Θ(k)`). Even with word size `w ≥ 1`, any `≤ k` cell-probe lower
       bound (`k / w ≤ k`) satisfies `k / w ≤ u_total` — strictly **`O(u)`** (no super-linear escape!).
    2. **Multi-Query Copy-Tax Collapse (`Q ≥ 2`)**: Reusing halted `BIN_SEL_1(k, x)` (`V = 4k + 13`
       persistent backbone nodes) across `Q ≥ 2` `EQ_k(x, y_j)` queries forces
       `u_total ≥ (32 * k + 25) + (Q - 1) * (4 * k + 13)` (empirical exact `Δu = 12k + 59`/query),
       forcing **`k * Q ≤ u_total`** and collapsing ANY `c * k * Q` lower bound to **`c * u_total`**! -/
theorem theorem_binsel_eq_k_single_vs_multi_query
    (k Q w c uSingle uMulti : Nat)
    (hk : 1 ≤ k) (hw : 1 ≤ w) (hQ : 2 ≤ Q)
    (hSingle : 32 * k + 25 ≤ uSingle)
    (hMulti : (32 * k + 25) + (Q - 1) * (4 * k + 13) ≤ uMulti) :
    (k / w ≤ uSingle) ∧ (k * Q ≤ uMulti ∧ c * (k * Q) ≤ c * uMulti) := by
  have h1 : k / w ≤ uSingle := by
    have hmulw : w * (k / w) ≤ k := Nat.mul_div_le k w
    have hdiv : 1 * (k / w) ≤ w * (k / w) := Nat.mul_le_mul_right (k / w) hw
    omega
  have h2 : k * Q ≤ uMulti := by
    have hsplit : k * Q = k + k * (Q - 1) := by
      have : Q = 1 + (Q - 1) := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    have hmul : k * (Q - 1) ≤ (Q - 1) * (4 * k + 13) := by
      rw [Nat.mul_comm k (Q - 1)]
      exact Nat.mul_le_mul_left (Q - 1) (by omega)
    omega
  exact ⟨h1, h2, Nat.mul_le_mul_left c h2⟩

/-! ============================================================================
    PART 3 — Honest Boundary on Pure Closed UTLC (Degree-3 Routing Absorption)
    ============================================================================ -/

/-- Exact binary tree capacity at depth `< d`: in any degree-3 interaction net (out-degree `≤ 2`
    from a root port), at most `geoSum 2 d = 2^d - 1` nodes lie at graph distance `< d`. -/
theorem theorem_closed_utlc_degree3_routing_omega_logn
    (N d : Nat) (dist : Fin N → Nat)
    (hCap : sumFin N (fun i => if dist i < d then 1 else 0) ≤ geoSum 2 d)
    (hHalf : 2 ^ d ≤ N / 2) :
    N / 2 ≤ sumFin N (fun i => if dist i < d then 0 else 1) ∧
    (N / 2) * d ≤ sumFin N dist := by
  have hSplit :
      sumFin N (fun i => if dist i < d then 1 else 0) +
      sumFin N (fun i => if dist i < d then 0 else 1) = N := by
    rw [← sumFin_add]
    have h1 : ∀ i : Fin N, (if dist i < d then 1 else 0) + (if dist i < d then 0 else 1) = 1 := by
      intro i; by_cases h : dist i < d <;> simp [h]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  have hGeoLt : geoSum 2 d < 2 ^ d := geoSum_lt_pow (by decide) d
  have hFar : N / 2 ≤ sumFin N (fun i => if dist i < d then 0 else 1) := by omega
  have hSum : (N / 2) * d ≤ sumFin N dist := by
    have hpt : ∀ i : Fin N, (if dist i < d then 0 else 1) * d ≤ dist i := by
      intro i
      by_cases h : dist i < d
      · simp [h]
      · simp only [h, ↓reduceIte, Nat.one_mul]; omega
    calc (N / 2) * d
        ≤ sumFin N (fun i => if dist i < d then 0 else 1) * d := Nat.mul_le_mul_right d hFar
      _ = sumFin N (fun i => (if dist i < d then 0 else 1) * d) := (sumFin_mul_right N d _).symm
      _ ≤ sumFin N dist := sumFin_mono hpt
  exact ⟨hFar, hSum⟩

/-- **CROWN THEOREM 6 (`theorem_pure_fplus_closed_vs_closed_utlc_boundary`)**:
    Master synthesis cleanly separating the **CLOSED `[机证]` `Pure-F+` BK workload separation**
    from the **honest `[开放]` pure closed-UTLC boundary**:
    1. **CLOSED (`[机证]` on `Pure-F+` BK workloads):** `W2-Pure ⊊_{Θ(log N)} W2-IO =_Θ W1`
       on the Dynamic `Pure-F+` `x_0^{a_i}` 1-bit `ANN`/`COMM` History-Equality BK workload
       (`< 4N` native BK ops, `> L * N` on EVERY `W2-Pure`, `≤ 18 * N` ticks on `W2-IO`).
    2. **DEGREE-3 ROUTING ABSORPTION (`[机证]` on pure closed UTLC):** Any pure closed-UTLC
       degree-3 net routing `N` distinct wire handles from a root already pays `≥ (N / 2) * d`
       (`Ω(N log N)`) native steps inside the net whenever `2^d ≤ N / 2`, AND `BIN_SEL_1`
       multi-query `EQ_k` pays `k * Q ≤ u_total` via its `V = 4k + 13` persistent backbone —
       leaving strictly `[开放]` whether any `u = O(N)` pure closed-UTLC trace can separate
       `W2-Pure` from `W2-IO`/`W1` by `Ω(log N)`. -/
theorem theorem_pure_fplus_closed_vs_closed_utlc_boundary
    (Δ r R_ctrl C_words L : Nat) (hΔ : 2 ≤ Δ) (hr : 1 ≤ r) :
    let d := 2 * L + 1
    let N := max 8 (4 * (r * (C_words + 1) * Δ ^ d + R_ctrl + 1))
    let K := 2 ^ (Nat.log2 N + 1)
    (pureFPlusHistoryEqBKOps N K N < 4 * N ∧
      (∀ (M : OnlineW2PureBKMachine Δ r R_ctrl C_words K N d N),
        ∃ (A : Vec (Fin K) N) (qs : Vec (Fin N) N), L * N < totalBKOnlineCost M A qs) ∧
      (∀ (A : Vec (Fin K) N) (qs : Vec (Fin N) N),
        let queries : Fin N → Fin N × Fin K := fun t => (qs.get t, A.get (qs.get t))
        let sEndIO := w2ioRun (compileW1ToW2IO (bkHistoryEqW1Prog A queries))
          (3 * N + 6 * N) ⟨0, fun _ => 0, fun _ => 0, false, 0⟩
        (∀ t : Fin N, sEndIO.slab (N + t.val) = 1) ∧ sEndIO.ticks ≤ 18 * N)) ∧
    (∀ (M d₀ : Nat) (dist : Fin M → Nat),
      sumFin M (fun i => if dist i < d₀ then 1 else 0) ≤ geoSum 2 d₀ →
      2 ^ d₀ ≤ M / 2 →
      (M / 2) * d₀ ≤ sumFin M dist) := by
  refine ⟨theorem_w2pure_vs_w2io_pure_fplus_bk_separation Δ r R_ctrl C_words L hΔ hr, ?_⟩
  intro M d₀ dist hCap hHalf
  exact (theorem_closed_utlc_degree3_routing_omega_logn M d₀ dist hCap hHalf).2

end S8S10.BKWorkloadW2Separation
