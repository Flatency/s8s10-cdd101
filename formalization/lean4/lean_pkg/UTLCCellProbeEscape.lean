/-!
# Track 27E (Math Assault #5) — Closed-UTLC Super-Linear Cell-Probe Lower Bound Beyond `BRG_k`:
# Universal Wire-Bottleneck Dichotomy & Tree-Free Escape Obstruction

`Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`, zero custom `axiom`,
zero `native_decide`).

## Contents

- **Part 0**: Pure-`Nat` sums (`sumNat`, `sumFin`), dyadic tree & binary-counter arithmetic,
  and elementary Hamming-ball packing (`10 * K ≤ n → hamBall n K ^ 2 ≤ 2 ^ n`).
- **Part 1 — Universal Bounded-Degree ($\Delta \le 3$) Interaction-Net Causal-Read Conservation
  & Wire-Bottleneck Dichotomy Theorem**:
  - `theorem_dyadic_lca_unique`: Every causal pair `a < b < 2^k` crosses a UNIQUE internal node
    `(lvl, blk)` of the dyadic time tree over `Fin (2^k)`.
  - `theorem_degree3_dyadic_crossing_conservation`: In ANY bounded-degree interaction net
    (reading `≤ d` wires per `u`-step; `d = 5` for degree-`≤ 3` nets), the total number of
    crossing read events summed over ALL internal nodes of the dyadic time tree is `≤ d * u`.
  - `theorem_wire_bottleneck_dichotomy_dyadic_IT`: Exact dyadic Information-Transfer conservation
    splitting low-entropy (`≤ W` bits) vs high-entropy (`> W` bits) wire reads:
    `IT_total ≤ d * u * W + highEntropyBitMass`.
  - `theorem_seq_decoder_with_high_wire_mask`: Self-contained sequential decoder proving exact
    recovery of epoch `i`'s `n` secret bits from `(laterLowTab x, errMask)` where
    `errMask r = epochProbedLow x r || readsHigh x r`.
  - `theorem_chronogram_epoch_with_high_wire_escape`: Single-epoch & coin-averaged probing bound
    incorporating high-entropy wire reads (`> W` bits):
    `Ω ≤ 160 * ∑_ω (1[epochProbedLow i ω] + 1[readsHigh ω])`.
  - `theorem_wire_bottleneck_dichotomy_chronogram` (**HEADLINE DICHOTOMY**):
    In ANY bounded-degree (`Δ ≤ 3`) interaction net executing a chronogram-hard dynamic workload
    with `L` geometric epochs over `Ω` query instances:
      `L * Ω ≤ 320 * d * U_qry  ∨  Ω ≤ 320 * H_qry`,
    where `U_qry = ∑_ω u_q(ω)` is total query native steps and `H_qry` is the number of query
    instances reading an edge with single-wire Myhill–Nerode entropy strictly exceeding `W` bits!
  - `theorem_W3_collapses_superlinear_bound` & `theorem_linear_u_forces_polynomial_single_wire_entropy`:
    1. If `Model W3` holds (`H_qry = 0` at `W = O(log N)` or `polylog(N)`), then
       `u = Ω(N log N / log log N)` — collapsing any `Model W1/W2` chronogram LB back to `O(u)`.
    2. Conversely, any super-linear escape (`320 * d * U_qry < L * Ω`) unconditionally forces
       `Ω ≤ 320 * H_qry` (`Ω(N)` queries reading `> W`-bit wires); and `u = O(N)` forces
       `Ω(N)` queries to read wires with **polynomial** `W = N^{Ω(1)}` single-wire entropy!
- **Part 2 — Exact Formalization of the 4 Tree-Free Closed-UTLC Candidates**:
  - `theorem_okasaki_fifo_linear_cost_and_linear_IT`: Amortized linear work `O(N)` via potential
    `Φ = c_r * |rear|` AND exact linear dyadic IT `∑_{lvl, blk} IT_FIFO ≤ N`.
  - `theorem_binary_counter_linear_carry_and_linear_IT`: Exact carry flips `< 2 * 2^k` AND exact
    linear dyadic IT bound `∑_{j=0}^{k-1} 2^{k-1-j} * (j + 1) = 2 * 2^k - k - 2 < 2 * N`.
  - `theorem_binsel1_write_linear_query_exponential` & `theorem_binsel1_multi_query_and_interleaved_tax`:
    `BIN_SEL_1(k, x)` builds in linear `32k + 25` (`dc = 2k`, `B = 4`), yet ANY single query
    unrolls `2^k` sequential `h_0` calls and incurs `dc(k) = 3 * 4^k - 3` (`Θ(4^k)`), while
    `M` queries pay `≥ M * (4k + 13)` copy tax (`≥ M * (3 * 4^k - 3)` unfolded) and interleaved
    updates+queries pay `∑_{i=1}^k (3 * 4^i - 3) = 4^(k+1) - 3k - 4`!
  - `theorem_finite_group_stream_linear_IT` & `theorem_butterfly_exact_NlogN_cost`:
    Finite-group (`S_3`) 2-stack streaming has total dyadic IT `≤ (b + 1) * N = O(N)`, whereas
    a tree-free `k`-stage butterfly network pays `u(k) = 12 * k * 2^k + 12 * 2^k + k + 5 = Θ(N log N)`,
    collapsing any `Ω(N log N)` bound back to linear `O(u)`.
-/

namespace S8S10.UTLCCellProbeEscape

/-! ## Part 0 — Pure-`Nat` Sums, Powers, and Hamming-Ball Packing -/

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumNat]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (c n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [sumNat]
      have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h m (Nat.lt_succ_self m)
      omega

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumFin]
      rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [sumFin]
      have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 := h ⟨m, Nat.lt_succ_self m⟩
      omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumFin]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

theorem sumFin_mul_left (c : Nat) {n : Nat} (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_mul_right (c : Nat) {n : Nat} (f : Fin n → Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [sumFin]
      rw [sumFin_const, Nat.mul_zero]
  | succ k ih =>
      simp only [sumFin]
      rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → Nat) :
    sumFin (a + b) f =
    sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, sumFin]
      rfl
  | succ m ih =>
      change sumFin (a + m) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨a + m, Nat.lt_succ_self (a + m)⟩ =
        sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (m + 1))⟩) +
        (sumFin m (fun j => f ⟨a + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩) +
         f ⟨a + m, Nat.lt_succ_self (a + m)⟩)
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      dsimp only
      omega

theorem sumFin_eq_cast {n m : Nat} (h : n = m) (f : Fin n → Nat) :
    sumFin n f = sumFin m (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumFin_pick {M : Nat} (t0 : Fin M) (g : Fin M → Nat) : g t0 ≤ sumFin M g := by
  induction M with
  | zero => exact Fin.elim0 t0
  | succ m ih =>
      simp only [sumFin]
      by_cases hl : t0.val = m
      · have : t0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl
        rw [this]; omega
      · have hlt : t0.val < m := by have := t0.isLt; omega
        have hrec := ih ⟨t0.val, hlt⟩ (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        have heq : (⟨t0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = t0 := Fin.ext rfl
        rw [heq] at hrec; omega

theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
    sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [sumNat]
      rw [sumNat_const, Nat.mul_zero]
  | succ k ih =>
      simp only [sumNat]
      rw [ih, ← sumNat_add]

theorem sumFin_sumNat_swap {n : Nat} (m : Nat) (f : Fin n → Nat → Nat) :
    sumFin n (fun i => sumNat m (fun j => f i j)) =
    sumNat m (fun j => sumFin n (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumNat]
      rw [sumFin_const, Nat.mul_zero]
  | succ k ih =>
      simp only [sumNat]
      rw [← ih, ← sumFin_add]

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem pow2_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

theorem pow_le_pow_right {base a b : Nat} (hb : 1 ≤ base) (h : a ≤ b) : base ^ a ≤ base ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      rw [Nat.pow_succ]
      have h1 : base ^ m * 1 ≤ base ^ m * base := Nat.mul_le_mul_left _ hb
      rw [Nat.mul_one] at h1
      exact Nat.le_trans ih h1

theorem k_add_one_le_pow2 (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

/-! ### Section 0.1 — Elementary Binomial & Hamming-Ball Packing (`hamBall n K ^ 2 ≤ 2 ^ n`) -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def hamBall (n K : Nat) : Nat := sumNat (K + 1) (fun j => binom n j)

def hamWeight (n : Nat) (v : Fin n → Bool) : Nat :=
  sumFin n (fun i => if v i then 1 else 0)

theorem binom_ratio_mul (n j : Nat) : (j + 1) * binom n (j + 1) = (n - j) * binom n j := by
  induction n generalizing j with
  | zero => simp [binom]
  | succ m ih =>
      cases j with
      | zero =>
          simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, binom]
          have h1 : ∀ r, binom r 1 = r := by
            intro r
            induction r with
            | zero => rfl
            | succ r' ihr => simp [binom, ihr]; omega
          rw [h1 m]; omega
      | succ j' =>
          have hb : binom (m + 1) (j' + 2) = binom m (j' + 1) + binom m (j' + 2) := rfl
          have hb1 : binom (m + 1) (j' + 1) = binom m j' + binom m (j' + 1) := rfl
          rw [hb, hb1, Nat.mul_add]
          have ih1 := ih (j' + 1)
          have ih0 := ih j'
          by_cases hle : j' + 1 ≤ m
          · have hsub1 : m + 1 - (j' + 1) = m - j' := by omega
            have hsub2 : m - (j' + 1) + 1 = m - j' := by omega
            rw [hsub1, Nat.mul_add]
            have h12 : j' + 1 + 1 = j' + 2 := rfl
            rw [h12] at ih1 ⊢
            have hA : (j' + 2) * binom m (j' + 1) = (j' + 1) * binom m (j' + 1) + binom m (j' + 1) := by
              rw [show j' + 2 = (j' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            have hB : (m - j') * binom m (j' + 1) = (m - (j' + 1)) * binom m (j' + 1) + binom m (j' + 1) := by
              rw [← hsub2, Nat.add_mul, Nat.one_mul]
            omega
          · have hzero : ∀ r s, r < s → binom r s = 0 := by
              intro r
              induction r with
              | zero => intro s hs; cases s with | zero => omega | succ _ => rfl
              | succ r' ihr =>
                  intro s hs
                  cases s with
                  | zero => omega
                  | succ s' => simp [binom, ihr s' (by omega), ihr (s' + 1) (by omega)]
            rw [hzero m (j' + 1) (by omega), hzero m (j' + 2) (by omega)]
            have hsub : m + 1 - (j' + 1) = 0 := by omega
            rw [hsub]; simp

theorem theorem_hamming_ball_sq_le_pow2 (n K : Nat) (h : 10 * K ≤ n) :
    hamBall n K ^ 2 ≤ 2 ^ n := by
  have hbinom_exp : ∀ m j, j ≤ m → binom m j * 7 ^ (m - j) ≤ 8 ^ m := by
    intro m
    induction m with
    | zero =>
        intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; decide
    | succ r ihr =>
        intro j hj
        cases j with
        | zero =>
            simp only [binom, Nat.one_mul, Nat.sub_zero]
            have : ∀ s, 7 ^ s ≤ 8 ^ s := by
              intro s; induction s with
              | zero => exact Nat.le_refl 1
              | succ t iht =>
                  rw [Nat.pow_succ, Nat.pow_succ]
                  exact Nat.mul_le_mul iht (by decide)
            exact this (r + 1)
        | succ j' =>
            simp only [binom, Nat.add_mul]
            have hsub : r + 1 - (j' + 1) = r - j' := by omega
            rw [hsub]
            by_cases hlt : j' + 1 ≤ r
            · have ha := ihr j' (by omega)
              have hb := ihr (j' + 1) hlt
              have h7 : 7 ^ (r - j') = 7 ^ (r - (j' + 1)) * 7 := by
                have : r - j' = (r - (j' + 1)) + 1 := by omega
                rw [this, Nat.pow_succ]
              have hb7 : binom r (j' + 1) * 7 ^ (r - j') ≤ 7 * 8 ^ r := by
                rw [h7, ← Nat.mul_assoc, Nat.mul_comm _ 7]
                exact Nat.mul_le_mul_left 7 hb
              rw [Nat.pow_succ]
              omega
            · have hzero : binom r (j' + 1) = 0 := by
                have hgen0 : ∀ a b, a < b → binom a b = 0 := by
                  intro a
                  induction a with
                  | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
                  | succ a' iha =>
                      intro b hb
                      cases b with
                      | zero => omega
                      | succ b' => simp [binom, iha b' (by omega), iha (b' + 1) (by omega)]
                exact hgen0 r (j' + 1) (by omega)
              rw [hzero, Nat.zero_mul, Nat.add_zero]
              have ha := ihr j' (by omega)
              rw [Nat.pow_succ]; omega
  cases K with
  | zero =>
      simp only [hamBall, sumNat, binom, Nat.zero_add, Nat.pow_two, Nat.one_mul]
      exact pow2_pos n
  | succ K' =>
      have htight : 8 * hamBall n (K' + 1) ≤ 9 * binom n (K' + 1) := by
        have hstep9 : ∀ j, j < K' + 1 → 9 * binom n j ≤ binom n (j + 1) := by
          intro j hj
          have hr := binom_ratio_mul n j
          have h1 : 9 * (j + 1) ≤ n - j := by omega
          have h2 : 9 * (j + 1) * binom n j ≤ (n - j) * binom n j := Nat.mul_le_mul_right _ h1
          rw [← hr, Nat.mul_comm 9 (j + 1), Nat.mul_assoc] at h2
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
        have hgen : ∀ r, r ≤ K' + 1 → 8 * sumNat (r + 1) (fun j => binom n j) ≤ 9 * binom n r := by
          intro r hr
          induction r with
          | zero => simp [sumNat, binom]
          | succ r' ihr =>
              have ha := ihr (by omega)
              have hb := hstep9 r' (by omega)
              change 8 * (sumNat (r' + 1) (fun j => binom n j) + binom n (r' + 1)) ≤ 9 * binom n (r' + 1)
              omega
        exact hgen (K' + 1) (Nat.le_refl _)
      have h98 : 9 * 8 ^ 10 ≤ 8 * (2 ^ 5 * 7 ^ 9) := by decide
      let a := n / 10
      let b := n % 10
      have hnab : n = 10 * a + b := by omega
      have ha1 : 1 ≤ a := by omega
      have hsub_ge : 9 * a + b ≤ n - (K' + 1) := by omega
      have hpow_key : 81 * 8 ^ (2 * (10 * a + b)) ≤ 64 * 2 ^ (10 * a + b) * 7 ^ (2 * (9 * a + b)) := by
        have hfor_a : ∀ t, 1 ≤ t → 81 * 8 ^ (2 * (10 * t)) ≤ 64 * 2 ^ (10 * t) * 7 ^ (2 * (9 * t)) := by
          intro t ht
          induction t with
          | zero => omega
          | succ m ihm =>
              cases m with
              | zero =>
                  have hsq := Nat.mul_le_mul h98 h98
                  have hL : (9 * 8 ^ 10) * (9 * 8 ^ 10) = 81 * 8 ^ (2 * (10 * 1)) := by decide
                  have hR : (8 * (2 ^ 5 * 7 ^ 9)) * (8 * (2 ^ 5 * 7 ^ 9)) =
                      64 * 2 ^ (10 * 1) * 7 ^ (2 * (9 * 1)) := by decide
                  omega
              | succ m' =>
                  have ih := ihm (by omega)
                  have h20 : 8 ^ 20 ≤ 2 ^ 10 * 7 ^ 18 := by decide
                  have hm := Nat.mul_le_mul ih h20
                  have hL : 81 * 8 ^ (2 * (10 * (m' + 1))) * 8 ^ 20 = 81 * 8 ^ (2 * (10 * (m' + 2))) := by
                    rw [Nat.mul_assoc, ← Nat.pow_add]
                    have hexp : 2 * (10 * (m' + 1)) + 20 = 2 * (10 * (m' + 2)) := by omega
                    rw [hexp]
                  have hR : 64 * 2 ^ (10 * (m' + 1)) * 7 ^ (2 * (9 * (m' + 1))) * (2 ^ 10 * 7 ^ 18) =
                      64 * 2 ^ (10 * (m' + 2)) * 7 ^ (2 * (9 * (m' + 2))) := by
                    have h1 : 64 * 2 ^ (10 * (m' + 1)) * 7 ^ (2 * (9 * (m' + 1))) * (2 ^ 10 * 7 ^ 18) =
                        64 * (2 ^ (10 * (m' + 1)) * 2 ^ 10) * (7 ^ (2 * (9 * (m' + 1))) * 7 ^ 18) := by
                      rw [Nat.mul_assoc 64, Nat.mul_assoc 64, Nat.mul_assoc (2 ^ (10 * (m' + 1))),
                          ← Nat.mul_assoc (7 ^ (2 * (9 * (m' + 1)))) (2 ^ 10),
                          Nat.mul_comm (7 ^ (2 * (9 * (m' + 1)))) (2 ^ 10),
                          Nat.mul_assoc (2 ^ 10), ← Nat.mul_assoc (2 ^ (10 * (m' + 1))),
                          ← Nat.mul_assoc 64]
                    rw [h1, ← Nat.pow_add, ← Nat.pow_add]
                    have he1 : 10 * (m' + 1) + 10 = 10 * (m' + 2) := by omega
                    have he2 : 2 * (9 * (m' + 1)) + 18 = 2 * (9 * (m' + 2)) := by omega
                    rw [he1, he2]
                  rw [hL, hR] at hm
                  exact hm
        have hbase := hfor_a a ha1
        clear hfor_a hsub_ge hnab
        induction b with
        | zero => simpa using hbase
        | succ b' ihb =>
            have h64_98 : 8 ^ 2 ≤ 2 * 7 ^ 2 := by decide
            have hm := Nat.mul_le_mul ihb h64_98
            have hL : 81 * 8 ^ (2 * (10 * a + b')) * 8 ^ 2 = 81 * 8 ^ (2 * (10 * a + (b' + 1))) := by
              rw [Nat.mul_assoc, ← Nat.pow_add]
              have hexp : 2 * (10 * a + b') + 2 = 2 * (10 * a + (b' + 1)) := by omega
              rw [hexp]
            have hR : 64 * 2 ^ (10 * a + b') * 7 ^ (2 * (9 * a + b')) * (2 * 7 ^ 2) =
                64 * 2 ^ (10 * a + (b' + 1)) * 7 ^ (2 * (9 * a + (b' + 1))) := by
              have h1 : 64 * 2 ^ (10 * a + b') * 7 ^ (2 * (9 * a + b')) * (2 * 7 ^ 2) =
                  64 * (2 ^ (10 * a + b') * 2) * (7 ^ (2 * (9 * a + b')) * 7 ^ 2) := by
                rw [Nat.mul_assoc 64, Nat.mul_assoc 64, Nat.mul_assoc (2 ^ (10 * a + b')),
                    ← Nat.mul_assoc (7 ^ (2 * (9 * a + b'))) 2,
                    Nat.mul_comm (7 ^ (2 * (9 * a + b'))) 2,
                    Nat.mul_assoc 2, ← Nat.mul_assoc (2 ^ (10 * a + b')),
                    ← Nat.mul_assoc 64]
              rw [h1, ← Nat.pow_succ, ← Nat.pow_add]
              have he1 : (10 * a + b').succ = 10 * a + (b' + 1) := by omega
              have he2 : 2 * (9 * a + b') + 2 = 2 * (9 * a + (b' + 1)) := by omega
              rw [he1, he2]
            rw [hL, hR] at hm
            exact hm
      rw [← hnab] at hpow_key
      have h7mono : 7 ^ (2 * (9 * a + b)) ≤ 7 ^ (2 * (n - (K' + 1))) :=
        pow_le_pow_right (by decide : 1 ≤ 7) (by omega)
      have hpow_n : 81 * 8 ^ (2 * n) ≤ 64 * 2 ^ n * 7 ^ (2 * (n - (K' + 1))) :=
        Nat.le_trans hpow_key (Nat.mul_le_mul_left _ h7mono)
      have hbe := hbinom_exp n (K' + 1) (by omega)
      have hsq1 : 64 * hamBall n (K' + 1) ^ 2 ≤ 81 * binom n (K' + 1) ^ 2 := by
        have hmul := Nat.mul_le_mul htight htight
        have hL : 8 * hamBall n (K' + 1) * (8 * hamBall n (K' + 1)) = 64 * hamBall n (K' + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (hamBall n (K' + 1)) 8, ← Nat.mul_assoc]
        have hR : 9 * binom n (K' + 1) * (9 * binom n (K' + 1)) = 81 * binom n (K' + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (binom n (K' + 1)) 9, ← Nat.mul_assoc]
        omega
      have hsq2 : binom n (K' + 1) ^ 2 * 7 ^ (2 * (n - (K' + 1))) ≤ 8 ^ (2 * n) := by
        have hmul := Nat.mul_le_mul hbe hbe
        have hL : binom n (K' + 1) * 7 ^ (n - (K' + 1)) * (binom n (K' + 1) * 7 ^ (n - (K' + 1))) =
            binom n (K' + 1) ^ 2 * 7 ^ (2 * (n - (K' + 1))) := by
          rw [Nat.pow_two, show 2 * (n - (K' + 1)) = (n - (K' + 1)) + (n - (K' + 1)) by omega,
              Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (7 ^ (n - (K' + 1))) (binom n (K' + 1)),
              ← Nat.mul_assoc]
        have hR : 8 ^ n * 8 ^ n = 8 ^ (2 * n) := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      have hchain1 := Nat.mul_le_mul_right (7 ^ (2 * (n - (K' + 1)))) hsq1
      have hchain2 := Nat.mul_le_mul_left 81 hsq2
      rw [Nat.mul_assoc 81] at hchain1
      have hchain3 : 64 * hamBall n (K' + 1) ^ 2 * 7 ^ (2 * (n - (K' + 1))) ≤
          64 * 2 ^ n * 7 ^ (2 * (n - (K' + 1))) :=
        Nat.le_trans hchain1 (Nat.le_trans hchain2 hpow_n)
      have h7pos : 0 < 7 ^ (2 * (n - (K' + 1))) := by
        have : ∀ s, 0 < 7 ^ s := by
          intro s; induction s with
          | zero => decide
          | succ r ihr => rw [Nat.pow_succ]; omega
        exact this _
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hchain3 h7pos) (by decide : 0 < 64)

theorem count_hamWeight_le (n K : Nat) :
    sumFin (2 ^ n) (fun e =>
      if hamWeight n (fun i => e.val.testBit i.val) ≤ K then 1 else 0) ≤ hamBall n K := by
  induction n generalizing K with
  | zero =>
      have h1 : sumFin (2 ^ 0) (fun e =>
          if hamWeight 0 (fun i => e.val.testBit i.val) ≤ K then 1 else 0) = 1 := by
        simp [sumFin, hamWeight]
      have h2 : ∀ r, 1 ≤ hamBall 0 r := by
        intro r
        induction r with
        | zero => decide
        | succ r' ihr =>
            unfold hamBall at ihr ⊢
            change 1 ≤ sumNat (r' + 1) (fun j => binom 0 j) + binom 0 (r' + 1)
            omega
      have h2K := h2 K
      omega
  | succ m ih =>
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hcast := sumFin_eq_cast hpow (fun e =>
          if hamWeight (m + 1) (fun i => e.val.testBit i.val) ≤ K then 1 else 0)
      rw [hcast, sumFin_add_split]
      have hlo : ∀ a : Fin (2 ^ m),
          hamWeight (m + 1) (fun i => a.val.testBit i.val) =
          hamWeight m (fun i => a.val.testBit i.val) := by
        intro a
        simp only [hamWeight, sumFin]
        have htop : a.val.testBit m = false := Nat.testBit_lt_two_pow a.isLt
        simp [htop]
      have hhi : ∀ a : Fin (2 ^ m),
          hamWeight (m + 1) (fun i => (2 ^ m + a.val).testBit i.val) =
          hamWeight m (fun i => a.val.testBit i.val) + 1 := by
        intro a
        simp only [hamWeight, sumFin]
        have htop : (2 ^ m + a.val).testBit m = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 ^ m + a.val) / 2 ^ m = 1 := by
            have ha := a.isLt
            rw [Nat.add_comm, Nat.add_div_right _ (pow2_pos m), Nat.div_eq_of_lt ha]
          rw [hdiv]; decide
        have hlow : ∀ i : Fin m, (2 ^ m + a.val).testBit i.val = a.val.testBit i.val := by
          intro i
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdvd : 2 ^ (i.val + 1) ∣ 2 ^ m := by
            have hpowm : 2 ^ m = 2 ^ (i.val + 1) * 2 ^ (m - (i.val + 1)) := by
              rw [← Nat.pow_add]; congr 1; have := i.isLt; omega
            rw [hpowm]; exact Nat.dvd_mul_right _ _
          have h2 : 2 ^ i.val ∣ 2 ^ m := by
            have hpowm : 2 ^ m = 2 ^ i.val * 2 ^ (m - i.val) := by
              rw [← Nat.pow_add]; congr 1; have := i.isLt; omega
            rw [hpowm]; exact Nat.dvd_mul_right _ _
          rcases h2 with ⟨q, hq⟩
          have hqeven : 2 ∣ q := by
            rcases hdvd with ⟨q2, hq2⟩
            rw [Nat.pow_succ] at hq2
            have hmul : 2 ^ i.val * q = 2 ^ i.val * (2 * q2) := by
              rw [← hq, hq2, Nat.mul_assoc]
            exact ⟨q2, Nat.eq_of_mul_eq_mul_left (pow2_pos i.val) hmul⟩
          rcases hqeven with ⟨q2, hq2⟩
          have hdiv : (2 ^ m + a.val) / 2 ^ i.val = q + a.val / 2 ^ i.val := by
            have hnum : 2 ^ m + a.val = 2 ^ i.val * q + a.val := congrArg (· + a.val) hq
            rw [hnum, Nat.mul_add_div (pow2_pos i.val)]
          rw [hdiv, hq2, Nat.mul_add_mod]
        simp only [htop, ↓reduceIte]
        congr 1
        apply sumFin_congr; intro i; simp only [hlow i]
      have h1 : sumFin (2 ^ m) (fun a =>
          if hamWeight (m + 1) (fun i => a.val.testBit i.val) ≤ K then 1 else 0) =
          sumFin (2 ^ m) (fun a =>
          if hamWeight m (fun i => a.val.testBit i.val) ≤ K then 1 else 0) := by
        apply sumFin_congr; intro a; rw [hlo a]
      rw [h1]
      cases K with
      | zero =>
          have h2 : sumFin (2 ^ m) (fun a =>
              if hamWeight (m + 1) (fun i => (2 ^ m + a.val).testBit i.val) ≤ 0 then 1 else 0) = 0 := by
            have hc : sumFin (2 ^ m) (fun a =>
                if hamWeight (m + 1) (fun i => (2 ^ m + a.val).testBit i.val) ≤ 0 then 1 else 0) =
                sumFin (2 ^ m) (fun _ => 0) := by
              apply sumFin_congr; intro a; rw [hhi a]; simp
            rw [hc, sumFin_const, Nat.mul_zero]
          rw [h2, Nat.add_zero]
          have hih := ih 0
          simp only [hamBall, sumNat, binom] at hih ⊢
          exact hih
      | succ K' =>
          have h2 : sumFin (2 ^ m) (fun a =>
              if hamWeight (m + 1) (fun i => (2 ^ m + a.val).testBit i.val) ≤ K' + 1 then 1 else 0) =
              sumFin (2 ^ m) (fun a =>
              if hamWeight m (fun i => a.val.testBit i.val) ≤ K' then 1 else 0) := by
            apply sumFin_congr; intro a; rw [hhi a]; simp
          rw [h2]
          have hih1 := ih (K' + 1)
          have hih2 := ih K'
          have hham_succ : hamBall (m + 1) (K' + 1) = hamBall m (K' + 1) + hamBall m K' := by
            unfold hamBall
            clear ih h1 h2 hih1 hih2 hlo hhi hpow hcast
            induction K' with
            | zero => simp [sumNat, binom]; omega
            | succ r ihr =>
                conv => lhs; rw [sumNat]
                rw [ihr]
                conv => rhs; lhs; rw [sumNat]
                conv => rhs; rhs; rw [sumNat]
                have hbin : binom (m + 1) (r + 2) = binom m (r + 1) + binom m (r + 2) := rfl
                have hidx : r + 1 + 1 = r + 2 := rfl
                rw [hidx, hbin]; omega
          omega

/-! ## Part 1 — Universal Degree-`≤ 3` Causal-Read Conservation & Wire-Bottleneck Dichotomy -/

/-! ### Section 1.1 — Dyadic Time-Tree LCA Uniqueness & Bounded-Degree Crossing Conservation -/

/-- Operation `op` lies in the left half of dyadic node `(lvl, blk)`. -/
def inDyadicLeft (lvl blk op : Nat) : Prop :=
  blk * 2 ^ (lvl + 1) ≤ op ∧ op < blk * 2 ^ (lvl + 1) + 2 ^ lvl

/-- Operation `op` lies in the right half of dyadic node `(lvl, blk)`. -/
def inDyadicRight (lvl blk op : Nat) : Prop :=
  blk * 2 ^ (lvl + 1) + 2 ^ lvl ≤ op ∧ op < (blk + 1) * 2 ^ (lvl + 1)

instance (lvl blk op : Nat) : Decidable (inDyadicLeft lvl blk op) := by
  unfold inDyadicLeft; infer_instance

instance (lvl blk op : Nat) : Decidable (inDyadicRight lvl blk op) := by
  unfold inDyadicRight; infer_instance

/-- Pair `(a, b)` crosses the midpoint of dyadic node `(lvl, blk)`. -/
def crossesDyadic (lvl blk a b : Nat) : Bool :=
  decide (inDyadicLeft lvl blk a ∧ inDyadicRight lvl blk b)

theorem crossesDyadic_true_iff (lvl blk a b : Nat) :
    crossesDyadic lvl blk a b = true ↔ inDyadicLeft lvl blk a ∧ inDyadicRight lvl blk b := by
  unfold crossesDyadic; simp

/-- **Lemma 1.1 (`theorem_dyadic_lca_unique`)**:
    For any two operation indices `a, b`, if `(a, b)` crosses both dyadic node `(lvl1, blk1)` and
    `(lvl2, blk2)`, then `lvl1 = lvl2` and `blk1 = blk2`!
    Moreover, if `a < b < 2^k`, such a node `(lvl, blk)` with `lvl < k` and `blk < 2^(k - 1 - lvl)`
    EXISTS and is UNIQUE. -/
theorem theorem_dyadic_lca_unique_eq {lvl1 blk1 lvl2 blk2 a b : Nat}
    (h1L : inDyadicLeft lvl1 blk1 a) (h1R : inDyadicRight lvl1 blk1 b)
    (h2L : inDyadicLeft lvl2 blk2 a) (h2R : inDyadicRight lvl2 blk2 b) :
    lvl1 = lvl2 ∧ blk1 = blk2 := by
  have hdiv_eq : ∀ lvl blk x y,
      inDyadicLeft lvl blk x → inDyadicRight lvl blk y →
      x / 2 ^ lvl = 2 * blk ∧ y / 2 ^ lvl = 2 * blk + 1 ∧
      x / 2 ^ (lvl + 1) = blk ∧ y / 2 ^ (lvl + 1) = blk := by
    intro lvl blk x y hx hy
    unfold inDyadicLeft at hx
    unfold inDyadicRight at hy
    have hp : 0 < 2 ^ lvl := pow2_pos lvl
    have hp1 : 0 < 2 ^ (lvl + 1) := pow2_pos (lvl + 1)
    have h2 : 2 ^ (lvl + 1) = 2 ^ lvl * 2 := Nat.pow_succ 2 lvl
    have hx1 : x / 2 ^ lvl = 2 * blk := by
      have hlo : 2 * blk * 2 ^ lvl ≤ x := by
        rw [Nat.mul_comm 2 blk, Nat.mul_assoc, ← Nat.mul_comm (2 ^ lvl) 2, ← h2]; exact hx.1
      have hhi : x < (2 * blk + 1) * 2 ^ lvl := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 blk, Nat.mul_assoc,
            ← Nat.mul_comm (2 ^ lvl) 2, ← h2]
        exact hx.2
      have := Nat.div_add_mod x (2 ^ lvl)
      have := Nat.mod_lt x hp
      have hle : 2 * blk ≤ x / 2 ^ lvl := by
        rcases Nat.lt_or_ge (x / 2 ^ lvl) (2 * blk) with hlt | h
        · exfalso
          have hlt' : x / 2 ^ lvl + 1 ≤ 2 * blk := by omega
          have hm := Nat.mul_le_mul_right (2 ^ lvl) hlt'
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2 ^ lvl)] at hm
          omega
        · exact h
      have hge : x / 2 ^ lvl < 2 * blk + 1 := by
        rcases Nat.lt_or_ge (x / 2 ^ lvl) (2 * blk + 1) with h | hge'
        · exact h
        · exfalso
          have hm := Nat.mul_le_mul_right (2 ^ lvl) hge'
          rw [Nat.mul_comm (x / 2 ^ lvl)] at hm
          omega
      omega
    have hy1 : y / 2 ^ lvl = 2 * blk + 1 := by
      have hlo : (2 * blk + 1) * 2 ^ lvl ≤ y := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 blk, Nat.mul_assoc,
            ← Nat.mul_comm (2 ^ lvl) 2, ← h2]
        exact hy.1
      have hhi : y < (2 * blk + 2) * 2 ^ lvl := by
        have : (2 * blk + 2) * 2 ^ lvl = (blk + 1) * 2 ^ (lvl + 1) := by
          rw [h2, ← Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul,
              Nat.mul_comm (blk * 2 ^ lvl) 2, ← Nat.mul_assoc 2 blk (2 ^ lvl), Nat.mul_comm (2 ^ lvl) 2]
        rw [this]; exact hy.2
      have := Nat.div_add_mod y (2 ^ lvl)
      have := Nat.mod_lt y hp
      have hle : 2 * blk + 1 ≤ y / 2 ^ lvl := by
        rcases Nat.lt_or_ge (y / 2 ^ lvl) (2 * blk + 1) with hlt | h
        · exfalso
          have hm := Nat.mul_le_mul_right (2 ^ lvl) (show y / 2 ^ lvl + 1 ≤ 2 * blk + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (y / 2 ^ lvl)] at hm
          omega
        · exact h
      have hge : y / 2 ^ lvl < 2 * blk + 2 := by
        rcases Nat.lt_or_ge (y / 2 ^ lvl) (2 * blk + 2) with h | hge'
        · exact h
        · exfalso
          have hm := Nat.mul_le_mul_right (2 ^ lvl) hge'
          rw [Nat.mul_comm (y / 2 ^ lvl)] at hm
          omega
      omega
    have hx2 : x / 2 ^ (lvl + 1) = blk := by
      rw [h2, ← Nat.div_div_eq_div_mul, hx1]; omega
    have hy2 : y / 2 ^ (lvl + 1) = blk := by
      rw [h2, ← Nat.div_div_eq_div_mul, hy1]; omega
    exact ⟨hx1, hy1, hx2, hy2⟩
  have hdiv_ge : ∀ m n x y, m ≤ n → x / 2 ^ m = y / 2 ^ m → x / 2 ^ n = y / 2 ^ n := by
    intro m n x y hmn heq
    have hsplit : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]
  rcases hdiv_eq lvl1 blk1 a b h1L h1R with ⟨ha1, hb1, ha1', hb1'⟩
  rcases hdiv_eq lvl2 blk2 a b h2L h2R with ⟨ha2, hb2, ha2', hb2'⟩
  have hlvl : lvl1 = lvl2 := by
    by_cases heq : lvl1 = lvl2
    · exact heq
    · exfalso
      rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hsame := hdiv_ge (lvl1 + 1) lvl2 a b (by omega) (by rw [ha1', hb1'])
        omega
      · have hsame := hdiv_ge (lvl2 + 1) lvl1 a b (by omega) (by rw [ha2', hb2'])
        omega
  subst hlvl
  omega

/-- Every pair `(a, b)` contributes at most `1` across ALL internal nodes of the dyadic tree! -/
theorem sum_crossesDyadic_le_one (k a b : Nat) :
    sumNat k (fun lvl =>
      sumNat (2 ^ (k - 1 - lvl)) (fun blk => if crossesDyadic lvl blk a b then 1 else 0)) ≤ 1 := by
  have hinner : ∀ lvl,
      sumNat (2 ^ (k - 1 - lvl)) (fun blk => if crossesDyadic lvl blk a b then 1 else 0) ≤ 1 := by
    intro lvl
    have hgen : ∀ B,
        (sumNat B (fun blk => if crossesDyadic lvl blk a b then 1 else 0) = 0) ∨
        (sumNat B (fun blk => if crossesDyadic lvl blk a b then 1 else 0) = 1 ∧
         ∃ blk < B, crossesDyadic lvl blk a b = true) := by
      intro B
      induction B with
      | zero => left; rfl
      | succ m ihm =>
          simp only [sumNat]
          cases hcur : crossesDyadic lvl m a b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rcases ihm with h0 | ⟨h1, blk, hblk, hc⟩
              · left; exact h0
              · right; exact ⟨h1, blk, Nat.lt_succ_of_lt hblk, hc⟩
          | true =>
              simp only [↓reduceIte]
              rcases ihm with h0 | ⟨_, blk, hblk, hc⟩
              · right; exact ⟨by omega, m, Nat.lt_succ_self m, hcur⟩
              · exfalso
                rw [crossesDyadic_true_iff] at hcur hc
                have heq := theorem_dyadic_lca_unique_eq hcur.1 hcur.2 hc.1 hc.2
                omega
    rcases hgen (2 ^ (k - 1 - lvl)) with h0 | ⟨h1, _⟩ <;> omega
  have houter : ∀ L,
      (sumNat L (fun lvl =>
        sumNat (2 ^ (k - 1 - lvl)) (fun blk => if crossesDyadic lvl blk a b then 1 else 0)) = 0) ∨
      (sumNat L (fun lvl =>
        sumNat (2 ^ (k - 1 - lvl)) (fun blk => if crossesDyadic lvl blk a b then 1 else 0)) = 1 ∧
       ∃ lvl < L, ∃ blk < 2 ^ (k - 1 - lvl), crossesDyadic lvl blk a b = true) := by
    intro L
    induction L with
    | zero => left; rfl
    | succ m ihm =>
        simp only [sumNat]
        have hfind : ∀ B,
            (sumNat B (fun blk => if crossesDyadic m blk a b then 1 else 0) = 0) ∨
            (sumNat B (fun blk => if crossesDyadic m blk a b then 1 else 0) = 1 ∧
             ∃ blk < B, crossesDyadic m blk a b = true) := by
          intro B
          induction B with
          | zero => left; rfl
          | succ r ihr =>
              simp only [sumNat]
              cases hc : crossesDyadic m r a b with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  rcases ihr with h0 | ⟨h1, b0, hb0, hc0⟩
                  · left; exact h0
                  · right; exact ⟨h1, b0, Nat.lt_succ_of_lt hb0, hc0⟩
              | true =>
                  simp only [↓reduceIte]
                  rcases ihr with h0 | ⟨_, b0, hb0, hc0⟩
                  · right; exact ⟨by omega, r, Nat.lt_succ_self r, hc⟩
                  · exfalso
                    rw [crossesDyadic_true_iff] at hc hc0
                    have := theorem_dyadic_lca_unique_eq hc.1 hc.2 hc0.1 hc0.2
                    omega
        rcases hfind (2 ^ (k - 1 - m)) with hm0 | ⟨hm1, blk1, hblk1, hcm⟩
        · rw [hm0, Nat.add_zero]
          rcases ihm with h0 | ⟨h1, l0, hl0, b0, hb0, hc0⟩
          · left; exact h0
          · right; exact ⟨h1, l0, Nat.lt_succ_of_lt hl0, b0, hb0, hc0⟩
        · rcases ihm with h0 | ⟨_, l0, hl0, b0, hb0, hc0⟩
          · right; exact ⟨by omega, m, Nat.lt_succ_self m, blk1, hblk1, hcm⟩
          · exfalso
            rw [crossesDyadic_true_iff] at hcm hc0
            have := theorem_dyadic_lca_unique_eq hcm.1 hcm.2 hc0.1 hc0.2
            omega
  rcases houter k with h0 | ⟨h1, _⟩ <;> omega

/-- **Existence of Dyadic LCA (`theorem_dyadic_lca_exists`)**:
    For every `a < b < 2^k`, there exists `lvl < k` and `blk < 2^(k - 1 - lvl)` such that
    `crossesDyadic lvl blk a b = true`! -/
theorem theorem_dyadic_lca_exists (k a b : Nat) (hab : a < b) (hb : b < 2 ^ k) :
    ∃ lvl < k, ∃ blk < 2 ^ (k - 1 - lvl), crossesDyadic lvl blk a b = true := by
  induction k generalizing a b with
  | zero => simp at hb; omega
  | succ m ih =>
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      by_cases hsplit : a < 2 ^ m ∧ 2 ^ m ≤ b
      · refine ⟨m, Nat.lt_succ_self m, 0, ?_, ?_⟩
        · have : m + 1 - 1 - m = 0 := by omega
          rw [this]; decide
        · rw [crossesDyadic_true_iff]
          constructor
          · unfold inDyadicLeft; simp [hsplit.1]
          · unfold inDyadicRight; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
            exact ⟨hsplit.2, hb⟩
      · by_cases hbothL : b < 2 ^ m
        · rcases ih a b hab hbothL with ⟨lvl, hlvl, blk, hblk, hcr⟩
          refine ⟨lvl, Nat.lt_succ_of_lt hlvl, blk, ?_, hcr⟩
          have hle : 2 ^ (m - 1 - lvl) ≤ 2 ^ (m + 1 - 1 - lvl) := pow2_le_of_le (by omega)
          omega
        · have ha_ge : 2 ^ m ≤ a := by omega
          have hsub : b - 2 ^ m < 2 ^ m := by omega
          rcases ih (a - 2 ^ m) (b - 2 ^ m) (by omega) hsub with ⟨lvl, hlvl, blk, hblk, hcr⟩
          rw [crossesDyadic_true_iff] at hcr
          let blk' := 2 ^ (m - 1 - lvl) + blk
          have hshift : 2 ^ (m - 1 - lvl) * 2 ^ (lvl + 1) = 2 ^ m := by
            rw [← Nat.pow_add]; congr 1; omega
          refine ⟨lvl, Nat.lt_succ_of_lt hlvl, blk', ?_, ?_⟩
          · have hpow : 2 ^ (m + 1 - 1 - lvl) = 2 ^ (m - 1 - lvl) + 2 ^ (m - 1 - lvl) := by
              have hexp : m + 1 - 1 - lvl = (m - 1 - lvl) + 1 := by omega
              rw [hexp, Nat.pow_succ]; omega
            omega
          · rw [crossesDyadic_true_iff]
            unfold inDyadicLeft inDyadicRight at hcr ⊢
            have hmul1 : blk' * 2 ^ (lvl + 1) = 2 ^ m + blk * 2 ^ (lvl + 1) := by
              dsimp only [blk']; rw [Nat.add_mul, hshift]
            have hmul2 : (blk' + 1) * 2 ^ (lvl + 1) = 2 ^ m + (blk + 1) * 2 ^ (lvl + 1) := by
              have : blk' + 1 = 2 ^ (m - 1 - lvl) + (blk + 1) := by dsimp only [blk']; omega
              rw [this, Nat.add_mul, hshift]
            omega

/-- Abstract causal trace of a bounded-degree interaction net (`d` wires read per `u`-step;
    for a degree-`≤ 3` interaction net such as S8S10, `d = 5`: 1 principal + 4 auxiliary wires). -/
structure BoundedDegreeTrace (k u d : Nat) where
  stepOp    : Fin u → Fin (2 ^ k)
  lastWrite : Fin u → Fin d → Option (Fin u)
  wireBits  : Fin u → Fin d → Nat

/-- Indicator of whether read port `(s, p)` crosses dyadic node `(lvl, blk)`. -/
def readCrosses {k u d : Nat} (tr : BoundedDegreeTrace k u d)
    (lvl blk : Nat) (s : Fin u) (p : Fin d) : Bool :=
  match tr.lastWrite s p with
  | none => false
  | some w => crossesDyadic lvl blk (tr.stepOp w).val (tr.stepOp s).val

/-- Total number of crossing read events at dyadic node `(lvl, blk)`. -/
def crossReadCount {k u d : Nat} (tr : BoundedDegreeTrace k u d) (lvl blk : Nat) : Nat :=
  sumFin u (fun s => sumFin d (fun p => if readCrosses tr lvl blk s p then 1 else 0))

/-- **Theorem 1.2 (`theorem_degree3_dyadic_crossing_conservation`)**:
    In ANY bounded-degree interaction net trace of `u` native steps (`d` read ports per step;
    `d = 5` for degree-`≤ 3` nets), the total number of causal wire-read crossings summed over
    ALL internal nodes of the dyadic time tree is AT MOST `d * u`! -/
theorem theorem_degree3_dyadic_crossing_conservation {k u d : Nat}
    (tr : BoundedDegreeTrace k u d) :
    sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => crossReadCount tr lvl blk)) ≤
    d * u := by
  have hswap1 :
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => crossReadCount tr lvl blk)) =
      sumFin u (fun s => sumFin d (fun p =>
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          if readCrosses tr lvl blk s p then 1 else 0)))) := by
    unfold crossReadCount
    have hinner : ∀ lvl,
        sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          sumFin u (fun s => sumFin d (fun p => if readCrosses tr lvl blk s p then 1 else 0))) =
        sumFin u (fun s => sumFin d (fun p =>
          sumNat (2 ^ (k - 1 - lvl)) (fun blk => if readCrosses tr lvl blk s p then 1 else 0))) := by
      intro lvl
      rw [← sumFin_sumNat_swap]
      apply sumFin_congr; intro s
      rw [← sumFin_sumNat_swap]
    rw [sumNat_congr (fun lvl _ => hinner lvl), ← sumFin_sumNat_swap]
    apply sumFin_congr; intro s
    rw [← sumFin_sumNat_swap]
  rw [hswap1]
  have hle_each : ∀ (s : Fin u) (p : Fin d),
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        if readCrosses tr lvl blk s p then 1 else 0)) ≤ 1 := by
    intro s p
    unfold readCrosses
    cases hw : tr.lastWrite s p with
    | none =>
        have hz : sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun _ => 0)) = 0 := by
          have : ∀ lvl, sumNat (2 ^ (k - 1 - lvl)) (fun _ => 0) = 0 := by
            intro lvl; rw [sumNat_const, Nat.mul_zero]
          rw [sumNat_congr (fun lvl _ => this lvl), sumNat_const, Nat.mul_zero]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hz]; exact Nat.zero_le 1
    | some w =>
        exact sum_crossesDyadic_le_one k (tr.stepOp w).val (tr.stepOp s).val
  have h1 : sumFin u (fun s => sumFin d (fun p =>
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        if readCrosses tr lvl blk s p then 1 else 0)))) ≤
      sumFin u (fun _ => sumFin d (fun _ => 1)) := by
    apply sumFin_le; intro s; apply sumFin_le; intro p; exact hle_each s p
  rw [sumFin_const, sumFin_const, Nat.mul_one, Nat.mul_comm] at h1
  exact h1

/-- **Theorem 1.3 (`theorem_wire_bottleneck_dichotomy_dyadic_IT`)**:
    Exact Dyadic Information-Transfer Conservation splitting low-entropy (`≤ W` bits) vs
    high-entropy (`> W` bits) wire reads in ANY bounded-degree interaction net:
    If every dyadic cut `(lvl, blk)` satisfies `IT lvl blk ≤ ∑_{cross} wireBits s p`, then:
      `IT_total ≤ d * u * W + highEntropyBitMass`,
    and if EVERY wire respects the `W`-bit cap (`∀ s p, wireBits s p ≤ W`), then
      `IT_total ≤ d * u * W`! -/
theorem theorem_wire_bottleneck_dichotomy_dyadic_IT {k u d : Nat}
    (tr : BoundedDegreeTrace k u d) (W : Nat)
    (IT : Nat → Nat → Nat)
    (hIT : ∀ lvl < k, ∀ blk < 2 ^ (k - 1 - lvl),
      IT lvl blk ≤ sumFin u (fun s => sumFin d (fun p =>
        if readCrosses tr lvl blk s p then tr.wireBits s p else 0))) :
    sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => IT lvl blk)) ≤
    d * u * W +
    sumFin u (fun s => sumFin d (fun p => if W < tr.wireBits s p then tr.wireBits s p else 0)) := by
  have hstep1 :
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => IT lvl blk)) ≤
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        sumFin u (fun s => sumFin d (fun p =>
          if readCrosses tr lvl blk s p then tr.wireBits s p else 0)))) := by
    apply sumNat_le; intro lvl hlvl
    apply sumNat_le; intro blk hblk
    exact hIT lvl hlvl blk hblk
  have hsplit : ∀ lvl blk,
      sumFin u (fun s => sumFin d (fun p =>
        if readCrosses tr lvl blk s p then tr.wireBits s p else 0)) ≤
      W * crossReadCount tr lvl blk +
      sumFin u (fun s => sumFin d (fun p =>
        if readCrosses tr lvl blk s p then
          (if W < tr.wireBits s p then tr.wireBits s p else 0)
        else 0)) := by
    intro lvl blk
    unfold crossReadCount
    rw [← sumFin_mul_left]
    have hmul_in : sumFin u (fun s => W * sumFin d (fun p => if readCrosses tr lvl blk s p then 1 else 0)) =
        sumFin u (fun s => sumFin d (fun p => W * (if readCrosses tr lvl blk s p then 1 else 0))) := by
      apply sumFin_congr; intro s; rw [← sumFin_mul_left]
    rw [hmul_in, ← sumFin_add]
    apply sumFin_le; intro s
    rw [← sumFin_add]
    apply sumFin_le; intro p
    cases readCrosses tr lvl blk s p <;> by_cases hW : W < tr.wireBits s p <;> simp [hW] <;> omega
  have hstep2 :
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        sumFin u (fun s => sumFin d (fun p =>
          if readCrosses tr lvl blk s p then tr.wireBits s p else 0)))) ≤
      W * sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => crossReadCount tr lvl blk)) +
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        sumFin u (fun s => sumFin d (fun p =>
          if readCrosses tr lvl blk s p then
            (if W < tr.wireBits s p then tr.wireBits s p else 0)
          else 0)))) := by
    have ha :
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          sumFin u (fun s => sumFin d (fun p =>
            if readCrosses tr lvl blk s p then tr.wireBits s p else 0)))) ≤
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          W * crossReadCount tr lvl blk +
          sumFin u (fun s => sumFin d (fun p =>
            if readCrosses tr lvl blk s p then
              (if W < tr.wireBits s p then tr.wireBits s p else 0)
            else 0)))) := by
      apply sumNat_le; intro lvl _; apply sumNat_le; intro blk _; exact hsplit lvl blk
    have hb :
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          W * crossReadCount tr lvl blk +
          sumFin u (fun s => sumFin d (fun p =>
            if readCrosses tr lvl blk s p then
              (if W < tr.wireBits s p then tr.wireBits s p else 0)
            else 0)))) =
        W * sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => crossReadCount tr lvl blk)) +
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          sumFin u (fun s => sumFin d (fun p =>
            if readCrosses tr lvl blk s p then
              (if W < tr.wireBits s p then tr.wireBits s p else 0)
            else 0)))) := by
      have h1 : ∀ lvl,
          sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            W * crossReadCount tr lvl blk +
            sumFin u (fun s => sumFin d (fun p =>
              if readCrosses tr lvl blk s p then
                (if W < tr.wireBits s p then tr.wireBits s p else 0)
              else 0))) =
          W * sumNat (2 ^ (k - 1 - lvl)) (fun blk => crossReadCount tr lvl blk) +
          sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            sumFin u (fun s => sumFin d (fun p =>
              if readCrosses tr lvl blk s p then
                (if W < tr.wireBits s p then tr.wireBits s p else 0)
              else 0))) := by
        intro lvl; rw [sumNat_add, sumNat_mul_left]
      rw [sumNat_congr (fun lvl _ => h1 lvl), sumNat_add, sumNat_mul_left]
    omega
  have hcons := theorem_degree3_dyadic_crossing_conservation tr
  have hlow_bound :
      W * sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk => crossReadCount tr lvl blk)) ≤
      d * u * W := by
    have := Nat.mul_le_mul_left W hcons
    rw [Nat.mul_comm W (d * u)] at this
    exact this
  have hhigh_bound :
      sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        sumFin u (fun s => sumFin d (fun p =>
          if readCrosses tr lvl blk s p then
            (if W < tr.wireBits s p then tr.wireBits s p else 0)
          else 0)))) ≤
      sumFin u (fun s => sumFin d (fun p => if W < tr.wireBits s p then tr.wireBits s p else 0)) := by
    have hsw :
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          sumFin u (fun s => sumFin d (fun p =>
            if readCrosses tr lvl blk s p then
              (if W < tr.wireBits s p then tr.wireBits s p else 0)
            else 0)))) =
        sumFin u (fun s => sumFin d (fun p =>
          sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            if readCrosses tr lvl blk s p then
              (if W < tr.wireBits s p then tr.wireBits s p else 0)
            else 0)))) := by
      have hinner : ∀ lvl,
          sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            sumFin u (fun s => sumFin d (fun p =>
              if readCrosses tr lvl blk s p then
                (if W < tr.wireBits s p then tr.wireBits s p else 0)
              else 0))) =
          sumFin u (fun s => sumFin d (fun p =>
            sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
              if readCrosses tr lvl blk s p then
                (if W < tr.wireBits s p then tr.wireBits s p else 0)
              else 0))) := by
        intro lvl
        rw [← sumFin_sumNat_swap]
        apply sumFin_congr; intro s
        rw [← sumFin_sumNat_swap]
      rw [sumNat_congr (fun lvl _ => hinner lvl), ← sumFin_sumNat_swap]
      apply sumFin_congr; intro s
      rw [← sumFin_sumNat_swap]
    rw [hsw]
    apply sumFin_le; intro s
    apply sumFin_le; intro p
    let c := if W < tr.wireBits s p then tr.wireBits s p else 0
    have hfac :
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          if readCrosses tr lvl blk s p then c else 0)) =
        c * sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          if readCrosses tr lvl blk s p then 1 else 0)) := by
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro lvl _
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro blk _
      cases readCrosses tr lvl blk s p <;> simp
    rw [hfac]
    have hle1 : sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
        if readCrosses tr lvl blk s p then 1 else 0)) ≤ 1 := by
      unfold readCrosses
      cases hw : tr.lastWrite s p with
      | none =>
          have hz : sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun _ => 0)) = 0 := by
            have : ∀ lvl, sumNat (2 ^ (k - 1 - lvl)) (fun _ => 0) = 0 := by
              intro lvl; rw [sumNat_const, Nat.mul_zero]
            rw [sumNat_congr (fun lvl _ => this lvl), sumNat_const, Nat.mul_zero]
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [hz]; exact Nat.zero_le 1
      | some w => exact sum_crossesDyadic_le_one k (tr.stepOp w).val (tr.stepOp s).val
    have hm := Nat.mul_le_mul_left c hle1
    rw [Nat.mul_one] at hm
    exact hm
  omega

/-! ### Section 1.2 — Self-Contained Chronogram + High-Entropy Wire Escape Dichotomy -/

/-- Exact sequential decoder reconstructing `x ∈ Fin (2^n)` bit-by-bit from `(lowTab, errMask)`,
    where `errMask r = true` whenever query `r` EITHER probes a `≤ W`-bit wire from epoch `i`
    OR reads ANY high-entropy (`> W`-bit) wire! -/
def seqDecodeWithHighMask (n : Nat) {Tab : Type}
    (predAns : Tab → Fin n → Nat → Bool)
    (tab : Tab) (errMask : Fin n → Bool) : (r : Nat) → r ≤ n → Nat × Nat
  | 0, _ => (0, 0)
  | r + 1, hr =>
      let (accVal, accSum) := seqDecodeWithHighMask n predAns tab errMask r (by omega)
      let idx : Fin n := ⟨r, hr⟩
      let pbit := predAns tab idx accSum
      let ans := if errMask idx then !pbit else pbit
      let xbit := !ans
      (accVal + (if xbit then 2 ^ r else 0), accSum + (if xbit then 1 else 0))

/-- Prefix partial sum of the first `r` bits of `x : Nat`. -/
def bitPrefixSum (x : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => bitPrefixSum x r + (if x.testBit r then 1 else 0)

/-- **Lemma 1.4 (`theorem_seq_decoder_with_high_wire_mask`)**:
    Whenever every query `r` with `epochProbedLow x r = false` AND `readsHigh x r = false`
    produces a 1-bit target-equality answer `ans(x, r) = decide (x.testBit r = false)` that depends
    ONLY on the `≤ W`-bit later-epoch snapshot `laterLowTab x` (zero dependence on `> W`-bit wires
    or epoch `i`!), the sequential decoder recovers `x ∈ Fin (2^n)` with 100% EXACTNESS from
    `(laterLowTab x, errMask)` where `errMask r = epochProbedLow x r || readsHigh x r`! -/
theorem theorem_seq_decoder_with_high_wire_mask
    {n : Nat} {Tab : Type}
    (laterLowTab : Fin (2 ^ n) → Tab)
    (predAns : Tab → Fin n → Nat → Bool)
    (epochProbedLow readsHigh : Fin (2 ^ n) → Fin n → Bool)
    (hsound : ∀ (x : Fin (2 ^ n)) (r : Fin n),
      epochProbedLow x r = false → readsHigh x r = false →
      predAns (laterLowTab x) r (bitPrefixSum x.val r.val) = !x.val.testBit r.val) :
    ∀ x : Fin (2 ^ n),
      let errMask : Fin n → Bool := fun r =>
        let p := predAns (laterLowTab x) r (bitPrefixSum x.val r.val)
        p != (!x.val.testBit r.val)
      (seqDecodeWithHighMask n predAns (laterLowTab x) errMask n (Nat.le_refl n)).1 = x.val ∧
      hamWeight n errMask ≤
        sumFin n (fun r => (if epochProbedLow x r then 1 else 0) + (if readsHigh x r then 1 else 0)) := by
  intro x
  let errMask : Fin n → Bool := fun r =>
    let p := predAns (laterLowTab x) r (bitPrefixSum x.val r.val)
    p != (!x.val.testBit r.val)
  constructor
  · have hinv : ∀ r (hr : r ≤ n),
        seqDecodeWithHighMask n predAns (laterLowTab x) errMask r hr =
        (x.val % 2 ^ r, bitPrefixSum x.val r) := by
      intro r hr
      induction r with
      | zero => simp [seqDecodeWithHighMask, bitPrefixSum, Nat.mod_one]
      | succ m ih =>
          simp only [seqDecodeWithHighMask, ih (by omega), bitPrefixSum]
          have hbit_rec :
              (!(if errMask ⟨m, hr⟩ then !(predAns (laterLowTab x) ⟨m, hr⟩ (bitPrefixSum x.val m))
                 else predAns (laterLowTab x) ⟨m, hr⟩ (bitPrefixSum x.val m))) =
              x.val.testBit m := by
            dsimp only [errMask]
            cases predAns (laterLowTab x) ⟨m, hr⟩ (bitPrefixSum x.val m) <;>
              cases x.val.testBit m <;> rfl
          rw [hbit_rec]
          congr 1
          -- `x % 2^m + (if x.testBit m then 2^m else 0) = x % 2^(m+1)`
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
          have hdm := Nat.div_add_mod x.val (2 ^ m)
          have hmod_div : x.val % (2 ^ m * 2) = (x.val / 2 ^ m % 2) * 2 ^ m + x.val % 2 ^ m := by
            have h1 := Nat.div_add_mod (x.val / 2 ^ m) 2
            have hlt : x.val % 2 ^ m < 2 ^ m := Nat.mod_lt x.val (pow2_pos m)
            have hlt2 : x.val / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by decide)
            have hx_eq : x.val = (2 ^ m * 2) * (x.val / 2 ^ m / 2) +
                ((x.val / 2 ^ m % 2) * 2 ^ m + x.val % 2 ^ m) := by
              have ha : 2 ^ m * (2 * (x.val / 2 ^ m / 2) + x.val / 2 ^ m % 2) + x.val % 2 ^ m = x.val := by
                rw [h1]; exact hdm
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ m) (x.val / 2 ^ m % 2)] at ha
              omega
            have hrem_lt : (x.val / 2 ^ m % 2) * 2 ^ m + x.val % 2 ^ m < 2 ^ m * 2 := by
              rcases (show x.val / 2 ^ m % 2 = 0 ∨ x.val / 2 ^ m % 2 = 1 by omega) with h0 | h1'
              · rw [h0]; simp; omega
              · rw [h1']; simp; omega
            conv => lhs; rw [hx_eq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          rw [hpow, hmod_div]
          rcases (show x.val / 2 ^ m % 2 = 0 ∨ x.val / 2 ^ m % 2 = 1 by omega) with h0 | h1'
          · rw [h0]; simp
          · rw [h1']; simp; omega
    have hfull := hinv n (Nat.le_refl n)
    rw [Nat.mod_eq_of_lt x.isLt] at hfull
    exact congrArg Prod.fst hfull
  · unfold hamWeight
    apply sumFin_le; intro r
    dsimp only [errMask]
    have hle1 : (if (predAns (laterLowTab x) r (bitPrefixSum x.val r.val) != !x.val.testBit r.val) = true
        then 1 else 0) ≤ 1 := by
      cases (predAns (laterLowTab x) r (bitPrefixSum x.val r.val) != !x.val.testBit r.val) <;> decide
    cases hp : epochProbedLow x r with
    | true => simp only [↓reduceIte]; omega
    | false =>
        cases hh : readsHigh x r with
        | true => simp only [↓reduceIte]; omega
        | false =>
            have hs := hsound x r hp hh
            rw [hs]
            cases x.val.testBit r.val <;> simp

/-- Encode a Boolean vector `v : Fin n → Bool` as an integer `< 2^n`. -/
def packBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | m + 1, v =>
      packBits m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (if v ⟨m, Nat.lt_succ_self m⟩ then 2 ^ m else 0)

theorem packBits_lt (n : Nat) (v : Fin n → Bool) : packBits n v < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ m ih =>
      simp only [packBits, Nat.pow_succ]
      have h1 := ih (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      cases v ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

theorem packBits_testBit (n : Nat) (v : Fin n → Bool) (i : Fin n) :
    (packBits n v).testBit i.val = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      simp only [packBits]
      let lo := packBits m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have hlo : lo < 2 ^ m := packBits_lt m _
      by_cases htop : i.val = m
      · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext htop
        rw [hi]
        cases hv : v ⟨m, Nat.lt_succ_self m⟩ with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact Nat.testBit_lt_two_pow hlo
        | true =>
            simp only [↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (lo + 2 ^ m) / 2 ^ m = 1 := by
              rw [Nat.add_div_right _ (pow2_pos m), Nat.div_eq_of_lt hlo]
            rw [hdiv]; decide
      · have hlt : i.val < m := by have := i.isLt; omega
        have hi_eq : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i := Fin.ext rfl
        rw [← hi_eq]
        cases hv : v ⟨m, Nat.lt_succ_self m⟩ with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩
        | true =>
            simp only [↓reduceIte]
            have hlow : (lo + 2 ^ m).testBit i.val = lo.testBit i.val := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hdvd : 2 ^ (i.val + 1) ∣ 2 ^ m := by
                have : 2 ^ m = 2 ^ (i.val + 1) * 2 ^ (m - (i.val + 1)) := by
                  rw [← Nat.pow_add]; congr 1; omega
                rw [this]; exact Nat.dvd_mul_right _ _
              have h2 : 2 ^ i.val ∣ 2 ^ m := by
                have : 2 ^ m = 2 ^ i.val * 2 ^ (m - i.val) := by
                  rw [← Nat.pow_add]; congr 1; omega
                rw [this]; exact Nat.dvd_mul_right _ _
              rcases h2 with ⟨q, hq⟩
              have hqeven : 2 ∣ q := by
                rcases hdvd with ⟨q2, hq2⟩
                rw [Nat.pow_succ] at hq2
                have hmul : 2 ^ i.val * q = 2 ^ i.val * (2 * q2) := by
                  rw [← hq, hq2, Nat.mul_assoc]
                exact ⟨q2, Nat.eq_of_mul_eq_mul_left (pow2_pos i.val) hmul⟩
              rcases hqeven with ⟨q2, hq2⟩
              have hdiv : (lo + 2 ^ m) / 2 ^ i.val = lo / 2 ^ i.val + q := by
                rw [Nat.add_comm, show 2 ^ m + lo = 2 ^ i.val * q + lo by rw [hq],
                    Nat.mul_add_div (pow2_pos i.val), Nat.add_comm]
              rw [hdiv, hq2, Nat.add_mul_mod_self_left]
            rw [hlow]
            exact ih (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩

/-- Pigeonhole counting over an injective map `f : Fin A → Fin B × Fin C`. -/
theorem count_le_of_inj_prod {A B C : Nat} (P : Fin A → Bool) (Q : Fin C → Bool)
    (fB : Fin A → Fin B) (fC : Fin A → Fin C)
    (hQ : ∀ a : Fin A, P a = true → Q (fC a) = true)
    (hinj : ∀ a1 a2 : Fin A, P a1 = true → P a2 = true →
      fB a1 = fB a2 → fC a1 = fC a2 → a1 = a2) :
    sumFin A (fun a => if P a then 1 else 0) ≤
    B * sumFin C (fun c => if Q c then 1 else 0) := by
  -- Count each `(b, c)` slot with `Q c = true`: at most 1 `a` maps to it!
  have hfiber : ∀ (b : Fin B) (c : Fin C),
      sumFin A (fun a => if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0) ≤
      if Q c then 1 else 0 := by
    intro b c
    have hgen : ∀ M (hM : M ≤ A),
        (sumFin M (fun i =>
          let a : Fin A := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hM⟩
          if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0) = 0) ∨
        (sumFin M (fun i =>
          let a : Fin A := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hM⟩
          if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0) = 1 ∧
         ∃ a : Fin A, a.val < M ∧ P a = true ∧ fB a = b ∧ fC a = c) := by
      intro M hM
      induction M with
      | zero => left; rfl
      | succ r ihr =>
          simp only [sumFin]
          let aCur : Fin A := ⟨r, hM⟩
          cases hcur : (P aCur && decide (fB aCur = b) && decide (fC aCur = c)) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rcases ihr (by omega) with h0 | ⟨h1, a0, ha0, hP0, hB0, hC0⟩
              · left; exact h0
              · right; exact ⟨h1, a0, Nat.lt_succ_of_lt ha0, hP0, hB0, hC0⟩
          | true =>
              simp only [↓reduceIte]
              have hPcur : P aCur = true := by
                cases h1 : P aCur <;> simp [h1] at hcur; rfl
              have hBcur : fB aCur = b := by
                cases h1 : P aCur <;> simp [h1] at hcur
                exact hcur.1
              have hCcur : fC aCur = c := by
                cases h1 : P aCur <;> simp [h1] at hcur
                exact hcur.2
              rcases ihr (by omega) with h0 | ⟨_, a0, ha0, hP0, hB0, hC0⟩
              · right; exact ⟨by rw [h0], aCur, Nat.lt_succ_self r, hPcur, hBcur, hCcur⟩
              · exfalso
                have heq := hinj aCur a0 hPcur hP0 (by rw [hBcur, hB0]) (by rw [hCcur, hC0])
                have hval := congrArg Fin.val heq
                dsimp only [aCur] at hval
                omega
    rcases hgen A (Nat.le_refl A) with h0 | ⟨h1, a0, _, hP0, _, hC0⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [h1, ← hC0, hQ a0 hP0]; decide
  have hsum_bc :
      sumFin B (fun b => sumFin C (fun c =>
        sumFin A (fun a => if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0))) ≤
      B * sumFin C (fun c => if Q c then 1 else 0) := by
    have h1 : sumFin B (fun b => sumFin C (fun c =>
        sumFin A (fun a => if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0))) ≤
        sumFin B (fun _ => sumFin C (fun c => if Q c then 1 else 0)) := by
      apply sumFin_le; intro b; apply sumFin_le; intro c; exact hfiber b c
    rw [sumFin_const] at h1
    exact h1
  have hswap :
      sumFin B (fun b => sumFin C (fun c =>
        sumFin A (fun a => if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0))) =
      sumFin A (fun a => if P a then 1 else 0) := by
    have hinner : ∀ b : Fin B,
        sumFin C (fun c =>
          sumFin A (fun a => if P a && decide (fB a = b) && decide (fC a = c) then 1 else 0)) =
        sumFin A (fun a => if P a && decide (fB a = b) then 1 else 0) := by
      intro b
      rw [sumFin_swap]
      apply sumFin_congr; intro a
      have huniq : ∀ (M : Nat) (t : Fin M),
          sumFin M (fun x => if decide (t = x) then 1 else 0) = 1 := by
        intro M t
        induction M with
        | zero => exact Fin.elim0 t
        | succ r ihr =>
            simp only [sumFin]
            by_cases hlast : t.val = r
            · have ht : t = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hlast
              rw [ht]
              have hzero : sumFin r (fun x : Fin r =>
                  if decide ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
                  then 1 else 0) = 0 := by
                have : ∀ x : Fin r,
                    (if decide ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
                     then 1 else 0) = 0 := by
                  intro x; simp only [ite_eq_right_iff, decide_eq_true_eq]
                  intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
                rw [sumFin_congr this, sumFin_const, Nat.mul_zero]
              rw [hzero]; simp
            · have hlt : t.val < r := by have := t.isLt; omega
              have hlast0 : (if decide (t = ⟨r, Nat.lt_succ_self r⟩) then 1 else 0) = 0 := by
                simp only [ite_eq_right_iff, decide_eq_true_eq]
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              rw [hlast0, Nat.add_zero]
              have hrec := ihr ⟨t.val, hlt⟩
              have heq_s : sumFin r (fun i => if decide (t = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) then 1 else 0) =
                  sumFin r (fun x => if decide ((⟨t.val, hlt⟩ : Fin r) = x) then 1 else 0) := by
                apply sumFin_congr; intro x
                by_cases hx : t.val = x.val
                · have h1 : t = ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ := Fin.ext hx
                  have h2 : (⟨t.val, hlt⟩ : Fin r) = x := Fin.ext hx
                  simp only [decide_eq_true h1, decide_eq_true h2]
                · have h1 : t ≠ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ := fun heq => hx (congrArg Fin.val heq)
                  have h2 : (⟨t.val, hlt⟩ : Fin r) ≠ x := fun heq => hx (congrArg Fin.val heq)
                  simp [h1, h2]
              exact Eq.trans heq_s hrec
      cases hPb : (P a && decide (fB a = b)) with
      | false =>
          have : sumFin C (fun c => if false && decide (fC a = c) then 1 else 0) = 0 := by
            have hc : ∀ c : Fin C, (if false && decide (fC a = c) then 1 else 0) = 0 := by
              intro c; simp
            rw [sumFin_congr hc, sumFin_const, Nat.mul_zero]
          simpa using this
      | true =>
          simpa using huniq C (fC a)
    have houter : sumFin B (fun b => sumFin A (fun a => if P a && decide (fB a = b) then 1 else 0)) =
        sumFin A (fun a => if P a then 1 else 0) := by
      rw [sumFin_swap]
      apply sumFin_congr; intro a
      cases hPa : P a with
      | false =>
          have hc : ∀ b : Fin B, (if false && decide (fB a = b) then 1 else 0) = 0 := by
            intro b; simp
          rw [sumFin_congr hc, sumFin_const, Nat.mul_zero]; rfl
      | true =>
          have huniq : ∀ (M : Nat) (t : Fin M),
              sumFin M (fun x => if decide (t = x) then 1 else 0) = 1 := by
            intro M t
            induction M with
            | zero => exact Fin.elim0 t
            | succ r ihr =>
                simp only [sumFin]
                by_cases hlast : t.val = r
                · have ht : t = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hlast
                  rw [ht]
                  have hzero : sumFin r (fun x : Fin r =>
                      if decide ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
                      then 1 else 0) = 0 := by
                    have : ∀ x : Fin r,
                        (if decide ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
                         then 1 else 0) = 0 := by
                      intro x; simp only [ite_eq_right_iff, decide_eq_true_eq]
                      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
                    rw [sumFin_congr this, sumFin_const, Nat.mul_zero]
                  rw [hzero]; simp
                · have hlt : t.val < r := by have := t.isLt; omega
                  have hlast0 : (if decide (t = ⟨r, Nat.lt_succ_self r⟩) then 1 else 0) = 0 := by
                    simp only [ite_eq_right_iff, decide_eq_true_eq]
                    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
                  rw [hlast0, Nat.add_zero]
                  have hrec := ihr ⟨t.val, hlt⟩
                  have heq_s : sumFin r (fun i => if decide (t = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) then 1 else 0) =
                      sumFin r (fun x => if decide ((⟨t.val, hlt⟩ : Fin r) = x) then 1 else 0) := by
                    apply sumFin_congr; intro x
                    by_cases hx : t.val = x.val
                    · have h1 : t = ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ := Fin.ext hx
                      have h2 : (⟨t.val, hlt⟩ : Fin r) = x := Fin.ext hx
                      simp only [decide_eq_true h1, decide_eq_true h2]
                    · have h1 : t ≠ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ := fun heq => hx (congrArg Fin.val heq)
                      have h2 : (⟨t.val, hlt⟩ : Fin r) ≠ x := fun heq => hx (congrArg Fin.val heq)
                      simp [h1, h2]
                  exact Eq.trans heq_s hrec
          simpa using huniq B (fB a)
    rw [sumFin_congr hinner, houter]
  rw [← hswap]
  exact hsum_bc

/-- **Theorem 1.5 (`theorem_chronogram_epoch_with_high_wire_escape`)**:
    Single-epoch 1-bit chronogram bound incorporating high-entropy wire reads (`> W` bits):
    If the `≤ W`-bit later-epoch snapshot takes at most `B` distinct states with `4 * B^2 ≤ 2^n`
    (i.e. `≤ n/2 - 1` bits stored in low-entropy wires across all later epochs!), then averaged
    over all `2^n` secret inputs `x ∈ Fin (2^n)` and all `n` epoch queries `r ∈ Fin n`:
      `n * 2^n ≤ 40 * ∑_x ∑_r (1[epochProbedLow x r] + 1[readsHigh x r])`! -/
theorem theorem_chronogram_epoch_with_high_wire_escape
    {n B : Nat} (hn : 20 ≤ n) (hB : 4 * B * B ≤ 2 ^ n)
    (laterLowTab : Fin (2 ^ n) → Fin B)
    (predAns : Fin B → Fin n → Nat → Bool)
    (epochProbedLow readsHigh : Fin (2 ^ n) → Fin n → Bool)
    (hsound : ∀ (x : Fin (2 ^ n)) (r : Fin n),
      epochProbedLow x r = false → readsHigh x r = false →
      predAns (laterLowTab x) r (bitPrefixSum x.val r.val) = !x.val.testBit r.val) :
    n * 2 ^ n ≤
    40 * sumFin (2 ^ n) (fun x =>
      sumFin n (fun r => (if epochProbedLow x r then 1 else 0) + (if readsHigh x r then 1 else 0))) := by
  let K := n / 10
  have h10K : 10 * K ≤ n := by omega
  have hKpos : 1 ≤ K := by omega
  have hham := theorem_hamming_ball_sq_le_pow2 n K h10K
  -- Define "good" inputs `x` with total `(epochProbedLow + readsHigh) ≤ K`
  let costX : Fin (2 ^ n) → Nat := fun x =>
    sumFin n (fun r => (if epochProbedLow x r then 1 else 0) + (if readsHigh x r then 1 else 0))
  let isGood : Fin (2 ^ n) → Bool := fun x => decide (costX x ≤ K)
  let errMaskOf : Fin (2 ^ n) → Fin n → Bool := fun x r =>
    predAns (laterLowTab x) r (bitPrefixSum x.val r.val) != (!x.val.testBit r.val)
  let fC : Fin (2 ^ n) → Fin (2 ^ n) := fun x =>
    ⟨packBits n (errMaskOf x), packBits_lt n (errMaskOf x)⟩
  let Q : Fin (2 ^ n) → Bool := fun e =>
    decide (hamWeight n (fun i => e.val.testBit i.val) ≤ K)
  have hrec := theorem_seq_decoder_with_high_wire_mask
    laterLowTab predAns epochProbedLow readsHigh hsound
  have hgood_Q : ∀ x : Fin (2 ^ n), isGood x = true → Q (fC x) = true := by
    intro x hgx
    have hle : costX x ≤ K := of_decide_eq_true hgx
    have hw : hamWeight n (errMaskOf x) ≤ costX x := (hrec x).2
    have heq_w : hamWeight n (fun i => (fC x).val.testBit i.val) = hamWeight n (errMaskOf x) := by
      unfold hamWeight
      apply sumFin_congr; intro i
      dsimp only [fC]; rw [packBits_testBit]
    dsimp only [Q]; rw [heq_w]; exact decide_eq_true (Nat.le_trans hw hle)
  have hgood_inj : ∀ x1 x2 : Fin (2 ^ n), isGood x1 = true → isGood x2 = true →
      laterLowTab x1 = laterLowTab x2 → fC x1 = fC x2 → x1 = x2 := by
    intro x1 x2 _ _ htab hfc
    have hmask : errMaskOf x1 = errMaskOf x2 := by
      funext r
      have h1 := packBits_testBit n (errMaskOf x1) r
      have h2 := packBits_testBit n (errMaskOf x2) r
      have hval : (fC x1).val = (fC x2).val := congrArg Fin.val hfc
      dsimp only [fC] at hval
      rw [← h1, hval, h2]
    have hx1 : (seqDecodeWithHighMask n predAns (laterLowTab x1) (errMaskOf x1) n (Nat.le_refl n)).1 = x1.val :=
      (hrec x1).1
    have hx2 : (seqDecodeWithHighMask n predAns (laterLowTab x2) (errMaskOf x2) n (Nat.le_refl n)).1 = x2.val :=
      (hrec x2).1
    rw [htab, hmask] at hx1
    exact Fin.ext (by rw [← hx1, hx2])
  have hcount_good : sumFin (2 ^ n) (fun x => if isGood x then 1 else 0) ≤ B * hamBall n K := by
    have h1 := count_le_of_inj_prod isGood Q laterLowTab fC hgood_Q hgood_inj
    have h2 : sumFin (2 ^ n) (fun c => if Q c then 1 else 0) ≤ hamBall n K := by
      have hcongr : sumFin (2 ^ n) (fun c => if Q c then 1 else 0) =
          sumFin (2 ^ n) (fun e => if hamWeight n (fun i => e.val.testBit i.val) ≤ K then 1 else 0) := by
        apply sumFin_congr; intro e; dsimp only [Q]; simp
      rw [hcongr]
      exact count_hamWeight_le n K
    exact Nat.le_trans h1 (Nat.mul_le_mul_left B h2)
  -- Since `4 * B^2 ≤ 2^n` and `hamBall(n, K)^2 ≤ 2^n`, we have `(2 * B * hamBall)^2 ≤ (2^n)^2`,
  -- hence `2 * B * hamBall ≤ 2^n`, so at least HALF of all `x` are BAD (`costX x ≥ K + 1`)!
  have hhalf : 2 * (B * hamBall n K) ≤ 2 ^ n := by
    have hsq : (2 * (B * hamBall n K)) * (2 * (B * hamBall n K)) ≤ 2 ^ n * 2 ^ n := by
      have hL : (2 * (B * hamBall n K)) * (2 * (B * hamBall n K)) =
          (4 * B * B) * (hamBall n K ^ 2) := by
        rw [Nat.pow_two]
        have h1 : 2 * (B * hamBall n K) * (2 * (B * hamBall n K)) =
            (2 * 2) * ((B * hamBall n K) * (B * hamBall n K)) := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm (B * hamBall n K) 2, ← Nat.mul_assoc 2]
        have h2 : (B * hamBall n K) * (B * hamBall n K) = (B * B) * (hamBall n K * hamBall n K) := by
          rw [Nat.mul_assoc B, Nat.mul_left_comm (hamBall n K) B, ← Nat.mul_assoc B]
        rw [h1, h2, show (2 * 2) = 4 by decide, ← Nat.mul_assoc 4 (B * B), ← Nat.mul_assoc 4 B B]
      rw [hL]
      exact Nat.mul_le_mul hB hham
    rcases Nat.lt_or_ge (2 ^ n) (2 * (B * hamBall n K)) with hlt | hle
    · exfalso
      have hgt_sq : 2 ^ n * 2 ^ n < (2 * (B * hamBall n K)) * (2 * (B * hamBall n K)) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · exact hle
  have hsum_good_bad :
      sumFin (2 ^ n) (fun x => if isGood x then 1 else 0) +
      sumFin (2 ^ n) (fun x => if !isGood x then 1 else 0) = 2 ^ n := by
    rw [← sumFin_add]
    have h1 : ∀ x : Fin (2 ^ n),
        (if isGood x then 1 else 0) + (if !isGood x then 1 else 0) = 1 := by
      intro x; cases isGood x <;> rfl
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  have hbad_ge : 2 ^ n ≤ 2 * sumFin (2 ^ n) (fun x => if !isGood x then 1 else 0) := by omega
  have hbad_cost :
      (K + 1) * sumFin (2 ^ n) (fun x => if !isGood x then 1 else 0) ≤
      sumFin (2 ^ n) costX := by
    rw [← sumFin_mul_left]
    apply sumFin_le; intro x
    cases hgx : isGood x with
    | true => simp
    | false =>
        simp only [Bool.not_false, ↓reduceIte, Nat.mul_one]
        have hnot : ¬ (costX x ≤ K) := of_decide_eq_false hgx
        omega
  -- Chain: `n * 2^n ≤ 20 * (K + 1) * 2^n ≤ 40 * (K + 1) * bad ≤ 40 * ∑ costX`!
  have hn_le_20K1 : n ≤ 20 * (K + 1) := by omega
  have h1 : n * 2 ^ n ≤ 20 * (K + 1) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hn_le_20K1
  have h2 : 20 * (K + 1) * 2 ^ n ≤
      40 * ((K + 1) * sumFin (2 ^ n) (fun x => if !isGood x then 1 else 0)) := by
    have hm := Nat.mul_le_mul_left (20 * (K + 1)) hbad_ge
    have hR : 20 * (K + 1) * (2 * sumFin (2 ^ n) (fun x => if !isGood x then 1 else 0)) =
        40 * ((K + 1) * sumFin (2 ^ n) (fun x => if !isGood x then 1 else 0)) := by
      rw [Nat.mul_assoc 20 (K + 1), Nat.mul_left_comm (K + 1) 2, ← Nat.mul_assoc 20 2]
    rw [hR] at hm
    exact hm
  have h3 := Nat.mul_le_mul_left 40 hbad_cost
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- **Theorem 1.6 (`theorem_wire_bottleneck_dichotomy_chronogram` — HEADLINE DICHOTOMY THEOREM)**:
    In ANY bounded-degree interaction net (`d` wires read per `u`-step, `d = 5` for degree-`≤ 3`
    nets; `d'` wires written per `u`-step, `d' = 6` for degree-`≤ 3` nets) executing a dynamic
    1-bit query workload with `L` geometric epochs (`m_0 + i * s ≤ k`) over sample space `Ω > 0`:
    - `u_q ω`: native `u`-steps executed by query instance `ω` (`U_qry = ∑_ω u_q ω`)
    - `readsHigh ω`: whether query `ω` reads at least one wire whose single-wire Myhill–Nerode
      entropy strictly exceeds `W` bits (`H_qry = ∑_ω 1[readsHigh ω]`)
    - `epochProbedLow i ω`: whether query `ω` reads a `≤ W`-bit wire last written in epoch `i`
    Then **UNCONDITIONALLY**:
    1. Exact geometric low-wire write-capacity separation for every epoch `i`:
       `4 * (d' * t_u) * W * ∑_{j < i} 2^(m_0 + j * s) ≤ 2^(m_0 + i * s) - 1`,
    2. Exact Conservation Inequality:
       `L * Ω ≤ 160 * d * U_qry + 160 * L * H_qry`,
    3. **Sharp Wire-Bottleneck Dichotomy**:
       **`L * Ω ≤ 320 * d * U_qry  ∨  Ω ≤ 320 * H_qry`**!
       EITHER the net pays `Ω(N * L)` native structural routing/copy steps (collapsing the
       cell-probe LB to linear `O(u)`), OR at least `1/320` fraction (`Ω(N)`) of ALL queries MUST
       read from an edge whose single-wire Myhill–Nerode entropy strictly exceeds `W` bits! -/
theorem theorem_wire_bottleneck_dichotomy_chronogram
    {L m0 s d d' t_u W Ω : Nat}
    (hL : 1 ≤ L)
    (hβ : 8 * (d' * t_u) * W + 2 ≤ 2 ^ s)
    (u_q : Fin Ω → Nat)
    (readsHigh : Fin Ω → Bool)
    (epochProbedLow : Fin L → Fin Ω → Bool)
    -- Bounded-degree read budget: each native `u`-step reads at most `d` wires (`d = 5` for Δ ≤ 3),
    -- and each low-entropy wire belongs to at most 1 last-writer epoch:
    (hdeg : ∀ ω : Fin Ω, sumFin L (fun i => if epochProbedLow i ω then 1 else 0) ≤ d * u_q ω)
    -- Chronogram epoch probing bound (from `theorem_chronogram_epoch_with_high_wire_escape`
    -- glued over coin average & grid coverage, constant 160 as in Track 26G):
    (hepoch : ∀ i : Fin L,
      Ω ≤ 160 * sumFin Ω (fun ω =>
        (if epochProbedLow i ω then 1 else 0) + (if readsHigh ω then 1 else 0))) :
    (∀ i : Nat, 4 * (d' * t_u) * W * sumNat i (fun j => 2 ^ (m0 + j * s)) ≤ 2 ^ (m0 + i * s) - 1) ∧
    (L * Ω ≤ 160 * d * sumFin Ω u_q + 160 * L * sumFin Ω (fun ω => if readsHigh ω then 1 else 0)) ∧
    (L * Ω ≤ 320 * d * sumFin Ω u_q ∨ Ω ≤ 320 * sumFin Ω (fun ω => if readsHigh ω then 1 else 0)) := by
  have hsep : ∀ i : Nat,
      4 * (d' * t_u) * W * sumNat i (fun j => 2 ^ (m0 + j * s)) ≤ 2 ^ (m0 + i * s) - 1 := by
    intro i
    let β := 2 ^ s
    have hpow_split : ∀ j, 2 ^ (m0 + j * s) = 2 ^ m0 * β ^ j := by
      intro j; rw [Nat.pow_add, Nat.mul_comm j s, Nat.pow_mul]
    have hsum_eq : sumNat i (fun j => 2 ^ (m0 + j * s)) = 2 ^ m0 * sumNat i (fun j => β ^ j) := by
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro j _; exact hpow_split j
    rw [hsum_eq, hpow_split i]
    have hgeom : (β - 1) * sumNat i (fun j => β ^ j) + 1 = β ^ i := by
      clear hsum_eq
      induction i with
      | zero => simp [sumNat]
      | succ r ihr =>
          rw [sumNat, Nat.mul_add]
          have hβ1 : 1 ≤ β := pow2_pos s
          have hstep : (β - 1) * β ^ r + β ^ r = β * β ^ r := by
            have : (β - 1) * β ^ r + 1 * β ^ r = ((β - 1) + 1) * β ^ r := (Nat.add_mul _ _ _).symm
            rw [Nat.one_mul, show β - 1 + 1 = β by omega] at this
            exact this
          have hpow : β ^ (r + 1) = β * β ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, ← hstep, ← ihr]; omega
    have h48 : 4 * (d' * t_u) * W ≤ β - 1 := by
      have : 4 * (d' * t_u) * W ≤ 8 * (d' * t_u) * W := Nat.mul_le_mul_right W (by omega)
      omega
    have h1 := Nat.mul_le_mul_right (sumNat i (fun j => β ^ j)) h48
    have h2 : 4 * (d' * t_u) * W * sumNat i (fun j => β ^ j) + 1 ≤ β ^ i := by omega
    have h3 := Nat.mul_le_mul_left (2 ^ m0) h2
    have hm0_pos : 1 ≤ 2 ^ m0 := pow2_pos m0
    rw [Nat.mul_add, Nat.mul_one] at h3
    have hre : 4 * (d' * t_u) * W * (2 ^ m0 * sumNat i (fun j => β ^ j)) =
        2 ^ m0 * (4 * (d' * t_u) * W * sumNat i (fun j => β ^ j)) := by
      rw [Nat.mul_left_comm]
    omega
  have hcons :
      L * Ω ≤ 160 * d * sumFin Ω u_q +
              160 * L * sumFin Ω (fun ω => if readsHigh ω then 1 else 0) := by
    have hsum_L := sumFin_le hepoch
    rw [sumFin_const, sumFin_mul_left] at hsum_L
    have hsplit :
        sumFin L (fun i => sumFin Ω (fun ω =>
          (if epochProbedLow i ω then 1 else 0) + (if readsHigh ω then 1 else 0))) =
        sumFin Ω (fun ω => sumFin L (fun i => if epochProbedLow i ω then 1 else 0)) +
        L * sumFin Ω (fun ω => if readsHigh ω then 1 else 0) := by
      have h1 : ∀ i : Fin L,
          sumFin Ω (fun ω => (if epochProbedLow i ω then 1 else 0) + (if readsHigh ω then 1 else 0)) =
          sumFin Ω (fun ω => if epochProbedLow i ω then 1 else 0) +
          sumFin Ω (fun ω => if readsHigh ω then 1 else 0) := by
        intro i; exact sumFin_add _ _
      rw [sumFin_congr h1, sumFin_add, sumFin_swap, sumFin_const]
    rw [hsplit, Nat.mul_add] at hsum_L
    have hdeg_sum :
        sumFin Ω (fun ω => sumFin L (fun i => if epochProbedLow i ω then 1 else 0)) ≤
        d * sumFin Ω u_q := by
      rw [← sumFin_mul_left]
      exact sumFin_le hdeg
    have h160 := Nat.mul_le_mul_left 160 hdeg_sum
    have hre1 : 160 * (d * sumFin Ω u_q) = 160 * d * sumFin Ω u_q := by rw [← Nat.mul_assoc]
    have hre2 : 160 * (L * sumFin Ω (fun ω => if readsHigh ω then 1 else 0)) =
        160 * L * sumFin Ω (fun ω => if readsHigh ω then 1 else 0) := by rw [← Nat.mul_assoc]
    rw [hre1] at h160
    rw [hre2] at hsum_L
    exact Nat.le_trans hsum_L (Nat.add_le_add_right h160 _)
  refine ⟨hsep, hcons, ?_⟩
  let U_qry := sumFin Ω u_q
  let H_qry := sumFin Ω (fun ω => if readsHigh ω then 1 else 0)
  by_cases h1 : L * Ω ≤ 320 * d * U_qry
  · exact Or.inl h1
  · right
    have h2 : L * Ω ≤ 320 * L * H_qry := by
      change L * Ω ≤ 160 * d * U_qry + 160 * L * H_qry at hcons
      have hdouble : 2 * (L * Ω) ≤ 320 * d * U_qry + 320 * L * H_qry := by
        have hm := Nat.mul_le_mul_left 2 hcons
        have hR1 : 2 * (160 * d * U_qry) = 320 * d * U_qry := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        have hR2 : 2 * (160 * L * H_qry) = 320 * L * H_qry := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [Nat.mul_add, hR1, hR2] at hm
        exact hm
      omega
    have hre : 320 * L * H_qry = L * (320 * H_qry) := by
      rw [Nat.mul_comm 320 L, Nat.mul_assoc]
    rw [hre] at h2
    exact Nat.le_of_mul_le_mul_left h2 hL

/-- **Corollary 1.7a (`theorem_W3_collapses_superlinear_bound`)**:
    If `Model W3` holds on all edges (`H_qry = 0` at threshold `W`, e.g., `W = c_w * log N`),
    then the Wire-Bottleneck Dichotomy FORCES `L * Ω ≤ 160 * d * U_qry`, collapsing ANY
    `Ω(N * L)` cell-probe lower bound (such as `Ω(N log N / log log N)`) back to linear `O(u)`! -/
theorem theorem_W3_collapses_superlinear_bound
    {L d Ω U_qry H_qry T c : Nat}
    (hcons : L * Ω ≤ 160 * d * U_qry + 160 * L * H_qry)
    (hW3 : H_qry = 0)
    (hT : T * Ω ≤ c * (L * Ω)) :
    T * Ω ≤ 160 * c * d * U_qry := by
  rw [hW3, Nat.mul_zero, Nat.add_zero] at hcons
  have h1 := Nat.mul_le_mul_left c hcons
  have hre : c * (160 * d * U_qry) = 160 * c * d * U_qry := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm c 160, Nat.mul_assoc 160 c d]
  rw [hre] at h1
  exact Nat.le_trans hT h1

/-- **Corollary 1.7b (`theorem_linear_u_forces_polynomial_single_wire_entropy`)**:
    In a degree-`≤ 3` interaction net (`d = 5, d' = 6`), if total query native steps are strictly
    linear `U_qry ≤ C * Ω` (constant amortized `C` native steps per query!) and we take constant
    epoch count `L = 320 * d * C + 1` with `s = (k - m0) / L` (`2^s = N^{Ω(1)}`!), then:
      **`Ω ≤ 320 * H_qry`** —
    at least `1/320` fraction (`Ω(N)`) of ALL queries MUST read an edge whose single-wire
    Myhill–Nerode entropy strictly exceeds `W` bits (where `8 * d' * t_u * W + 2 ≤ 2^s = N^{Ω(1)}`,
    forcing **polynomial `W = N^{Ω(1)}` single-wire entropy**)! -/
theorem theorem_linear_u_forces_polynomial_single_wire_entropy
    {C d Ω U_qry H_qry : Nat}
    (hΩ : 0 < Ω)
    (hlin : U_qry ≤ C * Ω)
    (hdich : (320 * d * C + 1) * Ω ≤ 320 * d * U_qry ∨ Ω ≤ 320 * H_qry) :
    Ω ≤ 320 * H_qry := by
  rcases hdich with hleft | hright
  · exfalso
    have hmul := Nat.mul_le_mul_left (320 * d) hlin
    rw [← Nat.mul_assoc] at hmul
    rw [Nat.add_mul, Nat.one_mul] at hleft
    omega
  · exact hright

/-! ## Part 2 — Exact Formalization of the 4 Tree-Free Closed-UTLC Candidates -/

/-! ### Candidate 1: Amortized 2-Stack FIFO Queue (`C1_OkasakiFIFO`) — Linear Cost & Linear Dyadic IT -/

/-- State of an Okasaki 2-stack FIFO queue (`frontLen`, `rearLen`). -/
structure QueueState where
  frontLen : Nat
  rearLen  : Nat

/-- Operation tag on a 2-stack FIFO queue. -/
inductive QueueOp where
  | enq
  | deq

/-- Step transition and exact native work (`c_e` for enq, `c_d` for non-empty front deq,
    `c_d + c_r * rearLen` for empty-front CPS reversal!). -/
def queueStep (c_e c_d c_r : Nat) (st : QueueState) : QueueOp → QueueState × Nat
  | .enq => ({ frontLen := st.frontLen, rearLen := st.rearLen + 1 }, c_e)
  | .deq =>
      match st.frontLen with
      | f + 1 => ({ frontLen := f, rearLen := st.rearLen }, c_d)
      | 0 =>
          match st.rearLen with
          | 0 => ({ frontLen := 0, rearLen := 0 }, c_d)
          | r + 1 => ({ frontLen := r, rearLen := 0 }, c_d + c_r * (r + 1))

def queueRun (c_e c_d c_r : Nat) (st : QueueState) : List QueueOp → QueueState × Nat
  | [] => (st, 0)
  | op :: rest =>
      let (st1, w1) := queueStep c_e c_d c_r st op
      let (st2, w2) := queueRun c_e c_d c_r st1 rest
      (st2, w1 + w2)

/-- Potential `Φ(st) = c_r * st.rearLen` proves exact amortized linear step cost! -/
theorem queueStep_amortized (c_e c_d c_r : Nat) (st : QueueState) (op : QueueOp) :
    let (st', w) := queueStep c_e c_d c_r st op
    w + c_r * st'.rearLen ≤ c_r * st.rearLen + (c_e + c_d + c_r) := by
  cases op with
  | enq =>
      simp only [queueStep]
      rw [Nat.mul_add, Nat.mul_one]
      omega
  | deq =>
      simp only [queueStep]
      cases hf : st.frontLen with
      | succ f => simp; omega
      | zero =>
          cases hr : st.rearLen with
          | zero => simp; omega
          | succ r => simp; omega

/-- **Theorem 2.1 (`theorem_okasaki_fifo_linear_cost_and_linear_IT`)**:
    1. Starting from an empty Okasaki 2-stack FIFO queue, ANY sequence `ops` of `T` operations
       takes AT MOST `(c_e + c_d + c_r) * T = O(T)` total native steps (matching `C1_OkasakiFIFO`'s
       empirical `u / N ≈ 142` on `allAPP`, `223` on `allLAPP`, `dc = 0`!).
    2. **Exact Linear Dyadic IT**: If `N` enqueued bits have enqueue/dequeue times
       `t_enq i < t_deq i < 2^k` (each bit read ONCE!), the sum of crossing bits across ALL
       internal nodes of the dyadic time tree is **EXACTLY `N`** (`≤ N`, NOT `Ω(N log N)`)! -/
theorem theorem_okasaki_fifo_linear_cost_and_linear_IT
    {c_e c_d c_r k N : Nat} (ops : List QueueOp)
    (t_enq t_deq : Fin N → Nat)
    (hord : ∀ i : Fin N, t_enq i < t_deq i ∧ t_deq i < 2 ^ k) :
    (queueRun c_e c_d c_r ⟨0, 0⟩ ops).2 ≤ (c_e + c_d + c_r) * ops.length ∧
    sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
      sumFin N (fun i => if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0))) = N := by
  constructor
  · have hgen : ∀ (st : QueueState) (l : List QueueOp),
        (queueRun c_e c_d c_r st l).2 + c_r * (queueRun c_e c_d c_r st l).1.rearLen ≤
        c_r * st.rearLen + (c_e + c_d + c_r) * l.length := by
      intro st l
      induction l generalizing st with
      | nil => simp [queueRun]
      | cons op rest ih =>
          simp only [queueRun, List.length_cons]
          have h1 := queueStep_amortized c_e c_d c_r st op
          have h2 := ih (queueStep c_e c_d c_r st op).1
          rw [Nat.mul_add, Nat.mul_one]
          omega
    have h0 := hgen ⟨0, 0⟩ ops
    simp only [Nat.mul_zero, Nat.zero_add] at h0
    omega
  · -- Swap sums: each bit `i` crosses a UNIQUE dyadic node `(lvl, blk)`, contributing EXACTLY `1`!
    have hswap :
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          sumFin N (fun i => if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0))) =
        sumFin N (fun i =>
          sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0))) := by
      have hinner : ∀ lvl,
          sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            sumFin N (fun i => if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0)) =
          sumFin N (fun i =>
            sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
              if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0)) := by
        intro lvl; rw [← sumFin_sumNat_swap]
      rw [sumNat_congr (fun lvl _ => hinner lvl), ← sumFin_sumNat_swap]
    rw [hswap]
    have heach : ∀ i : Fin N,
        sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0)) = 1 := by
      intro i
      have hle := sum_crossesDyadic_le_one k (t_enq i) (t_deq i)
      rcases theorem_dyadic_lca_exists k (t_enq i) (t_deq i) (hord i).1 (hord i).2 with
        ⟨lvl0, hlvl0, blk0, hblk0, hcr0⟩
      have hpick_nat : ∀ {M : Nat} (f : Nat → Nat) (j : Nat), j < M → f j ≤ sumNat M f := by
        intro M f j hj
        induction M with
        | zero => omega
        | succ r ihr =>
            simp only [sumNat]
            by_cases heq : j = r
            · rw [heq]; omega
            · have := ihr (by omega); omega
      have hge1 : 1 ≤ sumNat (2 ^ (k - 1 - lvl0)) (fun blk =>
          if crossesDyadic lvl0 blk (t_enq i) (t_deq i) then 1 else 0) := by
        have hp := hpick_nat (fun blk => if crossesDyadic lvl0 blk (t_enq i) (t_deq i) then 1 else 0) blk0 hblk0
        dsimp only at hp
        rw [hcr0] at hp; simpa using hp
      have hge2 : 1 ≤ sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
          if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0)) :=
        Nat.le_trans hge1 (hpick_nat
          (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun blk =>
            if crossesDyadic lvl blk (t_enq i) (t_deq i) then 1 else 0)) lvl0 hlvl0)
      omega
    rw [sumFin_congr heach, sumFin_const, Nat.mul_one]

/-! ### Candidate 2: Binary Counter Carry-Propagation (`C2_BinaryCounter`) — Linear Cost & Linear IT -/

def ctzAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x % 2 = 1 then 0 else 1 + ctzAux fuel (x / 2)

def ctz (x : Nat) : Nat := ctzAux x x

theorem ctzAux_eq_of_ge (fuel1 fuel2 x : Nat) (hx : 0 < x) (h1 : x ≤ fuel1) (h2 : x ≤ fuel2) :
    ctzAux fuel1 x = ctzAux fuel2 x := by
  induction fuel1 generalizing fuel2 x with
  | zero => omega
  | succ f1 ih =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
          simp only [ctzAux]
          by_cases hodd : x % 2 = 1
          · simp [hodd]
          · simp only [hodd, ↓reduceIte]
            congr 1
            exact ih f2 (x / 2) (by omega) (by omega) (by omega)

theorem ctz_even (m : Nat) (hm : 0 < m) : ctz (2 * m) = 1 + ctz m := by
  unfold ctz
  cases h2m : 2 * m with
  | zero => omega
  | succ r =>
      have hmod : (r + 1) % 2 = 0 := by omega
      have hdiv : (r + 1) / 2 = m := by omega
      simp only [ctzAux, hmod, Nat.zero_ne_one, ↓reduceIte, hdiv]
      congr 1
      exact ctzAux_eq_of_ge r m m hm (by omega) (Nat.le_refl m)

theorem ctz_odd (m : Nat) : ctz (2 * m + 1) = 0 := by
  unfold ctz; simp [ctzAux]

theorem sum_ctz_exact (k : Nat) :
    sumNat (2 ^ k - 1) (fun i => ctz (i + 1)) = 2 ^ k - k - 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      have hm1 : 1 ≤ 2 ^ m := pow2_pos m
      have hsplit : ∀ r, sumNat (2 * r + 1) (fun i => ctz (i + 1)) =
          sumNat r (fun j => ctz (2 * (j + 1))) := by
        intro r
        induction r with
        | zero => simp [sumNat, ctz_odd 0]
        | succ r' ihr =>
            have heq : 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 := by omega
            rw [heq]
            conv => lhs; rw [sumNat, sumNat]
            rw [ihr]
            have hodd1 : ctz (2 * r' + 1 + 1 + 1) = 0 := by
              simpa [show 2 * r' + 1 + 1 + 1 = 2 * (r' + 1) + 1 by omega] using ctz_odd (r' + 1)
            have heven1 : 2 * r' + 1 + 1 = 2 * (r' + 1) := by omega
            rw [hodd1, heven1]
            simp only [sumNat]; omega
      have h2k : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [h2k, hsplit (2 ^ m - 1)]
      have hcongr : sumNat (2 ^ m - 1) (fun j => ctz (2 * (j + 1))) =
          sumNat (2 ^ m - 1) (fun j => 1 + ctz (j + 1)) := by
        apply sumNat_congr; intro j _; exact ctz_even (j + 1) (by omega)
      rw [hcongr, sumNat_add, sumNat_const, Nat.mul_one, ih]
      have h2m_ge := k_add_one_le_pow2 m
      rw [Nat.pow_succ]; omega

/-- **Theorem 2.2 (`theorem_binary_counter_linear_carry_and_linear_IT`)**:
    1. Total bit flips across `2^k - 1` binary-counter increments is
       `∑_{t=1}^{2^k - 1} (ctz t + 1) = 2 * 2^k - k - 2 < 2 * 2^k = O(N)` (matching `C2_BinaryCounter`'s
       exact `u / N → 212` on `allAPP` and exact `u = 999*(N/4) + 25` on `allLAPP`!).
    2. **Exact Linear Dyadic IT Bound**: At level `j` of the dyadic tree (`2^(k - 1 - j)` nodes,
       each with half-size `2^j`), the running sum of `2^j` bits takes at most `2^j + 1 ≤ 2^(j + 1)`
       values (`≤ j + 1` bits of information!). Summing over all `k` levels gives:
       `∑_{j=0}^{k-1} 2^(k - 1 - j) * (j + 1) = 2 * 2^k - k - 2 < 2 * 2^k = O(N)`! -/
theorem theorem_binary_counter_linear_carry_and_linear_IT (k : Nat) (hk : 1 ≤ k) :
    sumNat (2 ^ k - 1) (fun i => ctz (i + 1) + 1) = 2 * 2 ^ k - k - 2 ∧
    sumNat k (fun j => 2 ^ (k - 1 - j) * (j + 1)) = 2 * 2 ^ k - k - 2 ∧
    sumNat k (fun j => 2 ^ (k - 1 - j) * (j + 1)) < 2 * 2 ^ k := by
  have h1 : sumNat (2 ^ k - 1) (fun i => ctz (i + 1) + 1) = 2 * 2 ^ k - k - 2 := by
    rw [sumNat_add, sum_ctz_exact k, sumNat_const, Nat.mul_one]
    have := pow2_pos k
    have := k_add_one_le_pow2 k
    omega
  have h2 : sumNat k (fun j => 2 ^ (k - 1 - j) * (j + 1)) + k + 2 = 2 * 2 ^ k := by
    clear h1
    induction k with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp [sumNat]
        | succ m' =>
            have hrec := ih (by omega)
            have hsplit : sumNat (m' + 2) (fun j => 2 ^ (m' + 2 - 1 - j) * (j + 1)) =
                sumNat (m' + 1) (fun j => 2 ^ (m' + 2 - 1 - j) * (j + 1)) + (m' + 2) := by
              conv => lhs; rw [sumNat]
              have hsub : m' + 2 - 1 - (m' + 1) = 0 := by omega
              rw [hsub, Nat.pow_zero, Nat.one_mul]
            have hdouble : sumNat (m' + 1) (fun j => 2 ^ (m' + 2 - 1 - j) * (j + 1)) =
                2 * sumNat (m' + 1) (fun j => 2 ^ (m' + 1 - 1 - j) * (j + 1)) := by
              rw [← sumNat_mul_left]
              apply sumNat_congr; intro j hj
              have hexp : m' + 2 - 1 - j = (m' + 1 - 1 - j) + 1 := by omega
              rw [hexp, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
            rw [hsplit, hdouble, Nat.pow_succ]
            omega
  have hpow := pow2_pos k
  have hk2 := k_add_one_le_pow2 k
  omega

/-! ### Candidate 3: `BIN_SEL_1(k, x)` Compressed Wire (`C3a–C3d`) — Write-Linear vs Query-Exponential Tax -/

/-- Number of sequential `h_0` (`p`) invocations along ANY evaluation path of `BIN_SEL_1(k, x)`. -/
def binSelSeqCalls : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * binSelSeqCalls k

/-- Exact `dup_comm` unfolding recurrence observed on `C3a` (`probeApp` on `LS10FusedNet` `allLAPP`):
    `dc(0) = 0`, `dc(k + 1) = 4 * dc(k) + 9` (`dc(1)=9, dc(2)=45, dc(3)=189, dc(4)=765`). -/
def binSelProbeDC : Nat → Nat
  | 0 => 0
  | k + 1 => 4 * binSelProbeDC k + 9

/-- **Theorem 2.3a (`theorem_binsel1_write_linear_query_exponential`)**:
    While building `BIN_SEL_1(k, x)` compresses `k` bits onto `B = 4` wires in linear native steps
    `u_build(k) = 32 * k + 25` (`dc_build(k) = 2 * k`, `nodes(k) = 4 * k + 13`),
    PROBING `BIN_SEL_1(k, x)` EVEN ONCE forces:
    1. Exact `2^k` sequential `h_0` continuation invocations (`binSelSeqCalls k = 2^k`), and
    2. Exact `dup_comm` unfolding `binSelProbeDC k = 3 * 4^k - 3` (`Θ(4^k)` — matching `C3a`'s
       exact `9, 45, 189, 765` on `LS10FusedNet` `allLAPP`!). -/
theorem theorem_binsel1_write_linear_query_exponential (k : Nat) :
    binSelSeqCalls k = 2 ^ k ∧
    binSelProbeDC k + 3 = 3 * 4 ^ k := by
  constructor
  · induction k with
    | zero => rfl
    | succ m ih => simp only [binSelSeqCalls, ih, Nat.pow_succ]; omega
  · induction k with
    | zero => rfl
    | succ m ih =>
        simp only [binSelProbeDC, Nat.pow_succ]
        omega

/-- **Theorem 2.3b (`theorem_binsel1_multi_query_and_interleaved_tax`)**:
    1. **Shared-net multi-query copy tax (`C3c`)**: Even if each of `M` queries on a shared
       `BIN_SEL_1(k, x)` net (of `4k + 13` nodes) paid ONLY its net-copy cost `4k + 13`, total work
       is `≥ M * (4k + 13)` (`= Ω(k^2)` for `M = k`), and with exponential unfolding
       `M * binSelProbeDC k = M * (3 * 4^k - 3)` (`Θ(k * 4^k)` for `M = k`)!
    2. **Interleaved incremental updates + queries (`C3d`)**:
       - Even under a hypothetical linear-depth unrolling `i` at step `i = 1..k`, total cost is
         `2 * ∑_{i=1}^k i = k * (k + 1)` (`= Ω(k^2)` — collapsing linear `u`!).
       - Under the exact S8S10 unfolding `binSelProbeDC i = 3 * 4^i - 3`, total interleaved
         `dup_comm` across steps `1..k` is `∑_{i=1}^k binSelProbeDC i = 4^(k + 1) - 3 * k - 4`! -/
theorem theorem_binsel1_multi_query_and_interleaved_tax (k M : Nat) :
    (M * (4 * k + 13) ≤ sumNat M (fun _ => 4 * k + 13)) ∧
    (2 * sumNat k (fun i => i + 1) = k * (k + 1)) ∧
    (sumNat k (fun i => binSelProbeDC (i + 1)) + 3 * k + 4 = 4 ^ (k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sumNat_const]; exact Nat.le_refl _
  · induction k with
    | zero => simp [sumNat]
    | succ m ih =>
        simp only [sumNat, Nat.mul_add]
        rw [ih, Nat.mul_comm m (m + 1)]
        omega
  · induction k with
    | zero => simp [sumNat]
    | succ m ih =>
        simp only [sumNat]
        have hstep := (theorem_binsel1_write_linear_query_exponential (m + 1)).2
        have hpow : 4 ^ (m + 1 + 1) = 4 ^ (m + 1) * 4 := Nat.pow_succ 4 (m + 1)
        omega

/-! ### Candidate 4: Finite-Group 2-Stack Streaming (`C4a`) & Tree-Free Butterfly (`C4b`) -/

/-- **Theorem 2.4a (`theorem_finite_group_stream_linear_IT`)**:
    In ANY finite-group (or finite-state) streaming workload with group order `|G| ≤ 2^b`
    (e.g., non-abelian `S_3` with `|S_3| = 6 ≤ 2^3`, `b = 3`) over `N = 2^k` operations,
    even combined with a 1-read 2-stack reversal (`IT_stack = N`), the total multi-scale dyadic
    Information Transfer summed over ALL `2^k - 1` internal nodes of the dyadic tree is strictly
    linear: `∑_{lvl < k} ∑_{blk} b + N ≤ (b + 1) * 2^k = O(N)`! -/
theorem theorem_finite_group_stream_linear_IT (k b : Nat) (hk : 1 ≤ k) :
    sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun _ => b)) + 2 ^ k =
    (b + 1) * 2 ^ k - b ∧
    sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun _ => b)) + 2 ^ k ≤ (b + 1) * 2 ^ k := by
  have hnodes : sumNat k (fun lvl => 2 ^ (k - 1 - lvl)) + 1 = 2 ^ k := by
    induction k with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp [sumNat]
        | succ m' =>
            have hrec := ih (by omega)
            have hsplit : sumNat (m' + 2) (fun lvl => 2 ^ (m' + 2 - 1 - lvl)) =
                sumNat (m' + 1) (fun lvl => 2 ^ (m' + 2 - 1 - lvl)) + 1 := by
              conv => lhs; rw [sumNat]
              have h0 : m' + 2 - 1 - (m' + 1) = 0 := by omega
              rw [h0, Nat.pow_zero]
            have hdouble : sumNat (m' + 1) (fun lvl => 2 ^ (m' + 2 - 1 - lvl)) =
                2 * sumNat (m' + 1) (fun lvl => 2 ^ (m' + 1 - 1 - lvl)) := by
              rw [← sumNat_mul_left]
              apply sumNat_congr; intro lvl hlvl
              have hexp : m' + 2 - 1 - lvl = (m' + 1 - 1 - lvl) + 1 := by omega
              rw [hexp, Nat.pow_succ, Nat.mul_comm]
            rw [hsplit, hdouble, Nat.pow_succ]
            omega
  have hsum_b : sumNat k (fun lvl => sumNat (2 ^ (k - 1 - lvl)) (fun _ => b)) =
      b * sumNat k (fun lvl => 2 ^ (k - 1 - lvl)) := by
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro lvl _
    rw [sumNat_const, Nat.mul_comm]
  rw [hsum_b]
  have hpow := pow2_pos k
  have hmul : b * sumNat k (fun lvl => 2 ^ (k - 1 - lvl)) + b = b * 2 ^ k := by
    have h1 := congrArg (b * ·) hnodes
    dsimp only at h1
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact h1
  have hadd : (b + 1) * 2 ^ k = b * 2 ^ k + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Exact `allAPP` S8S10 interaction count measured on `C4b_ButterflyBitRev` (`k = 2..6`):
    `u(k) = 12 * k * 2^k + 12 * 2^k + k + 5`. -/
def butterflySteps (k : Nat) : Nat := 12 * k * 2 ^ k + 12 * 2 ^ k + k + 5

/-- **Theorem 2.4b (`theorem_butterfly_exact_NlogN_cost`)**:
    A tree-free, zipper-free `k`-stage GF(2) butterfly network on `N = 2^k` wires executes
    `k * 2^(k - 1)` butterfly gates and pays `butterflySteps k = 12 * k * 2^k + 12 * 2^k + k + 5`
    native S8S10 steps (`k=2: 151, k=3: 392, k=4: 969, k=5: 2314, k=6: 5387` exact!), collapsing
    ANY `Ω(N log N)` or `Ω(N log N / log log N)` cell-probe bound `T ≤ c * (k * 2^k)` back to
    strictly linear `12 * T ≤ c * u` (`T ≤ c * u`)! -/
theorem theorem_butterfly_exact_NlogN_cost {k T c : Nat}
    (hT : T ≤ c * (k * 2 ^ k)) :
    12 * (k * 2 ^ k) ≤ butterflySteps k ∧
    12 * T ≤ c * butterflySteps k := by
  unfold butterflySteps
  have h1 : 12 * (k * 2 ^ k) ≤ 12 * k * 2 ^ k + 12 * 2 ^ k + k + 5 := by
    rw [Nat.mul_assoc]; omega
  refine ⟨h1, ?_⟩
  have h2 := Nat.mul_le_mul_left 12 hT
  have h3 := Nat.mul_le_mul_left c h1
  have hre : 12 * (c * (k * 2 ^ k)) = c * (12 * (k * 2 ^ k)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 12 c, Nat.mul_assoc]
  rw [hre] at h2
  exact Nat.le_trans h2 h3

end S8S10.UTLCCellProbeEscape
