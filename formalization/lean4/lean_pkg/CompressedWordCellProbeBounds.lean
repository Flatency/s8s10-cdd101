/-!
# Sprint 29 — Track 29F (Candidate 101 / `s8s10-cdd101`):
# Fine-Grained Lower-Bound Landscape for `FPlusStabilizer` & Online `Pure-F+` BK:
# Sub-Logarithmic Word Width, Multi-Pass Streaming / Narrow-Cut Trade-Offs,
# and Las Vegas Certificate & Commutator-`DISJ_k` Probe Lower Bounds

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-custom-axiom,
zero-`native_decide`, zero-warning Lean 4.24.0 formalization.

## Structure
- **Part 0**: Pure-`Nat` finite sums/products, exact dyadic AM-GM (`theorem_dyadic_am_gm`),
  exact zero-loss Kraft-Entropy inequality (`theorem_kraft_entropy_exact`), elementary
  `(n + 1)^n ≤ 3 * n^n` exponential tail bound (`theorem_pow_succ_le_pow2_mul`),
  adaptive `w`-bit decision-tree output bound (`theorem_adaptive_probe_tree_output_bound`),
  and exact Address-Free Information-Transfer Simulation Tree bound
  (`theorem_address_free_it_entropy_lb`, completely independent of memory size `S`!).
- **Part 1 (Axis 1 — Sub-Logarithmic Word-Width Regime & `w = Θ(log N)` Phase Transition)**:
  - Concrete `Add-SLP` evaluator & exponential-length realization (`24B`):
    `theorem_addslp_realizes_exp_lengths`, `theorem_addslp_sublog_word_width_lb`.
  - Concrete Thompson-$F$ `CanonPoint`, `FWord`, bijective action, and strictly positive
    `Pure-F+` (`{x_0, x_1}`) partial-sum / 1-bit `ANN`/`COMM` target-equality reduction (`26G`).
  - Address-free dyadic IT tree lower bound (`theorem_dyadic_address_free_word_width_lb`).
  - **`theorem_sublog_word_width_superlinear_lb`**: unified unconditional super-linear
    `ω(N)` / `Ω(N · (log N) / w)` lower bound for `w = o(log N)` across BOTH online `Pure-F+`
    `BRG_k` 1-bit `ANN`/`COMM` queries (with arbitrary memory `S` and shared pointers) AND
    online `Add-SLP` length queries.
  - **`theorem_word_width_phase_transition_logN`**: constructive `O(N)` / `O(N α(N))`
    single-word RAM realizability at `w = Θ(log N)`, pinpointing `w = Θ(log N)` as the
    EXACT phase-transition threshold.
- **Part 2 (Axis 2 — Bounded-Pass Streaming / Narrow-Cut Online BK Lower Bounds)**:
  - Strictly positive `Pure-F+` `EQ_k` & `INDEX_k` histories (`theorem_pure_fplus_enc_injective`,
    `theorem_pure_fplus_index_k`) and disjoint-support Thompson-$F$ commutator `DISJ_k`
    (`theorem_commutator_disj_k_exact`, `[A(x), B(y)] =_F id ↔ DISJ_k x y`).
  - Formal `p`-pass `B`-wire `w`-bit cut protocol (`CutProtocol`) & `p`-pass streaming machine
    (`StreamingAlgo`), rectangle closure (`theorem_cut_protocol_rectangle`), fooling-set bound
    (`theorem_cut_protocol_fooling_lb`), 1-pass `Pure-F+` `INDEX_k` (`theorem_one_way_pure_fplus_index_lb`),
    and **`theorem_streaming_pass_cut_word_tradeoff`** (`p · B · w ≥ k`, hence `p · B = Ω(k / log N)`).
- **Part 3 (Axis 3 — Las Vegas vs Deterministic Certificate-Size & Verification-Time Lower Bounds)**:
  - Non-interactive sound certificate systems (`CrossCutCertSystem`, zero false positives) and
    Las Vegas (zero-error randomized) cut protocols (`LasVegasCutProtocol`).
  - **`theorem_las_vegas_cert_bit_lower_bound`**: exact fooling-set entropy bound `M ≤ 2^L`
    (deterministic/non-interactive) and `M * q ≤ R * 2^L` (Las Vegas with arbitrary public
    randomness `R`), plus NP vs co-NP asymmetry (`theorem_commutator_disj_no_cert_Ologk`).
  - Exact 1-monochromatic rectangle discrepancy on `DISJ_k`: `|U| * |V| ≤ 2^k` vs
    `|DISJ_k^{-1}(1)| = 3^k` (`theorem_disj_k_mono_rect_le_pow2`, `theorem_disj_k_yes_count_eq_pow3`,
    `theorem_distributional_disj_k_discrepancy_lb`).
  - Las Vegas cross-partition shared-pointer cell-probe simulation (`theorem_lv_cellprobe_to_cut_protocol`)
    and **`theorem_las_vegas_commutator_disj_probe_lb`**: BOTH worst-case Las Vegas AND
    distributional average-case verification of `[A(x), B(y)] =_F id` force
    `Ω(k / log N)` cross-partition probes!
-/

namespace S8S10.CompressedWordCellProbeBounds

/-! ============================================================================
    PART 0 — Pure-`Nat` Sums, Products, Exact Dyadic AM-GM, Kraft-Entropy,
             Exponential Tail Bound, and Address-Free Simulation Trees
    ============================================================================ -/

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

def prodFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * f ⟨n, Nat.lt_succ_self n⟩

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (c n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.succ_mul]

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

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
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

theorem prodFin_add_split (a b : Nat) (f : Fin (a + b) → Nat) :
    prodFin (a + b) f =
    prodFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) *
    prodFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, prodFin, Nat.mul_one]
    rfl
  | succ m ih =>
    change prodFin (a + m) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
      f ⟨a + m, Nat.lt_succ_self (a + m)⟩ =
      prodFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (m + 1))⟩) *
      (prodFin m (fun j => f ⟨a + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩) *
       f ⟨a + m, Nat.lt_succ_self (a + m)⟩)
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    dsimp only
    exact Nat.mul_assoc _ _ _

theorem sumFin_eq_cast {n m : Nat} (h : n = m) (f : Fin n → Nat) :
    sumFin n f = sumFin m (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem prodFin_eq_cast {n m : Nat} (h : n = m) (f : Fin n → Nat) :
    prodFin n f = prodFin m (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumFin_pick {n : Nat} (i0 : Fin n) (f : Fin n → Nat) :
    f i0 ≤ sumFin n f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [sumFin]
    by_cases hl : i0.val = m
    · have : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl
      rw [this]; omega
    · have hlt : i0.val < m := by have := i0.isLt; omega
      have hrec := ih ⟨i0.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have heq : (⟨i0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i0 := Fin.ext rfl
      rw [heq] at hrec; omega

theorem sumFin_exists_ge_avg {n : Nat} (hn : 0 < n) (f : Fin n → Nat) (C : Nat)
    (hsum : n * C ≤ sumFin n f) : ∃ i : Fin n, C ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [sumFin, Nat.one_mul, Nat.zero_add] at hsum
      exact ⟨⟨0, Nat.lt_succ_self 0⟩, hsum⟩
    · have hpos : 0 < m := by omega
      simp only [sumFin, Nat.succ_mul] at hsum
      by_cases hlast : C ≤ f ⟨m, Nat.lt_succ_self m⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
      · have hrest : m * C ≤ sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by omega
        obtain ⟨i, hi⟩ := ih hpos (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hrest
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

theorem sumFin_exists_le_avg {n : Nat} (hn : 0 < n) (f : Fin n → Nat) (C : Nat)
    (hsum : sumFin n f ≤ n * C) : ∃ i : Fin n, f i ≤ C := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [sumFin, Nat.one_mul, Nat.zero_add] at hsum
      exact ⟨⟨0, Nat.lt_succ_self 0⟩, hsum⟩
    · have hpos : 0 < m := by omega
      simp only [sumFin, Nat.succ_mul] at hsum
      by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ ≤ C
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
      · have hrest : sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ m * C := by omega
        obtain ⟨i, hi⟩ := ih hpos (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hrest
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

theorem sumFin_indicator_le_one {n : Nat} (p : Fin n → Bool)
    (huniq : ∀ i j : Fin n, p i = true → p j = true → i = j) :
    sumFin n (fun i => if p i then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    cases hpm : p ⟨m, Nat.lt_succ_self m⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i j hi hj => by
          have heq := huniq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hi hj
          exact Fin.ext (Fin.mk.inj heq))
    · simp only [↓reduceIte]
      have hzero : sumFin m (fun i => if p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0) = 0 := by
        have hle : sumFin m (fun i => if p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0) ≤
            sumFin m (fun _ => 0) := by
          apply sumFin_le
          intro i
          cases hpi : p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          · simp
          · exfalso
            have heq := huniq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ hpi hpm
            have := Fin.mk.inj heq
            omega
        rw [sumFin_const, Nat.mul_zero] at hle
        omega
      omega

theorem sumFin_eq_card_of_inj {n m : Nat} (f : Fin n → Fin m)
    (hinj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  have h1 : sumFin n (fun i => sumFin m (fun j => if f i = j then 1 else 0)) = n := by
    have hrow : ∀ i : Fin n, sumFin m (fun j => if f i = j then 1 else 0) = 1 := by
      intro i
      have hge : 1 ≤ sumFin m (fun j => if f i = j then 1 else 0) := by
        have hp := sumFin_pick (f i) (fun j => if f i = j then 1 else 0)
        simpa using hp
      have hle : sumFin m (fun j => if f i = j then 1 else 0) ≤ 1 := by
        have := sumFin_indicator_le_one (fun j => decide (f i = j))
          (fun j1 j2 h1 h2 => (of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
        simpa using this
      omega
    rw [sumFin_congr hrow, sumFin_const, Nat.mul_one]
  have h2 : sumFin m (fun j => sumFin n (fun i => if f i = j then 1 else 0)) ≤ m := by
    have hcol : ∀ j : Fin m, sumFin n (fun i => if f i = j then 1 else 0) ≤ 1 := by
      intro j
      have := sumFin_indicator_le_one (fun i => decide (f i = j))
        (fun i1 i2 h1 h2 => hinj i1 i2 ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm))
      simpa using this
    calc sumFin m (fun j => sumFin n (fun i => if f i = j then 1 else 0))
        ≤ sumFin m (fun _ => 1) := sumFin_le hcol
      _ = m := by rw [sumFin_const, Nat.mul_one]
  rw [sumFin_swap] at h1
  omega

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) (k : Nat) : 0 < b ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

theorem pow2_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

theorem pow2_lt_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hle : 2 ^ (a + 1) ≤ 2 ^ b := pow2_le_of_le h
  rw [Nat.pow_succ] at hle
  have hp := pow2_pos a
  omega

theorem le_of_pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hpow := pow2_lt_of_lt hlt
    omega

theorem pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem maxFin (n : Nat) (f : Fin n → Nat) : ∃ M : Nat, ∀ i : Fin n, f i ≤ M := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨M0, hM0⟩ := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    refine ⟨max M0 (f ⟨m, Nat.lt_succ_self m⟩), ?_⟩
    intro i
    by_cases hi : i.val = m
    · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      rw [this]; exact Nat.le_max_right _ _
    · have hlt : i.val < m := by have := i.isLt; omega
      have h1 := hM0 ⟨i.val, hlt⟩
      have heq : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = i := Fin.ext rfl
      rw [heq] at h1
      exact Nat.le_trans h1 (Nat.le_max_left _ _)

/-! ### Section 0.1 — Exact Pure-`Nat` Dyadic AM-GM & Zero-Loss Kraft-Entropy Inequality -/

theorem four_mul_le_add_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : a * a + a * (a + d) + ((a + d) * a + (a + d) * (a + d)) =
        4 * (a * (a + d)) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul]
      have hcomm : d * a = a * d := Nat.mul_comm d a
      omega
    omega
  · have hba : b ≤ a := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have : (b + d) * (b + d) + (b + d) * b + (b * (b + d) + b * b) =
        4 * ((b + d) * b) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul]
      have hcomm : d * b = b * d := Nat.mul_comm d b
      omega
    omega

/-- Exact pure-`Nat` Dyadic AM-GM: for `N = 2^D`,
    `N^N * ∏_{x : Fin N} a x ≤ (∑_{x : Fin N} a x)^N`. -/
theorem theorem_dyadic_am_gm (D : Nat) (a : Fin (2 ^ D) → Nat) :
    (2 ^ D) ^ (2 ^ D) * prodFin (2 ^ D) a ≤ (sumFin (2 ^ D) a) ^ (2 ^ D) := by
  induction D with
  | zero =>
    simp [prodFin, sumFin]
  | succ d ih =>
    let N := 2 ^ d
    have h2N : 2 ^ (d + 1) = N + N := by
      change 2 ^ (d + 1) = 2 ^ d + 2 ^ d
      rw [Nat.pow_succ]; omega
    let a1 : Fin N → Nat := fun i => a ⟨i.val, by have := i.isLt; omega⟩
    let a2 : Fin N → Nat := fun j => a ⟨N + j.val, by have := j.isLt; omega⟩
    have hsum : sumFin (2 ^ (d + 1)) a = sumFin N a1 + sumFin N a2 := by
      rw [sumFin_eq_cast h2N a, sumFin_add_split N N]
    have hprod : prodFin (2 ^ (d + 1)) a = prodFin N a1 * prodFin N a2 := by
      rw [prodFin_eq_cast h2N a, prodFin_add_split N N]
    have ih1 := ih a1
    have ih2 := ih a2
    have hmul : (N ^ N * prodFin N a1) * (N ^ N * prodFin N a2) ≤
        (sumFin N a1) ^ N * (sumFin N a2) ^ N := Nat.mul_le_mul ih1 ih2
    have h4 : 4 ^ N * ((N ^ N * prodFin N a1) * (N ^ N * prodFin N a2)) ≤
        4 ^ N * ((sumFin N a1) ^ N * (sumFin N a2) ^ N) := Nat.mul_le_mul_left _ hmul
    have hlhs : 4 ^ N * ((N ^ N * prodFin N a1) * (N ^ N * prodFin N a2)) =
        (2 ^ (d + 1)) ^ (2 ^ (d + 1)) * prodFin (2 ^ (d + 1)) a := by
      rw [hprod]
      have hpow : (2 ^ (d + 1)) ^ (2 ^ (d + 1)) = 4 ^ N * (N ^ N * N ^ N) := by
        have hbase : 2 ^ (d + 1) = 2 * N := by
          change 2 ^ (d + 1) = 2 * 2 ^ d
          rw [Nat.pow_succ, Nat.mul_comm]
        have hstep0 : (2 ^ (d + 1)) ^ (2 ^ (d + 1)) = (2 * N) ^ (N + N) := by
          conv => lhs; arg 1; rw [hbase]
          conv => lhs; arg 2; rw [h2N]
        rw [hstep0, Nat.pow_add, Nat.mul_pow]
        have h4eq : 4 ^ N = 2 ^ N * 2 ^ N := by
          rw [← Nat.mul_pow]
        rw [h4eq]
        calc (2 ^ N * N ^ N) * (2 ^ N * N ^ N)
            = 2 ^ N * (N ^ N * (2 ^ N * N ^ N)) := Nat.mul_assoc _ _ _
          _ = 2 ^ N * ((2 ^ N * N ^ N) * N ^ N) := by rw [Nat.mul_comm (N ^ N) (2 ^ N * N ^ N)]
          _ = 2 ^ N * (2 ^ N * (N ^ N * N ^ N)) := by rw [Nat.mul_assoc (2 ^ N)]
          _ = (2 ^ N * 2 ^ N) * (N ^ N * N ^ N) := (Nat.mul_assoc _ _ _).symm
      rw [hpow]
      calc 4 ^ N * ((N ^ N * prodFin N a1) * (N ^ N * prodFin N a2))
          = 4 ^ N * ((N ^ N * N ^ N) * (prodFin N a1 * prodFin N a2)) := by
            congr 1
            calc (N ^ N * prodFin N a1) * (N ^ N * prodFin N a2)
                = N ^ N * (prodFin N a1 * (N ^ N * prodFin N a2)) := Nat.mul_assoc _ _ _
              _ = N ^ N * ((N ^ N * prodFin N a2) * prodFin N a1) := by rw [Nat.mul_comm (prodFin N a1)]
              _ = N ^ N * (N ^ N * (prodFin N a2 * prodFin N a1)) := by rw [Nat.mul_assoc (N ^ N)]
              _ = (N ^ N * N ^ N) * (prodFin N a2 * prodFin N a1) := (Nat.mul_assoc _ _ _).symm
              _ = (N ^ N * N ^ N) * (prodFin N a1 * prodFin N a2) := by rw [Nat.mul_comm (prodFin N a2)]
        _ = (4 ^ N * (N ^ N * N ^ N)) * (prodFin N a1 * prodFin N a2) := (Nat.mul_assoc _ _ _).symm
    have hrhs : 4 ^ N * ((sumFin N a1) ^ N * (sumFin N a2) ^ N) ≤
        (sumFin (2 ^ (d + 1)) a) ^ (2 ^ (d + 1)) := by
      rw [hsum, h2N]
      have h1 : 4 ^ N * ((sumFin N a1) ^ N * (sumFin N a2) ^ N) =
          (4 * (sumFin N a1 * sumFin N a2)) ^ N := by
        rw [Nat.mul_pow, Nat.mul_pow]
      have h2 : (4 * (sumFin N a1 * sumFin N a2)) ^ N ≤
          ((sumFin N a1 + sumFin N a2) ^ 2) ^ N :=
        pow_le_pow_left (four_mul_le_add_sq _ _) N
      have h3 : ((sumFin N a1 + sumFin N a2) ^ 2) ^ N =
          (sumFin N a1 + sumFin N a2) ^ (N + N) := by
        rw [← Nat.pow_mul, Nat.two_mul]
      rw [h1, ← h3]
      exact h2
    rw [← hlhs]
    exact Nat.le_trans h4 hrhs

theorem prodFin_pow2_sub {n : Nat} (M : Nat) (L : Fin n → Nat) (hM : ∀ i, L i ≤ M) :
    prodFin n (fun i => 2 ^ (M - L i)) * 2 ^ (sumFin n L) = 2 ^ (n * M) := by
  induction n with
  | zero => simp [prodFin, sumFin]
  | succ m ih =>
    simp only [prodFin, sumFin]
    have hM' : ∀ i : Fin m, L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤ M :=
      fun i => hM ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih' := ih (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hM'
    have hlast : L ⟨m, Nat.lt_succ_self m⟩ ≤ M := hM ⟨m, Nat.lt_succ_self m⟩
    rw [Nat.pow_add]
    calc (prodFin m (fun i => 2 ^ (M - L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
            2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩)) *
          (2 ^ sumFin m (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
            2 ^ L ⟨m, Nat.lt_succ_self m⟩)
        = (prodFin m (fun i => 2 ^ (M - L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
            2 ^ sumFin m (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
          (2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩) * 2 ^ L ⟨m, Nat.lt_succ_self m⟩) := by
          calc _ = prodFin m (fun i => 2 ^ (M - L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
                    (2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩) *
                     (2 ^ sumFin m (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
                      2 ^ L ⟨m, Nat.lt_succ_self m⟩)) := Nat.mul_assoc _ _ _
            _ = prodFin m (fun i => 2 ^ (M - L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
                    ((2 ^ sumFin m (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
                      2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩)) *
                     2 ^ L ⟨m, Nat.lt_succ_self m⟩) := by
                rw [← Nat.mul_assoc (2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩)),
                    Nat.mul_comm (2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩))]
            _ = prodFin m (fun i => 2 ^ (M - L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
                    (2 ^ sumFin m (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
                     (2 ^ (M - L ⟨m, Nat.lt_succ_self m⟩) *
                      2 ^ L ⟨m, Nat.lt_succ_self m⟩)) := by
                rw [Nat.mul_assoc (2 ^ sumFin m (fun i => L ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))]
            _ = _ := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (m * M) * 2 ^ ((M - L ⟨m, Nat.lt_succ_self m⟩) + L ⟨m, Nat.lt_succ_self m⟩) := by
          rw [ih', ← Nat.pow_add]
      _ = 2 ^ (m * M) * 2 ^ M := by rw [Nat.sub_add_cancel hlast]
      _ = 2 ^ ((m + 1) * M) := by rw [← Nat.pow_add, Nat.succ_mul]

/-- Exact zero-loss Kraft-Entropy inequality in pure `Nat` (ZERO reals, ZERO logs!):
    if `∑_{x : Fin (2^D)} 2^(M - L x) ≤ 2^M`, then `D * 2^D ≤ ∑_{x : Fin (2^D)} L x`. -/
theorem theorem_kraft_entropy_exact (D M : Nat) (L : Fin (2 ^ D) → Nat)
    (hM : ∀ x, L x ≤ M)
    (hkraft : sumFin (2 ^ D) (fun x => 2 ^ (M - L x)) ≤ 2 ^ M) :
    D * 2 ^ D ≤ sumFin (2 ^ D) L := by
  let N := 2 ^ D
  have ham := theorem_dyadic_am_gm D (fun x => 2 ^ (M - L x))
  have hrhs : (sumFin N (fun x => 2 ^ (M - L x))) ^ N ≤ (2 ^ M) ^ N :=
    pow_le_pow_left hkraft N
  have hcomb : N ^ N * prodFin N (fun x => 2 ^ (M - L x)) ≤ (2 ^ M) ^ N :=
    Nat.le_trans ham hrhs
  have hmul : N ^ N * (prodFin N (fun x => 2 ^ (M - L x)) * 2 ^ (sumFin N L)) ≤
      (2 ^ M) ^ N * 2 ^ (sumFin N L) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hcomb
  rw [prodFin_pow2_sub M L hM] at hmul
  have hNN : N ^ N = 2 ^ (D * N) := by
    change (2 ^ D) ^ N = 2 ^ (D * N)
    rw [← Nat.pow_mul]
  have hMN : (2 ^ M) ^ N = 2 ^ (N * M) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hNN, hMN, ← Nat.pow_add, ← Nat.pow_add] at hmul
  have hexp := le_of_pow2_le hmul
  dsimp only [N] at hexp
  omega

/-! ### Section 0.2 — Elementary Pure-`Nat` Binomial Tail Bound `(n + 1)^n ≤ 3 * n^n` -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [binom, ih, binom_gt_zero (Nat.lt_succ_self m)]

theorem binom_ratio_mul (n j : Nat) : (j + 1) * binom n (j + 1) = (n - j) * binom n j := by
  induction n generalizing j with
  | zero => simp [binom]
  | succ m ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, binom]
      have h1 : ∀ r, binom r 1 = r := by
        intro r; induction r with | zero => rfl | succ r' ihr => simp [binom, ihr]; omega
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
      · have hzero1 : binom m (j' + 2) = 0 := binom_gt_zero (by omega)
        have hzero2 : binom m (j' + 1) = 0 := binom_gt_zero (by omega)
        have hsub0 : m + 1 - (j' + 1) = 0 := by omega
        rw [hzero1, hzero2, hsub0]; simp

theorem binomial_theorem_succ (a : Nat) :
    ∀ n : Nat, (a + 1) ^ n = sumNat (n + 1) (fun j => binom n j * a ^ (n - j)) := by
  intro n
  induction n with
  | zero => simp [sumNat, binom]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hA : sumNat (m + 1) (fun j => binom m j * a ^ (m - j)) * a =
        sumNat (m + 1) (fun j => binom m j * a ^ (m + 1 - j)) := by
      rw [Nat.mul_comm, ← sumNat_mul_left]
      have hcongr : ∀ j < m + 1, a * (binom m j * a ^ (m - j)) = binom m j * a ^ (m + 1 - j) := by
        intro j hj
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm (a ^ (m - j)) a, ← Nat.mul_assoc,
            Nat.mul_comm a (binom m j), Nat.mul_assoc]
      have hfn : ∀ k, (∀ j < k, a * (binom m j * a ^ (m - j)) = binom m j * a ^ (m + 1 - j)) →
          sumNat k (fun j => a * (binom m j * a ^ (m - j))) =
          sumNat k (fun j => binom m j * a ^ (m + 1 - j)) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ r ihr =>
          simp only [sumNat]
          rw [ihr (fun j hj => hk j (Nat.lt_succ_of_lt hj)), hk r (Nat.lt_succ_self r)]
      exact hfn (m + 1) hcongr
    rw [hA]
    have hshift : ∀ r, r ≤ m →
        sumNat (r + 1) (fun j => binom (m + 1) j * a ^ (m + 1 - j)) =
        sumNat (r + 1) (fun j => binom m j * a ^ (m + 1 - j)) +
        sumNat r (fun j => binom m j * a ^ (m - j)) := by
      intro r
      induction r with
      | zero => intro _; simp [sumNat, binom]
      | succ k ihk =>
        intro hk
        change sumNat (k + 1) (fun j => binom (m + 1) j * a ^ (m + 1 - j)) +
            binom (m + 1) (k + 1) * a ^ (m + 1 - (k + 1)) =
          sumNat (k + 1) (fun j => binom m j * a ^ (m + 1 - j)) +
            binom m (k + 1) * a ^ (m + 1 - (k + 1)) +
          (sumNat k (fun j => binom m j * a ^ (m - j)) + binom m k * a ^ (m - k))
        rw [ihk (by omega)]
        have hstep : binom (m + 1) (k + 1) = binom m k + binom m (k + 1) := rfl
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hstep, Nat.add_mul, hsub]
        omega
    have hm := hshift m (Nat.le_refl m)
    change sumNat (m + 1) (fun j => binom m j * a ^ (m + 1 - j)) +
        sumNat (m + 1) (fun j => binom m j * a ^ (m - j)) =
      sumNat (m + 1) (fun j => binom (m + 1) j * a ^ (m + 1 - j)) +
        binom (m + 1) (m + 1) * a ^ (m + 1 - (m + 1))
    rw [hm, binom_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    change sumNat (m + 1) (fun j => binom m j * a ^ (m + 1 - j)) +
        (sumNat m (fun j => binom m j * a ^ (m - j)) + binom m m * a ^ (m - m)) =
      sumNat (m + 1) (fun j => binom m j * a ^ (m + 1 - j)) +
        sumNat m (fun j => binom m j * a ^ (m - j)) + 1
    rw [binom_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    omega

theorem pow2_pred_mul_binom_le_pow (n j : Nat) (hj : 1 ≤ j) :
    2 ^ (j - 1) * binom n j ≤ n ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one]
      have h1 : ∀ r, binom r 1 = r := by
        intro r; induction r with | zero => rfl | succ r' ihr => simp [binom, ihr]; omega
      rw [h1 n]
      exact Nat.le_refl n
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have ihk := ih hk1
      have hrat := binom_ratio_mul n (k' + 1)
      have hle2 : 2 * binom n (k' + 2) ≤ (k' + 2) * binom n (k' + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsub : (n - (k' + 1)) * binom n (k' + 1) ≤ n * binom n (k' + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le n (k' + 1))
      have hstep : 2 * binom n (k' + 2) ≤ n * binom n (k' + 1) := by
        calc 2 * binom n (k' + 2)
            ≤ (k' + 2) * binom n (k' + 2) := hle2
          _ = (n - (k' + 1)) * binom n (k' + 1) := hrat
          _ ≤ n * binom n (k' + 1) := hsub
      have hexp : k' + 2 - 1 = (k' + 1 - 1) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_assoc]
      calc 2 ^ (k' + 1 - 1) * (2 * binom n (k' + 2))
          ≤ 2 ^ (k' + 1 - 1) * (n * binom n (k' + 1)) := Nat.mul_le_mul_left _ hstep
        _ = n * (2 ^ (k' + 1 - 1) * binom n (k' + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (k' + 1 - 1)) n, Nat.mul_assoc]
        _ ≤ n * n ^ (k' + 1) := Nat.mul_le_mul_left n ihk
        _ = n ^ (k' + 2) := by
            change n * n ^ (k' + 1) = n ^ ((k' + 1) + 1)
            conv => rhs; rw [Nat.pow_succ, Nat.mul_comm]

theorem sumNat_pow2_rev_exact (n : Nat) :
    sumNat n (fun j => 2 ^ (n - j)) + 2 = 2 * 2 ^ n := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    have hshift : sumNat m (fun j => 2 ^ (m + 1 - j)) = 2 * sumNat m (fun j => 2 ^ (m - j)) := by
      rw [← sumNat_mul_left]
      have hfn : ∀ k, k ≤ m → sumNat k (fun j => 2 ^ (m + 1 - j)) =
          sumNat k (fun j => 2 * 2 ^ (m - j)) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hr
          simp only [sumNat]
          rw [ihr (by omega)]
          have hsub : m + 1 - r = (m - r) + 1 := by omega
          rw [hsub, Nat.pow_succ, Nat.mul_comm]
      exact hfn m (Nat.le_refl m)
    rw [hshift]
    have hlast : m + 1 - m = 1 := by omega
    rw [hlast, Nat.pow_one, Nat.pow_succ]
    omega

/-- Elementary pure-`Nat` exponential tail bound: `(n + 1)^n ≤ 3 * n^n` for ALL `n : Nat`. -/
theorem theorem_succ_pow_le_three_mul_pow (n : Nat) : (n + 1) ^ n ≤ 3 * n ^ n := by
  cases n with
  | zero => decide
  | succ m =>
    let N := m + 1
    have hbin := binomial_theorem_succ N N
    have hscaled : 2 ^ N * (N + 1) ^ N ≤ 3 * 2 ^ N * N ^ N := by
      rw [hbin, ← sumNat_mul_left]
      have hsplit : ∀ k, sumNat (k + 1) (fun j => 2 ^ N * (binom N j * N ^ (N - j))) =
          2 ^ N * (binom N 0 * N ^ N) +
          sumNat k (fun j => 2 ^ N * (binom N (j + 1) * N ^ (N - (j + 1)))) := by
        intro k
        induction k with
        | zero => simp [sumNat]
        | succ r ihr =>
          change sumNat (r + 1) (fun j => 2 ^ N * (binom N j * N ^ (N - j))) +
              2 ^ N * (binom N (r + 1) * N ^ (N - (r + 1))) =
            2 ^ N * (binom N 0 * N ^ N) +
              (sumNat r (fun j => 2 ^ N * (binom N (j + 1) * N ^ (N - (j + 1)))) +
               2 ^ N * (binom N (r + 1) * N ^ (N - (r + 1))))
          rw [ihr]
          omega
      rw [hsplit N, binom_zero_right, Nat.one_mul]
      have htail : sumNat N (fun j => 2 ^ N * (binom N (j + 1) * N ^ (N - (j + 1)))) ≤
          sumNat N (fun j => 2 ^ (N - j) * N ^ N) := by
        apply sumNat_le
        intro j hj
        have hsplit2 : 2 ^ N = 2 ^ (N - j) * 2 ^ j := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
        rw [hsplit2, Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        have hterm := pow2_pred_mul_binom_le_pow N (j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hterm
        calc 2 ^ j * (binom N (j + 1) * N ^ (N - (j + 1)))
            = (2 ^ j * binom N (j + 1)) * N ^ (N - (j + 1)) := (Nat.mul_assoc _ _ _).symm
          _ ≤ N ^ (j + 1) * N ^ (N - (j + 1)) := Nat.mul_le_mul_right _ hterm
          _ = N ^ N := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hsum_tail : sumNat N (fun j => 2 ^ (N - j) * N ^ N) =
          sumNat N (fun j => 2 ^ (N - j)) * N ^ N := by
        have hcomm : (fun j => 2 ^ (N - j) * N ^ N) = (fun j => N ^ N * 2 ^ (N - j)) := by
          funext j; exact Nat.mul_comm _ _
        rw [hcomm, sumNat_mul_left, Nat.mul_comm]
      have hrev := sumNat_pow2_rev_exact N
      have hbound : sumNat N (fun j => 2 ^ (N - j)) * N ^ N ≤ (2 * 2 ^ N) * N ^ N :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ N * N ^ N + (2 * 2 ^ N) * N ^ N = 3 * 2 ^ N * N ^ N := by
        rw [← Nat.add_mul]
        have : 2 ^ N + 2 * 2 ^ N = 3 * 2 ^ N := by omega
        rw [this]
      have hcomb := Nat.le_trans htail (by rw [hsum_tail]; exact hbound)
      omega
    have hpos : 0 < 2 ^ N := pow2_pos N
    have hscaled' : 2 ^ N * (N + 1) ^ N ≤ 2 ^ N * (3 * N ^ N) := by
      calc 2 ^ N * (N + 1) ^ N ≤ 3 * 2 ^ N * N ^ N := hscaled
        _ = 2 ^ N * (3 * N ^ N) := by
            rw [Nat.mul_comm 3 (2 ^ N), Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hscaled' hpos

/-- Pure-`Nat` exponential capacity bound:
    for ANY `r, T, q : Nat` with `T ≤ q * 2^r`, `(2^r + 1)^T ≤ 2^(2 * q) * (2^r)^T`. -/
theorem theorem_pow_succ_le_pow2_mul (r T q : Nat) (hT : T ≤ q * 2 ^ r) :
    (2 ^ r + 1) ^ T ≤ 2 ^ (2 * q) * (2 ^ r) ^ T := by
  let B := 2 ^ r
  have hBpos : 0 < B := pow2_pos r
  have h1 : (B + 1) ^ B ≤ 4 * B ^ B := by
    have h3 := theorem_succ_pow_le_three_mul_pow B
    omega
  have hq : ((B + 1) ^ B) ^ q ≤ (4 * B ^ B) ^ q := pow_le_pow_left h1 q
  rw [← Nat.pow_mul, Nat.mul_comm B q, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm B q] at hq
  have h4q : 4 ^ q = 2 ^ (2 * q) := by
    rw [Nat.pow_mul]
  rw [h4q] at hq
  have hrem : (B + 1) ^ T * B ^ (q * B - T) ≤ (B + 1) ^ (q * B) := by
    have hle : B ^ (q * B - T) ≤ (B + 1) ^ (q * B - T) := pow_le_pow_left (Nat.le_succ B) _
    calc (B + 1) ^ T * B ^ (q * B - T)
        ≤ (B + 1) ^ T * (B + 1) ^ (q * B - T) := Nat.mul_le_mul_left _ hle
      _ = (B + 1) ^ (T + (q * B - T)) := (Nat.pow_add _ _ _).symm
      _ = (B + 1) ^ (q * B) := by rw [Nat.add_sub_of_le hT]
  have hcomb : (B + 1) ^ T * B ^ (q * B - T) ≤ 2 ^ (2 * q) * B ^ (q * B) :=
    Nat.le_trans hrem hq
  have hsplit : B ^ (q * B) = B ^ T * B ^ (q * B - T) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hT]
  rw [hsplit, ← Nat.mul_assoc] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb (pow_pos_of_pos hBpos (q * B - T))

/-! ### Section 0.3 — Adaptive `w`-Bit Decision-Tree Output Bound (Arbitrary Memory `S`!) -/

/-- Adaptive `w`-bit cell-probe decision tree of bounded depth `t` (memory size `S` is
    completely arbitrary; each internal probe branches on the `w`-bit word returned!). -/
inductive AdaptiveProbeTree (w : Nat) (Out : Type) : Nat → Type where
  | leaf (o : Out) : AdaptiveProbeTree w Out 0
  | done (o : Out) {t : Nat} : AdaptiveProbeTree w Out (t + 1)
  | probe {t : Nat} (next : Fin (2 ^ w) → AdaptiveProbeTree w Out t) : AdaptiveProbeTree w Out (t + 1)

def AdaptiveProbeTree.outputsGo {w : Nat} {Out : Type} {t : Nat}
    (outFn : AdaptiveProbeTree w Out t → List Out)
    (next : Fin (2 ^ w) → AdaptiveProbeTree w Out t) : (k : Nat) → (k ≤ 2 ^ w) → List Out
  | 0, _ => []
  | k + 1, hk => outputsGo outFn next k (Nat.le_of_succ_le hk) ++ outFn (next ⟨k, hk⟩)

def AdaptiveProbeTree.outputs {w : Nat} {Out : Type} :
    {t : Nat} → AdaptiveProbeTree w Out t → List Out
  | 0, .leaf o => [o]
  | _ + 1, .done o => [o]
  | _ + 1, .probe next => AdaptiveProbeTree.outputsGo AdaptiveProbeTree.outputs next (2 ^ w) (Nat.le_refl _)

theorem AdaptiveProbeTree.outputs_length_le {w : Nat} {Out : Type} :
    ∀ {t : Nat} (tr : AdaptiveProbeTree w Out t), tr.outputs.length ≤ 2 ^ (t * w)
  | 0, .leaf _ => by simp [outputs]
  | t + 1, .done _ => by
    simp only [outputs, List.length_singleton]
    exact pow2_pos ((t + 1) * w)
  | t + 1, .probe next => by
    simp only [outputs]
    have hgo : ∀ (k : Nat) (hk : k ≤ 2 ^ w),
        (outputsGo outputs next k hk).length ≤ k * 2 ^ (t * w) := by
      intro k
      induction k with
      | zero => intro _; simp [outputsGo]
      | succ k' ih =>
        intro hk
        simp only [outputsGo, List.length_append]
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := AdaptiveProbeTree.outputs_length_le (next ⟨k', hk⟩)
        rw [Nat.succ_mul]
        omega
    have hfull := hgo (2 ^ w) (Nat.le_refl _)
    have hexp : 2 ^ w * 2 ^ (t * w) = 2 ^ ((t + 1) * w) := by
      rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]
    rw [← hexp]
    exact hfull

def AdaptiveProbeTree.eval {w : Nat} {Out : Type} :
    {t : Nat} → AdaptiveProbeTree w Out t → (Nat → Fin (2 ^ w)) → Out
  | 0, .leaf o, _ => o
  | _ + 1, .done o, _ => o
  | _ + 1, .probe next, oracle =>
      (next (oracle 0)).eval (fun i => oracle (i + 1))

theorem AdaptiveProbeTree.eval_mem_outputs {w : Nat} {Out : Type} :
    ∀ {t : Nat} (tr : AdaptiveProbeTree w Out t) (oracle : Nat → Fin (2 ^ w)),
      tr.eval oracle ∈ tr.outputs
  | 0, .leaf o, _ => by simp [eval, outputs]
  | _ + 1, .done o, _ => by simp [eval, outputs]
  | t + 1, .probe next, oracle => by
    simp only [eval, outputs]
    have hmem : ∀ (k : Nat) (hk : k ≤ 2 ^ w) (v : Fin (2 ^ w)),
        v.val < k → (next v).eval (fun i => oracle (i + 1)) ∈ outputsGo outputs next k hk := by
      intro k
      induction k with
      | zero => intro _ v hv; omega
      | succ k' ih =>
        intro hk v hv
        simp only [outputsGo, List.mem_append]
        by_cases hvk : v.val = k'
        · right
          have heq : v = ⟨k', hk⟩ := Fin.ext hvk
          rw [heq]
          exact AdaptiveProbeTree.eval_mem_outputs (next ⟨k', hk⟩) _
        · left
          exact ih (Nat.le_of_succ_le hk) v (by omega)
    exact hmem (2 ^ w) (Nat.le_refl _) (oracle 0) (oracle 0).isLt

theorem list_length_ge_of_inj_fin {α : Type} [DecidableEq α] {M : Nat}
    (xs : List α) (g : Fin M → α)
    (hmem : ∀ i : Fin M, g i ∈ xs)
    (hinj : ∀ i j : Fin M, g i = g j → i = j) : M ≤ xs.length := by
  induction M generalizing xs with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let last := g ⟨m, Nat.lt_succ_self m⟩
    have hlast_mem : last ∈ xs := hmem ⟨m, Nat.lt_succ_self m⟩
    let xs_eq := xs.filter (fun y => decide (y = last))
    let xs_ne := xs.filter (fun y => decide (y ≠ last))
    have hsplit : xs_eq.length + xs_ne.length = xs.length := by
      have haux : ∀ l : List α,
          (l.filter (fun y => decide (y = last))).length +
          (l.filter (fun y => decide (y ≠ last))).length = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ihr =>
          by_cases ha : a = last
          · have hd1 : decide (a = last) = true := decide_eq_true ha
            have hd2 : decide (a ≠ last) = false := decide_eq_false (fun hne => hne ha)
            simp only [List.filter, hd1, hd2, List.length_cons]
            omega
          · have hd1 : decide (a = last) = false := decide_eq_false ha
            have hd2 : decide (a ≠ last) = true := decide_eq_true ha
            simp only [List.filter, hd1, hd2, List.length_cons]
            omega
      exact haux xs
    have hpos : 1 ≤ xs_eq.length := by
      have hm : last ∈ xs_eq := List.mem_filter.2 ⟨hlast_mem, by simp⟩
      exact List.length_pos_of_mem hm
    have hmem' : ∀ i : Fin m, g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∈ xs_ne := by
      intro i
      have hne : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro heq
        have hi := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ heq
        have := Fin.mk.inj hi
        omega
      exact List.mem_filter.2 ⟨hmem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by simp [hne]⟩
    have hinj' : ∀ i j : Fin m,
        g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ → i = j := by
      intro i j hij
      have h1 := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij
      exact Fin.ext (Fin.mk.inj h1)
    have hih := ih xs_ne (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hmem' hinj'
    omega

/-- **Adaptive `w`-Bit Cell-Probe Output Bound (Arbitrary Memory `S`!)**:
    If a depth-`t` adaptive `w`-bit decision tree distinguishes `M` inputs (producing
    pairwise distinct outputs via `oracle : Fin M → Nat → Fin (2^w)`), then `M ≤ 2^(t * w)`. -/
theorem theorem_adaptive_probe_tree_output_bound {w t M : Nat} {Out : Type} [DecidableEq Out]
    (tr : AdaptiveProbeTree w Out t)
    (oracle : Fin M → Nat → Fin (2 ^ w))
    (hinj : ∀ i j : Fin M, tr.eval (oracle i) = tr.eval (oracle j) → i = j) :
    M ≤ 2 ^ (t * w) := by
  have hlen := list_length_ge_of_inj_fin tr.outputs (fun i => tr.eval (oracle i))
    (fun i => tr.eval_mem_outputs (oracle i)) hinj
  exact Nat.le_trans hlen tr.outputs_length_le

/-! ### Section 0.4 — Exact Address-Free Information-Transfer Simulation Tree (Arbitrary `S`!) -/

/-- Address-free simulation tree for `R(v)` of height bound `H`:
    at each read probe made by `R(v)`, either the read does NOT hit `L(v)` (`nonIT`, 1 branch),
    OR it hits `L(v)` (`hitIT val`, `2^w` branches carrying the `w`-bit cell value).
    NO cell addresses `log₂ S` are ever transmitted! -/
inductive ITSimTree (w : Nat) (Out : Type) : Nat → Type where
  | leaf (o : Out) {h : Nat} : ITSimTree w Out h
  | step {h : Nat}
      (nonIT : ITSimTree w Out h)
      (hitIT : Fin (2 ^ w) → ITSimTree w Out h) : ITSimTree w Out (h + 1)

/-- Trace of a single execution path in an `ITSimTree`:
    `none` means a non-IT read; `some val` means an IT read returning `w`-bit word `val`. -/
abbrev ITTrace (w : Nat) := List (Option (Fin (2 ^ w)))

def ITSimTree.run {w : Nat} {Out : Type} :
    {h : Nat} → ITSimTree w Out h → ITTrace w → Option (Out × Nat × Nat)
  | _, .leaf o, _ => some (o, 0, 0)
  | _ + 1, .step nonIT _, [] =>
      -- Default to nonIT if trace is empty (well-typed total function)
      match nonIT.run [] with
      | some (o, T, m) => some (o, T + 1, m)
      | none => none
  | _ + 1, .step nonIT hitIT, step0 :: rest =>
      match step0 with
      | none =>
          match nonIT.run rest with
          | some (o, T, m) => some (o, T + 1, m)
          | none => none
      | some val =>
          match (hitIT val).run rest with
          | some (o, T, m) => some (o, T + 1, m + 1)
          | none => none

/-- Exact pure-`Nat` leaf budget at remaining height `h` with parameter `r` and word width `w`.
    At every internal node:
      `budget(nonIT) + ∑_{val} budget(hitIT val) = budget(node)` EXACTLY! -/
def itBudget (r w h : Nat) : Nat := (2 ^ r + 1) ^ h * 2 ^ (w * h)

theorem itBudget_pos (r w h : Nat) : 0 < itBudget r w h :=
  Nat.mul_pos (pow_pos_of_pos (by have := pow2_pos r; omega) h) (pow2_pos (w * h))

/-- Decidable existence check over `Fin M` (ZERO `Classical.choice` needed!). -/
def existsFinBool {M : Nat} (p : Fin M → Bool) : Bool :=
  match M with
  | 0 => false
  | m + 1 => p ⟨m, Nat.lt_succ_self m⟩ || existsFinBool (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem existsFinBool_eq_true {M : Nat} (p : Fin M → Bool) :
    existsFinBool p = true ↔ ∃ i : Fin M, p i = true := by
  induction M with
  | zero =>
    constructor
    · intro h; simp [existsFinBool] at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [existsFinBool, Bool.or_eq_true]
    constructor
    · rintro (hl | hr)
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, hl⟩
      · obtain ⟨i, hi⟩ := (ih _).1 hr
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hm : i.val = m
      · left
        have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
        rw [← this]; exact hi
      · right
        apply (ih _).2
        refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
        exact hi

/-- Path weight contributed by a single input `i` whose trace hits a leaf of `tr`. -/
def pathBudget {w : Nat} {Out : Type} (r : Nat) :
    {h : Nat} → ITSimTree w Out h → ITTrace w → Nat
  | h, .leaf _, _ => itBudget r w h
  | _ + 1, .step nonIT _, [] => 2 ^ r * 2 ^ w * pathBudget r nonIT []
  | _ + 1, .step nonIT _, none :: rest => 2 ^ r * 2 ^ w * pathBudget r nonIT rest
  | _ + 1, .step _ hitIT, some val :: rest => pathBudget r (hitIT val) rest

theorem pathBudget_exact {w : Nat} {Out : Type} (r : Nat) :
    ∀ {h : Nat} (tr : ITSimTree w Out h) (trc : ITTrace w) (o : Out) (T m : Nat),
      tr.run trc = some (o, T, m) →
      T ≤ h ∧ m ≤ T ∧
      pathBudget r tr trc = (2 ^ r) ^ (T - m) * (2 ^ r + 1) ^ (h - T) * 2 ^ (w * (h - m))
  | h, .leaf o0, _, o, T, m, hrun => by
    simp only [ITSimTree.run] at hrun
    injection hrun with h1
    have hT : T = 0 := (Prod.mk.inj (Prod.mk.inj h1).2).1.symm
    have hm : m = 0 := (Prod.mk.inj (Prod.mk.inj h1).2).2.symm
    subst hT; subst hm
    refine ⟨Nat.zero_le _, Nat.le_refl _, ?_⟩
    simp [pathBudget, itBudget]
  | h + 1, .step nonIT _, [], o, T, m, hrun => by
    simp only [ITSimTree.run] at hrun
    cases hr : nonIT.run [] with
    | none => rw [hr] at hrun; cases hrun
    | some res =>
      rcases res with ⟨o', T', m'⟩
      rw [hr] at hrun
      injection hrun with h1
      have hT : T = T' + 1 := (Prod.mk.inj (Prod.mk.inj h1).2).1.symm
      have hm : m = m' := (Prod.mk.inj (Prod.mk.inj h1).2).2.symm
      subst hT; subst hm
      obtain ⟨hTh, hmT, hpb⟩ := pathBudget_exact r nonIT [] o' T' m hr
      refine ⟨by omega, by omega, ?_⟩
      simp only [pathBudget, hpb]
      have hsub1 : T' + 1 - m = (T' - m) + 1 := by omega
      have hsub2 : h + 1 - (T' + 1) = h - T' := by omega
      have hsub3 : h + 1 - m = (h - m) + 1 := by omega
      rw [hsub1, hsub2, hsub3, Nat.pow_succ, Nat.mul_succ, Nat.pow_add]
      have hA : 2 ^ r * ((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T')) =
          (2 ^ r) ^ (T' - m) * 2 ^ r * (2 ^ r + 1) ^ (h - T') := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ r)]
      have hB : 2 ^ w * 2 ^ (w * (h - m)) = 2 ^ (w * (h - m)) * 2 ^ w := Nat.mul_comm _ _
      calc 2 ^ r * 2 ^ w * ((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T') * 2 ^ (w * (h - m)))
          = 2 ^ r * (2 ^ w * (((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T')) * 2 ^ (w * (h - m)))) := Nat.mul_assoc _ _ _
        _ = 2 ^ r * (((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T')) * (2 ^ w * 2 ^ (w * (h - m)))) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ w), Nat.mul_assoc]
        _ = (2 ^ r * ((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T'))) * (2 ^ (w * (h - m)) * 2 ^ w) := by
            rw [← Nat.mul_assoc, hB]
        _ = _ := by rw [hA]
  | h + 1, .step nonIT _, none :: rest, o, T, m, hrun => by
    simp only [ITSimTree.run] at hrun
    cases hr : nonIT.run rest with
    | none => rw [hr] at hrun; cases hrun
    | some res =>
      rcases res with ⟨o', T', m'⟩
      rw [hr] at hrun
      injection hrun with h1
      have hT : T = T' + 1 := (Prod.mk.inj (Prod.mk.inj h1).2).1.symm
      have hm : m = m' := (Prod.mk.inj (Prod.mk.inj h1).2).2.symm
      subst hT; subst hm
      obtain ⟨hTh, hmT, hpb⟩ := pathBudget_exact r nonIT rest o' T' m hr
      refine ⟨by omega, by omega, ?_⟩
      simp only [pathBudget, hpb]
      have hsub1 : T' + 1 - m = (T' - m) + 1 := by omega
      have hsub2 : h + 1 - (T' + 1) = h - T' := by omega
      have hsub3 : h + 1 - m = (h - m) + 1 := by omega
      rw [hsub1, hsub2, hsub3, Nat.pow_succ, Nat.mul_succ, Nat.pow_add]
      have hA : 2 ^ r * ((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T')) =
          (2 ^ r) ^ (T' - m) * 2 ^ r * (2 ^ r + 1) ^ (h - T') := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ r)]
      have hB : 2 ^ w * 2 ^ (w * (h - m)) = 2 ^ (w * (h - m)) * 2 ^ w := Nat.mul_comm _ _
      calc 2 ^ r * 2 ^ w * ((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T') * 2 ^ (w * (h - m)))
          = 2 ^ r * (2 ^ w * (((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T')) * 2 ^ (w * (h - m)))) := Nat.mul_assoc _ _ _
        _ = 2 ^ r * (((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T')) * (2 ^ w * 2 ^ (w * (h - m)))) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ w), Nat.mul_assoc]
        _ = (2 ^ r * ((2 ^ r) ^ (T' - m) * (2 ^ r + 1) ^ (h - T'))) * (2 ^ (w * (h - m)) * 2 ^ w) := by
            rw [← Nat.mul_assoc, hB]
        _ = _ := by rw [hA]
  | h + 1, .step _ hitIT, some val :: rest, o, T, m, hrun => by
    simp only [ITSimTree.run] at hrun
    cases hr : (hitIT val).run rest with
    | none => rw [hr] at hrun; cases hrun
    | some res =>
      rcases res with ⟨o', T', m'⟩
      rw [hr] at hrun
      injection hrun with h1
      have hT : T = T' + 1 := (Prod.mk.inj (Prod.mk.inj h1).2).1.symm
      have hm : m = m' + 1 := (Prod.mk.inj (Prod.mk.inj h1).2).2.symm
      subst hT; subst hm
      obtain ⟨hTh, hmT, hpb⟩ := pathBudget_exact r (hitIT val) rest o' T' m' hr
      refine ⟨by omega, by omega, ?_⟩
      simp only [pathBudget, hpb]
      have hsub1 : T' + 1 - (m' + 1) = T' - m' := by omega
      have hsub2 : h + 1 - (T' + 1) = h - T' := by omega
      have hsub3 : h + 1 - (m' + 1) = h - m' := by omega
      rw [hsub1, hsub2, hsub3]

/-- Helper: collect all indices `i : Fin M` with `i.val < n` satisfying `pred i = true`. -/
def collectFin {M : Nat} (pred : Fin M → Bool) : (n : Nat) → (n ≤ M) → List (Fin M)
  | 0, _ => []
  | n + 1, hn =>
      let i : Fin M := ⟨n, hn⟩
      if pred i then collectFin pred n (Nat.le_of_succ_le hn) ++ [i]
      else collectFin pred n (Nat.le_of_succ_le hn)

theorem collectFin_mem_lt {M : Nat} (pred : Fin M → Bool) :
    ∀ (n : Nat) (hn : n ≤ M) (x : Fin M), x ∈ collectFin pred n hn → x.val < n
  | 0, _, x, hx => by simp [collectFin] at hx
  | n + 1, hn, x, hx => by
    simp only [collectFin] at hx
    split at hx
    · rcases List.mem_append.1 hx with h1 | h2
      · exact Nat.lt_succ_of_lt (collectFin_mem_lt pred n (Nat.le_of_succ_le hn) x h1)
      · simp only [List.mem_singleton] at h2
        rw [h2]; exact Nat.lt_succ_self n
    · exact Nat.lt_succ_of_lt (collectFin_mem_lt pred n (Nat.le_of_succ_le hn) x hx)

theorem collectFin_mem_pred {M : Nat} (pred : Fin M → Bool) :
    ∀ (n : Nat) (hn : n ≤ M) (x : Fin M), x ∈ collectFin pred n hn → pred x = true
  | 0, _, x, hx => by simp [collectFin] at hx
  | n + 1, hn, x, hx => by
    simp only [collectFin] at hx
    cases hp : pred ⟨n, hn⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hx
      exact collectFin_mem_pred pred n (Nat.le_of_succ_le hn) x hx
    · simp only [hp, ↓reduceIte] at hx
      rcases List.mem_append.1 hx with h1 | h2
      · exact collectFin_mem_pred pred n (Nat.le_of_succ_le hn) x h1
      · simp only [List.mem_singleton] at h2; rw [h2]; exact hp

theorem collectFin_getElem_inj {M : Nat} (pred : Fin M → Bool) :
    ∀ (n : Nat) (hn : n ≤ M) (a b : Nat)
      (ha : a < (collectFin pred n hn).length) (hb : b < (collectFin pred n hn).length),
      (collectFin pred n hn)[a]'ha = (collectFin pred n hn)[b]'hb → a = b
  | 0, _, a, _, ha, _, _ => by simp [collectFin] at ha
  | k + 1, hk, a, b, ha, hb, heq => by
    simp only [collectFin] at ha hb heq
    cases hp : pred ⟨k, hk⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ha hb heq
      exact collectFin_getElem_inj pred k (Nat.le_of_succ_le hk) a b ha hb heq
    · simp only [hp, ↓reduceIte] at ha hb heq
      let L := collectFin pred k (Nat.le_of_succ_le hk)
      have ha' : a < L.length + 1 := by simpa [L] using ha
      have hb' : b < L.length + 1 := by simpa [L] using hb
      by_cases haL : a < L.length <;> by_cases hbL : b < L.length
      · rw [List.getElem_append_left haL, List.getElem_append_left hbL] at heq
        exact collectFin_getElem_inj pred k (Nat.le_of_succ_le hk) a b haL hbL heq
      · exfalso
        have hbEq : b = L.length := by omega
        rw [List.getElem_append_left haL] at heq
        have hgetB : (L ++ [(⟨k, hk⟩ : Fin M)])[b]'hb = ⟨k, hk⟩ := by
          subst hbEq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
        rw [hgetB] at heq
        have hlt := collectFin_mem_lt pred k (Nat.le_of_succ_le hk) (L[a]'haL) (List.getElem_mem haL)
        rw [heq] at hlt; simp only at hlt; omega
      · exfalso
        have haEq : a = L.length := by omega
        rw [List.getElem_append_left hbL] at heq
        have hgetA : (L ++ [(⟨k, hk⟩ : Fin M)])[a]'ha = ⟨k, hk⟩ := by
          subst haEq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
        rw [hgetA] at heq
        have hlt := collectFin_mem_lt pred k (Nat.le_of_succ_le hk) (L[b]'hbL) (List.getElem_mem hbL)
        rw [← heq] at hlt; simp only at hlt; omega
      · omega

theorem collectFin_sum_list {M : Nat} (f : Fin M → Nat) :
    ∀ (xs : List (Fin M)) (x : Fin M),
      sumFin (xs ++ [x]).length (fun j => f ((xs ++ [x])[j.val]'j.isLt)) =
      sumFin xs.length (fun j => f (xs[j.val]'j.isLt)) + f x := by
  intro xs x
  have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
  rw [sumFin_eq_cast hlen]
  simp only [sumFin]
  have hhead : sumFin xs.length
      (fun j => f ((xs ++ [x])[j.val]'(by have := j.isLt; omega))) =
      sumFin xs.length (fun j => f (xs[j.val]'j.isLt)) := by
    apply sumFin_congr; intro j
    rw [List.getElem_append_left j.isLt]
  have hlast : (xs ++ [x])[xs.length]'(by omega) = x := by
    rw [List.getElem_append_right (Nat.le_refl _)]; simp
  rw [hhead, hlast]

theorem collectFin_sum {M : Nat} (pred : Fin M → Bool) (f : Fin M → Nat) :
    ∀ (n : Nat) (hn : n ≤ M),
      sumFin (collectFin pred n hn).length (fun j => f ((collectFin pred n hn)[j.val]'j.isLt)) =
      sumFin n (fun i => if pred ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ then
        f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ else 0)
  | 0, _ => by simp [collectFin, sumFin]
  | k + 1, hk => by
    by_cases hp : pred ⟨k, hk⟩ = true
    · have hstep : collectFin pred (k + 1) hk =
          collectFin pred k (Nat.le_of_succ_le hk) ++ [(⟨k, hk⟩ : Fin M)] := by
        simp [collectFin, hp]
      have hcast : sumFin (collectFin pred (k + 1) hk).length
          (fun j => f ((collectFin pred (k + 1) hk)[j.val]'j.isLt)) =
          sumFin (collectFin pred k (Nat.le_of_succ_le hk) ++ [(⟨k, hk⟩ : Fin M)]).length
            (fun j => f ((collectFin pred k (Nat.le_of_succ_le hk) ++ [(⟨k, hk⟩ : Fin M)])[j.val]'j.isLt)) := by
        rw [hstep]
      rw [hcast, collectFin_sum_list, collectFin_sum pred f k (Nat.le_of_succ_le hk)]
      simp only [sumFin, hp, ↓reduceIte]
    · have hpf : pred ⟨k, hk⟩ = false := by
        cases h : pred ⟨k, hk⟩
        · rfl
        · exact absurd h hp
      have hstep : collectFin pred (k + 1) hk =
          collectFin pred k (Nat.le_of_succ_le hk) := by
        simp [collectFin, hpf]
      have hcast : sumFin (collectFin pred (k + 1) hk).length
          (fun j => f ((collectFin pred (k + 1) hk)[j.val]'j.isLt)) =
          sumFin (collectFin pred k (Nat.le_of_succ_le hk)).length
            (fun j => f ((collectFin pred k (Nat.le_of_succ_le hk))[j.val]'j.isLt)) := by
        rw [hstep]
      rw [hcast, collectFin_sum pred f k (Nat.le_of_succ_le hk)]
      simp only [sumFin, hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Sum of `pathBudget` over any set of inputs producing pairwise distinct outputs is
    at most `itBudget r w h`! -/
theorem sumFin_pathBudget_le_itBudget {w : Nat} {Out : Type} [DecidableEq Out]
    (r : Nat) :
    ∀ {h M : Nat} (tr : ITSimTree w Out h)
      (traceOf : Fin M → ITTrace w)
      (outOf : Fin M → Out) (Tof mof : Fin M → Nat)
      (_hrun : ∀ i : Fin M, tr.run (traceOf i) = some (outOf i, Tof i, mof i))
      (_hinj : ∀ i j : Fin M, outOf i = outOf j → i = j),
      sumFin M (fun i => pathBudget r tr (traceOf i)) ≤ itBudget r w h := by
  intro h M tr
  induction tr generalizing M with
  | @leaf o h0 =>
    intro traceOf outOf Tof mof hrun hinj
    have hMle1 : M ≤ 1 := by
      cases M with
      | zero => exact Nat.zero_le 1
      | succ m' =>
        cases m' with
        | zero => exact Nat.le_refl 1
        | succ m'' =>
          exfalso
          have h00 := hrun ⟨0, by omega⟩
          have h01 := hrun ⟨1, by omega⟩
          simp only [ITSimTree.run] at h00 h01
          injection h00 with e0
          injection h01 with e1
          have ho0 : outOf ⟨0, by omega⟩ = o := (Prod.mk.inj e0).1.symm
          have ho1 : outOf ⟨1, by omega⟩ = o := (Prod.mk.inj e1).1.symm
          have heq := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (ho0.trans ho1.symm)
          have := Fin.mk.inj heq
          omega
    cases M with
    | zero => simp [sumFin]
    | succ m' =>
      cases m' with
      | zero => simp [sumFin, pathBudget]
      | succ m'' => omega
  | @step h0 nonIT hitIT ihNon ihHit =>
    intro traceOf outOf Tof mof hrun hinj
    let isNon : Fin M → Bool := fun i =>
      match traceOf i with
      | some _ :: _ => false
      | _ => true
    let isHit (val : Fin (2 ^ w)) : Fin M → Bool := fun i =>
      match traceOf i with
      | some v :: _ => decide (v = val)
      | _ => false
    let tailOf : Fin M → ITTrace w := fun i =>
      match traceOf i with
      | [] => []
      | _ :: rest => rest
    have hdecomp : ∀ i : Fin M,
        pathBudget r (ITSimTree.step nonIT hitIT) (traceOf i) =
        (if isNon i then 2 ^ r * 2 ^ w * pathBudget r nonIT (tailOf i) else 0) +
        sumFin (2 ^ w) (fun val => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0) := by
      intro i
      cases ht : traceOf i with
      | nil =>
        have hzero : sumFin (2 ^ w) (fun val => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0) = 0 := by
          have hle : sumFin (2 ^ w) (fun val => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0) ≤
              sumFin (2 ^ w) (fun _ => 0) :=
            sumFin_le (fun val => by simp [isHit, ht])
          rw [sumFin_const, Nat.mul_zero] at hle; omega
        rw [hzero]
        simp [pathBudget, isNon, tailOf, ht]
      | cons hd tl =>
        cases hd with
        | none =>
          have hzero : sumFin (2 ^ w) (fun val => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0) = 0 := by
            have hle : sumFin (2 ^ w) (fun val => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0) ≤
                sumFin (2 ^ w) (fun _ => 0) :=
              sumFin_le (fun val => by simp [isHit, ht])
            rw [sumFin_const, Nat.mul_zero] at hle; omega
          rw [hzero]
          simp [pathBudget, isNon, tailOf, ht]
        | some v =>
          have hnon : isNon i = false := by simp [isNon, ht]
          simp only [pathBudget, hnon, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, tailOf, ht]
          have hpick : sumFin (2 ^ w) (fun val => if isHit val i then pathBudget r (hitIT val) tl else 0) =
              pathBudget r (hitIT v) tl := by
            have hcongr : ∀ val : Fin (2 ^ w),
                (if isHit val i then pathBudget r (hitIT val) tl else 0) =
                (if v = val then pathBudget r (hitIT v) tl else 0) := by
              intro val
              simp only [isHit, ht]
              by_cases hv : v = val
              · subst hv; simp
              · simp [hv]
            rw [sumFin_congr hcongr]
            have hge := sumFin_pick v (fun val => if v = val then pathBudget r (hitIT v) tl else 0)
            simp only [↓reduceIte] at hge
            have hle : sumFin (2 ^ w) (fun val => if v = val then pathBudget r (hitIT v) tl else 0) ≤
                sumFin (2 ^ w) (fun val => (if v = val then 1 else 0) * pathBudget r (hitIT v) tl) := by
              apply sumFin_le; intro val; by_cases hv : v = val <;> simp [hv]
            rw [sumFin_mul_right] at hle
            have hind : sumFin (2 ^ w) (fun val => if v = val then 1 else 0) ≤ 1 := by
              have := sumFin_indicator_le_one (fun val => decide (v = val))
                (fun a b ha hb => (of_decide_eq_true ha).symm.trans (of_decide_eq_true hb))
              simpa using this
            have hle2 : sumFin (2 ^ w) (fun val => if v = val then 1 else 0) * pathBudget r (hitIT v) tl ≤
                1 * pathBudget r (hitIT v) tl := Nat.mul_le_mul_right _ hind
            rw [Nat.one_mul] at hle2
            omega
          rw [hpick]
    rw [sumFin_congr hdecomp, sumFin_add, sumFin_swap]
    have hfilter_bound : ∀ (pred : Fin M → Bool) (sub : ITSimTree w Out h0)
        (hsub_ih : ∀ {K : Nat} (trc' : Fin K → ITTrace w) (out' : Fin K → Out) (T' m' : Fin K → Nat),
          (∀ j, sub.run (trc' j) = some (out' j, T' j, m' j)) →
          (∀ j1 j2, out' j1 = out' j2 → j1 = j2) →
          sumFin K (fun j => pathBudget r sub (trc' j)) ≤ itBudget r w h0)
        (hsub_run : ∀ i : Fin M, pred i = true → ∃ T' m', sub.run (tailOf i) = some (outOf i, T', m')),
        sumFin M (fun i => if pred i then pathBudget r sub (tailOf i) else 0) ≤ itBudget r w h0 := by
      intro pred sub hsub_ih hsub_run
      let idxList := collectFin pred M (Nat.le_refl M)
      let K := idxList.length
      let getI : Fin K → Fin M := fun j => idxList[j.val]'j.isLt
      have hT' : ∀ j : Fin K, ∃ T' m', sub.run (tailOf (getI j)) = some (outOf (getI j), T', m') :=
        fun j => hsub_run (getI j) (collectFin_mem_pred pred M (Nat.le_refl M) (getI j) (List.getElem_mem j.isLt))
      let T' : Fin K → Nat := fun j =>
        match sub.run (tailOf (getI j)) with | some (_, t, _) => t | none => 0
      let m' : Fin K → Nat := fun j =>
        match sub.run (tailOf (getI j)) with | some (_, _, mv) => mv | none => 0
      have hrun' : ∀ j : Fin K, sub.run (tailOf (getI j)) = some (outOf (getI j), T' j, m' j) := by
        intro j
        obtain ⟨t0, m0, h0⟩ := hT' j
        simp only [T', m', h0]
      have hinj' : ∀ j1 j2 : Fin K, outOf (getI j1) = outOf (getI j2) → j1 = j2 := by
        intro j1 j2 hEq
        have hI := hinj (getI j1) (getI j2) hEq
        exact Fin.ext (collectFin_getElem_inj pred M (Nat.le_refl M) j1.val j2.val j1.isLt j2.isLt hI)
      have hih := hsub_ih (fun j => tailOf (getI j)) (fun j => outOf (getI j)) T' m' hrun' hinj'
      have hEqSum := collectFin_sum pred (fun i => pathBudget r sub (tailOf i)) M (Nat.le_refl M)
      rw [← hEqSum]
      exact hih
    have hNon : sumFin M (fun i => if isNon i then 2 ^ r * 2 ^ w * pathBudget r nonIT (tailOf i) else 0) ≤
        2 ^ r * 2 ^ w * itBudget r w h0 := by
      have hpull : sumFin M (fun i => if isNon i then 2 ^ r * 2 ^ w * pathBudget r nonIT (tailOf i) else 0) =
          2 ^ r * 2 ^ w * sumFin M (fun i => if isNon i then pathBudget r nonIT (tailOf i) else 0) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i; cases isNon i <;> simp
      rw [hpull]
      apply Nat.mul_le_mul_left
      apply hfilter_bound isNon nonIT (fun trc' out' T' m' hr' hi' => ihNon trc' out' T' m' hr' hi')
      intro i hni
      have hri := hrun i
      cases ht : traceOf i with
      | nil =>
        simp only [ht, ITSimTree.run] at hri
        cases hr : nonIT.run [] with
        | none => rw [hr] at hri; cases hri
        | some res =>
          rcases res with ⟨o', T', m'⟩
          rw [hr] at hri
          injection hri with e1
          have ho : o' = outOf i := (Prod.mk.inj e1).1
          subst ho
          exact ⟨T', m', by simp [tailOf, ht, hr]⟩
      | cons hd tl =>
        cases hd with
        | none =>
          simp only [ht, ITSimTree.run] at hri
          cases hr : nonIT.run tl with
          | none => rw [hr] at hri; cases hri
          | some res =>
            rcases res with ⟨o', T', m'⟩
            rw [hr] at hri
            injection hri with e1
            have ho : o' = outOf i := (Prod.mk.inj e1).1
            subst ho
            exact ⟨T', m', by simp [tailOf, ht, hr]⟩
        | some v => simp [isNon, ht] at hni
    have hHits : sumFin (2 ^ w) (fun val =>
        sumFin M (fun i => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0)) ≤
        2 ^ w * itBudget r w h0 := by
      calc sumFin (2 ^ w) (fun val =>
              sumFin M (fun i => if isHit val i then pathBudget r (hitIT val) (tailOf i) else 0))
          ≤ sumFin (2 ^ w) (fun _ => itBudget r w h0) := by
            apply sumFin_le; intro val
            apply hfilter_bound (isHit val) (hitIT val)
              (fun trc' out' T' m' hr' hi' => ihHit val trc' out' T' m' hr' hi')
            intro i hhi
            have hri := hrun i
            cases ht : traceOf i with
            | nil => simp [isHit, ht] at hhi
            | cons hd tl =>
              cases hd with
              | none => simp [isHit, ht] at hhi
              | some v =>
                simp only [isHit, ht] at hhi
                have hv : v = val := of_decide_eq_true hhi
                subst hv
                simp only [ht, ITSimTree.run] at hri
                cases hr : (hitIT v).run tl with
                | none => rw [hr] at hri; cases hri
                | some res =>
                  rcases res with ⟨o', T', m'⟩
                  rw [hr] at hri
                  injection hri with e1
                  have ho : o' = outOf i := (Prod.mk.inj e1).1
                  subst ho
                  exact ⟨T', m', by simp [tailOf, ht, hr]⟩
        _ = 2 ^ w * itBudget r w h0 := sumFin_const _ _
    have hcomb : 2 ^ r * 2 ^ w * itBudget r w h0 + 2 ^ w * itBudget r w h0 =
        itBudget r w (h0 + 1) := by
      simp only [itBudget, Nat.pow_succ, Nat.mul_succ, Nat.pow_add]
      have hfactor : 2 ^ r * 2 ^ w * ((2 ^ r + 1) ^ h0 * 2 ^ (w * h0)) +
          2 ^ w * ((2 ^ r + 1) ^ h0 * 2 ^ (w * h0)) =
          (2 ^ r + 1) * (2 ^ w * ((2 ^ r + 1) ^ h0 * 2 ^ (w * h0))) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [hfactor]
      calc (2 ^ r + 1) * (2 ^ w * ((2 ^ r + 1) ^ h0 * 2 ^ (w * h0)))
          = (2 ^ r + 1) * ((2 ^ r + 1) ^ h0 * (2 ^ (w * h0) * 2 ^ w)) := by
            congr 1; rw [Nat.mul_comm (2 ^ w), Nat.mul_assoc]
        _ = ((2 ^ r + 1) ^ h0 * (2 ^ r + 1)) * (2 ^ (w * h0) * 2 ^ w) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ r + 1) ((2 ^ r + 1) ^ h0)]
    omega

/-- **Exact Address-Free Information-Transfer Entropy Theorem (ARBITRARY Memory `S`!)**:
    If an `ITSimTree w Out H` recovers `D` bits (`2^D` distinct outputs `outOf`), then for
    EVERY `r : Nat`:
      `D * 2^D ≤ ∑_{x : Fin (2^D)} ((r + w) * m_x + 2 * (T_x / 2^r + 1))`
    — ZERO dependence on memory size `S`, ZERO reals, ZERO logs! -/
theorem theorem_address_free_it_entropy_lb {w D H : Nat} {Out : Type} [DecidableEq Out]
    (r : Nat) (tr : ITSimTree w Out H)
    (traceOf : Fin (2 ^ D) → ITTrace w)
    (outOf : Fin (2 ^ D) → Out) (Tof mof : Fin (2 ^ D) → Nat)
    (hrun : ∀ x : Fin (2 ^ D), tr.run (traceOf x) = some (outOf x, Tof x, mof x))
    (hinj : ∀ x y : Fin (2 ^ D), outOf x = outOf y → x = y) :
    D * 2 ^ D ≤ sumFin (2 ^ D) (fun x => (r + w) * mof x + 2 * (Tof x / 2 ^ r + 1)) := by
  let L : Fin (2 ^ D) → Nat := fun x => (r + w) * mof x + 2 * (Tof x / 2 ^ r + 1)
  obtain ⟨M, hM⟩ := maxFin (2 ^ D) L
  let B0 := itBudget r w H
  have hB0pos : 0 < B0 := itBudget_pos r w H
  -- For every x, B0 * 2^(M - L x) ≤ 2^M * pathBudget r tr (traceOf x)
  have hpoint : ∀ x : Fin (2 ^ D), B0 * 2 ^ (M - L x) ≤ 2 ^ M * pathBudget r tr (traceOf x) := by
    intro x
    obtain ⟨hTH, hmT, hpb⟩ := pathBudget_exact r tr (traceOf x) (outOf x) (Tof x) (mof x) (hrun x)
    let q := Tof x / 2 ^ r + 1
    have hTq : Tof x ≤ q * 2 ^ r := by
      have hpos : 0 < 2 ^ r := pow2_pos r
      have hdiv := Nat.div_add_mod (Tof x) (2 ^ r)
      have hmod := Nat.mod_lt (Tof x) hpos
      have : (Tof x / 2 ^ r + 1) * 2 ^ r = 2 ^ r * (Tof x / 2 ^ r) + 2 ^ r := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      dsimp only [q]
      omega
    have hpow := theorem_pow_succ_le_pow2_mul r (Tof x) q hTq
    -- First show B0 ≤ 2^(L x) * pathBudget r tr (traceOf x)
    have hbase : B0 ≤ 2 ^ (L x) * pathBudget r tr (traceOf x) := by
      rw [hpb]
      have hB0eq : B0 = (2 ^ r + 1) ^ (Tof x) * ((2 ^ r + 1) ^ (H - Tof x) * 2 ^ (w * H)) := by
        simp only [B0, itBudget]
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hTH]
      have hLx : 2 ^ (L x) = 2 ^ (2 * q) * (2 ^ (r * mof x) * 2 ^ (w * mof x)) := by
        simp only [L]
        rw [Nat.pow_add, Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ (r * mof x) * 2 ^ (w * mof x))]
      have hRHS : 2 ^ (L x) * ((2 ^ r) ^ (Tof x - mof x) * (2 ^ r + 1) ^ (H - Tof x) * 2 ^ (w * (H - mof x))) =
          (2 ^ (2 * q) * (2 ^ r) ^ (Tof x)) * ((2 ^ r + 1) ^ (H - Tof x) * 2 ^ (w * H)) := by
        rw [hLx]
        have hr_comb : 2 ^ (r * mof x) * (2 ^ r) ^ (Tof x - mof x) = (2 ^ r) ^ (Tof x) := by
          rw [Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_of_le hmT]
        have hw_comb : 2 ^ (w * mof x) * 2 ^ (w * (H - mof x)) = 2 ^ (w * H) := by
          rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_trans hmT hTH)]
        calc (2 ^ (2 * q) * (2 ^ (r * mof x) * 2 ^ (w * mof x))) *
              ((2 ^ r) ^ (Tof x - mof x) * (2 ^ r + 1) ^ (H - Tof x) * 2 ^ (w * (H - mof x)))
            = 2 ^ (2 * q) * ((2 ^ (r * mof x) * (2 ^ r) ^ (Tof x - mof x)) *
                ((2 ^ r + 1) ^ (H - Tof x) * (2 ^ (w * mof x) * 2 ^ (w * (H - mof x))))) := by
              -- Pure AC rearrangement of Nat multiplication
              simp only [Nat.mul_assoc]
              congr 1
              rw [Nat.mul_left_comm (2 ^ (w * mof x)) ((2 ^ r) ^ (Tof x - mof x))]
              congr 1
              rw [Nat.mul_left_comm (2 ^ (w * mof x)) ((2 ^ r + 1) ^ (H - Tof x))]
          _ = 2 ^ (2 * q) * ((2 ^ r) ^ (Tof x) * ((2 ^ r + 1) ^ (H - Tof x) * 2 ^ (w * H))) := by
              rw [hr_comb, hw_comb]
          _ = (2 ^ (2 * q) * (2 ^ r) ^ (Tof x)) * ((2 ^ r + 1) ^ (H - Tof x) * 2 ^ (w * H)) :=
              (Nat.mul_assoc _ _ _).symm
      rw [hB0eq, hRHS]
      exact Nat.mul_le_mul_right _ hpow
    -- Multiply by 2^(M - L x)
    have hmul := Nat.mul_le_mul_right (2 ^ (M - L x)) hbase
    have hMsplit : 2 ^ (L x) * pathBudget r tr (traceOf x) * 2 ^ (M - L x) =
        2 ^ M * pathBudget r tr (traceOf x) := by
      rw [Nat.mul_comm (2 ^ (L x)), Nat.mul_assoc, ← Nat.pow_add,
          Nat.add_sub_of_le (hM x), Nat.mul_comm]
    rw [hMsplit] at hmul
    exact hmul
  have hsum := sumFin_le hpoint
  rw [sumFin_mul_left, sumFin_mul_left] at hsum
  have hbud := sumFin_pathBudget_le_itBudget r tr traceOf outOf Tof mof hrun hinj
  have hcomb : B0 * sumFin (2 ^ D) (fun x => 2 ^ (M - L x)) ≤ B0 * 2 ^ M := by
    calc B0 * sumFin (2 ^ D) (fun x => 2 ^ (M - L x))
        ≤ 2 ^ M * sumFin (2 ^ D) (fun x => pathBudget r tr (traceOf x)) := hsum
      _ ≤ 2 ^ M * B0 := Nat.mul_le_mul_left _ hbud
      _ = B0 * 2 ^ M := Nat.mul_comm _ _
  have hkraft := Nat.le_of_mul_le_mul_left hcomb hB0pos
  exact theorem_kraft_entropy_exact D M L hM hkraft


/-! ============================================================================
    PART 1 — Axis 1: Sub-Logarithmic Word-Width Regime (`w = o(log N)`)
             & Exact `w = Θ(log N)` Phase-Transition Threshold
    ============================================================================ -/

/-! ### Section 1A — Concrete `Add-SLP` Length Queries (`24B`) -/

inductive AddSLP where
  | one : AddSLP
  | add : AddSLP → AddSLP → AddSLP
  deriving Repr, DecidableEq

def evalAddSLP : AddSLP → Nat
  | .one => 1
  | .add a b => evalAddSLP a + evalAddSLP b

def addSLPSize : AddSLP → Nat
  | .one => 1
  | .add a b => 1 + addSLPSize a + addSLPSize b

/-- Constructive binary doubling-chain `Add-SLP` realizing `v + 1` for ANY `v < 2^m`. -/
def mkAddSLPOfNat : Nat → AddSLP
  | 0 => .one
  | n + 1 =>
      let rec go : Nat → Nat → AddSLP
        | 0, _ => .one
        | fuel + 1, k =>
            if k ≤ 1 then .one
            else if k % 2 = 0 then
              let half := go fuel (k / 2)
              .add half half
            else
              let half := go fuel (k / 2)
              .add (.add half half) .one
      go (n + 2) (n + 2)

theorem eval_mkAddSLPOfNat_go (fuel k : Nat) (h1 : 1 ≤ k) (hfuel : k ≤ fuel) :
    evalAddSLP (mkAddSLPOfNat.go fuel k) = k := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    simp only [mkAddSLPOfNat.go]
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceIte, evalAddSLP]; omega
    · simp only [hk1, ↓reduceIte]
      have hdiv_ge : 1 ≤ k / 2 := by omega
      have hdiv_le : k / 2 ≤ f := by omega
      by_cases hmod : k % 2 = 0
      · simp only [hmod, ↓reduceIte, evalAddSLP]
        rw [ih (k / 2) hdiv_ge hdiv_le]; omega
      · simp only [hmod, ↓reduceIte, evalAddSLP]
        rw [ih (k / 2) hdiv_ge hdiv_le]; omega

/-- Constructive `Add-SLP` length realization: EVERY target length `L ≥ 1` (hence all `2^m`
    lengths `{1, ..., 2^m}`) is realized by an `Add-SLP` (`24B`). -/
theorem theorem_addslp_realizes_all_pos_lengths (L : Nat) (hL : 1 ≤ L) :
    ∃ g : AddSLP, evalAddSLP g = L := by
  cases L with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact ⟨.one, rfl⟩
    | succ n' =>
      refine ⟨mkAddSLPOfNat (n' + 1), ?_⟩
      simp only [mkAddSLPOfNat]
      exact eval_mkAddSLPOfNat_go (n' + 2) (n' + 2) (by omega) (Nat.le_refl _)

theorem theorem_addslp_realizes_exp_lengths (m : Nat) (v : Fin (2 ^ m)) :
    ∃ g : AddSLP, evalAddSLP g = v.val + 1 :=
  theorem_addslp_realizes_all_pos_lengths (v.val + 1) (by omega)

/-- **Axis 1A (`Add-SLP` Sub-Logarithmic Word-Width LB — ALL `w ≥ 1`, Arbitrary Memory `S`!)**:
    Suppose an online `w`-bit cell-probe machine (with arbitrary memory `S` and arbitrary
    shared pointers!) answers `N` online `Add-SLP` length queries `q_0, ..., q_{N-1}`, where
    each query `i < N` is answered by an adaptive `w`-bit probe tree `tr i` of depth `t i`
    capable of distinguishing all `2^m` lengths `{1, ..., 2^m}` (e.g. `m = log₂ N` for
    polynomial lengths or `m = g` for exponential `Add-SLP` lengths).
    Then total cell probes `T_total = ∑_{i < N} t i` unconditionally satisfy:
      `N * m ≤ T_total * w`  (`T_total ≥ N * m / w = Ω(N * (log N) / w)`)! -/
theorem theorem_addslp_sublog_word_width_lb (N m w : Nat)
    (t : Fin N → Nat)
    (tr : (i : Fin N) → AdaptiveProbeTree w Nat (t i))
    (oracle : (i : Fin N) → Fin (2 ^ m) → Nat → Fin (2 ^ w))
    (hcorrect : ∀ (i : Fin N) (v : Fin (2 ^ m)),
      (tr i).eval (oracle i v) = v.val + 1) :
    N * m ≤ sumFin N t * w := by
  have hper : ∀ i : Fin N, m ≤ t i * w := by
    intro i
    have hinj : ∀ a b : Fin (2 ^ m),
        (tr i).eval (oracle i a) = (tr i).eval (oracle i b) → a = b := by
      intro a b hab
      rw [hcorrect i a, hcorrect i b] at hab
      exact Fin.ext (by omega)
    have hpow := theorem_adaptive_probe_tree_output_bound (tr i) (oracle i) hinj
    exact le_of_pow2_le hpow
  have hsum := sumFin_le hper
  rw [sumFin_const, sumFin_mul_right] at hsum
  exact hsum

/-! ### Section 1B — Concrete Thompson-$F$ `CanonPoint`, `FWord`, & `Pure-F+` `ANN`/`COMM` (`26G`) -/

def stripOnes : List Bool → List Bool
  | [] => []
  | b :: rest =>
    match stripOnes rest with
    | [] => if b then [] else [false]
    | r => b :: r

theorem canon_cons_false {stk : List Bool} (h : stripOnes stk = stk) :
    stripOnes (false :: stk) = false :: stk := by
  simp only [stripOnes, h]
  cases stk <;> rfl

theorem canon_of_cons_false {stk : List Bool}
    (h : stripOnes (false :: stk) = false :: stk) :
    stripOnes stk = stk := by
  simp only [stripOnes] at h
  cases hr : stripOnes stk with
  | nil => rw [hr] at h; injection h with _ htail
  | cons x xs => rw [hr] at h; injection h with _ htail

theorem canon_cons_true_of_ne_nil {stk : List Bool}
    (h : stripOnes stk = stk) (hne : stk ≠ []) :
    stripOnes (true :: stk) = true :: stk := by
  cases stk with
  | nil => exact absurd rfl hne
  | cons x xs =>
    change (match stripOnes (x :: xs) with | [] => [] | r => true :: r) = true :: x :: xs
    rw [h]

theorem canon_of_cons_true {stk : List Bool}
    (h : stripOnes (true :: stk) = true :: stk) :
    stk ≠ [] ∧ stripOnes stk = stk := by
  simp only [stripOnes] at h
  cases hr : stripOnes stk with
  | nil => rw [hr] at h; exact absurd h (by simp)
  | cons x xs =>
    rw [hr] at h
    injection h with _ htail
    refine ⟨?_, htail⟩
    intro hnil
    rw [hnil] at htail
    exact List.noConfusion htail

/-- Canonical dyadic stream point `(slot, stk)` representing `slot + 0.stk 1^∞`. -/
structure CanonPoint where
  slot : Nat
  stk  : List Bool
  hcan : stripOnes stk = stk
  deriving DecidableEq

theorem CanonPoint.ext {p q : CanonPoint} (hs : p.slot = q.slot) (hstk : p.stk = q.stk) :
    p = q := by
  cases p; cases q; simp only at hs hstk; subst hs; subst hstk; rfl

def evalStepFwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else
      ⟨s + 1, stk, hcan⟩

def evalStepBwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by intro hc; cases hc)⟩
    else
      ⟨s - 1, stk, hcan⟩

theorem evalStepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepFwd, h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by simp [evalStepFwd]

theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hcan : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hcan⟩ = ⟨m, rest, canon_of_cons_false hcan⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hcan : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hcan⟩ = ⟨m + 1, rest, (canon_of_cons_true hcan).2⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [evalStepFwd, h1, h2]

theorem evalStepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepBwd, h]

theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hcan⟩ = ⟨m, false :: stk, canon_cons_false hcan⟩ := by
  simp [evalStepBwd]

theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hcan : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

theorem evalStepBwd_evalStepFwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt, evalStepBwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepBwd_eq]
        · have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt1 (by omega : m + 1 < s + 1)]
      exact CanonPoint.ext (by simp) rfl

theorem evalStepFwd_evalStepBwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepBwd_lt hlt, evalStepFwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [evalStepBwd_gt1 hgt, evalStepFwd_gt (by omega : m < s - 1)]
        exact CanonPoint.ext (by simp; omega) rfl

structure FGen where
  m   : Nat
  inv : Bool
  deriving Repr, DecidableEq

def genPos (m : Nat) : FGen := ⟨m, false⟩
def genNeg (m : Nat) : FGen := ⟨m, true⟩

abbrev FWord := List FGen

def evalGen (g : FGen) (p : CanonPoint) : CanonPoint :=
  if g.inv then evalStepBwd g.m p else evalStepFwd g.m p

/-- Sequential word action: `evalWord (w1 ++ w2) p = evalWord w2 (evalWord w1 p)`. -/
def evalWord : FWord → CanonPoint → CanonPoint
  | [], p => p
  | g :: rest, p => evalWord rest (evalGen g p)

def invGen (g : FGen) : FGen := ⟨g.m, !g.inv⟩

def invWord : FWord → FWord
  | [] => []
  | g :: rest => invWord rest ++ [invGen g]

def liftWord (w : FWord) (k : Nat) : FWord :=
  w.map (fun g => ⟨g.m + k, g.inv⟩)

def commWord (u v : FWord) : FWord :=
  u ++ v ++ invWord u ++ invWord v

theorem evalWord_append (u v : FWord) (p : CanonPoint) :
    evalWord (u ++ v) p = evalWord v (evalWord u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons g rest ih => simp only [List.cons_append, evalWord, ih]

theorem evalGen_inv_right (g : FGen) (p : CanonPoint) :
    evalGen (invGen g) (evalGen g p) = p := by
  cases g with
  | mk m inv =>
    cases inv
    · simp only [evalGen, invGen, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact evalStepBwd_evalStepFwd m p
    · simp only [evalGen, invGen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact evalStepFwd_evalStepBwd m p

theorem evalGen_inv_left (g : FGen) (p : CanonPoint) :
    evalGen g (evalGen (invGen g) p) = p := by
  cases g with
  | mk m inv =>
    cases inv
    · simp only [evalGen, invGen, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact evalStepFwd_evalStepBwd m p
    · simp only [evalGen, invGen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact evalStepBwd_evalStepFwd m p

theorem evalWord_inv_right (w : FWord) (p : CanonPoint) :
    evalWord (invWord w) (evalWord w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g rest ih =>
    simp only [invWord, evalWord, evalWord_append]
    rw [ih (evalGen g p), evalGen_inv_right]

theorem evalWord_inv_left (w : FWord) (p : CanonPoint) :
    evalWord w (evalWord (invWord w) p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g rest ih =>
    simp only [invWord, evalWord, evalWord_append]
    rw [evalGen_inv_left, ih]

theorem evalWord_injective (w : FWord) {p q : CanonPoint}
    (h : evalWord w p = evalWord w q) : p = q := by
  have h1 := congrArg (evalWord (invWord w)) h
  rw [evalWord_inv_right, evalWord_inv_right] at h1
  exact h1

/-- Strictly positive `Pure-F+` predicate: every letter is `x_0` or `x_1` with `inv = false`. -/
def isPureFPlus (w : FWord) : Prop :=
  ∀ g, g ∈ w → (g = genPos 0 ∨ g = genPos 1)

def repGen (g : FGen) : Nat → FWord
  | 0 => []
  | n + 1 => g :: repGen g n

theorem evalGen_pos (m : Nat) (p : CanonPoint) : evalGen (genPos m) p = evalStepFwd m p := rfl

theorem evalWord_rep_x0_nil (n s : Nat) :
    evalWord (repGen (genPos 0) n) ⟨s, [], rfl⟩ = ⟨s + n, [], rfl⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [repGen, evalWord, evalGen_pos]
    cases s with
    | zero =>
      rw [evalStepFwd_eq_nil, ih 1]
      exact CanonPoint.ext (by simp; omega) rfl
    | succ s' =>
      rw [evalStepFwd_gt (Nat.zero_lt_succ s')]
      have h1 := ih (s' + 2)
      rw [show (⟨s'.succ + 1, [], rfl⟩ : CanonPoint) = ⟨s' + 2, [], rfl⟩ from rfl, h1]
      exact CanonPoint.ext (by simp; omega) rfl

theorem evalWord_rep_x1_nil (n s : Nat) (hs : 1 ≤ s) :
    evalWord (repGen (genPos 1) n) ⟨s, [], rfl⟩ = ⟨s + n, [], rfl⟩ := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [repGen, evalWord, evalGen_pos]
    by_cases hs1 : s = 1
    · subst hs1
      rw [evalStepFwd_eq_nil]
      have h1 := ih 2 (by omega)
      rw [show (⟨1 + 1, [], rfl⟩ : CanonPoint) = ⟨2, [], rfl⟩ from rfl, h1]
      exact CanonPoint.ext (by simp; omega) rfl
    · rw [evalStepFwd_gt (by omega : 1 < s), ih (s + 1) (by omega)]
      exact CanonPoint.ext (by simp; omega) rfl

/-- Exact 1-bit `ANN`/`COMM` target-equality test in `Pure-F+` (`26G`):
    comparing wire `w_sum = repGen (genPos 1) S` against target reference wire
    `w_T = repGen (genPos 0) T` at `(1, 1^∞)` annihilates (`=`) iff `S = T`! -/
theorem theorem_pure_fplus_ann_target_eq_iff (S T : Nat) :
    (isPureFPlus (repGen (genPos 1) S) ∧ isPureFPlus (repGen (genPos 0) T)) ∧
    (evalWord (repGen (genPos 1) S) ⟨1, [], rfl⟩ = evalWord (repGen (genPos 0) T) ⟨1, [], rfl⟩ ↔
      S = T) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g hg
    induction S with
    | zero => simp [repGen] at hg
    | succ k ih =>
      rcases List.mem_cons.1 hg with rfl | hrest
      · right; rfl
      · exact ih hrest
  · intro g hg
    induction T with
    | zero => simp [repGen] at hg
    | succ k ih =>
      rcases List.mem_cons.1 hg with rfl | hrest
      · left; rfl
      · exact ih hrest
  · rw [evalWord_rep_x1_nil S 1 (Nat.le_refl 1), evalWord_rep_x0_nil T 1]
    constructor
    · intro h
      have hs := congrArg CanonPoint.slot h
      simp only at hs
      omega
    · intro h; subst h; rfl

/-! ### Section 1C — Address-Free Multi-Scale Dyadic IT Lower Bound & `theorem_sublog_word_width_superlinear_lb` -/

/-- Abstract `2^k`-epoch dynamic cell-probe system over `d`-bit epochs and `w`-bit words
    (with ARBITRARY memory size `S` and arbitrary shared pointers!):
    At every dyadic internal node `v = (l, b)` (`l < k`, `b < 2^(k - 1 - l)`):
    - Conditioning on all inputs outside `L(l, b)` (`ctx : Fin (2^(d * (2^k - 2^l)))`),
      the right subtree `R(l, b)` is simulated by an address-free `ITSimTree w Out H`
      that uniquely recovers the `d * 2^l` bits of `L(l, b)` (e.g., `Pure-F+` `BRG_k`
      1-bit `ANN`/`COMM` target-equality queries (`d = 1`) or `Add-SLP` / slot-readout (`d`)).
    - Disjoint LCA charging: for every full input `x`, `∑_v m_v(x) ≤ T_reads(x)`.
    - Ancestor read-count charging: for every full input `x`, `∑_v T_R(v, x) ≤ k * T_reads(x)`. -/
structure DyadicAddressFreeSystem (k d w : Nat) where
  totalReads : Fin (2 ^ (d * 2 ^ k)) → Nat
  -- Per dyadic level `l < k`, average-case node-level IT reads and total R(v) reads:
  -- Specifically, `mNode l b x` = IT-hits at node `(l, b)` on input `x`,
  -- `rNode l b x` = reads in `R(l, b)` on input `x`.
  mNode : (l : Fin k) → Fin (2 ^ (k - 1 - l.val)) → Fin (2 ^ (d * 2 ^ k)) → Nat
  rNode : (l : Fin k) → Fin (2 ^ (k - 1 - l.val)) → Fin (2 ^ (d * 2 ^ k)) → Nat
  -- Exact disjoint LCA charging across all 2^k - 1 internal nodes:
  hDisjointLCA : ∀ x : Fin (2 ^ (d * 2 ^ k)),
    sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => mNode l b x)) ≤ totalReads x
  -- Exact ancestor charging: every read in [0, 2^k) lies in R(l, b) for at most k ancestors (l, b):
  hAncestorReads : ∀ x : Fin (2 ^ (d * 2 ^ k)),
    sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => rNode l b x)) ≤ k * totalReads x
  -- Node-level address-free IT entropy bound (supplied directly by `theorem_address_free_it_entropy_lb`
  -- summed over all contexts outside L(l, b)!):
  hNodeEntropy : ∀ (r : Nat) (l : Fin k) (b : Fin (2 ^ (k - 1 - l.val))),
    (d * 2 ^ l.val) * 2 ^ (d * 2 ^ k) ≤
      sumFin (2 ^ (d * 2 ^ k)) (fun x => (r + w) * mNode l b x + 2 * (rNode l b x / 2 ^ r + 1))

/-- Pure-`Nat` helper: `∑_{i < n} (f i / B) ≤ (∑_{i < n} f i) / B`. -/
theorem sumFin_div_le {n : Nat} (B : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => f i / B) ≤ sumFin n f / B := by
  by_cases hB : B = 0
  · subst hB; simp [sumFin_const]
  · have hBpos : 0 < B := by omega
    induction n with
    | zero => simp [sumFin]
    | succ m ih =>
      simp only [sumFin]
      have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hadd : ∀ a b, a / B + b / B ≤ (a + b) / B := by
        intro a b
        have ha := Nat.div_add_mod a B
        have hb := Nat.div_add_mod b B
        have hmul : B * (a / B + b / B) ≤ a + b := by
          rw [Nat.mul_add]; omega
        exact (Nat.le_div_iff_mul_le hBpos).2 (by rw [Nat.mul_comm]; exact hmul)
      exact Nat.le_trans (Nat.add_le_add_right h1 _) (hadd _ _)

/-- Exact sum of node counts across all `k` levels of a height-`k` dyadic tree:
    `∑_{l < k} 2^(k - 1 - l) = 2^k - 1 ≤ 2^k`. -/
theorem sumFin_dyadic_nodes_le (k : Nat) :
    sumFin k (fun l => 2 ^ (k - 1 - l.val)) ≤ 2 ^ k := by
  induction k with
  | zero => simp [sumFin]
  | succ m ih =>
    -- Split off l = 0 or re-index via sumNat!
    have hsum : ∀ n, sumFin n (fun l => 2 ^ (n - 1 - l.val)) + 1 = 2 ^ n := by
      intro n
      induction n with
      | zero => simp [sumFin]
      | succ r ihr =>
        simp only [sumFin]
        have hlast : r + 1 - 1 - r = 0 := by omega
        rw [hlast, Nat.pow_zero]
        have hshift : sumFin r (fun i => 2 ^ (r + 1 - 1 - i.val)) =
            2 * sumFin r (fun i => 2 ^ (r - 1 - i.val)) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro i
          have hexp : r + 1 - 1 - i.val = (r - 1 - i.val) + 1 := by have := i.isLt; omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm]
        rw [hshift, Nat.pow_succ]
        omega
    have := hsum (m + 1)
    omega

/-- Exact dyadic information sum across all `k` levels:
    `∑_{l < k} 2^(k - 1 - l) * (d * 2^l) = k * d * 2^(k - 1)` (for `k ≥ 1`). -/
theorem sumFin_dyadic_info_exact (k d : Nat) (hk : 1 ≤ k) :
    sumFin k (fun l => 2 ^ (k - 1 - l.val) * (d * 2 ^ l.val)) = k * d * 2 ^ (k - 1) := by
  have hterm : ∀ l : Fin k, 2 ^ (k - 1 - l.val) * (d * 2 ^ l.val) = d * 2 ^ (k - 1) := by
    intro l
    have hle : l.val ≤ k - 1 := by have := l.isLt; omega
    calc 2 ^ (k - 1 - l.val) * (d * 2 ^ l.val)
        = d * (2 ^ (k - 1 - l.val) * 2 ^ l.val) := by
          rw [Nat.mul_comm (2 ^ (k - 1 - l.val)), Nat.mul_assoc, Nat.mul_comm (2 ^ l.val)]
      _ = d * 2 ^ (k - 1 - l.val + l.val) := by rw [← Nat.pow_add]
      _ = d * 2 ^ (k - 1) := by rw [Nat.sub_add_cancel hle]
  rw [sumFin_congr hterm, sumFin_const, Nat.mul_assoc]

/-- **Address-Free Dyadic Word-Width Lower Bound (`S` COMPLETELY ARBITRARY!)**:
    For ANY `DyadicAddressFreeSystem k d w` (`k ≥ 1`) and ANY `r : Nat` with `2 * k ≤ 2 ^ r`
    (i.e. `r = ⌈log₂(2k)⌉ = O(log log N)`), there exists a worst-case input `x*` satisfying:
      `k * d * 2^(k - 1) ≤ (w + r + 1) * totalReads x* + 2 * 2^k`! -/
theorem theorem_dyadic_address_free_word_width_lb {k d w : Nat} (hk : 1 ≤ k)
    (sys : DyadicAddressFreeSystem k d w)
    (r : Nat) (hr : 2 * k ≤ 2 ^ r) :
    ∃ x : Fin (2 ^ (d * 2 ^ k)),
      k * d * 2 ^ (k - 1) ≤ (w + r + 1) * sys.totalReads x + 2 * 2 ^ k := by
  let U := 2 ^ (d * 2 ^ k)
  have hUpos : 0 < U := pow2_pos _
  -- Sum hNodeEntropy over all l < k and b < 2^(k - 1 - l)
  have hLHS : (k * d * 2 ^ (k - 1)) * U ≤
      sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b =>
        sumFin U (fun x => (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1)))) := by
    have hinner : ∀ l : Fin k,
        (2 ^ (k - 1 - l.val) * (d * 2 ^ l.val)) * U ≤
        sumFin (2 ^ (k - 1 - l.val)) (fun b =>
          sumFin U (fun x => (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1))) := by
      intro l
      calc (2 ^ (k - 1 - l.val) * (d * 2 ^ l.val)) * U
          = 2 ^ (k - 1 - l.val) * ((d * 2 ^ l.val) * U) := Nat.mul_assoc _ _ _
        _ = sumFin (2 ^ (k - 1 - l.val)) (fun _ => (d * 2 ^ l.val) * U) := (sumFin_const _ _).symm
        _ ≤ _ := sumFin_le (fun b => sys.hNodeEntropy r l b)
    calc (k * d * 2 ^ (k - 1)) * U
        = sumFin k (fun l => 2 ^ (k - 1 - l.val) * (d * 2 ^ l.val)) * U := by
            rw [sumFin_dyadic_info_exact k d hk]
      _ = sumFin k (fun l => (2 ^ (k - 1 - l.val) * (d * 2 ^ l.val)) * U) :=
            (sumFin_mul_right _ _).symm
      _ ≤ _ := sumFin_le hinner
  -- Swap sums so x is on the outside!
  have hswap : sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b =>
        sumFin U (fun x => (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1)))) =
      sumFin U (fun x => sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b =>
        (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1)))) := by
    have h1 : ∀ l : Fin k,
        sumFin (2 ^ (k - 1 - l.val)) (fun b =>
          sumFin U (fun x => (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1))) =
        sumFin U (fun x => sumFin (2 ^ (k - 1 - l.val)) (fun b =>
          (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1))) :=
      fun l => sumFin_swap _
    rw [sumFin_congr h1, sumFin_swap]
  rw [hswap] at hLHS
  -- Bound the inner sum for each x
  have hperX : ∀ x : Fin U,
      sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b =>
        (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1))) ≤
      (w + r + 1) * sys.totalReads x + 2 * 2 ^ k := by
    intro x
    have hsplit : ∀ l : Fin k,
        sumFin (2 ^ (k - 1 - l.val)) (fun b =>
          (r + w) * sys.mNode l b x + 2 * (sys.rNode l b x / 2 ^ r + 1)) =
        (r + w) * sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.mNode l b x) +
        (2 * sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x / 2 ^ r) +
         2 * 2 ^ (k - 1 - l.val)) := by
      intro l
      rw [sumFin_add, sumFin_mul_left]
      congr 1
      have h2 : ∀ b, 2 * (sys.rNode l b x / 2 ^ r + 1) = 2 * (sys.rNode l b x / 2 ^ r) + 2 := by
        intro b; omega
      rw [sumFin_congr h2, sumFin_add, sumFin_mul_left, sumFin_const, Nat.mul_comm (2 ^ (k - 1 - l.val)) 2]
    rw [sumFin_congr hsplit, sumFin_add, sumFin_mul_left, sumFin_add, sumFin_mul_left, sumFin_mul_left]
    have hM := Nat.mul_le_mul_left (r + w) (sys.hDisjointLCA x)
    have hN := Nat.mul_le_mul_left 2 (sumFin_dyadic_nodes_le k)
    have hRdiv : sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x / 2 ^ r)) ≤
        (k * sys.totalReads x) / 2 ^ r := by
      have hstep1 : sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x / 2 ^ r)) ≤
          sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x) / 2 ^ r) :=
        sumFin_le (fun l => sumFin_div_le (2 ^ r) _)
      have hstep2 : sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x) / 2 ^ r) ≤
          sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x)) / 2 ^ r :=
        sumFin_div_le (2 ^ r) _
      have hstep3 : sumFin k (fun l => sumFin (2 ^ (k - 1 - l.val)) (fun b => sys.rNode l b x)) / 2 ^ r ≤
          (k * sys.totalReads x) / 2 ^ r := Nat.div_le_div_right (sys.hAncestorReads x)
      exact Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)
    have h2R : 2 * ((k * sys.totalReads x) / 2 ^ r) ≤ sys.totalReads x := by
      have hpos : 0 < 2 ^ r := pow2_pos r
      have hmul : 2 ^ r * ((k * sys.totalReads x) / 2 ^ r) ≤ k * sys.totalReads x :=
        Nat.mul_div_le _ _
      have h2k : (2 * k) * ((k * sys.totalReads x) / 2 ^ r) ≤ 2 ^ r * ((k * sys.totalReads x) / 2 ^ r) :=
        Nat.mul_le_mul_right _ hr
      have hkpos : 0 < k := by omega
      have hcomb : k * (2 * ((k * sys.totalReads x) / 2 ^ r)) ≤ k * sys.totalReads x := by
        have hre : k * (2 * ((k * sys.totalReads x) / 2 ^ r)) =
            (2 * k) * ((k * sys.totalReads x) / 2 ^ r) := by
          rw [← Nat.mul_assoc, Nat.mul_comm k 2]
        rw [hre]
        exact Nat.le_trans h2k hmul
      exact Nat.le_of_mul_le_mul_left hcomb hkpos
    have h2R' := Nat.le_trans (Nat.mul_le_mul_left 2 hRdiv) h2R
    have hwr : (w + r + 1) * sys.totalReads x = (r + w) * sys.totalReads x + sys.totalReads x := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm w r]
    omega
  have hRHS := sumFin_le hperX
  have htotal : U * (k * d * 2 ^ (k - 1)) ≤
      sumFin U (fun x => (w + r + 1) * sys.totalReads x + 2 * 2 ^ k) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans hLHS hRHS
  exact sumFin_exists_ge_avg hUpos
    (fun x => (w + r + 1) * sys.totalReads x + 2 * 2 ^ k) (k * d * 2 ^ (k - 1)) htotal

/-- **HEADLINE THEOREM #1 (`theorem_sublog_word_width_superlinear_lb`)**:
    Unified unconditional super-linear lower bound in the sub-logarithmic word-width regime
    (`w = o(log N)`), even WITH arbitrary memory size `S` and arbitrary shared pointers:
    1. **Online `Pure-F+` `BRG_k` 1-bit `ANN`/`COMM` target-equality queries (`d = 1`, `N = 2^k`)**:
       For ANY `k ≥ 5` and ANY `r` with `2 * k ≤ 2 ^ r` (`r = O(log log N)`):
       - There exists a worst-case input `x*` forcing
         `(k - 4) * 2^k ≤ 2 * (w + r + 1) * totalReads x*` (`Ω(N · (log N) / (w + log log N))`);
       - Whenever `r + 1 ≤ w` (i.e. `log log N ≲ w = o(log N)`), `(k - 4) * 2^k ≤ 4 * w * totalReads x*`
         (exact **`Ω(N · (log N) / w)`**!);
       - For ANY target linear multiplier `C : Nat`, whenever `2 * C * (w + r + 1) < k - 4`
         (which holds automatically for EVERY sub-logarithmic `w = o(log N)`, including
         constant-word `w = O(1)` and `w = O(log log N)` hardware!), total probes STRICTLY
         exceed `C * 2^k` (**strictly super-linear `ω(N)`!**).
    2. **Online `Add-SLP` length queries (`m = k = log₂ N` bits per query, `24B`)**:
       For ALL `w ≥ 1` (down to `w = 1`, ZERO `log log N` loss!) and arbitrary memory `S`:
       `N * k ≤ T_total * w` (**exact `Ω(N · (log N) / w)`**), hence strictly exceeding
       `C * N` whenever `C * w < k`! -/
theorem theorem_sublog_word_width_superlinear_lb {k w : Nat} (hk : 5 ≤ k)
    (sys : DyadicAddressFreeSystem k 1 w)
    (r : Nat) (hr : 2 * k ≤ 2 ^ r)
    (C : Nat) (hsublog : 2 * C * (w + r + 1) < k - 4) :
    (∃ x : Fin (2 ^ (1 * 2 ^ k)),
      (k - 4) * 2 ^ k ≤ 2 * (w + r + 1) * sys.totalReads x ∧
      (r + 1 ≤ w → (k - 4) * 2 ^ k ≤ 4 * w * sys.totalReads x) ∧
      C * 2 ^ k < sys.totalReads x) ∧
    (∀ (N : Nat) (t : Fin N → Nat)
       (tr : (i : Fin N) → AdaptiveProbeTree w Nat (t i))
       (oracle : (i : Fin N) → Fin (2 ^ k) → Nat → Fin (2 ^ w)),
      (∀ i v, (tr i).eval (oracle i v) = v.val + 1) →
      N * k ≤ sumFin N t * w ∧ (0 < N → C * w < k → C * N < sumFin N t)) := by
  constructor
  · obtain ⟨x, hx⟩ := theorem_dyadic_address_free_word_width_lb (by omega : 1 ≤ k) sys r hr
    refine ⟨x, ?_, ?_, ?_⟩
    · have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : k * 1 * 2 ^ (k - 1) = k * 2 ^ (k - 1) := by rw [Nat.mul_one]
      rw [hmul] at hx
      have h2x : 2 * (k * 2 ^ (k - 1)) ≤ 2 * ((w + r + 1) * sys.totalReads x + 2 * 2 ^ k) :=
        Nat.mul_le_mul_left 2 hx
      have hlhs : 2 * (k * 2 ^ (k - 1)) = k * 2 ^ k := by
        rw [h2k, Nat.mul_comm 2 (k * 2 ^ (k - 1)), Nat.mul_assoc, Nat.mul_comm (2 ^ (k - 1)) 2]
      have hrhs : 2 * ((w + r + 1) * sys.totalReads x + 2 * 2 ^ k) =
          2 * (w + r + 1) * sys.totalReads x + 4 * 2 ^ k := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have hsub : (k - 4) * 2 ^ k + 4 * 2 ^ k = k * 2 ^ k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    · intro hrw
      have hmain : (k - 4) * 2 ^ k ≤ 2 * (w + r + 1) * sys.totalReads x := by
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [Nat.mul_one] at hx
        have h2x := Nat.mul_le_mul_left 2 hx
        have hlhs : 2 * (k * 2 ^ (k - 1)) = k * 2 ^ k := by
          rw [h2k, Nat.mul_comm 2 (k * 2 ^ (k - 1)), Nat.mul_assoc, Nat.mul_comm (2 ^ (k - 1)) 2]
        have hrhs : 2 * ((w + r + 1) * sys.totalReads x + 2 * 2 ^ k) =
            2 * (w + r + 1) * sys.totalReads x + 4 * 2 ^ k := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
        have hsub : (k - 4) * 2 ^ k + 4 * 2 ^ k = k * 2 ^ k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have h4w : 2 * (w + r + 1) * sys.totalReads x ≤ 4 * w * sys.totalReads x :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans hmain h4w
    · have hmain : (k - 4) * 2 ^ k ≤ 2 * (w + r + 1) * sys.totalReads x := by
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [Nat.mul_one] at hx
        have h2x := Nat.mul_le_mul_left 2 hx
        have hlhs : 2 * (k * 2 ^ (k - 1)) = k * 2 ^ k := by
          rw [h2k, Nat.mul_comm 2 (k * 2 ^ (k - 1)), Nat.mul_assoc, Nat.mul_comm (2 ^ (k - 1)) 2]
        have hrhs : 2 * ((w + r + 1) * sys.totalReads x + 2 * 2 ^ k) =
            2 * (w + r + 1) * sys.totalReads x + 4 * 2 ^ k := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
        have hsub : (k - 4) * 2 ^ k + 4 * 2 ^ k = k * 2 ^ k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hpos : 0 < 2 ^ k := pow2_pos k
      have hlt : 2 * (w + r + 1) * (C * 2 ^ k) < (k - 4) * 2 ^ k := by
        have hre : 2 * (w + r + 1) * (C * 2 ^ k) = (2 * C * (w + r + 1)) * 2 ^ k := by
          calc 2 * (w + r + 1) * (C * 2 ^ k)
              = (2 * (w + r + 1) * C) * 2 ^ k := (Nat.mul_assoc _ _ _).symm
            _ = (2 * C * (w + r + 1)) * 2 ^ k := by
                congr 1
                rw [Nat.mul_assoc, Nat.mul_comm (w + r + 1) C, ← Nat.mul_assoc]
        rw [hre]
        exact Nat.mul_lt_mul_of_pos_right hsublog hpos
      have hlt2 : 2 * (w + r + 1) * (C * 2 ^ k) < 2 * (w + r + 1) * sys.totalReads x :=
        Nat.lt_of_lt_of_le hlt hmain
      have hfactor_pos : 0 < 2 * (w + r + 1) := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt2
  · intro N t tr oracle hcorr
    have hlb := theorem_addslp_sublog_word_width_lb N k w t tr oracle hcorr
    refine ⟨hlb, ?_⟩
    intro hNpos hCwk
    have hlt : (C * w) * N < k * N := Nat.mul_lt_mul_of_pos_right hCwk hNpos
    have hlt2 : w * (C * N) < w * sumFin N t := by
      have hre1 : w * (C * N) = (C * w) * N := by
        rw [← Nat.mul_assoc, Nat.mul_comm w C]
      have hre2 : w * sumFin N t = sumFin N t * w := Nat.mul_comm _ _
      have hre3 : k * N = N * k := Nat.mul_comm _ _
      rw [hre1, hre2]
      exact Nat.lt_of_lt_of_le (by rw [← hre3]; exact hlt) hlb
    exact Nat.lt_of_mul_lt_mul_left hlt2

/-! ### Section 1D — Exact Phase-Transition Threshold at `w = Θ(log N)` -/

/-- Single-word `w`-bit RAM table for `N` items when `w ≥ k + 1` (`2^w > 2^k = N`):
    stores each `Add-SLP` length `≤ N` (or prefix sum `≤ N`) in ONE `w`-bit word,
    answering every query in `1` cell probe (`N` total probes = `O(N)`!). -/
def singleWordQueryTree {w : Nat} : AdaptiveProbeTree w Nat 1 :=
  AdaptiveProbeTree.probe (fun val => AdaptiveProbeTree.leaf (val.val + 1))

theorem singleWordQueryTree_exact {k w : Nat} (hw : k ≤ w) (v : Fin (2 ^ k)) :
    singleWordQueryTree.eval (fun _ => ⟨v.val, Nat.lt_of_lt_of_le v.isLt (pow2_le_of_le hw)⟩) =
      v.val + 1 := rfl

/-- **Exact Phase-Transition Threshold at `w = Θ(log N)` (`theorem_word_width_phase_transition_logN`)**:
    - **Sub-logarithmic side (`w < k`, i.e., `w = o(log N)`)**:
      Answering `N` online `k`-bit `Add-SLP` length queries forces `N * k ≤ T_total * w`
      (strictly `> N` probes for `w < k`, and strictly `ω(N)` for all `w = o(log N)`).
    - **Logarithmic threshold (`w ≥ k`, i.e., `w = Θ(log N)`)**:
      Constructively, `singleWordQueryTree` (depth `1`!) answers all `N` queries in
      EXACT `N` total cell probes (`1` probe per query = `O(N)`), and holds full `N`-element
      parent/rank Union-Find headers (`2^w ≥ 2^k = N`) in `1` word per node (`O(N α(N))` DSU)! -/
theorem theorem_word_width_phase_transition_logN (k N : Nat) (hN : 0 < N) :
    -- (1) Below threshold (`w < k`): strictly > N probes unconditionally!
    (∀ (w : Nat), w < k → ∀ (t : Fin N → Nat)
       (tr : (i : Fin N) → AdaptiveProbeTree w Nat (t i))
       (oracle : (i : Fin N) → Fin (2 ^ k) → Nat → Fin (2 ^ w)),
      (∀ i v, (tr i).eval (oracle i v) = v.val + 1) →
      N < sumFin N t) ∧
    -- (2) At threshold (`w ≥ k`): exact `1` probe/query (`N` total = `O(N)`)!
    (∀ (w : Nat), k ≤ w →
      ∃ (t : Fin N → Nat) (tr : (i : Fin N) → AdaptiveProbeTree w Nat (t i))
        (oracle : (i : Fin N) → Fin (2 ^ k) → Nat → Fin (2 ^ w)),
        sumFin N t = N ∧ ∀ i v, (tr i).eval (oracle i v) = v.val + 1) := by
  constructor
  · intro w hw t tr oracle hcorr
    have hlb := theorem_addslp_sublog_word_width_lb N k w t tr oracle hcorr
    have hlt : N * w < N * k := Nat.mul_lt_mul_of_pos_left hw hN
    have hlt2 : N * w < sumFin N t * w := Nat.lt_of_lt_of_le hlt hlb
    have hwpos : 0 < w := by
      by_cases h0 : w = 0
      · subst h0; simp at hlt2
      · omega
    exact Nat.lt_of_mul_lt_mul_right hlt2
  · intro w hw
    refine ⟨fun _ => 1, fun _ => singleWordQueryTree,
      fun _ v _ => ⟨v.val, Nat.lt_of_lt_of_le v.isLt (pow2_le_of_le hw)⟩, ?_, ?_⟩
    · rw [sumFin_const, Nat.mul_one]
    · intro _ v; rfl


/-! ============================================================================
    PART 2 — Axis 2: Bounded-Pass Streaming / Narrow-Cut Online BK Lower Bounds
             (`B`-Edge Cut, `p` Passes, `Pure-F+` `INDEX_k` / `EQ_k` / Commutator `DISJ_k`)
    ============================================================================ -/

/-! ### Section 2A — Strictly Positive `Pure-F+` `EQ_k` & `INDEX_k` (`{x_0, x_1}` Only!) -/

/-- Strictly positive `Pure-F+` encoding of a `k`-bit string `x : Fin k → Bool` using ONLY
    `{x_0, x_1}` (ZERO inverses!): at step `j`, emit `x_0`, then `x_1` iff `x_j = true`. -/
def pureFPlusBitEnc : {k : Nat} → (Fin k → Bool) → FWord
  | 0, _ => []
  | k + 1, x =>
      let rest := pureFPlusBitEnc (fun i : Fin k => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
      let step := if x ⟨0, Nat.zero_lt_succ k⟩ then [genPos 0, genPos 1] else [genPos 0]
      step ++ rest

theorem pureFPlusBitEnc_isPureFPlus :
    ∀ {k : Nat} (x : Fin k → Bool), isPureFPlus (pureFPlusBitEnc x)
  | 0, _, _, hg => by simp [pureFPlusBitEnc] at hg
  | k + 1, x, g, hg => by
    simp only [pureFPlusBitEnc] at hg
    rcases List.mem_append.1 hg with hstep | hrest
    · cases hx : x ⟨0, Nat.zero_lt_succ k⟩
      · rw [hx] at hstep; simp at hstep; left; exact hstep
      · rw [hx] at hstep; simp at hstep; exact hstep
    · exact pureFPlusBitEnc_isPureFPlus _ g hrest

def repFalse : Nat → List Bool
  | 0 => []
  | n + 1 => false :: repFalse n

theorem stripOnes_repFalse (n : Nat) : stripOnes (repFalse n) = repFalse n := by
  induction n with
  | zero => rfl
  | succ m ih => exact canon_cons_false ih

def probePoint (i : Nat) : CanonPoint := ⟨0, repFalse i, stripOnes_repFalse i⟩

theorem evalWord_pureFPlusBitEnc_ge1 :
    ∀ {k : Nat} (x : Fin k → Bool) (s : Nat), 1 ≤ s →
      evalWord (pureFPlusBitEnc x) ⟨s, [], rfl⟩ =
        ⟨s + k + sumFin k (fun i => if x i then 1 else 0), [], rfl⟩
  | 0, _, s, _ => by simp [pureFPlusBitEnc, evalWord, sumFin]
  | k + 1, x, s, hs => by
    let x' : Fin k → Bool := fun i => x ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    simp only [pureFPlusBitEnc, evalWord_append]
    have hsum_split : sumFin (k + 1) (fun i => if x i then 1 else 0) =
        (if x ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + sumFin k (fun i => if x' i then 1 else 0) := by
      have h1 := sumFin_add_split 1 k (fun i => if x ⟨i.val, by have := i.isLt; omega⟩ then 1 else 0)
      have hcast : sumFin (k + 1) (fun i => if x i then 1 else 0) =
          sumFin (1 + k) (fun i => if x ⟨i.val, by have := i.isLt; omega⟩ then 1 else 0) :=
        sumFin_eq_cast (by omega) _
      rw [hcast, h1]
      simp only [sumFin, Nat.zero_add]
      congr 1
      apply sumFin_congr; intro i
      simp only [x', Nat.add_comm 1 i.val]
    cases hx0 : x ⟨0, Nat.zero_lt_succ k⟩
    · simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
      rw [evalStepFwd_gt (by omega : 0 < s)]
      rw [evalWord_pureFPlusBitEnc_ge1 x' (s + 1) (by omega)]
      refine CanonPoint.ext ?_ rfl
      simp only [hsum_split, hx0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    · simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
      rw [evalStepFwd_gt (by omega : 0 < s), evalStepFwd_gt (by omega : 1 < s + 1)]
      rw [evalWord_pureFPlusBitEnc_ge1 x' (s + 2) (by omega)]
      refine CanonPoint.ext ?_ rfl
      simp only [hsum_split, hx0, ↓reduceIte]
      omega

/-- Exact suffix-sum evaluation of `pureFPlusBitEnc x` at `probePoint i` (`i ≤ k`):
    `slot(evalWord (pureFPlusBitEnc x) (probePoint i)) = (k - i) + ∑_{j=i}^{k-1} x_j`. -/
theorem evalWord_pureFPlusBitEnc_probe :
    ∀ {k : Nat} (x : Fin k → Bool) (i : Nat), i ≤ k →
      evalWord (pureFPlusBitEnc x) (probePoint i) =
        ⟨(k - i) + sumFin (k - i) (fun j => if x ⟨i + j.val, by have := j.isLt; omega⟩ then 1 else 0),
         [], rfl⟩
  | 0, _, i, hi => by
    have h0 : i = 0 := by omega
    subst h0
    simp [pureFPlusBitEnc, probePoint, repFalse, evalWord, sumFin]
  | k + 1, x, i, hi => by
    let x' : Fin k → Bool := fun j => x ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
    cases i with
    | zero =>
      simp only [pureFPlusBitEnc, probePoint, repFalse, evalWord_append]
      have hsum_split : sumFin (k + 1) (fun j => if x ⟨0 + j.val, by have := j.isLt; omega⟩ then 1 else 0) =
          (if x ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + sumFin k (fun j => if x' j then 1 else 0) := by
        have h1 := sumFin_add_split 1 k (fun j => if x ⟨j.val, by have := j.isLt; omega⟩ then 1 else 0)
        have hcast : sumFin (k + 1) (fun j => if x ⟨0 + j.val, by have := j.isLt; omega⟩ then 1 else 0) =
            sumFin (1 + k) (fun j => if x ⟨j.val, by have := j.isLt; omega⟩ then 1 else 0) := by
          rw [sumFin_eq_cast (by omega : k + 1 = 1 + k)]
          apply sumFin_congr; intro j; simp only [Nat.zero_add]
        rw [hcast, h1]
        simp only [sumFin, Nat.zero_add]
        congr 1
        apply sumFin_congr; intro j
        simp only [x', Nat.add_comm 1 j.val]
      cases hx0 : x ⟨0, Nat.zero_lt_succ k⟩
      · simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
        rw [evalStepFwd_eq_nil, evalWord_pureFPlusBitEnc_ge1 x' 1 (Nat.le_refl 1)]
        refine CanonPoint.ext ?_ rfl
        simp only [Nat.sub_zero]
        rw [hsum_split, hx0]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
      · simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
        rw [evalStepFwd_eq_nil, evalStepFwd_eq_nil, evalWord_pureFPlusBitEnc_ge1 x' 2 (by omega)]
        refine CanonPoint.ext ?_ rfl
        simp only [Nat.sub_zero]
        rw [hsum_split, hx0]
        simp only [↓reduceIte]
        omega
    | succ i' =>
      simp only [pureFPlusBitEnc, probePoint, repFalse, evalWord_append]
      cases hx0 : x ⟨0, Nat.zero_lt_succ k⟩
      · simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
        rw [evalStepFwd_eq_false]
        have hrec := evalWord_pureFPlusBitEnc_probe x' i' (by omega)
        change evalWord (pureFPlusBitEnc x') (probePoint i') = _
        rw [hrec]
        refine CanonPoint.ext ?_ rfl
        have hsub : k - i' = k + 1 - (i' + 1) := by omega
        have hsum_eq : sumFin (k - i') (fun j => if x' ⟨i' + j.val, by have := j.isLt; omega⟩ then 1 else 0) =
            sumFin (k + 1 - (i' + 1)) (fun j => if x ⟨i' + 1 + j.val, by have := j.isLt; omega⟩ then 1 else 0) := by
          rw [sumFin_eq_cast hsub]
          apply sumFin_congr; intro j
          simp only [x']
          have hidx : (⟨i' + j.val + 1, by have := j.isLt; omega⟩ : Fin (k + 1)) =
              ⟨i' + 1 + j.val, by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
          simp only [hidx]
        simp only [hsub, hsum_eq]
      · simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
        rw [evalStepFwd_eq_false, evalStepFwd_lt (by omega : 0 < 1)]
        have hrec := evalWord_pureFPlusBitEnc_probe x' i' (by omega)
        change evalWord (pureFPlusBitEnc x') (probePoint i') = _
        rw [hrec]
        refine CanonPoint.ext ?_ rfl
        have hsub : k - i' = k + 1 - (i' + 1) := by omega
        have hsum_eq : sumFin (k - i') (fun j => if x' ⟨i' + j.val, by have := j.isLt; omega⟩ then 1 else 0) =
            sumFin (k + 1 - (i' + 1)) (fun j => if x ⟨i' + 1 + j.val, by have := j.isLt; omega⟩ then 1 else 0) := by
          rw [sumFin_eq_cast hsub]
          apply sumFin_congr; intro j
          simp only [x']
          have hidx : (⟨i' + j.val + 1, by have := j.isLt; omega⟩ : Fin (k + 1)) =
              ⟨i' + 1 + j.val, by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
          simp only [hidx]
        simp only [hsub, hsum_eq]

/-- **Exact `Pure-F+` `INDEX_k` Readout (`{x_0, x_1}` Only!)**:
    For every `x : Fin k → Bool` and `i : Fin k`, the difference in slots between
    `evalWord (pureFPlusBitEnc x) (probePoint i)` and `evalWord (pureFPlusBitEnc x) (probePoint (i + 1))`
    is EXACTLY `1 + (if x i then 1 else 0)` (so `= 2 ↔ x i = true`)! -/
theorem theorem_pure_fplus_index_k {k : Nat} (x : Fin k → Bool) (i : Fin k) :
    (evalWord (pureFPlusBitEnc x) (probePoint i.val)).slot -
    (evalWord (pureFPlusBitEnc x) (probePoint (i.val + 1))).slot =
    1 + (if x i then 1 else 0) := by
  rw [evalWord_pureFPlusBitEnc_probe x i.val (Nat.le_of_lt i.isLt),
      evalWord_pureFPlusBitEnc_probe x (i.val + 1) i.isLt]
  simp only
  have hsub : k - i.val = 1 + (k - (i.val + 1)) := by have := i.isLt; omega
  have hsum : sumFin (k - i.val) (fun j => if x ⟨i.val + j.val, by have := j.isLt; omega⟩ then 1 else 0) =
      (if x i then 1 else 0) +
      sumFin (k - (i.val + 1)) (fun j => if x ⟨i.val + 1 + j.val, by have := j.isLt; omega⟩ then 1 else 0) := by
    rw [sumFin_eq_cast hsub, sumFin_add_split 1 (k - (i.val + 1))]
    simp only [sumFin, Nat.zero_add]
    have h0 : (⟨i.val + 0, by have := i.isLt; omega⟩ : Fin k) = i := Fin.ext (by simp)
    rw [h0]
    congr 1
    apply sumFin_congr; intro j
    have hidx : (⟨i.val + (1 + j.val), by have := j.isLt; omega⟩ : Fin k) =
        ⟨i.val + 1 + j.val, by have := j.isLt; omega⟩ := Fin.ext (by simp; omega)
    rw [hidx]
  rw [hsum]
  omega

/-- **Exact `Pure-F+` `EQ_k` Semantic Injectivity**:
    `pureFPlusBitEnc x` and `pureFPlusBitEnc y` act identically on `CanonPoint` iff `x = y`! -/
theorem theorem_pure_fplus_enc_injective {k : Nat} (x y : Fin k → Bool) :
    (∀ p : CanonPoint, evalWord (pureFPlusBitEnc x) p = evalWord (pureFPlusBitEnc y) p) ↔
      x = y := by
  constructor
  · intro heq
    funext i
    have h1 := theorem_pure_fplus_index_k x i
    have h2 := theorem_pure_fplus_index_k y i
    rw [heq (probePoint i.val), heq (probePoint (i.val + 1))] at h1
    have hbit : (if x i then 1 else 0) = (if y i then 1 else 0) := by omega
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hbit <;> rfl
  · intro h; subst h; intro _; rfl

/-! ### Section 2B — Concrete Thompson-$F$ Disjoint-Support Commutator `DISJ_k` (`20D`) -/

def c01F : FWord := [genPos 0, genPos 1, genNeg 0, genNeg 1]
def a0F  : FWord := [genPos 0] ++ c01F ++ [genNeg 0]
def b0F  : FWord := [genPos 0, genPos 1] ++ c01F ++ [genNeg 1, genNeg 0]

def InF01Cpt (w : FWord) : Prop :=
  (∀ s stk hcan, 1 ≤ s → evalWord w ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩) ∧
  (∀ stk hcan, (evalWord w ⟨0, stk, hcan⟩).slot = 0)

theorem inF01Cpt_of_fix_ge1 {w : FWord}
    (hfix : ∀ s stk hcan, 1 ≤ s → evalWord w ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩) :
    InF01Cpt w := by
  refine ⟨hfix, ?_⟩
  intro stk hcan
  cases hq : evalWord w ⟨0, stk, hcan⟩ with
  | mk s' stk' hcan' =>
    by_cases hs' : s' = 0
    · exact hs'
    · exfalso
      have hge1 : 1 ≤ s' := by omega
      have h1 := hfix s' stk' hcan' hge1
      have hinj := evalWord_injective w (hq.trans h1.symm)
      have hs0 := congrArg CanonPoint.slot hinj
      simp only at hs0
      omega

theorem theorem_a0F_in_F01Cpt : InF01Cpt a0F := by
  apply inF01Cpt_of_fix_ge1
  intro s stk hcan hs
  simp only [a0F, c01F, List.cons_append, List.nil_append, evalWord, evalGen, genPos, genNeg,
    Bool.false_eq_true, ↓reduceIte]
  rw [evalStepFwd_gt (by omega : 0 < s)]
  rw [evalStepFwd_gt (by omega : 0 < s + 1)]
  rw [evalStepFwd_gt (by omega : 1 < s + 2)]
  rw [evalStepBwd_gt1 (by omega : 0 + 1 < s + 3)]
  rw [evalStepBwd_gt1 (by omega : 1 + 1 < s + 3 - 1)]
  rw [evalStepBwd_gt1 (by omega : 0 + 1 < s + 3 - 1 - 1)]
  exact CanonPoint.ext (by simp) rfl

theorem theorem_b0F_in_F01Cpt : InF01Cpt b0F := by
  apply inF01Cpt_of_fix_ge1
  intro s stk hcan hs
  simp only [b0F, c01F, List.cons_append, List.nil_append, evalWord, evalGen, genPos, genNeg,
    Bool.false_eq_true, ↓reduceIte]
  rw [evalStepFwd_gt (by omega : 0 < s)]
  rw [evalStepFwd_gt (by omega : 1 < s + 1)]
  rw [evalStepFwd_gt (by omega : 0 < s + 2)]
  rw [evalStepFwd_gt (by omega : 1 < s + 3)]
  rw [evalStepBwd_gt1 (by omega : 0 + 1 < s + 4)]
  rw [evalStepBwd_gt1 (by omega : 1 + 1 < s + 4 - 1)]
  rw [evalStepBwd_gt1 (by omega : 1 + 1 < s + 4 - 1 - 1)]
  rw [evalStepBwd_gt1 (by omega : 0 + 1 < s + 4 - 1 - 1 - 1)]
  exact CanonPoint.ext (by simp) rfl

def stream0Point : CanonPoint := ⟨0, [false], rfl⟩

/-- Concrete non-triviality of `[a0F, b0F]` on `stream0Point` (0 axioms via `decide`!). -/
theorem theorem_comm_a0F_b0F_nontrivial :
    evalWord (commWord a0F b0F) stream0Point ≠ stream0Point := by
  decide

def shiftPoint (k : Nat) (p : CanonPoint) : CanonPoint := ⟨p.slot + k, p.stk, p.hcan⟩

theorem evalGen_lift_shift (g : FGen) (k : Nat) (p : CanonPoint) :
    evalGen ⟨g.m + k, g.inv⟩ (shiftPoint k p) = shiftPoint k (evalGen g p) := by
  rcases p with ⟨s, stk, hcan⟩
  cases g with
  | mk m inv =>
    cases inv
    · change evalStepFwd (m + k) ⟨s + k, stk, hcan⟩ = shiftPoint k (evalStepFwd m ⟨s, stk, hcan⟩)
      by_cases hlt : s < m
      · rw [evalStepFwd_lt hlt, evalStepFwd_lt (by omega : s + k < m + k)]; rfl
      · by_cases heq : s = m
        · subst heq
          cases stk with
          | nil =>
            rw [evalStepFwd_eq_nil, evalStepFwd_eq_nil]
            exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false, evalStepFwd_eq_false]; rfl
            · rw [evalStepFwd_eq_true, evalStepFwd_eq_true]
              exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl
        · rw [evalStepFwd_gt (by omega : m < s), evalStepFwd_gt (by omega : m + k < s + k)]
          exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl
    · change evalStepBwd (m + k) ⟨s + k, stk, hcan⟩ = shiftPoint k (evalStepBwd m ⟨s, stk, hcan⟩)
      by_cases hlt : s < m
      · rw [evalStepBwd_lt hlt, evalStepBwd_lt (by omega : s + k < m + k)]; rfl
      · by_cases heq : s = m
        · subst heq
          rw [evalStepBwd_eq, evalStepBwd_eq]; rfl
        · by_cases heq1 : s = m + 1
          · subst heq1
            cases stk with
            | nil =>
              have hcast : (⟨m + 1 + k, [], rfl⟩ : CanonPoint) = ⟨(m + k) + 1, [], rfl⟩ :=
                CanonPoint.ext (by simp; omega) rfl
              rw [evalStepBwd_eq1_nil, hcast, evalStepBwd_eq1_nil]; rfl
            | cons b rest =>
              have hcast : (⟨m + 1 + k, b :: rest, hcan⟩ : CanonPoint) = ⟨(m + k) + 1, b :: rest, hcan⟩ :=
                CanonPoint.ext (by simp; omega) rfl
              rw [evalStepBwd_eq1_cons, hcast, evalStepBwd_eq1_cons]; rfl
          · rw [evalStepBwd_gt1 (by omega : m + 1 < s), evalStepBwd_gt1 (by omega : (m + k) + 1 < s + k)]
            exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl

theorem evalWord_lift_shift (w : FWord) (k : Nat) (p : CanonPoint) :
    evalWord (liftWord w k) (shiftPoint k p) = shiftPoint k (evalWord w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons g rest ih =>
    simp only [liftWord, List.map_cons, evalWord]
    rw [evalGen_lift_shift g k p]
    exact ih (evalGen g p)

theorem evalWord_lift_lt (w : FWord) (k : Nat) (p : CanonPoint) (hp : p.slot < k) :
    evalWord (liftWord w k) p = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g rest ih =>
    simp only [liftWord, List.map_cons, evalWord]
    have hg : evalGen ⟨g.m + k, g.inv⟩ p = p := by
      rcases p with ⟨s, stk, hcan⟩
      simp only at hp
      cases g with
      | mk m inv =>
        cases inv
        · simp only [evalGen, Bool.false_eq_true, ↓reduceIte]
          exact evalStepFwd_lt (by omega : s < m + k) stk hcan
        · simp only [evalGen, ↓reduceIte]
          exact evalStepBwd_lt (by omega : s < m + k) stk hcan
    rw [hg]
    exact ih p hp

/-- Any `w ∈ F_{(0,1)}^{cpt}` lifted by `k` fixes EVERY slot `s ≠ k` and preserves slot `k`! -/
theorem evalWord_lift_f01_outside {w : FWord} (hw : InF01Cpt w) (k : Nat) (p : CanonPoint)
    (hne : p.slot ≠ k) : evalWord (liftWord w k) p = p := by
  rcases p with ⟨s, stk, hcan⟩
  simp only at hne
  by_cases hlt : s < k
  · exact evalWord_lift_lt w k ⟨s, stk, hcan⟩ hlt
  · have hgt : k < s := by omega
    have hcast : (⟨s, stk, hcan⟩ : CanonPoint) = shiftPoint k ⟨s - k, stk, hcan⟩ :=
      CanonPoint.ext (by simp [shiftPoint]; omega) rfl
    rw [hcast, evalWord_lift_shift w k ⟨s - k, stk, hcan⟩, hw.1 (s - k) stk hcan (by omega)]

theorem evalWord_lift_f01_slot {w : FWord} (hw : InF01Cpt w) (k : Nat) (stk : List Bool)
    (hcan : stripOnes stk = stk) :
    evalWord (liftWord w k) ⟨k, stk, hcan⟩ =
      ⟨k, (evalWord w ⟨0, stk, hcan⟩).stk, (evalWord w ⟨0, stk, hcan⟩).hcan⟩ := by
  have hcast : (⟨k, stk, hcan⟩ : CanonPoint) = shiftPoint k ⟨0, stk, hcan⟩ :=
    CanonPoint.ext (by simp [shiftPoint]) rfl
  rw [hcast, evalWord_lift_shift w k ⟨0, stk, hcan⟩]
  exact CanonPoint.ext (by simp [shiftPoint, hw.2 stk hcan]) rfl

def disjointProd (w0 : FWord) : {k : Nat} → (Fin k → Bool) → FWord
  | 0, _ => []
  | k + 1, x =>
      let prefixW := disjointProd w0 (fun i : Fin k => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      if x ⟨k, Nat.lt_succ_self k⟩ then prefixW ++ liftWord w0 k else prefixW

theorem evalWord_disjointProd {w0 : FWord} (hw : InF01Cpt w0) :
    ∀ {k : Nat} (x : Fin k → Bool) (p : CanonPoint),
      evalWord (disjointProd w0 x) p =
        if hp : p.slot < k then
          if x ⟨p.slot, hp⟩ then
            ⟨p.slot, (evalWord w0 ⟨0, p.stk, p.hcan⟩).stk, (evalWord w0 ⟨0, p.stk, p.hcan⟩).hcan⟩
          else p
        else p
  | 0, _, p => by simp [disjointProd, evalWord]
  | k + 1, x, p => by
    have ih := evalWord_disjointProd hw (fun i : Fin k => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) p
    simp only [disjointProd]
    by_cases hlast : x ⟨k, Nat.lt_succ_self k⟩ = true
    · simp only [hlast, ↓reduceIte, evalWord_append]
      rw [ih]
      by_cases hlt : p.slot < k
      · have hlt1 : p.slot < k + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceDIte]
        cases hx : x ⟨p.slot, hlt1⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalWord_lift_f01_outside hw k p (by omega)
        · simp only [↓reduceIte]
          exact evalWord_lift_f01_outside hw k _ (by simp; omega)
      · by_cases heq : p.slot = k
        · have hlt1 : p.slot < k + 1 := by omega
          have hx : x ⟨p.slot, hlt1⟩ = true := by
            have : (⟨p.slot, hlt1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
            rw [this]; exact hlast
          simp only [hlt, hlt1, ↓reduceDIte, hx, ↓reduceIte]
          rcases p with ⟨s, stk, hcan⟩
          simp only at heq
          subst heq
          exact evalWord_lift_f01_slot hw s stk hcan
        · have hnot1 : ¬ p.slot < k + 1 := by omega
          simp only [hlt, hnot1, ↓reduceDIte]
          exact evalWord_lift_f01_outside hw k p heq
    · have hfalse : x ⟨k, Nat.lt_succ_self k⟩ = false := by
        cases h : x ⟨k, Nat.lt_succ_self k⟩
        · rfl
        · exact absurd h hlast
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hlt : p.slot < k
      · have hlt1 : p.slot < k + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceDIte]
      · by_cases heq : p.slot = k
        · have hlt1 : p.slot < k + 1 := by omega
          have hx : x ⟨p.slot, hlt1⟩ = false := by
            have : (⟨p.slot, hlt1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
            rw [this]; exact hfalse
          simp only [hlt, hlt1, ↓reduceDIte, hx, Bool.false_eq_true, ↓reduceIte]
        · have hnot1 : ¬ p.slot < k + 1 := by omega
          simp only [hlt, hnot1, ↓reduceDIte]

def wordA {k : Nat} (x : Fin k → Bool) : FWord := disjointProd a0F x
def wordB {k : Nat} (y : Fin k → Bool) : FWord := disjointProd b0F y

def DISJ {k : Nat} (x y : Fin k → Bool) : Bool :=
  !existsFinBool (fun i => x i && y i)

theorem DISJ_eq_true_iff {k : Nat} (x y : Fin k → Bool) :
    DISJ x y = true ↔ ∀ i : Fin k, !(x i && y i) = true := by
  simp only [DISJ, Bool.not_eq_true']
  constructor
  · intro h i
    cases hx : x i <;> cases hy : y i
    · rfl
    · rfl
    · rfl
    · exfalso
      have hex : existsFinBool (fun j => x j && y j) = true :=
        (existsFinBool_eq_true _).2 ⟨i, by simp [hx, hy]⟩
      rw [hex] at h; cases h
  · intro hall
    cases hex : existsFinBool (fun j => x j && y j)
    · rfl
    · exfalso
      obtain ⟨i, hi⟩ := (existsFinBool_eq_true _).1 hex
      have h1 := hall i
      rw [hi] at h1; cases h1

theorem evalWord_inv_disjointProd {w0 : FWord} (hw : InF01Cpt w0) {k : Nat}
    (x : Fin k → Bool) (p : CanonPoint) :
    evalWord (invWord (disjointProd w0 x)) p =
      if hp : p.slot < k then
        if x ⟨p.slot, hp⟩ then
          ⟨p.slot, (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).stk,
           (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).hcan⟩
        else p
      else p := by
  apply evalWord_injective (disjointProd w0 x)
  rw [evalWord_inv_left]
  by_cases hp : p.slot < k
  · simp only [hp, ↓reduceDIte]
    cases hx : x ⟨p.slot, hp⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalWord_disjointProd hw x p]
      simp [hp, hx]
    · simp only [↓reduceIte]
      rw [evalWord_disjointProd hw x]
      simp only [hp, ↓reduceDIte, hx, ↓reduceIte]
      have hslot0 : (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).slot = 0 := by
        cases hq : evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩ with
        | mk s' stk' hcan' =>
          by_cases hs' : s' = 0
          · exact hs'
          · exfalso
            have h1 := hw.1 s' stk' hcan' (by omega)
            have h2 := evalWord_inv_left w0 ⟨0, p.stk, p.hcan⟩
            rw [hq, h1] at h2
            have hs0 := congrArg CanonPoint.slot h2
            simp only at hs0
            omega
      have hcast : (⟨0, (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).stk,
          (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).hcan⟩ : CanonPoint) =
          evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩ := CanonPoint.ext hslot0.symm rfl
      rw [hcast, evalWord_inv_left]
  · simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd hw x p]
    simp [hp]

theorem inF01Cpt_inv {w : FWord} (hw : InF01Cpt w) : InF01Cpt (invWord w) := by
  apply inF01Cpt_of_fix_ge1
  intro s stk hcan hs
  apply evalWord_injective w
  rw [evalWord_inv_left, hw.1 s stk hcan hs]

/-- General abstract slot-wise evaluation of `[disjointProd a x, disjointProd b y]`
    for ANY `a, b ∈ F_{(0,1)}^{cpt}` (avoids symbolic unfolding of concrete `a0F, b0F`!). -/
theorem evalWord_comm_disjointProd {a b : FWord} (ha : InF01Cpt a) (hb : InF01Cpt b)
    {k : Nat} (x y : Fin k → Bool) (p : CanonPoint) :
    evalWord (commWord (disjointProd a x) (disjointProd b y)) p =
      if hp : p.slot < k then
        if x ⟨p.slot, hp⟩ && y ⟨p.slot, hp⟩ then
          ⟨p.slot, (evalWord (commWord a b) ⟨0, p.stk, p.hcan⟩).stk,
           (evalWord (commWord a b) ⟨0, p.stk, p.hcan⟩).hcan⟩
        else p
      else p := by
  have ha_inv := inF01Cpt_inv ha
  simp only [commWord, evalWord_append]
  by_cases hp : p.slot < k
  · simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd ha x p]
    simp only [hp, ↓reduceDIte]
    cases hx : x ⟨p.slot, hp⟩ <;> cases hy : y ⟨p.slot, hp⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [evalWord_disjointProd hb y p]
      simp only [hp, ↓reduceDIte, hy, Bool.false_eq_true, ↓reduceIte]
      rw [evalWord_inv_disjointProd ha x p]
      simp only [hp, ↓reduceDIte, hx, Bool.false_eq_true, ↓reduceIte]
      rw [evalWord_inv_disjointProd hb y p]
      simp only [hp, ↓reduceDIte, hy, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [evalWord_disjointProd hb y p]
      simp only [hp, ↓reduceDIte, hy, ↓reduceIte]
      rw [evalWord_inv_disjointProd ha x]
      simp only [hp, ↓reduceDIte, hx, Bool.false_eq_true, ↓reduceIte]
      rw [evalWord_inv_disjointProd hb y]
      simp only [hp, ↓reduceDIte, hy, ↓reduceIte]
      have hcast : (⟨0, (evalWord b ⟨0, p.stk, p.hcan⟩).stk,
          (evalWord b ⟨0, p.stk, p.hcan⟩).hcan⟩ : CanonPoint) =
          evalWord b ⟨0, p.stk, p.hcan⟩ :=
        CanonPoint.ext (hb.2 p.stk p.hcan).symm rfl
      rw [hcast, evalWord_inv_right]
    · simp only [↓reduceIte, Bool.and_false, Bool.false_eq_true]
      rw [evalWord_disjointProd hb y]
      simp only [hp, ↓reduceDIte, hy, Bool.false_eq_true, ↓reduceIte]
      rw [evalWord_inv_disjointProd ha x]
      simp only [hp, ↓reduceDIte, hx, ↓reduceIte]
      have hcast : (⟨0, (evalWord a ⟨0, p.stk, p.hcan⟩).stk,
          (evalWord a ⟨0, p.stk, p.hcan⟩).hcan⟩ : CanonPoint) =
          evalWord a ⟨0, p.stk, p.hcan⟩ :=
        CanonPoint.ext (ha.2 p.stk p.hcan).symm rfl
      rw [hcast, evalWord_inv_right]
      rw [evalWord_inv_disjointProd hb y]
      simp only [hp, ↓reduceDIte, hy, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, Bool.and_true]
      rw [evalWord_disjointProd hb y]
      simp only [hp, ↓reduceDIte, hy, ↓reduceIte]
      rw [evalWord_inv_disjointProd ha x]
      simp only [hp, ↓reduceDIte, hx, ↓reduceIte]
      rw [evalWord_inv_disjointProd hb y]
      simp only [hp, ↓reduceDIte, hy, ↓reduceIte]
      have hslot_eq : ∀ (w : FWord), InF01Cpt w → ∀ (q : CanonPoint), q.slot = 0 →
          (⟨0, (evalWord w q).stk, (evalWord w q).hcan⟩ : CanonPoint) = evalWord w q := by
        intro w hw q hq
        rcases q with ⟨s, stk, hcan⟩
        simp only at hq; subst hq
        exact CanonPoint.ext (hw.2 stk hcan).symm rfl
      have h1 := hslot_eq a ha ⟨0, p.stk, p.hcan⟩ rfl
      have hs1 : (evalWord a ⟨0, p.stk, p.hcan⟩).slot = 0 := ha.2 p.stk p.hcan
      have h2 := hslot_eq b hb (evalWord a ⟨0, p.stk, p.hcan⟩) hs1
      have hs2 : (evalWord b (evalWord a ⟨0, p.stk, p.hcan⟩)).slot = 0 := by
        have := congrArg CanonPoint.slot h2; simp only at this; exact this.symm
      have h3 := hslot_eq (invWord a) ha_inv (evalWord b (evalWord a ⟨0, p.stk, p.hcan⟩)) hs2
      rw [h1, h2, h3]
  · simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd ha x p]
    simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd hb y p]
    simp only [hp, ↓reduceDIte]
    rw [evalWord_inv_disjointProd ha x p]
    simp only [hp, ↓reduceDIte]
    rw [evalWord_inv_disjointProd hb y p]
    simp only [hp, ↓reduceDIte]

/-- **Exact Thompson-$F$ Commutator `DISJ_k` Theorem (`20D`)**:
    `[A(x), B(y)] =_F id ↔ DISJ_k(x, y) = true`! -/
theorem theorem_commutator_disj_k_exact {k : Nat} (x y : Fin k → Bool) :
    (∀ p : CanonPoint, evalWord (commWord (wordA x) (wordB y)) p = p) ↔
      DISJ x y = true := by
  have hslot : ∀ p : CanonPoint,
      evalWord (commWord (wordA x) (wordB y)) p =
        if hp : p.slot < k then
          if x ⟨p.slot, hp⟩ && y ⟨p.slot, hp⟩ then
            ⟨p.slot, (evalWord (commWord a0F b0F) ⟨0, p.stk, p.hcan⟩).stk,
             (evalWord (commWord a0F b0F) ⟨0, p.stk, p.hcan⟩).hcan⟩
          else p
        else p :=
    evalWord_comm_disjointProd theorem_a0F_in_F01Cpt theorem_b0F_in_F01Cpt x y
  rw [DISJ_eq_true_iff]
  constructor
  · intro hall i
    cases hx : x i <;> cases hy : y i
    · rfl
    · rfl
    · rfl
    · exfalso
      let pi : CanonPoint := ⟨i.val, [false], rfl⟩
      have hpi := hall pi
      rw [hslot pi] at hpi
      simp only [pi, i.isLt, ↓reduceDIte, hx, hy, Bool.and_true, ↓reduceIte] at hpi
      have hstk := congrArg CanonPoint.stk hpi
      simp only at hstk
      have hslot0 : (evalWord (commWord a0F b0F) stream0Point).slot = 0 := by
        have hstep : ∀ (w : FWord), InF01Cpt w → ∀ (q : CanonPoint), q.slot = 0 →
            (evalWord w q).slot = 0 := by
          intro w hw q hq
          rcases q with ⟨s, stk, hcan⟩; simp only at hq; subst hq; exact hw.2 stk hcan
        simp only [commWord, evalWord_append]
        exact hstep (invWord b0F) (inF01Cpt_inv theorem_b0F_in_F01Cpt) _
          (hstep (invWord a0F) (inF01Cpt_inv theorem_a0F_in_F01Cpt) _
            (hstep b0F theorem_b0F_in_F01Cpt _
              (hstep a0F theorem_a0F_in_F01Cpt stream0Point rfl)))
      have heq0 : evalWord (commWord a0F b0F) stream0Point = stream0Point :=
        CanonPoint.ext hslot0 hstk
      exact theorem_comm_a0F_b0F_nontrivial heq0
  · intro hdisj p
    rw [hslot p]
    by_cases hp : p.slot < k
    · simp only [hp, ↓reduceDIte]
      have hd := hdisj ⟨p.slot, hp⟩
      have hfalse : (x ⟨p.slot, hp⟩ && y ⟨p.slot, hp⟩) = false := by
        cases h : x ⟨p.slot, hp⟩ && y ⟨p.slot, hp⟩ <;> simp [h] at hd ⊢
      simp [hfalse]
    · simp [hp]

/-! ### Section 2C — Formal `p`-Pass `B`-Wire `w`-Bit Cut Protocols & Streaming Trade-Off -/

/-- `p`-pass, `B`-wire, `w`-bit two-party cut protocol:
    each directional pass across the `B`-wire cut sends `B` words of `w` bits (`Fin (2^(B * w))`),
    alternating Alice → Bob → Alice → ... by pass parity. -/
inductive CutProtocol (X Y Out : Type) (B w : Nat) : Nat → Type where
  | done (out : Out) : CutProtocol X Y Out B w 0
  | aliceSend {r : Nat}
      (msg : X → Fin (2 ^ (B * w)))
      (next : Fin (2 ^ (B * w)) → CutProtocol X Y Out B w r) :
      CutProtocol X Y Out B w (r + 1)
  | bobSend {r : Nat}
      (msg : Y → Fin (2 ^ (B * w)))
      (next : Fin (2 ^ (B * w)) → CutProtocol X Y Out B w r) :
      CutProtocol X Y Out B w (r + 1)

/-- Transcript of a `p`-pass `B`-wire `w`-bit cut protocol: a `Fin (2^(p * B * w))` code! -/
def CutProtocol.transcript {X Y Out : Type} {B w : Nat} :
    {p : Nat} → CutProtocol X Y Out B w p → X → Y → Fin (2 ^ (p * B * w))
  | 0, .done _, _, _ => ⟨0, by simp⟩
  | r + 1, .aliceSend msg next, x, y =>
      let m := msg x
      let rest := (next m).transcript x y
      ⟨m.val * 2 ^ (r * B * w) + rest.val, by
        have hm := m.isLt
        have hr := rest.isLt
        have hexp : 2 ^ ((r + 1) * B * w) = 2 ^ (B * w) * 2 ^ (r * B * w) := by
          rw [← Nat.pow_add]
          congr 1
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        rw [hexp]
        have hstep : (m.val + 1) * 2 ^ (r * B * w) ≤ 2 ^ (B * w) * 2 ^ (r * B * w) :=
          Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega⟩
  | r + 1, .bobSend msg next, x, y =>
      let m := msg y
      let rest := (next m).transcript x y
      ⟨m.val * 2 ^ (r * B * w) + rest.val, by
        have hm := m.isLt
        have hr := rest.isLt
        have hexp : 2 ^ ((r + 1) * B * w) = 2 ^ (B * w) * 2 ^ (r * B * w) := by
          rw [← Nat.pow_add]
          congr 1
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        rw [hexp]
        have hstep : (m.val + 1) * 2 ^ (r * B * w) ≤ 2 ^ (B * w) * 2 ^ (r * B * w) :=
          Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega⟩

def CutProtocol.eval {X Y Out : Type} {B w : Nat} :
    {p : Nat} → CutProtocol X Y Out B w p → X → Y → Out
  | 0, .done o, _, _ => o
  | _ + 1, .aliceSend msg next, x, y => (next (msg x)).eval x y
  | _ + 1, .bobSend msg next, x, y => (next (msg y)).eval x y

/-- **Combinatorial Rectangle Closure for `p`-Pass `B`-Wire `w`-Bit Protocols**:
    identical transcripts on `(x, y)` and `(x', y')` force identical transcript AND output on `(x, y')`. -/
theorem theorem_cut_protocol_rectangle {X Y Out : Type} {B w : Nat} :
    ∀ {p : Nat} (P : CutProtocol X Y Out B w p) (x x' : X) (y y' : Y),
      P.transcript x y = P.transcript x' y' →
      P.transcript x y' = P.transcript x y ∧ P.eval x y' = P.eval x y
  | 0, .done o, _, _, _, _, _ => ⟨rfl, rfl⟩
  | r + 1, .aliceSend msg next, x, x', y, y', htr => by
    have hval := congrArg Fin.val htr
    simp only [CutProtocol.transcript] at hval
    have hpos : 0 < 2 ^ (r * B * w) := pow2_pos _
    have hr1 := ((next (msg x)).transcript x y).isLt
    have hr2 := ((next (msg x')).transcript x' y').isLt
    have hdiv1 : (msg x).val = (msg x').val := by
      have h1 : ((msg x).val * 2 ^ (r * B * w) + ((next (msg x)).transcript x y).val) / 2 ^ (r * B * w) =
          (msg x).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr1, Nat.add_zero]
      have h2 : ((msg x').val * 2 ^ (r * B * w) + ((next (msg x')).transcript x' y').val) / 2 ^ (r * B * w) =
          (msg x').val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr2, Nat.add_zero]
      rw [← h1, hval, h2]
    have hmsg : msg x = msg x' := Fin.ext hdiv1
    have hrest_val : ((next (msg x)).transcript x y).val = ((next (msg x)).transcript x' y').val := by
      rw [← hmsg] at hval; omega
    have hrest : (next (msg x)).transcript x y = (next (msg x)).transcript x' y' := Fin.ext hrest_val
    obtain ⟨htr', hev'⟩ := theorem_cut_protocol_rectangle (next (msg x)) x x' y y' hrest
    refine ⟨?_, ?_⟩
    · apply Fin.ext
      simp only [CutProtocol.transcript]
      rw [htr']
    · simp only [CutProtocol.eval]
      exact hev'
  | r + 1, .bobSend msg next, x, x', y, y', htr => by
    have hval := congrArg Fin.val htr
    simp only [CutProtocol.transcript] at hval
    have hpos : 0 < 2 ^ (r * B * w) := pow2_pos _
    have hr1 := ((next (msg y)).transcript x y).isLt
    have hr2 := ((next (msg y')).transcript x' y').isLt
    have hdiv1 : (msg y).val = (msg y').val := by
      have h1 : ((msg y).val * 2 ^ (r * B * w) + ((next (msg y)).transcript x y).val) / 2 ^ (r * B * w) =
          (msg y).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr1, Nat.add_zero]
      have h2 : ((msg y').val * 2 ^ (r * B * w) + ((next (msg y')).transcript x' y').val) / 2 ^ (r * B * w) =
          (msg y').val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr2, Nat.add_zero]
      rw [← h1, hval, h2]
    have hmsg : msg y = msg y' := Fin.ext hdiv1
    have hrest_val : ((next (msg y)).transcript x y).val = ((next (msg y)).transcript x' y').val := by
      rw [← hmsg] at hval; omega
    have hrest : (next (msg y)).transcript x y = (next (msg y)).transcript x' y' := Fin.ext hrest_val
    obtain ⟨htr', hev'⟩ := theorem_cut_protocol_rectangle (next (msg y)) x x' y y' hrest
    refine ⟨?_, ?_⟩
    · apply Fin.ext
      simp only [CutProtocol.transcript]
      rw [← hmsg, htr']
    · simp only [CutProtocol.eval]
      rw [← hmsg]
      exact hev'

/-- Size-`M` `c`-fooling set for a predicate `f : X → Y → Bool`. -/
structure FoolingSet {X Y : Type} (f : X → Y → Bool) (c : Bool) (M : Nat) where
  xOf : Fin M → X
  yOf : Fin M → Y
  hDiag : ∀ i : Fin M, f (xOf i) (yOf i) = c
  hOff : ∀ i j : Fin M, i ≠ j → f (xOf i) (yOf j) ≠ c ∨ f (xOf j) (yOf i) ≠ c

/-- **Fooling-Set Lower Bound for `p`-Pass `B`-Wire `w`-Bit Cut Protocols**:
    any protocol computing `f` with a size-`M` fooling set satisfies `M ≤ 2^(p * B * w)`. -/
theorem theorem_cut_protocol_fooling_lb {X Y : Type} {p B w M : Nat}
    {f : X → Y → Bool} {c : Bool} (F : FoolingSet f c M)
    (P : CutProtocol X Y Bool B w p)
    (hcorr : ∀ x y, P.eval x y = f x y) :
    M ≤ 2 ^ (p * B * w) := by
  apply sumFin_eq_card_of_inj (fun i : Fin M => P.transcript (F.xOf i) (F.yOf i))
  intro i j hij
  by_cases hne : i = j
  · exact hne
  · exfalso
    obtain ⟨_, hev1⟩ := theorem_cut_protocol_rectangle P (F.xOf i) (F.xOf j) (F.yOf i) (F.yOf j) hij
    obtain ⟨_, hev2⟩ := theorem_cut_protocol_rectangle P (F.xOf j) (F.xOf i) (F.yOf j) (F.yOf i) hij.symm
    rw [hcorr, hcorr, F.hDiag i] at hev1
    rw [hcorr, hcorr, F.hDiag j] at hev2
    rcases F.hOff i j hne with h1 | h2
    · exact h1 hev1
    · exact h2 hev2

/-- Formal `p`-pass (`p ≥ 1`) streaming algorithm over a two-part stream `(x, y)` with
    workspace `B` words of width `w` bits (`Fin (2^(B * w))` memory state):
    - Pass `1`..`p-1`: read `x` (`stepA`), cross cut, read `y` (`stepB`), cross cut back.
    - Pass `p`: read `x` (`stepA`), cross cut, output `finalize s y`.
    Total cut crossings across all `p` passes: `2 * p - 1` states of `B * w` bits each! -/
structure StreamingAlgo (X Y Out : Type) (p B w : Nat) where
  initState : Fin (2 ^ (B * w))
  stepA     : Fin (2 ^ (B * w)) → X → Fin (2 ^ (B * w))
  stepB     : Fin (2 ^ (B * w)) → Y → Fin (2 ^ (B * w))
  finalize  : Fin (2 ^ (B * w)) → Y → Out

def StreamingAlgo.runFrom {X Y Out : Type} {p B w : Nat}
    (alg : StreamingAlgo X Y Out p B w) (x : X) (y : Y) :
    (rem : Nat) → Fin (2 ^ (B * w)) → Out
  | 0, s => alg.finalize s y
  | 1, s => alg.finalize (alg.stepA s x) y
  | k + 2, s =>
      let s1 := alg.stepA s x
      let s2 := alg.stepB s1 y
      alg.runFrom x y (k + 1) s2

def StreamingAlgo.eval {X Y Out : Type} {p B w : Nat}
    (alg : StreamingAlgo X Y Out p B w) (x : X) (y : Y) : Out :=
  alg.runFrom x y p alg.initState

/-- Exact `(2 * rem - 1)`-crossing transcript of a `rem`-pass streaming execution (`rem ≥ 1`):
    records all `rem` states crossing `A → B` and all `rem - 1` states crossing `B → A`
    as a single index in `Fin (2^((2 * rem - 1) * B * w))`! -/
def StreamingAlgo.transcriptFrom {X Y Out : Type} {p B w : Nat}
    (alg : StreamingAlgo X Y Out p B w) (x : X) (y : Y) :
    (rem : Nat) → Fin (2 ^ (B * w)) → Fin (2 ^ ((2 * rem - 1) * B * w))
  | 0, _ => ⟨0, by simp⟩
  | 1, s =>
      let s1 := alg.stepA s x
      ⟨s1.val, by simp [s1.isLt]⟩
  | k + 2, s =>
      let s1 := alg.stepA s x
      let s2 := alg.stepB s1 y
      let rest := alg.transcriptFrom x y (k + 1) s2
      let M := 2 ^ (B * w)
      let R := 2 ^ ((2 * (k + 1) - 1) * B * w)
      ⟨(s1.val * M + s2.val) * R + rest.val, by
        have hs1 := s1.isLt
        have hs2 := s2.isLt
        have hr := rest.isLt
        have hexp : 2 ^ ((2 * (k + 2) - 1) * B * w) = (M * M) * R := by
          simp only [M, R]
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          have h2 : 2 * (k + 2) - 1 = 1 + 1 + (2 * (k + 1) - 1) := by omega
          rw [h2, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [hexp]
        have hpair : s1.val * M + s2.val + 1 ≤ M * M := by
          have hstep : (s1.val + 1) * M ≤ M * M := Nat.mul_le_mul_right M hs1
          rw [Nat.add_mul, Nat.one_mul] at hstep
          omega
        have hfull : (s1.val * M + s2.val + 1) * R ≤ (M * M) * R :=
          Nat.mul_le_mul_right R hpair
        rw [Nat.add_mul, Nat.one_mul] at hfull
        omega⟩

theorem StreamingAlgo.rectangle {X Y Out : Type} {p B w : Nat}
    (alg : StreamingAlgo X Y Out p B w) :
    ∀ (rem : Nat), 1 ≤ rem → ∀ (s : Fin (2 ^ (B * w))) (x x' : X) (y y' : Y),
      alg.transcriptFrom x y rem s = alg.transcriptFrom x' y' rem s →
      alg.runFrom x y' rem s = alg.runFrom x' y' rem s
  | 0, hrem, _, _, _, _, _, _ => by omega
  | 1, _, s, x, x', y, y', htr => by
    have hval := congrArg Fin.val htr
    simp only [StreamingAlgo.transcriptFrom] at hval
    have hs1 : alg.stepA s x = alg.stepA s x' := Fin.ext hval
    simp only [StreamingAlgo.runFrom, hs1]
  | k + 2, _, s, x, x', y, y', htr => by
    have hval := congrArg Fin.val htr
    simp only [StreamingAlgo.transcriptFrom] at hval
    let M := 2 ^ (B * w)
    let R := 2 ^ ((2 * (k + 1) - 1) * B * w)
    have hMpos : 0 < M := pow2_pos _
    have hRpos : 0 < R := pow2_pos _
    have hr1 := (alg.transcriptFrom x y (k + 1) (alg.stepB (alg.stepA s x) y)).isLt
    have hr2 := (alg.transcriptFrom x' y' (k + 1) (alg.stepB (alg.stepA s x') y')).isLt
    have hs2_1 := (alg.stepB (alg.stepA s x) y).isLt
    have hs2_2 := (alg.stepB (alg.stepA s x') y').isLt
    have hpair : (alg.stepA s x).val * M + (alg.stepB (alg.stepA s x) y).val =
        (alg.stepA s x').val * M + (alg.stepB (alg.stepA s x') y').val := by
      have h1 : (((alg.stepA s x).val * M + (alg.stepB (alg.stepA s x) y).val) * R +
          (alg.transcriptFrom x y (k + 1) (alg.stepB (alg.stepA s x) y)).val) / R =
          (alg.stepA s x).val * M + (alg.stepB (alg.stepA s x) y).val := by
        rw [Nat.mul_comm _ R, Nat.mul_add_div hRpos, Nat.div_eq_of_lt hr1, Nat.add_zero]
      have h2 : (((alg.stepA s x').val * M + (alg.stepB (alg.stepA s x') y').val) * R +
          (alg.transcriptFrom x' y' (k + 1) (alg.stepB (alg.stepA s x') y')).val) / R =
          (alg.stepA s x').val * M + (alg.stepB (alg.stepA s x') y').val := by
        rw [Nat.mul_comm _ R, Nat.mul_add_div hRpos, Nat.div_eq_of_lt hr2, Nat.add_zero]
      rw [← h1, hval, h2]
    have hs1_val : (alg.stepA s x).val = (alg.stepA s x').val := by
      have h1 : ((alg.stepA s x).val * M + (alg.stepB (alg.stepA s x) y).val) / M =
          (alg.stepA s x).val := by
        rw [Nat.mul_comm _ M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hs2_1, Nat.add_zero]
      have h2 : ((alg.stepA s x').val * M + (alg.stepB (alg.stepA s x') y').val) / M =
          (alg.stepA s x').val := by
        rw [Nat.mul_comm _ M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hs2_2, Nat.add_zero]
      rw [← h1, hpair, h2]
    have hs1 : alg.stepA s x = alg.stepA s x' := Fin.ext hs1_val
    have hs2_val : (alg.stepB (alg.stepA s x) y).val = (alg.stepB (alg.stepA s x') y').val := by
      rw [hs1_val] at hpair; omega
    have hs2 : alg.stepB (alg.stepA s x) y = alg.stepB (alg.stepA s x') y' := Fin.ext hs2_val
    have hrest_val : (alg.transcriptFrom x y (k + 1) (alg.stepB (alg.stepA s x) y)).val =
        (alg.transcriptFrom x' y' (k + 1) (alg.stepB (alg.stepA s x') y')).val := by
      have hmul : ((alg.stepA s x).val * M + (alg.stepB (alg.stepA s x) y).val) * R =
          ((alg.stepA s x').val * M + (alg.stepB (alg.stepA s x') y').val) * R :=
        congrArg (· * R) hpair
      dsimp only [M, R] at hmul hval
      omega
    have hrest : alg.transcriptFrom x y (k + 1) (alg.stepB (alg.stepA s x') y') =
        alg.transcriptFrom x' y' (k + 1) (alg.stepB (alg.stepA s x') y') := by
      conv => lhs; rw [← hs2]
      exact Fin.ext hrest_val
    have hrec := alg.rectangle (k + 1) (by omega) (alg.stepB (alg.stepA s x') y') x x' y y' hrest
    simp only [StreamingAlgo.runFrom, hs1]
    exact hrec

/-- Exact fooling-set lower bound for `p`-pass (`p ≥ 1`) `B`-word `w`-bit streaming algorithms:
    `M ≤ 2^((2 * p - 1) * B * w)`. -/
theorem theorem_streaming_fooling_lb {X Y : Type} {p B w M : Nat} (hp : 1 ≤ p)
    {f : X → Y → Bool} {c : Bool} (F : FoolingSet f c M)
    (alg : StreamingAlgo X Y Bool p B w)
    (hcorr : ∀ x y, alg.eval x y = f x y) :
    M ≤ 2 ^ ((2 * p - 1) * B * w) := by
  apply sumFin_eq_card_of_inj
    (fun i : Fin M => alg.transcriptFrom (F.xOf i) (F.yOf i) p alg.initState)
  intro i j hij
  by_cases hne : i = j
  · exact hne
  · exfalso
    have h1 := alg.rectangle p hp alg.initState (F.xOf i) (F.xOf j) (F.yOf i) (F.yOf j) hij
    have h2 := alg.rectangle p hp alg.initState (F.xOf j) (F.xOf i) (F.yOf j) (F.yOf i) hij.symm
    change alg.eval (F.xOf i) (F.yOf j) = alg.eval (F.xOf j) (F.yOf j) at h1
    change alg.eval (F.xOf j) (F.yOf i) = alg.eval (F.xOf i) (F.yOf i) at h2
    rw [hcorr, hcorr, F.hDiag j] at h1
    rw [hcorr, hcorr, F.hDiag i] at h2
    rcases F.hOff i j hne with ha | hb
    · exact ha h1
    · exact hb h2

/-! ### Section 2D — Bijection `Fin (2^k) ↔ (Fin k → Bool)` & Concrete Fooling Sets -/

def bitsOfFin : (k : Nat) → Fin (2 ^ k) → (Fin k → Bool)
  | 0, _, i => Fin.elim0 i
  | k + 1, n, i =>
      if h : i.val < k then
        bitsOfFin k ⟨n.val % 2 ^ k, Nat.mod_lt _ (pow2_pos k)⟩ ⟨i.val, h⟩
      else
        decide (n.val / 2 ^ k = 1)

theorem bitsOfFin_injective :
    ∀ (k : Nat) (a b : Fin (2 ^ k)), bitsOfFin k a = bitsOfFin k b → a = b
  | 0, a, b, _ => Fin.ext (by have := a.isLt; have := b.isLt; simp at *)
  | k + 1, a, b, heq => by
    have hmod_bits : bitsOfFin k ⟨a.val % 2 ^ k, Nat.mod_lt _ (pow2_pos k)⟩ =
        bitsOfFin k ⟨b.val % 2 ^ k, Nat.mod_lt _ (pow2_pos k)⟩ := by
      funext i
      have hi := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simp only [bitsOfFin, i.isLt, ↓reduceDIte] at hi
      exact hi
    have hmod := congrArg Fin.val (bitsOfFin_injective k _ _ hmod_bits)
    simp only at hmod
    have htop := congrFun heq ⟨k, Nat.lt_succ_self k⟩
    simp only [bitsOfFin, Nat.lt_irrefl, ↓reduceDIte] at htop
    have ha_div : a.val / 2 ^ k < 2 := by
      have ha : a.val < 2 ^ k * 2 := Nat.lt_of_lt_of_eq a.isLt (Nat.pow_succ 2 k)
      exact Nat.div_lt_of_lt_mul (by omega)
    have hb_div : b.val / 2 ^ k < 2 := by
      have hb : b.val < 2 ^ k * 2 := Nat.lt_of_lt_of_eq b.isLt (Nat.pow_succ 2 k)
      exact Nat.div_lt_of_lt_mul (by omega)
    have hdiv : a.val / 2 ^ k = b.val / 2 ^ k := by
      cases hda : a.val / 2 ^ k with
      | zero =>
        cases hdb : b.val / 2 ^ k with
        | zero => rfl
        | succ _ =>
          have : b.val / 2 ^ k = 1 := by omega
          rw [hda, this] at htop; simp at htop
      | succ _ =>
        have ha1 : a.val / 2 ^ k = 1 := by omega
        cases hdb : b.val / 2 ^ k with
        | zero => rw [ha1, hdb] at htop; simp at htop
        | succ _ => omega
    have ha_eq := Nat.div_add_mod a.val (2 ^ k)
    have hb_eq := Nat.div_add_mod b.val (2 ^ k)
    rw [hdiv] at ha_eq
    exact Fin.ext (by omega)

def eqBits {k : Nat} (x y : Fin k → Bool) : Bool :=
  !existsFinBool (fun i => decide (x i ≠ y i))

theorem eqBits_eq_true_iff {k : Nat} (x y : Fin k → Bool) :
    eqBits x y = true ↔ x = y := by
  simp only [eqBits, Bool.not_eq_true']
  constructor
  · intro h
    funext i
    by_cases hxy : x i = y i
    · exact hxy
    · exfalso
      have hex : existsFinBool (fun j => decide (x j ≠ y j)) = true :=
        (existsFinBool_eq_true _).2 ⟨i, by simp [hxy]⟩
      rw [hex] at h; cases h
  · intro h; subst h
    cases hex : existsFinBool (fun j => decide (x j ≠ x j))
    · rfl
    · exfalso
      obtain ⟨i, hi⟩ := (existsFinBool_eq_true _).1 hex
      simp at hi

/-- Size-`2^k` `1`-fooling set for `Pure-F+` `EQ_k` (`pureFPlusBitEnc x =_F pureFPlusBitEnc y`). -/
def eqFoolingSet (k : Nat) : FoolingSet (@eqBits k) true (2 ^ k) where
  xOf := bitsOfFin k
  yOf := bitsOfFin k
  hDiag := fun i => (eqBits_eq_true_iff _ _).2 rfl
  hOff := fun i j hij => by
    left
    intro heq
    have hbits := (eqBits_eq_true_iff _ _).1 heq
    exact hij (bitsOfFin_injective k i j hbits)

/-- Size-`2^k` `1`-fooling set for Thompson-$F$ Commutator-`DISJ_k`: `{(x, ¬x) : x ∈ {0,1}^k}`! -/
def disjFoolingSet (k : Nat) : FoolingSet (@DISJ k) true (2 ^ k) where
  xOf := bitsOfFin k
  yOf := fun i j => !(bitsOfFin k i j)
  hDiag := fun i => by
    rw [DISJ_eq_true_iff]
    intro j
    cases bitsOfFin k i j <;> rfl
  hOff := fun i j hij => by
    have hne : bitsOfFin k i ≠ bitsOfFin k j := fun h => hij (bitsOfFin_injective k i j h)
    -- Constructively find a disagreeing coordinate via existsFinBool!
    have hex : existsFinBool (fun r => decide (bitsOfFin k i r ≠ bitsOfFin k j r)) = true := by
      cases h : existsFinBool (fun r => decide (bitsOfFin k i r ≠ bitsOfFin k j r))
      · exfalso
        apply hne
        funext r
        by_cases hr : bitsOfFin k i r = bitsOfFin k j r
        · exact hr
        · exfalso
          have ht := (existsFinBool_eq_true (fun r => decide (bitsOfFin k i r ≠ bitsOfFin k j r))).2
            ⟨r, by simp [hr]⟩
          rw [ht] at h; cases h
      · rfl
    obtain ⟨r, hr⟩ := (existsFinBool_eq_true _).1 hex
    have hdiff : bitsOfFin k i r ≠ bitsOfFin k j r := of_decide_eq_true hr
    cases hi : bitsOfFin k i r <;> cases hj : bitsOfFin k j r
    · exact absurd (hi.trans hj.symm) hdiff
    · right
      intro hd
      have h1 := (DISJ_eq_true_iff _ _).1 hd r
      simp [hi, hj] at h1
    · left
      intro hd
      have h1 := (DISJ_eq_true_iff _ _).1 hd r
      simp [hi, hj] at h1
    · exact absurd (hi.trans hj.symm) hdiff

/-- **1-Pass / 1-Way `B`-Wire Cut Lower Bound on `Pure-F+` `INDEX_k` (`{x_0, x_1}` Only!)**:
    Any 1-pass `B`-word `w`-bit streaming algorithm (or 1-way Alice → Bob cut summary)
    computing bit `x_i` from `pureFPlusBitEnc x` and query `i : Fin k` forces `k ≤ B * w`. -/
theorem theorem_one_way_pure_fplus_index_lb (k B w : Nat)
    (summary : (Fin k → Bool) → Fin (2 ^ (B * w)))
    (decode : Fin (2 ^ (B * w)) → Fin k → Bool)
    (hcorr : ∀ (x : Fin k → Bool) (i : Fin k),
      decode (summary x) i =
        decide ((evalWord (pureFPlusBitEnc x) (probePoint i.val)).slot -
                (evalWord (pureFPlusBitEnc x) (probePoint (i.val + 1))).slot = 2)) :
    k ≤ B * w := by
  have hpow : 2 ^ k ≤ 2 ^ (B * w) := by
    apply sumFin_eq_card_of_inj (fun n : Fin (2 ^ k) => summary (bitsOfFin k n))
    intro a b hab
    apply bitsOfFin_injective k a b
    funext i
    have ha := hcorr (bitsOfFin k a) i
    have hb := hcorr (bitsOfFin k b) i
    rw [theorem_pure_fplus_index_k] at ha hb
    rw [hab] at ha
    have heq : decide (1 + (if bitsOfFin k a i then 1 else 0) = 2) =
        decide (1 + (if bitsOfFin k b i then 1 else 0) = 2) := ha.symm.trans hb
    cases h1 : bitsOfFin k a i <;> cases h2 : bitsOfFin k b i <;> simp [h1, h2] at heq <;> rfl
  exact le_of_pow2_le hpow

/-- **HEADLINE THEOREM #2 (`theorem_streaming_pass_cut_word_tradeoff`)**:
    Exact multi-pass streaming / narrow-cut trade-off over `Pure-F+` `EQ_k` and Thompson-$F$
    Commutator-`DISJ_k` histories (`[A(x), B(y)] =_F id ↔ DISJ_k x y`):
    1. Any `p`-pass `B`-wire `w`-bit `CutProtocol` deciding EITHER `Pure-F+` `EQ_k` OR
       Thompson-$F$ Commutator-`DISJ_k` forces **`k ≤ p * B * w`**.
    2. Any `p`-pass (`p ≥ 1`) `B`-word `w`-bit `StreamingAlgo` deciding EITHER `Pure-F+` `EQ_k`
       OR Thompson-$F$ Commutator-`DISJ_k` forces **`k ≤ (2 * p - 1) * B * w`**.
    3. Under word width `w ≤ c * logN` (`w = O(log N)`), even allowing `p` back-and-forth
       passes across a `B`-wire cut still forces **`k ≤ c * p * B * logN`** (`p · B = Ω(k / log N)`)! -/
theorem theorem_streaming_pass_cut_word_tradeoff (k p B w : Nat) :
    -- (1a) p-pass B-wire cut on Pure-F+ EQ_k
    (∀ (P : CutProtocol (Fin k → Bool) (Fin k → Bool) Bool B w p),
      (∀ x y, P.eval x y = true ↔
        ∀ pt : CanonPoint, evalWord (pureFPlusBitEnc x) pt = evalWord (pureFPlusBitEnc y) pt) →
      k ≤ p * B * w) ∧
    -- (1b) p-pass B-wire cut on Thompson-F Commutator-DISJ_k
    (∀ (P : CutProtocol (Fin k → Bool) (Fin k → Bool) Bool B w p),
      (∀ x y, P.eval x y = true ↔
        ∀ pt : CanonPoint, evalWord (commWord (wordA x) (wordB y)) pt = pt) →
      k ≤ p * B * w) ∧
    -- (2) p-pass (p ≥ 1) B-word w-bit StreamingAlgo on Commutator-DISJ_k (and EQ_k)
    (1 ≤ p →
      ∀ (alg : StreamingAlgo (Fin k → Bool) (Fin k → Bool) Bool p B w),
        (∀ x y, alg.eval x y = true ↔
          ∀ pt : CanonPoint, evalWord (commWord (wordA x) (wordB y)) pt = pt) →
        k ≤ (2 * p - 1) * B * w) ∧
    -- (3) Log-word regime corollary: w ≤ c * logN → p * B = Ω(k / logN)
    (∀ (c logN : Nat), w ≤ c * logN → k ≤ p * B * w → k ≤ c * p * B * logN) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    have hcorr : ∀ x y, P.eval x y = eqBits x y := by
      intro x y
      cases h : P.eval x y <;> cases he : eqBits x y
      · rfl
      · exfalso
        have hxy := (eqBits_eq_true_iff x y).1 he
        have hpt := (theorem_pure_fplus_enc_injective x y).2 hxy
        have ht := (hP x y).2 hpt
        rw [ht] at h; cases h
      · exfalso
        have hpt := (hP x y).1 h
        have hxy := (theorem_pure_fplus_enc_injective x y).1 hpt
        have ht := (eqBits_eq_true_iff x y).2 hxy
        rw [ht] at he; cases he
      · rfl
    exact le_of_pow2_le (theorem_cut_protocol_fooling_lb (eqFoolingSet k) P hcorr)
  · intro P hP
    have hcorr : ∀ x y, P.eval x y = DISJ x y := by
      intro x y
      cases h : P.eval x y <;> cases hd : DISJ x y
      · rfl
      · exfalso
        have hpt := (theorem_commutator_disj_k_exact x y).2 hd
        have ht := (hP x y).2 hpt
        rw [ht] at h; cases h
      · exfalso
        have hpt := (hP x y).1 h
        have hd' := (theorem_commutator_disj_k_exact x y).1 hpt
        rw [hd'] at hd; cases hd
      · rfl
    exact le_of_pow2_le (theorem_cut_protocol_fooling_lb (disjFoolingSet k) P hcorr)
  · intro hp alg halg
    have hcorr : ∀ x y, alg.eval x y = DISJ x y := by
      intro x y
      cases h : alg.eval x y <;> cases hd : DISJ x y
      · rfl
      · exfalso
        have hpt := (theorem_commutator_disj_k_exact x y).2 hd
        have ht := (halg x y).2 hpt
        rw [ht] at h; cases h
      · exfalso
        have hpt := (halg x y).1 h
        have hd' := (theorem_commutator_disj_k_exact x y).1 hpt
        rw [hd'] at hd; cases hd
      · rfl
    exact le_of_pow2_le (theorem_streaming_fooling_lb hp (disjFoolingSet k) alg hcorr)
  · intro c logN hw hklb
    have hmul : p * B * w ≤ p * B * (c * logN) := Nat.mul_le_mul_left (p * B) hw
    have hre : p * B * (c * logN) = c * p * B * logN := by
      calc p * B * (c * logN)
          = (p * B * c) * logN := (Nat.mul_assoc _ _ _).symm
        _ = (c * (p * B)) * logN := by rw [Nat.mul_comm (p * B) c]
        _ = c * p * B * logN := by rw [Nat.mul_assoc c p B]
    rw [hre] at hmul
    exact Nat.le_trans hklb hmul


/-! ============================================================================
    PART 3 — Axis 3: Las Vegas vs Deterministic Certificate-Size &
             Verification-Time Lower Bounds on `FPlusStabilizer` & Commutator-`DISJ_k`
    ============================================================================ -/

/-! ### Section 3A — Non-Interactive Sound Proof Systems & Las Vegas Cut Protocols -/

/-- Non-interactive cross-cut certificate verifier (`CertCheck : Proof → X × Y → Bool`):
    given a proof `π ∈ Fin (2^L)` (bit-length `L`), Alice locally runs `checkA π x` and
    Bob locally runs `checkB π y`; the combined check accepts iff both pass.
    **Soundness (Zero False Positives)**: `certCheck π x y = true → P x y = true`. -/
structure CrossCutCertSystem (X Y : Type) (P : X → Y → Bool) (L : Nat) where
  checkA : Fin (2 ^ L) → X → Bool
  checkB : Fin (2 ^ L) → Y → Bool
  hSound : ∀ (π : Fin (2 ^ L)) (x : X) (y : Y),
    (checkA π x && checkB π y) = true → P x y = true

def CrossCutCertSystem.certCheck {X Y : Type} {P : X → Y → Bool} {L : Nat}
    (S : CrossCutCertSystem X Y P L) (π : Fin (2 ^ L)) (x : X) (y : Y) : Bool :=
  S.checkA π x && S.checkB π y

/-- Las Vegas (zero-error randomized) cut protocol with `R > 0` public random coins and
    `L` communication bits per coin (`B = 1, w = L` or `p = L, B = 1, w = 1`):
    for every coin `r : Fin R`, runs a deterministic `L`-bit `CutProtocol` returning
    `Option Bool` (`none` = abort/retry, `some b` = certified answer) with **ZERO errors**! -/
structure LasVegasCutProtocol (X Y : Type) (P : X → Y → Bool) (R L : Nat) where
  hRpos : 0 < R
  proto : Fin R → CutProtocol X Y (Option Bool) 1 L 1
  hZeroErr : ∀ (r : Fin R) (x : X) (y : Y) (b : Bool),
    (proto r).eval x y = some b → b = P x y

/-- More general multi-round `L`-bit Las Vegas cut protocol (`L` 1-bit alternating rounds per coin!). -/
structure LasVegasMultiRoundCut (X Y : Type) (P : X → Y → Bool) (R L : Nat) where
  hRpos : 0 < R
  proto : Fin R → CutProtocol X Y (Option Bool) 1 1 L
  hZeroErr : ∀ (r : Fin R) (x : X) (y : Y) (b : Bool),
    (proto r).eval x y = some b → b = P x y

/-- **HEADLINE THEOREM #3 (`theorem_las_vegas_cert_bit_lower_bound`)**:
    Exact communication / fooling-set entropy lower bound for BOTH:
    1. **Sound Non-Interactive Proof Systems (`CertCheck`, zero false positives)**:
       Any sound cross-cut certificate system certifying `M` pairwise-distinguishable
       `Pure-F+` stabilizer equivalence classes (a size-`M` `1`-fooling set!) MUST use
       proof bit-length `L` satisfying **`M ≤ 2^L`**.
    2. **Las Vegas (Zero-Error Randomized, Multi-Round, Arbitrary Public Randomness `R`)**:
       Even with arbitrary public randomness `r : Fin R`, if every class `i : Fin M` is
       certified (`some true`) on at least `q` out of `R` coins in `≤ L` communication bits,
       then **`M * q ≤ R * 2^L`**!
       In particular, for standard Las Vegas success probability `≥ 1/2` (`R ≤ 2 * q`),
       **`M ≤ 2^(L + 1)`** (randomness saves at most **1 bit** over deterministic certificates!). -/
theorem theorem_las_vegas_cert_bit_lower_bound {X Y : Type} {P : X → Y → Bool} {M : Nat}
    (F : FoolingSet P true M) :
    -- (1) Non-interactive sound proof system (zero false positives)
    (∀ (L : Nat) (S : CrossCutCertSystem X Y P L)
       (proofOf : Fin M → Fin (2 ^ L)),
      (∀ i : Fin M, S.certCheck (proofOf i) (F.xOf i) (F.yOf i) = true) →
      M ≤ 2 ^ L) ∧
    -- (2) Las Vegas multi-round zero-error randomized cut protocol (arbitrary public coins R)
    (∀ (R L q : Nat) (LV : LasVegasMultiRoundCut X Y P R L),
      (∀ i : Fin M, q ≤ sumFin R (fun r =>
        if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true then 1 else 0)) →
      M * q ≤ R * 2 ^ L ∧ (R ≤ 2 * q → M ≤ 2 ^ (L + 1))) := by
  constructor
  · intro L S proofOf hcompl
    apply sumFin_eq_card_of_inj proofOf
    intro i j hij
    by_cases hne : i = j
    · exact hne
    · exfalso
      have hi := hcompl i
      have hj := hcompl j
      rw [hij] at hi
      simp only [CrossCutCertSystem.certCheck, Bool.and_eq_true] at hi hj
      have h1 : P (F.xOf i) (F.yOf j) = true :=
        S.hSound (proofOf j) (F.xOf i) (F.yOf j) (by simp [hi.1, hj.2])
      have h2 : P (F.xOf j) (F.yOf i) = true :=
        S.hSound (proofOf j) (F.xOf j) (F.yOf i) (by simp [hj.1, hi.2])
      rcases F.hOff i j hne with ha | hb
      · exact ha h1
      · exact hb h2
  · intro R L q LV hprob
    -- For each fixed coin r, at most 2^L fooling-set pairs can be certified as `some true`!
    have hperCoin : ∀ r : Fin R,
        sumFin M (fun i => if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true then 1 else 0) ≤
        2 ^ L := by
      intro r
      have hexp : L * 1 * 1 = L := by rw [Nat.mul_one, Nat.mul_one]
      let trOf : Fin M → Fin (2 ^ L) := fun i =>
        ⟨((LV.proto r).transcript (F.xOf i) (F.yOf i)).val,
          Nat.lt_of_lt_of_eq ((LV.proto r).transcript (F.xOf i) (F.yOf i)).isLt
            (congrArg (2 ^ ·) hexp)⟩
      -- Every transcript τ ∈ Fin (2^L) can certify AT MOST ONE fooling-set pair i!
      have hrow : ∀ i : Fin M,
          (if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true then 1 else 0) =
          sumFin (2 ^ L) (fun τ =>
            if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ then 1 else 0) := by
        intro i
        by_cases hev : (LV.proto r).eval (F.xOf i) (F.yOf i) = some true
        · simp only [hev, ↓reduceIte, true_and]
          have hge : 1 ≤ sumFin (2 ^ L) (fun τ => if trOf i = τ then 1 else 0) := by
            have hp := sumFin_pick (trOf i) (fun τ => if trOf i = τ then 1 else 0)
            simpa using hp
          have hle : sumFin (2 ^ L) (fun τ => if trOf i = τ then 1 else 0) ≤ 1 := by
            have := sumFin_indicator_le_one (fun τ => decide (trOf i = τ))
              (fun a b ha hb => (of_decide_eq_true ha).symm.trans (of_decide_eq_true hb))
            simpa using this
          omega
        · simp only [hev, ↓reduceIte, false_and]
          rw [sumFin_const, Nat.mul_zero]
      rw [sumFin_congr hrow, sumFin_swap]
      have hcol : ∀ τ : Fin (2 ^ L),
          sumFin M (fun i =>
            if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ then 1 else 0) ≤ 1 := by
        intro τ
        have huniq : ∀ i j : Fin M,
            decide ((LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ) = true →
            decide ((LV.proto r).eval (F.xOf j) (F.yOf j) = some true ∧ trOf j = τ) = true →
            i = j := by
          intro i j hi hj
          have ⟨hevi, hti⟩ := of_decide_eq_true hi
          have ⟨hevj, htj⟩ := of_decide_eq_true hj
          by_cases hne : i = j
          · exact hne
          · exfalso
            have htrEq : (LV.proto r).transcript (F.xOf i) (F.yOf i) =
                (LV.proto r).transcript (F.xOf j) (F.yOf j) := by
              apply Fin.ext
              have h1 := congrArg Fin.val (hti.trans htj.symm)
              exact h1
            obtain ⟨_, hrect1⟩ := theorem_cut_protocol_rectangle (LV.proto r)
              (F.xOf i) (F.xOf j) (F.yOf i) (F.yOf j) htrEq
            obtain ⟨_, hrect2⟩ := theorem_cut_protocol_rectangle (LV.proto r)
              (F.xOf j) (F.xOf i) (F.yOf j) (F.yOf i) htrEq.symm
            rw [hevi] at hrect1
            rw [hevj] at hrect2
            have hp1 := (LV.hZeroErr r (F.xOf i) (F.yOf j) true hrect1).symm
            have hp2 := (LV.hZeroErr r (F.xOf j) (F.yOf i) true hrect2).symm
            rcases F.hOff i j hne with ha | hb
            · exact ha hp1
            · exact hb hp2
        have h1 := sumFin_indicator_le_one
          (fun i => decide ((LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ)) huniq
        have hcongr : ∀ i : Fin M,
            (if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ then 1 else 0) =
            (if decide ((LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ) = true
             then 1 else 0) := by
          intro i
          by_cases h : (LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ <;> simp [h]
        rw [sumFin_congr hcongr]
        exact h1
      calc sumFin (2 ^ L) (fun τ => sumFin M (fun i =>
              if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true ∧ trOf i = τ then 1 else 0))
          ≤ sumFin (2 ^ L) (fun _ => 1) := sumFin_le hcol
        _ = 2 ^ L := by rw [sumFin_const, Nat.mul_one]
    have hmain : M * q ≤ R * 2 ^ L := by
      calc M * q
          = sumFin M (fun _ => q) := (sumFin_const M q).symm
        _ ≤ sumFin M (fun i => sumFin R (fun r =>
              if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true then 1 else 0)) :=
            sumFin_le hprob
        _ = sumFin R (fun r => sumFin M (fun i =>
              if (LV.proto r).eval (F.xOf i) (F.yOf i) = some true then 1 else 0)) :=
            sumFin_swap _
        _ ≤ sumFin R (fun _ => 2 ^ L) := sumFin_le hperCoin
        _ = R * 2 ^ L := sumFin_const R (2 ^ L)
    refine ⟨hmain, ?_⟩
    intro hhalf
    have h1 : M * R ≤ M * (2 * q) := Nat.mul_le_mul_left M hhalf
    have h2 : M * (2 * q) = 2 * (M * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
    have h3 : 2 * (M * q) ≤ 2 * (R * 2 ^ L) := Nat.mul_le_mul_left 2 hmain
    have h4 : 2 * (R * 2 ^ L) = R * 2 ^ (L + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, ← Nat.mul_assoc, Nat.mul_comm 2 R, Nat.mul_assoc]
    have hcomb : R * M ≤ R * 2 ^ (L + 1) := by
      rw [Nat.mul_comm R M]
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))
    exact Nat.le_of_mul_le_mul_left hcomb LV.hRpos

/-- **Concrete `Pure-F+` Stabilizer & Commutator-`DISJ_k` Certificate Lower Bound**:
    Specializing `theorem_las_vegas_cert_bit_lower_bound` to the `2^k` pairwise-distinguishable
    strictly-positive `Pure-F+` equivalence classes (`pureFPlusBitEnc x`) and the `2^k`
    commutator-`DISJ_k` classes (`[A(x), B(y)] =_F id`):
    - Any sound non-interactive proof system (`CertCheck`, zero false positives) certifying
      all `2^k` `Pure-F+` equivalence classes (or all `2^k` disjoint commutator classes) uses
      at least `k` proof bits (`k ≤ L`).
    - Any Las Vegas (zero-error randomized) cut protocol succeeding with probability `≥ 1/2`
      uses at least `k - 1` communication bits (`k ≤ L + 1`). -/
theorem theorem_fplus_stabilizer_cert_bit_lb (k L R q : Nat) :
    -- (1) Non-interactive sound certificate for Pure-F+ EQ_k classes
    (∀ (S : CrossCutCertSystem (Fin k → Bool) (Fin k → Bool) (@eqBits k) L)
       (proofOf : Fin (2 ^ k) → Fin (2 ^ L)),
      (∀ i, S.certCheck (proofOf i) (bitsOfFin k i) (bitsOfFin k i) = true) →
      k ≤ L) ∧
    -- (2) Las Vegas cut protocol for Pure-F+ EQ_k classes
    (∀ (LV : LasVegasMultiRoundCut (Fin k → Bool) (Fin k → Bool) (@eqBits k) R L),
      (∀ i, q ≤ sumFin R (fun r =>
        if (LV.proto r).eval (bitsOfFin k i) (bitsOfFin k i) = some true then 1 else 0)) →
      R ≤ 2 * q → k ≤ L + 1) ∧
    -- (3) Non-interactive sound certificate for Commutator-DISJ_k YES-instances
    (∀ (S : CrossCutCertSystem (Fin k → Bool) (Fin k → Bool) (@DISJ k) L)
       (proofOf : Fin (2 ^ k) → Fin (2 ^ L)),
      (∀ i, S.certCheck (proofOf i) (bitsOfFin k i) (fun j => !(bitsOfFin k i j)) = true) →
      k ≤ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S proofOf hcompl
    exact le_of_pow2_le ((theorem_las_vegas_cert_bit_lower_bound (eqFoolingSet k)).1 L S proofOf hcompl)
  · intro LV hprob hhalf
    exact le_of_pow2_le (((theorem_las_vegas_cert_bit_lower_bound (eqFoolingSet k)).2 R L q LV hprob).2 hhalf)
  · intro S proofOf hcompl
    exact le_of_pow2_le ((theorem_las_vegas_cert_bit_lower_bound (disjFoolingSet k)).1 L S proofOf hcompl)

/-- **Exact NP vs co-NP Asymmetry for Commutator-`DISJ_k`**:
    While certifying `[A(x), B(y)] =_F id` (YES-instance) forces `≥ k` bits deterministically
    and `≥ k - 1` bits under Las Vegas randomness (`theorem_las_vegas_cert_bit_lower_bound`),
    refuting `[A(x), B(y)] =_F id` (NO-instance: `DISJ x y = false`) admits an EXPLICIT
    sound non-interactive certificate of size `k` choices (`⌈log₂ k⌉` bits — just the single
    colliding coordinate `i : Fin k`!) verified in `1` local bit lookup per party! -/
theorem theorem_commutator_disj_no_cert_Ologk {k : Nat} (x y : Fin k → Bool) :
    (∃ i : Fin k, x i = true ∧ y i = true) ↔
      ¬ (∀ p : CanonPoint, evalWord (commWord (wordA x) (wordB y)) p = p) := by
  rw [theorem_commutator_disj_k_exact, DISJ_eq_true_iff]
  constructor
  · rintro ⟨i, hxi, hyi⟩ hall
    have h1 := hall i
    simp [hxi, hyi] at h1
  · intro hnot
    cases hex : existsFinBool (fun j => x j && y j)
    · exfalso
      apply hnot
      intro i
      cases hx : x i <;> cases hy : y i
      · rfl
      · rfl
      · rfl
      · exfalso
        have ht := (existsFinBool_eq_true (fun j => x j && y j)).2 ⟨i, by simp [hx, hy]⟩
        rw [ht] at hex; cases hex
    · obtain ⟨i, hi⟩ := (existsFinBool_eq_true (fun j => x j && y j)).1 hex
      simp only [Bool.and_eq_true] at hi
      exact ⟨i, hi⟩

/-! ### Section 3B — Distributional Discrepancy on `DISJ_k` (`|U| * |V| ≤ 2^k` vs `|DISJ_k^{-1}(1)| = 3^k`) -/

/-- Exact 1-monochromatic rectangle area bound on `DISJ_k`:
    for ANY subsets `U, V ⊆ Fin (2^k)` such that `∀ a b, U a → V b → DISJ (bitsOfFin k a) (bitsOfFin k b) = true`,
    `|U| * |V| ≤ 2^k`! -/
theorem theorem_disj_k_mono_rect_le_pow2 :
    ∀ (k : Nat) (U V : Fin (2 ^ k) → Bool),
      (∀ a b : Fin (2 ^ k), U a = true → V b = true →
        DISJ (bitsOfFin k a) (bitsOfFin k b) = true) →
      sumFin (2 ^ k) (fun a => if U a then 1 else 0) *
      sumFin (2 ^ k) (fun b => if V b then 1 else 0) ≤ 2 ^ k
  | 0, U, V, _ => by
    simp only [Nat.pow_zero, sumFin, Nat.zero_add]
    cases U ⟨0, by decide⟩ <;> cases V ⟨0, by decide⟩ <;> decide
  | k + 1, U, V, hmono => by
    let N := 2 ^ k
    have h2N : 2 ^ (k + 1) = N + N := by
      change 2 ^ (k + 1) = 2 ^ k + 2 ^ k; rw [Nat.pow_succ]; omega
    let U0 : Fin N → Bool := fun a => U ⟨a.val, by have := a.isLt; omega⟩
    let U1 : Fin N → Bool := fun a => U ⟨N + a.val, by have := a.isLt; omega⟩
    let V0 : Fin N → Bool := fun b => V ⟨b.val, by have := b.isLt; omega⟩
    let V1 : Fin N → Bool := fun b => V ⟨N + b.val, by have := b.isLt; omega⟩
    have hU : sumFin (2 ^ (k + 1)) (fun a => if U a then 1 else 0) =
        sumFin N (fun a => if U0 a then 1 else 0) + sumFin N (fun a => if U1 a then 1 else 0) := by
      rw [sumFin_eq_cast h2N, sumFin_add_split N N]
    have hV : sumFin (2 ^ (k + 1)) (fun b => if V b then 1 else 0) =
        sumFin N (fun b => if V0 b then 1 else 0) + sumFin N (fun b => if V1 b then 1 else 0) := by
      rw [sumFin_eq_cast h2N, sumFin_add_split N N]
    -- Helper: projection of DISJ_{k+1} onto the first k coordinates
    have hproj : ∀ (a b : Fin N) (ha hb : Nat) (hha : ha = 0 ∨ ha = 1) (hhb : hb = 0 ∨ hb = 1),
        DISJ (bitsOfFin (k + 1) ⟨ha * N + a.val, by
            have := a.isLt; rcases hha with rfl | rfl <;> omega⟩)
          (bitsOfFin (k + 1) ⟨hb * N + b.val, by
            have := b.isLt; rcases hhb with rfl | rfl <;> omega⟩) = true →
        DISJ (bitsOfFin k a) (bitsOfFin k b) = true := by
      intro a b ha hb hha hhb hd
      rw [DISJ_eq_true_iff] at hd ⊢
      intro i
      have hdi := hd ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simp only [bitsOfFin, i.isLt, ↓reduceDIte] at hdi
      have hmoda : (ha * N + a.val) % N = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      have hmodb : (hb * N + b.val) % N = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      have hfa : (⟨(ha * N + a.val) % N, Nat.mod_lt _ (pow2_pos k)⟩ : Fin N) = a := Fin.ext hmoda
      have hfb : (⟨(hb * N + b.val) % N, Nat.mod_lt _ (pow2_pos k)⟩ : Fin N) = b := Fin.ext hmodb
      rw [hfa, hfb] at hdi
      exact hdi
    -- Key dichotomy: either U1 is identically false OR V1 is identically false!
    by_cases hU1empty : existsFinBool U1 = false
    · have hU1zero : sumFin N (fun a => if U1 a then 1 else 0) = 0 := by
        have hle : sumFin N (fun a => if U1 a then 1 else 0) ≤ sumFin N (fun _ => 0) := by
          apply sumFin_le; intro a
          cases hua : U1 a
          · simp
          · exfalso
            have ht := (existsFinBool_eq_true U1).2 ⟨a, hua⟩
            rw [ht] at hU1empty; cases hU1empty
        rw [sumFin_const, Nat.mul_zero] at hle; omega
      have h00 : sumFin N (fun a => if U0 a then 1 else 0) *
          sumFin N (fun b => if V0 b then 1 else 0) ≤ N := by
        apply theorem_disj_k_mono_rect_le_pow2 k U0 V0
        intro a b hua hvb
        have hd := hmono ⟨a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩ hua hvb
        exact hproj a b 0 0 (Or.inl rfl) (Or.inl rfl) (by simpa using hd)
      have h01 : sumFin N (fun a => if U0 a then 1 else 0) *
          sumFin N (fun b => if V1 b then 1 else 0) ≤ N := by
        apply theorem_disj_k_mono_rect_le_pow2 k U0 V1
        intro a b hua hvb
        have hd := hmono ⟨a.val, by have := a.isLt; omega⟩ ⟨N + b.val, by have := b.isLt; omega⟩ hua hvb
        exact hproj a b 0 1 (Or.inl rfl) (Or.inr rfl) (by simpa using hd)
      rw [hU, hV, hU1zero, Nat.add_zero, Nat.mul_add, h2N]
      omega
    · have hU1true : existsFinBool U1 = true := by
        cases h : existsFinBool U1
        · exact absurd h hU1empty
        · rfl
      obtain ⟨a1, ha1⟩ := (existsFinBool_eq_true U1).1 hU1true
      -- Then V1 MUST be identically false!
      have hV1zero : sumFin N (fun b => if V1 b then 1 else 0) = 0 := by
        have hle : sumFin N (fun b => if V1 b then 1 else 0) ≤ sumFin N (fun _ => 0) := by
          apply sumFin_le; intro b
          cases hvb : V1 b
          · simp
          · exfalso
            have hd := hmono ⟨N + a1.val, by have := a1.isLt; omega⟩
              ⟨N + b.val, by have := b.isLt; omega⟩ ha1 hvb
            have htop := (DISJ_eq_true_iff _ _).1 hd ⟨k, Nat.lt_succ_self k⟩
            simp only [bitsOfFin, Nat.lt_irrefl, ↓reduceDIte] at htop
            have hdiva : (N + a1.val) / 2 ^ k = 1 := by
              have hpos : 0 < 2 ^ k := pow2_pos k
              have : N + a1.val = 2 ^ k * 1 + a1.val := by dsimp only [N]; omega
              rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt a1.isLt]
            have hdivb : (N + b.val) / 2 ^ k = 1 := by
              have hpos : 0 < 2 ^ k := pow2_pos k
              have : N + b.val = 2 ^ k * 1 + b.val := by dsimp only [N]; omega
              rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt]
            simp [hdiva, hdivb] at htop
        rw [sumFin_const, Nat.mul_zero] at hle; omega
      have h00 : sumFin N (fun a => if U0 a then 1 else 0) *
          sumFin N (fun b => if V0 b then 1 else 0) ≤ N := by
        apply theorem_disj_k_mono_rect_le_pow2 k U0 V0
        intro a b hua hvb
        have hd := hmono ⟨a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩ hua hvb
        exact hproj a b 0 0 (Or.inl rfl) (Or.inl rfl) (by simpa using hd)
      have h10 : sumFin N (fun a => if U1 a then 1 else 0) *
          sumFin N (fun b => if V0 b then 1 else 0) ≤ N := by
        apply theorem_disj_k_mono_rect_le_pow2 k U1 V0
        intro a b hua hvb
        have hd := hmono ⟨N + a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩ hua hvb
        exact hproj a b 1 0 (Or.inr rfl) (Or.inl rfl) (by simpa using hd)
      rw [hU, hV, hV1zero, Nat.add_zero, Nat.add_mul, h2N]
      omega

/-- Exact count of disjoint pairs in `{0, 1}^k × {0, 1}^k`: `|DISJ_k^{-1}(1)| = 3^k`! -/
theorem theorem_disj_k_yes_count_eq_pow3 :
    ∀ k : Nat,
      sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
        if DISJ (bitsOfFin k a) (bitsOfFin k b) then 1 else 0)) = 3 ^ k
  | 0 => by simp [sumFin, DISJ, existsFinBool]
  | k + 1 => by
    let N := 2 ^ k
    have h2N : 2 ^ (k + 1) = N + N := by
      change 2 ^ (k + 1) = 2 ^ k + 2 ^ k; rw [Nat.pow_succ]; omega
    have hsplit_inner : ∀ a : Fin (2 ^ (k + 1)),
        sumFin (2 ^ (k + 1)) (fun b => if DISJ (bitsOfFin (k + 1) a) (bitsOfFin (k + 1) b) then 1 else 0) =
        sumFin N (fun b => if DISJ (bitsOfFin (k + 1) a) (bitsOfFin (k + 1) ⟨b.val, by have := b.isLt; omega⟩) then 1 else 0) +
        sumFin N (fun b => if DISJ (bitsOfFin (k + 1) a) (bitsOfFin (k + 1) ⟨N + b.val, by have := b.isLt; omega⟩) then 1 else 0) := by
      intro a
      rw [sumFin_eq_cast h2N, sumFin_add_split N N]
    rw [sumFin_congr hsplit_inner, sumFin_add]
    rw [sumFin_eq_cast h2N, sumFin_add_split N N, sumFin_eq_cast h2N, sumFin_add_split N N]
    -- Helper: top-bit formula for DISJ_{k+1}
    have hdisj_step : ∀ (a b : Fin N) (ha hb : Nat) (hha : ha = 0 ∨ ha = 1) (hhb : hb = 0 ∨ hb = 1),
        DISJ (bitsOfFin (k + 1) ⟨ha * N + a.val, by
            have := a.isLt; rcases hha with rfl | rfl <;> omega⟩)
          (bitsOfFin (k + 1) ⟨hb * N + b.val, by
            have := b.isLt; rcases hhb with rfl | rfl <;> omega⟩) =
        if ha = 1 ∧ hb = 1 then false else DISJ (bitsOfFin k a) (bitsOfFin k b) := by
      intro a b ha hb hha hhb
      have hpos : 0 < N := pow2_pos k
      have hda : (ha * N + a.val) / 2 ^ k = ha := by
        change (ha * 2 ^ k + a.val) / 2 ^ k = ha
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
      have hdb : (hb * N + b.val) / 2 ^ k = hb := by
        change (hb * 2 ^ k + b.val) / 2 ^ k = hb
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      have hma : (ha * N + a.val) % N = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      have hmb : (hb * N + b.val) % N = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      simp only [DISJ, existsFinBool]
      have htop_eq : (bitsOfFin (k + 1) ⟨ha * N + a.val, by
            have := a.isLt; rcases hha with rfl | rfl <;> omega⟩ ⟨k, Nat.lt_succ_self k⟩ &&
          bitsOfFin (k + 1) ⟨hb * N + b.val, by
            have := b.isLt; rcases hhb with rfl | rfl <;> omega⟩ ⟨k, Nat.lt_succ_self k⟩) =
          decide (ha = 1 ∧ hb = 1) := by
        simp only [bitsOfFin, Nat.lt_irrefl, ↓reduceDIte, hda, hdb]
        rcases hha with rfl | rfl <;> rcases hhb with rfl | rfl <;> rfl
      have hlow_eq : (fun i : Fin k =>
          bitsOfFin (k + 1) ⟨ha * N + a.val, by
            have := a.isLt; rcases hha with rfl | rfl <;> omega⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
          bitsOfFin (k + 1) ⟨hb * N + b.val, by
            have := b.isLt; rcases hhb with rfl | rfl <;> omega⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          (fun i : Fin k => bitsOfFin k a i && bitsOfFin k b i) := by
        funext i
        simp only [bitsOfFin, i.isLt, ↓reduceDIte]
        have hfa : (⟨(ha * N + a.val) % N, Nat.mod_lt _ (pow2_pos k)⟩ : Fin N) = a := Fin.ext hma
        have hfb : (⟨(hb * N + b.val) % N, Nat.mod_lt _ (pow2_pos k)⟩ : Fin N) = b := Fin.ext hmb
        rw [hfa, hfb]
      rw [htop_eq, hlow_eq]
      rcases hha with rfl | rfl <;> rcases hhb with rfl | rfl <;> simp
    have h00 : sumFin N (fun a => sumFin N (fun b =>
        if DISJ (bitsOfFin (k + 1) ⟨a.val, by have := a.isLt; omega⟩)
                (bitsOfFin (k + 1) ⟨b.val, by have := b.isLt; omega⟩) then 1 else 0)) = 3 ^ k := by
      rw [← theorem_disj_k_yes_count_eq_pow3 k]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b
      have := hdisj_step a b 0 0 (Or.inl rfl) (Or.inl rfl)
      simp at this
      rw [this]
    have h10 : sumFin N (fun a => sumFin N (fun b =>
        if DISJ (bitsOfFin (k + 1) ⟨N + a.val, by have := a.isLt; omega⟩)
                (bitsOfFin (k + 1) ⟨b.val, by have := b.isLt; omega⟩) then 1 else 0)) = 3 ^ k := by
      rw [← theorem_disj_k_yes_count_eq_pow3 k]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b
      have := hdisj_step a b 1 0 (Or.inr rfl) (Or.inl rfl)
      simp at this
      rw [this]
    have h01 : sumFin N (fun a => sumFin N (fun b =>
        if DISJ (bitsOfFin (k + 1) ⟨a.val, by have := a.isLt; omega⟩)
                (bitsOfFin (k + 1) ⟨N + b.val, by have := b.isLt; omega⟩) then 1 else 0)) = 3 ^ k := by
      rw [← theorem_disj_k_yes_count_eq_pow3 k]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b
      have := hdisj_step a b 0 1 (Or.inl rfl) (Or.inr rfl)
      simp at this
      rw [this]
    have h11 : sumFin N (fun a => sumFin N (fun b =>
        if DISJ (bitsOfFin (k + 1) ⟨N + a.val, by have := a.isLt; omega⟩)
                (bitsOfFin (k + 1) ⟨N + b.val, by have := b.isLt; omega⟩) then 1 else 0)) = 0 := by
      have hcongr : ∀ a : Fin N, sumFin N (fun b =>
          if DISJ (bitsOfFin (k + 1) ⟨N + a.val, by have := a.isLt; omega⟩)
                  (bitsOfFin (k + 1) ⟨N + b.val, by have := b.isLt; omega⟩) then 1 else 0) = 0 := by
        intro a
        have h0 : ∀ b : Fin N,
            (if DISJ (bitsOfFin (k + 1) ⟨N + a.val, by have := a.isLt; omega⟩)
                     (bitsOfFin (k + 1) ⟨N + b.val, by have := b.isLt; omega⟩) then 1 else 0) = 0 := by
          intro b
          have := hdisj_step a b 1 1 (Or.inr rfl) (Or.inr rfl)
          simp only [Nat.one_mul, and_self, ↓reduceIte] at this
          rw [this]; rfl
        rw [sumFin_congr h0, sumFin_const, Nat.mul_zero]
      rw [sumFin_congr hcongr, sumFin_const, Nat.mul_zero]
    rw [h00, h10, h01, h11, Nat.pow_succ]
    omega

/-- **Distributional Discrepancy Lower Bound on `DISJ_k` (Average-Case Over Uniform Disjoint Pairs!)**:
    For ANY `L`-bit zero-error Las Vegas multi-round protocol `LV` over `DISJ_k` (`R > 0` public coins),
    even if `LV` only succeeds on an average fraction `1/2` of all `3^k` disjoint pairs `(x, y)`
    (distributional average-case!), it STILL forces:
      `3^k ≤ 2^(L + 1) * 2^k`  AND  `k ≤ 2 * (L + 1)`! -/
theorem theorem_distributional_disj_k_discrepancy_lb {k R L : Nat}
    (LV : LasVegasMultiRoundCut (Fin k → Bool) (Fin k → Bool) (@DISJ k) R L)
    (havg : R * 3 ^ k ≤ 2 * sumFin R (fun r =>
      sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
        if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true then 1 else 0)))) :
    3 ^ k ≤ 2 ^ (L + 1) * 2 ^ k ∧ k ≤ 2 * (L + 1) := by
  -- For EVERY fixed coin r, each transcript τ ∈ Fin (2^L) accepts a 1-monochromatic rectangle
  -- of size ≤ 2^k (by `theorem_disj_k_mono_rect_le_pow2`), so total YES pairs accepted on coin r ≤ 2^L * 2^k!
  have hperCoin : ∀ r : Fin R,
      sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
        if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true then 1 else 0)) ≤
      2 ^ L * 2 ^ k := by
    intro r
    have hexp : L * 1 * 1 = L := by rw [Nat.mul_one, Nat.mul_one]
    let trOf : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ L) := fun a b =>
      ⟨((LV.proto r).transcript (bitsOfFin k a) (bitsOfFin k b)).val,
        Nat.lt_of_lt_of_eq ((LV.proto r).transcript (bitsOfFin k a) (bitsOfFin k b)).isLt
          (congrArg (2 ^ ·) hexp)⟩
    -- Partition accepted pairs (a, b) by transcript τ ∈ Fin (2^L)
    have hsplit : ∀ a b : Fin (2 ^ k),
        (if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true then 1 else 0) =
        sumFin (2 ^ L) (fun τ =>
          if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
          then 1 else 0) := by
      intro a b
      by_cases hev : (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true
      · simp only [hev, ↓reduceIte, true_and]
        have hge : 1 ≤ sumFin (2 ^ L) (fun τ => if trOf a b = τ then 1 else 0) := by
          have hp := sumFin_pick (trOf a b) (fun τ => if trOf a b = τ then 1 else 0)
          simpa using hp
        have hle : sumFin (2 ^ L) (fun τ => if trOf a b = τ then 1 else 0) ≤ 1 := by
          have := sumFin_indicator_le_one (fun τ => decide (trOf a b = τ))
            (fun t1 t2 h1 h2 => (of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
          simpa using this
        omega
      · simp only [hev, ↓reduceIte, false_and]
        rw [sumFin_const, Nat.mul_zero]
    have hswap1 : sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
          if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true then 1 else 0)) =
        sumFin (2 ^ L) (fun τ => sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
          if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
          then 1 else 0))) := by
      have h1 : ∀ a : Fin (2 ^ k),
          sumFin (2 ^ k) (fun b =>
            if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true then 1 else 0) =
          sumFin (2 ^ L) (fun τ => sumFin (2 ^ k) (fun b =>
            if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
            then 1 else 0)) := by
        intro a
        rw [sumFin_congr (fun b => hsplit a b), sumFin_swap]
      rw [sumFin_congr h1, sumFin_swap]
    rw [hswap1]
    -- Bound each transcript's accepted set by U_τ × V_τ (1-monochromatic rectangle!)
    have hperTau : ∀ τ : Fin (2 ^ L),
        sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
          if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
          then 1 else 0)) ≤ 2 ^ k := by
      intro τ
      let U : Fin (2 ^ k) → Bool := fun a =>
        existsFinBool (fun b => decide ((LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ))
      let V : Fin (2 ^ k) → Bool := fun b =>
        existsFinBool (fun a => decide ((LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ))
      have hleUV : sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
          if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
          then 1 else 0)) ≤
          sumFin (2 ^ k) (fun a => if U a then 1 else 0) *
          sumFin (2 ^ k) (fun b => if V b then 1 else 0) := by
        have hprod : sumFin (2 ^ k) (fun a => if U a then 1 else 0) *
            sumFin (2 ^ k) (fun b => if V b then 1 else 0) =
            sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
              (if U a then 1 else 0) * (if V b then 1 else 0))) := by
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro a
          rw [sumFin_mul_left]
        rw [hprod]
        apply sumFin_le; intro a; apply sumFin_le; intro b
        by_cases h : (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
        · have hUa : U a = true := (existsFinBool_eq_true _).2 ⟨b, decide_eq_true h⟩
          have hVb : V b = true := (existsFinBool_eq_true _).2 ⟨a, decide_eq_true h⟩
          simp [h, hUa, hVb]
        · simp [h]
      have hmono : ∀ a b : Fin (2 ^ k), U a = true → V b = true →
          DISJ (bitsOfFin k a) (bitsOfFin k b) = true := by
        intro a b hUa hVb
        obtain ⟨b', hb'⟩ := (existsFinBool_eq_true _).1 hUa
        obtain ⟨a', ha'⟩ := (existsFinBool_eq_true _).1 hVb
        have ⟨heva, hta⟩ := of_decide_eq_true hb'
        have ⟨_, htb⟩ := of_decide_eq_true ha'
        have htrEq : (LV.proto r).transcript (bitsOfFin k a) (bitsOfFin k b') =
            (LV.proto r).transcript (bitsOfFin k a') (bitsOfFin k b) := by
          apply Fin.ext
          have h1 : (trOf a b').val = (trOf a' b).val := congrArg Fin.val (hta.trans htb.symm)
          exact h1
        obtain ⟨_, hrect⟩ := theorem_cut_protocol_rectangle (LV.proto r)
          (bitsOfFin k a) (bitsOfFin k a') (bitsOfFin k b') (bitsOfFin k b) htrEq
        rw [heva] at hrect
        exact (LV.hZeroErr r (bitsOfFin k a) (bitsOfFin k b) true hrect).symm
      exact Nat.le_trans hleUV (theorem_disj_k_mono_rect_le_pow2 k U V hmono)
    calc sumFin (2 ^ L) (fun τ => sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
            if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true ∧ trOf a b = τ
            then 1 else 0)))
        ≤ sumFin (2 ^ L) (fun _ => 2 ^ k) := sumFin_le hperTau
      _ = 2 ^ L * 2 ^ k := sumFin_const _ _
  have hsum : sumFin R (fun r =>
      sumFin (2 ^ k) (fun a => sumFin (2 ^ k) (fun b =>
        if (LV.proto r).eval (bitsOfFin k a) (bitsOfFin k b) = some true then 1 else 0))) ≤
      R * (2 ^ L * 2 ^ k) := by
    calc _ ≤ sumFin R (fun _ => 2 ^ L * 2 ^ k) := sumFin_le hperCoin
      _ = R * (2 ^ L * 2 ^ k) := sumFin_const _ _
  have hcomb : R * 3 ^ k ≤ R * (2 ^ (L + 1) * 2 ^ k) := by
    have h2 : 2 * (R * (2 ^ L * 2 ^ k)) = R * (2 ^ (L + 1) * 2 ^ k) := by
      calc 2 * (R * (2 ^ L * 2 ^ k))
          = (2 * R) * (2 ^ L * 2 ^ k) := (Nat.mul_assoc _ _ _).symm
        _ = (R * 2) * (2 ^ L * 2 ^ k) := by rw [Nat.mul_comm 2 R]
        _ = R * (2 * (2 ^ L * 2 ^ k)) := Nat.mul_assoc _ _ _
        _ = R * ((2 ^ L * 2) * 2 ^ k) := by rw [← Nat.mul_assoc 2 (2 ^ L) (2 ^ k), Nat.mul_comm 2 (2 ^ L)]
        _ = R * (2 ^ (L + 1) * 2 ^ k) := by rw [← Nat.pow_succ]
    exact Nat.le_trans havg (by rw [← h2]; exact Nat.mul_le_mul_left 2 hsum)
  have hpow3 : 3 ^ k ≤ 2 ^ (L + 1) * 2 ^ k := Nat.le_of_mul_le_mul_left hcomb LV.hRpos
  refine ⟨hpow3, ?_⟩
  -- Square both sides: 9^k ≤ 2^(2*(L+1)) * 4^k, and 2^k * 4^k = 8^k ≤ 9^k → k ≤ 2*(L+1)!
  have hsq : (3 ^ k) ^ 2 ≤ (2 ^ (L + 1) * 2 ^ k) ^ 2 := pow_le_pow_left hpow3 2
  have h9 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have h8 : 8 ^ k ≤ 9 ^ k := pow_le_pow_left (by decide : 8 ≤ 9) k
  have h8eq : 8 ^ k = 2 ^ k * 4 ^ k := by rw [← Nat.mul_pow]
  have hrhs : (2 ^ (L + 1) * 2 ^ k) ^ 2 = 2 ^ (2 * (L + 1)) * 4 ^ k := by
    have hA : (2 ^ (L + 1)) ^ 2 = 2 ^ (2 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hB : (2 ^ k) ^ 2 = 4 ^ k := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    rw [Nat.mul_pow, hA, hB]
  rw [h9, hrhs] at hsq
  have hcomb2 : 2 ^ k * 4 ^ k ≤ 2 ^ (2 * (L + 1)) * 4 ^ k := Nat.le_trans (by rw [← h8eq]; exact h8) hsq
  have h4pos : 0 < 4 ^ k := pow_pos_of_pos (by decide) k
  exact le_of_pow2_le (Nat.le_of_mul_le_mul_right hcomb2 h4pos)

/-! ### Section 3C — Las Vegas Cross-Partition Shared-Pointer Cell-Probe Simulation & Headline #4 -/

/-- Adaptive cross-partition cell-probe machine with `p` root pointers handed across the cut,
    memory size `S = 2^a` (`a`-bit addresses) of `w`-bit words, and `t` cross-partition
    cell probes returning `Option Out`:
    Alice prepares initial memory `memA : X → Fin (2^a) → Fin (2^w)` and `p` root pointers
    `ptrsA : X → Fin p → Fin (2^a)`. Bob receives `ptrsA x` and adaptively probes `t` cells
    (each time sending an `a`-bit address and receiving the `w`-bit cell word, plus arbitrary
    local writes/state on Bob's side!) before emitting `Option Out`. -/
inductive CrossPartitionQuery (a w : Nat) (Out : Type) : Nat → Type where
  | done (o : Option Out) : CrossPartitionQuery a w Out 0
  | probe {t : Nat}
      (addr : Fin (2 ^ a))
      (next : Fin (2 ^ w) → CrossPartitionQuery a w Out t) :
      CrossPartitionQuery a w Out (t + 1)

def CrossPartitionQuery.run {a w : Nat} {Out : Type}
    (mem : Fin (2 ^ a) → Fin (2 ^ w)) :
    {t : Nat} → CrossPartitionQuery a w Out t → Option Out
  | 0, .done o => o
  | _ + 1, .probe addr next => (next (mem addr)).run mem

def castCutProtocol {X Y Out : Type} {B w L1 L2 : Nat} (h : L1 = L2)
    (P : CutProtocol X Y Out B w L1) : CutProtocol X Y Out B w L2 := h ▸ P

theorem castCutProtocol_eval {X Y Out : Type} {B w L1 L2 : Nat} (h : L1 = L2)
    (P : CutProtocol X Y Out B w L1) (x : X) (y : Y) :
    (castCutProtocol h P).eval x y = P.eval x y := by
  subst h; rfl

/-- Bit-by-bit transmission of a `Fin (2^b)` message from Alice to Bob in `b` 1-bit rounds. -/
def sendBitsAlice {X Y Out : Type} :
    (b L : Nat) → (X → Fin (2 ^ b)) → (Fin (2 ^ b) → CutProtocol X Y Out 1 1 L) →
    CutProtocol X Y Out 1 1 (b + L)
  | 0, L, _, cont => castCutProtocol (Nat.zero_add L).symm (cont ⟨0, by simp⟩)
  | b + 1, L, msg, cont =>
      castCutProtocol (by omega : (b + L) + 1 = (b + 1) + L)
        (CutProtocol.aliceSend
          (fun x => ⟨(msg x).val / 2 ^ b, by
            have h : (msg x).val < 2 ^ b * 2 := Nat.lt_of_lt_of_eq (msg x).isLt (Nat.pow_succ 2 b)
            have h2 : (msg x).val / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by omega)
            exact Nat.lt_of_lt_of_eq h2 (by decide)⟩)
          (fun hi =>
            sendBitsAlice b L
              (fun x => ⟨(msg x).val % 2 ^ b, Nat.mod_lt _ (pow2_pos b)⟩)
              (fun lo => cont ⟨hi.val * 2 ^ b + lo.val, by
                have hhi : hi.val < 2 := Nat.lt_of_lt_of_eq hi.isLt (by decide)
                have hlo := lo.isLt
                have hstep : (hi.val + 1) * 2 ^ b ≤ 2 * 2 ^ b := Nat.mul_le_mul_right _ hhi
                rw [Nat.add_mul, Nat.one_mul (2 ^ b)] at hstep
                have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
                omega⟩)))

theorem sendBitsAlice_eval {X Y Out : Type} :
    ∀ (b L : Nat) (msg : X → Fin (2 ^ b)) (cont : Fin (2 ^ b) → CutProtocol X Y Out 1 1 L)
      (x : X) (y : Y),
      (sendBitsAlice b L msg cont).eval x y = (cont (msg x)).eval x y
  | 0, _, msg, cont, x, y => by
    have h0 : msg x = ⟨0, by simp⟩ := Fin.ext (by have := (msg x).isLt; simp at *)
    simp [sendBitsAlice, castCutProtocol_eval, h0]
  | b + 1, L, msg, cont, x, y => by
    simp only [sendBitsAlice, castCutProtocol_eval, CutProtocol.eval]
    rw [sendBitsAlice_eval]
    have hval : (msg x).val / 2 ^ b * 2 ^ b + (msg x).val % 2 ^ b = (msg x).val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hfin : (⟨(msg x).val / 2 ^ b * 2 ^ b + (msg x).val % 2 ^ b, by
        have hhi : (msg x).val / 2 ^ b < 2 := by
          have h : (msg x).val < 2 ^ b * 2 := Nat.lt_of_lt_of_eq (msg x).isLt (Nat.pow_succ 2 b)
          exact Nat.div_lt_of_lt_mul (by omega)
        have hlo := Nat.mod_lt (msg x).val (pow2_pos b)
        have hstep : ((msg x).val / 2 ^ b + 1) * 2 ^ b ≤ 2 * 2 ^ b := Nat.mul_le_mul_right _ hhi
        rw [Nat.add_mul, Nat.one_mul (2 ^ b)] at hstep
        have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩ : Fin (2 ^ (b + 1))) = msg x := Fin.ext hval
    rw [hfin]

/-- Bit-by-bit transmission of a `Fin (2^b)` message from Bob to Alice in `b` 1-bit rounds. -/
def sendBitsBob {X Y Out : Type} :
    (b L : Nat) → (Y → Fin (2 ^ b)) → (Fin (2 ^ b) → CutProtocol X Y Out 1 1 L) →
    CutProtocol X Y Out 1 1 (b + L)
  | 0, L, _, cont => castCutProtocol (Nat.zero_add L).symm (cont ⟨0, by simp⟩)
  | b + 1, L, msg, cont =>
      castCutProtocol (by omega : (b + L) + 1 = (b + 1) + L)
        (CutProtocol.bobSend
          (fun y => ⟨(msg y).val / 2 ^ b, by
            have h : (msg y).val < 2 ^ b * 2 := Nat.lt_of_lt_of_eq (msg y).isLt (Nat.pow_succ 2 b)
            have h2 : (msg y).val / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by omega)
            exact Nat.lt_of_lt_of_eq h2 (by decide)⟩)
          (fun hi =>
            sendBitsBob b L
              (fun y => ⟨(msg y).val % 2 ^ b, Nat.mod_lt _ (pow2_pos b)⟩)
              (fun lo => cont ⟨hi.val * 2 ^ b + lo.val, by
                have hhi : hi.val < 2 := Nat.lt_of_lt_of_eq hi.isLt (by decide)
                have hlo := lo.isLt
                have hstep : (hi.val + 1) * 2 ^ b ≤ 2 * 2 ^ b := Nat.mul_le_mul_right _ hhi
                rw [Nat.add_mul, Nat.one_mul (2 ^ b)] at hstep
                have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
                omega⟩)))

theorem sendBitsBob_eval {X Y Out : Type} :
    ∀ (b L : Nat) (msg : Y → Fin (2 ^ b)) (cont : Fin (2 ^ b) → CutProtocol X Y Out 1 1 L)
      (x : X) (y : Y),
      (sendBitsBob b L msg cont).eval x y = (cont (msg y)).eval x y
  | 0, _, msg, cont, x, y => by
    have h0 : msg y = ⟨0, by simp⟩ := Fin.ext (by have := (msg y).isLt; simp at *)
    simp [sendBitsBob, castCutProtocol_eval, h0]
  | b + 1, L, msg, cont, x, y => by
    simp only [sendBitsBob, castCutProtocol_eval, CutProtocol.eval]
    rw [sendBitsBob_eval]
    have hval : (msg y).val / 2 ^ b * 2 ^ b + (msg y).val % 2 ^ b = (msg y).val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hfin : (⟨(msg y).val / 2 ^ b * 2 ^ b + (msg y).val % 2 ^ b, by
        have hhi : (msg y).val / 2 ^ b < 2 := by
          have h : (msg y).val < 2 ^ b * 2 := Nat.lt_of_lt_of_eq (msg y).isLt (Nat.pow_succ 2 b)
          exact Nat.div_lt_of_lt_mul (by omega)
        have hlo := Nat.mod_lt (msg y).val (pow2_pos b)
        have hstep : ((msg y).val / 2 ^ b + 1) * 2 ^ b ≤ 2 * 2 ^ b := Nat.mul_le_mul_right _ hhi
        rw [Nat.add_mul, Nat.one_mul (2 ^ b)] at hstep
        have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩ : Fin (2 ^ (b + 1))) = msg y := Fin.ext hval
    rw [hfin]

def encodeOptBool : Option Bool → Fin (2 ^ 2)
  | none       => ⟨0, by decide⟩
  | some false => ⟨1, by decide⟩
  | some true  => ⟨2, by decide⟩

def decodeOptBool (v : Fin (2 ^ 2)) : Option Bool :=
  match v.val with
  | 0 => none
  | 1 => some false
  | _ => some true

theorem decode_encodeOptBool (o : Option Bool) : decodeOptBool (encodeOptBool o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Exact lossless simulation of a `t`-probe `CrossPartitionQuery a w Bool` in
    `t * (a + w) + 2` 1-bit communication rounds (Bob sends each `a`-bit probe address,
    Alice replies with the `w`-bit word, and Bob sends the 2-bit `Option Bool` outcome!). -/
def simCrossPartitionQuery {X Y : Type} {a w : Nat}
    (memA : X → Fin (2 ^ a) → Fin (2 ^ w)) :
    (t : Nat) → (Y → CrossPartitionQuery a w Bool t) →
    CutProtocol X Y (Option Bool) 1 1 (t * (a + w) + 2)
  | 0, qOf =>
      castCutProtocol (by omega : 2 + 0 = 0 * (a + w) + 2)
        (sendBitsBob 2 0
          (fun y => match qOf y with | .done o => encodeOptBool o)
          (fun code => CutProtocol.done (decodeOptBool code)))
  | t + 1, qOf =>
      let addrOf : Y → Fin (2 ^ a) := fun y =>
        match qOf y with | .probe addr _ => addr
      let nextOf : Fin (2 ^ w) → Y → CrossPartitionQuery a w Bool t := fun val y =>
        match qOf y with | .probe _ next => next val
      castCutProtocol (by
          have : (t + 1) * (a + w) + 2 = a + (w + (t * (a + w) + 2)) := by
            rw [Nat.succ_mul]; omega
          exact this.symm)
        (sendBitsBob a (w + (t * (a + w) + 2)) addrOf (fun addr =>
          sendBitsAlice w (t * (a + w) + 2) (fun x => memA x addr) (fun val =>
            simCrossPartitionQuery memA t (nextOf val))))

theorem simCrossPartitionQuery_eval {X Y : Type} {a w : Nat}
    (memA : X → Fin (2 ^ a) → Fin (2 ^ w)) :
    ∀ (t : Nat) (qOf : Y → CrossPartitionQuery a w Bool t) (x : X) (y : Y),
      (simCrossPartitionQuery memA t qOf).eval x y = (qOf y).run (memA x)
  | 0, qOf, x, y => by
    simp only [simCrossPartitionQuery, castCutProtocol_eval, sendBitsBob_eval, CutProtocol.eval]
    cases hq : qOf y with
    | done o => simp [CrossPartitionQuery.run, decode_encodeOptBool]
  | t + 1, qOf, x, y => by
    simp only [simCrossPartitionQuery, castCutProtocol_eval, sendBitsBob_eval, sendBitsAlice_eval]
    rw [simCrossPartitionQuery_eval]
    cases hq : qOf y with
    | probe addr next => simp [CrossPartitionQuery.run]

/-- Send `p` root pointers (`Fin p → Fin (2^a)`) from Alice to Bob in `p * a` 1-bit rounds. -/
def sendPointersAlice {X Y Out : Type} {a : Nat} :
    (p L : Nat) → (X → Fin p → Fin (2 ^ a)) →
    ((Fin p → Fin (2 ^ a)) → CutProtocol X Y Out 1 1 L) →
    CutProtocol X Y Out 1 1 (p * a + L)
  | 0, L, _, cont =>
      castCutProtocol (by simp) (cont (fun i => Fin.elim0 i))
  | p + 1, L, ptrs, cont =>
      castCutProtocol (by rw [Nat.succ_mul]; omega)
        (sendBitsAlice a (p * a + L)
          (fun x => ptrs x ⟨p, Nat.lt_succ_self p⟩)
          (fun lastPtr =>
            sendPointersAlice p L
              (fun x i => ptrs x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (fun initPtrs => cont (fun j =>
                if h : j.val < p then initPtrs ⟨j.val, h⟩ else lastPtr))))

theorem sendPointersAlice_eval {X Y Out : Type} {a : Nat} :
    ∀ (p L : Nat) (ptrs : X → Fin p → Fin (2 ^ a))
      (cont : (Fin p → Fin (2 ^ a)) → CutProtocol X Y Out 1 1 L) (x : X) (y : Y),
      (sendPointersAlice p L ptrs cont).eval x y = (cont (ptrs x)).eval x y
  | 0, _, ptrs, cont, x, y => by
    simp only [sendPointersAlice, castCutProtocol_eval]
    have hfun : (fun i : Fin 0 => Fin.elim0 i) = ptrs x := by funext i; exact Fin.elim0 i
    rw [hfun]
  | p + 1, L, ptrs, cont, x, y => by
    simp only [sendPointersAlice, castCutProtocol_eval, sendBitsAlice_eval]
    rw [sendPointersAlice_eval]
    have hfun : (fun j : Fin (p + 1) =>
        if h : j.val < p then ptrs x ⟨j.val, Nat.lt_succ_of_lt h⟩
        else ptrs x ⟨p, Nat.lt_succ_self p⟩) = ptrs x := by
      funext j
      by_cases hj : j.val < p
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        have heq : j = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp; have := j.isLt; omega)
        rw [heq]
    rw [hfun]

/-- **Las Vegas Cross-Partition Shared-Pointer Cell-Probe Machine**:
    - `R > 0` public random coins,
    - `p` root pointers handed across the cut (`Fin p → Fin (2^a)`),
    - Memory of `S = 2^a` cells of `w`-bit words,
    - At most `t` adaptive cross-partition cell probes per query,
    - Zero-error soundness (`hZeroErr`: whenever it outputs `some b`, `b = P x y`!). -/
structure LasVegasCrossPartitionMachine (X Y : Type) (P : X → Y → Bool) (R p a w t : Nat) where
  hRpos    : 0 < R
  memA     : Fin R → X → Fin (2 ^ a) → Fin (2 ^ w)
  ptrsA    : Fin R → X → Fin p → Fin (2 ^ a)
  queryB   : Fin R → (Fin p → Fin (2 ^ a)) → Y → CrossPartitionQuery a w Bool t
  hZeroErr : ∀ (r : Fin R) (x : X) (y : Y) (b : Bool),
    (queryB r (ptrsA r x) y).run (memA r x) = some b → b = P x y

def LasVegasCrossPartitionMachine.eval {X Y : Type} {P : X → Y → Bool} {R p a w t : Nat}
    (M : LasVegasCrossPartitionMachine X Y P R p a w t) (r : Fin R) (x : X) (y : Y) : Option Bool :=
  (M.queryB r (M.ptrsA r x) y).run (M.memA r x)

/-- **Lossless Las Vegas Cross-Partition Cell-Probe-to-Communication Simulation**:
    every `LasVegasCrossPartitionMachine` (`p` pointers, `S = 2^a`, `w`-bit words, `t` probes)
    compiles with ZERO error into a `LasVegasMultiRoundCut` of `p * a + t * (a + w) + 2` bits! -/
def theorem_lv_cellprobe_to_cut_protocol {X Y : Type} {P : X → Y → Bool} {R p a w t : Nat}
    (M : LasVegasCrossPartitionMachine X Y P R p a w t) :
    LasVegasMultiRoundCut X Y P R (p * a + (t * (a + w) + 2)) where
  hRpos := M.hRpos
  proto := fun r =>
    sendPointersAlice p (t * (a + w) + 2) (M.ptrsA r) (fun ptrs =>
      simCrossPartitionQuery (M.memA r) t (M.queryB r ptrs))
  hZeroErr := fun r x y b h => by
    rw [sendPointersAlice_eval, simCrossPartitionQuery_eval] at h
    exact M.hZeroErr r x y b h

theorem theorem_lv_cellprobe_to_cut_protocol_eval {X Y : Type} {P : X → Y → Bool} {R p a w t : Nat}
    (M : LasVegasCrossPartitionMachine X Y P R p a w t) (r : Fin R) (x : X) (y : Y) :
    ((theorem_lv_cellprobe_to_cut_protocol M).proto r).eval x y = M.eval r x y := by
  simp only [theorem_lv_cellprobe_to_cut_protocol, LasVegasCrossPartitionMachine.eval]
  rw [sendPointersAlice_eval, simCrossPartitionQuery_eval]

/-- **HEADLINE THEOREM #4 (`theorem_las_vegas_commutator_disj_probe_lb`)**:
    Randomness CANNOT compress the worst-case OR distributional average-case cross-partition
    verification lower bound of a Thompson-$F$ commutator `DISJ_k` query
    (`[A(x), B(y)] =_F id ↔ DISJ_k(x, y)`) below `Ω(k / log N)` cross-partition cell probes!
    Given ANY Las Vegas cross-partition machine (`R > 0` public coins, `p` shared root pointers,
    memory `S = 2^a`, word width `w`, `t` adaptive cross-partition probes) that is zero-error
    sound for Thompson-$F$ commutator identity `[A(x), B(y)] =_F id`:
    1. **Worst-Case Las Vegas Probe LB** (success prob `≥ 1/2` on each `(x, ¬x)`):
       `k ≤ p * a + t * (a + w) + 3`;
       when `2 * (p * a + 3) ≤ k` and `a + w ≤ c * logN`, **`k ≤ 2 * c * t * logN`** (`t = Ω(k / log N)`)!
    2. **Distributional Discrepancy Probe LB** (average-case success prob `≥ 1/2` over ALL `3^k`
       uniform disjoint Thompson-$F$ commutator pairs `[A(x), B(y)] =_F id`!):
       `k ≤ 2 * (p * a + t * (a + w) + 3)`;
       when `4 * (p * a + 3) ≤ k` and `a + w ≤ c * logN`, **`k ≤ 4 * c * t * logN`** (`t = Ω(k / log N)`)! -/
theorem theorem_las_vegas_commutator_disj_probe_lb {k R p a w t : Nat}
    (hRpos : 0 < R)
    (memA : Fin R → (Fin k → Bool) → Fin (2 ^ a) → Fin (2 ^ w))
    (ptrsA : Fin R → (Fin k → Bool) → Fin p → Fin (2 ^ a))
    (queryB : Fin R → (Fin p → Fin (2 ^ a)) → (Fin k → Bool) → CrossPartitionQuery a w Bool t)
    (hCommSound : ∀ (r : Fin R) (x y : Fin k → Bool) (b : Bool),
      (queryB r (ptrsA r x) y).run (memA r x) = some b →
      (b = true ↔ ∀ pt : CanonPoint, evalWord (commWord (wordA x) (wordB y)) pt = pt)) :
    -- (1) Worst-Case Las Vegas (zero-error randomized) Probe LB
    ((∀ i : Fin (2 ^ k), R ≤ 2 * sumFin R (fun r =>
        if (queryB r (ptrsA r (bitsOfFin k i)) (fun j => !(bitsOfFin k i j))).run
            (memA r (bitsOfFin k i)) = some true then 1 else 0)) →
      k ≤ p * a + t * (a + w) + 3 ∧
      (∀ c logN : Nat, 2 * (p * a + 3) ≤ k → a + w ≤ c * logN → k ≤ 2 * c * t * logN)) ∧
    -- (2) Distributional Discrepancy (average-case over uniform disjoint commutators) Probe LB
    ((R * 3 ^ k ≤ 2 * sumFin R (fun r =>
        sumFin (2 ^ k) (fun x => sumFin (2 ^ k) (fun y =>
          if (queryB r (ptrsA r (bitsOfFin k x)) (bitsOfFin k y)).run
              (memA r (bitsOfFin k x)) = some true then 1 else 0)))) →
      k ≤ 2 * (p * a + t * (a + w) + 3) ∧
      (∀ c logN : Nat, 4 * (p * a + 3) ≤ k → a + w ≤ c * logN → k ≤ 4 * c * t * logN)) := by
  let M : LasVegasCrossPartitionMachine (Fin k → Bool) (Fin k → Bool) (@DISJ k) R p a w t :=
    { hRpos := hRpos
      memA := memA
      ptrsA := ptrsA
      queryB := queryB
      hZeroErr := fun r x y b hrun => by
        have hiff := hCommSound r x y b hrun
        rw [theorem_commutator_disj_k_exact x y] at hiff
        cases b <;> cases hd : DISJ x y
        · rfl
        · exfalso; have h1 := hiff.2 hd; cases h1
        · exfalso; have h1 := hiff.1 rfl; rw [hd] at h1; cases h1
        · rfl }
  let LV := theorem_lv_cellprobe_to_cut_protocol M
  have hL : p * a + (t * (a + w) + 2) + 1 = p * a + t * (a + w) + 3 := by omega
  constructor
  · intro hwc
    let q := (R + 1) / 2
    have hq_half : R ≤ 2 * q := by omega
    have hq_le : ∀ i : Fin (2 ^ k), q ≤ sumFin R (fun r =>
        if (LV.proto r).eval ((disjFoolingSet k).xOf i) ((disjFoolingSet k).yOf i) = some true
        then 1 else 0) := by
      intro i
      have hi := hwc i
      have hcongr : sumFin R (fun r =>
          if (LV.proto r).eval ((disjFoolingSet k).xOf i) ((disjFoolingSet k).yOf i) = some true
          then 1 else 0) =
          sumFin R (fun r =>
            if M.eval r (bitsOfFin k i) (fun j => !(bitsOfFin k i j)) = some true
            then 1 else 0) := by
        apply sumFin_congr; intro r
        rw [theorem_lv_cellprobe_to_cut_protocol_eval]; rfl
      rw [hcongr]
      change q ≤ sumFin R (fun r =>
        if (queryB r (ptrsA r (bitsOfFin k i)) (fun j => !(bitsOfFin k i j))).run
            (memA r (bitsOfFin k i)) = some true then 1 else 0)
      omega
    have hlv := ((theorem_las_vegas_cert_bit_lower_bound (disjFoolingSet k)).2
      R (p * a + (t * (a + w) + 2)) q LV hq_le).2 hq_half
    have hklb : k ≤ p * a + t * (a + w) + 3 := by
      have h1 := le_of_pow2_le hlv
      omega
    refine ⟨hklb, ?_⟩
    intro c logN hcut haw
    have hmul : t * (a + w) ≤ t * (c * logN) := Nat.mul_le_mul_left t haw
    have h2t : 2 * (t * (a + w)) ≤ 2 * c * t * logN := by
      have hre : 2 * (t * (c * logN)) = 2 * c * t * logN := by
        calc 2 * (t * (c * logN))
            = 2 * ((c * t) * logN) := by rw [← Nat.mul_assoc t c logN, Nat.mul_comm t c]
          _ = 2 * c * t * logN := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [← hre]
      exact Nat.mul_le_mul_left 2 hmul
    omega
  · intro hdist
    have hdist' : R * 3 ^ k ≤ 2 * sumFin R (fun r =>
        sumFin (2 ^ k) (fun a0 => sumFin (2 ^ k) (fun b0 =>
          if (LV.proto r).eval (bitsOfFin k a0) (bitsOfFin k b0) = some true then 1 else 0))) := by
      have hcongr : sumFin R (fun r =>
          sumFin (2 ^ k) (fun a0 => sumFin (2 ^ k) (fun b0 =>
            if (LV.proto r).eval (bitsOfFin k a0) (bitsOfFin k b0) = some true then 1 else 0))) =
          sumFin R (fun r =>
          sumFin (2 ^ k) (fun a0 => sumFin (2 ^ k) (fun b0 =>
            if M.eval r (bitsOfFin k a0) (bitsOfFin k b0) = some true then 1 else 0))) := by
        apply sumFin_congr; intro r; apply sumFin_congr; intro a0; apply sumFin_congr; intro b0
        rw [theorem_lv_cellprobe_to_cut_protocol_eval]
      rw [hcongr]
      exact hdist
    have ⟨_, hklb0⟩ := theorem_distributional_disj_k_discrepancy_lb LV hdist'
    have hklb : k ≤ 2 * (p * a + t * (a + w) + 3) := by omega
    refine ⟨hklb, ?_⟩
    intro c logN hcut haw
    have hmul : t * (a + w) ≤ t * (c * logN) := Nat.mul_le_mul_left t haw
    have h4t : 4 * (t * (a + w)) ≤ 4 * c * t * logN := by
      have hre : 4 * (t * (c * logN)) = 4 * c * t * logN := by
        calc 4 * (t * (c * logN))
            = 4 * ((c * t) * logN) := by rw [← Nat.mul_assoc t c logN, Nat.mul_comm t c]
          _ = 4 * c * t * logN := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [← hre]
      exact Nat.mul_le_mul_left 4 hmul
    omega

end S8S10.CompressedWordCellProbeBounds

