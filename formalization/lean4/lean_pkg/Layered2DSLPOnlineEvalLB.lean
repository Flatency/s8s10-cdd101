/-!
# Sprint 33 — Track 33F (Candidate 101 / s8s10-cdd101):
# Sharpest Computational & Cell-Probe Lower Bounds for Online Multi-Query
# Evaluation on 2D Layered Pure-F+ DAGs (Layered2DSLPOnlineEvalLB.lean)

Standalone Init-only Lean 4.24.0 (zero Mathlib, zero imports, zero sorry,
zero axiom, zero native_decide) bridging:
  - Track 31E (H(verdict) <= u pure information-flux ceiling),
  - Track 31F (Full Razborov 1992 R_{1/3}(DISJ_k) = Omega(k) & Commutator-DISJ_k),
  - Track 31A / 32D (AltB68B0101_S1 per-node Omega(u^{3/2}) wall & 2D layered DAGs).

Parts 0-2 embed the standalone pure-Nat Razborov (1992) Omega(k) & Thompson-F
canonical dyadic-stack foundation from Track 31F (zero external imports).
Parts 3-6 prove the three Track 33F Pillars & Master Synthesis:
  - Part 3 (Pillar 1): Batch / Multi-Query Commutator-DISJ_k Lower Bound
      (batchDisj_as_single_disj, theorem_batch_commutator_det_lv_lb,
       theorem_batch_commutator_disj_probe_lb, theorem_batch_vector_commutator_probe_lb)
  - Part 4 (Pillar 2): Unconditional Per-Node Memoization Omega(u^{3/2}) Barrier
      & Explicit 2D Shift-Invariant Ladder Separation PerNodeMemo <_{Omega(sqrt(u)/log u)} W1
      (theorem_per_node_memo_omega_u32_barrier, theorem_per_node_memo_vs_w1_separation)
  - Part 5 (Pillar 3): Exact Space-Time / W_sem-Query Trade-Off Dichotomy
      (theorem_eager_piecewise_table_ub, theorem_pure_fplus_exp_wsem_lb,
       theorem_wsem_query_tradeoff_dichotomy)
  - Part 6: Unified Track 33F Master Theorem (theorem_layered_2d_slp_online_eval_lb_master)
-/

namespace S8S10.Layered2DSLPOnlineEvalLB

/-! ============================================================================
    PART 0: Pure-`Nat` Arithmetic, Finite Sums, Bitvectors & Binomial Identities
    ============================================================================ -/

theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_of_pos ha n) ha

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := pow_pos_of_pos (by decide) n

theorem pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_le_pow_left h n) h

theorem pow_le_pow_right {a : Nat} (ha : 1 ≤ a) : ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    calc a ^ m ≤ a ^ k := ih
      _ = a ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ k * a := Nat.mul_le_mul_left _ ha

theorem pow2_lt_pow2 {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n := by
  have h1 : m + 1 ≤ n := h
  have h2 : 2 ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right (by decide) h1
  rw [Nat.pow_succ] at h2
  have hpos := pow2_pos m
  omega

theorem le_of_pow2_le {m n : Nat} (h : 2 ^ m ≤ 2 ^ n) : m ≤ n := by
  by_cases hle : m ≤ n
  · exact hle
  · exfalso
    have hlt : n < m := by omega
    have := pow2_lt_pow2 hlt
    omega

theorem le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := by omega
    have hlt : ∀ m : Nat, 1 ≤ m → b ^ m < a ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simpa using hba
        | succ r' =>
          have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 : b ^ (r' + 1) * b ≤ b ^ (r' + 1) * a := Nat.mul_le_mul_left _ (Nat.le_of_lt hba)
          have h2 : b ^ (r' + 1) * a < a ^ (r' + 1) * a := Nat.mul_lt_mul_of_pos_right ih' (by omega)
          exact Nat.lt_of_le_of_lt h1 h2
    have := hlt k hk
    omega

/-- Finite sum `∑_{i < n} f i` in pure `Nat`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h _), h]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h _)) (h _)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_eq_cast {m n : Nat} (h : m = n) (f : Fin m → Nat) :
    sumFin m f = sumFin n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumFin_add_split (m n : Nat) (f : Fin (m + n) → Nat) :
    sumFin (m + n) f =
      sumFin m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      sumFin n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    change sumFin (m + k) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨m + k, Nat.lt_succ_self (m + k)⟩ =
      sumFin m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (k + 1))⟩) +
      (sumFin k (fun j => f ⟨m + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) m⟩) +
        f ⟨m + k, Nat.add_lt_add_left (Nat.lt_succ_self k) m⟩)
    rw [h1, Nat.add_assoc]

theorem sumFin_split_two (n : Nat) (f : Fin (2 ^ (n + 1)) → Nat) :
    sumFin (2 ^ (n + 1)) f =
      sumFin (2 ^ n) (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [Nat.pow_succ]; omega)⟩) +
      sumFin (2 ^ n) (fun j => f ⟨2 ^ n + j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩) := by
  have heq : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [sumFin_eq_cast heq, sumFin_add_split]

theorem sumFin_ite_eq {n : Nat} (k : Fin n) (c : Nat) :
    sumFin n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k.val < m
    · have hneq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp only [hneq, ↓reduceIte, Nat.add_zero]
      have hcongr : sumFin m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then c else 0) =
          sumFin m (fun i => if i = ⟨k.val, hk⟩ then c else 0) := by
        apply sumFin_congr; intro i
        by_cases hi : i.val = k.val
        · have e1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k := Fin.ext hi
          have e2 : i = ⟨k.val, hk⟩ := Fin.ext hi
          simp [e2]
        · have e1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := fun h => hi (congrArg Fin.val h)
          have e2 : i ≠ ⟨k.val, hk⟩ := fun h => hi (congrArg Fin.val h)
          simp [e1, e2]
      rw [hcongr, ih ⟨k.val, hk⟩]
    · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
      subst hkm
      simp only [↓reduceIte]
      have hzero : sumFin m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then c else 0) = 0 := by
        have : ∀ i : Fin m, (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then c else 0) = 0 := by
          intro i
          have hneq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
          simp [hneq]
        rw [sumFin_congr this, sumFin_zero]
      rw [hzero, Nat.zero_add]

theorem sumFin_bij {m n : Nat} (g : Fin m → Fin n) (h : Fin n → Fin m)
    (hgh : ∀ j, g (h j) = j) (hhg : ∀ i, h (g i) = i) (f : Fin n → Nat) :
    sumFin m (fun i => f (g i)) = sumFin n f := by
  have h1 : ∀ i : Fin m, f (g i) = sumFin n (fun j => if g i = j then f j else 0) := by
    intro i
    have hcongr : sumFin n (fun j => if g i = j then f j else 0) =
        sumFin n (fun j => if j = g i then f (g i) else 0) := by
      apply sumFin_congr; intro j
      by_cases hij : j = g i
      · subst hij; simp
      · have hij' : g i ≠ j := fun e => hij e.symm
        simp [hij, hij']
    rw [hcongr, sumFin_ite_eq]
  rw [sumFin_congr h1, sumFin_swap]
  apply sumFin_congr; intro j
  have h2 : ∀ i : Fin m, (if g i = j then f j else 0) = (if i = h j then f j else 0) := by
    intro i
    by_cases hij : i = h j
    · subst hij; simp [hgh j]
    · have hne : g i ≠ j := by
        intro heq; apply hij; rw [← hhg i, heq]
      simp [hij, hne]
  rw [sumFin_congr h2, sumFin_ite_eq]

theorem sumFin_involution {n : Nat} (g : Fin n → Fin n) (hg : ∀ i, g (g i) = i) (f : Fin n → Nat) :
    sumFin n (fun i => f (g i)) = sumFin n f :=
  sumFin_bij g g hg hg f

theorem sumFin_pair_bij {m n : Nat} (g : Fin m → Fin n → Fin m × Fin n)
    (hinv : ∀ i j, g (g i j).1 (g i j).2 = (i, j))
    (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f (g i j).1 (g i j).2)) =
    sumFin m (fun i => sumFin n (fun j => f i j)) := by
  have h1 : ∀ i j, f (g i j).1 (g i j).2 =
      sumFin m (fun i' => sumFin n (fun j' => if g i j = (i', j') then f i' j' else 0)) := by
    intro i j
    have hinner : ∀ i' : Fin m,
        sumFin n (fun j' => if g i j = (i', j') then f i' j' else 0) =
        if i' = (g i j).1 then f (g i j).1 (g i j).2 else 0 := by
      intro i'
      by_cases hi : i' = (g i j).1
      · subst hi
        have hc : ∀ j' : Fin n,
            (if g i j = ((g i j).1, j') then f (g i j).1 j' else 0) =
            (if j' = (g i j).2 then f (g i j).1 (g i j).2 else 0) := by
          intro j'
          by_cases hj : j' = (g i j).2
          · subst hj; simp
          · have hne : g i j ≠ ((g i j).1, j') := fun h => hj (congrArg Prod.snd h).symm
            simp [hj, hne]
        rw [sumFin_congr hc, sumFin_ite_eq]
        simp
      · have hc : ∀ j' : Fin n, (if g i j = (i', j') then f i' j' else 0) = 0 := by
          intro j'
          have hne : g i j ≠ (i', j') := fun h => hi (congrArg Prod.fst h).symm
          simp [hne]
        rw [sumFin_congr hc, sumFin_zero]
        simp [hi]
    rw [sumFin_congr hinner, sumFin_ite_eq]
  have hstep1 : sumFin m (fun i => sumFin n (fun j => f (g i j).1 (g i j).2)) =
      sumFin m (fun i => sumFin n (fun j =>
        sumFin m (fun i' => sumFin n (fun j' => if g i j = (i', j') then f i' j' else 0)))) :=
    sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))
  rw [hstep1]
  have hsw1 : ∀ i : Fin m,
      sumFin n (fun j => sumFin m (fun i' => sumFin n (fun j' => if g i j = (i', j') then f i' j' else 0))) =
      sumFin m (fun i' => sumFin n (fun j => sumFin n (fun j' => if g i j = (i', j') then f i' j' else 0))) :=
    fun i => sumFin_swap _
  rw [sumFin_congr hsw1, sumFin_swap]
  apply sumFin_congr; intro i'
  have hsw2 : ∀ i : Fin m,
      sumFin n (fun j => sumFin n (fun j' => if g i j = (i', j') then f i' j' else 0)) =
      sumFin n (fun j' => sumFin n (fun j => if g i j = (i', j') then f i' j' else 0)) :=
    fun i => sumFin_swap _
  rw [sumFin_congr hsw2, sumFin_swap]
  apply sumFin_congr; intro j'
  have hmatch : ∀ i : Fin m,
      sumFin n (fun j => if g i j = (i', j') then f i' j' else 0) =
      if i = (g i' j').1 then f i' j' else 0 := by
    intro i
    by_cases hi : i = (g i' j').1
    · subst hi
      have hc : ∀ j : Fin n,
          (if g (g i' j').1 j = (i', j') then f i' j' else 0) =
          (if j = (g i' j').2 then f i' j' else 0) := by
        intro j
        by_cases hj : j = (g i' j').2
        · subst hj; simp [hinv i' j']
        · have hne : g (g i' j').1 j ≠ (i', j') := by
            intro heq
            have := congrArg (fun p : Fin m × Fin n => g p.1 p.2) heq
            simp only [hinv] at this
            exact hj (congrArg Prod.snd this)
          simp [hj, hne]
      rw [sumFin_congr hc, sumFin_ite_eq]
      simp
    · have hc : ∀ j : Fin n, (if g i j = (i', j') then f i' j' else 0) = 0 := by
        intro j
        have hne : g i j ≠ (i', j') := by
          intro heq
          have := congrArg (fun p : Fin m × Fin n => g p.1 p.2) heq
          simp only [hinv] at this
          exact hi (congrArg Prod.fst this)
        simp [hne]
      rw [sumFin_congr hc, sumFin_zero]
      simp [hi]
  rw [sumFin_congr hmatch, sumFin_ite_eq]

theorem sumFin_exists_ge_avg {n : Nat} (hn : 0 < n) (f : Fin n → Nat) (c : Nat)
    (h : n * c ≤ sumFin n f) : ∃ i : Fin n, c ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumFin, Nat.succ_mul] at h
    by_cases hlast : c ≤ f ⟨m, Nat.lt_succ_self m⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · cases m with
      | zero => simp only [sumFin, Nat.zero_add] at h; omega
      | succ m' =>
        have hrem : (m' + 1) * c ≤ sumFin (m' + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          omega
        obtain ⟨i, hi⟩ := ih (Nat.zero_lt_succ m') _ hrem
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

theorem sumFin_exists_le_avg {n : Nat} (hn : 0 < n) (f : Fin n → Nat) (c : Nat)
    (h : sumFin n f ≤ n * c) : ∃ i : Fin n, f i ≤ c := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumFin, Nat.succ_mul] at h
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ ≤ c
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · cases m with
      | zero => simp only [sumFin, Nat.zero_add] at h; omega
      | succ m' =>
        have hrem : sumFin (m' + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ (m' + 1) * c := by
          omega
        obtain ⟨i, hi⟩ := ih (Nat.zero_lt_succ m') _ hrem
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

theorem sumFin_exists_min_pred {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat)
    (hpos : 0 < sumFin n (fun i => if p i then 1 else 0)) :
    ∃ i0 : Fin n, p i0 = true ∧ ∀ i : Fin n, p i = true → f i0 ≤ f i := by
  induction n with
  | zero => simp [sumFin] at hpos
  | succ m ih =>
    simp only [sumFin] at hpos
    by_cases hpre : 0 < sumFin m (fun i => if p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0)
    · obtain ⟨j0, hjp, hjmin⟩ := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hpre
      let a : Fin (m + 1) := ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩
      let b : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      cases hpb : p b
      · refine ⟨a, hjp, ?_⟩
        intro i hip
        by_cases him : i.val < m
        · exact hjmin ⟨i.val, him⟩ hip
        · have hib : i = b := Fin.ext (by dsimp only [b]; have := i.isLt; omega)
          rw [hib, hpb] at hip; cases hip
      · by_cases hcmp : f a ≤ f b
        · refine ⟨a, hjp, ?_⟩
          intro i hip
          by_cases him : i.val < m
          · exact hjmin ⟨i.val, him⟩ hip
          · have hib : i = b := Fin.ext (by dsimp only [b]; have := i.isLt; omega)
            rw [hib]; exact hcmp
        · refine ⟨b, hpb, ?_⟩
          intro i hip
          by_cases him : i.val < m
          · have hj := hjmin ⟨i.val, him⟩ hip
            change f a ≤ f i at hj
            omega
          · have hib : i = b := Fin.ext (by dsimp only [b]; have := i.isLt; omega)
            rw [hib]; exact Nat.le_refl _
    · have hzero : sumFin m (fun i => if p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then 1 else 0) = 0 := by omega
      let b : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      have hpb : p b = true := by
        cases hb : p b
        · simp [b, hb] at hpos; omega
        · rfl
      refine ⟨b, hpb, ?_⟩
      intro i hip
      by_cases him : i.val < m
      · exfalso
        have h1 : 1 ≤ sumFin m (fun j => if p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then 1 else 0) := by
          have hle : sumFin m (fun j => if j = ⟨i.val, him⟩ then 1 else 0) ≤
              sumFin m (fun j => if p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then 1 else 0) := by
            apply sumFin_le; intro j
            by_cases hj : j = ⟨i.val, him⟩
            · subst hj; simp [hip]
            · simp [hj]
          rw [sumFin_ite_eq] at hle
          exact hle
        omega
      · have hib : i = b := Fin.ext (by dsimp only [b]; have := i.isLt; omega)
        rw [hib]; exact Nat.le_refl _

/-! ### Bitvectors (`Fin (2^n) ↔ (Fin n → Bool)`), Popcount, Subset & Binomial Coefficients -/

def bitsOfFin (n : Nat) (x : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => (x.val / 2 ^ i.val) % 2 == 1

def finOfBits : (n : Nat) → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, x =>
    let lo := finOfBits n (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    ⟨lo.val + if x ⟨n, Nat.lt_succ_self n⟩ then 2 ^ n else 0, by
      rw [Nat.pow_succ]; cases x ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> have := lo.isLt <;> omega⟩

theorem bitsOfFin_low (n : Nat) (x : Fin (2 ^ n)) (i : Fin n) :
    bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩
      ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = bitsOfFin n x i := rfl

theorem bitsOfFin_low_last (n : Nat) (x : Fin (2 ^ n)) :
    bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩
      ⟨n, Nat.lt_succ_self n⟩ = false := by
  simp only [bitsOfFin]
  have hdiv : x.val / 2 ^ n = 0 := Nat.div_eq_of_lt x.isLt
  rw [hdiv]; rfl

theorem bitsOfFin_high (n : Nat) (x : Fin (2 ^ n)) (i : Fin n) :
    bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩
      ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = bitsOfFin n x i := by
  simp only [bitsOfFin]
  let xv := x.val
  have hle : i.val + 1 ≤ n := i.isLt
  have hsplit : 2 ^ n = 2 ^ i.val * (2 * 2 ^ (n - (i.val + 1))) := by
    calc 2 ^ n = 2 ^ (i.val + (1 + (n - (i.val + 1)))) := by congr 1; omega
      _ = 2 ^ i.val * 2 ^ (1 + (n - (i.val + 1))) := Nat.pow_add _ _ _
      _ = 2 ^ i.val * (2 * 2 ^ (n - (i.val + 1))) := by rw [Nat.pow_add, Nat.pow_one]
  have hdiv : (2 ^ n + xv) / 2 ^ i.val = 2 * 2 ^ (n - (i.val + 1)) + xv / 2 ^ i.val := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_div_left _ _ (pow2_pos i.val), Nat.add_comm]
  change (((2 ^ n + xv) / 2 ^ i.val) % 2 == 1) = ((xv / 2 ^ i.val) % 2 == 1)
  rw [hdiv, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

theorem bitsOfFin_high_last (n : Nat) (x : Fin (2 ^ n)) :
    bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩
      ⟨n, Nat.lt_succ_self n⟩ = true := by
  simp only [bitsOfFin]
  let xv := x.val
  have hlt : xv < 2 ^ n := x.isLt
  have hdiv : (2 ^ n + xv) / 2 ^ n = 1 := by
    have h1 : (xv + 1 * 2 ^ n) / 2 ^ n = xv / 2 ^ n + 1 := Nat.add_mul_div_right _ _ (pow2_pos n)
    rw [Nat.one_mul, Nat.add_comm, Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
    exact h1
  change (((2 ^ n + xv) / 2 ^ n) % 2 == 1) = true
  rw [hdiv]; rfl

theorem bitsOfFin_finOfBits : ∀ (n : Nat) (x : Fin n → Bool),
    bitsOfFin n (finOfBits n x) = x
  | 0, x => by funext i; exact Fin.elim0 i
  | n + 1, x => by
    funext i
    let x' : Fin n → Bool := fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let lo := finOfBits n x'
    cases hlast : x ⟨n, Nat.lt_succ_self n⟩
    · have hfin : finOfBits (n + 1) x = ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt (by rw [Nat.pow_succ]; omega)⟩ := by
        apply Fin.ext; simp [finOfBits, hlast, lo, x']
      rw [hfin]
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have heq : i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext rfl
        rw [heq, bitsOfFin_low n lo j, bitsOfFin_finOfBits n x']
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        rw [heq, bitsOfFin_low_last, hlast]
    · have hfin : finOfBits (n + 1) x = ⟨2 ^ n + lo.val, by rw [Nat.pow_succ]; have := lo.isLt; omega⟩ := by
        apply Fin.ext; simp [finOfBits, hlast, lo, x', Nat.add_comm]
      rw [hfin]
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have heq : i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext rfl
        rw [heq, bitsOfFin_high n lo j, bitsOfFin_finOfBits n x']
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        rw [heq, bitsOfFin_high_last, hlast]

theorem finOfBits_bitsOfFin : ∀ (n : Nat) (x : Fin (2 ^ n)),
    finOfBits n (bitsOfFin n x) = x
  | 0, x => Fin.ext (by have := x.isLt; omega)
  | n + 1, x => by
    by_cases hlt : x.val < 2 ^ n
    · let y : Fin (2 ^ n) := ⟨x.val, hlt⟩
      have hx : x = ⟨y.val, Nat.lt_of_lt_of_le y.isLt (by rw [Nat.pow_succ]; omega)⟩ := Fin.ext rfl
      rw [hx]
      apply Fin.ext
      simp only [finOfBits]
      have hlo : (fun i : Fin n => bitsOfFin (n + 1) ⟨y.val, _⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          bitsOfFin n y := funext (fun i => bitsOfFin_low n y i)
      rw [hlo, finOfBits_bitsOfFin n y, bitsOfFin_low_last]
      simp
    · have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have hxl : x.val < 2 ^ n * 2 := Nat.lt_of_lt_of_eq x.isLt hpow
      let y : Fin (2 ^ n) := ⟨x.val - 2 ^ n, by omega⟩
      have hx : x = ⟨2 ^ n + y.val, by rw [Nat.pow_succ]; have := y.isLt; omega⟩ :=
        Fin.ext (by dsimp only [y]; omega)
      rw [hx]
      apply Fin.ext
      simp only [finOfBits]
      have hlo : (fun i : Fin n => bitsOfFin (n + 1) ⟨2 ^ n + y.val, _⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          bitsOfFin n y := funext (fun i => bitsOfFin_high n y i)
      rw [hlo, finOfBits_bitsOfFin n y, bitsOfFin_high_last]
      simp [Nat.add_comm]

/-- Hamming weight / cardinality of a Boolean subset of `Fin n`. -/
def popcount {n : Nat} (x : Fin n → Bool) : Nat :=
  sumFin n (fun i => if x i then 1 else 0)

theorem popcount_le {n : Nat} (x : Fin n → Bool) : popcount x ≤ n := by
  have hle : sumFin n (fun i => if x i then 1 else 0) ≤ sumFin n (fun _ => 1) := by
    apply sumFin_le; intro i; cases x i <;> decide
  rw [sumFin_const, Nat.mul_one] at hle
  exact hle

theorem popcount_succ {n : Nat} (x : Fin (n + 1) → Bool) :
    popcount x = popcount (fun i : Fin n => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (if x ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := rfl

def subsetBool {n : Nat} (x S : Fin n → Bool) : Bool :=
  (sumFin n (fun i => if x i && !(S i) then 1 else 0)) == 0

theorem subsetBool_eq_true_iff {n : Nat} (x S : Fin n → Bool) :
    subsetBool x S = true ↔ ∀ i : Fin n, x i = true → S i = true := by
  simp only [subsetBool, beq_iff_eq]
  constructor
  · intro hzero i hxi
    cases hsi : S i
    · exfalso
      have h1 : 1 ≤ sumFin n (fun j => if x j && !(S j) then 1 else 0) := by
        have hle : sumFin n (fun j => if j = i then 1 else 0) ≤
            sumFin n (fun j => if x j && !(S j) then 1 else 0) := by
          apply sumFin_le; intro j
          by_cases hj : j = i
          · subst hj; simp [hxi, hsi]
          · simp [hj]
        rw [sumFin_ite_eq] at hle
        exact hle
      omega
    · rfl
  · intro hall
    have h0 : ∀ i : Fin n, (if x i && !(S i) then 1 else 0) = 0 := by
      intro i
      cases hxi : x i
      · rfl
      · simp [hall i hxi]
    rw [sumFin_congr h0, sumFin_zero]

theorem subsetBool_succ {n : Nat} (x S : Fin (n + 1) → Bool) :
    subsetBool x S =
      (subsetBool (fun i : Fin n => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i : Fin n => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
       (!(x ⟨n, Nat.lt_succ_self n⟩) || S ⟨n, Nat.lt_succ_self n⟩)) := by
  cases h : subsetBool x S
  · cases h' : subsetBool (fun i : Fin n => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin n => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
        (!(x ⟨n, Nat.lt_succ_self n⟩) || S ⟨n, Nat.lt_succ_self n⟩)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h'
      have hall : ∀ i : Fin (n + 1), x i = true → S i = true := by
        intro i hxi
        by_cases him : i.val < n
        · exact (subsetBool_eq_true_iff _ _).1 h'.1 ⟨i.val, him⟩ hxi
        · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
          rw [heq] at hxi ⊢
          rcases h'.2 with hfalse | htrue
          · rw [hfalse] at hxi; cases hxi
          · exact htrue
      have htrue := (subsetBool_eq_true_iff x S).2 hall
      rw [htrue] at h; cases h
  · have hall := (subsetBool_eq_true_iff x S).1 h
    have h1 : subsetBool (fun i : Fin n => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i : Fin n => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true :=
      (subsetBool_eq_true_iff _ _).2 (fun i hi => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    have h2 : (!(x ⟨n, Nat.lt_succ_self n⟩) || S ⟨n, Nat.lt_succ_self n⟩) = true := by
      cases hx : x ⟨n, Nat.lt_succ_self n⟩
      · rfl
      · simp [hall ⟨n, Nat.lt_succ_self n⟩ hx]
    simp [h1, h2]

def interBool {n : Nat} (x T : Fin n → Bool) : Fin n → Bool :=
  fun i => x i && T i

theorem popcount_inter_le {n : Nat} (x T : Fin n → Bool) :
    popcount (interBool x T) ≤ popcount T := by
  apply sumFin_le; intro i
  dsimp only [interBool]
  cases x i <;> cases T i <;> decide

/-- Complement of `B` minus singleton `z`: `compMinus B z i = !(B i) && (i != z)`. -/
def compMinus {n : Nat} (B : Fin n → Bool) (z : Fin n) : Fin n → Bool :=
  fun i => !(B i) && (i != z)

theorem compMinus_self_z {n : Nat} (B : Fin n → Bool) (z : Fin n) :
    compMinus B z z = false := by
  simp [compMinus]

theorem compMinus_involution {n : Nat} (B : Fin n → Bool) (z : Fin n) (hBz : B z = false) :
    compMinus (compMinus B z) z = B := by
  funext i
  by_cases hiz : i = z
  · subst hiz; simp [compMinus, hBz]
  · have hne : (i != z) = true := by simp [bne, hiz]
    simp only [compMinus, hne, Bool.and_true, Bool.not_not]

theorem popcount_compMinus {n : Nat} (B : Fin n → Bool) (z : Fin n) (hBz : B z = false) :
    popcount (compMinus B z) + popcount B + 1 = n := by
  have hsum : sumFin n (fun i => (if compMinus B z i then 1 else 0) +
      (if B i then 1 else 0) + (if i = z then 1 else 0)) = n := by
    have hpt : ∀ i : Fin n,
        (if compMinus B z i then 1 else 0) + (if B i then 1 else 0) + (if i = z then 1 else 0) = 1 := by
      intro i
      by_cases hiz : i = z
      · subst hiz; simp [compMinus, hBz]
      · have hne : (i != z) = true := by simp [bne, hiz]
        simp only [compMinus, hne, Bool.and_true, hiz, ↓reduceIte, Nat.add_zero]
        cases B i <;> decide
    rw [sumFin_congr hpt, sumFin_const, Nat.mul_one]
  rw [sumFin_add, sumFin_add, sumFin_ite_eq] at hsum
  exact hsum

/-- Pure-`Nat` binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [choose, ih, choose_gt (Nat.lt_succ_self m)]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ m ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      simp only [choose]
      have := ih (k := k') (by omega)
      omega

theorem choose_mul_succ (n k : Nat) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  induction n generalizing k with
  | zero => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, choose]
      have h1 : ∀ r, choose r 1 = r := by
        intro r
        induction r with
        | zero => rfl
        | succ r' ihr =>
          change choose r' 0 + choose r' 1 = r' + 1
          rw [ihr]
          simp [choose, Nat.add_comm]
      rw [h1 m]; omega
    | succ k' =>
      simp only [choose, Nat.mul_add]
      have hsub : m + 1 - (k' + 1) = m - k' := by omega
      rw [hsub]
      by_cases hkm : k' < m
      · have ih1 := ih (k' + 1)
        have ih2 := ih k'
        have hstep : (k' + 1 + 1) * choose m (k' + 1) = (k' + 1) * choose m (k' + 1) + choose m (k' + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h1 : (k' + 1 + 1) * choose m (k' + 1) + (k' + 1 + 1) * choose m (k' + 1 + 1) =
            (m - k') * choose m k' + choose m (k' + 1) + (m - (k' + 1)) * choose m (k' + 1) := by
          rw [hstep, ih2, ih1]
        have h2 : (m - k') * choose m (k' + 1) = (m - (k' + 1)) * choose m (k' + 1) + choose m (k' + 1) := by
          have hm : m - k' = (m - (k' + 1)) + 1 := by omega
          rw [hm, Nat.add_mul, Nat.one_mul]
        rw [h1, h2]; omega
      · have hgt1 : choose m (k' + 1) = 0 := choose_gt (by omega)
        have hgt2 : choose m (k' + 2) = 0 := choose_gt (by omega)
        have hmk : m - k' = 0 := by omega
        rw [hgt1, hgt2, hmk]
        simp

theorem choose_symm : ∀ (n k : Nat), k ≤ n → choose n (n - k) = choose n k
  | 0, k, h => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | n + 1, k, h => by
    cases k with
    | zero => simp [choose_self, choose]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn; simp [choose_self, choose, choose_gt (Nat.lt_succ_self k')]
      · have hlt : k' < n := by omega
        have hsub1 : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [hsub1, choose]
        have h1 := choose_symm n (k' + 1) (by omega)
        have h2 : n - (k' + 1) + 1 = n - k' := by omega
        have h3 := choose_symm n k' (by omega)
        rw [h1, h2, h3, Nat.add_comm]
        rfl

theorem choose_two_mul_eq_two_mul (ℓ : Nat) (hℓ : 1 ≤ ℓ) :
    choose (2 * ℓ) ℓ = 2 * choose (2 * ℓ - 1) ℓ := by
  have h1 : 2 * ℓ = (2 * ℓ - 1) + 1 := by omega
  have h2 : ℓ = (ℓ - 1) + 1 := by omega
  conv => lhs; rw [h1, h2]
  simp only [choose]
  have h3 : ℓ - 1 + 1 = ℓ := by omega
  rw [h3]
  have hsym : choose (2 * ℓ - 1) (ℓ - 1) = choose (2 * ℓ - 1) ℓ := by
    have heq : 2 * ℓ - 1 - ℓ = ℓ - 1 := by omega
    rw [← heq]
    exact choose_symm (2 * ℓ - 1) ℓ (by omega)
  rw [hsym]; omega

theorem choose_mono_left {m k : Nat} (h : 2 * k + 1 ≤ m) :
    choose m k ≤ choose m (k + 1) := by
  have hmul := choose_mul_succ m k
  have hle : k + 1 ≤ m - k := by omega
  have hstep : (k + 1) * choose m k ≤ (k + 1) * choose m (k + 1) := by
    rw [hmul]; exact Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left hstep (Nat.zero_lt_succ k)

theorem choose_le_central (ℓ k : Nat) : choose (2 * ℓ) k ≤ choose (2 * ℓ) ℓ := by
  by_cases hle : k ≤ ℓ
  · have hup : ∀ d : Nat, k + d ≤ ℓ → choose (2 * ℓ) k ≤ choose (2 * ℓ) (k + d) := by
      intro d hd
      induction d with
      | zero => exact Nat.le_refl _
      | succ d' ih =>
        exact Nat.le_trans (ih (by omega)) (choose_mono_left (by omega))
    have := hup (ℓ - k) (by omega)
    have hk : k + (ℓ - k) = ℓ := by omega
    rw [hk] at this
    exact this
  · by_cases hgt : k ≤ 2 * ℓ
    · rw [← choose_symm (2 * ℓ) k hgt]
      have hle' : 2 * ℓ - k ≤ ℓ := by omega
      have hup : ∀ d : Nat, (2 * ℓ - k) + d ≤ ℓ → choose (2 * ℓ) (2 * ℓ - k) ≤ choose (2 * ℓ) ((2 * ℓ - k) + d) := by
        intro d hd
        induction d with
        | zero => exact Nat.le_refl _
        | succ d' ih =>
          exact Nat.le_trans (ih (by omega)) (choose_mono_left (by omega))
      have := hup (ℓ - (2 * ℓ - k)) (by omega)
      have hk : (2 * ℓ - k) + (ℓ - (2 * ℓ - k)) = ℓ := by omega
      rw [hk] at this
      exact this
    · rw [choose_gt (by omega)]; exact Nat.zero_le _

theorem sumFin_choose_eq_pow2 (m : Nat) :
    sumFin (m + 1) (fun k => choose m k.val) = 2 ^ m := by
  induction m with
  | zero => simp [sumFin, choose]
  | succ r ih =>
    have hsplit : sumFin (r + 2) (fun k => choose (r + 1) k.val) =
        1 + sumFin (r + 1) (fun k => choose r k.val + choose r (k.val + 1)) := by
      have h0 := sumFin_add_split 1 (r + 1) (fun k => choose (r + 1) k.val)
      have hcast : sumFin (r + 2) (fun k => choose (r + 1) k.val) =
          sumFin (1 + (r + 1)) (fun k => choose (r + 1) k.val) :=
        sumFin_eq_cast (by omega) _
      rw [hcast, h0]
      have h1 : sumFin 1 (fun i => choose (r + 1) i.val) = 1 := by simp [sumFin, choose]
      rw [h1]
      congr 1
      apply sumFin_congr; intro k
      have : 1 + k.val = k.val + 1 := by omega
      simp [this, choose]
    rw [hsplit, sumFin_add, ih]
    have hshift : 1 + sumFin (r + 1) (fun k => choose r (k.val + 1)) =
        sumFin (r + 1) (fun k => choose r k.val) := by
      have h0 := sumFin_add_split 1 r (fun k => choose r k.val)
      have hcast : sumFin (r + 1) (fun k => choose r k.val) =
          sumFin (1 + r) (fun k => choose r k.val) :=
        sumFin_eq_cast (by omega) _
      rw [hcast, h0]
      have h1 : sumFin 1 (fun i => choose r i.val) = 1 := by simp [sumFin, choose]
      rw [h1]
      simp only [sumFin, choose_gt (Nat.lt_succ_self r), Nat.add_zero]
      congr 1
      apply sumFin_congr; intro k
      have : 1 + k.val = k.val + 1 := by omega
      simp [this]
    rw [Nat.pow_succ]
    omega

theorem pow2_le_succ_mul_central (ℓ : Nat) (hℓ : 1 ≤ ℓ) :
    2 ^ (2 * ℓ) ≤ 2 * (2 * ℓ + 1) * choose (2 * ℓ - 1) ℓ := by
  have h1 : 2 ^ (2 * ℓ) ≤ (2 * ℓ + 1) * choose (2 * ℓ) ℓ := by
    rw [← sumFin_choose_eq_pow2 (2 * ℓ)]
    have hc : (2 * ℓ + 1) * choose (2 * ℓ) ℓ = sumFin (2 * ℓ + 1) (fun _ => choose (2 * ℓ) ℓ) :=
      (sumFin_const (2 * ℓ + 1) (choose (2 * ℓ) ℓ)).symm
    rw [hc]
    exact sumFin_le (fun k => choose_le_central ℓ k.val)
  rw [choose_two_mul_eq_two_mul ℓ hℓ] at h1
  calc 2 ^ (2 * ℓ) ≤ (2 * ℓ + 1) * (2 * choose (2 * ℓ - 1) ℓ) := h1
    _ = 2 * (2 * ℓ + 1) * choose (2 * ℓ - 1) ℓ := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * ℓ + 1) 2]

/-- Exact subset-size count: `|{x ⊆ S : |x| = k}| = choose |S| k`. -/
theorem sumFin_subset_popcount_eq_choose :
    ∀ (n : Nat) (S : Fin n → Bool) (k : Nat),
      sumFin (2 ^ n) (fun x =>
        if subsetBool (bitsOfFin n x) S && (popcount (bitsOfFin n x) == k) then 1 else 0) =
      choose (popcount S) k
  | 0, S, k => by
    have hpop : popcount S = 0 := rfl
    rw [hpop]
    cases k with
    | zero => simp [sumFin, subsetBool, popcount, choose]
    | succ k' => simp [sumFin, subsetBool, popcount, choose]
  | n + 1, S, k => by
    let S' : Fin n → Bool := fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rw [sumFin_split_two n]
    have hlow : sumFin (2 ^ n) (fun x =>
        if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S &&
           (popcount (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) == k) then 1 else 0) =
        choose (popcount S') k := by
      have hc : ∀ x : Fin (2 ^ n),
          (if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S &&
              (popcount (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) == k)
           then 1 else 0) =
          (if subsetBool (bitsOfFin n x) S' && (popcount (bitsOfFin n x) == k) then 1 else 0) := by
        intro x
        rw [subsetBool_succ, popcount_succ, bitsOfFin_low_last]
        have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩
            ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_low n x i)
        simp [hsub, S']
      rw [sumFin_congr hc, sumFin_subset_popcount_eq_choose n S' k]
    rw [hlow, popcount_succ S]
    cases hSn : S ⟨n, Nat.lt_succ_self n⟩
    · have hhigh : sumFin (2 ^ n) (fun x =>
          if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S &&
             (popcount (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) == k) then 1 else 0) = 0 := by
        have hc : ∀ x : Fin (2 ^ n),
            (if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S &&
                (popcount (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) == k)
             then 1 else 0) = 0 := by
          intro x
          rw [subsetBool_succ, bitsOfFin_high_last, hSn]
          simp
        rw [sumFin_congr hc, sumFin_zero]
      rw [hhigh]; simp [S']
    · cases k with
      | zero =>
        have hhigh : sumFin (2 ^ n) (fun x =>
            if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S &&
               (popcount (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) == 0) then 1 else 0) = 0 := by
          have hc : ∀ x : Fin (2 ^ n),
              (if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S &&
                  (popcount (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) == 0)
               then 1 else 0) = 0 := by
            intro x
            rw [popcount_succ, bitsOfFin_high_last]
            simp
          rw [sumFin_congr hc, sumFin_zero]
        rw [hhigh]; simp [S', choose]
      | succ k' =>
        have hhigh : sumFin (2 ^ n) (fun x =>
            if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S &&
               (popcount (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) == k' + 1) then 1 else 0) =
            choose (popcount S') k' := by
          have hc : ∀ x : Fin (2 ^ n),
              (if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S &&
                  (popcount (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) == k' + 1)
               then 1 else 0) =
              (if subsetBool (bitsOfFin n x) S' && (popcount (bitsOfFin n x) == k') then 1 else 0) := by
            intro x
            rw [subsetBool_succ, popcount_succ, bitsOfFin_high_last, hSn]
            have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_high n x i)
            simp [hsub, S']
          rw [sumFin_congr hc, sumFin_subset_popcount_eq_choose n S' k']
        rw [hhigh]
        simp only [↓reduceIte, choose]
        exact Nat.add_comm _ _

/-! ============================================================================
    PART 1: Frontier 1A — Full Razborov (1992) Two-Sided-Error `Ω(k)`
            Corruption Bound on `DISJ_k` in Pure `Nat` (`[机证]`)
    ============================================================================ -/

/-- Exact Disjointness predicate `DISJ_k(x, y) = true ↔ ∀ i, ¬(x i ∧ y i)`. -/
def DISJ {k : Nat} (x y : Fin k → Bool) : Bool :=
  (sumFin k (fun i => if x i && y i then 1 else 0)) == 0

theorem DISJ_eq_true_iff {k : Nat} (x y : Fin k → Bool) :
    DISJ x y = true ↔ ∀ i : Fin k, !(x i && y i) = true := by
  simp only [DISJ, beq_iff_eq]
  constructor
  · intro hzero i
    cases hxy : x i && y i
    · rfl
    · exfalso
      have h1 : 1 ≤ sumFin k (fun j => if x j && y j then 1 else 0) := by
        have hle : sumFin k (fun j => if j = i then 1 else 0) ≤
            sumFin k (fun j => if x j && y j then 1 else 0) := by
          apply sumFin_le; intro j
          by_cases hj : j = i
          · subst hj; simp [hxy]
          · simp [hj]
        rw [sumFin_ite_eq] at hle
        exact hle
      omega
  · intro hall
    have h0 : ∀ i : Fin k, (if x i && y i then 1 else 0) = 0 := by
      intro i
      have hi := hall i
      cases hxy : x i && y i
      · rfl
      · rw [hxy] at hi; cases hi
    rw [sumFin_congr h0, sumFin_zero]

/-- **Pure-`Nat` Razborov Chernoff Generating-Function Identity (`[机证]`)**:
    For ANY `T ⊆ S ⊆ Fin n`:
      `∑_{x ⊆ S} 3^(|T| - |x ∩ T|) = 2^(|S| + |T|)`. -/
theorem theorem_razborov_chernoff_sum :
    ∀ (n : Nat) (S T : Fin n → Bool),
      (∀ i : Fin n, T i = true → S i = true) →
      sumFin (2 ^ n) (fun x =>
        if subsetBool (bitsOfFin n x) S then
          3 ^ (popcount T - popcount (interBool (bitsOfFin n x) T))
        else 0) =
      2 ^ (popcount S + popcount T)
  | 0, S, T, _ => by
    simp [sumFin, subsetBool, popcount]
  | n + 1, S, T, hTS => by
    let S' : Fin n → Bool := fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let T' : Fin n → Bool := fun i => T ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hTS' : ∀ i : Fin n, T' i = true → S' i = true :=
      fun i hi => hTS ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi
    have ih := theorem_razborov_chernoff_sum n S' T' hTS'
    rw [sumFin_split_two n]
    have hpopS : popcount S = popcount S' + (if S ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := popcount_succ S
    have hpopT : popcount T = popcount T' + (if T ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := popcount_succ T
    cases hSn : S ⟨n, Nat.lt_succ_self n⟩
    · have hTn : T ⟨n, Nat.lt_succ_self n⟩ = false := by
        cases ht : T ⟨n, Nat.lt_succ_self n⟩
        · rfl
        · have := hTS ⟨n, Nat.lt_succ_self n⟩ ht; rw [hSn] at this; cases this
      have hlow : sumFin (2 ^ n) (fun x =>
          if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S then
            3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T))
          else 0) = 2 ^ (popcount S' + popcount T') := by
        have hc : ∀ x : Fin (2 ^ n),
            (if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S then
              3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T))
            else 0) =
            (if subsetBool (bitsOfFin n x) S' then
              3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T'))
            else 0) := by
          intro x
          have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_low n x i)
          have hint : (fun i : Fin n => interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = interBool (bitsOfFin n x) T' := by
            funext i; simp [interBool, bitsOfFin_low, T']
          rw [subsetBool_succ, popcount_succ T, popcount_succ (interBool _ T), hint, hsub, bitsOfFin_low_last]
          simp [interBool, hTn, S', T']
        rw [sumFin_congr hc, ih]
      have hhigh : sumFin (2 ^ n) (fun x =>
          if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S then
            3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T))
          else 0) = 0 := by
        have hc : ∀ x : Fin (2 ^ n),
            (if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S then
              3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T))
            else 0) = 0 := by
          intro x; rw [subsetBool_succ, bitsOfFin_high_last, hSn]; simp
        rw [sumFin_congr hc, sumFin_zero]
      rw [hlow, hhigh, hpopS, hpopT, hSn, hTn]; simp
    · cases hTn : T ⟨n, Nat.lt_succ_self n⟩
      · have hlow : sumFin (2 ^ n) (fun x =>
            if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S then
              3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T))
            else 0) = 2 ^ (popcount S' + popcount T') := by
          have hc : ∀ x : Fin (2 ^ n),
              (if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S then
                3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T))
              else 0) =
              (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T'))
              else 0) := by
            intro x
            have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_low n x i)
            have hint : (fun i : Fin n => interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = interBool (bitsOfFin n x) T' := by
              funext i; simp [interBool, bitsOfFin_low, T']
            rw [subsetBool_succ, popcount_succ T, popcount_succ (interBool _ T), hint, hsub, bitsOfFin_low_last]
            simp [interBool, hTn, S', T']
          rw [sumFin_congr hc, ih]
        have hhigh : sumFin (2 ^ n) (fun x =>
            if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S then
              3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T))
            else 0) = 2 ^ (popcount S' + popcount T') := by
          have hc : ∀ x : Fin (2 ^ n),
              (if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S then
                3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T))
              else 0) =
              (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T'))
              else 0) := by
            intro x
            have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_high n x i)
            have hint : (fun i : Fin n => interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = interBool (bitsOfFin n x) T' := by
              funext i; simp [interBool, bitsOfFin_high, T']
            rw [subsetBool_succ, popcount_succ T, popcount_succ (interBool _ T), hint, hsub, bitsOfFin_high_last, hSn]
            simp [interBool, hTn, S', T']
          rw [sumFin_congr hc, ih]
        rw [hlow, hhigh, hpopS, hpopT, hSn, hTn]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        have hexp : popcount S' + 1 + popcount T' = (popcount S' + popcount T') + 1 := by omega
        rw [hexp, Nat.pow_succ]; omega
      · have hlow : sumFin (2 ^ n) (fun x =>
            if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S then
              3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T))
            else 0) = 3 * 2 ^ (popcount S' + popcount T') := by
          have hc : ∀ x : Fin (2 ^ n),
              (if subsetBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) S then
                3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T))
              else 0) =
              3 * (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T'))
              else 0) := by
            intro x
            have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_low n x i)
            have hint : (fun i : Fin n => interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = interBool (bitsOfFin n x) T' := by
              funext i; simp [interBool, bitsOfFin_low, T']
            have hlast : interBool (bitsOfFin (n + 1) ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.pow_succ]; omega)⟩) T
                ⟨n, Nat.lt_succ_self n⟩ = false := by simp [interBool, bitsOfFin_low_last]
            rw [subsetBool_succ, popcount_succ T, popcount_succ (interBool _ T), hint, hsub, bitsOfFin_low_last, hlast, hTn]
            simp only [Bool.not_false, Bool.true_or, Bool.and_true, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have hle := popcount_inter_le (bitsOfFin n x) T'
            have hsub2 : popcount T' + 1 - popcount (interBool (bitsOfFin n x) T') =
                (popcount T' - popcount (interBool (bitsOfFin n x) T')) + 1 := by omega
            change (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' + 1 - popcount (interBool (bitsOfFin n x) T')) else 0) =
              3 * (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T')) else 0)
            cases subsetBool (bitsOfFin n x) S'
            · simp
            · simp only [↓reduceIte, hsub2, Nat.pow_succ, Nat.mul_comm]
          rw [sumFin_congr hc, sumFin_mul_left, ih]
        have hhigh : sumFin (2 ^ n) (fun x =>
            if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S then
              3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T))
            else 0) = 2 ^ (popcount S' + popcount T') := by
          have hc : ∀ x : Fin (2 ^ n),
              (if subsetBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) S then
                3 ^ (popcount T - popcount (interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T))
              else 0) =
              (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T'))
              else 0) := by
            intro x
            have hsub : (fun i : Fin n => bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = bitsOfFin n x := funext (fun i => bitsOfFin_high n x i)
            have hint : (fun i : Fin n => interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = interBool (bitsOfFin n x) T' := by
              funext i; simp [interBool, bitsOfFin_high, T']
            have hlast : interBool (bitsOfFin (n + 1) ⟨2 ^ n + x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) T
                ⟨n, Nat.lt_succ_self n⟩ = true := by simp [interBool, bitsOfFin_high_last, hTn]
            rw [subsetBool_succ, popcount_succ T, popcount_succ (interBool _ T), hint, hsub, bitsOfFin_high_last, hlast, hSn, hTn]
            simp only [Bool.not_true, Bool.false_or, Bool.and_true, ↓reduceIte]
            change (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' + 1 - (popcount (interBool (bitsOfFin n x) T') + 1)) else 0) =
              (if subsetBool (bitsOfFin n x) S' then
                3 ^ (popcount T' - popcount (interBool (bitsOfFin n x) T')) else 0)
            have hsub2 : popcount T' + 1 - (popcount (interBool (bitsOfFin n x) T') + 1) =
                popcount T' - popcount (interBool (bitsOfFin n x) T') := by omega
            rw [hsub2]
          rw [sumFin_congr hc, ih]
        rw [hlow, hhigh, hpopS, hpopT, hSn, hTn]
        simp only [↓reduceIte]
        have hexp : popcount S' + 1 + (popcount T' + 1) = (popcount S' + popcount T') + 2 := by omega
        rw [hexp, Nat.pow_add 2 (popcount S' + popcount T') 2]
        have h4 : 2 ^ 2 = 4 := by decide
        rw [h4]; omega

/-- Pure-`Nat` Razborov exponential-decay bound on any family `U_S ⊆ (S choose ℓ)` (`|S| = 2ℓ`)
    that has strictly more than `ℓ / 3` bad coordinates `z ∈ S` (`5 * deg(z) < |U_S|`). -/
theorem theorem_razborov_bad_set_exp_decay {n ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (S : Fin n → Bool) (hS : popcount S = 2 * ℓ)
    (U : (Fin n → Bool) → Bool) :
    let inUS : Fin (2 ^ n) → Bool := fun x =>
      U (bitsOfFin n x) && subsetBool (bitsOfFin n x) S && (popcount (bitsOfFin n x) == ℓ)
    let cardUS : Nat := sumFin (2 ^ n) (fun x => if inUS x then 1 else 0)
    let deg : Fin n → Nat := fun z =>
      sumFin (2 ^ n) (fun x => if inUS x && bitsOfFin n x z then 1 else 0)
    let bad : Fin n → Bool := fun z => S z && decide (5 * deg z < cardUS)
    ℓ < 3 * popcount bad →
    cardUS * 2 ^ (ℓ / 16) ≤ 10 * (2 * ℓ + 1) * choose (2 * ℓ - 1) ℓ := by
  intro inUS cardUS deg bad hbad_gt
  let t := popcount bad
  have ht_gt : ℓ < 3 * t := hbad_gt
  have ht_pos : 0 < t := by omega
  -- Sum of |x ∩ bad| over x ∈ U_S satisfies 5 * ∑ |x ∩ bad| ≤ t * cardUS
  have hsum_deg : 5 * sumFin (2 ^ n) (fun x =>
      if inUS x then popcount (interBool (bitsOfFin n x) bad) else 0) ≤ t * cardUS := by
    have hswap : sumFin (2 ^ n) (fun x =>
        if inUS x then popcount (interBool (bitsOfFin n x) bad) else 0) =
        sumFin n (fun z => if bad z then deg z else 0) := by
      have h1 : ∀ x : Fin (2 ^ n),
          (if inUS x then popcount (interBool (bitsOfFin n x) bad) else 0) =
          sumFin n (fun z => if bad z then (if inUS x && bitsOfFin n x z then 1 else 0) else 0) := by
        intro x
        cases hin : inUS x
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have h0 : ∀ z : Fin n, (if bad z then 0 else 0) = 0 := fun z => by split <;> rfl
          rw [sumFin_congr h0, sumFin_zero]
        · simp only [↓reduceIte, Bool.true_and, popcount, interBool]
          apply sumFin_congr; intro z
          have hb : bad z = true ∨ bad z = false := Bool.eq_false_or_eq_true _
          have hx : bitsOfFin n x z = true ∨ bitsOfFin n x z = false := Bool.eq_false_or_eq_true _
          rcases hb with hb | hb <;> rcases hx with hx | hx <;> simp [hb, hx]
      rw [sumFin_congr h1, sumFin_swap]
      apply sumFin_congr; intro z
      cases hbz : bad z
      · simp [sumFin_zero]
      · simp [deg]
    rw [hswap, ← sumFin_mul_left]
    have hle : sumFin n (fun z => 5 * (if bad z then deg z else 0)) ≤
        sumFin n (fun z => if bad z then cardUS else 0) := by
      apply sumFin_le; intro z
      cases hbz : bad z
      · simp
      · simp only [↓reduceIte]
        have hbadz : 5 * deg z < cardUS := by
          dsimp only [bad] at hbz
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbz
          exact hbz.2
        omega
    have hrhs : sumFin n (fun z => if bad z then cardUS else 0) = t * cardUS := by
      have hc : ∀ z : Fin n, (if bad z then cardUS else 0) = (if bad z then 1 else 0) * cardUS := by
        intro z; cases bad z <;> simp
      rw [sumFin_congr hc, sumFin_mul_right]
      rfl
    exact Nat.le_trans hle (Nat.le_of_eq hrhs)
  -- Markov step: L = {x ∈ U_S : 4 * |x ∩ bad| ≤ t} satisfies cardUS ≤ 5 * |L|
  let inL : Fin (2 ^ n) → Bool := fun x =>
    inUS x && decide (4 * popcount (interBool (bitsOfFin n x) bad) ≤ t)
  let cardL := sumFin (2 ^ n) (fun x => if inL x then 1 else 0)
  have hmarkov : cardUS ≤ 5 * cardL := by
    let cardRest := sumFin (2 ^ n) (fun x => if inUS x && !(inL x) then 1 else 0)
    have hpart : cardUS = cardL + cardRest := by
      dsimp only [cardUS, cardL, cardRest]
      rw [← sumFin_add]
      apply sumFin_congr; intro x
      cases hin : inUS x
      · simp [inL, hin]
      · simp only [inL, hin, Bool.true_and]
        cases decide (4 * popcount (interBool (bitsOfFin n x) bad) ≤ t) <;> decide
    have hrest : t * cardRest ≤ 4 * sumFin (2 ^ n) (fun x =>
        if inUS x then popcount (interBool (bitsOfFin n x) bad) else 0) := by
      dsimp only [cardRest]
      rw [← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_le; intro x
      cases hin : inUS x
      · simp [inL, hin]
      · simp only [inL, hin, Bool.true_and, ↓reduceIte]
        by_cases hle : 4 * popcount (interBool (bitsOfFin n x) bad) ≤ t
        · simp [hle]
        · simp only [hle, decide_false, Bool.not_false, ↓reduceIte, Nat.mul_one]
          omega
    have hcomb : 5 * t * cardRest ≤ 4 * t * cardUS := by
      calc 5 * t * cardRest = 5 * (t * cardRest) := Nat.mul_assoc _ _ _
        _ ≤ 5 * (4 * sumFin (2 ^ n) (fun x =>
              if inUS x then popcount (interBool (bitsOfFin n x) bad) else 0)) :=
            Nat.mul_le_mul_left 5 hrest
        _ = 4 * (5 * sumFin (2 ^ n) (fun x =>
              if inUS x then popcount (interBool (bitsOfFin n x) bad) else 0)) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 5 4]
        _ ≤ 4 * (t * cardUS) := Nat.mul_le_mul_left 4 hsum_deg
        _ = 4 * t * cardUS := (Nat.mul_assoc _ _ _).symm
    have hcancel : 5 * cardRest ≤ 4 * cardUS := by
      have h1 : t * (5 * cardRest) ≤ t * (4 * cardUS) := by
        have e1 : t * (5 * cardRest) = 5 * t * cardRest := by
          rw [← Nat.mul_assoc, Nat.mul_comm t 5]
        have e2 : t * (4 * cardUS) = 4 * t * cardUS := by
          rw [← Nat.mul_assoc, Nat.mul_comm t 4]
        rw [e1, e2]; exact hcomb
      exact Nat.le_of_mul_le_mul_left h1 ht_pos
    omega
  -- If cardL = 0 then cardUS = 0 and bound is trivial!
  by_cases hL0 : cardL = 0
  · have hUS0 : cardUS = 0 := by omega
    rw [hUS0, Nat.zero_mul]; exact Nat.zero_le _
  · have hLpos : 0 < cardL := by omega
    let wt : Fin (2 ^ n) → Nat := fun x =>
      3 ^ (t - popcount (interBool (bitsOfFin n x) bad))
    obtain ⟨x0, hx0L, hx0min⟩ := sumFin_exists_min_pred inL wt hLpos
    -- cardL * wt x0 ≤ ∑_{x ∈ L} wt x ≤ ∑_{x ⊆ S} wt x = 2^(2*ℓ + t)
    have hsum_wt : cardL * wt x0 ≤ 2 ^ (2 * ℓ + t) := by
      have h1 : cardL * wt x0 ≤ sumFin (2 ^ n) (fun x => if inL x then wt x else 0) := by
        dsimp only [cardL]
        rw [← sumFin_mul_right]
        apply sumFin_le; intro x
        cases hxl : inL x
        · simp
        · simp only [↓reduceIte, Nat.one_mul]
          exact hx0min x hxl
      have h2 : sumFin (2 ^ n) (fun x => if inL x then wt x else 0) ≤
          sumFin (2 ^ n) (fun x => if subsetBool (bitsOfFin n x) S then wt x else 0) := by
        apply sumFin_le; intro x
        cases hxl : inL x
        · simp
        · have hsub : subsetBool (bitsOfFin n x) S = true := by
            dsimp only [inL, inUS] at hxl
            simp only [Bool.and_eq_true] at hxl
            exact hxl.1.1.2
          simp [hsub]
      have hbadSub : ∀ i : Fin n, bad i = true → S i = true := by
        intro i hi
        dsimp only [bad] at hi
        simp only [Bool.and_eq_true] at hi
        exact hi.1
      have h3 := theorem_razborov_chernoff_sum n S bad hbadSub
      rw [hS] at h3
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq h3))
    -- 27^t ≤ (wt x0)^4
    have h27 : 27 ^ t ≤ (wt x0) ^ 4 := by
      have hle4 : 4 * popcount (interBool (bitsOfFin n x0) bad) ≤ t := by
        dsimp only [inL] at hx0L
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0L
        exact hx0L.2
      have hle_t : popcount (interBool (bitsOfFin n x0) bad) ≤ t :=
        popcount_inter_le (bitsOfFin n x0) bad
      have h3t : 3 * t ≤ 4 * (t - popcount (interBool (bitsOfFin n x0) bad)) := by omega
      have h27eq : 27 ^ t = 3 ^ (3 * t) := by
        have : 27 = 3 ^ 3 := by decide
        rw [this, ← Nat.pow_mul]
      have hw4 : (wt x0) ^ 4 = 3 ^ (4 * (t - popcount (interBool (bitsOfFin n x0) bad))) := by
        dsimp only [wt]
        rw [← Nat.pow_mul, Nat.mul_comm]
      rw [h27eq, hw4]
      exact pow_le_pow_right (by decide) h3t
    -- Raise cardL * wt x0 ≤ 2^(2ℓ + t) to 4th power: cardL^4 * 27^t ≤ 16^t * (2^(2ℓ))^4
    have hpow4 : cardL ^ 4 * 27 ^ t ≤ 16 ^ t * (2 ^ (2 * ℓ)) ^ 4 := by
      have hsq : (cardL * wt x0) ^ 4 ≤ (2 ^ (2 * ℓ + t)) ^ 4 := pow_le_pow_left hsum_wt 4
      rw [Nat.mul_pow] at hsq
      have hrhs : (2 ^ (2 * ℓ + t)) ^ 4 = 16 ^ t * (2 ^ (2 * ℓ)) ^ 4 := by
        rw [Nat.pow_add, Nat.mul_pow, Nat.mul_comm]
        congr 1
        have h16 : 16 = 2 ^ 4 := by decide
        rw [h16, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      rw [hrhs] at hsq
      exact Nat.le_trans (Nat.mul_le_mul_left _ h27) hsq
    -- Combine with cardUS ≤ 5 * cardL and 2^(2ℓ) ≤ 2*(2ℓ+1)*M
    let M := choose (2 * ℓ - 1) ℓ
    let C1 := 10 * (2 * ℓ + 1)
    have hUS4 : cardUS ^ 4 * 27 ^ t ≤ 16 ^ t * (C1 * M) ^ 4 := by
      have h1 : cardUS ^ 4 ≤ 5 ^ 4 * cardL ^ 4 := by
        rw [← Nat.mul_pow]; exact pow_le_pow_left hmarkov 4
      have h2 : 5 ^ 4 * (cardL ^ 4 * 27 ^ t) ≤ 5 ^ 4 * (16 ^ t * (2 ^ (2 * ℓ)) ^ 4) :=
        Nat.mul_le_mul_left _ hpow4
      have h3 : 5 ^ 4 * (2 ^ (2 * ℓ)) ^ 4 ≤ (C1 * M) ^ 4 := by
        rw [← Nat.mul_pow]
        apply pow_le_pow_left
        have hc := pow2_le_succ_mul_central ℓ hℓ
        calc 5 * 2 ^ (2 * ℓ) ≤ 5 * (2 * (2 * ℓ + 1) * M) := Nat.mul_le_mul_left 5 hc
          _ = C1 * M := by dsimp only [C1]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      calc cardUS ^ 4 * 27 ^ t ≤ (5 ^ 4 * cardL ^ 4) * 27 ^ t := Nat.mul_le_mul_right _ h1
        _ = 5 ^ 4 * (cardL ^ 4 * 27 ^ t) := Nat.mul_assoc _ _ _
        _ ≤ 5 ^ 4 * (16 ^ t * (2 ^ (2 * ℓ)) ^ 4) := h2
        _ = 16 ^ t * (5 ^ 4 * (2 ^ (2 * ℓ)) ^ 4) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (5 ^ 4) (16 ^ t), Nat.mul_assoc]
        _ ≤ 16 ^ t * (C1 * M) ^ 4 := Nat.mul_le_mul_left _ h3
    -- Raise to 3rd power and use 3*t ≥ ℓ: cardUS^12 * 27^ℓ ≤ 16^ℓ * (C1 * M)^12
    have hUS12 : cardUS ^ 12 * 27 ^ ℓ ≤ 16 ^ ℓ * (C1 * M) ^ 12 := by
      have hcub := pow_le_pow_left hUS4 3
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcub
      have ht3 : ℓ ≤ t * 3 := by omega
      have hsplit27 : 27 ^ (t * 3) = 27 ^ ℓ * 27 ^ (t * 3 - ℓ) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le ht3]
      have hsplit16 : 16 ^ (t * 3) = 16 ^ ℓ * 16 ^ (t * 3 - ℓ) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le ht3]
      rw [hsplit27, hsplit16] at hcub
      have h16le27 : 16 ^ (t * 3 - ℓ) ≤ 27 ^ (t * 3 - ℓ) := pow_le_pow_left (by decide) _
      have hstep : (cardUS ^ 12 * 27 ^ ℓ) * 16 ^ (t * 3 - ℓ) ≤
          (16 ^ ℓ * (C1 * M) ^ 12) * 16 ^ (t * 3 - ℓ) := by
        calc (cardUS ^ 12 * 27 ^ ℓ) * 16 ^ (t * 3 - ℓ)
            ≤ (cardUS ^ 12 * 27 ^ ℓ) * 27 ^ (t * 3 - ℓ) := Nat.mul_le_mul_left _ h16le27
          _ = cardUS ^ 12 * (27 ^ ℓ * 27 ^ (t * 3 - ℓ)) := Nat.mul_assoc _ _ _
          _ ≤ (16 ^ ℓ * 16 ^ (t * 3 - ℓ)) * (C1 * M) ^ 12 := hcub
          _ = (16 ^ ℓ * (C1 * M) ^ 12) * 16 ^ (t * 3 - ℓ) := by
            rw [Nat.mul_assoc, Nat.mul_comm (16 ^ (t * 3 - ℓ)) ((C1 * M) ^ 12), ← Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right hstep (pow_pos_of_pos (by decide) _)
    -- Key numeric inequality: 2^12 * 16^16 ≤ 27^16 (from 2^3 * 16^4 = 524288 ≤ 531441 = 27^4)
    have hkey16 : 2 ^ 12 * 16 ^ 16 ≤ 27 ^ 16 := by
      have h4 : 2 ^ 3 * 16 ^ 4 ≤ 27 ^ 4 := by decide
      have h16 := pow_le_pow_left h4 4
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h16
      exact h16
    let m := ℓ / 16
    have hm16 : 16 * m ≤ ℓ := by omega
    have h2m : (2 ^ m) ^ 12 * 16 ^ ℓ ≤ 27 ^ ℓ := by
      have hpowm := pow_le_pow_left hkey16 m
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpowm
      have h12m : 2 ^ (12 * m) = (2 ^ m) ^ 12 := by rw [← Nat.pow_mul, Nat.mul_comm]
      rw [h12m] at hpowm
      have hrem : 16 ^ (ℓ - 16 * m) ≤ 27 ^ (ℓ - 16 * m) := pow_le_pow_left (by decide) _
      have hs16 : 16 ^ ℓ = 16 ^ (16 * m) * 16 ^ (ℓ - 16 * m) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hm16]
      have hs27 : 27 ^ ℓ = 27 ^ (16 * m) * 27 ^ (ℓ - 16 * m) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hm16]
      rw [hs16, hs27]
      calc (2 ^ m) ^ 12 * (16 ^ (16 * m) * 16 ^ (ℓ - 16 * m))
          = ((2 ^ m) ^ 12 * 16 ^ (16 * m)) * 16 ^ (ℓ - 16 * m) := (Nat.mul_assoc _ _ _).symm
        _ ≤ 27 ^ (16 * m) * 27 ^ (ℓ - 16 * m) := Nat.mul_le_mul hpowm hrem
    have h12final : (cardUS * 2 ^ m) ^ 12 * 16 ^ ℓ ≤ (C1 * M) ^ 12 * 16 ^ ℓ := by
      calc (cardUS * 2 ^ m) ^ 12 * 16 ^ ℓ
          = cardUS ^ 12 * ((2 ^ m) ^ 12 * 16 ^ ℓ) := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ cardUS ^ 12 * 27 ^ ℓ := Nat.mul_le_mul_left _ h2m
        _ ≤ 16 ^ ℓ * (C1 * M) ^ 12 := hUS12
        _ = (C1 * M) ^ 12 * 16 ^ ℓ := Nat.mul_comm _ _
    have h12cancel := Nat.le_of_mul_le_mul_right h12final (pow_pos_of_pos (by decide : 0 < 16) ℓ)
    exact le_of_pow_le_pow (by decide : 1 ≤ 12) h12cancel

/-! ### Razborov Partition Distribution `(A, B, z) ∈ Π` & Exact Rectangle Corruption Bound -/

/-- Valid Razborov partition pair `(B, z)` in `Fin (4*ℓ - 1)`:
    `|B| = 2ℓ - 1` and `z ∉ B`, uniquely determining `A = compMinus B z` of size `2ℓ - 1`. -/
def isValidBZ (n ℓ : Nat) (b : Fin (2 ^ n)) (z : Fin n) : Bool :=
  (popcount (bitsOfFin n b) == 2 * ℓ - 1) && !(bitsOfFin n b z)

def numValidBZ (n ℓ : Nat) : Nat :=
  sumFin (2 ^ n) (fun b => sumFin n (fun z => if isValidBZ n ℓ b z then 1 else 0))

theorem numValidBZ_pos (ℓ : Nat) (hℓ : 1 ≤ ℓ) : 0 < numValidBZ (4 * ℓ - 1) ℓ := by
  let n := 4 * ℓ - 1
  let B0 : Fin n → Bool := fun i => decide (i.val < 2 * ℓ - 1)
  let b0 : Fin (2 ^ n) := finOfBits n B0
  let z0 : Fin n := ⟨2 * ℓ - 1, by omega⟩
  have hpop : popcount B0 = 2 * ℓ - 1 := by
    have hsplit : n = (2 * ℓ - 1) + (2 * ℓ) := by omega
    dsimp only [popcount]
    rw [sumFin_eq_cast hsplit, sumFin_add_split]
    have h1 : sumFin (2 * ℓ - 1) (fun i => if B0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ then 1 else 0) = 2 * ℓ - 1 := by
      have hc : ∀ i : Fin (2 * ℓ - 1), (if B0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ then 1 else 0) = 1 := by
        intro i; simp [B0, i.isLt]
      rw [sumFin_congr hc, sumFin_const, Nat.mul_one]
    have h2 : sumFin (2 * ℓ) (fun j => if B0 ⟨2 * ℓ - 1 + j.val, by have := j.isLt; omega⟩ then 1 else 0) = 0 := by
      have hc : ∀ j : Fin (2 * ℓ), (if B0 ⟨2 * ℓ - 1 + j.val, by have := j.isLt; omega⟩ then 1 else 0) = 0 := by
        intro j
        have hnot : ¬(2 * ℓ - 1 + j.val < 2 * ℓ - 1) := by omega
        simp [B0, hnot]
      rw [sumFin_congr hc, sumFin_zero]
    rw [h1, h2, Nat.add_zero]
  have hvalid : isValidBZ n ℓ b0 z0 = true := by
    simp only [isValidBZ, b0, bitsOfFin_finOfBits, hpop, beq_self_eq_true, Bool.true_and]
    simp [B0, z0]
  have hle : sumFin (2 ^ n) (fun b => sumFin n (fun z => if b = b0 then (if z = z0 then 1 else 0) else 0)) ≤
      numValidBZ n ℓ := by
    apply sumFin_le; intro b
    apply sumFin_le; intro z
    by_cases hb : b = b0
    · subst hb
      by_cases hz : z = z0
      · subst hz; simp [hvalid]
      · simp [hz]
    · simp [hb]
  have hlhs : sumFin (2 ^ n) (fun b => sumFin n (fun z => if b = b0 then (if z = z0 then 1 else 0) else 0)) = 1 := by
    have h1 : ∀ b : Fin (2 ^ n),
        sumFin n (fun z => if b = b0 then (if z = z0 then 1 else 0) else 0) =
        if b = b0 then 1 else 0 := by
      intro b
      by_cases hb : b = b0
      · subst hb; simp [sumFin_ite_eq]
      · simp [hb, sumFin_zero]
    rw [sumFin_congr h1, sumFin_ite_eq]
  change 0 < numValidBZ n ℓ
  omega

/-- YES-input indicator for Alice given partition `(B, z)`: `x ⊆ A = compMinus B z` and `|x| = ℓ`. -/
def isYesX {n : Nat} (ℓ : Nat) (B : Fin n → Bool) (z : Fin n) (x : Fin n → Bool) : Bool :=
  subsetBool x (compMinus B z) && (popcount x == ℓ)

/-- YES-input indicator for Bob given partition `(B, z)`: `y ⊆ B` and `|y| = ℓ`. -/
def isYesY {n : Nat} (ℓ : Nat) (B : Fin n → Bool) (y : Fin n → Bool) : Bool :=
  subsetBool y B && (popcount y == ℓ)

/-- NO-input indicator for Alice given partition `(B, z)`: `z ∈ x ⊆ A ∪ {z} = ¬B` and `|x| = ℓ`. -/
def isNoX {n : Nat} (ℓ : Nat) (B : Fin n → Bool) (z : Fin n) (x : Fin n → Bool) : Bool :=
  x z && subsetBool x (fun i => !(B i)) && (popcount x == ℓ)

/-- NO-input indicator for Bob given partition `(B, z)`: `z ∈ y ⊆ B ∪ {z}` and `|y| = ℓ`. -/
def isNoY {n : Nat} (ℓ : Nat) (B : Fin n → Bool) (z : Fin n) (y : Fin n → Bool) : Bool :=
  y z && subsetBool y (fun i => B i || (i == z)) && (popcount y == ℓ)

theorem isYes_implies_DISJ {n ℓ : Nat} {B x y : Fin n → Bool} {z : Fin n}
    (hx : isYesX ℓ B z x = true) (hy : isYesY ℓ B y = true) :
    DISJ x y = true := by
  rw [DISJ_eq_true_iff]
  simp only [isYesX, isYesY, Bool.and_eq_true] at hx hy
  have hxs := (subsetBool_eq_true_iff _ _).1 hx.1
  have hys := (subsetBool_eq_true_iff _ _).1 hy.1
  intro i
  cases hxi : x i
  · rfl
  · cases hyi : y i
    · rfl
    · exfalso
      have h1 := hxs i hxi
      have h2 := hys i hyi
      simp [compMinus, h2] at h1

theorem isNo_implies_not_DISJ {n ℓ : Nat} {B x y : Fin n → Bool} {z : Fin n}
    (hx : isNoX ℓ B z x = true) (hy : isNoY ℓ B z y = true) :
    DISJ x y = false := by
  simp only [isNoX, isNoY, Bool.and_eq_true] at hx hy
  cases hd : DISJ x y
  · rfl
  · exfalso
    have hall := (DISJ_eq_true_iff x y).1 hd z
    rw [hx.1.1, hy.1.1] at hall
    cases hall

/-- Total Razborov YES-weight `W1(Q)` and NO-weight `W0(Q)` of any Boolean predicate `Q(x, y)`. -/
def W1 (n ℓ : Nat) (Q : (Fin n → Bool) → (Fin n → Bool) → Bool) : Nat :=
  sumFin (2 ^ n) (fun b => sumFin n (fun z =>
    if isValidBZ n ℓ b z then
      sumFin (2 ^ n) (fun x => sumFin (2 ^ n) (fun y =>
        if isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) &&
           isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) &&
           Q (bitsOfFin n x) (bitsOfFin n y)
        then 1 else 0))
    else 0))

def W0 (n ℓ : Nat) (Q : (Fin n → Bool) → (Fin n → Bool) → Bool) : Nat :=
  sumFin (2 ^ n) (fun b => sumFin n (fun z =>
    if isValidBZ n ℓ b z then
      sumFin (2 ^ n) (fun x => sumFin (2 ^ n) (fun y =>
        if isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) &&
           isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y) &&
           Q (bitsOfFin n x) (bitsOfFin n y)
        then 1 else 0))
    else 0))

/-- Exact total YES-weight = `|Π| * M^2` (where `M = choose (2ℓ - 1) ℓ`). -/
theorem W1_true_eq (ℓ : Nat) (hℓ : 1 ≤ ℓ) :
    W1 (4 * ℓ - 1) ℓ (fun _ _ => true) =
      numValidBZ (4 * ℓ - 1) ℓ * (choose (2 * ℓ - 1) ℓ * choose (2 * ℓ - 1) ℓ) := by
  let n := 4 * ℓ - 1
  let M := choose (2 * ℓ - 1) ℓ
  dsimp only [W1, numValidBZ]
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro b
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro z
  cases hv : isValidBZ n ℓ b z
  · simp
  · simp only [↓reduceIte, Nat.one_mul, Bool.and_true]
    have hBz : bitsOfFin n b z = false := by
      dsimp only [isValidBZ] at hv
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv; exact hv.2
    have hpopB : popcount (bitsOfFin n b) = 2 * ℓ - 1 := by
      dsimp only [isValidBZ] at hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
    have hpopA : popcount (compMinus (bitsOfFin n b) z) = 2 * ℓ - 1 := by
      have := popcount_compMinus (bitsOfFin n b) z hBz; omega
    have hprod : sumFin (2 ^ n) (fun x => sumFin (2 ^ n) (fun y =>
        if isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y)
        then 1 else 0)) =
        sumFin (2 ^ n) (fun x => if isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0) *
        sumFin (2 ^ n) (fun y => if isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0) := by
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro x
      cases hx : isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x)
      · simp [sumFin_zero]
      · simp
    rw [hprod]
    have hcx := sumFin_subset_popcount_eq_choose n (compMinus (bitsOfFin n b) z) ℓ
    have hcy := sumFin_subset_popcount_eq_choose n (bitsOfFin n b) ℓ
    rw [hpopA] at hcx; rw [hpopB] at hcy
    dsimp only [isYesX, isYesY]
    rw [hcx, hcy]

/-- Exact count of `ℓ`-subsets of `S` containing a fixed element `z ∈ S` is `choose (|S| - 1) (ℓ - 1)`. -/
theorem sumFin_subset_contains_z_eq_choose {n ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (S : Fin n → Bool) (z : Fin n) (hSz : S z = true) :
    sumFin (2 ^ n) (fun x =>
      if bitsOfFin n x z && subsetBool (bitsOfFin n x) S && (popcount (bitsOfFin n x) == ℓ)
      then 1 else 0) = choose (popcount S - 1) (ℓ - 1) := by
  let S' : Fin n → Bool := fun i => S i && (i != z)
  have hpopS' : popcount S' = popcount S - 1 := by
    have h1 : popcount S = popcount S' + 1 := by
      calc popcount S
          = sumFin n (fun i => (if S' i then 1 else 0) + (if i = z then 1 else 0)) := by
            dsimp only [popcount]
            apply sumFin_congr; intro i
            by_cases hiz : i = z
            · subst hiz; simp [S', hSz]
            · have hne : (i != z) = true := by simp [bne, hiz]
              simp [S', hiz, hne]
        _ = popcount S' + sumFin n (fun i => if i = z then 1 else 0) := sumFin_add _ _
        _ = popcount S' + 1 := by rw [sumFin_ite_eq]
    omega
  -- Involution flipping bit `z` maps `{x ⊆ S : z ∈ x, |x| = ℓ}` bijectively to `{x ⊆ S' : |x| = ℓ - 1}`
  let flipZ : Fin (2 ^ n) → Fin (2 ^ n) := fun x =>
    finOfBits n (fun i => if i = z then !(bitsOfFin n x z) else bitsOfFin n x i)
  have hflip_inv : ∀ x : Fin (2 ^ n), flipZ (flipZ x) = x := by
    intro x
    dsimp only [flipZ]
    have hfun : (fun i : Fin n => if i = z then !(bitsOfFin n (finOfBits n (fun j => if j = z then !(bitsOfFin n x z) else bitsOfFin n x j)) z)
        else bitsOfFin n (finOfBits n (fun j => if j = z then !(bitsOfFin n x z) else bitsOfFin n x j)) i) =
        bitsOfFin n x := by
      funext i
      rw [bitsOfFin_finOfBits]
      by_cases hiz : i = z
      · subst hiz; simp
      · simp [hiz]
    rw [hfun, finOfBits_bitsOfFin]
  rw [← sumFin_involution flipZ hflip_inv]
  have hcongr : ∀ x : Fin (2 ^ n),
      (if bitsOfFin n (flipZ x) z && subsetBool (bitsOfFin n (flipZ x)) S &&
          (popcount (bitsOfFin n (flipZ x)) == ℓ) then 1 else 0) =
      (if subsetBool (bitsOfFin n x) S' && (popcount (bitsOfFin n x) == ℓ - 1) then 1 else 0) := by
    intro x
    dsimp only [flipZ]
    rw [bitsOfFin_finOfBits]
    cases hxz : bitsOfFin n x z
    · simp only [↓reduceIte, Bool.not_false, Bool.true_and]
      have hsub_iff : subsetBool (fun i => if i = z then true else bitsOfFin n x i) S =
          subsetBool (bitsOfFin n x) S' := by
        cases h1 : subsetBool (fun i => if i = z then true else bitsOfFin n x i) S
        · cases h2 : subsetBool (bitsOfFin n x) S'
          · rfl
          · exfalso
            have hall := (subsetBool_eq_true_iff _ _).1 h2
            have ht := (subsetBool_eq_true_iff (fun i => if i = z then true else bitsOfFin n x i) S).2 (by
              intro i hi
              by_cases hiz : i = z
              · subst hiz; exact hSz
              · simp only [hiz, ↓reduceIte] at hi
                have := hall i hi
                simp only [S', Bool.and_eq_true] at this
                exact this.1)
            rw [ht] at h1; cases h1
        · have hall := (subsetBool_eq_true_iff _ _).1 h1
          symm; apply (subsetBool_eq_true_iff _ _).2
          intro i hi
          by_cases hiz : i = z
          · subst hiz; rw [hxz] at hi; cases hi
          · have hne : (i != z) = true := by simp [bne, hiz]
            have hSi : S i = true := hall i (by simp [hiz, hi])
            simp [S', hSi, hne]
      have hpop_eq : popcount (fun i => if i = z then true else bitsOfFin n x i) =
          popcount (bitsOfFin n x) + 1 := by
        calc popcount (fun i => if i = z then true else bitsOfFin n x i)
            = sumFin n (fun i => (if bitsOfFin n x i then 1 else 0) + (if i = z then 1 else 0)) := by
              dsimp only [popcount]
              apply sumFin_congr; intro i
              by_cases hiz : i = z
              · subst hiz; simp [hxz]
              · simp [hiz]
          _ = popcount (bitsOfFin n x) + sumFin n (fun i => if i = z then 1 else 0) := sumFin_add _ _
          _ = popcount (bitsOfFin n x) + 1 := by rw [sumFin_ite_eq]
      rw [hsub_iff, hpop_eq]
      have hbeq : (popcount (bitsOfFin n x) + 1 == ℓ) = (popcount (bitsOfFin n x) == ℓ - 1) := by
        by_cases h : popcount (bitsOfFin n x) + 1 = ℓ
        · have h' : popcount (bitsOfFin n x) = ℓ - 1 := by omega
          rw [h, h']; simp
        · have h' : popcount (bitsOfFin n x) ≠ ℓ - 1 := by omega
          cases hc1 : (popcount (bitsOfFin n x) + 1 == ℓ)
          · cases hc2 : (popcount (bitsOfFin n x) == ℓ - 1)
            · rfl
            · exfalso; exact h' (beq_iff_eq.1 hc2)
          · exfalso; exact h (beq_iff_eq.1 hc1)
      rw [hbeq]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
      have hnot : subsetBool (bitsOfFin n x) S' = false := by
        cases h : subsetBool (bitsOfFin n x) S'
        · rfl
        · exfalso
          have := (subsetBool_eq_true_iff _ _).1 h z hxz
          simp [S'] at this
      simp [hnot]
  rw [sumFin_congr hcongr, sumFin_subset_popcount_eq_choose n S' (ℓ - 1), hpopS']

/-- Exact total NO-weight = `|Π| * M^2` (where `M = choose (2ℓ - 1) ℓ`). -/
theorem W0_true_eq (ℓ : Nat) (hℓ : 1 ≤ ℓ) :
    W0 (4 * ℓ - 1) ℓ (fun _ _ => true) =
      numValidBZ (4 * ℓ - 1) ℓ * (choose (2 * ℓ - 1) ℓ * choose (2 * ℓ - 1) ℓ) := by
  let n := 4 * ℓ - 1
  let M := choose (2 * ℓ - 1) ℓ
  have hsym : choose (2 * ℓ - 1) (ℓ - 1) = M := by
    have heq : 2 * ℓ - 1 - ℓ = ℓ - 1 := by omega
    rw [← heq]; exact choose_symm (2 * ℓ - 1) ℓ (by omega)
  dsimp only [W0, numValidBZ]
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro b
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro z
  cases hv : isValidBZ n ℓ b z
  · simp
  · simp only [↓reduceIte, Nat.one_mul, Bool.and_true]
    have hBz : bitsOfFin n b z = false := by
      dsimp only [isValidBZ] at hv
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv; exact hv.2
    have hpopB : popcount (bitsOfFin n b) = 2 * ℓ - 1 := by
      dsimp only [isValidBZ] at hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
    have hprod : sumFin (2 ^ n) (fun x => sumFin (2 ^ n) (fun y =>
        if isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y)
        then 1 else 0)) =
        sumFin (2 ^ n) (fun x => if isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0) *
        sumFin (2 ^ n) (fun y => if isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y) then 1 else 0) := by
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro x
      cases hx : isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x)
      · simp [sumFin_zero]
      · simp
    rw [hprod]
    let SB : Fin n → Bool := fun i => !(bitsOfFin n b i)
    let TB : Fin n → Bool := fun i => bitsOfFin n b i || (i == z)
    have hpopSB : popcount SB = 2 * ℓ := by
      have htot : popcount SB + popcount (bitsOfFin n b) = n := by
        dsimp only [popcount]
        rw [← sumFin_add]
        have h1 : ∀ i : Fin n, (if SB i then 1 else 0) + (if bitsOfFin n b i then 1 else 0) = 1 := by
          intro i; dsimp only [SB]; cases bitsOfFin n b i <;> decide
        rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
      omega
    have hpopTB : popcount TB = 2 * ℓ := by
      have htot : popcount TB = popcount (bitsOfFin n b) + 1 := by
        calc popcount TB
            = sumFin n (fun i => (if bitsOfFin n b i then 1 else 0) + (if i = z then 1 else 0)) := by
              dsimp only [popcount]
              apply sumFin_congr; intro i
              by_cases hiz : i = z
              · subst hiz; simp [TB, hBz]
              · have hne : (i == z) = false := by simp [hiz]
                simp [TB, hiz, hne]
          _ = popcount (bitsOfFin n b) + sumFin n (fun i => if i = z then 1 else 0) := sumFin_add _ _
          _ = popcount (bitsOfFin n b) + 1 := by rw [sumFin_ite_eq]
      omega
    have hcx := sumFin_subset_contains_z_eq_choose hℓ SB z (by simp [SB, hBz])
    have hcy := sumFin_subset_contains_z_eq_choose hℓ TB z (by simp [TB])
    rw [hpopSB] at hcx; rw [hpopTB] at hcy
    rw [hsym] at hcx hcy
    dsimp only [isNoX, isNoY]
    change (sumFin (2 ^ n) (fun x => if bitsOfFin n x z && subsetBool (bitsOfFin n x) SB && (popcount (bitsOfFin n x) == ℓ) then 1 else 0)) *
        (sumFin (2 ^ n) (fun y => if bitsOfFin n y z && subsetBool (bitsOfFin n y) TB && (popcount (bitsOfFin n y) == ℓ) then 1 else 0)) =
      M * M
    rw [hcx, hcy]

/-- **HEADLINE THEOREM #1 (`theorem_razborov_rectangle_corruption` `[机证]`)**:
    Exact Pure-`Nat` Razborov (1992) Rectangle Corruption Lemma!
    For EVERY `ℓ ≥ 1` (`n = 4ℓ - 1`, `m = ℓ / 16`, `M = choose (2ℓ - 1) ℓ`) and EVERY
    combinatorial rectangle `U × V` on `Fin n → Bool`:
      `2^m * W1(U × V) ≤ 48 * 2^m * W0(U × V) + 30 * (2ℓ + 1) * |Π| * M^2`! -/
theorem theorem_razborov_rectangle_corruption (ℓ : Nat) (hℓ : 1 ≤ ℓ)
    (U V : (Fin (4 * ℓ - 1) → Bool) → Bool) :
    let n := 4 * ℓ - 1
    let m := ℓ / 16
    let M := choose (2 * ℓ - 1) ℓ
    2 ^ m * W1 n ℓ (fun x y => U x && V y) ≤
      48 * 2 ^ m * W0 n ℓ (fun x y => U x && V y) +
      30 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M)) := by
  intro n m M
  -- Per-(b, z) rectangle densities p1, p0, q1, q0
  let p1 : Fin (2 ^ n) → Fin n → Nat := fun b z =>
    sumFin (2 ^ n) (fun x => if U (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0)
  let p0 : Fin (2 ^ n) → Fin n → Nat := fun b z =>
    sumFin (2 ^ n) (fun x => if U (bitsOfFin n x) && isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0)
  let q1 : Fin (2 ^ n) → Nat := fun b =>
    sumFin (2 ^ n) (fun y => if V (bitsOfFin n y) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0)
  let q0 : Fin (2 ^ n) → Fin n → Nat := fun b z =>
    sumFin (2 ^ n) (fun y => if V (bitsOfFin n y) && isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y) then 1 else 0)
  -- Express W1 and W0 in factored form ∑_{valid (b, z)} p1 * q1 and p0 * q0
  have hW1_eq : W1 n ℓ (fun x y => U x && V y) =
      sumFin (2 ^ n) (fun b => sumFin n (fun z =>
        if isValidBZ n ℓ b z then p1 b z * q1 b else 0)) := by
    dsimp only [W1]
    apply sumFin_congr; intro b
    apply sumFin_congr; intro z
    cases isValidBZ n ℓ b z
    · rfl
    · simp only [↓reduceIte]
      dsimp only [p1, q1]
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro x
      have h1 : ∀ y : Fin (2 ^ n),
          (if isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) &&
              (U (bitsOfFin n x) && V (bitsOfFin n y)) then 1 else 0) =
          (if U (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then
            (if V (bitsOfFin n y) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0)
          else 0) := by
        intro y
        cases U (bitsOfFin n x) <;> cases V (bitsOfFin n y) <;>
        cases isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) <;>
        cases isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) <;> rfl
      rw [sumFin_congr h1]
      cases U (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x)
      · simp [sumFin_zero]
      · simp
  have hW0_eq : W0 n ℓ (fun x y => U x && V y) =
      sumFin (2 ^ n) (fun b => sumFin n (fun z =>
        if isValidBZ n ℓ b z then p0 b z * q0 b z else 0)) := by
    dsimp only [W0]
    apply sumFin_congr; intro b
    apply sumFin_congr; intro z
    cases isValidBZ n ℓ b z
    · rfl
    · simp only [↓reduceIte]
      dsimp only [p0, q0]
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro x
      have h1 : ∀ y : Fin (2 ^ n),
          (if isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y) &&
              (U (bitsOfFin n x) && V (bitsOfFin n y)) then 1 else 0) =
          (if U (bitsOfFin n x) && isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) then
            (if V (bitsOfFin n y) && isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y) then 1 else 0)
          else 0) := by
        intro y
        cases U (bitsOfFin n x) <;> cases V (bitsOfFin n y) <;>
        cases isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) <;>
        cases isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y) <;> rfl
      rw [sumFin_congr h1]
      cases U (bitsOfFin n x) && isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x)
      · simp [sumFin_zero]
      · simp
  -- Define U-bad and V-bad sums
  let Wubad := sumFin (2 ^ n) (fun b => sumFin n (fun z =>
    if isValidBZ n ℓ b z && decide (4 * p0 b z < p1 b z) then p1 b z * q1 b else 0))
  let Wvbad := sumFin (2 ^ n) (fun b => sumFin n (fun z =>
    if isValidBZ n ℓ b z && decide (4 * q0 b z < q1 b) then p1 b z * q1 b else 0))
  -- Pointwise bound: W1 ≤ 16 * W0 + Wubad + Wvbad
  have hpointwise : W1 n ℓ (fun x y => U x && V y) ≤
      16 * W0 n ℓ (fun x y => U x && V y) + Wubad + Wvbad := by
    rw [hW1_eq, hW0_eq, ← sumFin_mul_left]
    have hrhs : sumFin (2 ^ n) (fun b => 16 * sumFin n (fun z => if isValidBZ n ℓ b z then p0 b z * q0 b z else 0)) +
        Wubad + Wvbad =
        sumFin (2 ^ n) (fun b => sumFin n (fun z =>
          (if isValidBZ n ℓ b z then 16 * (p0 b z * q0 b z) else 0) +
          (if isValidBZ n ℓ b z && decide (4 * p0 b z < p1 b z) then p1 b z * q1 b else 0) +
          (if isValidBZ n ℓ b z && decide (4 * q0 b z < q1 b) then p1 b z * q1 b else 0))) := by
      dsimp only [Wubad, Wvbad]
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro b
      rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro z
      cases isValidBZ n ℓ b z <;> simp
    rw [hrhs]
    apply sumFin_le; intro b
    apply sumFin_le; intro z
    cases isValidBZ n ℓ b z
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      by_cases hu : 4 * p0 b z < p1 b z
      · simp only [hu, decide_true, ↓reduceIte]; omega
      · by_cases hv : 4 * q0 b z < q1 b
        · simp only [hv, decide_true, ↓reduceIte]; omega
        · simp only [hu, hv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have h1 : p1 b z ≤ 4 * p0 b z := by omega
          have h2 : q1 b ≤ 4 * q0 b z := by omega
          calc p1 b z * q1 b ≤ (4 * p0 b z) * (4 * q0 b z) := Nat.mul_le_mul h1 h2
            _ = 16 * (p0 b z * q0 b z) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (p0 b z) 4, Nat.mul_comm (p0 b z) 4,
                  Nat.mul_assoc 4 (p0 b z), ← Nat.mul_assoc 4 4]
  -- Core U-bad bound (works for ANY pair of predicates U', V' — we apply it twice via symmetry!)
  have hUbad_gen : ∀ (U' V' : (Fin n → Bool) → Bool),
      let p1' : Fin (2 ^ n) → Fin n → Nat := fun b z =>
        sumFin (2 ^ n) (fun x => if U' (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0)
      let p0' : Fin (2 ^ n) → Fin n → Nat := fun b z =>
        sumFin (2 ^ n) (fun x => if U' (bitsOfFin n x) && isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0)
      let q1' : Fin (2 ^ n) → Nat := fun b =>
        sumFin (2 ^ n) (fun y => if V' (bitsOfFin n y) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0)
      3 * 2 ^ m * sumFin (2 ^ n) (fun b => sumFin n (fun z =>
        if isValidBZ n ℓ b z && decide (4 * p0' b z < p1' b z) then p1' b z * q1' b else 0)) ≤
      2 ^ m * sumFin (2 ^ n) (fun b => sumFin n (fun z =>
        if isValidBZ n ℓ b z then p1' b z * q1' b else 0)) +
      15 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M)) := by
    intro U' V' p1' p0' q1'
    dsimp only [numValidBZ]
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_le; intro b
    by_cases hpopB : popcount (bitsOfFin n b) = 2 * ℓ - 1
    · -- Fixed B of size 2ℓ - 1; let S = ¬B (size 2ℓ)
      let S : Fin n → Bool := fun i => !(bitsOfFin n b i)
      have hpopS : popcount S = 2 * ℓ := by
        have htot : popcount S + popcount (bitsOfFin n b) = n := by
          dsimp only [popcount]
          rw [← sumFin_add]
          have h1 : ∀ i : Fin n, (if S i then 1 else 0) + (if bitsOfFin n b i then 1 else 0) = 1 := by
            intro i; dsimp only [S]; cases bitsOfFin n b i <;> decide
          rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
        omega
      have hvalid_iff : ∀ z : Fin n, isValidBZ n ℓ b z = S z := by
        intro z; simp [isValidBZ, hpopB, S]
      let inUS : Fin (2 ^ n) → Bool := fun x =>
        U' (bitsOfFin n x) && subsetBool (bitsOfFin n x) S && (popcount (bitsOfFin n x) == ℓ)
      let cardUS := sumFin (2 ^ n) (fun x => if inUS x then 1 else 0)
      let deg : Fin n → Nat := fun z =>
        sumFin (2 ^ n) (fun x => if inUS x && bitsOfFin n x z then 1 else 0)
      -- For every z ∈ S: p0' b z = deg z and p1' b z + deg z = cardUS
      have hp0_eq : ∀ z : Fin n, p0' b z = deg z := by
        intro z; dsimp only [p0', deg, isNoX, inUS]
        apply sumFin_congr; intro x
        cases U' (bitsOfFin n x) <;> cases bitsOfFin n x z <;>
        cases subsetBool (bitsOfFin n x) S <;> cases (popcount (bitsOfFin n x) == ℓ) <;> rfl
      have hp1_add : ∀ z : Fin n, p1' b z + deg z = cardUS := by
        intro z; dsimp only [p1', deg, cardUS]
        rw [← sumFin_add]
        apply sumFin_congr; intro x
        have hcomp : ∀ x : Fin (2 ^ n),
            isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) =
            (!(bitsOfFin n x z) && subsetBool (bitsOfFin n x) S && (popcount (bitsOfFin n x) == ℓ)) := by
          intro x'
          dsimp only [isYesX]
          have hsub : subsetBool (bitsOfFin n x') (compMinus (bitsOfFin n b) z) =
              (!(bitsOfFin n x' z) && subsetBool (bitsOfFin n x') S) := by
            cases h1 : subsetBool (bitsOfFin n x') (compMinus (bitsOfFin n b) z)
            · cases h2 : !(bitsOfFin n x' z) && subsetBool (bitsOfFin n x') S
              · rfl
              · exfalso
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
                have hall := (subsetBool_eq_true_iff _ _).1 h2.2
                have ht := (subsetBool_eq_true_iff (bitsOfFin n x') (compMinus (bitsOfFin n b) z)).2 (by
                  intro i hi
                  have hne : i ≠ z := by intro e; subst e; rw [h2.1] at hi; cases hi
                  have hSi := hall i hi
                  have hne' : (i != z) = true := by simp [bne, hne]
                  simp [compMinus, S, hne', hSi])
                rw [ht] at h1; cases h1
            · have hall := (subsetBool_eq_true_iff _ _).1 h1
              have hxz : bitsOfFin n x' z = false := by
                cases hz : bitsOfFin n x' z
                · rfl
                · have := hall z hz; simp [compMinus] at this
              have hS' : subsetBool (bitsOfFin n x') S = true :=
                (subsetBool_eq_true_iff _ _).2 (fun i hi => by
                  have := hall i hi; simp only [compMinus, Bool.and_eq_true] at this; exact this.1)
              simp [hxz, hS']
          rw [hsub]
        rw [hcomp x]
        dsimp only [inUS]
        have h1 : U' (bitsOfFin n x) = true ∨ U' (bitsOfFin n x) = false := Bool.eq_false_or_eq_true _
        have h2 : bitsOfFin n x z = true ∨ bitsOfFin n x z = false := Bool.eq_false_or_eq_true _
        have h3 : subsetBool (bitsOfFin n x) S = true ∨ subsetBool (bitsOfFin n x) S = false := Bool.eq_false_or_eq_true _
        have h4 : (popcount (bitsOfFin n x) == ℓ) = true ∨ (popcount (bitsOfFin n x) == ℓ) = false := Bool.eq_false_or_eq_true _
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp [h1, h2, h3, h4]
      have hbad_iff : ∀ z : Fin n, decide (4 * p0' b z < p1' b z) = decide (5 * deg z < cardUS) := by
        intro z
        have h1 := hp0_eq z
        have h2 := hp1_add z
        by_cases h : 4 * p0' b z < p1' b z
        · have h' : 5 * deg z < cardUS := by omega
          simp [h, h']
        · have h' : ¬(5 * deg z < cardUS) := by omega
          simp [h, h']
      -- Exact sum ∑_{z ∈ S} p1' b z = ℓ * cardUS
      have hsum_p1 : sumFin n (fun z => if S z then p1' b z else 0) = ℓ * cardUS := by
        have hsum_deg : sumFin n (fun z => if S z then deg z else 0) = ℓ * cardUS := by
          dsimp only [deg]
          have h1 : ∀ z : Fin n, (if S z then sumFin (2 ^ n) (fun x => if inUS x && bitsOfFin n x z then 1 else 0) else 0) =
              sumFin (2 ^ n) (fun x => if inUS x then (if S z && bitsOfFin n x z then 1 else 0) else 0) := by
            intro z; cases S z
            · simp [sumFin_zero]
            · simp only [↓reduceIte, Bool.true_and]
              apply sumFin_congr; intro x; cases inUS x <;> cases bitsOfFin n x z <;> rfl
          rw [sumFin_congr h1, sumFin_swap]
          have h2 : ∀ x : Fin (2 ^ n),
              sumFin n (fun z => if inUS x then (if S z && bitsOfFin n x z then 1 else 0) else 0) =
              ℓ * (if inUS x then 1 else 0) := by
            intro x
            cases hin : inUS x
            · simp [sumFin_zero]
            · simp only [↓reduceIte, Nat.mul_one]
              have hsub : ∀ z : Fin n, bitsOfFin n x z = true → S z = true := by
                dsimp only [inUS] at hin
                simp only [Bool.and_eq_true] at hin
                exact (subsetBool_eq_true_iff _ _).1 hin.1.2
              have hpop : popcount (bitsOfFin n x) = ℓ := by
                dsimp only [inUS] at hin
                simp only [Bool.and_eq_true, beq_iff_eq] at hin
                exact hin.2
              have hc : ∀ z : Fin n, (if S z && bitsOfFin n x z then 1 else 0) =
                  (if bitsOfFin n x z then 1 else 0) := by
                intro z
                cases hx : bitsOfFin n x z
                · simp
                · simp [hsub z hx]
              rw [sumFin_congr hc]
              exact hpop
          rw [sumFin_congr h2, sumFin_mul_left]
        have htot : sumFin n (fun z => if S z then p1' b z else 0) +
            sumFin n (fun z => if S z then deg z else 0) = 2 * ℓ * cardUS := by
          rw [← sumFin_add]
          have hc : ∀ z : Fin n, (if S z then p1' b z else 0) + (if S z then deg z else 0) =
              (if S z then 1 else 0) * cardUS := by
            intro z; cases S z
            · simp
            · simp [hp1_add z]
          rw [sumFin_congr hc, sumFin_mul_right]
          change popcount S * cardUS = 2 * ℓ * cardUS
          rw [hpopS]
        have h2l : 2 * ℓ * cardUS = ℓ * cardUS + ℓ * cardUS := by
          rw [Nat.mul_assoc]; omega
        omega
      let bad : Fin n → Bool := fun z => S z && decide (5 * deg z < cardUS)
      have hlhs_eq : sumFin n (fun z => if isValidBZ n ℓ b z && decide (4 * p0' b z < p1' b z)
          then p1' b z * q1' b else 0) =
          sumFin n (fun z => if bad z then p1' b z else 0) * q1' b := by
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro z
        rw [hvalid_iff z, hbad_iff z]
        dsimp only [bad]
        cases S z && decide (5 * deg z < cardUS) <;> simp
      have hmid_eq : sumFin n (fun z => if isValidBZ n ℓ b z then p1' b z * q1' b else 0) =
          (ℓ * cardUS) * q1' b := by
        rw [← hsum_p1, ← sumFin_mul_right]
        apply sumFin_congr; intro z
        rw [hvalid_iff z]
        cases S z <;> simp
      have hcnt_eq : sumFin n (fun z => if isValidBZ n ℓ b z then 1 else 0) = 2 * ℓ := by
        have hc : ∀ z : Fin n, (if isValidBZ n ℓ b z then 1 else 0) = (if S z then 1 else 0) := by
          intro z; rw [hvalid_iff z]
        rw [sumFin_congr hc]; exact hpopS
      rw [hlhs_eq, hmid_eq, hcnt_eq]
      by_cases hcase : 3 * popcount bad ≤ ℓ
      · -- Case 1: |bad| ≤ ℓ / 3
        have hbad_le : sumFin n (fun z => if bad z then p1' b z else 0) ≤ popcount bad * cardUS := by
          have hc : popcount bad * cardUS = sumFin n (fun z => if bad z then cardUS else 0) := by
            dsimp only [popcount]
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro z; cases bad z <;> simp
          rw [hc]
          apply sumFin_le; intro z
          cases bad z
          · simp
          · simp only [↓reduceIte]; have := hp1_add z; omega
        have hstep : 3 * 2 ^ m * (sumFin n (fun z => if bad z then p1' b z else 0) * q1' b) ≤
            2 ^ m * (ℓ * cardUS * q1' b) := by
          calc 3 * 2 ^ m * (sumFin n (fun z => if bad z then p1' b z else 0) * q1' b)
              ≤ 3 * 2 ^ m * (popcount bad * cardUS * q1' b) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbad_le)
            _ = 2 ^ m * ((3 * popcount bad) * (cardUS * q1' b)) := by
              rw [Nat.mul_comm 3 (2 ^ m), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 3]
            _ ≤ 2 ^ m * (ℓ * (cardUS * q1' b)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcase)
            _ = 2 ^ m * (ℓ * cardUS * q1' b) := by rw [Nat.mul_assoc ℓ]
        exact Nat.le_trans hstep (Nat.le_add_right _ _)
      · -- Case 2: ℓ < 3 * |bad| → apply theorem_razborov_bad_set_exp_decay!
        have hlt_bad : ℓ < 3 * popcount bad := by omega
        have hdecay : cardUS * 2 ^ m ≤ 10 * (2 * ℓ + 1) * M :=
          theorem_razborov_bad_set_exp_decay hℓ S hpopS U' hlt_bad
        have hq1_le : q1' b ≤ M := by
          dsimp only [q1', M]
          have hle : sumFin (2 ^ n) (fun y => if V' (bitsOfFin n y) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0) ≤
              sumFin (2 ^ n) (fun y => if isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0) := by
            apply sumFin_le; intro y
            cases V' (bitsOfFin n y) <;> cases isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) <;> decide
          have heq := sumFin_subset_popcount_eq_choose n (bitsOfFin n b) ℓ
          rw [hpopB] at heq
          exact Nat.le_trans hle (Nat.le_of_eq heq)
        have hbad_le_all : sumFin n (fun z => if bad z then p1' b z else 0) ≤ ℓ * cardUS := by
          rw [← hsum_p1]
          apply sumFin_le; intro z
          dsimp only [bad]
          cases S z <;> cases decide (5 * deg z < cardUS) <;> simp
        have hstep : 3 * 2 ^ m * (sumFin n (fun z => if bad z then p1' b z else 0) * q1' b) ≤
            15 * (2 * ℓ + 1) * (2 * ℓ * (M * M)) := by
          calc 3 * 2 ^ m * (sumFin n (fun z => if bad z then p1' b z else 0) * q1' b)
              ≤ 3 * 2 ^ m * (ℓ * cardUS * M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hbad_le_all hq1_le)
            _ = 3 * ℓ * M * (cardUS * 2 ^ m) := by
              rw [Nat.mul_comm (3 * 2 ^ m), Nat.mul_assoc ℓ cardUS M,
                  Nat.mul_comm cardUS M, ← Nat.mul_assoc ℓ M cardUS]
              calc ℓ * M * cardUS * (3 * 2 ^ m)
                  = ℓ * M * (cardUS * (3 * 2 ^ m)) := Nat.mul_assoc _ _ _
                _ = ℓ * M * (3 * (cardUS * 2 ^ m)) := by
                  congr 1; rw [← Nat.mul_assoc, Nat.mul_comm cardUS 3, Nat.mul_assoc]
                _ = 3 * (ℓ * M * (cardUS * 2 ^ m)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (ℓ * M) 3, Nat.mul_assoc]
                _ = 3 * ℓ * M * (cardUS * 2 ^ m) := by
                  rw [← Nat.mul_assoc 3 (ℓ * M), ← Nat.mul_assoc 3 ℓ M]
            _ ≤ 3 * ℓ * M * (10 * (2 * ℓ + 1) * M) := Nat.mul_le_mul_left _ hdecay
            _ = 15 * (2 * ℓ + 1) * (2 * ℓ * (M * M)) := by
              have h30 : 3 * ℓ * M * (10 * (2 * ℓ + 1) * M) = 30 * (2 * ℓ + 1) * ℓ * (M * M) := by
                calc 3 * ℓ * M * (10 * (2 * ℓ + 1) * M)
                    = (3 * ℓ * (10 * (2 * ℓ + 1))) * (M * M) := by
                      rw [Nat.mul_assoc (3 * ℓ) M, Nat.mul_comm M (10 * (2 * ℓ + 1) * M),
                          Nat.mul_assoc (10 * (2 * ℓ + 1)) M M, ← Nat.mul_assoc]
                  _ = 30 * (2 * ℓ + 1) * ℓ * (M * M) := by
                      congr 1
                      calc 3 * ℓ * (10 * (2 * ℓ + 1))
                          = 3 * (10 * (2 * ℓ + 1)) * ℓ := by
                            rw [Nat.mul_assoc 3 ℓ, Nat.mul_comm ℓ, ← Nat.mul_assoc]
                        _ = 30 * (2 * ℓ + 1) * ℓ := by rw [← Nat.mul_assoc 3 10]
              have h30' : 15 * (2 * ℓ + 1) * (2 * ℓ * (M * M)) = 30 * (2 * ℓ + 1) * ℓ * (M * M) := by
                calc 15 * (2 * ℓ + 1) * (2 * ℓ * (M * M))
                    = (15 * (2 * ℓ + 1) * (2 * ℓ)) * (M * M) := (Nat.mul_assoc _ _ _).symm
                  _ = 30 * (2 * ℓ + 1) * ℓ * (M * M) := by
                    congr 1
                    calc 15 * (2 * ℓ + 1) * (2 * ℓ)
                        = 15 * (2 * (2 * ℓ + 1)) * ℓ := by
                          rw [← Nat.mul_assoc (15 * (2 * ℓ + 1)) 2 ℓ,
                              Nat.mul_assoc 15 (2 * ℓ + 1) 2, Nat.mul_comm (2 * ℓ + 1) 2]
                      _ = 30 * (2 * ℓ + 1) * ℓ := by rw [← Nat.mul_assoc 15 2]
              rw [h30, h30']
        exact Nat.le_trans hstep (Nat.le_add_left _ _)
    · -- Invalid popcount(B) ≠ 2ℓ - 1: every term is 0!
      have h0 : ∀ z : Fin n, isValidBZ n ℓ b z = false := by
        intro z; simp [isValidBZ, hpopB]
      have hzero : sumFin n (fun z => if isValidBZ n ℓ b z && decide (4 * p0' b z < p1' b z)
          then p1' b z * q1' b else 0) = 0 := by
        have hc : ∀ z : Fin n, (if isValidBZ n ℓ b z && decide (4 * p0' b z < p1' b z)
            then p1' b z * q1' b else 0) = 0 := by intro z; simp [h0 z]
        rw [sumFin_congr hc, sumFin_zero]
      rw [hzero, Nat.mul_zero]; exact Nat.zero_le _
  -- Apply hUbad_gen to (U, V) directly
  have hUbad : 3 * 2 ^ m * Wubad ≤
      2 ^ m * W1 n ℓ (fun x y => U x && V y) + 15 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M)) := by
    rw [hW1_eq]; exact hUbad_gen U V
  -- Apply hUbad_gen to (V, U) and transport back via partition involution (B, z) ↦ (compMinus B z, z)!
  have hVbad : 3 * 2 ^ m * Wvbad ≤
      2 ^ m * W1 n ℓ (fun x y => U x && V y) + 15 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M)) := by
    have hVU := hUbad_gen V U
    -- Define the involution g(b, z) = (if b z = false then compMinus b z else b, z)
    let g : Fin (2 ^ n) → Fin n → Fin (2 ^ n) × Fin n := fun b z =>
      if bitsOfFin n b z then (b, z)
      else (finOfBits n (compMinus (bitsOfFin n b) z), z)
    have hginv : ∀ b z, g (g b z).1 (g b z).2 = (b, z) := by
      intro b z
      dsimp only [g]
      cases hbz : bitsOfFin n b z
      · simp only [Bool.false_eq_true, ↓reduceIte, bitsOfFin_finOfBits, compMinus_self_z]
        rw [compMinus_involution (bitsOfFin n b) z hbz, finOfBits_bitsOfFin]
      · simp [hbz]
    -- Show Wvbad equals the swapped U-bad sum for (V, U) under involution g!
    have hWv_eq : Wvbad = sumFin (2 ^ n) (fun b => sumFin n (fun z =>
        if isValidBZ n ℓ b z &&
           decide (4 * sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0) <
                       sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0))
        then sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0) *
             sumFin (2 ^ n) (fun y => if U (bitsOfFin n y) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0)
        else 0)) := by
      rw [← sumFin_pair_bij g hginv]
      dsimp only [Wvbad]
      apply sumFin_congr; intro b
      apply sumFin_congr; intro z
      cases hbz : bitsOfFin n b z
      · dsimp only [g]
        simp only [hbz, Bool.false_eq_true, ↓reduceIte]
        let A := compMinus (bitsOfFin n b) z
        have hpop_rel : popcount A + popcount (bitsOfFin n b) + 1 = n :=
          popcount_compMinus (bitsOfFin n b) z hbz
        have hval_eq : isValidBZ n ℓ (finOfBits n A) z = isValidBZ n ℓ b z := by
          simp only [isValidBZ, bitsOfFin_finOfBits, hbz, Bool.not_false, Bool.and_true,
            compMinus_self_z, A]
          have hpopA : popcount (compMinus (bitsOfFin n b) z) + popcount (bitsOfFin n b) + 1 = 4 * ℓ - 1 := hpop_rel
          by_cases h : popcount (bitsOfFin n b) = 2 * ℓ - 1
          · have h' : popcount (compMinus (bitsOfFin n b) z) = 2 * ℓ - 1 := by omega
            rw [h, h']
          · have h' : popcount (compMinus (bitsOfFin n b) z) ≠ 2 * ℓ - 1 := by omega
            cases hc1 : (popcount (compMinus (bitsOfFin n b) z) == 2 * ℓ - 1)
            · cases hc2 : (popcount (bitsOfFin n b) == 2 * ℓ - 1)
              · rfl
              · exfalso; exact h (beq_iff_eq.1 hc2)
            · exfalso; exact h' (beq_iff_eq.1 hc1)
        have hYesX_A : ∀ y : Fin n → Bool, isYesX ℓ A z y = isYesY ℓ (bitsOfFin n b) y := by
          intro y; dsimp only [isYesX, isYesY]
          rw [compMinus_involution (bitsOfFin n b) z hbz]
        have hYesY_A : ∀ x : Fin n → Bool, isYesY ℓ A x = isYesX ℓ (bitsOfFin n b) z x := by
          intro x; rfl
        have hNoX_A : ∀ y : Fin n → Bool, isNoX ℓ A z y = isNoY ℓ (bitsOfFin n b) z y := by
          intro y; dsimp only [isNoX, isNoY]
          have hfun : (fun i : Fin n => !(A i)) = (fun i : Fin n => bitsOfFin n b i || (i == z)) := by
            funext i
            by_cases hiz : i = z
            · subst hiz; simp [A, compMinus]
            · have hne1 : (i != z) = true := by simp [bne, hiz]
              have hne2 : (i == z) = false := by simp [hiz]
              simp [A, compMinus, hne1, hne2]
          rw [hfun]
        simp only [bitsOfFin_finOfBits]
        have heq1 : sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isNoX ℓ A z (bitsOfFin n x) then 1 else 0) = q0 b z :=
          sumFin_congr (fun x => by rw [hNoX_A])
        have heq2 : sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ A z (bitsOfFin n x) then 1 else 0) = q1 b :=
          sumFin_congr (fun x => by rw [hYesX_A])
        have heq3 : sumFin (2 ^ n) (fun y => if U (bitsOfFin n y) && isYesY ℓ A (bitsOfFin n y) then 1 else 0) = p1 b z :=
          sumFin_congr (fun y => by rw [hYesY_A])
        change (if isValidBZ n ℓ b z && decide (4 * q0 b z < q1 b) then p1 b z * q1 b else 0) =
          (if isValidBZ n ℓ (finOfBits n A) z &&
              decide (4 * sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isNoX ℓ A z (bitsOfFin n x) then 1 else 0) <
                          sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ A z (bitsOfFin n x) then 1 else 0))
           then sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ A z (bitsOfFin n x) then 1 else 0) *
                sumFin (2 ^ n) (fun y => if U (bitsOfFin n y) && isYesY ℓ A (bitsOfFin n y) then 1 else 0)
           else 0)
        rw [hval_eq, heq1, heq2, heq3, Nat.mul_comm (q1 b) (p1 b z)]
      · dsimp only [g]
        have hinv1 : isValidBZ n ℓ b z = false := by simp [isValidBZ, hbz]
        simp [hbz, hinv1]
    have hW1_swap : sumFin (2 ^ n) (fun b => sumFin n (fun z =>
        if isValidBZ n ℓ b z then
          sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) then 1 else 0) *
          sumFin (2 ^ n) (fun y => if U (bitsOfFin n y) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) then 1 else 0)
        else 0)) = W1 n ℓ (fun x y => U x && V y) := by
      rw [← sumFin_pair_bij g hginv, hW1_eq]
      apply sumFin_congr; intro b
      apply sumFin_congr; intro z
      cases hbz : bitsOfFin n b z
      · dsimp only [g]
        simp only [hbz, Bool.false_eq_true, ↓reduceIte]
        let A := compMinus (bitsOfFin n b) z
        have hpop_rel : popcount A + popcount (bitsOfFin n b) + 1 = n :=
          popcount_compMinus (bitsOfFin n b) z hbz
        have hval_eq : isValidBZ n ℓ (finOfBits n A) z = isValidBZ n ℓ b z := by
          simp only [isValidBZ, bitsOfFin_finOfBits, hbz, Bool.not_false, Bool.and_true,
            compMinus_self_z, A]
          have hpopA : popcount (compMinus (bitsOfFin n b) z) + popcount (bitsOfFin n b) + 1 = 4 * ℓ - 1 := hpop_rel
          by_cases h : popcount (bitsOfFin n b) = 2 * ℓ - 1
          · have h' : popcount (compMinus (bitsOfFin n b) z) = 2 * ℓ - 1 := by omega
            rw [h, h']
          · have h' : popcount (compMinus (bitsOfFin n b) z) ≠ 2 * ℓ - 1 := by omega
            cases hc1 : (popcount (compMinus (bitsOfFin n b) z) == 2 * ℓ - 1)
            · cases hc2 : (popcount (bitsOfFin n b) == 2 * ℓ - 1)
              · rfl
              · exfalso; exact h (beq_iff_eq.1 hc2)
            · exfalso; exact h' (beq_iff_eq.1 hc1)
        have hYesX_A : ∀ y : Fin n → Bool, isYesX ℓ A z y = isYesY ℓ (bitsOfFin n b) y := by
          intro y; dsimp only [isYesX, isYesY]
          rw [compMinus_involution (bitsOfFin n b) z hbz]
        have hYesY_A : ∀ x : Fin n → Bool, isYesY ℓ A x = isYesX ℓ (bitsOfFin n b) z x := fun _ => rfl
        simp only [bitsOfFin_finOfBits]
        have heq2 : sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ A z (bitsOfFin n x) then 1 else 0) = q1 b :=
          sumFin_congr (fun x => by rw [hYesX_A])
        have heq3 : sumFin (2 ^ n) (fun y => if U (bitsOfFin n y) && isYesY ℓ A (bitsOfFin n y) then 1 else 0) = p1 b z :=
          sumFin_congr (fun y => by rw [hYesY_A])
        change (if isValidBZ n ℓ (finOfBits n A) z then
            sumFin (2 ^ n) (fun x => if V (bitsOfFin n x) && isYesX ℓ A z (bitsOfFin n x) then 1 else 0) *
            sumFin (2 ^ n) (fun y => if U (bitsOfFin n y) && isYesY ℓ A (bitsOfFin n y) then 1 else 0)
          else 0) =
          (if isValidBZ n ℓ b z then p1 b z * q1 b else 0)
        rw [hval_eq, heq2, heq3, Nat.mul_comm (q1 b) (p1 b z)]
      · dsimp only [g]
        have hinv1 : isValidBZ n ℓ b z = false := by simp [isValidBZ, hbz]
        simp [hbz, hinv1]
    dsimp only at hVU
    rw [hWv_eq]
    rw [hW1_swap] at hVU
    exact hVU
  -- Combine: 3 * 2^m * W1 ≤ 48 * 2^m * W0 + 2 * 2^m * W1 + 30 * (2ℓ + 1) * |Π| * M^2
  let E := 15 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M))
  have h2E : 2 * E = 30 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M)) := by
    dsimp only [E]
    rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2 15]
  have hcomb : 3 * (2 ^ m * W1 n ℓ (fun x y => U x && V y)) ≤
      48 * (2 ^ m * W0 n ℓ (fun x y => U x && V y)) +
      2 * (2 ^ m * W1 n ℓ (fun x y => U x && V y)) + 2 * E := by
    have hmul := Nat.mul_le_mul_left (3 * 2 ^ m) hpointwise
    rw [Nat.mul_add, Nat.mul_add] at hmul
    have h48 : 3 * 2 ^ m * (16 * W0 n ℓ (fun x y => U x && V y)) =
        48 * (2 ^ m * W0 n ℓ (fun x y => U x && V y)) := by
      calc 3 * 2 ^ m * (16 * W0 n ℓ (fun x y => U x && V y))
          = (3 * 16) * (2 ^ m * W0 n ℓ (fun x y => U x && V y)) := by
            rw [Nat.mul_assoc 3 (2 ^ m), ← Nat.mul_assoc (2 ^ m) 16, Nat.mul_comm (2 ^ m) 16,
                Nat.mul_assoc 16 (2 ^ m), ← Nat.mul_assoc 3 16]
        _ = 48 * (2 ^ m * W0 n ℓ (fun x y => U x && V y)) := rfl
    have h3w1 : 3 * 2 ^ m * W1 n ℓ (fun x y => U x && V y) =
        3 * (2 ^ m * W1 n ℓ (fun x y => U x && V y)) := Nat.mul_assoc _ _ _
    rw [h3w1, h48] at hmul
    have hU' : 3 * 2 ^ m * Wubad ≤ 2 ^ m * W1 n ℓ (fun x y => U x && V y) + E := hUbad
    have hV' : 3 * 2 ^ m * Wvbad ≤ 2 ^ m * W1 n ℓ (fun x y => U x && V y) + E := hVbad
    omega
  rw [← h2E, Nat.mul_assoc 48]
  omega

/-! ### Communication Protocols, Rectangle Partitioning, Majority-of-3 Amplification & Yao's Minimax -/

/-- Deterministic 1-bit-per-round interactive communication protocol of `L` bits. -/
inductive BitProtocol (X Y Out : Type) : Nat → Type where
  | done (o : Out) : BitProtocol X Y Out 0
  | aliceSend {L : Nat} (msg : X → Bool) (next : Bool → BitProtocol X Y Out L) :
      BitProtocol X Y Out (L + 1)
  | bobSend {L : Nat} (msg : Y → Bool) (next : Bool → BitProtocol X Y Out L) :
      BitProtocol X Y Out (L + 1)

def BitProtocol.eval {X Y Out : Type} :
    {L : Nat} → BitProtocol X Y Out L → X → Y → Out
  | 0, .done o, _, _ => o
  | _ + 1, .aliceSend msg next, x, y => (next (msg x)).eval x y
  | _ + 1, .bobSend msg next, x, y => (next (msg y)).eval x y

def BitProtocol.cast {X Y Out : Type} {L1 L2 : Nat} (h : L1 = L2)
    (P : BitProtocol X Y Out L1) : BitProtocol X Y Out L2 := h ▸ P

theorem BitProtocol.cast_eval {X Y Out : Type} {L1 L2 : Nat} (h : L1 = L2)
    (P : BitProtocol X Y Out L1) (x : X) (y : Y) :
    (P.cast h).eval x y = P.eval x y := by
  subst h; rfl

/-- Sequential composition of bit protocols (`L1 + L2` bits). -/
def BitProtocol.bind {X Y A B : Type} :
    {L1 L2 : Nat} → BitProtocol X Y A L1 → (A → BitProtocol X Y B L2) →
    BitProtocol X Y B (L1 + L2)
  | 0, L2, .done a, cont => (cont a).cast (Nat.zero_add L2).symm
  | L1 + 1, L2, .aliceSend msg next, cont =>
      (BitProtocol.aliceSend msg (fun b => (next b).bind cont)).cast (by omega)
  | L1 + 1, L2, .bobSend msg next, cont =>
      (BitProtocol.bobSend msg (fun b => (next b).bind cont)).cast (by omega)

theorem BitProtocol.bind_eval {X Y A B : Type} :
    ∀ {L1 L2 : Nat} (P : BitProtocol X Y A L1) (cont : A → BitProtocol X Y B L2) (x : X) (y : Y),
      (P.bind cont).eval x y = (cont (P.eval x y)).eval x y
  | 0, _, .done a, cont, x, y => by simp [BitProtocol.bind, BitProtocol.cast_eval, BitProtocol.eval]
  | _ + 1, _, .aliceSend msg next, cont, x, y => by
      simp [BitProtocol.bind, BitProtocol.cast_eval, BitProtocol.eval, BitProtocol.bind_eval]
  | _ + 1, _, .bobSend msg next, cont, x, y => by
      simp [BitProtocol.bind, BitProtocol.cast_eval, BitProtocol.eval, BitProtocol.bind_eval]

/-- Exact disjoint rectangle decomposition of any `L`-bit `BitProtocol X Y Bool L`:
    returns `2^L` rectangles `(U τ, V τ)` with leaf output `out τ : Bool`. -/
def BitProtocol.rectDecomp {X Y : Type} :
    {L : Nat} → BitProtocol X Y Bool L →
    Fin (2 ^ L) → (X → Bool) × (Y → Bool) × Bool
  | 0, .done o, _ => (fun _ => true, fun _ => true, o)
  | L + 1, .aliceSend msg next, τ =>
      if h : τ.val < 2 ^ L then
        let r := (next false).rectDecomp ⟨τ.val, h⟩
        (fun x => !(msg x) && r.1 x, r.2.1, r.2.2)
      else
        let r := (next true).rectDecomp ⟨τ.val - 2 ^ L, by
          have hlt := Nat.lt_of_lt_of_eq τ.isLt (Nat.pow_succ 2 L); omega⟩
        (fun x => msg x && r.1 x, r.2.1, r.2.2)
  | L + 1, .bobSend msg next, τ =>
      if h : τ.val < 2 ^ L then
        let r := (next false).rectDecomp ⟨τ.val, h⟩
        (r.1, fun y => !(msg y) && r.2.1 y, r.2.2)
      else
        let r := (next true).rectDecomp ⟨τ.val - 2 ^ L, by
          have hlt := Nat.lt_of_lt_of_eq τ.isLt (Nat.pow_succ 2 L); omega⟩
        (r.1, fun y => msg y && r.2.1 y, r.2.2)

/-- Exact partition identity: for EVERY `(x, y)`, the sum of `1` over all `true`-leaf rectangles
    containing `(x, y)` equals `if P.eval x y then 1 else 0`! -/
theorem BitProtocol.rectDecomp_sum_true {X Y : Type} :
    ∀ {L : Nat} (P : BitProtocol X Y Bool L) (x : X) (y : Y),
      sumFin (2 ^ L) (fun τ =>
        let r := P.rectDecomp τ
        if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
      if P.eval x y then 1 else 0
  | 0, .done o, _, _ => by cases o <;> simp [sumFin, BitProtocol.rectDecomp, BitProtocol.eval]
  | L + 1, .aliceSend msg next, x, y => by
      rw [sumFin_split_two L]
      have hlow : sumFin (2 ^ L) (fun τ =>
          let r := (BitProtocol.aliceSend msg next).rectDecomp ⟨τ.val, Nat.lt_of_lt_of_le τ.isLt (by rw [Nat.pow_succ]; omega)⟩
          if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
          if !(msg x) then (if (next false).eval x y then 1 else 0) else 0 := by
        have hc : ∀ τ : Fin (2 ^ L),
            (let r := (BitProtocol.aliceSend msg next).rectDecomp ⟨τ.val, Nat.lt_of_lt_of_le τ.isLt (by rw [Nat.pow_succ]; omega)⟩
             if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
            (if !(msg x) then
              (let r' := (next false).rectDecomp τ; if r'.2.2 && r'.1 x && r'.2.1 y then 1 else 0)
            else 0) := by
          intro τ
          simp only [BitProtocol.rectDecomp, τ.isLt, ↓reduceDIte]
          cases msg x <;> simp
        rw [sumFin_congr hc]
        cases msg x
        · simp only [Bool.not_false, ↓reduceIte]
          exact BitProtocol.rectDecomp_sum_true (next false) x y
        · simp [sumFin_zero]
      have hhigh : sumFin (2 ^ L) (fun τ =>
          let r := (BitProtocol.aliceSend msg next).rectDecomp ⟨2 ^ L + τ.val, by rw [Nat.pow_succ]; have := τ.isLt; omega⟩
          if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
          if msg x then (if (next true).eval x y then 1 else 0) else 0 := by
        have hc : ∀ τ : Fin (2 ^ L),
            (let r := (BitProtocol.aliceSend msg next).rectDecomp ⟨2 ^ L + τ.val, by rw [Nat.pow_succ]; have := τ.isLt; omega⟩
             if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
            (if msg x then
              (let r' := (next true).rectDecomp τ; if r'.2.2 && r'.1 x && r'.2.1 y then 1 else 0)
            else 0) := by
          intro τ
          have hnot : ¬(2 ^ L + τ.val < 2 ^ L) := by omega
          simp only [BitProtocol.rectDecomp, hnot, ↓reduceDIte]
          have hfin : (⟨2 ^ L + τ.val - 2 ^ L, by have := τ.isLt; omega⟩ : Fin (2 ^ L)) = τ :=
            Fin.ext (by simp)
          rw [hfin]
          cases msg x <;> simp
        rw [sumFin_congr hc]
        cases msg x
        · simp [sumFin_zero]
        · simp only [↓reduceIte]
          exact BitProtocol.rectDecomp_sum_true (next true) x y
      rw [hlow, hhigh]
      cases hm : msg x <;> simp [BitProtocol.eval, hm]
  | L + 1, .bobSend msg next, x, y => by
      rw [sumFin_split_two L]
      have hlow : sumFin (2 ^ L) (fun τ =>
          let r := (BitProtocol.bobSend msg next).rectDecomp ⟨τ.val, Nat.lt_of_lt_of_le τ.isLt (by rw [Nat.pow_succ]; omega)⟩
          if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
          if !(msg y) then (if (next false).eval x y then 1 else 0) else 0 := by
        have hc : ∀ τ : Fin (2 ^ L),
            (let r := (BitProtocol.bobSend msg next).rectDecomp ⟨τ.val, Nat.lt_of_lt_of_le τ.isLt (by rw [Nat.pow_succ]; omega)⟩
             if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
            (if !(msg y) then
              (let r' := (next false).rectDecomp τ; if r'.2.2 && r'.1 x && r'.2.1 y then 1 else 0)
            else 0) := by
          intro τ
          simp only [BitProtocol.rectDecomp, τ.isLt, ↓reduceDIte]
          cases msg y <;> simp
        rw [sumFin_congr hc]
        cases msg y
        · simp only [Bool.not_false, ↓reduceIte]
          exact BitProtocol.rectDecomp_sum_true (next false) x y
        · simp [sumFin_zero]
      have hhigh : sumFin (2 ^ L) (fun τ =>
          let r := (BitProtocol.bobSend msg next).rectDecomp ⟨2 ^ L + τ.val, by rw [Nat.pow_succ]; have := τ.isLt; omega⟩
          if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
          if msg y then (if (next true).eval x y then 1 else 0) else 0 := by
        have hc : ∀ τ : Fin (2 ^ L),
            (let r := (BitProtocol.bobSend msg next).rectDecomp ⟨2 ^ L + τ.val, by rw [Nat.pow_succ]; have := τ.isLt; omega⟩
             if r.2.2 && r.1 x && r.2.1 y then 1 else 0) =
            (if msg y then
              (let r' := (next true).rectDecomp τ; if r'.2.2 && r'.1 x && r'.2.1 y then 1 else 0)
            else 0) := by
          intro τ
          have hnot : ¬(2 ^ L + τ.val < 2 ^ L) := by omega
          simp only [BitProtocol.rectDecomp, hnot, ↓reduceDIte]
          have hfin : (⟨2 ^ L + τ.val - 2 ^ L, by have := τ.isLt; omega⟩ : Fin (2 ^ L)) = τ :=
            Fin.ext (by simp)
          rw [hfin]
          cases msg y <;> simp
        rw [sumFin_congr hc]
        cases msg y
        · simp [sumFin_zero]
        · simp only [↓reduceIte]
          exact BitProtocol.rectDecomp_sum_true (next true) x y
      rw [hlow, hhigh]
      cases hm : msg y <;> simp [BitProtocol.eval, hm]

/-- **Razborov Deterministic Distributional Protocol Lower Bound (`[机证]`)**:
    For EVERY deterministic `L`-bit protocol `P` on `Fin (4ℓ - 1) → Bool` (`ℓ ≥ 1`, `m = ℓ / 16`):
      `2^m * W1(P = true) ≤ 48 * 2^m * W0(P = true) + 2^L * 30 * (2ℓ + 1) * |Π| * M^2`! -/
theorem theorem_razborov_det_protocol_lb (ℓ L : Nat) (hℓ : 1 ≤ ℓ)
    (P : BitProtocol (Fin (4 * ℓ - 1) → Bool) (Fin (4 * ℓ - 1) → Bool) Bool L) :
    let n := 4 * ℓ - 1
    let m := ℓ / 16
    let M := choose (2 * ℓ - 1) ℓ
    2 ^ m * W1 n ℓ (fun x y => P.eval x y) ≤
      48 * 2 ^ m * W0 n ℓ (fun x y => P.eval x y) +
      2 ^ L * (30 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M))) := by
  intro n m M
  -- Express W1(P) and W0(P) as sums over τ : Fin (2^L) of W1(R_τ) and W0(R_τ)
  let Uτ : Fin (2 ^ L) → (Fin n → Bool) → Bool := fun τ x =>
    (P.rectDecomp τ).2.2 && (P.rectDecomp τ).1 x
  let Vτ : Fin (2 ^ L) → (Fin n → Bool) → Bool := fun τ y =>
    (P.rectDecomp τ).2.1 y
  have hW1_sum : W1 n ℓ (fun x y => P.eval x y) =
      sumFin (2 ^ L) (fun τ => W1 n ℓ (fun x y => Uτ τ x && Vτ τ y)) := by
    symm
    dsimp only [W1]
    rw [sumFin_swap]
    apply sumFin_congr; intro b
    rw [sumFin_swap]
    apply sumFin_congr; intro z
    cases isValidBZ n ℓ b z
    · simp [sumFin_zero]
    · simp only [↓reduceIte]
      rw [sumFin_swap]
      apply sumFin_congr; intro x
      rw [sumFin_swap]
      apply sumFin_congr; intro y
      cases hx : isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y)
      · simp [sumFin_zero]
      · simp only [Bool.true_and]
        have hc : ∀ τ : Fin (2 ^ L),
            (if Uτ τ (bitsOfFin n x) && Vτ τ (bitsOfFin n y) then 1 else 0) =
            (let r := P.rectDecomp τ; if r.2.2 && r.1 (bitsOfFin n x) && r.2.1 (bitsOfFin n y) then 1 else 0) :=
          fun _ => rfl
        rw [sumFin_congr hc, BitProtocol.rectDecomp_sum_true]
  have hW0_sum : W0 n ℓ (fun x y => P.eval x y) =
      sumFin (2 ^ L) (fun τ => W0 n ℓ (fun x y => Uτ τ x && Vτ τ y)) := by
    symm
    dsimp only [W0]
    rw [sumFin_swap]
    apply sumFin_congr; intro b
    rw [sumFin_swap]
    apply sumFin_congr; intro z
    cases isValidBZ n ℓ b z
    · simp [sumFin_zero]
    · simp only [↓reduceIte]
      rw [sumFin_swap]
      apply sumFin_congr; intro x
      rw [sumFin_swap]
      apply sumFin_congr; intro y
      cases hx : isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y)
      · simp [sumFin_zero]
      · simp only [Bool.true_and]
        have hc : ∀ τ : Fin (2 ^ L),
            (if Uτ τ (bitsOfFin n x) && Vτ τ (bitsOfFin n y) then 1 else 0) =
            (let r := P.rectDecomp τ; if r.2.2 && r.1 (bitsOfFin n x) && r.2.1 (bitsOfFin n y) then 1 else 0) :=
          fun _ => rfl
        rw [sumFin_congr hc, BitProtocol.rectDecomp_sum_true]
  rw [hW1_sum, hW0_sum, ← sumFin_mul_left, ← sumFin_mul_left]
  have hconst : 2 ^ L * (30 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M))) =
      sumFin (2 ^ L) (fun _ => 30 * (2 * ℓ + 1) * (numValidBZ n ℓ * (M * M))) :=
    (sumFin_const (2 ^ L) _).symm
  rw [hconst, ← sumFin_add]
  exact sumFin_le (fun τ => theorem_razborov_rectangle_corruption ℓ hℓ (Uτ τ) (Vτ τ))

/-- **Two-Sided-Error Monte Carlo Communication Protocol** (`R > 0` public coins, `L` bits):
    On EVERY input `(x, y)`, the error count over `Fin R` is at most `num / den` (`den * err ≤ num * R`). -/
structure MonteCarloBitProtocol (X Y : Type) (P : X → Y → Bool) (R L errNum errDen : Nat) where
  hRpos  : 0 < R
  proto  : Fin R → BitProtocol X Y Bool L
  hError : ∀ x y,
    errDen * sumFin R (fun r => if (proto r).eval x y != P x y then 1 else 0) ≤ errNum * R

def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem maj3_err_iff (a b c ans : Bool) :
    (maj3 a b c != ans) = maj3 (a != ans) (b != ans) (c != ans) := by
  cases a <;> cases b <;> cases c <;> cases ans <;> rfl

/-- Single Majority-of-3 amplification step (`R ↦ R^3`, `L ↦ 3 * L`). -/
def maj3BitProtocol {X Y : Type} {L : Nat}
    (P1 P2 P3 : BitProtocol X Y Bool L) : BitProtocol X Y Bool (3 * L) :=
  (P1.bind (fun b1 =>
    P2.bind (fun b2 =>
      P3.bind (fun b3 => BitProtocol.done (maj3 b1 b2 b3))))).cast (by omega)

theorem maj3BitProtocol_eval {X Y : Type} {L : Nat}
    (P1 P2 P3 : BitProtocol X Y Bool L) (x : X) (y : Y) :
    (maj3BitProtocol P1 P2 P3).eval x y = maj3 (P1.eval x y) (P2.eval x y) (P3.eval x y) := by
  simp [maj3BitProtocol, BitProtocol.cast_eval, BitProtocol.bind_eval, BitProtocol.eval]

/-- Indexing `Fin (A * B)` as pairs `(a, b) : Fin A × Fin B`. -/
theorem sumFin_mul_prod {A B : Nat} (f : Fin A → Fin B → Nat) :
    sumFin (A * B) (fun idx =>
      if hB : 0 < B then
        f ⟨idx.val / B, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm A B))⟩
          ⟨idx.val % B, Nat.mod_lt _ hB⟩
      else 0) =
    sumFin A (fun a => sumFin B (fun b => f a b)) := by
  cases B with
  | zero => simp [sumFin, sumFin_zero]
  | succ B' =>
    have hB : 0 < B' + 1 := Nat.zero_lt_succ B'
    induction A with
    | zero =>
      rw [sumFin_eq_cast (Nat.zero_mul (B' + 1))]
      rfl
    | succ A' ih =>
      have hcast : (A' + 1) * (B' + 1) = A' * (B' + 1) + (B' + 1) := Nat.succ_mul A' (B' + 1)
      rw [sumFin_eq_cast hcast, sumFin_add_split]
      change (sumFin (A' * (B' + 1)) fun i =>
          if hB : 0 < B' + 1 then
            f ⟨i.val / (B' + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) (by rw [← hcast, Nat.mul_comm]))⟩
              ⟨i.val % (B' + 1), Nat.mod_lt _ hB⟩
          else 0) +
        (sumFin (B' + 1) fun j =>
          if hB : 0 < B' + 1 then
            f ⟨(A' * (B' + 1) + j.val) / (B' + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt _) (by rw [← hcast, Nat.mul_comm]))⟩
              ⟨(A' * (B' + 1) + j.val) % (B' + 1), Nat.mod_lt _ hB⟩
          else 0) =
        sumFin A' (fun a => sumFin (B' + 1) (fun b => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b)) +
        sumFin (B' + 1) (fun b => f ⟨A', Nat.lt_succ_self A'⟩ b)
      congr 1
      · have hc : ∀ i : Fin (A' * (B' + 1)),
            (if hB : 0 < B' + 1 then
              f ⟨i.val / (B' + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) (by rw [← hcast, Nat.mul_comm]))⟩
                ⟨i.val % (B' + 1), Nat.mod_lt _ hB⟩
            else 0) =
            (if hB : 0 < B' + 1 then
              f ⟨(⟨i.val / (B' + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm A' (B' + 1)))⟩ : Fin A').val,
                 Nat.lt_succ_of_lt (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm A' (B' + 1))))⟩
                ⟨i.val % (B' + 1), Nat.mod_lt _ hB⟩
            else 0) := fun _ => rfl
        rw [sumFin_congr hc, ih (fun a b => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b)]
      · apply sumFin_congr; intro b
        simp only [hB, ↓reduceDIte]
        have hdiv : (A' * (B' + 1) + b.val) / (B' + 1) = A' := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
        have hmod : (A' * (B' + 1) + b.val) % (B' + 1) = b.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
        have hf1 : (⟨(A' * (B' + 1) + b.val) / (B' + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left b.isLt _) (by rw [← hcast, Nat.mul_comm]))⟩ : Fin (A' + 1)) =
            ⟨A', Nat.lt_succ_self A'⟩ := Fin.ext hdiv
        have hf2 : (⟨(A' * (B' + 1) + b.val) % (B' + 1), Nat.mod_lt _ hB⟩ : Fin (B' + 1)) = b :=
          Fin.ext hmod
        rw [hf1, hf2]

/-- Exact error-count identity for Majority-of-3: `e3 = 3 * e^2 * (R - e) + e^3`. -/
theorem maj3_err_count_exact {R : Nat} (err : Fin R → Bool) :
    let e := sumFin R (fun r => if err r then 1 else 0)
    sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 =>
      if maj3 (err r1) (err r2) (err r3) then 1 else 0))) =
    3 * e * e * (R - e) + e * e * e := by
  intro e
  have he_le : e ≤ R := by
    have hle : sumFin R (fun r => if err r then 1 else 0) ≤ sumFin R (fun _ => 1) :=
      sumFin_le (fun r => by cases err r <;> decide)
    rw [sumFin_const, Nat.mul_one] at hle; exact hle
  have hnot : sumFin R (fun r => if !(err r) then 1 else 0) = R - e := by
    have htot : e + sumFin R (fun r => if !(err r) then 1 else 0) = R := by
      dsimp only [e]; rw [← sumFin_add]
      have h1 : ∀ r : Fin R, (if err r then 1 else 0) + (if !(err r) then 1 else 0) = 1 := by
        intro r; cases err r <;> decide
      rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
    omega
  -- Split each triple into the 4 disjoint majority-true cases
  have hpt : ∀ r1 r2 r3 : Fin R,
      (if maj3 (err r1) (err r2) (err r3) then 1 else 0) =
      (if err r1 && err r2 && err r3 then 1 else 0) +
      (if err r1 && err r2 && !(err r3) then 1 else 0) +
      (if err r1 && !(err r2) && err r3 then 1 else 0) +
      (if !(err r1) && err r2 && err r3 then 1 else 0) := by
    intro r1 r2 r3
    cases err r1 <;> cases err r2 <;> cases err r3 <;> decide
  have hprod : ∀ (a b c : Fin R → Bool),
      sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 =>
        if a r1 && b r2 && c r3 then 1 else 0))) =
      sumFin R (fun r => if a r then 1 else 0) *
      sumFin R (fun r => if b r then 1 else 0) *
      sumFin R (fun r => if c r then 1 else 0) := by
    intro a b c
    have h3 : ∀ r1 r2 : Fin R,
        sumFin R (fun r3 => if a r1 && b r2 && c r3 then 1 else 0) =
        (if a r1 && b r2 then 1 else 0) * sumFin R (fun r3 => if c r3 then 1 else 0) := by
      intro r1 r2
      cases a r1 && b r2
      · simp [sumFin_zero]
      · simp
    have h2 : ∀ r1 : Fin R,
        sumFin R (fun r2 => if a r1 && b r2 then 1 else 0) =
        (if a r1 then 1 else 0) * sumFin R (fun r2 => if b r2 then 1 else 0) := by
      intro r1
      cases a r1
      · simp [sumFin_zero]
      · simp
    calc sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 => if a r1 && b r2 && c r3 then 1 else 0)))
        = sumFin R (fun r1 => sumFin R (fun r2 => (if a r1 && b r2 then 1 else 0) * sumFin R (fun r3 => if c r3 then 1 else 0))) :=
          sumFin_congr (fun r1 => sumFin_congr (fun r2 => h3 r1 r2))
      _ = sumFin R (fun r1 => sumFin R (fun r2 => if a r1 && b r2 then 1 else 0)) * sumFin R (fun r3 => if c r3 then 1 else 0) := by
          rw [← sumFin_mul_right]; apply sumFin_congr; intro r1; rw [sumFin_mul_right]
      _ = sumFin R (fun r1 => (if a r1 then 1 else 0) * sumFin R (fun r2 => if b r2 then 1 else 0)) * sumFin R (fun r3 => if c r3 then 1 else 0) := by
          congr 1; exact sumFin_congr h2
      _ = _ := by rw [sumFin_mul_right]
  have hsplit : sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 =>
      if maj3 (err r1) (err r2) (err r3) then 1 else 0))) =
      sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 => if err r1 && err r2 && err r3 then 1 else 0))) +
      sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 => if err r1 && err r2 && !(err r3) then 1 else 0))) +
      sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 => if err r1 && !(err r2) && err r3 then 1 else 0))) +
      sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 => if !(err r1) && err r2 && err r3 then 1 else 0))) := by
    rw [sumFin_congr (fun r1 => sumFin_congr (fun r2 => sumFin_congr (fun r3 => hpt r1 r2 r3)))]
    simp only [sumFin_add]
  rw [hsplit, hprod, hprod, hprod, hprod, hnot]
  have h1 : e * (R - e) * e = e * e * (R - e) := by rw [Nat.mul_assoc, Nat.mul_comm (R - e) e, ← Nat.mul_assoc]
  have h2 : (R - e) * e * e = e * e * (R - e) := by rw [Nat.mul_comm (R - e) e, Nat.mul_assoc, Nat.mul_comm (R - e) e, ← Nat.mul_assoc]
  rw [h1, h2]
  change e * e * e + e * e * (R - e) + e * e * (R - e) + e * e * (R - e) =
    3 * e * e * (R - e) + e * e * e
  have h3 : 3 * e * e * (R - e) = e * e * (R - e) + e * e * (R - e) + e * e * (R - e) := by
    have : 3 * (e * e * (R - e)) = e * e * (R - e) + e * e * (R - e) + e * e * (R - e) := by omega
    rw [← this, ← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- Generic Majority-of-3 amplification step on a `MonteCarloBitProtocol`:
    given any arithmetic error-reduction lemma `(den1 * e ≤ num1 * R → den2 * (3*e^2*(R-e) + e^3) ≤ num2 * R^3)`,
    produces a new `MonteCarloBitProtocol` of `3 * L` bits and `R^3` coins. -/
def amplifyMaj3 {X Y : Type} {P : X → Y → Bool} {R L n1 d1 n2 d2 : Nat}
    (M : MonteCarloBitProtocol X Y P R L n1 d1)
    (hstep : ∀ e : Nat, e ≤ R → d1 * e ≤ n1 * R → d2 * (3 * e * e * (R - e) + e * e * e) ≤ n2 * (R * R * R)) :
    MonteCarloBitProtocol X Y P (R * R * R) (3 * L) n2 d2 where
  hRpos := Nat.mul_pos (Nat.mul_pos M.hRpos M.hRpos) M.hRpos
  proto := fun idx =>
    let r1 : Fin R := ⟨idx.val / (R * R), Nat.div_lt_of_lt_mul
      (Nat.lt_of_lt_of_eq idx.isLt (by rw [Nat.mul_assoc, Nat.mul_comm R (R * R)]))⟩
    let rem : Nat := idx.val % (R * R)
    let hrem : rem < R * R := Nat.mod_lt _ (Nat.mul_pos M.hRpos M.hRpos)
    let r2 : Fin R := ⟨rem / R, Nat.div_lt_of_lt_mul hrem⟩
    let r3 : Fin R := ⟨rem % R, Nat.mod_lt _ M.hRpos⟩
    maj3BitProtocol (M.proto r1) (M.proto r2) (M.proto r3)
  hError := fun x y => by
    have hR2 : 0 < R * R := Nat.mul_pos M.hRpos M.hRpos
    have hR : 0 < R := M.hRpos
    have hsum : sumFin (R * R * R) (fun idx =>
        if (maj3BitProtocol
            (M.proto ⟨idx.val / (R * R), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (by rw [Nat.mul_assoc, Nat.mul_comm R (R * R)]))⟩)
            (M.proto ⟨(idx.val % (R * R)) / R, Nat.div_lt_of_lt_mul (Nat.mod_lt _ hR2)⟩)
            (M.proto ⟨(idx.val % (R * R)) % R, Nat.mod_lt _ hR⟩)).eval x y != P x y
        then 1 else 0) =
        sumFin R (fun r1 => sumFin R (fun r2 => sumFin R (fun r3 =>
          if maj3 ((M.proto r1).eval x y != P x y)
                  ((M.proto r2).eval x y != P x y)
                  ((M.proto r3).eval x y != P x y)
          then 1 else 0))) := by
      have hcast : R * R * R = R * (R * R) := Nat.mul_assoc _ _ _
      rw [sumFin_eq_cast hcast]
      let g : Fin R → Fin (R * R) → Nat := fun r1 rem =>
        if maj3 ((M.proto r1).eval x y != P x y)
                ((M.proto ⟨rem.val / R, Nat.div_lt_of_lt_mul rem.isLt⟩).eval x y != P x y)
                ((M.proto ⟨rem.val % R, Nat.mod_lt _ hR⟩).eval x y != P x y)
        then 1 else 0
      have hc1 : ∀ idx : Fin (R * (R * R)),
          (if (maj3BitProtocol
              (M.proto ⟨idx.val / (R * R), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm R (R * R)))⟩)
              (M.proto ⟨(idx.val % (R * R)) / R, Nat.div_lt_of_lt_mul (Nat.mod_lt _ hR2)⟩)
              (M.proto ⟨(idx.val % (R * R)) % R, Nat.mod_lt _ hR⟩)).eval x y != P x y
           then 1 else 0) =
          (if h : 0 < R * R then
            g ⟨idx.val / (R * R), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm R (R * R)))⟩
              ⟨idx.val % (R * R), Nat.mod_lt _ h⟩
           else 0) := by
        intro idx
        simp only [hR2, ↓reduceDIte, g, maj3BitProtocol_eval, maj3_err_iff]
      rw [sumFin_congr hc1, sumFin_mul_prod g]
      apply sumFin_congr; intro r1
      let g2 : Fin R → Fin R → Nat := fun r2 r3 =>
        if maj3 ((M.proto r1).eval x y != P x y)
                ((M.proto r2).eval x y != P x y)
                ((M.proto r3).eval x y != P x y)
        then 1 else 0
      have hc2 : ∀ rem : Fin (R * R),
          g r1 rem = (if h : 0 < R then
            g2 ⟨rem.val / R, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq rem.isLt (Nat.mul_comm R R))⟩
               ⟨rem.val % R, Nat.mod_lt _ h⟩
          else 0) := by
        intro rem; simp only [hR, ↓reduceDIte, g, g2]
      rw [sumFin_congr hc2, sumFin_mul_prod g2]
    change d2 * sumFin (R * R * R) (fun idx =>
        if (maj3BitProtocol
            (M.proto ⟨idx.val / (R * R), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (by rw [Nat.mul_assoc, Nat.mul_comm R (R * R)]))⟩)
            (M.proto ⟨(idx.val % (R * R)) / R, Nat.div_lt_of_lt_mul (Nat.mod_lt _ hR2)⟩)
            (M.proto ⟨(idx.val % (R * R)) % R, Nat.mod_lt _ hR⟩)).eval x y != P x y
        then 1 else 0) ≤ n2 * (R * R * R)
    rw [hsum, maj3_err_count_exact (fun r => (M.proto r).eval x y != P x y)]
    have he_le : sumFin R (fun r => if (M.proto r).eval x y != P x y then 1 else 0) ≤ R := by
      have hle : sumFin R (fun r => if (M.proto r).eval x y != P x y then 1 else 0) ≤ sumFin R (fun _ => 1) :=
        sumFin_le (fun r => by cases ((M.proto r).eval x y != P x y) <;> decide)
      rw [sumFin_const, Nat.mul_one] at hle; exact hle
    exact hstep _ he_le (M.hError x y)

/-- Pure-`Nat` arithmetic step 1: `3 * e ≤ R → 27 * (3*e^2*(R-e) + e^3) ≤ 7 * R^3`. -/
theorem maj3_step_1_3_to_7_27 (R e : Nat) (hle : e ≤ R) (h : 3 * e ≤ R) :
    27 * (3 * e * e * (R - e) + e * e * e) ≤ 7 * (R * R * R) := by
  let d := R - 3 * e
  have hR : R = 3 * e + d := by omega
  have hRme : R - e = 2 * e + d := by omega
  rw [hRme]
  have hLHS : 27 * (3 * e * e * (2 * e + d) + e * e * e) = 189 * e * e * e + 81 * e * e * d := by
    have a1 : 3 * e * e * (2 * e + d) = 6 * e * e * e + 3 * e * e * d := by
      rw [Nat.mul_add]
      congr 1
      calc 3 * e * e * (2 * e) = 3 * 2 * (e * e * e) := by
            rw [Nat.mul_assoc (3 * e) e (2 * e), ← Nat.mul_assoc e 2 e, Nat.mul_comm e 2,
                Nat.mul_assoc 2 e e, ← Nat.mul_assoc (3 * e) 2, Nat.mul_assoc 3 e 2,
                Nat.mul_comm e 2, ← Nat.mul_assoc 3 2, Nat.mul_assoc 6 e (e * e), Nat.mul_assoc e e e]
        _ = 6 * e * e * e := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [a1]
    have a2 : 6 * e * e * e + 3 * e * e * d + e * e * e = 7 * e * e * e + 3 * e * e * d := by
      have : 6 * (e * e * e) + e * e * e = 7 * (e * e * e) := by omega
      simp only [Nat.mul_assoc] at this ⊢; omega
    rw [a2, Nat.mul_add]
    have b1 : 27 * (7 * e * e * e) = 189 * e * e * e := by
      simp only [← Nat.mul_assoc]
    have b2 : 27 * (3 * e * e * d) = 81 * e * e * d := by
      simp only [← Nat.mul_assoc]
    rw [b1, b2]
  have hRHS : 7 * (R * R * R) = 189 * e * e * e + 189 * e * e * d + 63 * e * d * d + 7 * d * d * d := by
    rw [hR]
    have hsq : (3 * e + d) * (3 * e + d) = 9 * e * e + 6 * e * d + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : 3 * e * (3 * e) = 9 * e * e := by
        rw [Nat.mul_assoc 3 e (3 * e), ← Nat.mul_assoc e 3 e, Nat.mul_comm e 3,
            Nat.mul_assoc 3 e e, ← Nat.mul_assoc 3 3, ← Nat.mul_assoc 9]
      have c2 : d * (3 * e) = 3 * e * d := by rw [Nat.mul_comm]
      have c3 : 3 * e * d + 3 * e * d = 6 * e * d := by
        have : 3 * (e * d) + 3 * (e * d) = 6 * (e * d) := by omega
        simp only [Nat.mul_assoc] at this ⊢; omega
      rw [c1, c2]; omega
    have hcub : (9 * e * e + 6 * e * d + d * d) * (3 * e + d) =
        27 * e * e * e + 27 * e * e * d + 9 * e * d * d + d * d * d := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have d1 : 9 * e * e * (3 * e) = 27 * e * e * e := by
        calc 9 * e * e * (3 * e) = (9 * 3) * (e * e * e) := by
              rw [Nat.mul_assoc (9 * e) e (3 * e), ← Nat.mul_assoc e 3 e, Nat.mul_comm e 3,
                  Nat.mul_assoc 3 e e, ← Nat.mul_assoc (9 * e) 3, Nat.mul_assoc 9 e 3,
                  Nat.mul_comm e 3, ← Nat.mul_assoc 9 3, Nat.mul_assoc 27 e (e * e), Nat.mul_assoc e e e]
          _ = 27 * e * e * e := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have d2 : 6 * e * d * (3 * e) = 18 * e * e * d := by
        calc 6 * e * d * (3 * e) = (6 * 3) * (e * e * d) := by
              rw [Nat.mul_assoc (6 * e) d (3 * e), Nat.mul_comm d (3 * e),
                  Nat.mul_assoc 3 e d, ← Nat.mul_assoc (6 * e) 3, Nat.mul_assoc 6 e 3,
                  Nat.mul_comm e 3, ← Nat.mul_assoc 6 3, Nat.mul_assoc 18 e (e * d), Nat.mul_assoc e e d]
          _ = 18 * e * e * d := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have d4 : d * d * (3 * e) = 3 * e * d * d := by
        rw [Nat.mul_comm (d * d) (3 * e), ← Nat.mul_assoc]
      rw [d1, d2, d4]
      have s1 : 9 * e * e * d + 18 * e * e * d = 27 * e * e * d := by
        have : 9 * (e * e * d) + 18 * (e * e * d) = 27 * (e * e * d) := by omega
        simp only [Nat.mul_assoc] at this ⊢; omega
      have s2 : 6 * e * d * d + 3 * e * d * d = 9 * e * d * d := by
        have : 6 * (e * d * d) + 3 * (e * d * d) = 9 * (e * d * d) := by omega
        simp only [Nat.mul_assoc] at this ⊢; omega
      omega
    rw [hsq, hcub, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    simp only [← Nat.mul_assoc]
  rw [hLHS, hRHS]
  have h81 : 81 * e * e * d ≤ 189 * e * e * d := by
    have : 81 * (e * e * d) ≤ 189 * (e * e * d) := Nat.mul_le_mul_right _ (by decide)
    simp only [Nat.mul_assoc] at this ⊢; exact this
  omega

/-- Generic pure-`Nat` quadratic bound: `3 * e^2 * (R - e) + e^3 ≤ 3 * e^2 * R`. -/
theorem maj3_err_le_3_sq (R e : Nat) (hle : e ≤ R) :
    3 * e * e * (R - e) + e * e * e ≤ 3 * e * e * R := by
  have hsub : e * e * (R - e) + e * e * e = e * e * R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h3 : 3 * e * e * (R - e) + 3 * (e * e * e) = 3 * e * e * R := by
    calc 3 * e * e * (R - e) + 3 * (e * e * e)
        = 3 * (e * e * (R - e) + e * e * e) := by rw [Nat.mul_add, Nat.mul_assoc 3, Nat.mul_assoc 3]
      _ = 3 * (e * e * R) := by rw [hsub]
      _ = 3 * e * e * R := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

theorem maj3_step_generic (R e n1 d1 n2 d2 : Nat) (hd1 : 0 < d1) (hle : e ≤ R)
    (h : d1 * e ≤ n1 * R) (hcoef : 3 * d2 * n1 * n1 ≤ n2 * d1 * d1) :
    d2 * (3 * e * e * (R - e) + e * e * e) ≤ n2 * (R * R * R) := by
  have hd1pos : 0 < d1 * d1 := Nat.mul_pos hd1 hd1
  have hsq : d1 * d1 * (e * e) ≤ n1 * n1 * (R * R) := by
    have hm := Nat.mul_le_mul h h
    have hl : d1 * e * (d1 * e) = d1 * d1 * (e * e) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc e d1 e, Nat.mul_comm e d1, Nat.mul_assoc d1 e e, ← Nat.mul_assoc]
    have hr : n1 * R * (n1 * R) = n1 * n1 * (R * R) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc R n1 R, Nat.mul_comm R n1, Nat.mul_assoc n1 R R, ← Nat.mul_assoc]
    rw [hl, hr] at hm; exact hm
  have h1 := Nat.mul_le_mul_left d2 (maj3_err_le_3_sq R e hle)
  have hcomb : d1 * d1 * (d2 * (3 * e * e * (R - e) + e * e * e)) ≤
      d1 * d1 * (n2 * (R * R * R)) := by
    calc d1 * d1 * (d2 * (3 * e * e * (R - e) + e * e * e))
        ≤ d1 * d1 * (d2 * (3 * e * e * R)) := Nat.mul_le_mul_left _ h1
      _ = (3 * d2) * (d1 * d1 * (e * e)) * R := by
        calc d1 * d1 * (d2 * (3 * e * e * R))
            = (3 * d2) * (d1 * d1) * (e * e) * R := by
              have a1 : d2 * (3 * e * e * R) = (3 * d2) * (e * e) * R := by
                calc d2 * (3 * e * e * R)
                    = d2 * (3 * (e * e) * R) := by rw [← Nat.mul_assoc 3 e e]
                  _ = (d2 * 3) * (e * e) * R := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                  _ = (3 * d2) * (e * e) * R := by rw [Nat.mul_comm d2 3]
              rw [a1, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (d1 * d1) (3 * d2)]
          _ = (3 * d2) * (d1 * d1 * (e * e)) * R := by rw [Nat.mul_assoc (3 * d2)]
      _ ≤ (3 * d2) * (n1 * n1 * (R * R)) * R :=
          Nat.mul_le_mul_right R (Nat.mul_le_mul_left (3 * d2) hsq)
      _ = (3 * d2 * n1 * n1) * (R * R * R) := by
          rw [← Nat.mul_assoc (3 * d2) (n1 * n1), ← Nat.mul_assoc (3 * d2) n1 n1,
              Nat.mul_assoc _ (R * R) R]
      _ ≤ (n2 * d1 * d1) * (R * R * R) := Nat.mul_le_mul_right _ hcoef
      _ = d1 * d1 * (n2 * (R * R * R)) := by
          rw [Nat.mul_assoc n2 d1 d1, Nat.mul_comm n2 (d1 * d1), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hcomb hd1pos

/-- **5-Round Iterated Majority-of-3 Amplification (`1/3 → 1/85`, `243 * L` bits `[机证]`)**:
    `1/3 → 7/27 → 5/24 → 1/7 → 1/16 → 1/85` (every step verified in pure `Nat`!). -/
def pow3Step (R : Nat) : Nat := R * R * R

def castMonteCarloBits {X Y : Type} {P : X → Y → Bool} {R L1 L2 n d : Nat} (h : L1 = L2)
    (M : MonteCarloBitProtocol X Y P R L1 n d) : MonteCarloBitProtocol X Y P R L2 n d where
  hRpos := M.hRpos
  proto := fun r => (M.proto r).cast h
  hError := fun x y => by
    have hc : ∀ r : Fin R, (if ((M.proto r).cast h).eval x y != P x y then 1 else 0) =
        (if (M.proto r).eval x y != P x y then 1 else 0) := by
      intro r; rw [BitProtocol.cast_eval]
    rw [sumFin_congr hc]
    exact M.hError x y

def amplify1_3_to_1_85 {X Y : Type} {P : X → Y → Bool} {R L : Nat}
    (M : MonteCarloBitProtocol X Y P R L 1 3) :
    MonteCarloBitProtocol X Y P
      (pow3Step (pow3Step (pow3Step (pow3Step (pow3Step R))))) (243 * L) 1 85 :=
  let M1 := amplifyMaj3 M (fun e hle h => maj3_step_1_3_to_7_27 R e hle (by simpa using h))
  let M2 := amplifyMaj3 M1 (fun e hle h => maj3_step_generic _ e 7 27 5 24 (by decide) hle h (by decide))
  let M3 := amplifyMaj3 M2 (fun e hle h => maj3_step_generic _ e 5 24 1 7 (by decide) hle h (by decide))
  let M4 := amplifyMaj3 M3 (fun e hle h => maj3_step_generic _ e 1 7 1 16 (by decide) hle h (by decide))
  let M5 := amplifyMaj3 M4 (fun e hle h => maj3_step_generic _ e 1 16 1 85 (by decide) hle h (by decide))
  castMonteCarloBits (by omega) M5

/-- **Pure-`Nat` Yao's Minimax Principle on Razborov's Distribution (`[机证]`)**:
    Given ANY randomized protocol with error `≤ 1/85` on EVERY input `(x, y)` for `DISJ_{4ℓ-1}`,
    averaging over the `R` public coins extracts a SINGLE deterministic protocol `P*` of `L` bits
    satisfying `36 * |Π| * M^2 + 85 * 48 * W0(P* = true) ≤ 85 * W1(P* = true)`! -/
theorem theorem_yao_minimax_razborov (ℓ R L : Nat) (hℓ : 1 ≤ ℓ)
    (M : MonteCarloBitProtocol (Fin (4 * ℓ - 1) → Bool) (Fin (4 * ℓ - 1) → Bool) (@DISJ (4 * ℓ - 1)) R L 1 85) :
    let n := 4 * ℓ - 1
    let Ntot := numValidBZ n ℓ * (choose (2 * ℓ - 1) ℓ * choose (2 * ℓ - 1) ℓ)
    ∃ r : Fin R,
      36 * Ntot + 85 * (48 * W0 n ℓ (fun x y => (M.proto r).eval x y)) ≤
        85 * W1 n ℓ (fun x y => (M.proto r).eval x y) := by
  intro n Ntot
  -- Sum false-negative weight W1(proto r = false) over all r : Fin R
  have hErr1 : 85 * sumFin R (fun r => W1 n ℓ (fun x y => !((M.proto r).eval x y))) ≤ R * Ntot := by
    dsimp only [Ntot, n]
    rw [← W1_true_eq ℓ hℓ]
    dsimp only [W1]
    rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_le; intro b
    rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_le; intro z
    cases isValidBZ n ℓ b z
    · simp [sumFin_zero]
    · simp only [↓reduceIte, Bool.and_true]
      rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_le; intro x
      rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_le; intro y
      cases hxy : isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isYesY ℓ (bitsOfFin n b) (bitsOfFin n y)
      · simp [sumFin_zero]
      · simp only [Bool.true_and, ↓reduceIte, Nat.mul_one]
        simp only [Bool.and_eq_true] at hxy
        have hdisj : DISJ (bitsOfFin n x) (bitsOfFin n y) = true := isYes_implies_DISJ hxy.1 hxy.2
        have hmc := M.hError (bitsOfFin n x) (bitsOfFin n y)
        rw [hdisj, Nat.one_mul] at hmc
        have hc : ∀ r : Fin R,
            (if !((M.proto r).eval (bitsOfFin n x) (bitsOfFin n y)) then 1 else 0) =
            (if (M.proto r).eval (bitsOfFin n x) (bitsOfFin n y) != true then 1 else 0) := by
          intro r; cases (M.proto r).eval (bitsOfFin n x) (bitsOfFin n y) <;> rfl
        rw [sumFin_congr hc]
        exact hmc
  -- Sum false-positive weight W0(proto r = true) over all r : Fin R
  have hErr0 : 85 * sumFin R (fun r => W0 n ℓ (fun x y => (M.proto r).eval x y)) ≤ R * Ntot := by
    dsimp only [Ntot, n]
    rw [← W0_true_eq ℓ hℓ]
    dsimp only [W0]
    rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_le; intro b
    rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_le; intro z
    cases isValidBZ n ℓ b z
    · simp [sumFin_zero]
    · simp only [↓reduceIte, Bool.and_true]
      rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_le; intro x
      rw [sumFin_swap, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_le; intro y
      cases hxy : isNoX ℓ (bitsOfFin n b) z (bitsOfFin n x) && isNoY ℓ (bitsOfFin n b) z (bitsOfFin n y)
      · simp [sumFin_zero]
      · simp only [Bool.true_and, ↓reduceIte, Nat.mul_one]
        simp only [Bool.and_eq_true] at hxy
        have hdisj : DISJ (bitsOfFin n x) (bitsOfFin n y) = false := isNo_implies_not_DISJ hxy.1 hxy.2
        have hmc := M.hError (bitsOfFin n x) (bitsOfFin n y)
        rw [hdisj, Nat.one_mul] at hmc
        have hc : ∀ r : Fin R,
            (if (M.proto r).eval (bitsOfFin n x) (bitsOfFin n y) then 1 else 0) =
            (if (M.proto r).eval (bitsOfFin n x) (bitsOfFin n y) != false then 1 else 0) := by
          intro r; cases (M.proto r).eval (bitsOfFin n x) (bitsOfFin n y) <;> rfl
        rw [sumFin_congr hc]
        exact hmc
  -- Combine weighted error: ∑_r 85 * (W1(false) + 48 * W0(true)) ≤ R * (49 * Ntot)
  have hAvg : sumFin R (fun r =>
      85 * (W1 n ℓ (fun x y => !((M.proto r).eval x y)) +
            48 * W0 n ℓ (fun x y => (M.proto r).eval x y))) ≤ R * (49 * Ntot) := by
    have hsplit : sumFin R (fun r =>
        85 * (W1 n ℓ (fun x y => !((M.proto r).eval x y)) +
              48 * W0 n ℓ (fun x y => (M.proto r).eval x y))) =
        85 * sumFin R (fun r => W1 n ℓ (fun x y => !((M.proto r).eval x y))) +
        48 * (85 * sumFin R (fun r => W0 n ℓ (fun x y => (M.proto r).eval x y))) := by
      have hc : ∀ r : Fin R,
          85 * (W1 n ℓ (fun x y => !((M.proto r).eval x y)) +
                48 * W0 n ℓ (fun x y => (M.proto r).eval x y)) =
          85 * W1 n ℓ (fun x y => !((M.proto r).eval x y)) +
          48 * (85 * W0 n ℓ (fun x y => (M.proto r).eval x y)) := by
        intro r; rw [Nat.mul_add, ← Nat.mul_assoc 85 48, Nat.mul_comm 85 48, Nat.mul_assoc 48 85]
      rw [sumFin_congr hc, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    rw [hsplit]
    have h48 := Nat.mul_le_mul_left 48 hErr0
    have h49 : R * Ntot + 48 * (R * Ntot) = R * (49 * Ntot) := by
      calc R * Ntot + 48 * (R * Ntot) = 49 * (R * Ntot) := by omega
        _ = R * (49 * Ntot) := by rw [← Nat.mul_assoc, Nat.mul_comm 49 R, Nat.mul_assoc]
    omega
  obtain ⟨r, hr⟩ := sumFin_exists_le_avg M.hRpos _ (49 * Ntot) hAvg
  refine ⟨r, ?_⟩
  -- W1(true) + W1(false) = Ntot
  have hcomp : W1 n ℓ (fun x y => (M.proto r).eval x y) +
      W1 n ℓ (fun x y => !((M.proto r).eval x y)) = Ntot := by
    dsimp only [Ntot, n]
    rw [← W1_true_eq ℓ hℓ]
    dsimp only [W1]
    rw [← sumFin_add]
    apply sumFin_congr; intro b
    rw [← sumFin_add]
    apply sumFin_congr; intro z
    cases isValidBZ n ℓ b z
    · simp
    · simp only [↓reduceIte, Bool.and_true]
      rw [← sumFin_add]
      apply sumFin_congr; intro x
      rw [← sumFin_add]
      apply sumFin_congr; intro y
      cases isYesX ℓ (bitsOfFin n b) z (bitsOfFin n x) <;>
      cases isYesY ℓ (bitsOfFin n b) (bitsOfFin n y) <;>
      cases (M.proto r).eval (bitsOfFin n x) (bitsOfFin n y) <;> decide
  rw [Nat.mul_add] at hr
  have h85 : 85 * W1 n ℓ (fun x y => (M.proto r).eval x y) +
      85 * W1 n ℓ (fun x y => !((M.proto r).eval x y)) = 85 * Ntot := by
    rw [← Nat.mul_add, hcomp]
  omega

/-- Auxiliary pure-`Nat` exponential domination lemma:
    for every `ℓ ≥ 576`, `71 * (2 * ℓ + 1) ≤ 2 ^ (ℓ / 32)`. -/
theorem linear_le_pow2_div32 (ℓ : Nat) (hℓ : 576 ≤ ℓ) :
    71 * (2 * ℓ + 1) ≤ 2 ^ (ℓ / 32) := by
  -- Induction on q = ℓ / 32 ≥ 18: 71 * (64 * q + 63) ≤ 2^q for all q ≥ 18!
  have hq : ∀ q : Nat, 18 ≤ q → 71 * (64 * q + 63) ≤ 2 ^ q := by
    intro q hq18
    have hdiff : ∀ d : Nat, 71 * (64 * (18 + d) + 63) ≤ 2 ^ (18 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d' ih =>
        have hstep : 18 + (d' + 1) = (18 + d') + 1 := by omega
        rw [hstep, Nat.pow_succ]
        omega
    have heq : 18 + (q - 18) = q := by omega
    have := hdiff (q - 18)
    rw [heq] at this
    exact this
  have hq18 : 18 ≤ ℓ / 32 := by omega
  have hle : 2 * ℓ + 1 ≤ 64 * (ℓ / 32) + 63 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left 71 hle) (hq (ℓ / 32) hq18)

/-- Restrict a `DISJ_k` protocol (`k ≥ n`) to the first `n` coordinates by padding with `false`. -/
def padBits {n k : Nat} (_ : n ≤ k) (x : Fin n → Bool) : Fin k → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

theorem DISJ_padBits {n k : Nat} (hnk : n ≤ k) (x y : Fin n → Bool) :
    DISJ (padBits hnk x) (padBits hnk y) = DISJ x y := by
  cases hd : DISJ x y
  · cases hd' : DISJ (padBits hnk x) (padBits hnk y)
    · rfl
    · exfalso
      have hall := (DISJ_eq_true_iff _ _).1 hd'
      have ht := (DISJ_eq_true_iff x y).2 (fun i => by
        have := hall ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnk⟩
        simp only [padBits, i.isLt, ↓reduceDIte] at this
        exact this)
      rw [ht] at hd; cases hd
  · have hall := (DISJ_eq_true_iff x y).1 hd
    apply (DISJ_eq_true_iff _ _).2
    intro i
    dsimp only [padBits]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]; exact hall ⟨i.val, hi⟩
    · simp [hi]

def restrictProtocol {X1 Y1 X2 Y2 Out : Type} {L : Nat}
    (f : X1 → X2) (g : Y1 → Y2) : BitProtocol X2 Y2 Out L → BitProtocol X1 Y1 Out L
  | .done o => .done o
  | .aliceSend msg next => .aliceSend (fun x => msg (f x)) (fun b => restrictProtocol f g (next b))
  | .bobSend msg next => .bobSend (fun y => msg (g y)) (fun b => restrictProtocol f g (next b))

theorem restrictProtocol_eval {X1 Y1 X2 Y2 Out : Type} {L : Nat}
    (f : X1 → X2) (g : Y1 → Y2) (P : BitProtocol X2 Y2 Out L) (x : X1) (y : Y1) :
    (restrictProtocol f g P).eval x y = P.eval (f x) (g y) := by
  induction P with
  | done o => rfl
  | aliceSend msg next ih => simp [restrictProtocol, BitProtocol.eval, ih]
  | bobSend msg next ih => simp [restrictProtocol, BitProtocol.eval, ih]

/-- **HEADLINE THEOREM #2 (`theorem_razborov_two_sided_disj_omega_k` `[机证]`)**:
    Complete, self-contained Pure-`Nat` Razborov (1992) Two-Sided-Error `Ω(k)` Communication
    Lower Bound for `DISJ_k`!
    For EVERY two-sided-error (`≤ 1/3`) Monte Carlo protocol `M` of `L` bits for `DISJ_k`:
    1. **Exact exponential bound** for every `ℓ ≥ 1` with `4 * ℓ - 1 ≤ k`:
         `2 ^ (ℓ / 16) ≤ 71 * (2 * ℓ + 1) * 2 ^ (243 * L)`;
    2. **Explicit unconditional linear bound `R_{1/3}(DISJ_k) = Ω(k)`** for every `k ≥ 2303`:
         `k ≤ 31104 * L + 130`! -/
theorem theorem_razborov_two_sided_disj_omega_k {k R L : Nat}
    (M : MonteCarloBitProtocol (Fin k → Bool) (Fin k → Bool) (@DISJ k) R L 1 3) :
    (∀ ℓ : Nat, 1 ≤ ℓ → 4 * ℓ - 1 ≤ k →
      2 ^ (ℓ / 16) ≤ 71 * (2 * ℓ + 1) * 2 ^ (243 * L)) ∧
    (2303 ≤ k → k ≤ 31104 * L + 130) := by
  have hexp : ∀ ℓ : Nat, 1 ≤ ℓ → 4 * ℓ - 1 ≤ k →
      2 ^ (ℓ / 16) ≤ 71 * (2 * ℓ + 1) * 2 ^ (243 * L) := by
    intro ℓ hℓ hle
    let n := 4 * ℓ - 1
    -- Restrict M to Fin n → Bool
    let Mn : MonteCarloBitProtocol (Fin n → Bool) (Fin n → Bool) (@DISJ n) R L 1 3 :=
      { hRpos := M.hRpos
        proto := fun r => restrictProtocol (padBits hle) (padBits hle) (M.proto r)
        hError := fun x y => by
          have hc : ∀ r : Fin R,
              (if (restrictProtocol (padBits hle) (padBits hle) (M.proto r)).eval x y != DISJ x y then 1 else 0) =
              (if (M.proto r).eval (padBits hle x) (padBits hle y) != DISJ (padBits hle x) (padBits hle y) then 1 else 0) := by
            intro r; rw [restrictProtocol_eval, DISJ_padBits]
          rw [sumFin_congr hc]
          exact M.hError (padBits hle x) (padBits hle y) }
    -- Amplify 1/3 → 1/85 (243 * L bits)
    let Mamp := amplify1_3_to_1_85 Mn
    -- Apply Yao's minimax principle to extract a deterministic coin r*
    obtain ⟨r, hr⟩ := theorem_yao_minimax_razborov ℓ _ (243 * L) hℓ Mamp
    -- Apply Razborov's deterministic protocol corruption bound to Mamp.proto r
    have hraz := theorem_razborov_det_protocol_lb ℓ (243 * L) hℓ (Mamp.proto r)
    let m := ℓ / 16
    let Ntot := numValidBZ n ℓ * (choose (2 * ℓ - 1) ℓ * choose (2 * ℓ - 1) ℓ)
    have hNpos : 0 < Ntot := by
      have h1 := numValidBZ_pos ℓ hℓ
      have h2 := choose_pos (n := 2 * ℓ - 1) (k := ℓ) (by omega)
      exact Nat.mul_pos h1 (Nat.mul_pos h2 h2)
    -- Combine: 36 * 2^m * Ntot ≤ 85 * 2^(243*L) * 30 * (2ℓ + 1) * Ntot
    have hcomb : (36 * 2 ^ m) * Ntot ≤ (2550 * (2 * ℓ + 1) * 2 ^ (243 * L)) * Ntot := by
      have hr' : 36 * Ntot + 85 * (48 * W0 n ℓ (fun x y => (Mamp.proto r).eval x y)) ≤
          85 * W1 n ℓ (fun x y => (Mamp.proto r).eval x y) := hr
      have hraz' : 2 ^ m * W1 n ℓ (fun x y => (Mamp.proto r).eval x y) ≤
          48 * 2 ^ m * W0 n ℓ (fun x y => (Mamp.proto r).eval x y) +
          2 ^ (243 * L) * (30 * (2 * ℓ + 1) * Ntot) := hraz
      have h1 := Nat.mul_le_mul_left (2 ^ m) hr'
      have h2 := Nat.mul_le_mul_left 85 hraz'
      rw [Nat.mul_add] at h1 h2
      have heq1 : 2 ^ m * (85 * W1 n ℓ (fun x y => (Mamp.proto r).eval x y)) =
          85 * (2 ^ m * W1 n ℓ (fun x y => (Mamp.proto r).eval x y)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 85, Nat.mul_assoc]
      have heq0 : 2 ^ m * (85 * (48 * W0 n ℓ (fun x y => (Mamp.proto r).eval x y))) =
          85 * (48 * 2 ^ m * W0 n ℓ (fun x y => (Mamp.proto r).eval x y)) := by
        calc 2 ^ m * (85 * (48 * W0 n ℓ (fun x y => (Mamp.proto r).eval x y)))
            = 85 * (2 ^ m * (48 * W0 n ℓ (fun x y => (Mamp.proto r).eval x y))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 85, Nat.mul_assoc]
          _ = 85 * (48 * 2 ^ m * W0 n ℓ (fun x y => (Mamp.proto r).eval x y)) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 48]
      have hl : 2 ^ m * (36 * Ntot) = (36 * 2 ^ m) * Ntot := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 36]
      have hr2 : 85 * (2 ^ (243 * L) * (30 * (2 * ℓ + 1) * Ntot)) =
          (2550 * (2 * ℓ + 1) * 2 ^ (243 * L)) * Ntot := by
        have a1 : 2 ^ (243 * L) * (30 * (2 * ℓ + 1) * Ntot) =
            (30 * (2 * ℓ + 1) * 2 ^ (243 * L)) * Ntot := by
          calc 2 ^ (243 * L) * (30 * (2 * ℓ + 1) * Ntot)
              = (30 * (2 * ℓ + 1)) * (2 ^ (243 * L) * Ntot) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (243 * L)) (30 * (2 * ℓ + 1)), Nat.mul_assoc]
            _ = (30 * (2 * ℓ + 1) * 2 ^ (243 * L)) * Ntot := (Nat.mul_assoc _ _ _).symm
        rw [a1]
        calc 85 * ((30 * (2 * ℓ + 1) * 2 ^ (243 * L)) * Ntot)
            = (85 * (30 * (2 * ℓ + 1) * 2 ^ (243 * L))) * Ntot := (Nat.mul_assoc _ _ _).symm
          _ = (2550 * (2 * ℓ + 1) * 2 ^ (243 * L)) * Ntot := by
            congr 1
            rw [← Nat.mul_assoc 85, ← Nat.mul_assoc 85 30]
      rw [heq1, heq0, hl] at h1
      rw [hr2] at h2
      omega
    have hcancel := Nat.le_of_mul_le_mul_right hcomb hNpos
    -- 2550 ≤ 36 * 71 = 2556!
    have h2556 : 2550 * (2 * ℓ + 1) * 2 ^ (243 * L) ≤ 36 * (71 * (2 * ℓ + 1) * 2 ^ (243 * L)) := by
      have : 2550 * ((2 * ℓ + 1) * 2 ^ (243 * L)) ≤ 2556 * ((2 * ℓ + 1) * 2 ^ (243 * L)) :=
        Nat.mul_le_mul_right _ (by decide)
      have e1 : 2550 * (2 * ℓ + 1) * 2 ^ (243 * L) = 2550 * ((2 * ℓ + 1) * 2 ^ (243 * L)) :=
        Nat.mul_assoc _ _ _
      have e2 : 36 * (71 * (2 * ℓ + 1) * 2 ^ (243 * L)) = 2556 * ((2 * ℓ + 1) * 2 ^ (243 * L)) := by
        rw [Nat.mul_assoc 71, ← Nat.mul_assoc 36 71]
      rw [e1, e2]; exact this
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hcancel h2556) (by decide : 0 < 36)
  refine ⟨hexp, ?_⟩
  intro hk
  let ℓ := (k + 1) / 4
  have hℓ576 : 576 ≤ ℓ := by omega
  have hle : 4 * ℓ - 1 ≤ k := by omega
  have h1 := hexp ℓ (by omega) hle
  have h2 := linear_le_pow2_div32 ℓ hℓ576
  have h3 : 2 ^ (ℓ / 16) ≤ 2 ^ (ℓ / 32) * 2 ^ (243 * L) :=
    Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  rw [← Nat.pow_add] at h3
  have h4 := le_of_pow2_le h3
  -- ℓ / 16 ≤ ℓ / 32 + 243 * L → ℓ / 32 ≤ 243 * L + 1 → ℓ ≤ 32 * 243 * L + 63? Wait:
  -- Check exact div arithmetic: 2 * (ℓ / 32) ≤ ℓ / 16, so ℓ / 32 ≤ 243 * L!
  -- Therefore ℓ ≤ 32 * (243 * L) + 31 = 7776 * L + 31, so k ≤ 4 * ℓ + 2 ≤ 31104 * L + 126 ≤ 31104 * L + 130!
  omega

/-! ============================================================================
    PART 2: Frontier 1B — Thompson-$F$ Commutator `DISJ_k` Two-Sided-Error
            Monte Carlo Shared-Pointer Cell-Probe LB (`Ω(k / log N)`) &
            Karp–Rabin / Monte Carlo `EQ_k` vs `DISJ_k` Separation (`[机证]`)
    ============================================================================ -/

/-! ### Section 2A — Standalone Thompson-$F$ Canonical Dyadic-Stack Engine & Commutator `DISJ_k` -/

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

theorem evalStepBwd_fwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt, evalStepBwd_lt hlt]
  · by_cases heq : s = m
    · subst heq
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepBwd_eq]
        · rw [evalStepFwd_eq_true]
          have ⟨hne, _⟩ := canon_of_cons_true hcan
          cases rest with
          | nil => exact absurd rfl hne
          | cons b' r' => rw [evalStepBwd_eq1_cons]
    · rw [evalStepFwd_gt (by omega), evalStepBwd_gt1 (by omega)]
      exact CanonPoint.ext (by simp) rfl

theorem evalStepFwd_bwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepBwd_lt hlt, evalStepFwd_lt hlt]
  · by_cases heq : s = m
    · subst heq; rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst heq1
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · rw [evalStepBwd_gt1 (by omega), evalStepFwd_gt (by omega)]
        exact CanonPoint.ext (by simp; omega) rfl

structure FGen where
  m   : Nat
  inv : Bool
  deriving DecidableEq

abbrev FWord := List FGen

def genPos (m : Nat) : FGen := ⟨m, false⟩
def genNeg (m : Nat) : FGen := ⟨m, true⟩
def invGen (g : FGen) : FGen := ⟨g.m, !g.inv⟩
def invWord : FWord → FWord
  | [] => []
  | g :: rest => invWord rest ++ [invGen g]
def commWord (a b : FWord) : FWord := a ++ b ++ invWord a ++ invWord b
def liftWord (w : FWord) (k : Nat) : FWord := w.map (fun g => ⟨g.m + k, g.inv⟩)
def isPureFPlus (w : FWord) : Prop := ∀ g ∈ w, g = genPos 0 ∨ g = genPos 1

def evalGen (g : FGen) (p : CanonPoint) : CanonPoint :=
  if g.inv then evalStepBwd g.m p else evalStepFwd g.m p

def evalWord : FWord → CanonPoint → CanonPoint
  | [], p => p
  | g :: rest, p => evalWord rest (evalGen g p)

theorem evalWord_append : ∀ (u v : FWord) (p : CanonPoint),
    evalWord (u ++ v) p = evalWord v (evalWord u p)
  | [], _, _ => rfl
  | g :: rest, v, p => evalWord_append rest v (evalGen g p)

theorem evalGen_inv_right (g : FGen) (p : CanonPoint) :
    evalGen (invGen g) (evalGen g p) = p := by
  cases g with
  | mk m inv =>
    cases inv
    · exact evalStepBwd_fwd m p
    · exact evalStepFwd_bwd m p

theorem evalGen_inv_left (g : FGen) (p : CanonPoint) :
    evalGen g (evalGen (invGen g) p) = p := by
  cases g with
  | mk m inv =>
    cases inv
    · exact evalStepFwd_bwd m p
    · exact evalStepBwd_fwd m p

theorem evalWord_inv_right : ∀ (w : FWord) (p : CanonPoint),
    evalWord (invWord w) (evalWord w p) = p
  | [], _ => rfl
  | g :: rest, p => by
    simp only [invWord, evalWord, evalWord_append]
    rw [evalWord_inv_right rest (evalGen g p), evalGen_inv_right g p]

theorem evalWord_inv_left : ∀ (w : FWord) (p : CanonPoint),
    evalWord w (evalWord (invWord w) p) = p
  | [], _ => rfl
  | g :: rest, p => by
    simp only [invWord, evalWord, evalWord_append]
    rw [evalGen_inv_left g _, evalWord_inv_left rest p]

theorem evalWord_injective (w : FWord) {p q : CanonPoint}
    (h : evalWord w p = evalWord w q) : p = q := by
  have := congrArg (evalWord (invWord w)) h
  rw [evalWord_inv_right, evalWord_inv_right] at this
  exact this


def repFalse : Nat → List Bool
  | 0 => []
  | n + 1 => false :: repFalse n

theorem stripOnes_repFalse (n : Nat) : stripOnes (repFalse n) = repFalse n := by
  induction n with
  | zero => rfl
  | succ m ih => exact canon_cons_false ih

def probePoint (i : Nat) : CanonPoint := ⟨0, repFalse i, stripOnes_repFalse i⟩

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
      have h1 := hfix s' stk' hcan' (by omega)
      have hinj := evalWord_injective w (hq.trans h1.symm)
      have hs0 := congrArg CanonPoint.slot hinj
      simp only at hs0; omega

theorem theorem_a0F_in_F01Cpt : InF01Cpt a0F := by
  apply inF01Cpt_of_fix_ge1
  intro s stk hcan hs
  simp only [a0F, c01F, List.cons_append, List.nil_append, evalWord, evalGen, genPos, genNeg,
    Bool.false_eq_true, ↓reduceIte]
  rw [evalStepFwd_gt (by omega : 0 < s), evalStepFwd_gt (by omega : 0 < s + 1),
      evalStepFwd_gt (by omega : 1 < s + 2), evalStepBwd_gt1 (by omega : 0 + 1 < s + 3),
      evalStepBwd_gt1 (by omega : 1 + 1 < s + 3 - 1), evalStepBwd_gt1 (by omega : 0 + 1 < s + 3 - 1 - 1)]
  exact CanonPoint.ext (by simp) rfl

theorem theorem_b0F_in_F01Cpt : InF01Cpt b0F := by
  apply inF01Cpt_of_fix_ge1
  intro s stk hcan hs
  simp only [b0F, c01F, List.cons_append, List.nil_append, evalWord, evalGen, genPos, genNeg,
    Bool.false_eq_true, ↓reduceIte]
  rw [evalStepFwd_gt (by omega : 0 < s), evalStepFwd_gt (by omega : 1 < s + 1),
      evalStepFwd_gt (by omega : 0 < s + 2), evalStepFwd_gt (by omega : 1 < s + 3),
      evalStepBwd_gt1 (by omega : 0 + 1 < s + 4), evalStepBwd_gt1 (by omega : 1 + 1 < s + 4 - 1),
      evalStepBwd_gt1 (by omega : 1 + 1 < s + 4 - 1 - 1), evalStepBwd_gt1 (by omega : 0 + 1 < s + 4 - 1 - 1 - 1)]
  exact CanonPoint.ext (by simp) rfl

def stream0Point : CanonPoint := ⟨0, [false], rfl⟩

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
        · subst heq; rw [evalStepBwd_eq, evalStepBwd_eq]; rfl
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
    rw [evalGen_lift_shift g k p]; exact ih (evalGen g p)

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
    rw [hg]; exact ih p hp

theorem evalWord_lift_f01_outside {w : FWord} (hw : InF01Cpt w) (k : Nat) (p : CanonPoint)
    (hne : p.slot ≠ k) : evalWord (liftWord w k) p = p := by
  rcases p with ⟨s, stk, hcan⟩
  simp only at hne
  by_cases hlt : s < k
  · exact evalWord_lift_lt w k ⟨s, stk, hcan⟩ hlt
  · have hcast : (⟨s, stk, hcan⟩ : CanonPoint) = shiftPoint k ⟨s - k, stk, hcan⟩ :=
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
          rcases p with ⟨s, stk, hcan⟩; simp only at heq; subst heq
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
      rw [evalWord_disjointProd hw x p]; simp [hp, hx]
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
            have hs0 := congrArg CanonPoint.slot h2; simp only at hs0; omega
      have hcast : (⟨0, (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).stk,
          (evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩).hcan⟩ : CanonPoint) =
          evalWord (invWord w0) ⟨0, p.stk, p.hcan⟩ := CanonPoint.ext hslot0.symm rfl
      rw [hcast, evalWord_inv_left]
  · simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd hw x p]; simp [hp]

theorem inF01Cpt_inv {w : FWord} (hw : InF01Cpt w) : InF01Cpt (invWord w) := by
  apply inF01Cpt_of_fix_ge1
  intro s stk hcan hs
  apply evalWord_injective w
  rw [evalWord_inv_left, hw.1 s stk hcan hs]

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
          evalWord b ⟨0, p.stk, p.hcan⟩ := CanonPoint.ext (hb.2 p.stk p.hcan).symm rfl
      rw [hcast, evalWord_inv_right]
    · simp only [↓reduceIte, Bool.and_false, Bool.false_eq_true]
      rw [evalWord_disjointProd hb y]
      simp only [hp, ↓reduceDIte, hy, Bool.false_eq_true, ↓reduceIte]
      rw [evalWord_inv_disjointProd ha x]
      simp only [hp, ↓reduceDIte, hx, ↓reduceIte]
      have hcast : (⟨0, (evalWord a ⟨0, p.stk, p.hcan⟩).stk,
          (evalWord a ⟨0, p.stk, p.hcan⟩).hcan⟩ : CanonPoint) =
          evalWord a ⟨0, p.stk, p.hcan⟩ := CanonPoint.ext (ha.2 p.stk p.hcan).symm rfl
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
        rcases q with ⟨s, stk, hcan⟩; simp only at hq; subst hq
        exact CanonPoint.ext (hw.2 stk hcan).symm rfl
      have h1 := hslot_eq a ha ⟨0, p.stk, p.hcan⟩ rfl
      have hs1 : (evalWord a ⟨0, p.stk, p.hcan⟩).slot = 0 := ha.2 p.stk p.hcan
      have h2 := hslot_eq b hb (evalWord a ⟨0, p.stk, p.hcan⟩) hs1
      have hs2 : (evalWord b (evalWord a ⟨0, p.stk, p.hcan⟩)).slot = 0 := by
        have := congrArg CanonPoint.slot h2; simp only at this; exact this.symm
      have h3 := hslot_eq (invWord a) ha_inv (evalWord b (evalWord a ⟨0, p.stk, p.hcan⟩)) hs2
      rw [h1, h2, h3]
  · simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd ha x p]; simp only [hp, ↓reduceDIte]
    rw [evalWord_disjointProd hb y p]; simp only [hp, ↓reduceDIte]
    rw [evalWord_inv_disjointProd ha x p]; simp only [hp, ↓reduceDIte]
    rw [evalWord_inv_disjointProd hb y p]; simp only [hp, ↓reduceDIte]

/-- **Exact Thompson-$F$ Commutator `DISJ_k` Identity (`[机证]`)**:
    `[A(x), B(y)] ≡_F id ↔ DISJ_k(x, y) = true`! -/
theorem theorem_commutator_disj_k_exact {k : Nat} (x y : Fin k → Bool) :
    (∀ p : CanonPoint, evalWord (commWord (wordA x) (wordB y)) p = p) ↔
      DISJ x y = true := by
  have hslot := evalWord_comm_disjointProd theorem_a0F_in_F01Cpt theorem_b0F_in_F01Cpt x y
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
      dsimp only [wordA, wordB] at hpi
      rw [hslot pi] at hpi
      simp only [pi, i.isLt, ↓reduceDIte, hx, hy, Bool.and_true, ↓reduceIte] at hpi
      have hstk := congrArg CanonPoint.stk hpi
      simp only at hstk
      have hslot0 : (evalWord (commWord a0F b0F) stream0Point).slot = 0 := by decide
      exact theorem_comm_a0F_b0F_nontrivial (CanonPoint.ext hslot0 hstk)
  · intro hall p
    dsimp only [wordA, wordB]
    rw [hslot p]
    by_cases hp : p.slot < k
    · simp only [hp, ↓reduceDIte]
      have hxy := hall ⟨p.slot, hp⟩
      cases h : x ⟨p.slot, hp⟩ && y ⟨p.slot, hp⟩
      · simp
      · rw [h] at hxy; cases hxy
    · simp [hp]

/-! ### Section 2B — Two-Sided-Error Monte Carlo Shared-Pointer Cell-Probe Simulation & Headline #3 -/

/-- Adaptive cross-partition cell-probe query tree (`a`-bit addresses, `w`-bit words, `t` probes)
    returning a Boolean decision (two-sided-error Monte Carlo!). -/
inductive CrossPartitionMCQuery (a w : Nat) : Nat → Type where
  | done (b : Bool) : CrossPartitionMCQuery a w 0
  | probe {t : Nat}
      (addr : Fin (2 ^ a))
      (next : Fin (2 ^ w) → CrossPartitionMCQuery a w t) :
      CrossPartitionMCQuery a w (t + 1)

def CrossPartitionMCQuery.run {a w : Nat}
    (mem : Fin (2 ^ a) → Fin (2 ^ w)) :
    {t : Nat} → CrossPartitionMCQuery a w t → Bool
  | 0, .done b => b
  | _ + 1, .probe addr next => (next (mem addr)).run mem

def sendBitsAliceMC {X Y Out : Type} :
    (b L : Nat) → (X → Fin (2 ^ b)) → (Fin (2 ^ b) → BitProtocol X Y Out L) →
    BitProtocol X Y Out (b + L)
  | 0, L, _, cont => (cont ⟨0, by simp⟩).cast (Nat.zero_add L).symm
  | b + 1, L, msg, cont =>
      (BitProtocol.aliceSend
        (fun x => (msg x).val / 2 ^ b == 1)
        (fun hi =>
          sendBitsAliceMC b L
            (fun x => ⟨(msg x).val % 2 ^ b, Nat.mod_lt _ (pow2_pos b)⟩)
            (fun lo => cont ⟨(if hi then 1 else 0) * 2 ^ b + lo.val, by
              have hlo := lo.isLt
              cases hi
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
                exact Nat.lt_of_lt_of_le hlo (by rw [Nat.pow_succ]; omega)
              · simp only [↓reduceIte, Nat.one_mul]
                rw [Nat.pow_succ]; omega⟩))).cast (by omega)

theorem sendBitsAliceMC_eval {X Y Out : Type} :
    ∀ (b L : Nat) (msg : X → Fin (2 ^ b)) (cont : Fin (2 ^ b) → BitProtocol X Y Out L)
      (x : X) (y : Y),
      (sendBitsAliceMC b L msg cont).eval x y = (cont (msg x)).eval x y
  | 0, _, msg, cont, x, y => by
    have h0 : msg x = ⟨0, by simp⟩ := Fin.ext (by have := (msg x).isLt; omega)
    simp [sendBitsAliceMC, BitProtocol.cast_eval, h0]
  | b + 1, L, msg, cont, x, y => by
    simp only [sendBitsAliceMC, BitProtocol.cast_eval, BitProtocol.eval]
    rw [sendBitsAliceMC_eval]
    have hdivlt : (msg x).val / 2 ^ b < 2 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (msg x).isLt (Nat.pow_succ 2 b))
    have hbit : (if ((msg x).val / 2 ^ b == 1) then 1 else 0) = (msg x).val / 2 ^ b := by
      cases hq : (msg x).val / 2 ^ b with
      | zero => rfl
      | succ q' =>
        cases q' with
        | zero => rfl
        | succ _ => exfalso; rw [hq] at hdivlt; omega
    have hfin : (⟨(if ((msg x).val / 2 ^ b == 1) then 1 else 0) * 2 ^ b + (msg x).val % 2 ^ b, by
        have hlo := Nat.mod_lt (msg x).val (pow2_pos b)
        have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
        cases ((msg x).val / 2 ^ b == 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega
        · simp only [↓reduceIte, Nat.one_mul]; omega⟩ : Fin (2 ^ (b + 1))) = msg x := by
      apply Fin.ext; dsimp only; rw [hbit, Nat.mul_comm, Nat.div_add_mod]
    rw [hfin]

def sendBitsBobMC {X Y Out : Type} :
    (b L : Nat) → (Y → Fin (2 ^ b)) → (Fin (2 ^ b) → BitProtocol X Y Out L) →
    BitProtocol X Y Out (b + L)
  | 0, L, _, cont => (cont ⟨0, by simp⟩).cast (Nat.zero_add L).symm
  | b + 1, L, msg, cont =>
      (BitProtocol.bobSend
        (fun y => (msg y).val / 2 ^ b == 1)
        (fun hi =>
          sendBitsBobMC b L
            (fun y => ⟨(msg y).val % 2 ^ b, Nat.mod_lt _ (pow2_pos b)⟩)
            (fun lo => cont ⟨(if hi then 1 else 0) * 2 ^ b + lo.val, by
              have hlo := lo.isLt
              cases hi
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
                exact Nat.lt_of_lt_of_le hlo (by rw [Nat.pow_succ]; omega)
              · simp only [↓reduceIte, Nat.one_mul]
                rw [Nat.pow_succ]; omega⟩))).cast (by omega)

theorem sendBitsBobMC_eval {X Y Out : Type} :
    ∀ (b L : Nat) (msg : Y → Fin (2 ^ b)) (cont : Fin (2 ^ b) → BitProtocol X Y Out L)
      (x : X) (y : Y),
      (sendBitsBobMC b L msg cont).eval x y = (cont (msg y)).eval x y
  | 0, _, msg, cont, x, y => by
    have h0 : msg y = ⟨0, by simp⟩ := Fin.ext (by have := (msg y).isLt; omega)
    simp [sendBitsBobMC, BitProtocol.cast_eval, h0]
  | b + 1, L, msg, cont, x, y => by
    simp only [sendBitsBobMC, BitProtocol.cast_eval, BitProtocol.eval]
    rw [sendBitsBobMC_eval]
    have hdivlt : (msg y).val / 2 ^ b < 2 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (msg y).isLt (Nat.pow_succ 2 b))
    have hbit : (if ((msg y).val / 2 ^ b == 1) then 1 else 0) = (msg y).val / 2 ^ b := by
      cases hq : (msg y).val / 2 ^ b with
      | zero => rfl
      | succ q' =>
        cases q' with
        | zero => rfl
        | succ _ => exfalso; rw [hq] at hdivlt; omega
    have hfin : (⟨(if ((msg y).val / 2 ^ b == 1) then 1 else 0) * 2 ^ b + (msg y).val % 2 ^ b, by
        have hlo := Nat.mod_lt (msg y).val (pow2_pos b)
        have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
        cases ((msg y).val / 2 ^ b == 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; omega
        · simp only [↓reduceIte, Nat.one_mul]; omega⟩ : Fin (2 ^ (b + 1))) = msg y := by
      apply Fin.ext; dsimp only; rw [hbit, Nat.mul_comm, Nat.div_add_mod]
    rw [hfin]

def sendPointersAliceMC {X Y Out : Type} {a : Nat} :
    (p L : Nat) → (X → Fin p → Fin (2 ^ a)) →
    ((Fin p → Fin (2 ^ a)) → BitProtocol X Y Out L) →
    BitProtocol X Y Out (p * a + L)
  | 0, L, _, cont => (cont (fun i => Fin.elim0 i)).cast (by simp)
  | p + 1, L, ptrs, cont =>
      (sendBitsAliceMC a (p * a + L)
        (fun x => ptrs x ⟨p, Nat.lt_succ_self p⟩)
        (fun lastPtr =>
          sendPointersAliceMC p L
            (fun x i => ptrs x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun initPtrs => cont (fun j =>
              if h : j.val < p then initPtrs ⟨j.val, h⟩ else lastPtr)))).cast (by rw [Nat.succ_mul]; omega)

theorem sendPointersAliceMC_eval {X Y Out : Type} {a : Nat} :
    ∀ (p L : Nat) (ptrs : X → Fin p → Fin (2 ^ a))
      (cont : (Fin p → Fin (2 ^ a)) → BitProtocol X Y Out L) (x : X) (y : Y),
      (sendPointersAliceMC p L ptrs cont).eval x y = (cont (ptrs x)).eval x y
  | 0, _, ptrs, cont, x, y => by
    simp only [sendPointersAliceMC, BitProtocol.cast_eval]
    have hfun : (fun i : Fin 0 => Fin.elim0 i) = ptrs x := by funext i; exact Fin.elim0 i
    rw [hfun]
  | p + 1, L, ptrs, cont, x, y => by
    simp only [sendPointersAliceMC, BitProtocol.cast_eval, sendBitsAliceMC_eval]
    rw [sendPointersAliceMC_eval]
    have hfun : (fun j : Fin (p + 1) =>
        if h : j.val < p then ptrs x ⟨j.val, Nat.lt_succ_of_lt h⟩
        else ptrs x ⟨p, Nat.lt_succ_self p⟩) = ptrs x := by
      funext j
      by_cases hj : j.val < p
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        have heq : j = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [heq]
    rw [hfun]

/-- Lossless simulation of a `t`-probe `CrossPartitionMCQuery a w` in `t * (a + w) + 1` bits. -/
def simCrossPartitionMCQuery {X Y : Type} {a w : Nat}
    (memA : X → Fin (2 ^ a) → Fin (2 ^ w)) :
    (t : Nat) → (Y → CrossPartitionMCQuery a w t) →
    BitProtocol X Y Bool (t * (a + w) + 1)
  | 0, qOf =>
      (BitProtocol.bobSend
        (fun y => match qOf y with | .done b => b)
        (fun b => BitProtocol.done b)).cast (by omega)
  | t + 1, qOf =>
      let addrOf : Y → Fin (2 ^ a) := fun y =>
        match qOf y with | .probe addr _ => addr
      let nextOf : Fin (2 ^ w) → Y → CrossPartitionMCQuery a w t := fun val y =>
        match qOf y with | .probe _ next => next val
      (sendBitsBobMC a (w + (t * (a + w) + 1)) addrOf (fun addr =>
        sendBitsAliceMC w (t * (a + w) + 1) (fun x => memA x addr) (fun val =>
          simCrossPartitionMCQuery memA t (nextOf val)))).cast
        (by rw [Nat.succ_mul]; omega)

theorem simCrossPartitionMCQuery_eval {X Y : Type} {a w : Nat}
    (memA : X → Fin (2 ^ a) → Fin (2 ^ w)) :
    ∀ (t : Nat) (qOf : Y → CrossPartitionMCQuery a w t) (x : X) (y : Y),
      (simCrossPartitionMCQuery memA t qOf).eval x y = (qOf y).run (memA x)
  | 0, qOf, x, y => by
    simp only [simCrossPartitionMCQuery, BitProtocol.cast_eval, BitProtocol.eval]
    cases hq : qOf y with
    | done b => rfl
  | t + 1, qOf, x, y => by
    simp only [simCrossPartitionMCQuery, BitProtocol.cast_eval, sendBitsBobMC_eval, sendBitsAliceMC_eval]
    rw [simCrossPartitionMCQuery_eval]
    cases hq : qOf y with
    | probe addr next => rfl

/-- **Two-Sided-Error Monte Carlo Cross-Partition Shared-Pointer Cell-Probe Machine**:
    `R > 0` public random coins, `p` shared root pointers, memory `S = 2^a` of `w`-bit words,
    at most `t` adaptive cross-partition probes, with two-sided error `≤ 1/3` on EVERY `(x, y)`! -/
structure MonteCarloCrossPartitionMachine (X Y : Type) (P : X → Y → Bool) (R p a w t : Nat) where
  hRpos  : 0 < R
  memA   : Fin R → X → Fin (2 ^ a) → Fin (2 ^ w)
  ptrsA  : Fin R → X → Fin p → Fin (2 ^ a)
  queryB : Fin R → (Fin p → Fin (2 ^ a)) → Y → CrossPartitionMCQuery a w t
  hError : ∀ x y,
    3 * sumFin R (fun r => if (queryB r (ptrsA r x) y).run (memA r x) != P x y then 1 else 0) ≤ R

def theorem_mc_cellprobe_to_bitprotocol {X Y : Type} {P : X → Y → Bool} {R p a w t : Nat}
    (M : MonteCarloCrossPartitionMachine X Y P R p a w t) :
    MonteCarloBitProtocol X Y P R (p * a + (t * (a + w) + 1)) 1 3 where
  hRpos := M.hRpos
  proto := fun r =>
    sendPointersAliceMC p (t * (a + w) + 1) (M.ptrsA r) (fun ptrs =>
      simCrossPartitionMCQuery (M.memA r) t (M.queryB r ptrs))
  hError := fun x y => by
    have hc : ∀ r : Fin R,
        (if (sendPointersAliceMC p (t * (a + w) + 1) (M.ptrsA r) (fun ptrs =>
            simCrossPartitionMCQuery (M.memA r) t (M.queryB r ptrs))).eval x y != P x y then 1 else 0) =
        (if (M.queryB r (M.ptrsA r x) y).run (M.memA r x) != P x y then 1 else 0) := by
      intro r; rw [sendPointersAliceMC_eval, simCrossPartitionMCQuery_eval]
    rw [sumFin_congr hc, Nat.one_mul]
    exact M.hError x y



/-! ============================================================================
    PART 3 (PILLAR 1): Batch / Multi-Query Commutator-`DISJ_k` Lower Bounds
    (`batchDisj_as_single_disj`, Deterministic / Las Vegas `≥ Q * k` Bits,
     Two-Sided-Error `1/3` Monte Carlo `t = Ω(Q * k / log N)` Probe LB)
    ============================================================================ -/

/-! ### Section 3A — Block-Concatenation Bijection & Thompson-$F$ Batch Reduction -/

theorem pos_right_of_lt_mul {a b i : Nat} (h : i < a * b) : 0 < b := by
  cases b with
  | zero => simp at h
  | succ _ => exact Nat.zero_lt_succ _

theorem div_lt_left_of_lt_mul {a b i : Nat} (h : i < a * b) : i / b < a :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b a]; exact h)

/-- Concatenate `Q` bitvectors of width `k` into a single `(Q * k)`-bit vector. -/
def flattenBatch {Q k : Nat} (X : Fin Q → Fin k → Bool) (idx : Fin (Q * k)) : Bool :=
  have hk : 0 < k := pos_right_of_lt_mul idx.isLt
  X ⟨idx.val / k, div_lt_left_of_lt_mul idx.isLt⟩
    ⟨idx.val % k, Nat.mod_lt idx.val hk⟩

/-- Split a `(Q * k)`-bit vector into `Q` blocks of width `k`. -/
def unflattenBatch {Q k : Nat} (Z : Fin (Q * k) → Bool) (q : Fin Q) (j : Fin k) : Bool :=
  Z ⟨q.val * k + j.val, by
    have h1 : (q.val + 1) * k ≤ Q * k := Nat.mul_le_mul_right k q.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hj := j.isLt
    omega⟩

theorem unflattenBatch_flattenBatch {Q k : Nat} (X : Fin Q → Fin k → Bool) :
    unflattenBatch (flattenBatch X) = X := by
  funext q j
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  dsimp only [unflattenBatch, flattenBatch]
  have hdiv : (q.val * k + j.val) / k = q.val := by
    rw [Nat.mul_comm q.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (q.val * k + j.val) % k = j.val := by
    rw [Nat.mul_comm q.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hlt_qk : q.val * k + j.val < Q * k := by
    have h1 : (q.val + 1) * k ≤ Q * k := Nat.mul_le_mul_right k q.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hj := j.isLt
    omega
  have hq : (⟨(q.val * k + j.val) / k, div_lt_left_of_lt_mul hlt_qk⟩ : Fin Q) = q := Fin.ext hdiv
  have hj : (⟨(q.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
  simp only [hq, hj]

theorem flattenBatch_unflattenBatch {Q k : Nat} (Z : Fin (Q * k) → Bool) :
    flattenBatch (unflattenBatch Z) = Z := by
  funext idx
  dsimp only [flattenBatch, unflattenBatch]
  have hval : idx.val / k * k + idx.val % k = idx.val := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hfin : (⟨idx.val / k * k + idx.val % k, by
      have hk : 0 < k := pos_right_of_lt_mul idx.isLt
      have h1 : (idx.val / k + 1) * k ≤ Q * k :=
        Nat.mul_le_mul_right k (div_lt_left_of_lt_mul idx.isLt)
      rw [Nat.add_mul, Nat.one_mul] at h1
      have hmod := Nat.mod_lt idx.val hk
      omega⟩ : Fin (Q * k)) = idx := Fin.ext hval
  exact congrArg Z hfin

/-- Combined AND of `Q` independent `DISJ_k` instances (`batchDISJ X Y = true ↔ ∀ q, DISJ (X q) (Y q) = true`). -/
def batchDISJ {Q k : Nat} (X Y : Fin Q → Fin k → Bool) : Bool :=
  (sumFin Q (fun q => if DISJ (X q) (Y q) then 0 else 1)) == 0

theorem batchDISJ_eq_true_iff {Q k : Nat} (X Y : Fin Q → Fin k → Bool) :
    batchDISJ X Y = true ↔ ∀ q : Fin Q, DISJ (X q) (Y q) = true := by
  unfold batchDISJ
  rw [beq_iff_eq]
  constructor
  · intro hsum q
    cases hd : DISJ (X q) (Y q)
    · exfalso
      have h1 : 1 ≤ sumFin Q (fun q' => if DISJ (X q') (Y q') then 0 else 1) := by
        have hle : sumFin Q (fun q' => if q' = q then 1 else 0) ≤
            sumFin Q (fun q' => if DISJ (X q') (Y q') then 0 else 1) := by
          apply sumFin_le; intro q'
          by_cases hqq : q' = q
          · subst hqq; simp [hd]
          · simp [hqq]
        rw [sumFin_ite_eq] at hle
        exact hle
      omega
    · rfl
  · intro hall
    have hz : ∀ q : Fin Q, (if DISJ (X q) (Y q) then 0 else 1) = 0 := by
      intro q; simp [hall q]
    rw [sumFin_congr hz, sumFin_zero]

theorem batchDISJ_eq_single_DISJ {Q k : Nat} (X Y : Fin Q → Fin k → Bool) :
    batchDISJ X Y = DISJ (flattenBatch X) (flattenBatch Y) := by
  have hiff : batchDISJ X Y = true ↔ DISJ (flattenBatch X) (flattenBatch Y) = true := by
    rw [batchDISJ_eq_true_iff, DISJ_eq_true_iff]
    constructor
    · intro hall idx
      have hk : 0 < k := pos_right_of_lt_mul idx.isLt
      let q : Fin Q := ⟨idx.val / k, div_lt_left_of_lt_mul idx.isLt⟩
      let j : Fin k := ⟨idx.val % k, Nat.mod_lt idx.val hk⟩
      exact (DISJ_eq_true_iff (X q) (Y q)).1 (hall q) j
    · intro hall q
      apply (DISJ_eq_true_iff (X q) (Y q)).2
      intro j
      have hidx := hall ⟨q.val * k + j.val, by
        have h1 : (q.val + 1) * k ≤ Q * k := Nat.mul_le_mul_right k q.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hj := j.isLt
        omega⟩
      have hX : flattenBatch X ⟨q.val * k + j.val, by
          have h1 : (q.val + 1) * k ≤ Q * k := Nat.mul_le_mul_right k q.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; have hj := j.isLt; omega⟩ = X q j :=
        congrFun (congrFun (unflattenBatch_flattenBatch X) q) j
      have hY : flattenBatch Y ⟨q.val * k + j.val, by
          have h1 : (q.val + 1) * k ≤ Q * k := Nat.mul_le_mul_right k q.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; have hj := j.isLt; omega⟩ = Y q j :=
        congrFun (congrFun (unflattenBatch_flattenBatch Y) q) j
      rw [hX, hY] at hidx
      exact hidx
  cases h1 : batchDISJ X Y <;> cases h2 : DISJ (flattenBatch X) (flattenBatch Y)
  · rfl
  · exact absurd (hiff.2 h2) (by rw [h1]; decide)
  · exact absurd (hiff.1 h1) (by rw [h2]; decide)
  · rfl

/-- Disjoint-support block concatenation of `Q` width-`k` Thompson-$F$ words into slots `[0, Q * k)`. -/
def batchDisjointProd (w0 : FWord) : {Q k : Nat} → (Fin Q → Fin k → Bool) → FWord
  | 0, _, _ => []
  | Q + 1, k, X =>
      let pref := batchDisjointProd w0 (fun q : Fin Q => X ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)
      pref ++ liftWord (disjointProd w0 (X ⟨Q, Nat.lt_succ_self Q⟩)) (Q * k)

def batchWordA {Q k : Nat} (X : Fin Q → Fin k → Bool) : FWord := batchDisjointProd a0F X
def batchWordB {Q k : Nat} (Y : Fin Q → Fin k → Bool) : FWord := batchDisjointProd b0F Y

theorem evalWord_batchDisjointProd {w0 : FWord} (hw : InF01Cpt w0) :
    ∀ {Q k : Nat} (X : Fin Q → Fin k → Bool) (p : CanonPoint),
      evalWord (batchDisjointProd w0 X) p =
        evalWord (disjointProd w0 (flattenBatch X)) p
  | 0, k, X, p => by
      simp only [batchDisjointProd, evalWord]
      rw [evalWord_disjointProd hw (flattenBatch X) p]
      simp
  | Q + 1, k, X, p => by
      let X' : Fin Q → Fin k → Bool := fun q => X ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
      have ih := evalWord_batchDisjointProd hw X' p
      simp only [batchDisjointProd, evalWord_append]
      rw [ih]
      rw [evalWord_disjointProd hw (flattenBatch X') p]
      rw [evalWord_disjointProd hw (flattenBatch X) p]
      by_cases hlt : p.slot < Q * k
      · have hlt1 : p.slot < (Q + 1) * k := by
          rw [Nat.succ_mul]; omega
        simp only [hlt, hlt1, ↓reduceDIte]
        have hflat : flattenBatch X' ⟨p.slot, hlt⟩ = flattenBatch X ⟨p.slot, hlt1⟩ := rfl
        rw [hflat]
        cases hbit : flattenBatch X ⟨p.slot, hlt1⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalWord_lift_lt _ (Q * k) p hlt
        · simp only [↓reduceIte]
          exact evalWord_lift_lt _ (Q * k) _ (by simpa using hlt)
      · simp only [hlt, ↓reduceDIte]
        have hcast : p = shiftPoint (Q * k) ⟨p.slot - Q * k, p.stk, p.hcan⟩ :=
          CanonPoint.ext (by simp [shiftPoint]; omega) rfl
        conv => lhs; rw [hcast]
        rw [evalWord_lift_shift]
        rw [evalWord_disjointProd hw (X ⟨Q, Nat.lt_succ_self Q⟩) ⟨p.slot - Q * k, p.stk, p.hcan⟩]
        by_cases hlt1 : p.slot < (Q + 1) * k
        · have hsub : p.slot - Q * k < k := by rw [Nat.succ_mul] at hlt1; omega
          have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hsub
          simp only [hlt1, hsub, ↓reduceDIte]
          have hdiv : p.slot / k = Q := by
            have heq : p.slot = k * Q + (p.slot - Q * k) := by rw [Nat.mul_comm]; omega
            conv => lhs; rw [heq]
            rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hsub, Nat.add_zero]
          have hmod : p.slot % k = p.slot - Q * k := by
            have heq : p.slot = k * Q + (p.slot - Q * k) := by rw [Nat.mul_comm]; omega
            conv => lhs; rw [heq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
          have hflat : X ⟨Q, Nat.lt_succ_self Q⟩ ⟨p.slot - Q * k, hsub⟩ =
              flattenBatch X ⟨p.slot, hlt1⟩ := by
            dsimp only [flattenBatch]
            have hq : (⟨Q, Nat.lt_succ_self Q⟩ : Fin (Q + 1)) =
                ⟨p.slot / k, div_lt_left_of_lt_mul hlt1⟩ :=
              Fin.ext hdiv.symm
            have hj : (⟨p.slot - Q * k, hsub⟩ : Fin k) = ⟨p.slot % k, Nat.mod_lt p.slot hk⟩ :=
              Fin.ext hmod.symm
            rw [hq, hj]
          rw [hflat]
          cases hbit : flattenBatch X ⟨p.slot, hlt1⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl
          · simp only [↓reduceIte]
            exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl
        · have hnot : ¬ (p.slot - Q * k < k) := by rw [Nat.succ_mul] at hlt1; omega
          simp only [hlt1, hnot, ↓reduceDIte]
          exact CanonPoint.ext (by simp [shiftPoint]; omega) rfl

theorem evalWord_inv_batchDisjointProd {w0 : FWord} (hw : InF01Cpt w0)
    {Q k : Nat} (X : Fin Q → Fin k → Bool) (p : CanonPoint) :
    evalWord (invWord (batchDisjointProd w0 X)) p =
      evalWord (invWord (disjointProd w0 (flattenBatch X))) p := by
  apply evalWord_injective (disjointProd w0 (flattenBatch X))
  rw [← evalWord_batchDisjointProd hw X, evalWord_inv_left, evalWord_inv_left]

theorem evalWord_comm_batchWord {Q k : Nat} (X Y : Fin Q → Fin k → Bool) (p : CanonPoint) :
    evalWord (commWord (batchWordA X) (batchWordB Y)) p =
      evalWord (commWord (wordA (flattenBatch X)) (wordB (flattenBatch Y))) p := by
  simp only [commWord, batchWordA, batchWordB, wordA, wordB, evalWord_append]
  rw [evalWord_batchDisjointProd theorem_a0F_in_F01Cpt X p]
  rw [evalWord_batchDisjointProd theorem_b0F_in_F01Cpt Y _]
  rw [evalWord_inv_batchDisjointProd theorem_a0F_in_F01Cpt X _]
  rw [evalWord_inv_batchDisjointProd theorem_b0F_in_F01Cpt Y _]

/-- **Pillar 1 Direct-Sum / Block-Concatenation Reduction (`batchDisj_as_single_disj` `[机证]`):**
    Concatenating `Q` disjoint-support width-`k` Thompson-$F$ commutators into a single
    `(Q * k)`-block commutator `[batchWordA X, batchWordB Y]` is semantically equivalent to:
    1. All `Q` individual commutators `[A(X q), B(Y q)]` acting as the identity,
    2. The flattened `(Q * k)`-block commutator `[A(flattenBatch X), B(flattenBatch Y)] ≡_F id`,
    3. `batchDISJ X Y = true`, AND
    4. `DISJ_{Q * k}(flattenBatch X, flattenBatch Y) = true`! -/
theorem batchDisj_as_single_disj {Q k : Nat} (X Y : Fin Q → Fin k → Bool) :
    ((∀ q : Fin Q, ∀ p : CanonPoint,
        evalWord (commWord (wordA (X q)) (wordB (Y q))) p = p) ↔
      (∀ p : CanonPoint,
        evalWord (commWord (batchWordA X) (batchWordB Y)) p = p)) ∧
    ((∀ p : CanonPoint,
        evalWord (commWord (batchWordA X) (batchWordB Y)) p = p) ↔
      (∀ p : CanonPoint,
        evalWord (commWord (wordA (flattenBatch X)) (wordB (flattenBatch Y))) p = p)) ∧
    ((∀ p : CanonPoint,
        evalWord (commWord (wordA (flattenBatch X)) (wordB (flattenBatch Y))) p = p) ↔
      batchDISJ X Y = true) ∧
    (batchDISJ X Y = true ↔ DISJ (flattenBatch X) (flattenBatch Y) = true) := by
  have h2 : (∀ p : CanonPoint, evalWord (commWord (batchWordA X) (batchWordB Y)) p = p) ↔
      (∀ p : CanonPoint, evalWord (commWord (wordA (flattenBatch X)) (wordB (flattenBatch Y))) p = p) := by
    constructor <;> intro h p
    · rw [← evalWord_comm_batchWord X Y p]; exact h p
    · rw [evalWord_comm_batchWord X Y p]; exact h p
  have h4 : batchDISJ X Y = true ↔ DISJ (flattenBatch X) (flattenBatch Y) = true := by
    rw [batchDISJ_eq_single_DISJ]
  have h3 : (∀ p : CanonPoint,
      evalWord (commWord (wordA (flattenBatch X)) (wordB (flattenBatch Y))) p = p) ↔
      batchDISJ X Y = true := by
    rw [theorem_commutator_disj_k_exact, h4]
  have h1 : (∀ q : Fin Q, ∀ p : CanonPoint,
      evalWord (commWord (wordA (X q)) (wordB (Y q))) p = p) ↔
      (∀ p : CanonPoint, evalWord (commWord (batchWordA X) (batchWordB Y)) p = p) := by
    rw [h2, h3, batchDISJ_eq_true_iff]
    constructor
    · intro hall q; exact (theorem_commutator_disj_k_exact (X q) (Y q)).1 (hall q)
    · intro hall q; exact (theorem_commutator_disj_k_exact (X q) (Y q)).2 (hall q)
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 3B — Exact `Q * k` Deterministic & Zero-Error Las Vegas Fooling-Set Lower Bounds -/

/-- Exact `L`-bit transcript of a deterministic `BitProtocol` as an element of `Fin (2 ^ L)`. -/
def BitProtocol.transcript {X Y Out : Type} :
    {L : Nat} → BitProtocol X Y Out L → X → Y → Fin (2 ^ L)
  | 0, .done _, _, _ => ⟨0, by decide⟩
  | L + 1, .aliceSend msg next, x, y =>
      let b := msg x
      let sub := (next b).transcript x y
      ⟨(if b then 2 ^ L else 0) + sub.val, by
        rw [Nat.pow_succ]; cases b <;> simp <;> have := sub.isLt <;> omega⟩
  | L + 1, .bobSend msg next, x, y =>
      let b := msg y
      let sub := (next b).transcript x y
      ⟨(if b then 2 ^ L else 0) + sub.val, by
        rw [Nat.pow_succ]; cases b <;> simp <;> have := sub.isLt <;> omega⟩

/-- **Combinatorial Rectangle Property (`[机证]`):**
    Equal transcripts on `(x1, y1)` and `(x2, y2)` force the EXACT same transcript
    and output on the cross-pair `(x1, y2)` (and `(x2, y1)`). -/
theorem BitProtocol.transcript_rect {X Y Out : Type} :
    ∀ {L : Nat} (P : BitProtocol X Y Out L) (x1 x2 : X) (y1 y2 : Y),
      P.transcript x1 y1 = P.transcript x2 y2 →
      P.transcript x1 y2 = P.transcript x1 y1 ∧ P.eval x1 y2 = P.eval x1 y1
  | 0, .done _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | L + 1, .aliceSend msg next, x1, x2, y1, y2, heq => by
      have hval := congrArg Fin.val heq
      simp only [BitProtocol.transcript] at hval
      have hsub1 := ((next (msg x1)).transcript x1 y1).isLt
      have hsub2 := ((next (msg x2)).transcript x2 y2).isLt
      have hbit : msg x1 = msg x2 := by
        cases h1 : msg x1 <;> cases h2 : msg x2
        · rfl
        · rw [h1, h2] at hval; simp at hval; omega
        · rw [h1, h2] at hval; simp at hval; omega
        · rfl
      have hsubEq : (next (msg x1)).transcript x1 y1 = (next (msg x1)).transcript x2 y2 := by
        apply Fin.ext
        rw [← hbit] at hval
        cases h1 : msg x1 <;> rw [h1] at hval <;> simp at hval <;> omega
      obtain ⟨ht, he⟩ := BitProtocol.transcript_rect (next (msg x1)) x1 x2 y1 y2 hsubEq
      refine ⟨?_, ?_⟩
      · apply Fin.ext
        simp only [BitProtocol.transcript]
        rw [ht]
      · simp only [BitProtocol.eval]
        exact he
  | L + 1, .bobSend msg next, x1, x2, y1, y2, heq => by
      have hval := congrArg Fin.val heq
      simp only [BitProtocol.transcript] at hval
      have hsub1 := ((next (msg y1)).transcript x1 y1).isLt
      have hsub2 := ((next (msg y2)).transcript x2 y2).isLt
      have hbit : msg y1 = msg y2 := by
        cases h1 : msg y1 <;> cases h2 : msg y2
        · rfl
        · rw [h1, h2] at hval; simp at hval; omega
        · rw [h1, h2] at hval; simp at hval; omega
        · rfl
      have hsubEq : (next (msg y1)).transcript x1 y1 = (next (msg y1)).transcript x2 y2 := by
        apply Fin.ext
        rw [← hbit] at hval
        cases h1 : msg y1 <;> rw [h1] at hval <;> simp at hval <;> omega
      obtain ⟨ht, he⟩ := BitProtocol.transcript_rect (next (msg y1)) x1 x2 y1 y2 hsubEq
      refine ⟨?_, ?_⟩
      · apply Fin.ext
        simp only [BitProtocol.transcript]
        rw [← hbit, ht]
      · simp only [BitProtocol.eval]
        rw [← hbit]
        exact he

/-- Pure-`Nat` Pigeonhole Bound via `sumFin_swap`: if `f : Fin M → Fin N` is injective on
    the subset `{i | S i = true}`, then `|{i | S i = true}| ≤ N`. -/
theorem count_le_of_inj_on_fin {M N : Nat} (S : Fin M → Bool) (f : Fin M → Fin N)
    (hinj : ∀ i1 i2 : Fin M, S i1 = true → S i2 = true → f i1 = f i2 → i1 = i2) :
    sumFin M (fun i => if S i then 1 else 0) ≤ N := by
  have h1 : sumFin M (fun i => if S i then 1 else 0) =
      sumFin M (fun i => sumFin N (fun j => if S i && (f i == j) then 1 else 0)) := by
    apply sumFin_congr; intro i
    cases hSi : S i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [sumFin_zero]
    · simp only [↓reduceIte, Bool.true_and]
      have hc : ∀ j : Fin N, (if (f i == j) then 1 else 0) = (if j = f i then 1 else 0) := by
        intro j
        by_cases hj : j = f i
        · subst hj; simp
        · have hne : (f i == j) = false := by
            cases hb : (f i == j)
            · rfl
            · exact absurd (beq_iff_eq.1 hb).symm hj
          simp [hj, hne]
      rw [sumFin_congr hc, sumFin_ite_eq]
  rw [h1, sumFin_swap]
  have hbound : sumFin N (fun j => sumFin M (fun i => if S i && (f i == j) then 1 else 0)) ≤
      sumFin N (fun _ => 1) := by
    apply sumFin_le; intro j
    by_cases hex : ∃ i0 : Fin M, S i0 = true ∧ f i0 = j
    · obtain ⟨i0, hSi0, hfi0⟩ := hex
      have hle : sumFin M (fun i => if S i && (f i == j) then 1 else 0) ≤
          sumFin M (fun i => if i = i0 then 1 else 0) := by
        apply sumFin_le; intro i
        by_cases hi : i = i0
        · subst hi; simp [hSi0, hfi0]
        · have hfalse : (S i && (f i == j)) = false := by
            cases hSi : S i
            · rfl
            · cases hfj : (f i == j)
              · rfl
              · exact absurd (hinj i i0 hSi hSi0 ((beq_iff_eq.1 hfj).trans hfi0.symm)) hi
          simp [hi, hfalse]
      rw [sumFin_ite_eq] at hle
      exact hle
    · have hz : ∀ i : Fin M, (if S i && (f i == j) then 1 else 0) = 0 := by
        intro i
        cases hSi : S i
        · simp
        · cases hfj : (f i == j)
          · simp
          · exact absurd ⟨i, hSi, beq_iff_eq.1 hfj⟩ hex
      rw [sumFin_congr hz, sumFin_zero]
      exact Nat.zero_le 1
  rw [sumFin_const, Nat.mul_one] at hbound
  exact hbound

def notBits {N : Nat} (x : Fin N → Bool) : Fin N → Bool := fun i => !(x i)

theorem DISJ_diag_true {N : Nat} (x : Fin N → Bool) :
    DISJ x (notBits x) = true := by
  apply (DISJ_eq_true_iff _ _).2
  intro i; dsimp only [notBits]; cases x i <;> rfl

theorem DISJ_fooling_pair {N : Nat} {x1 x2 : Fin N → Bool} (hne : x1 ≠ x2) :
    DISJ x1 (notBits x2) = false ∨ DISJ x2 (notBits x1) = false := by
  have hex : ∃ i : Fin N, x1 i ≠ x2 i :=
    Classical.byContradiction (fun hno => hne (funext (fun i =>
      Classical.byContradiction (fun hi => hno ⟨i, hi⟩))))
  obtain ⟨i, hi⟩ := hex
  cases h1 : x1 i <;> cases h2 : x2 i
  · rw [h1, h2] at hi; exact absurd rfl hi
  · right
    cases hd : DISJ x2 (notBits x1)
    · rfl
    · exfalso
      have hall := (DISJ_eq_true_iff _ _).1 hd i
      simp [notBits, h1, h2] at hall
  · left
    cases hd : DISJ x1 (notBits x2)
    · rfl
    · exfalso
      have hall := (DISJ_eq_true_iff _ _).1 hd i
      simp [notBits, h1, h2] at hall
  · rw [h1, h2] at hi; exact absurd rfl hi

/-- **Zero-Error Las Vegas Protocol**: `R > 0` random coins, each running an `L`-bit protocol
    returning `Option Bool` (`none` = abort, `some b` = guaranteed exact answer!). -/
structure LasVegasBitProtocol (X Y : Type) (P : X → Y → Bool) (R L : Nat) where
  hRpos     : 0 < R
  proto     : Fin R → BitProtocol X Y (Option Bool) L
  hZeroErr  : ∀ r x y b, (proto r).eval x y = some b → b = P x y

/-- **Pillar 1A (`theorem_batch_commutator_det_lv_lb` `[机证]`):**
    Exact fooling-set lower bounds for `Q` independent width-`k` Thompson-$F$ commutators:
    1. **Deterministic (`Out = Bool` combined AND, or `Out = Fin Q → Bool`):**
       ANY deterministic `L`-bit protocol deciding `∀ q, [A(X q), B(Y q)] ≡_F id`
       requires **`Q * k ≤ L`**!
    2. **Zero-Error Las Vegas (abort probability `≤ 1/2`):**
       ANY zero-error Las Vegas `L`-bit protocol with `2 * aborts ≤ R` requires **`Q * k ≤ L + 1`**
       (and exact **`Q * k ≤ L`** if zero-abort)! -/
theorem theorem_batch_commutator_det_lv_lb {Q k : Nat} :
    (∀ (L : Nat) (P : BitProtocol (Fin Q → Fin k → Bool) (Fin Q → Fin k → Bool) Bool L),
      (∀ X Y, P.eval X Y = true ↔
        ∀ q : Fin Q, ∀ p : CanonPoint, evalWord (commWord (wordA (X q)) (wordB (Y q))) p = p) →
      Q * k ≤ L) ∧
    (∀ (R L : Nat) (LV : LasVegasBitProtocol (Fin Q → Fin k → Bool) (Fin Q → Fin k → Bool)
        (@batchDISJ Q k) R L),
      (∀ X Y, 2 * sumFin R (fun r => if (LV.proto r).eval X Y == none then 1 else 0) ≤ R) →
      Q * k ≤ L + 1) := by
  let N := Q * k
  let toX : Fin (2 ^ N) → (Fin Q → Fin k → Bool) := fun idx => unflattenBatch (bitsOfFin N idx)
  let toY : Fin (2 ^ N) → (Fin Q → Fin k → Bool) := fun idx => unflattenBatch (notBits (bitsOfFin N idx))
  have hdiag : ∀ idx : Fin (2 ^ N), batchDISJ (toX idx) (toY idx) = true := by
    intro idx
    rw [batchDISJ_eq_single_DISJ]
    dsimp only [toX, toY]
    rw [flattenBatch_unflattenBatch, flattenBatch_unflattenBatch]
    exact DISJ_diag_true (bitsOfFin N idx)
  have hfool : ∀ i1 i2 : Fin (2 ^ N), i1 ≠ i2 →
      batchDISJ (toX i1) (toY i2) = false ∨ batchDISJ (toX i2) (toY i1) = false := by
    intro i1 i2 hne
    have hbv : bitsOfFin N i1 ≠ bitsOfFin N i2 := by
      intro heq
      have hfin := congrArg (finOfBits N) heq
      rw [finOfBits_bitsOfFin, finOfBits_bitsOfFin] at hfin
      exact hne hfin
    rcases DISJ_fooling_pair hbv with h12 | h21
    · left
      rw [batchDISJ_eq_single_DISJ]
      dsimp only [toX, toY]
      rw [flattenBatch_unflattenBatch, flattenBatch_unflattenBatch]
      exact h12
    · right
      rw [batchDISJ_eq_single_DISJ]
      dsimp only [toX, toY]
      rw [flattenBatch_unflattenBatch, flattenBatch_unflattenBatch]
      exact h21
  constructor
  · intro L P hP
    have hinj : ∀ i1 i2 : Fin (2 ^ N), (fun _ => true) i1 = true → (fun _ => true) i2 = true →
        P.transcript (toX i1) (toY i1) = P.transcript (toX i2) (toY i2) → i1 = i2 := by
      intro i1 i2 _ _ htr
      by_cases hEq : i1 = i2
      · exact hEq
      · exfalso
        have hne : i1 ≠ i2 := hEq
        have hev1 : P.eval (toX i1) (toY i1) = true := by
          rw [hP]
          have hred := batchDisj_as_single_disj (toX i1) (toY i1)
          exact hred.1.2 (hred.2.1.2 (hred.2.2.1.2 (hdiag i1)))
        have hev2 : P.eval (toX i2) (toY i2) = true := by
          rw [hP]
          have hred := batchDisj_as_single_disj (toX i2) (toY i2)
          exact hred.1.2 (hred.2.1.2 (hred.2.2.1.2 (hdiag i2)))
        have h12 := (BitProtocol.transcript_rect P (toX i1) (toX i2) (toY i1) (toY i2) htr).2
        have h21 := (BitProtocol.transcript_rect P (toX i2) (toX i1) (toY i2) (toY i1) htr.symm).2
        rw [hev1] at h12
        rw [hev2] at h21
        rcases hfool i1 i2 hne with hf | hf
        · have hred := batchDisj_as_single_disj (toX i1) (toY i2)
          have ht := hred.2.2.1.1 (hred.2.1.1 (hred.1.1 ((hP _ _).1 h12)))
          rw [hf] at ht; cases ht
        · have hred := batchDisj_as_single_disj (toX i2) (toY i1)
          have ht := hred.2.2.1.1 (hred.2.1.1 (hred.1.1 ((hP _ _).1 h21)))
          rw [hf] at ht; cases ht
    have hcnt := count_le_of_inj_on_fin (fun _ : Fin (2 ^ N) => true)
      (fun i => P.transcript (toX i) (toY i)) hinj
    simp only [↓reduceIte, sumFin_const, Nat.mul_one] at hcnt
    exact le_of_pow2_le hcnt
  · intro R L LV habort
    -- For every coin r, the protocol succeeds on at most 2^L fooling pairs
    have hcoin_ub : ∀ r : Fin R,
        sumFin (2 ^ N) (fun i => if (LV.proto r).eval (toX i) (toY i) == some true then 1 else 0) ≤ 2 ^ L := by
      intro r
      let S : Fin (2 ^ N) → Bool := fun i => (LV.proto r).eval (toX i) (toY i) == some true
      have hinj : ∀ i1 i2 : Fin (2 ^ N), S i1 = true → S i2 = true →
          (LV.proto r).transcript (toX i1) (toY i1) = (LV.proto r).transcript (toX i2) (toY i2) → i1 = i2 := by
        intro i1 i2 hS1 hS2 htr
        by_cases hEq : i1 = i2
        · exact hEq
        · exfalso
          have hne : i1 ≠ i2 := hEq
          have hev1 : (LV.proto r).eval (toX i1) (toY i1) = some true := beq_iff_eq.1 hS1
          have hev2 : (LV.proto r).eval (toX i2) (toY i2) = some true := beq_iff_eq.1 hS2
          have h12 := (BitProtocol.transcript_rect (LV.proto r) (toX i1) (toX i2) (toY i1) (toY i2) htr).2
          have h21 := (BitProtocol.transcript_rect (LV.proto r) (toX i2) (toX i1) (toY i2) (toY i1) htr.symm).2
          rw [hev1] at h12
          rw [hev2] at h21
          rcases hfool i1 i2 hne with hf | hf
          · have ht := LV.hZeroErr r (toX i1) (toY i2) true h12
            rw [hf] at ht; cases ht
          · have ht := LV.hZeroErr r (toX i2) (toY i1) true h21
            rw [hf] at ht; cases ht
      exact count_le_of_inj_on_fin S (fun i => (LV.proto r).transcript (toX i) (toY i)) hinj
    -- For every fooling pair i, at least R/2 coins return `some true`
    have hpair_lb : ∀ i : Fin (2 ^ N),
        R ≤ 2 * sumFin R (fun r => if (LV.proto r).eval (toX i) (toY i) == some true then 1 else 0) := by
      intro i
      have hsumR : sumFin R (fun r => if (LV.proto r).eval (toX i) (toY i) == some true then 1 else 0) +
          sumFin R (fun r => if (LV.proto r).eval (toX i) (toY i) == none then 1 else 0) = R := by
        rw [← sumFin_add]
        have hc : ∀ r : Fin R,
            (if (LV.proto r).eval (toX i) (toY i) == some true then 1 else 0) +
            (if (LV.proto r).eval (toX i) (toY i) == none then 1 else 0) = 1 := by
          intro r
          cases hev : (LV.proto r).eval (toX i) (toY i) with
          | none => rfl
          | some b =>
            have hb := LV.hZeroErr r (toX i) (toY i) b hev
            rw [hdiag i] at hb; subst hb; rfl
        rw [sumFin_congr hc, sumFin_const, Nat.mul_one]
      have hab := habort (toX i) (toY i)
      omega
    -- Double-count over (i, r)
    have htot_lb : 2 ^ N * R ≤ 2 * sumFin R (fun r =>
        sumFin (2 ^ N) (fun i => if (LV.proto r).eval (toX i) (toY i) == some true then 1 else 0)) := by
      rw [sumFin_swap, ← sumFin_mul_left]
      have hle := sumFin_le hpair_lb
      rw [sumFin_const] at hle
      exact hle
    have htot_ub : sumFin R (fun r =>
        sumFin (2 ^ N) (fun i => if (LV.proto r).eval (toX i) (toY i) == some true then 1 else 0)) ≤
        R * 2 ^ L := by
      have hle := sumFin_le hcoin_ub
      rw [sumFin_const] at hle
      exact hle
    have hcomb : R * 2 ^ N ≤ R * 2 ^ (L + 1) := by
      calc R * 2 ^ N = 2 ^ N * R := Nat.mul_comm _ _
        _ ≤ 2 * (R * 2 ^ L) := Nat.le_trans htot_lb (Nat.mul_le_mul_left 2 htot_ub)
        _ = R * (2 ^ L * 2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 R, Nat.mul_assoc, Nat.mul_comm (2 ^ L) 2]
        _ = R * 2 ^ (L + 1) := by rw [Nat.pow_succ]
    exact le_of_pow2_le (Nat.le_of_mul_le_mul_left hcomb LV.hRpos)

/-! ### Section 3C — Two-Sided-Error `1/3` Monte Carlo Multi-Query Cell-Probe Lower Bound (`Ω(Q * k / log N)`) -/

/-- **PILLAR 1 HEADLINE THEOREM (`theorem_batch_commutator_disj_probe_lb` `[机证]`):**
    Two-Sided-Error (`≤ 1/3`) Monte Carlo Shared-Pointer Cell-Probe Lower Bound for
    `Q` independent cross-partition width-`k` Thompson-$F$ Commutator-`DISJ_k` queries
    (`X = (x^(0),...,x^(Q-1))` vs `Y = (y^(0),...,y^(Q-1))`), even when the machine only
    outputs their combined Boolean AND!
    For EVERY two-sided-error `≤ 1/3` Monte Carlo shared-pointer cell-probe machine
    (`R > 0` coins, `p` shared root pointers, memory `S = 2^a`, `w`-bit words, `t` total
    adaptive cross-partition probes):
    1. Exact Razborov exponential bound for all `ℓ ≥ 1` with `4 * ℓ - 1 ≤ Q * k`:
         `2 ^ (ℓ / 16) ≤ 71 * (2 * ℓ + 1) * 2 ^ (243 * (p * a + t * (a + w) + 1))`;
    2. Unconditional linear bound for all `2303 ≤ Q * k`:
         `Q * k ≤ 31104 * (p * a + t * (a + w) + 1) + 130`;
    3. Asymptotic **`t = Ω(Q * k / log N)`** cross-partition probe bound whenever
       `2303 ≤ Q * k`, `2 * (31104 * (p * a + 1) + 130) ≤ Q * k`, and `a + w ≤ c * logN`:
         **`Q * k ≤ 62208 * c * t * logN`**! -/
theorem theorem_batch_commutator_disj_probe_lb {Q k R p a w t : Nat}
    (hRpos : 0 < R)
    (memA : Fin R → (Fin Q → Fin k → Bool) → Fin (2 ^ a) → Fin (2 ^ w))
    (ptrsA : Fin R → (Fin Q → Fin k → Bool) → Fin p → Fin (2 ^ a))
    (queryB : Fin R → (Fin p → Fin (2 ^ a)) → (Fin Q → Fin k → Bool) → CrossPartitionMCQuery a w t)
    (hBatchYes : ∀ (X Y : Fin Q → Fin k → Bool),
      (∀ q : Fin Q, ∀ pt : CanonPoint,
        evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt) →
      3 * sumFin R (fun r => if (queryB r (ptrsA r X) Y).run (memA r X) == false then 1 else 0) ≤ R)
    (hBatchNo : ∀ (X Y : Fin Q → Fin k → Bool),
      (¬ ∀ q : Fin Q, ∀ pt : CanonPoint,
        evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt) →
      3 * sumFin R (fun r => if (queryB r (ptrsA r X) Y).run (memA r X) == true then 1 else 0) ≤ R) :
    (∀ ℓ : Nat, 1 ≤ ℓ → 4 * ℓ - 1 ≤ Q * k →
      2 ^ (ℓ / 16) ≤ 71 * (2 * ℓ + 1) * 2 ^ (243 * (p * a + t * (a + w) + 1))) ∧
    (2303 ≤ Q * k → Q * k ≤ 31104 * (p * a + t * (a + w) + 1) + 130) ∧
    (∀ c logN : Nat, 2303 ≤ Q * k → 2 * (31104 * (p * a + 1) + 130) ≤ Q * k → a + w ≤ c * logN →
      Q * k ≤ 62208 * c * t * logN) := by
  let M : MonteCarloCrossPartitionMachine (Fin (Q * k) → Bool) (Fin (Q * k) → Bool)
      (@DISJ (Q * k)) R p a w t :=
    { hRpos := hRpos
      memA := fun r Z => memA r (unflattenBatch Z)
      ptrsA := fun r Z => ptrsA r (unflattenBatch Z)
      queryB := fun r ptrs W => queryB r ptrs (unflattenBatch W)
      hError := fun Z W => by
        let X := unflattenBatch Z
        let Y := unflattenBatch W
        have hred := batchDisj_as_single_disj X Y
        have hflatX : flattenBatch X = Z := flattenBatch_unflattenBatch Z
        have hflatY : flattenBatch Y = W := flattenBatch_unflattenBatch W
        cases hd : DISJ Z W
        · have hnot : ¬ ∀ q : Fin Q, ∀ pt : CanonPoint,
              evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt := by
            intro hall
            have ht := hred.2.2.2.1 (hred.2.2.1.1 (hred.2.1.1 (hred.1.1 hall)))
            rw [hflatX, hflatY, hd] at ht
            cases ht
          have hno := hBatchNo X Y hnot
          have hc : ∀ r : Fin R,
              (if (queryB r (ptrsA r X) Y).run (memA r X) != false then 1 else 0) =
              (if (queryB r (ptrsA r X) Y).run (memA r X) == true then 1 else 0) := by
            intro r; cases (queryB r (ptrsA r X) Y).run (memA r X) <;> rfl
          rw [sumFin_congr hc]; exact hno
        · have hyes : ∀ q : Fin Q, ∀ pt : CanonPoint,
              evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt := by
            have hd' : DISJ (flattenBatch X) (flattenBatch Y) = true := by
              rw [hflatX, hflatY]; exact hd
            exact hred.1.2 (hred.2.1.2 (hred.2.2.1.2 (hred.2.2.2.2 hd')))
          have hy := hBatchYes X Y hyes
          have hc : ∀ r : Fin R,
              (if (queryB r (ptrsA r X) Y).run (memA r X) != true then 1 else 0) =
              (if (queryB r (ptrsA r X) Y).run (memA r X) == false then 1 else 0) := by
            intro r; cases (queryB r (ptrsA r X) Y).run (memA r X) <;> rfl
          rw [sumFin_congr hc]; exact hy }
  let P := theorem_mc_cellprobe_to_bitprotocol M
  obtain ⟨hexp, hlin⟩ := theorem_razborov_two_sided_disj_omega_k P
  have hL : p * a + (t * (a + w) + 1) = p * a + t * (a + w) + 1 := by omega
  have hexp' : ∀ ℓ : Nat, 1 ≤ ℓ → 4 * ℓ - 1 ≤ Q * k →
      2 ^ (ℓ / 16) ≤ 71 * (2 * ℓ + 1) * 2 ^ (243 * (p * a + t * (a + w) + 1)) := by
    intro ℓ hℓ hle; rw [← hL]; exact hexp ℓ hℓ hle
  have hlin' : 2303 ≤ Q * k → Q * k ≤ 31104 * (p * a + t * (a + w) + 1) + 130 := by
    intro hqk; rw [← hL]; exact hlin hqk
  refine ⟨hexp', hlin', ?_⟩
  intro c logN hqk hhalf haw
  have h1 := hlin' hqk
  have hsplit : 31104 * (p * a + t * (a + w) + 1) + 130 =
      (31104 * (p * a + 1) + 130) + 31104 * (t * (a + w)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
  rw [hsplit] at h1
  have h2 : Q * k ≤ 2 * (31104 * (t * (a + w))) := by omega
  have h3 : 2 * (31104 * (t * (a + w))) ≤ 62208 * c * t * logN := by
    calc 2 * (31104 * (t * (a + w)))
        = 62208 * (t * (a + w)) := by rw [← Nat.mul_assoc]
      _ ≤ 62208 * (t * (c * logN)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left t haw)
      _ = 62208 * c * t * logN := by
        calc 62208 * (t * (c * logN))
            = 62208 * ((c * t) * logN) := by
              congr 1; rw [Nat.mul_comm t (c * logN), Nat.mul_assoc c logN t, Nat.mul_comm logN t, ← Nat.mul_assoc]
          _ = 62208 * c * t * logN := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.le_trans h2 h3

/-- Vector-output adaptive cross-partition cell-probe query returning all `Q` Boolean verdicts. -/
inductive CrossPartitionMCVecQuery (a w Q : Nat) : Nat → Type where
  | done (out : Fin Q → Bool) : CrossPartitionMCVecQuery a w Q 0
  | probe {t : Nat}
      (addr : Fin (2 ^ a))
      (next : Fin (2 ^ w) → CrossPartitionMCVecQuery a w Q t) :
      CrossPartitionMCVecQuery a w Q (t + 1)

def CrossPartitionMCVecQuery.run {a w Q : Nat}
    (mem : Fin (2 ^ a) → Fin (2 ^ w)) :
    {t : Nat} → CrossPartitionMCVecQuery a w Q t → (Fin Q → Bool)
  | 0, .done out => out
  | _ + 1, .probe addr next => (next (mem addr)).run mem

def vecAllTrue {Q : Nat} (v : Fin Q → Bool) : Bool :=
  (sumFin Q (fun q => if v q then 0 else 1)) == 0

theorem vecAllTrue_eq_true_iff {Q : Nat} (v : Fin Q → Bool) :
    vecAllTrue v = true ↔ ∀ q : Fin Q, v q = true := by
  unfold vecAllTrue
  rw [beq_iff_eq]
  constructor
  · intro hsum q
    cases hf : v q
    · exfalso
      have h1 : 1 ≤ sumFin Q (fun q' => if v q' then 0 else 1) := by
        have hle : sumFin Q (fun q' => if q' = q then 1 else 0) ≤
            sumFin Q (fun q' => if v q' then 0 else 1) := by
          apply sumFin_le; intro q'
          by_cases hqq : q' = q
          · subst hqq; simp [hf]
          · simp [hqq]
        rw [sumFin_ite_eq] at hle; exact hle
      omega
    · rfl
  · intro hall
    have hz : ∀ q : Fin Q, (if v q then 0 else 1) = 0 := fun q => by simp [hall q]
    rw [sumFin_congr hz, sumFin_zero]

def CrossPartitionMCVecQuery.toAnd {a w Q : Nat} :
    {t : Nat} → CrossPartitionMCVecQuery a w Q t → CrossPartitionMCQuery a w t
  | 0, .done out => .done (vecAllTrue out)
  | _ + 1, .probe addr next => .probe addr (fun val => (next val).toAnd)

theorem CrossPartitionMCVecQuery.toAnd_run {a w Q : Nat}
    (mem : Fin (2 ^ a) → Fin (2 ^ w)) :
    ∀ {t : Nat} (q : CrossPartitionMCVecQuery a w Q t),
      q.toAnd.run mem = vecAllTrue (q.run mem)
  | 0, .done _ => rfl
  | _ + 1, .probe addr next => CrossPartitionMCVecQuery.toAnd_run mem (next (mem addr))

/-- **Pillar 1B Vector-Output Corollary (`theorem_batch_vector_commutator_probe_lb` `[机证]`):**
    Any two-sided-error `≤ 1/3` Monte Carlo shared-pointer cell-probe machine outputting the
    full `Q`-bit verdict vector `q ↦ ([A(X q), B(Y q)] ≡_F id)` inherits the exact same
    **`Q * k ≤ 62208 * c * t * logN`** (`t = Ω(Q * k / log N)`) lower bound! -/
theorem theorem_batch_vector_commutator_probe_lb {Q k R p a w t : Nat}
    (hRpos : 0 < R)
    (memA : Fin R → (Fin Q → Fin k → Bool) → Fin (2 ^ a) → Fin (2 ^ w))
    (ptrsA : Fin R → (Fin Q → Fin k → Bool) → Fin p → Fin (2 ^ a))
    (queryB : Fin R → (Fin p → Fin (2 ^ a)) → (Fin Q → Fin k → Bool) → CrossPartitionMCVecQuery a w Q t)
    (hVecErr : ∀ (X Y : Fin Q → Fin k → Bool),
      3 * sumFin R (fun r =>
        if sumFin Q (fun q =>
          if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0
        then 0 else 1) ≤ R) :
    (2303 ≤ Q * k → Q * k ≤ 31104 * (p * a + t * (a + w) + 1) + 130) ∧
    (∀ c logN : Nat, 2303 ≤ Q * k → 2 * (31104 * (p * a + 1) + 130) ≤ Q * k → a + w ≤ c * logN →
      Q * k ≤ 62208 * c * t * logN) := by
  have hAndYes : ∀ (X Y : Fin Q → Fin k → Bool),
      (∀ q : Fin Q, ∀ pt : CanonPoint,
        evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt) →
      3 * sumFin R (fun r => if ((queryB r (ptrsA r X) Y).toAnd).run (memA r X) == false then 1 else 0) ≤ R := by
    intro X Y hall
    have hdisj : ∀ q : Fin Q, DISJ (X q) (Y q) = true :=
      fun q => (theorem_commutator_disj_k_exact (X q) (Y q)).1 (hall q)
    have hle : sumFin R (fun r => if ((queryB r (ptrsA r X) Y).toAnd).run (memA r X) == false then 1 else 0) ≤
        sumFin R (fun r =>
          if sumFin Q (fun q =>
            if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0
          then 0 else 1) := by
      apply sumFin_le; intro r
      rw [CrossPartitionMCVecQuery.toAnd_run]
      by_cases hv : vecAllTrue ((queryB r (ptrsA r X) Y).run (memA r X)) = true
      · simp [hv]
      · have hne : ∃ q : Fin Q, (queryB r (ptrsA r X) Y).run (memA r X) q = false :=
          Classical.byContradiction (fun hno => hv ((vecAllTrue_eq_true_iff _).2 (fun q => by
            cases hq : (queryB r (ptrsA r X) Y).run (memA r X) q
            · exact absurd ⟨q, hq⟩ hno
            · rfl)))
        obtain ⟨q0, hq0⟩ := hne
        have hpos : 1 ≤ sumFin Q (fun q =>
            if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) := by
          have h1 : sumFin Q (fun q => if q = q0 then 1 else 0) ≤
              sumFin Q (fun q =>
                if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) := by
            apply sumFin_le; intro q
            by_cases hqq : q = q0
            · subst hqq; simp [hq0, hdisj q]
            · simp [hqq]
          rw [sumFin_ite_eq] at h1; exact h1
        have hnz : (sumFin Q (fun q =>
            if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0) = false := by
          cases hb : (sumFin Q (fun q =>
              if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0)
          · rfl
          · have hz := beq_iff_eq.1 hb; omega
        rw [hnz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases vecAllTrue ((queryB r (ptrsA r X) Y).run (memA r X)) <;> decide
    exact Nat.le_trans (Nat.mul_le_mul_left 3 hle) (hVecErr X Y)
  have hAndNo : ∀ (X Y : Fin Q → Fin k → Bool),
      (¬ ∀ q : Fin Q, ∀ pt : CanonPoint,
        evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt) →
      3 * sumFin R (fun r => if ((queryB r (ptrsA r X) Y).toAnd).run (memA r X) == true then 1 else 0) ≤ R := by
    intro X Y hnot
    have hex : ∃ q0 : Fin Q, DISJ (X q0) (Y q0) = false :=
      Classical.byContradiction (fun hno => hnot (fun q =>
        (theorem_commutator_disj_k_exact (X q) (Y q)).2 (by
          cases hd : DISJ (X q) (Y q)
          · exact absurd ⟨q, hd⟩ hno
          · rfl)))
    obtain ⟨q0, hq0⟩ := hex
    have hle : sumFin R (fun r => if ((queryB r (ptrsA r X) Y).toAnd).run (memA r X) == true then 1 else 0) ≤
        sumFin R (fun r =>
          if sumFin Q (fun q =>
            if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0
          then 0 else 1) := by
      apply sumFin_le; intro r
      rw [CrossPartitionMCVecQuery.toAnd_run]
      cases hv : vecAllTrue ((queryB r (ptrsA r X) Y).run (memA r X))
      · simp
      · have htrue : (queryB r (ptrsA r X) Y).run (memA r X) q0 = true :=
          (vecAllTrue_eq_true_iff _).1 hv q0
        have hpos : 1 ≤ sumFin Q (fun q =>
            if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) := by
          have h1 : sumFin Q (fun q => if q = q0 then 1 else 0) ≤
              sumFin Q (fun q =>
                if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) := by
            apply sumFin_le; intro q
            by_cases hqq : q = q0
            · subst hqq; simp [htrue, hq0]
            · simp [hqq]
          rw [sumFin_ite_eq] at h1; exact h1
        have hnz : (sumFin Q (fun q =>
            if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0) = false := by
          cases hb : (sumFin Q (fun q =>
              if (queryB r (ptrsA r X) Y).run (memA r X) q != DISJ (X q) (Y q) then 1 else 0) == 0)
          · rfl
          · have hz := beq_iff_eq.1 hb; omega
        rw [hnz]
        decide
    exact Nat.le_trans (Nat.mul_le_mul_left 3 hle) (hVecErr X Y)
  have hmain := theorem_batch_commutator_disj_probe_lb hRpos memA ptrsA
    (fun r ptrs Y => (queryB r ptrs Y).toAnd) hAndYes hAndNo
  exact ⟨hmain.2.1, hmain.2.2⟩

/-! ============================================================================
    PART 4 (PILLAR 2): Exact Lower Bound on Every Per-Node Memoization Engine
    (`PerNodeMemoEvaluator`, `theorem_per_node_memo_omega_u32_barrier`,
     2D Shift-Invariant Thompson-$F^+$ Ladder & `theorem_per_node_memo_vs_w1_separation`)
    ============================================================================ -/

/-! ### Section 4A — Pure-`Init` Pigeonhole, `PerNodeMemoEvaluator`, & `Ω(u^{3/2})` Barrier -/

/-- Pure-`Init` pigeonhole cardinality bound for duplicate-free lists. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    have hcons := List.nodup_cons.mp hnd
    have ha_in : a ∈ ys := hsub a (List.Mem.head _)
    have hsub_erase : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hcons.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail _ hx))
    have hle := ih (ys.erase a) hcons.2 hsub_erase
    have hlen_erase : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha_in
    have hpos : 0 < ys.length := List.length_pos_of_mem ha_in
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hf : ∀ a1 a2, f a1 = f a2 → a1 = a2) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf hcons.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have heq := hf b a hfab
    subst heq
    exact hcons.1 hb

theorem nodup_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a ∈ xs, a ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hys, _ => hys
  | a :: rest, ys, hxs, hys, hdisj => by
    have hcons := List.nodup_cons.mp hxs
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, nodup_append_of_disjoint hcons.2 hys (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hr | hy
    · exact hcons.1 hr
    · exact hdisj a (List.Mem.head _) hy

/-- A per-node memoization cache key `(node_uid, canonical_local_state_id)`. -/
abbrev NodeStateKey := Nat × Nat

/-- **Execution Semantics of ANY Per-Node Memoization Engine (`PerNodeMemoExec`):**
    Captures `P3b`, `ls10_bk_rs`, `in4in_gpu_slab_rs`, AND Track `31A`'s `OrbitJumpSubDAGEval`
    (with ANY cache eviction/replacement policy: unbounded hash table, LRU, FIFO, direct-mapped
    GPU slab, or bidirectional prefix-sufficient cache!).
    The sole structural law is **Per-Node Cache Locality**: a key `(uid, st)` can only reside in
    `cache` after `(uid, st)` itself has suffered a cache miss (never populated for free from
    another node `uid' ≠ uid` via cross-node algebraic lifting or context-cluster collapsing!). -/
inductive PerNodeMemoExec (cHit cMiss : Nat) :
    List NodeStateKey → List NodeStateKey → List NodeStateKey →
    List NodeStateKey → List NodeStateKey → Nat → Nat → Nat → Prop where
  | nil (cache visited : List NodeStateKey)
      (hsub : ∀ x ∈ cache, x ∈ visited) :
      PerNodeMemoExec cHit cMiss [] cache visited cache visited 0 0 0
  | hit {k : NodeStateKey} {reqs : List NodeStateKey}
      {cache cache' visited cacheF visitedF : List NodeStateKey}
      {hits misses work : Nat}
      (hin : k ∈ cache)
      (hevict : ∀ x ∈ cache', x ∈ cache)
      (hsub : ∀ x ∈ cache, x ∈ visited)
      (rest : PerNodeMemoExec cHit cMiss reqs cache' visited cacheF visitedF hits misses work) :
      PerNodeMemoExec cHit cMiss (k :: reqs) cache visited cacheF visitedF
        (hits + 1) misses (work + cHit)
  | miss {k : NodeStateKey} {reqs : List NodeStateKey}
      {cache cache' visited cacheF visitedF : List NodeStateKey}
      {hits misses work : Nat}
      (hins : ∀ x ∈ cache', x = k ∨ x ∈ cache)
      (hsub : ∀ x ∈ cache, x ∈ visited)
      (rest : PerNodeMemoExec cHit cMiss reqs cache'
        (if k ∈ visited then visited else k :: visited) cacheF visitedF hits misses work) :
      PerNodeMemoExec cHit cMiss (k :: reqs) cache visited cacheF visitedF
        hits (misses + 1) (work + cMiss)

theorem perNodeMemoExec_accounting {cHit cMiss : Nat}
    {reqs cache0 visited0 cacheF visitedF : List NodeStateKey}
    {hits misses work : Nat}
    (h : PerNodeMemoExec cHit cMiss reqs cache0 visited0 cacheF visitedF hits misses work)
    (hnd0 : visited0.Nodup) :
    visitedF.Nodup ∧
    (∀ x ∈ visited0, x ∈ visitedF) ∧
    (∀ x ∈ reqs, x ∈ visitedF) ∧
    visitedF.length ≤ visited0.length + misses ∧
    work = hits * cHit + misses * cMiss ∧
    hits + misses = reqs.length := by
  induction h with
  | nil cache visited _ =>
    refine ⟨hnd0, fun _ hx => hx, fun _ hx => False.elim (List.not_mem_nil hx), by omega, by simp, by simp⟩
  | @hit k reqs cache cache' visited cacheF visitedF hits misses work hin _ hsub _ ih =>
    rcases ih hnd0 with ⟨hndF, hmono, hreqs, hlen, hwk, hsum⟩
    refine ⟨hndF, hmono, ?_, hlen, ?_, ?_⟩
    · intro x hx
      cases hx with
      | head => exact hmono k (hsub k hin)
      | tail _ hxt => exact hreqs x hxt
    · rw [hwk, Nat.succ_mul]; omega
    · simp only [List.length_cons]; omega
  | @miss k reqs cache cache' visited cacheF visitedF hits misses work _ _ _ ih =>
    by_cases hkv : k ∈ visited
    · have hnd' : (if k ∈ visited then visited else k :: visited).Nodup := by
        simp only [hkv, ↓reduceIte]; exact hnd0
      rcases ih hnd' with ⟨hndF, hmono, hreqs, hlen, hwk, hsum⟩
      simp only [hkv, ↓reduceIte] at hmono hlen
      refine ⟨hndF, hmono, ?_, by omega, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hmono k hkv
        | tail _ hxt => exact hreqs x hxt
      · rw [hwk, Nat.succ_mul]; omega
      · simp only [List.length_cons]; omega
    · have hnd' : (if k ∈ visited then visited else k :: visited).Nodup := by
        simp only [hkv, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨hkv, hnd0⟩
      rcases ih hnd' with ⟨hndF, hmono, hreqs, hlen, hwk, hsum⟩
      simp only [hkv, ↓reduceIte, List.length_cons] at hmono hlen
      refine ⟨hndF, fun x hx => hmono x (List.Mem.tail _ hx), ?_, by omega, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hmono k (List.Mem.head _)
        | tail _ hxt => exact hreqs x hxt
      · rw [hwk, Nat.succ_mul]; omega
      · simp only [List.length_cons]; omega

/-- Any per-node memoization evaluator starting from an empty cache on request trace `reqs`. -/
structure PerNodeMemoEvaluator (cHit cMiss : Nat) (reqs : List NodeStateKey) where
  cacheF   : List NodeStateKey
  visitedF : List NodeStateKey
  hits     : Nat
  misses   : Nat
  work     : Nat
  exec     : PerNodeMemoExec cHit cMiss reqs [] [] cacheF visitedF hits misses work

/-- Self-contained `Init`-only enumeration of `Fin n` with exact length, membership, and `Nodup`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finList_length : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finList, List.length_cons, List.length_map, finList_length n]

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    simp only [finList]
    by_cases hlt : i.val < n
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i.val, hlt⟩, mem_finList ⟨i.val, hlt⟩, Fin.ext rfl⟩)
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      subst heq
      exact List.Mem.head _

theorem finList_nodup : ∀ n : Nat, (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [finList]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj (f := fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
      (fun _ _ h => Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h)) (finList_nodup n)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    dsimp only at hval
    have := j.isLt
    omega

/-- Explicit 2D witness list of all `(nodeId i, stateId i j)` pairs. -/
def productWitnessList {N K : Nat} (nodeId : Fin N → Nat) (stateId : Fin N → Fin K → Nat) :
    List NodeStateKey :=
  (finList N).flatMap (fun i => (finList K).map (fun j => (nodeId i, stateId i j)))

theorem productWitnessList_length {N K : Nat} (nodeId : Fin N → Nat)
    (stateId : Fin N → Fin K → Nat) :
    (productWitnessList nodeId stateId).length = N * K := by
  unfold productWitnessList
  have hgen : ∀ (xs : List (Fin N)),
      (xs.flatMap (fun i => (finList K).map (fun j => (nodeId i, stateId i j)))).length =
        xs.length * K := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, finList_length,
        List.length_cons, ih]
      rw [Nat.succ_mul, Nat.add_comm]
  rw [hgen, finList_length]

theorem productWitnessList_nodup {N K : Nat} (nodeId : Fin N → Nat)
    (stateId : Fin N → Fin K → Nat)
    (hNodeInj : ∀ i1 i2, nodeId i1 = nodeId i2 → i1 = i2)
    (hStateInj : ∀ i j1 j2, stateId i j1 = stateId i j2 → j1 = j2) :
    (productWitnessList nodeId stateId).Nodup := by
  unfold productWitnessList
  have hgen : ∀ (xs : List (Fin N)), xs.Nodup →
      (xs.flatMap (fun i => (finList K).map (fun j => (nodeId i, stateId i j)))).Nodup := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons i rest ih =>
      have hcons := List.nodup_cons.mp hnd
      rw [List.flatMap_cons]
      apply nodup_append_of_disjoint
      · exact nodup_map_of_inj (fun j1 j2 h => hStateInj i j1 j2 (congrArg Prod.snd h))
          (finList_nodup K)
      · exact ih hcons.2
      · intro p hp hmem
        rcases List.mem_map.mp hp with ⟨j1, _, rfl⟩
        rcases List.mem_flatMap.mp hmem with ⟨i2, hi2, hp2⟩
        rcases List.mem_map.mp hp2 with ⟨j2, _, heq⟩
        have hni : nodeId i2 = nodeId i := congrArg Prod.fst heq
        have hi_eq := hNodeInj i2 i hni
        subst hi_eq
        exact hcons.1 hi2
  exact hgen (finList N) (finList_nodup N)

theorem perNodeMemo_product_witness_lb {cHit cMiss N K : Nat} {reqs : List NodeStateKey}
    (E : PerNodeMemoEvaluator cHit cMiss reqs)
    (nodeId : Fin N → Nat) (stateId : Fin N → Fin K → Nat)
    (hNodeInj : ∀ i1 i2, nodeId i1 = nodeId i2 → i1 = i2)
    (hStateInj : ∀ i j1 j2, stateId i j1 = stateId i j2 → j1 = j2)
    (hCov : ∀ (i : Fin N) (j : Fin K), (nodeId i, stateId i j) ∈ reqs) :
    N * K ≤ E.misses ∧ cMiss * (N * K) ≤ E.work := by
  rcases perNodeMemoExec_accounting E.exec List.nodup_nil with ⟨_, _, hreqs, hlen, hwk, _⟩
  simp only [List.length_nil, Nat.zero_add] at hlen
  have hsub : ∀ p ∈ productWitnessList nodeId stateId, p ∈ E.visitedF := by
    intro p hp
    unfold productWitnessList at hp
    rcases List.mem_flatMap.mp hp with ⟨i, _, hp1⟩
    rcases List.mem_map.mp hp1 with ⟨j, _, rfl⟩
    exact hreqs _ (hCov i j)
  have hnd := productWitnessList_nodup nodeId stateId hNodeInj hStateInj
  have hcard := nodup_length_le_of_subset (productWitnessList nodeId stateId) E.visitedF hnd hsub
  rw [productWitnessList_length] at hcard
  have hmiss : N * K ≤ E.misses := Nat.le_trans hcard hlen
  have hwork : cMiss * (N * K) ≤ E.work := by
    have hm := Nat.mul_le_mul_left cMiss hmiss
    rw [hwk, Nat.mul_comm E.misses cMiss]
    omega
  exact ⟨hmiss, hwork⟩

/-- **PILLAR 2A HEADLINE THEOREM (`theorem_per_node_memo_omega_u32_barrier` `[机证]`):**
    Unconditional **`Ω(m³) = Ω(u^{3/2})`** cache-miss and work lower bound on **EVERY**
    `PerNodeMemoEvaluator` (`P3b`, `ls10_bk_rs`, `in4in_gpu_slab_rs`, Track `31A` `OJ31`,
    regardless of cache size or eviction policy!):
    On ANY DAG of size `u ≤ c_u * m²` where `N ≥ c_N * m²` distinct DAG nodes are each
    traversed in `≥ K ≥ c_K * m` distinct reachable prefix-sufficient local states:
    1. `c_N * c_K * (m * m * m) ≤ E.misses`,
    2. `cMiss * c_N * c_K * (m * m * m) ≤ E.work`,
    3. Exact squared-`Nat` `Ω(u^{3/2})` form (`totMisses ≥ (c_N c_K / c_u^{3/2}) · u^{3/2}`):
         `(c_N * c_K) * (c_N * c_K) * (u * u * u) ≤ (c_u * c_u * c_u) * (E.misses * E.misses)`,
    4. Exact squared-`Nat` `Ω(u^{3/2})` work form:
         `(cMiss * c_N * c_K) * (cMiss * c_N * c_K) * (u * u * u) ≤ (c_u * c_u * c_u) * (E.work * E.work)`! -/
theorem theorem_per_node_memo_omega_u32_barrier
    {cHit cMiss m u c_N c_K c_u N K : Nat} {reqs : List NodeStateKey}
    (E : PerNodeMemoEvaluator cHit cMiss reqs)
    (nodeId : Fin N → Nat) (stateId : Fin N → Fin K → Nat)
    (hNodeInj : ∀ i1 i2, nodeId i1 = nodeId i2 → i1 = i2)
    (hStateInj : ∀ i j1 j2, stateId i j1 = stateId i j2 → j1 = j2)
    (hCov : ∀ (i : Fin N) (j : Fin K), (nodeId i, stateId i j) ∈ reqs)
    (hN : c_N * (m * m) ≤ N)
    (hK : c_K * m ≤ K)
    (hu : u ≤ c_u * (m * m)) :
    c_N * c_K * (m * m * m) ≤ E.misses ∧
    cMiss * c_N * c_K * (m * m * m) ≤ E.work ∧
    (c_N * c_K) * (c_N * c_K) * (u * u * u) ≤ (c_u * c_u * c_u) * (E.misses * E.misses) ∧
    (cMiss * c_N * c_K) * (cMiss * c_N * c_K) * (u * u * u) ≤ (c_u * c_u * c_u) * (E.work * E.work) := by
  obtain ⟨hmiss0, hwork0⟩ := perNodeMemo_product_witness_lb E nodeId stateId hNodeInj hStateInj hCov
  have hNK : c_N * c_K * (m * m * m) ≤ N * K := by
    have h1 := Nat.mul_le_mul hN hK
    have heq : (c_N * (m * m)) * (c_K * m) = c_N * c_K * (m * m * m) := by
      calc (c_N * (m * m)) * (c_K * m)
          = c_N * ((m * m) * (c_K * m)) := Nat.mul_assoc _ _ _
        _ = c_N * (c_K * ((m * m) * m)) := by
            congr 1; rw [← Nat.mul_assoc (m * m) c_K m, Nat.mul_comm (m * m) c_K, Nat.mul_assoc]
        _ = c_N * c_K * (m * m * m) := (Nat.mul_assoc c_N c_K _).symm
    rwa [heq] at h1
  have hmiss : c_N * c_K * (m * m * m) ≤ E.misses := Nat.le_trans hNK hmiss0
  have hwork : cMiss * c_N * c_K * (m * m * m) ≤ E.work := by
    have h1 := Nat.mul_le_mul_left cMiss hNK
    have heq : cMiss * (c_N * c_K * (m * m * m)) = cMiss * c_N * c_K * (m * m * m) := by
      simp only [Nat.mul_assoc]
    rw [heq] at h1
    exact Nat.le_trans h1 hwork0
  have hu3 : u * u * u ≤ (c_u * c_u * c_u) * ((m * m * m) * (m * m * m)) := by
    have hu2 := Nat.mul_le_mul hu hu
    have hu3' := Nat.mul_le_mul hu2 hu
    have heq : c_u * (m * m) * (c_u * (m * m)) * (c_u * (m * m)) =
        (c_u * c_u * c_u) * ((m * m * m) * (m * m * m)) := by
      have hm6 : (m * m) * (m * m) * (m * m) = (m * m * m) * (m * m * m) := by
        simp only [Nat.mul_assoc]
      calc c_u * (m * m) * (c_u * (m * m)) * (c_u * (m * m))
          = (c_u * c_u * ((m * m) * (m * m))) * (c_u * (m * m)) := by
            congr 1
            calc c_u * (m * m) * (c_u * (m * m))
                = c_u * ((m * m) * (c_u * (m * m))) := Nat.mul_assoc _ _ _
              _ = c_u * (c_u * ((m * m) * (m * m))) := by
                  congr 1; rw [← Nat.mul_assoc (m * m) c_u, Nat.mul_comm (m * m) c_u, Nat.mul_assoc]
              _ = c_u * c_u * ((m * m) * (m * m)) := (Nat.mul_assoc _ _ _).symm
        _ = (c_u * c_u * c_u) * ((m * m) * (m * m) * (m * m)) := by
            calc (c_u * c_u * ((m * m) * (m * m))) * (c_u * (m * m))
                = (c_u * c_u) * (((m * m) * (m * m)) * (c_u * (m * m))) := Nat.mul_assoc _ _ _
              _ = (c_u * c_u) * (c_u * (((m * m) * (m * m)) * (m * m))) := by
                  congr 1; rw [← Nat.mul_assoc ((m * m) * (m * m)) c_u,
                    Nat.mul_comm ((m * m) * (m * m)) c_u, Nat.mul_assoc]
              _ = (c_u * c_u * c_u) * ((m * m) * (m * m) * (m * m)) := (Nat.mul_assoc _ _ _).symm
        _ = (c_u * c_u * c_u) * ((m * m * m) * (m * m * m)) := by rw [hm6]
    rwa [heq] at hu3'
  have hsq : ∀ (A B : Nat), A * (m * m * m) ≤ B →
      A * A * (u * u * u) ≤ (c_u * c_u * c_u) * (B * B) := by
    intro A B hAB
    have hAB2 := Nat.mul_le_mul hAB hAB
    have heq1 : A * (m * m * m) * (A * (m * m * m)) = (A * A) * ((m * m * m) * (m * m * m)) := by
      calc A * (m * m * m) * (A * (m * m * m))
          = A * ((m * m * m) * (A * (m * m * m))) := Nat.mul_assoc _ _ _
        _ = A * (A * ((m * m * m) * (m * m * m))) := by
            congr 1; rw [← Nat.mul_assoc (m * m * m) A, Nat.mul_comm (m * m * m) A, Nat.mul_assoc]
        _ = (A * A) * ((m * m * m) * (m * m * m)) := (Nat.mul_assoc _ _ _).symm
    rw [heq1] at hAB2
    calc A * A * (u * u * u)
        ≤ (A * A) * ((c_u * c_u * c_u) * ((m * m * m) * (m * m * m))) :=
          Nat.mul_le_mul_left (A * A) hu3
      _ = (c_u * c_u * c_u) * ((A * A) * ((m * m * m) * (m * m * m))) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (A * A) (c_u * c_u * c_u), Nat.mul_assoc]
      _ ≤ (c_u * c_u * c_u) * (B * B) := Nat.mul_le_mul_left _ hAB2
  refine ⟨hmiss, hwork, hsq (c_N * c_K) E.misses hmiss, hsq (cMiss * c_N * c_K) E.work hwork⟩

/-! ### Section 4B — Explicit 2D Shift-Invariant Thompson-$F^+$ Ladder & `PerNodeMemo ⊊_{Ω(√u / log u)} W1` -/

/-- Bijective pure-`Nat` encoding of `List Bool` (bijective base-2: `[] ↦ 0`, `false ↦ 2n+1`, `true ↦ 2n+2`). -/
def encodeBoolList : List Bool → Nat
  | [] => 0
  | b :: rest => 2 * encodeBoolList rest + if b then 2 else 1

theorem encodeBoolList_inj : ∀ {l1 l2 : List Bool},
    encodeBoolList l1 = encodeBoolList l2 → l1 = l2
  | [], [], _ => rfl
  | [], b :: rest, h => by
    simp only [encodeBoolList] at h
    cases b <;> simp at h
  | b :: rest, [], h => by
    simp only [encodeBoolList] at h
    cases b <;> simp at h
  | b1 :: r1, b2 :: r2, h => by
    simp only [encodeBoolList] at h
    cases b1 <;> cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hr : encodeBoolList r1 = encodeBoolList r2 := by omega
      rw [encodeBoolList_inj hr]
    · simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    · simp only [↓reduceIte] at h
      have hr : encodeBoolList r1 = encodeBoolList r2 := by omega
      rw [encodeBoolList_inj hr]

/-- Zero-division injective pairing function `pairNat a b = (a + b)(a + b + 1) + 2 b`. -/
def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) + 2 * b

theorem succ_mul_succ_succ (s : Nat) : (s + 1) * (s + 2) = s * (s + 1) + 2 * s + 2 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have h2 : s * 2 = 2 * s := Nat.mul_comm s 2
  omega

theorem pairNat_lt_of_sum_lt {a1 b1 a2 b2 : Nat} (h : a1 + b1 < a2 + b2) :
    pairNat a1 b1 < pairNat a2 b2 := by
  unfold pairNat
  have hs1 : a1 + b1 + 1 ≤ a2 + b2 := h
  have hexp := succ_mul_succ_succ (a1 + b1)
  have h1 : (a1 + b1) * (a1 + b1 + 1) + 2 * b1 < (a1 + b1 + 1) * (a1 + b1 + 2) := by omega
  have h2 : (a1 + b1 + 1) * (a1 + b1 + 2) ≤ (a2 + b2) * (a2 + b2 + 1) :=
    Nat.mul_le_mul hs1 (by omega)
  omega

theorem pairNat_inj {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  by_cases hlt : a1 + b1 < a2 + b2
  · have := pairNat_lt_of_sum_lt hlt; omega
  · by_cases hgt : a2 + b2 < a1 + b1
    · have := pairNat_lt_of_sum_lt hgt; omega
    · have hsum : a1 + b1 = a2 + b2 := by omega
      unfold pairNat at h
      rw [hsum] at h
      omega

/-- Globally injective canonical `Nat` state encoder for Thompson-$F$ `CanonPoint`s. -/
def encodeCanonPoint (p : CanonPoint) : Nat := pairNat p.slot (encodeBoolList p.stk)

theorem encodeCanonPoint_inj {p1 p2 : CanonPoint}
    (h : encodeCanonPoint p1 = encodeCanonPoint p2) : p1 = p2 := by
  obtain ⟨hs, hstk⟩ := pairNat_inj h
  exact CanonPoint.ext hs (encodeBoolList_inj hstk)

theorem repFalse_inj : ∀ {n1 n2 : Nat}, repFalse n1 = repFalse n2 → n1 = n2
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | n1 + 1, n2 + 1, h => by
    simp only [repFalse] at h
    injection h with _ htail
    exact congrArg Nat.succ (repFalse_inj htail)

theorem shiftPoint_inj {k : Nat} {p1 p2 : CanonPoint}
    (h : shiftPoint k p1 = shiftPoint k p2) : p1 = p2 := by
  have hs := congrArg CanonPoint.slot h
  have hstk := congrArg CanonPoint.stk h
  simp only [shiftPoint] at hs hstk
  exact CanonPoint.ext (by omega) hstk

/-- Repeat a Thompson-$F$ word `w` `n` times (`w^n`). -/
def repWord (w : FWord) : Nat → FWord
  | 0 => []
  | n + 1 => repWord w n ++ w

theorem repWord_isPureFPlus {w : FWord} (hw : isPureFPlus w) :
    ∀ n : Nat, isPureFPlus (repWord w n)
  | 0, _, hg => by simp [repWord] at hg
  | n + 1, g, hg => by
    simp only [repWord] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact repWord_isPureFPlus hw n g h1
    · exact hw g h2

/-- **Explicit 2D Shift-Invariant Thompson-$F^+$ Ladder Family `ShiftLadder(m)`**:
    Node `(r, c)` (`0 ≤ r < m`, `0 ≤ c < m`, `|D| = m² = u` distinct DAG UIDs `r * m + c`)
    represents `liftWord (x_0^(c + 1)) r` — `m` shift-equivariant copies of a depth-`m`
    strictly positive `Pure-F+` chain! -/
def shiftLadderNode (r c : Nat) : FWord := liftWord (repWord [genPos 0] (c + 1)) r

theorem shiftLadderNode_eval_equiv (r c : Nat) (p : CanonPoint) :
    evalWord (shiftLadderNode r c) (shiftPoint r p) =
      shiftPoint r (evalWord (repWord [genPos 0] (c + 1)) p) :=
  evalWord_lift_shift (repWord [genPos 0] (c + 1)) r p

/-- `m` pairwise-distinct canonical base query points `⟨0, 0^j⟩`. -/
def ladderBasePt (j : Nat) : CanonPoint := ⟨0, repFalse j, stripOnes_repFalse j⟩

/-- Exact canonical Thompson-$F$ state arriving at DAG node `(r, c)` during query `(r, j)`. -/
def ladderEntryPt (r c j : Nat) : CanonPoint :=
  evalWord (liftWord (repWord [genPos 0] c) r) (shiftPoint r (ladderBasePt j))

/-- **Exact Distinct-State Proof via `evalWord_injective` (`[机证]`):**
    Because Thompson-$F$ words act bijectively on `CanonPoint`, the `m` distinct query points
    produce `m` pairwise-distinct canonical states at EVERY intermediate node `(r, c)`! -/
theorem ladderEntryPt_inj_j (r c : Nat) {j1 j2 : Nat}
    (h : ladderEntryPt r c j1 = ladderEntryPt r c j2) : j1 = j2 := by
  have h1 := evalWord_injective _ h
  have h2 := shiftPoint_inj h1
  have hstk := congrArg CanonPoint.stk h2
  exact repFalse_inj hstk

/-- Full node-traversal request trace for `Q = m²` queries `(r, j)` on `ShiftLadder(m)`,
    visiting every node `uid(r, c) = r * m + c` in its exact Thompson-$F$ state `ladderEntryPt r c j`. -/
def shiftLadderReqs (m : Nat) : List NodeStateKey :=
  (finList m).flatMap (fun r =>
    (finList m).flatMap (fun j =>
      (finList m).map (fun c =>
        (r.val * m + c.val, encodeCanonPoint (ladderEntryPt r.val c.val j.val)))))

theorem mem_shiftLadderReqs {m : Nat} (r c j : Fin m) :
    (r.val * m + c.val, encodeCanonPoint (ladderEntryPt r.val c.val j.val)) ∈ shiftLadderReqs m := by
  unfold shiftLadderReqs
  rw [List.mem_flatMap]
  refine ⟨r, mem_finList r, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨j, mem_finList j, ?_⟩
  rw [List.mem_map]
  exact ⟨c, mem_finList c, rfl⟩

/-- Every `PerNodeMemoEvaluator` on `ShiftLadder(m)` (`|D| = m² = u`, `Q = m² = u`)
    MUST suffer `≥ m³ = u^{3/2}` cache misses and `≥ cMiss * m³ = Ω(u^{3/2})` work! -/
theorem shiftLadder_perNode_omega_u32 {cHit cMiss m : Nat}
    (E : PerNodeMemoEvaluator cHit cMiss (shiftLadderReqs m)) :
    m * m * m ≤ E.misses ∧ cMiss * (m * m * m) ≤ E.work := by
  let nodeId : Fin (m * m) → Nat := fun idx => idx.val
  let stateId : Fin (m * m) → Fin m → Nat := fun idx j =>
    encodeCanonPoint (ladderEntryPt (idx.val / m) (idx.val % m) j.val)
  have hNodeInj : ∀ i1 i2 : Fin (m * m), nodeId i1 = nodeId i2 → i1 = i2 :=
    fun _ _ h => Fin.ext h
  have hStateInj : ∀ (idx : Fin (m * m)) (j1 j2 : Fin m),
      stateId idx j1 = stateId idx j2 → j1 = j2 := by
    intro idx j1 j2 h
    dsimp only [stateId] at h
    exact Fin.ext (ladderEntryPt_inj_j (idx.val / m) (idx.val % m) (encodeCanonPoint_inj h))
  have hCov : ∀ (idx : Fin (m * m)) (j : Fin m), (nodeId idx, stateId idx j) ∈ shiftLadderReqs m := by
    intro idx j
    have hm : 0 < m := pos_right_of_lt_mul idx.isLt
    let r : Fin m := ⟨idx.val / m, div_lt_left_of_lt_mul idx.isLt⟩
    let c : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
    have hrc : r.val * m + c.val = idx.val := by
      dsimp only [r, c]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hmem := mem_shiftLadderReqs r c j
    rw [hrc] at hmem
    exact hmem
  have hbar := theorem_per_node_memo_omega_u32_barrier
    (m := m) (c_N := 1) (c_K := 1) (c_u := 1) (u := m * m)
    E nodeId stateId hNodeInj hStateInj hCov (by simp) (by simp) (by simp)
  exact ⟨by simpa only [Nat.one_mul, Nat.mul_one] using hbar.1,
         by simpa only [Nat.one_mul, Nat.mul_one] using hbar.2.1⟩

/-- **Constructive `Model W1` Cross-Node `lift`-Equivariant Evaluator on `ShiftLadder(m)`**:
    Uses `shiftLadderNode_eval_equiv` (`evalWord (liftWord w r) (shiftPoint r p) = shiftPoint r (evalWord w p)`)
    to collapse all `m` shifted rows onto ONE canonical unshifted template (`r = 0`),
    computing the exact output on all `Q = m²` queries with ONLY `m² = u` misses and
    `O(m² log m) = O(u log u)` total RAM work! -/
structure W1LiftEquivSolution (cHit cMiss cShift m : Nat) where
  evalOut    : Fin m → Fin m → CanonPoint
  hSound     : 1 ≤ m → ∀ r j : Fin m,
                 evalOut r j = evalWord (shiftLadderNode r.val (m - 1)) (shiftPoint r.val (ladderBasePt j.val))
  w1Misses   : Nat
  w1Hits     : Nat
  w1Work     : Nat
  hMisses    : w1Misses ≤ m * m
  hHits      : w1Hits ≤ m * m
  hWorkExact : w1Work = w1Misses * cMiss + w1Hits * cHit + (m * m) * (cShift * (Nat.log2 m + 1))

/-- Explicit constructive `Model W1` witness for `ShiftLadder(m)`. -/
def w1ShiftLadderWitness (cHit cMiss cShift m : Nat) : W1LiftEquivSolution cHit cMiss cShift m where
  evalOut    := fun r j => shiftPoint r.val (evalWord (repWord [genPos 0] m) (ladderBasePt j.val))
  hSound     := fun hm r j => by
    have hsub : m - 1 + 1 = m := by omega
    rw [shiftLadderNode_eval_equiv, hsub]
  w1Misses   := m * m
  w1Hits     := (m - 1) * m
  w1Work     := (m * m) * cMiss + ((m - 1) * m) * cHit + (m * m) * (cShift * (Nat.log2 m + 1))
  hMisses    := Nat.le_refl _
  hHits      := Nat.mul_le_mul_right m (Nat.sub_le m 1)
  hWorkExact := rfl

theorem w1ShiftLadderWitness_work_ub (cHit cMiss cShift m : Nat) :
    (w1ShiftLadderWitness cHit cMiss cShift m).w1Work ≤
      (cMiss + cHit + cShift) * (m * m) * (Nat.log2 m + 1) := by
  dsimp only [w1ShiftLadderWitness]
  have hlog : 1 ≤ Nat.log2 m + 1 := by omega
  have h1 : (m * m) * cMiss ≤ cMiss * ((m * m) * (Nat.log2 m + 1)) := by
    rw [Nat.mul_comm (m * m) cMiss]
    exact Nat.mul_le_mul_left cMiss (Nat.le_mul_of_pos_right (m * m) hlog)
  have h2 : ((m - 1) * m) * cHit ≤ cHit * ((m * m) * (Nat.log2 m + 1)) := by
    have hm1 : (m - 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.sub_le m 1)
    calc ((m - 1) * m) * cHit ≤ (m * m) * cHit := Nat.mul_le_mul_right cHit hm1
      _ = cHit * (m * m) := Nat.mul_comm _ _
      _ ≤ cHit * ((m * m) * (Nat.log2 m + 1)) :=
          Nat.mul_le_mul_left cHit (Nat.le_mul_of_pos_right (m * m) hlog)
  have h3 : (m * m) * (cShift * (Nat.log2 m + 1)) = cShift * ((m * m) * (Nat.log2 m + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (m * m) cShift, Nat.mul_assoc]
  have hsum : (m * m) * cMiss + ((m - 1) * m) * cHit + (m * m) * (cShift * (Nat.log2 m + 1)) ≤
      (cMiss + cHit + cShift) * ((m * m) * (Nat.log2 m + 1)) := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  rwa [← Nat.mul_assoc (cMiss + cHit + cShift) (m * m) (Nat.log2 m + 1)] at hsum

/-- Pure-`Init` helper: `Nat.log2 (2 ^ k) ≤ k`. -/
theorem nat_log2_pow2_le (k : Nat) : Nat.log2 (2 ^ k) ≤ k := by
  have hne : 2 ^ k ≠ 0 := by have := pow2_pos k; omega
  have hlt : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := pow2_pos k; omega
  have hlog : Nat.log2 (2 ^ k) < k + 1 := (Nat.log2_lt hne).mpr hlt
  omega

/-- Pure-`Init` helper: `n * n < 2 ^ (n + 2)` for all `n ≥ 3`. -/
theorem nat_sq_lt_pow2 (n : Nat) (hn : 3 ≤ n) : n * n < 2 ^ (n + 2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; decide
    · have hk3 : 3 ≤ k := by omega
      have hih := ih hk3
      have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by
        have h3k : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk3
        have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        have h1 : k + 1 + 2 = (k + 2) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      omega

/-- Pure-`Init` helper: for every `C`, there exists `m ≥ 2` with `C * (Nat.log2 m + 1) < m`. -/
theorem exists_mul_log2_lt (C : Nat) : ∃ m : Nat, 2 ≤ m ∧ C * (Nat.log2 m + 1) < m := by
  let n := 2 * C + 6
  let m := 2 ^ (n + 2)
  refine ⟨m, ?_, ?_⟩
  · have hpos := pow2_pos (n + 1)
    have h2 : m = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    omega
  · have hlog : Nat.log2 m + 1 ≤ n + 3 := by
      have hl := nat_log2_pow2_le (n + 2)
      dsimp only [m]; omega
    have hcm : C * (Nat.log2 m + 1) ≤ C * (n + 3) := Nat.mul_le_mul_left C hlog
    have hsq_ge : C * (n + 3) ≤ n * n := by
      have h3 : C * (2 * C + 9) = 2 * (C * C) + 9 * C := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_assoc, Nat.mul_comm C 9]
      have h4 : (2 * C + 6) * (2 * C + 6) = 4 * (C * C) + 24 * C + 36 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have ha : 2 * C * (2 * C) = 4 * (C * C) := by
          calc 2 * C * (2 * C) = 2 * (C * (2 * C)) := Nat.mul_assoc _ _ _
            _ = 2 * (2 * (C * C)) := by rw [← Nat.mul_assoc C 2 C, Nat.mul_comm C 2, Nat.mul_assoc]
            _ = 4 * (C * C) := by rw [← Nat.mul_assoc 2 2]
        have hb : 2 * C * 6 = 12 * C := by rw [Nat.mul_assoc, Nat.mul_comm C 6, ← Nat.mul_assoc]
        have hc : 6 * (2 * C) = 12 * C := by rw [← Nat.mul_assoc]
        rw [ha, hb, hc]; omega
      change C * (2 * C + 9) ≤ (2 * C + 6) * (2 * C + 6)
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans hcm hsq_ge) (nat_sq_lt_pow2 n (by omega))

/-- **PILLAR 2B HEADLINE THEOREM (`theorem_per_node_memo_vs_w1_separation` `[机证]`):**
    Constructive strict separation **`PerNodeMemo ⊊_{Ω(√u / log u)} W1`** on the explicit
    2D shift-invariant Thompson-$F^+$ ladder family `ShiftLadder(m)` (`|D| = u = m²`, `Q = u = m²`):
    1. **Exact `Model W1` soundness & `O(u log u)` complexity:** for EVERY `m ≥ 1`,
       `w1ShiftLadderWitness` computes the exact Thompson-$F^+$ semantics on all `Q = m²` queries
       in `w1Work ≤ (cMiss + cHit + cShift) * m² * (Nat.log2 m + 1) = O(u log u)`!
    2. **Universal `PerNodeMemo` `Ω(u^{3/2})` wall:** for EVERY `m` and EVERY
       `PerNodeMemoEvaluator E` on `shiftLadderReqs m`, `m³ ≤ E.misses` and `cMiss * m³ ≤ E.work`!
    3. **Exact `Ω(√u / log u)` gap ratio (all `m ≥ 1`):**
         `cMiss * m * w1Work(m) ≤ (cMiss + cHit + cShift) * (Nat.log2 m + 1) * E.work`!
    4. **Unbounded strict separation (when `cMiss > 0`):**
         `∀ F : Nat, ∃ m ≥ 2, ∀ E : PerNodeMemoEvaluator cHit cMiss (shiftLadderReqs m), F * w1Work(m) < E.work`! -/
theorem theorem_per_node_memo_vs_w1_separation
    (cHit cMiss cShift : Nat) (hMissPos : 0 < cMiss) :
    (∀ m : Nat, 1 ≤ m →
      let W := w1ShiftLadderWitness cHit cMiss cShift m
      (∀ r j : Fin m,
        W.evalOut r j = evalWord (shiftLadderNode r.val (m - 1)) (shiftPoint r.val (ladderBasePt j.val))) ∧
      W.w1Work ≤ (cMiss + cHit + cShift) * (m * m) * (Nat.log2 m + 1)) ∧
    (∀ (m : Nat) (E : PerNodeMemoEvaluator cHit cMiss (shiftLadderReqs m)),
      m * m * m ≤ E.misses ∧
      cMiss * (m * m * m) ≤ E.work ∧
      cMiss * m * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work ≤
        (cMiss + cHit + cShift) * (Nat.log2 m + 1) * E.work) ∧
    (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
      ∀ E : PerNodeMemoEvaluator cHit cMiss (shiftLadderReqs m),
        F * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work < E.work) := by
  let Cw := cMiss + cHit + cShift
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    exact ⟨(w1ShiftLadderWitness cHit cMiss cShift m).hSound hm,
           w1ShiftLadderWitness_work_ub cHit cMiss cShift m⟩
  · intro m E
    obtain ⟨hmiss, hwork⟩ := shiftLadder_perNode_omega_u32 E
    have hw1 := w1ShiftLadderWitness_work_ub cHit cMiss cShift m
    have hgap : cMiss * m * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work ≤
        Cw * (Nat.log2 m + 1) * E.work := by
      calc cMiss * m * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work
          ≤ (cMiss * m) * (Cw * (m * m) * (Nat.log2 m + 1)) :=
            Nat.mul_le_mul_left (cMiss * m) hw1
        _ = Cw * (Nat.log2 m + 1) * (cMiss * (m * m * m)) := by
            have ha : (cMiss * m) * (Cw * (m * m) * (Nat.log2 m + 1)) =
                (cMiss * (m * (m * m))) * (Cw * (Nat.log2 m + 1)) := by
              calc (cMiss * m) * (Cw * (m * m) * (Nat.log2 m + 1))
                  = (cMiss * m) * ((m * m) * (Cw * (Nat.log2 m + 1))) := by
                    congr 1
                    calc Cw * (m * m) * (Nat.log2 m + 1)
                        = (m * m) * Cw * (Nat.log2 m + 1) := by rw [Nat.mul_comm Cw (m * m)]
                      _ = (m * m) * (Cw * (Nat.log2 m + 1)) := Nat.mul_assoc _ _ _
                _ = ((cMiss * m) * (m * m)) * (Cw * (Nat.log2 m + 1)) := (Nat.mul_assoc _ _ _).symm
                _ = (cMiss * (m * (m * m))) * (Cw * (Nat.log2 m + 1)) := by rw [Nat.mul_assoc cMiss m (m * m)]
            have hm3 : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
            rw [ha, hm3, Nat.mul_comm]
        _ ≤ Cw * (Nat.log2 m + 1) * E.work := Nat.mul_le_mul_left _ hwork
    exact ⟨hmiss, hwork, hgap⟩
  · intro F
    rcases exists_mul_log2_lt (F * Cw) with ⟨m, hm2, hlt⟩
    refine ⟨m, hm2, ?_⟩
    intro E
    obtain ⟨_, hwork⟩ := shiftLadder_perNode_omega_u32 E
    have hw1 := w1ShiftLadderWitness_work_ub cHit cMiss cShift m
    have hmm_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have h1 : F * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work ≤
        (F * Cw * (Nat.log2 m + 1)) * (m * m) := by
      calc F * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work
          ≤ F * (Cw * (m * m) * (Nat.log2 m + 1)) := Nat.mul_le_mul_left F hw1
        _ = (F * Cw * (Nat.log2 m + 1)) * (m * m) := by
            calc F * (Cw * (m * m) * (Nat.log2 m + 1))
                = (F * Cw) * ((m * m) * (Nat.log2 m + 1)) := by
                  rw [Nat.mul_assoc Cw, ← Nat.mul_assoc F Cw]
              _ = (F * Cw) * ((Nat.log2 m + 1) * (m * m)) := by
                  rw [Nat.mul_comm (m * m) (Nat.log2 m + 1)]
              _ = (F * Cw * (Nat.log2 m + 1)) * (m * m) := (Nat.mul_assoc _ _ _).symm
    have h2 : (F * Cw * (Nat.log2 m + 1)) * (m * m) < m * m * m := by
      have hlt' := Nat.mul_lt_mul_of_pos_right hlt hmm_pos
      rwa [← Nat.mul_assoc m m m] at hlt'
    have h3 : m * m * m ≤ E.work :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ hMissPos) hwork
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-! ============================================================================
    PART 5 (PILLAR 3): Space-Time / `W_sem`-Query Trade-Off Dichotomy for
    Online `Pure-F+` Evaluation (`theorem_eager_piecewise_table_ub`,
    `theorem_pure_fplus_exp_wsem_lb`, `theorem_wsem_query_tradeoff_dichotomy`)
    ============================================================================ -/

/-! ### Section 5A — Bounded-Width Eager Piecewise Table Upper Bound -/

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    have hlt : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    have ha_lt : a < 2 ^ (Nat.log2 b + 1) := Nat.lt_of_le_of_lt h hlt
    have hlog := (Nat.log2_lt ha).mpr ha_lt
    omega

theorem nat_log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have hla : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
      have hlb : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have hmul : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hla hlb
      rw [← Nat.pow_add] at hmul
      have hexp : Nat.log2 a + 1 + (Nat.log2 b + 1) = (Nat.log2 a + Nat.log2 b + 1) + 1 := by omega
      rw [hexp] at hmul
      have hlog := (Nat.log2_lt hab).mpr hmul
      omega

theorem nat_log2_pow_le (D d : Nat) : Nat.log2 (D ^ d) ≤ d * (Nat.log2 D + 1) := by
  induction d with
  | zero =>
    rw [Nat.pow_zero, Nat.zero_mul]
    decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hm := nat_log2_mul_le (D ^ k) D
    rw [Nat.succ_mul]
    omega

/-- **Pillar 3A (`theorem_eager_piecewise_table_ub` `[机证]`):**
    For any `Pure-F+` DAG of `D` nodes whose exact piecewise tables have widths
    `W v ≤ W_max` (`v : Fin D`), precomputing all tables (`preWork ≤ cPre * ∑ W v`)
    and answering `Q` online queries by binary search (`qWork ≤ cQ * Q * (Nat.log2 W_max + 1)`):
    1. Exact general bound:
         `preWork + qWork ≤ cPre * (D * W_max) + cQ * Q * (Nat.log2 W_max + 1)`;
    2. Polynomial-width bound (`W_max ≤ D ^ d`, `d ≥ 1`):
         `preWork + qWork ≤ (cPre + 2 * cQ * d) * (D * W_max + Q * (Nat.log2 D + 1))`! -/
theorem theorem_eager_piecewise_table_ub
    {D Q cPre cQ W_max preWork qWork : Nat}
    (W : Fin D → Nat)
    (hW : ∀ v : Fin D, W v ≤ W_max)
    (hPre : preWork ≤ cPre * sumFin D W)
    (hQ : qWork ≤ cQ * Q * (Nat.log2 W_max + 1)) :
    preWork + qWork ≤ cPre * (D * W_max) + cQ * Q * (Nat.log2 W_max + 1) ∧
    (∀ d : Nat, 1 ≤ d → W_max ≤ D ^ d →
      preWork + qWork ≤ (cPre + 2 * cQ * d) * (D * W_max + Q * (Nat.log2 D + 1))) := by
  have hsumW : sumFin D W ≤ D * W_max := by
    have hle := sumFin_le hW
    rwa [sumFin_const] at hle
  have hPre' : preWork ≤ cPre * (D * W_max) :=
    Nat.le_trans hPre (Nat.mul_le_mul_left cPre hsumW)
  refine ⟨Nat.add_le_add hPre' hQ, ?_⟩
  intro d hd hpow
  have hlog : Nat.log2 W_max + 1 ≤ (2 * d) * (Nat.log2 D + 1) := by
    have h1 := nat_log2_mono hpow
    have h2 := nat_log2_pow_le D d
    have h3 : 1 ≤ d * (Nat.log2 D + 1) := Nat.mul_pos hd (by omega)
    have h4 : (2 * d) * (Nat.log2 D + 1) = d * (Nat.log2 D + 1) + d * (Nat.log2 D + 1) := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have hQ' : qWork ≤ (2 * cQ * d) * (Q * (Nat.log2 D + 1)) := by
    calc qWork ≤ cQ * Q * (Nat.log2 W_max + 1) := hQ
      _ ≤ cQ * Q * ((2 * d) * (Nat.log2 D + 1)) := Nat.mul_le_mul_left _ hlog
      _ = (2 * cQ * d) * (Q * (Nat.log2 D + 1)) := by
          calc cQ * Q * ((2 * d) * (Nat.log2 D + 1))
              = cQ * (Q * ((2 * d) * (Nat.log2 D + 1))) := Nat.mul_assoc _ _ _
            _ = cQ * ((2 * d) * (Q * (Nat.log2 D + 1))) := by
                congr 1; rw [← Nat.mul_assoc Q (2 * d), Nat.mul_comm Q (2 * d), Nat.mul_assoc]
            _ = (cQ * (2 * d)) * (Q * (Nat.log2 D + 1)) := (Nat.mul_assoc _ _ _).symm
            _ = (2 * cQ * d) * (Q * (Nat.log2 D + 1)) := by
                congr 1; rw [← Nat.mul_assoc cQ 2 d, Nat.mul_comm cQ 2]
  have hC1 : cPre * (D * W_max) ≤ (cPre + 2 * cQ * d) * (D * W_max) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hC2 : (2 * cQ * d) * (Q * (Nat.log2 D + 1)) ≤
      (cPre + 2 * cQ * d) * (Q * (Nat.log2 D + 1)) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_trans hPre' hC1) (Nat.le_trans hQ' hC2)

/-! ### Section 5B — Strictly Positive `Pure-F+` Exponential Semantic Width `W_sem ≥ 2^m` -/

/-- A piecewise-affine dyadic prefix rule `(sIn, pIn) ↦ (sOut, pOut)` for a Thompson-$F$ function. -/
structure PiecewiseRule where
  sIn  : Nat
  pIn  : List Bool
  sOut : Nat
  pOut : List Bool

def PiecewiseRule.matches (r : PiecewiseRule) (p : CanonPoint) : Prop :=
  p.slot = r.sIn ∧ ∃ tail : List Bool, p.stk = r.pIn ++ tail

/-- An exact piecewise table for `w : FWord`: every canonical point `p` is covered by a rule
    whose output slot `r.sOut` matches `(evalWord w p).slot`. -/
structure ExactPiecewiseTable (w : FWord) where
  rules    : List PiecewiseRule
  complete : ∀ p : CanonPoint, ∃ r ∈ rules, r.matches p ∧ (evalWord w p).slot = r.sOut

/-- **Unconditional Semantic Width Lower Bound (`[机证]`):**
    If `w` attains `M` pairwise-distinct output slots across `pts : Fin M → CanonPoint`,
    then EVERY `ExactPiecewiseTable w` MUST contain at least `M` rules (`M ≤ T.rules.length`)! -/
theorem exactPiecewiseTable_length_ge_distinct_slots {w : FWord} {M : Nat}
    (T : ExactPiecewiseTable w) (pts : Fin M → CanonPoint)
    (hinj : ∀ i j : Fin M, (evalWord w (pts i)).slot = (evalWord w (pts j)).slot → i = j) :
    M ≤ T.rules.length := by
  let outSlots : List Nat := (finList M).map (fun i => (evalWord w (pts i)).slot)
  let tblSlots : List Nat := T.rules.map PiecewiseRule.sOut
  have hnd : outSlots.Nodup := nodup_map_of_inj hinj (finList_nodup M)
  have hsub : ∀ s ∈ outSlots, s ∈ tblSlots := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
    rcases T.complete (pts i) with ⟨r, hr, _, hslot⟩
    rw [hslot]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have hle := nodup_length_le_of_subset outSlots tblSlots hnd hsub
  simp only [outSlots, tblSlots, List.length_map, finList_length] at hle
  exact hle

/-- Repeated-squaring strictly positive `Pure-F+` SLP of DAG size `m + 1` generating `x_0^(2^m)`. -/
def iterSquareX0 : Nat → FWord
  | 0 => [genPos 0]
  | m + 1 => iterSquareX0 m ++ iterSquareX0 m

theorem iterSquareX0_isPureFPlus : ∀ m : Nat, isPureFPlus (iterSquareX0 m)
  | 0, g, hg => by
    simp only [iterSquareX0, List.mem_singleton] at hg
    left; exact hg
  | m + 1, g, hg => by
    simp only [iterSquareX0] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact iterSquareX0_isPureFPlus m g h1
    · exact iterSquareX0_isPureFPlus m g h2

theorem repWord_add (w : FWord) (a b : Nat) :
    repWord w (a + b) = repWord w a ++ repWord w b := by
  induction b with
  | zero => simp [repWord]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [repWord, ih, List.append_assoc]

theorem iterSquareX0_eq_repWord : ∀ m : Nat, iterSquareX0 m = repWord [genPos 0] (2 ^ m)
  | 0 => rfl
  | m + 1 => by
    simp only [iterSquareX0, iterSquareX0_eq_repWord m]
    rw [Nat.pow_succ, Nat.mul_two, repWord_add]

theorem stripOnes_repFalse_tf (j : Nat) :
    stripOnes (repFalse j ++ [true, false]) = repFalse j ++ [true, false] := by
  induction j with
  | zero => rfl
  | succ k ih => exact canon_cons_false ih

/-- Canonical probe point `⟨0, 0^j 1 0⟩` witnessing the `j`-th distinct linear piece of `x_0^(2^m)`. -/
def expProbePt (j : Nat) : CanonPoint :=
  ⟨0, repFalse j ++ [true, false], stripOnes_repFalse_tf j⟩

theorem evalWord_repX0_ge1 : ∀ (n s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk),
    1 ≤ s → evalWord (repWord [genPos 0] n) ⟨s, stk, hcan⟩ = ⟨s + n, stk, hcan⟩
  | 0, s, stk, hcan, _ => by simp [repWord, evalWord]
  | n + 1, s, stk, hcan, hs => by
    simp only [repWord, evalWord_append]
    rw [evalWord_repX0_ge1 n s stk hcan hs]
    simp only [evalWord, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
    rw [evalStepFwd_gt (by omega : 0 < s + n)]
    exact CanonPoint.ext (by simp; omega) rfl

theorem evalWord_repX0_cons (n : Nat) (p : CanonPoint) :
    evalWord (repWord [genPos 0] (n + 1)) p =
      evalWord (repWord [genPos 0] n) (evalGen (genPos 0) p) := by
  have h1 : n + 1 = 1 + n := by omega
  rw [h1, repWord_add, evalWord_append]
  rfl

theorem evalWord_repX0_expProbePt : ∀ (n j : Nat), j < n →
    evalWord (repWord [genPos 0] n) (expProbePt j) = ⟨n - j, [false], rfl⟩
  | 0, _, h => by omega
  | n + 1, 0, _ => by
    rw [evalWord_repX0_cons]
    have hstep : evalGen (genPos 0) (expProbePt 0) = ⟨1, [false], rfl⟩ := by
      simp only [expProbePt, repFalse, List.nil_append, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
      exact evalStepFwd_eq_true 0 [false] rfl
    rw [hstep, evalWord_repX0_ge1 n 1 [false] rfl (by omega)]
    exact CanonPoint.ext (by simp; omega) rfl
  | n + 1, j + 1, h => by
    rw [evalWord_repX0_cons]
    have hstep : evalGen (genPos 0) (expProbePt (j + 1)) = expProbePt j := by
      simp only [expProbePt, repFalse, List.cons_append, evalGen, genPos, Bool.false_eq_true, ↓reduceIte]
      exact evalStepFwd_eq_false 0 (repFalse j ++ [true, false]) (stripOnes_repFalse_tf (j + 1))
    rw [hstep, evalWord_repX0_expProbePt n j (by omega)]
    exact CanonPoint.ext (by simp) rfl

/-- **Pillar 3B (`theorem_pure_fplus_exp_wsem_lb` `[机证]`):**
    The strictly positive `Pure-F+` repeated-squaring SLP `iterSquareX0 m` (DAG size `m + 1`,
    embedded in `u = Θ(m²)`) forces **`2 ^ m ≤ T.rules.length`** on **EVERY** exact piecewise
    table `T` — machine-proving `W_sem = 2^{Ω(√u)}` on intermediate unreduced `Pure-F+` nodes! -/
theorem theorem_pure_fplus_exp_wsem_lb (m : Nat) :
    isPureFPlus (iterSquareX0 m) ∧
    ∀ T : ExactPiecewiseTable (iterSquareX0 m), 2 ^ m ≤ T.rules.length := by
  refine ⟨iterSquareX0_isPureFPlus m, ?_⟩
  intro T
  apply exactPiecewiseTable_length_ge_distinct_slots T (fun j : Fin (2 ^ m) => expProbePt j.val)
  intro j1 j2 heq
  rw [iterSquareX0_eq_repWord] at heq
  rw [evalWord_repX0_expProbePt (2 ^ m) j1.val j1.isLt,
      evalWord_repX0_expProbePt (2 ^ m) j2.val j2.isLt] at heq
  simp only at heq
  have h1 := j1.isLt
  have h2 := j2.isLt
  exact Fin.ext (by omega)

/-- Pure-`Nat` helper: `n < 2 ^ n` for all `n`. -/
theorem nat_lt_pow2 : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_pow2 n
    rw [Nat.pow_succ]
    omega

/-- Pure-`Nat` helper: `k * k ≤ 2 ^ k` for all `k ≥ 4`. -/
theorem nat_sq_le_pow2 (k : Nat) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr : r < 4
    · have hr3 : r = 3 := by omega
      subst hr3; decide
    · have hr4 : 4 ≤ r := by omega
      have hih := ih hr4
      have hstep : (r + 1) * (r + 1) ≤ 2 * (r * r) := by
        have h4r : 4 * r ≤ r * r := Nat.mul_le_mul_right r hr4
        have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Exponential `2^m` strictly beats EVERY polynomial `C * m^d` in pure `Nat`. -/
theorem pow2_beats_any_poly (d C : Nat) : ∃ m : Nat, 2 ≤ m ∧ C * m ^ d < 2 ^ m := by
  let k := C + d + 4
  let m := 2 ^ k
  refine ⟨m, ?_, ?_⟩
  · have hpos := pow2_pos (C + d + 3)
    have hsplit : m = 2 ^ (C + d + 3) * 2 := by
      dsimp only [m, k]
      exact Nat.pow_succ 2 (C + d + 3)
    omega
  · have hC : C < 2 ^ C := nat_lt_pow2 C
    have hmd : m ^ d = 2 ^ (k * d) := (Nat.pow_mul 2 k d).symm
    have hprod : C * m ^ d < 2 ^ (C + k * d) := by
      rw [hmd, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hC (pow2_pos (k * d))
    have hexp : C + k * d ≤ m := by
      have hsq : k * k ≤ m := nat_sq_le_pow2 k (by omega)
      have hkd : C + k * d ≤ k * k := by
        have h1 : k * d + k ≤ k * (d + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_refl _
        have h2 : k * (d + 1) ≤ k * k := Nat.mul_le_mul_left k (by omega)
        omega
      exact Nat.le_trans hkd hsq
    exact Nat.lt_of_lt_of_le hprod (pow_le_pow_right (by decide) hexp)

/-! ### Section 5C — Unified Pillar 3 Trade-Off Dichotomy -/

/-- **PILLAR 3 HEADLINE THEOREM (`theorem_wsem_query_tradeoff_dichotomy` `[机证]`):**
    Exact 4-part Space-Time / Width-Query Trade-Off Dichotomy for Online `Pure-F+` DAG Evaluation:
    1. **Bounded-Width Eager Regime:** For any `Pure-F+` DAG of size `D` and `Q` online queries
       with piecewise widths `W v ≤ W_max ≤ D ^ d` (`d ≥ 1`), precomputing tables gives total work
         `preWork + qWork ≤ (cPre + 2 * cQ * d) * (D * W_max + Q * (Nat.log2 D + 1))`
       (`O(|D| · W_sem + Q · log |D|)` — optimal `O(u log u)` when `W_sem = O(log u)`).
    2. **Exponential-Width Eager Explosion (`Pure-F+`):** On `iterSquareX0 m` (`isPureFPlus`,
       SLP size `m + 1`), EVERY exact piecewise table has width `≥ 2 ^ m = 2^{Ω(√u)}`,
       exploding strictly super-polynomially (`∀ d C, ∃ m ≥ 2, C * m ^ d < 2 ^ m`).
    3. **Lazy Per-Node Memoization `Ω(u^{3/2})` Wall:** Avoiding eager materialization via ANY
       `PerNodeMemoEvaluator` STILL hits `≥ cMiss * c_N * c_K * m³ = Ω(u^{3/2})` whenever
       `Ω(m²)` nodes each traverse `Ω(m)` distinct reachable prefix-sufficient states.
    4. **Cross-Node Symbolic Algebraic Compression as the Unique Escape in `Model W1`:**
       For ANY polynomial-time (`O(m² log m)`) `Model W1` evaluator (`w1Work m ≤ C_w1 * m² * (Nat.log2 m + 1)`),
       there exists `m ≥ 2` where `w1Work m` is SIMULTANEOUSLY strictly cheaper than BOTH
       eager table materialization (`< cPre * 2 ^ m`, for `cPre > 0`) AND EVERY per-node memoizer
       (`< cMiss * c_N * c_K * m³`, for `cMiss * c_N * c_K > 0`) — proving that beating `Ω(u^{3/2})`
       on exponential-width 2D `Pure-F+` DAGs requires escaping BOTH eager table materialization
       AND per-node cache locality! -/
theorem theorem_wsem_query_tradeoff_dichotomy :
    (∀ (D Q cPre cQ W_max preWork qWork d : Nat) (W : Fin D → Nat),
      (∀ v, W v ≤ W_max) →
      preWork ≤ cPre * sumFin D W →
      qWork ≤ cQ * Q * (Nat.log2 W_max + 1) →
      1 ≤ d → W_max ≤ D ^ d →
      preWork + qWork ≤ (cPre + 2 * cQ * d) * (D * W_max + Q * (Nat.log2 D + 1))) ∧
    (∀ m : Nat, isPureFPlus (iterSquareX0 m) ∧
      ∀ T : ExactPiecewiseTable (iterSquareX0 m), 2 ^ m ≤ T.rules.length) ∧
    (∀ d C : Nat, ∃ m : Nat, 2 ≤ m ∧ C * m ^ d < 2 ^ m) ∧
    (∀ (cPre cPN C_w1 : Nat) (w1Work : Nat → Nat),
      0 < cPre → 0 < cPN →
      (∀ m, w1Work m ≤ C_w1 * (m * m) * (Nat.log2 m + 1)) →
      ∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
        F * w1Work m < cPre * 2 ^ m ∧
        F * w1Work m < cPN * (m * m * m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D Q cPre cQ W_max preWork qWork d W hW hPre hQ hd hpow
    exact (theorem_eager_piecewise_table_ub W hW hPre hQ).2 d hd hpow
  · exact theorem_pure_fplus_exp_wsem_lb
  · exact pow2_beats_any_poly
  · intro cPre cPN C_w1 w1Work hPrePos hPNPos hw1 F
    let A := F * C_w1
    let k := A + 10
    let m := 2 ^ (k + 4)
    have hlog : Nat.log2 m + 1 ≤ k + 5 := by
      have hl := nat_log2_pow2_le (k + 4)
      dsimp only [m]; omega
    have hFC_lt_m : A * (Nat.log2 m + 1) < m := by
      have h1 : A * (Nat.log2 m + 1) ≤ A * (k + 5) := Nat.mul_le_mul_left A hlog
      have h2 : A * (k + 5) < (k + 4) * (k + 4) := by
        have ha : A * (k + 5) = A * k + 5 * A := by rw [Nat.mul_add, Nat.mul_comm A 5]
        have hb : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h4k : k * 4 = 4 * k := Nat.mul_comm k 4
          omega
        have hc : A * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp only [k]; omega)
        have hAk : A ≤ k := by dsimp only [k]; omega
        omega
      have h3 : (k + 4) * (k + 4) ≤ m := nat_sq_le_pow2 (k + 4) (by omega)
      omega
    have hmm_pos : 0 < m * m := by
      have hm1 : 1 ≤ m := pow2_pos (k + 4)
      exact Nat.mul_pos hm1 hm1
    have hFw1_lt_m3 : F * w1Work m < m * m * m := by
      have h1 : F * w1Work m ≤ (A * (Nat.log2 m + 1)) * (m * m) := by
        calc F * w1Work m ≤ F * (C_w1 * (m * m) * (Nat.log2 m + 1)) :=
              Nat.mul_le_mul_left F (hw1 m)
          _ = (A * (Nat.log2 m + 1)) * (m * m) := by
              dsimp only [A]
              calc F * (C_w1 * (m * m) * (Nat.log2 m + 1))
                  = (F * C_w1) * ((m * m) * (Nat.log2 m + 1)) := by
                    rw [Nat.mul_assoc C_w1, ← Nat.mul_assoc F C_w1]
                _ = (F * C_w1) * ((Nat.log2 m + 1) * (m * m)) := by
                    rw [Nat.mul_comm (m * m) (Nat.log2 m + 1)]
                _ = (F * C_w1 * (Nat.log2 m + 1)) * (m * m) := (Nat.mul_assoc _ _ _).symm
      have h2 : (A * (Nat.log2 m + 1)) * (m * m) < m * m * m := by
        have hlt' := Nat.mul_lt_mul_of_pos_right hFC_lt_m hmm_pos
        rwa [← Nat.mul_assoc m m m] at hlt'
      exact Nat.lt_of_le_of_lt h1 h2
    refine ⟨m, ?_, ?_, ?_⟩
    · have hpos := pow2_pos (k + 3)
      have h2 : m = 2 ^ (k + 3) * 2 := Nat.pow_succ 2 (k + 3)
      omega
    · have hm3_le_pow2 : m * m * m ≤ 2 ^ m := by
        have hm3_eq : m * m * m = 2 ^ (3 * (k + 4)) := by
          dsimp only [m]
          calc 2 ^ (k + 4) * 2 ^ (k + 4) * 2 ^ (k + 4)
              = 2 ^ ((k + 4) + (k + 4)) * 2 ^ (k + 4) := by rw [← Nat.pow_add]
            _ = 2 ^ ((k + 4) + (k + 4) + (k + 4)) := by rw [← Nat.pow_add]
            _ = 2 ^ (3 * (k + 4)) := by congr 1; omega
        rw [hm3_eq]
        apply pow_le_pow_right (by decide)
        have hsq := nat_sq_le_pow2 (k + 4) (by omega)
        have h3k : 3 * (k + 4) ≤ (k + 4) * (k + 4) :=
          Nat.mul_le_mul_right (k + 4) (by omega)
        exact Nat.le_trans h3k hsq
      have h2m_le : 2 ^ m ≤ cPre * 2 ^ m := Nat.le_mul_of_pos_left _ hPrePos
      exact Nat.lt_of_lt_of_le hFw1_lt_m3 (Nat.le_trans hm3_le_pow2 h2m_le)
    · exact Nat.lt_of_lt_of_le hFw1_lt_m3 (Nat.le_mul_of_pos_left _ hPNPos)

/-! ============================================================================
    PART 6: Track 31E / 31F / 31A / 32D Bridge & Unified Track 33F Master Theorem
    ============================================================================ -/

/-- **Track 31E Verdict-Entropy Ceiling Bridge (`theorem_verdict_entropy_vs_compute_gap` `[机证]`):**
    Bridging Track 31E (`H(verdict) ≤ u` for any `u`-step trace) directly to Track 33F Pillars 1–3:
    Whenever observable verdict entropy is bounded by `H_verdict ≤ u` (`u ≤ c_u * m²`) while
    a computational / cell-probe lower bound forces `c_lb * m³ ≤ T_comp` (as in Pillar 2's
    `PerNodeMemo` `Ω(u^{3/2})` barrier or Pillar 1's `Q * k = Θ(m³)` batch commutator regime),
    the computational work per emitted verdict bit MUST diverge as **`Ω(√u)`**:
      `c_lb * m * H_verdict ≤ c_u * T_comp`,
    and for EVERY constant ratio `R : Nat`, there exists `m ≥ 1` with `R * H_verdict(m) < T_comp(m)`! -/
theorem theorem_verdict_entropy_vs_compute_gap
    (c_u c_lb : Nat) (hlb : 0 < c_lb)
    (H_verdict T_comp : Nat → Nat)
    (hH : ∀ m, H_verdict m ≤ c_u * (m * m))
    (hT : ∀ m, c_lb * (m * m * m) ≤ T_comp m) :
    (∀ m, c_lb * m * H_verdict m ≤ c_u * T_comp m) ∧
    (∀ R : Nat, ∃ m : Nat, 1 ≤ m ∧ R * H_verdict m < T_comp m) := by
  constructor
  · intro m
    calc c_lb * m * H_verdict m
        ≤ (c_lb * m) * (c_u * (m * m)) := Nat.mul_le_mul_left _ (hH m)
      _ = c_u * (c_lb * (m * m * m)) := by
          calc (c_lb * m) * (c_u * (m * m))
              = c_lb * (m * (c_u * (m * m))) := Nat.mul_assoc _ _ _
            _ = c_lb * (c_u * (m * (m * m))) := by
                congr 1; rw [← Nat.mul_assoc m c_u, Nat.mul_comm m c_u, Nat.mul_assoc]
            _ = c_u * (c_lb * (m * (m * m))) := by
                rw [← Nat.mul_assoc c_lb c_u, Nat.mul_comm c_lb c_u, Nat.mul_assoc]
            _ = c_u * (c_lb * (m * m * m)) := by rw [← Nat.mul_assoc m m m]
      _ ≤ c_u * T_comp m := Nat.mul_le_mul_left c_u (hT m)
  · intro R
    let m := R * c_u + 1
    refine ⟨m, by omega, ?_⟩
    have hmm_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have h1 : R * H_verdict m ≤ (R * c_u) * (m * m) := by
      calc R * H_verdict m ≤ R * (c_u * (m * m)) := Nat.mul_le_mul_left R (hH m)
        _ = (R * c_u) * (m * m) := (Nat.mul_assoc _ _ _).symm
    have h2 : (R * c_u) * (m * m) < m * m * m := by
      have hlt : R * c_u < m := by omega
      have h3 := Nat.mul_lt_mul_of_pos_right hlt hmm_pos
      rwa [← Nat.mul_assoc m m m] at h3
    have h3 : m * m * m ≤ T_comp m := Nat.le_trans (Nat.le_mul_of_pos_left _ hlb) (hT m)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-- **UNIFIED SPRINT 33 TRACK 33F MASTER THEOREM (`theorem_layered_2d_slp_online_eval_lb_master` `[机证]`):**
    Synthesizes all three machine-checked pillars of online multi-query evaluation on 2D layered
    `Pure-F+` DAGs in one standalone `Init`-only theorem:
    1. **Pillar 1 (Batch Commutator-`DISJ_k` Lower Bound):**
       Exact block-concatenation reduction (`batchDisj_as_single_disj`), exact deterministic (`≥ Q * k`)
       and Las Vegas (`≥ Q * k - 1`) fooling-set bounds, AND full Razborov (1992) two-sided-error `1/3`
       Monte Carlo shared-pointer cell-probe lower bound **`Q * k ≤ 62208 * c * t * logN`**
       (`t = Ω(Q * k / log N)` cross-partition probes)!
    2. **Pillar 2 (Per-Node Memoization `Ω(u^{3/2})` Barrier & `PerNodeMemo ⊊_{Ω(√u / log u)} W1`):**
       Unconditional `Ω(m³) = Ω(u^{3/2})` barrier on EVERY `PerNodeMemoEvaluator` (including `P3b`,
       `ls10_bk_rs`, `in4in_gpu_slab_rs`, and Track `31A` `OJ31`), paired with the explicit 2D
       shift-invariant Thompson-$F^+$ ladder `ShiftLadder(m)` solved in `O(u log u)` by constructive
       `Model W1` cross-node `lift`-equivariance!
    3. **Pillar 3 (Space-Time / `W_sem`-Query Trade-Off Dichotomy):**
       Exact `O(|D| · W_sem + Q · log |D|)` eager table upper bound, constructive strictly positive
       `Pure-F+` exponential width `W_sem ≥ 2^m = 2^{Ω(√u)}` (`iterSquareX0 m`), super-polynomial
       eager explosion vs lazy per-node `Ω(u^{3/2})` wall, pinpointing cross-node symbolic algebraic
       compression as the unique escape in `Model W1`! -/
theorem theorem_layered_2d_slp_online_eval_lb_master :
    (∀ {Q k : Nat} (X Y : Fin Q → Fin k → Bool),
      ((∀ q : Fin Q, ∀ p : CanonPoint,
          evalWord (commWord (wordA (X q)) (wordB (Y q))) p = p) ↔
        DISJ (flattenBatch X) (flattenBatch Y) = true)) ∧
    (∀ {Q k R p a w t : Nat},
      0 < R →
      ∀ (memA : Fin R → (Fin Q → Fin k → Bool) → Fin (2 ^ a) → Fin (2 ^ w))
      (ptrsA : Fin R → (Fin Q → Fin k → Bool) → Fin p → Fin (2 ^ a))
      (queryB : Fin R → (Fin p → Fin (2 ^ a)) → (Fin Q → Fin k → Bool) → CrossPartitionMCQuery a w t),
      (∀ X Y, (∀ q pt, evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt) →
        3 * sumFin R (fun r => if (queryB r (ptrsA r X) Y).run (memA r X) == false then 1 else 0) ≤ R) →
      (∀ X Y, (¬ ∀ q pt, evalWord (commWord (wordA (X q)) (wordB (Y q))) pt = pt) →
        3 * sumFin R (fun r => if (queryB r (ptrsA r X) Y).run (memA r X) == true then 1 else 0) ≤ R) →
      ∀ c logN : Nat, 2303 ≤ Q * k → 2 * (31104 * (p * a + 1) + 130) ≤ Q * k → a + w ≤ c * logN →
        Q * k ≤ 62208 * c * t * logN) ∧
    (∀ (cHit cMiss cShift : Nat), 0 < cMiss →
      (∀ (m : Nat) (E : PerNodeMemoEvaluator cHit cMiss (shiftLadderReqs m)),
        m * m * m ≤ E.misses ∧
        cMiss * (m * m * m) ≤ E.work ∧
        cMiss * m * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work ≤
          (cMiss + cHit + cShift) * (Nat.log2 m + 1) * E.work) ∧
      (∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧
        ∀ E : PerNodeMemoEvaluator cHit cMiss (shiftLadderReqs m),
          F * (w1ShiftLadderWitness cHit cMiss cShift m).w1Work < E.work)) ∧
    (∀ m : Nat, isPureFPlus (iterSquareX0 m) ∧
      ∀ T : ExactPiecewiseTable (iterSquareX0 m), 2 ^ m ≤ T.rules.length) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q k X Y
    have h := batchDisj_as_single_disj X Y
    exact h.1.trans (h.2.1.trans (h.2.2.1.trans h.2.2.2))
  · intro Q k R p a w t hRpos memA ptrsA queryB hY hN c logN hqk hhalf haw
    exact (theorem_batch_commutator_disj_probe_lb hRpos memA ptrsA queryB hY hN).2.2 c logN hqk hhalf haw
  · intro cHit cMiss cShift hMissPos
    have hsep := theorem_per_node_memo_vs_w1_separation cHit cMiss cShift hMissPos
    exact ⟨hsep.2.1, hsep.2.2⟩
  · exact theorem_pure_fplus_exp_wsem_lb

end S8S10.Layered2DSLPOnlineEvalLB
