/-!
Sprint 45 — Track 45D:
Arithmetic Tensor Geometry (`atg_main.tex` §1.2, §17, §18) Applied to
Multi-Party Fan Duplication, Two-Phase Matrix-Product BK Circuits,
and Finite `F_2` Abelian Direction-Code Collapse.

Standalone `Init`-only Lean `4.24.0` formalization:
  - 0 imports, 0 warnings, 0 stdout, 0 custom postulates.
  - All ATG planar / Gaussian-cut spectral laws are cleanly packaged inside
    `structure PlanarSpectralSystem` and `structure GaussianCodeSpectralSystem`,
    so every theorem depending on ATG laws is strictly conditional on those
    structures (`[机证-条件于ATG公理]`), while all finite tensor rank, `F_2` code,
    Forney-Trott cut-rank, collapse-cascade, and §17 algebraic theorems are
    100% unconditional (`[机证]`).

Four Core Pillars:
  1. `theorem_2d_triangle_3way_fan_beats_all_bipartite_cuts` (ATG §1.2):
     On unit equilateral triangle `{O, P1, P2}` (`Δ = 3/2`), concrete 3-way fan copy
     `Y_diag d` and concrete Coppersmith-Winograd pairwise-wire sum `U_CW d` have
     IDENTICAL bipartite cut rank `d` across all 3 cuts (unconditional), YET for
     every `S : PlanarSpectralSystem` and every `d ≥ 25` (and with explicit
     unbounded gap `(1/2) log2 d - (3/2) log2 3 → ∞` for `d ≥ 28`), `H(U) < H(Y)`.
  2. `theorem_abelian_direction_code_cut_rank_and_collapse` (ATG §18, unconditional):
     Over finite `F_2`-linear / affine direction codes `D = b* + C ≤ F_2^c`:
       (a) Exact Forney-Trott cut-rank identity `r_{T_C}(S) * |C| = |π_S C| * |π_{S^c} C|`,
           exact matrix rank of the flattening `M_{T_C, S}`, and affine coset invariance;
       (b) Rank-1 determination equivalence: pending PN `f` is determined on `D`
           iff its 2-point graph tensor cut rank `|f(D)| = 1`;
       (c) Adaptive collapse law: fixing 1 linear functional `ℓ(b) = v` (`ℓ ∉ C^⊥`)
           halves `|C|` (`2 * |C'| = |C|`) and simultaneously collapses ALL pending
           PNs in `span(C^⊥ ∪ {ℓ})` from rank 2 to rank 1;
       (d) Explicit `cdd102` 26-cell step-182 witness (5 pending PNs collapsing simultaneously).
  3. `theorem_atg_segment_extrusion_and_gaussian_cut_monotone` (ATG §18):
     Exact 3-way cut-rank trichotomy under adding an independent linear constraint,
     explicit parity-entanglement counterexample without a state vertex (`F_2^2`),
     unconditional cut-rank monotonicity for BK state-observer codes and single-site
     resolutions, and strict `≥ k · ‖v‖` bit decrease of segment-extrusion spectral price.
  4. `theorem_two_phase_matrix_bk_spectral_gap` (ATG §17, Lemma B1, unconditional):
     Exact rational detour-vs-chord identity for controller `D`, exact algebraic
     excess identity (lines 6713-6718), constructive `(δ, c)` witness proving
     `(w - L) / η^2 ≥ (81 / (4096 * K2 * (1 + M))) * n_D > 0`, and Phase-B-alone gap.
-/

namespace S8S10.ATGMultiCutAndCodeBK

/-! ## Part 0: Ordered Field, Logarithmic Scale, and Finite Sum Helpers -/

structure OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff : ∀ a b, lt a b ↔ (le a b ∧ a ≠ b)
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one

namespace OrderedField

variable {K : Type} (F : OrderedField K)

def sub (a b : K) : K := F.add a (F.neg b)
def div (a b : K) : K := F.mul a (F.inv b)

def ofNat : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def ofInt : Int → K
  | Int.ofNat n => F.ofNat n
  | Int.negSucc n => F.neg (F.ofNat (n + 1))

def npow : K → Nat → K
  | _, 0 => F.one
  | a, n + 1 => F.mul (npow a n) a

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : F.add c a = F.add c b) : a = b := by
  have h1 := congrArg (F.add (F.neg c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact F.add_left_cancel h

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_zero : F.neg F.zero = F.zero := by
  have h : F.add (F.neg F.zero) F.zero = F.add F.zero F.zero := by
    rw [F.add_left_neg, F.zero_add]
  exact F.add_right_cancel h

theorem neg_neg (a : K) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_right_neg, F.add_left_neg]
  exact F.add_left_cancel h

theorem neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.neg (F.add a b)) =
           F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
    rw [F.add_right_neg]
    have h1 : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) =
              F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
      rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a),
          F.add_assoc (F.neg a), ← F.add_assoc]
    rw [h1, F.add_right_neg, F.add_right_neg, F.zero_add]
  exact F.add_left_cancel h

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_right_neg, F.mul_zero, F.add_right_neg]
  exact F.add_left_cancel h

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [F.neg_mul, F.mul_neg, F.neg_neg]

theorem sub_self (a : K) : F.sub a a = F.zero := F.add_right_neg a

theorem sub_add_cancel (a b : K) : F.add (F.sub a b) b = a := by
  simp only [sub]
  rw [F.add_assoc, F.add_left_neg, F.add_zero]

theorem add_sub_cancel (a b : K) : F.sub (F.add a b) b = a := by
  simp only [sub]
  rw [F.add_assoc, F.add_right_neg, F.add_zero]

theorem sub_zero (a : K) : F.sub a F.zero = a := by
  simp only [sub, F.neg_zero, F.add_zero]

theorem mul_sub (a b c : K) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  simp only [sub, F.left_distrib, F.mul_neg]

theorem sub_mul (a b c : K) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  simp only [sub, F.right_distrib, F.neg_mul]

theorem le_of_lt {a b : K} (h : F.lt a b) : F.le a b := (F.lt_iff a b).mp h |>.1

theorem ne_of_lt {a b : K} (h : F.lt a b) : a ≠ b := (F.lt_iff a b).mp h |>.2

theorem ne_of_gt {a b : K} (h : F.lt a b) : b ≠ a := fun heq => F.ne_of_lt h heq.symm

theorem lt_irrefl (a : K) : ¬ F.lt a a := fun h => F.ne_of_lt h rfl

theorem lt_of_lt_of_le {a b c : K} (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  rw [F.lt_iff] at hab ⊢
  refine ⟨F.le_trans a b c hab.1 hbc, ?_⟩
  intro heq
  subst heq
  exact hab.2 (F.le_antisymm a b hab.1 hbc)

theorem lt_of_le_of_lt {a b c : K} (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  rw [F.lt_iff] at hbc ⊢
  refine ⟨F.le_trans a b c hab hbc.1, ?_⟩
  intro heq
  subst heq
  exact hbc.2 (F.le_antisymm b a hbc.1 hab)

theorem lt_trans {a b c : K} (hab : F.lt a b) (hbc : F.lt b c) : F.lt a c :=
  F.lt_of_lt_of_le hab (F.le_of_lt hbc)

theorem add_le_add_right {a b : K} (c : K) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (F.add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem add_lt_add_left {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add c a) (F.add c b) := by
  rw [F.lt_iff] at h ⊢
  refine ⟨F.add_le_add_left a b c h.1, ?_⟩
  intro heq
  exact h.2 (F.add_left_cancel heq)

theorem add_lt_add_right {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left c h

theorem add_lt_add {a b c d : K} (h1 : F.lt a b) (h2 : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  F.lt_trans (F.add_lt_add_right c h1) (F.add_lt_add_left b h2)

theorem sub_nonneg_iff {a b : K} : F.le F.zero (F.sub b a) ↔ F.le a b := by
  constructor
  · intro h
    have h1 := F.add_le_add_right a h
    rw [F.zero_add, F.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := F.add_le_add_right (F.neg a) h
    rw [F.add_right_neg] at h1
    exact h1

theorem sub_pos_iff {a b : K} : F.lt F.zero (F.sub b a) ↔ F.lt a b := by
  constructor
  · intro h
    have h1 := F.add_lt_add_right a h
    rw [F.zero_add, F.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := F.add_lt_add_right (F.neg a) h
    rw [F.add_right_neg] at h1
    exact h1

theorem neg_le_neg {a b : K} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [F.add_left_neg] at h1
  have h2 := F.add_le_add_right (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_right_neg, F.add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : K} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have h1 := F.neg_le_neg h
  rw [F.neg_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  have hsub : F.le F.zero (F.sub b a) := (F.sub_nonneg_iff).mpr hab
  have hm := F.mul_nonneg c (F.sub b a) hc hsub
  rw [F.mul_sub] at hm
  exact (F.sub_nonneg_iff).mp hm

theorem mul_le_mul_of_nonneg_right {a b c : K} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left hc hab

theorem mul_le_mul {a b c d : K} (hac : F.le a c) (hbd : F.le b d)
    (hb : F.le F.zero b) (hc : F.le F.zero c) :
    F.le (F.mul a b) (F.mul c d) :=
  F.le_trans _ _ _ (F.mul_le_mul_of_nonneg_right hb hac) (F.mul_le_mul_of_nonneg_left hc hbd)

theorem mul_pos {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.mul a b) := by
  rw [F.lt_iff]
  refine ⟨F.mul_nonneg a b (F.le_of_lt ha) (F.le_of_lt hb), ?_⟩
  intro hzero
  have ha_ne : a ≠ F.zero := F.ne_of_gt ha
  have h1 := congrArg (F.mul (F.inv a)) hzero
  rw [F.mul_zero, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha_ne,
      F.one_mul] at h1
  exact F.ne_of_lt hb h1

theorem mul_lt_mul_of_pos_left {a b c : K} (hc : F.lt F.zero c) (hab : F.lt a b) :
    F.lt (F.mul c a) (F.mul c b) := by
  have hsub : F.lt F.zero (F.sub b a) := (F.sub_pos_iff).mpr hab
  have hm := F.mul_pos hc hsub
  rw [F.mul_sub] at hm
  exact (F.sub_pos_iff).mp hm

theorem mul_lt_mul_of_pos_right {a b c : K} (hc : F.lt F.zero c) (hab : F.lt a b) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_lt_mul_of_pos_left hc hab

theorem inv_pos {a : K} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  cases F.le_total (F.inv a) F.zero with
  | inl hle =>
    have hneg : F.le F.zero (F.neg (F.inv a)) := F.neg_nonneg_of_nonpos hle
    have hm := F.mul_nonneg a (F.neg (F.inv a)) (F.le_of_lt ha) hneg
    rw [F.mul_neg, F.mul_inv_cancel a (F.ne_of_gt ha)] at hm
    have h1 := F.add_le_add_right F.one hm
    rw [F.zero_add, F.add_left_neg] at h1
    exact False.elim ((F.lt_irrefl F.zero) (F.lt_of_lt_of_le F.zero_lt_one h1))
  | inr hge =>
    rw [F.lt_iff]
    refine ⟨hge, ?_⟩
    intro heq
    have h1 := F.mul_inv_cancel a (F.ne_of_gt ha)
    rw [← heq, F.mul_zero] at h1
    exact F.ne_of_lt F.zero_lt_one h1

theorem div_pos {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.div a b) :=
  F.mul_pos ha (F.inv_pos hb)

theorem div_mul_cancel {a b : K} (hb : b ≠ F.zero) : F.mul (F.div a b) b = a := by
  simp only [div]
  rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb, F.mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ F.zero) : F.div (F.mul a b) b = a := by
  simp only [div]
  rw [F.mul_assoc, F.mul_inv_cancel b hb, F.mul_one]

theorem div_le_div_of_pos_right {a b c : K} (hc : F.lt F.zero c) (hab : F.le a b) :
    F.le (F.div a c) (F.div b c) :=
  F.mul_le_mul_of_nonneg_right (F.le_of_lt (F.inv_pos hc)) hab

theorem le_div_iff_mul_le {a b c : K} (hc : F.lt F.zero c) :
    F.le a (F.div b c) ↔ F.le (F.mul a c) b := by
  constructor
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right (F.le_of_lt hc) h
    rw [F.div_mul_cancel (F.ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := F.div_le_div_of_pos_right hc h
    rw [F.mul_div_cancel (F.ne_of_gt hc)] at h1
    exact h1

theorem div_le_iff_le_mul {a b c : K} (hc : F.lt F.zero c) :
    F.le (F.div a c) b ↔ F.le a (F.mul b c) := by
  constructor
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right (F.le_of_lt hc) h
    rw [F.div_mul_cancel (F.ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := F.div_le_div_of_pos_right hc h
    rw [F.mul_div_cancel (F.ne_of_gt hc)] at h1
    exact h1

theorem ofNat_zero : F.ofNat 0 = F.zero := rfl

theorem ofNat_one : F.ofNat 1 = F.one := by
  simp [ofNat, F.zero_add]

theorem ofNat_succ (n : Nat) : F.ofNat (n + 1) = F.add (F.ofNat n) F.one := rfl

theorem ofNat_add (m n : Nat) : F.ofNat (m + n) = F.add (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, ofNat_succ, ih, ofNat_succ, F.add_assoc]

theorem ofNat_mul (m n : Nat) : F.ofNat (m * n) = F.mul (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, F.ofNat_add, ih, ofNat_succ, F.left_distrib, F.mul_one]

theorem ofNat_nonneg (n : Nat) : F.le F.zero (F.ofNat n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ k ih =>
    rw [ofNat_succ]
    have h1 := F.add_le_add ih (F.le_of_lt F.zero_lt_one)
    rw [F.zero_add] at h1
    exact h1

theorem ofNat_pos {n : Nat} (hn : 1 ≤ n) : F.lt F.zero (F.ofNat n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [ofNat_succ]
    have h0 := F.ofNat_nonneg k
    have h1 := F.add_le_add_right F.one h0
    rw [F.zero_add] at h1
    exact F.lt_of_lt_of_le F.zero_lt_one h1

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : F.lt (F.ofNat m) (F.ofNat n) := by
  have hk : n = m + (n - m) := by omega
  have hpos : 1 ≤ n - m := by omega
  rw [hk, F.ofNat_add]
  have hp := F.ofNat_pos hpos
  have h2 := F.add_lt_add_left (F.ofNat m) hp
  rw [F.add_zero] at h2
  exact h2

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : F.le (F.ofNat m) (F.ofNat n) := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => subst heq; exact F.le_refl _
  | inr hlt => exact F.le_of_lt (F.ofNat_lt_ofNat hlt)

theorem npow_zero (a : K) : F.npow a 0 = F.one := rfl

theorem npow_succ (a : K) (n : Nat) : F.npow a (n + 1) = F.mul (F.npow a n) a := rfl

theorem npow_one (a : K) : F.npow a 1 = a := by
  simp [npow, F.one_mul]

theorem npow_two (a : K) : F.npow a 2 = F.mul a a := by
  simp [npow, F.one_mul]

theorem npow_three (a : K) : F.npow a 3 = F.mul (F.mul a a) a := by
  simp [npow, F.one_mul]

theorem npow_mul_distrib (a b : K) (n : Nat) :
    F.npow (F.mul a b) n = F.mul (F.npow a n) (F.npow b n) := by
  induction n with
  | zero => simp [npow, F.one_mul]
  | succ k ih =>
    rw [npow_succ, ih, npow_succ, npow_succ]
    rw [F.mul_assoc (F.npow a k), ← F.mul_assoc (F.npow b k) a b,
        F.mul_comm (F.npow b k) a, F.mul_assoc a (F.npow b k) b, ← F.mul_assoc]

theorem npow_nonneg {a : K} (ha : F.le F.zero a) (n : Nat) : F.le F.zero (F.npow a n) := by
  induction n with
  | zero => exact F.le_of_lt F.zero_lt_one
  | succ k ih => exact F.mul_nonneg _ _ ih ha

theorem npow_pos {a : K} (ha : F.lt F.zero a) (n : Nat) : F.lt F.zero (F.npow a n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ k ih => exact F.mul_pos ih ha

theorem npow_le_npow {a b : K} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (F.npow a n) (F.npow b n) := by
  induction n with
  | zero => exact F.le_refl F.one
  | succ k ih =>
    have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
    exact F.mul_le_mul ih hab ha (F.npow_nonneg hb k)

theorem ofNat_npow (m n : Nat) : F.ofNat (m ^ n) = F.npow (F.ofNat m) n := by
  induction n with
  | zero => simp [npow, F.ofNat_one]
  | succ k ih =>
    rw [Nat.pow_succ, F.ofNat_mul, ih, npow_succ]

theorem lt_of_npow3_lt {a b : K} (hb : F.le F.zero b)
    (h3 : F.lt (F.npow a 3) (F.npow b 3)) : F.lt a b := by
  cases F.le_total b a with
  | inl hba =>
    have hle := F.npow_le_npow hb hba 3
    exact False.elim (F.lt_irrefl _ (F.lt_of_lt_of_le h3 hle))
  | inr hab =>
    rw [F.lt_iff]
    refine ⟨hab, ?_⟩
    intro heq
    subst heq
    exact F.lt_irrefl _ h3

end OrderedField

/-- Algebraic interface for base-2 logarithm on positive elements of an `OrderedField K`. -/
structure LogScale (K : Type) (F : OrderedField K) where
  log2 : K → K
  log2_one : log2 F.one = F.zero
  log2_two : log2 (F.ofNat 2) = F.one
  log2_mul : ∀ a b, F.lt F.zero a → F.lt F.zero b → log2 (F.mul a b) = F.add (log2 a) (log2 b)
  log2_le_of_le : ∀ a b, F.lt F.zero a → F.le a b → F.le (log2 a) (log2 b)
  log2_lt_of_lt : ∀ a b, F.lt F.zero a → F.lt a b → F.lt (log2 a) (log2 b)

namespace LogScale

variable {K : Type} {F : OrderedField K} (L : LogScale K F)

theorem log2_npow (a : K) (ha : F.lt F.zero a) (n : Nat) :
    L.log2 (F.npow a n) = F.mul (F.ofNat n) (L.log2 a) := by
  induction n with
  | zero =>
    rw [F.npow_zero, L.log2_one, F.ofNat_zero, F.zero_mul]
  | succ k ih =>
    rw [F.npow_succ, L.log2_mul _ _ (F.npow_pos ha k) ha, ih, F.ofNat_succ,
        F.right_distrib, F.one_mul]

theorem log2_pow2 (n : Nat) : L.log2 (F.ofNat (2 ^ n)) = F.ofNat n := by
  rw [F.ofNat_npow, L.log2_npow _ (F.ofNat_pos (by omega)), L.log2_two, F.mul_one]

theorem log2_nonneg_of_one_le {a : K} (ha : F.le F.one a) : F.le F.zero (L.log2 a) := by
  rw [← L.log2_one]
  exact L.log2_le_of_le F.one a F.zero_lt_one ha

end LogScale

/-- Finite sum over `Fin n` in `Int`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinInt_eq_zero (n : Nat) (f : Fin n → Int) (hf : ∀ i, f i = 0) :
    sumFinInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf ⟨k, Nat.lt_succ_self k⟩]
    omega

theorem sumFinInt_single (n : Nat) (f : Fin n → Int) (j : Fin n)
    (hf : ∀ i, i ≠ j → f i = 0) :
    sumFinInt n f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [sumFinInt]
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hrest : sumFinInt k (fun i => f i.castSucc) = 0 := by
        apply sumFinInt_eq_zero
        intro i
        apply hf
        intro heq
        have hv : i.val = j.val := congrArg Fin.val heq
        have hi_lt : i.val < k := i.isLt
        omega
      rw [hrest, ← hj_eq]
      omega
    · have hj_lt : j.val < k := by omega
      let j' : Fin k := ⟨j.val, hj_lt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        apply hf
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      have hrec := ih (fun i => f i.castSucc) j' (fun i hi => by
        apply hf
        intro heq
        apply hi
        have hv : i.castSucc.val = j.val := congrArg Fin.val heq
        exact Fin.ext hv)
      dsimp only at hrec
      rw [hrec, hlast, hj_eq]
      omega

theorem sumFinInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih _ _ (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

/-- Finite sum over `Fin n` in an `OrderedField K`. -/
def sumFinF {K : Type} (F : OrderedField K) : (n : Nat) → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (sumFinF F n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinF_eq_zero {K : Type} (F : OrderedField K) (n : Nat) (f : Fin n → K)
    (hf : ∀ i, f i = F.zero) : sumFinF F n f = F.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinF]
    rw [ih _ (fun i => hf i.castSucc), hf _, F.zero_add]

theorem sumFinF_single {K : Type} (F : OrderedField K) (n : Nat) (f : Fin n → K) (j : Fin n)
    (hf : ∀ i, i ≠ j → f i = F.zero) : sumFinF F n f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [sumFinF]
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hrest : sumFinF F k (fun i => f i.castSucc) = F.zero := by
        apply sumFinF_eq_zero
        intro i
        apply hf
        intro heq
        have hv : i.val = j.val := congrArg Fin.val heq
        have hi_lt : i.val < k := i.isLt
        omega
      rw [hrest, F.zero_add, ← hj_eq]
    · have hj_lt : j.val < k := by omega
      let j' : Fin k := ⟨j.val, hj_lt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = F.zero := by
        apply hf
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      have hrec := ih (fun i => f i.castSucc) j' (fun i hi => by
        apply hf
        intro heq
        apply hi
        have hv : i.castSucc.val = j.val := congrArg Fin.val heq
        exact Fin.ext hv)
      dsimp only at hrec
      rw [hrec, hlast, F.add_zero, hj_eq]

/-! ## Part 1 (Pillar 1): 2D Equilateral Triangle — 3-Way Fan Copy vs Pairwise Wires -/

/-- Concrete 3-tensor placed at the unit equilateral triangle `{O, P1, P2}`. -/
abbrev Tensor3 (a b c : Nat) := Fin a → Fin b → Fin c → Int

/-- 3-way shared-index fan diagonal `Y = D_{O,P1,P2}(d)` (`W2-IO` broadcast). -/
def Y_diag (d : Nat) : Tensor3 d d d :=
  fun i j k => if i.val = j.val ∧ j.val = k.val then 1 else 0

/-- 2-point pairwise wires on the 3 unit edges of the equilateral triangle. -/
def Wire01 (m : Nat) : Tensor3 m m 1 :=
  fun i j _ => if i.val = j.val then 1 else 0

def Wire12 (m : Nat) : Tensor3 1 m m :=
  fun _ j k => if j.val = k.val then 1 else 0

def Wire20 (m : Nat) : Tensor3 m 1 m :=
  fun i _ k => if i.val = k.val then 1 else 0

/-- Little Coppersmith-Winograd pairwise-wire sum `U_CW(d)` (`W2-Pure` pairwise sum):
    `U = ∑_{j=1}^{d-1} (e_0 ⊗ e_j ⊗ e_j + e_j ⊗ e_0 ⊗ e_j + e_j ⊗ e_j ⊗ e_0)`. -/
def U_CW (d : Nat) : Tensor3 d d d :=
  fun i j k =>
    (if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val then 1 else 0) +
    (if j.val = 0 ∧ i.val = k.val ∧ 1 ≤ i.val then 1 else 0) +
    (if k.val = 0 ∧ i.val = j.val ∧ 1 ≤ i.val then 1 else 0)

/-- Concrete direct sum `T1 ⊕ T2` using disjoint index blocks at every vertex. -/
def DSum3 {a1 b1 c1 a2 b2 c2 : Nat} (T1 : Tensor3 a1 b1 c1) (T2 : Tensor3 a2 b2 c2) :
    Tensor3 (a1 + a2) (b1 + b2) (c1 + c2) :=
  fun i j k =>
    if h1 : i.val < a1 ∧ j.val < b1 ∧ k.val < c1 then
      T1 ⟨i.val, h1.1⟩ ⟨j.val, h1.2.1⟩ ⟨k.val, h1.2.2⟩
    else if h2 : a1 ≤ i.val ∧ b1 ≤ j.val ∧ c1 ≤ k.val then
      T2 ⟨i.val - a1, by omega⟩ ⟨j.val - b1, by omega⟩ ⟨k.val - c1, by omega⟩
    else 0

/-- Concrete tensor product `T1 ⊗ T2` grouping factors at each vertex. -/
def Prod3 {a1 b1 c1 a2 b2 c2 : Nat} (T1 : Tensor3 a1 b1 c1) (T2 : Tensor3 a2 b2 c2) :
    Tensor3 (a1 * a2) (b1 * b2) (c1 * c2) :=
  fun i j k =>
    if ha2 : 0 < a2 then
      if hb2 : 0 < b2 then
        if hc2 : 0 < c2 then
          T1 ⟨i.val / a2, Nat.div_lt_of_lt_mul (Nat.mul_comm a1 a2 ▸ i.isLt)⟩
             ⟨j.val / b2, Nat.div_lt_of_lt_mul (Nat.mul_comm b1 b2 ▸ j.isLt)⟩
             ⟨k.val / c2, Nat.div_lt_of_lt_mul (Nat.mul_comm c1 c2 ▸ k.isLt)⟩ *
          T2 ⟨i.val % a2, Nat.mod_lt _ ha2⟩
             ⟨j.val % b2, Nat.mod_lt _ hb2⟩
             ⟨k.val % c2, Nat.mod_lt _ hc2⟩
        else 0
      else 0
    else 0

/-- Concrete local linear tensor restriction `T_out ≤_res T_in` (applying one linear map per vertex). -/
def RestrictsTo3 {a1 b1 c1 a2 b2 c2 : Nat} (T_out : Tensor3 a1 b1 c1) (T_in : Tensor3 a2 b2 c2) : Prop :=
  ∃ (A : Fin a1 → Fin a2 → Int) (B : Fin b1 → Fin b2 → Int) (C : Fin c1 → Fin c2 → Int),
    ∀ (i : Fin a1) (j : Fin b1) (k : Fin c1),
      T_out i j k =
        sumFinInt a2 (fun p =>
          sumFinInt b2 (fun q =>
            sumFinInt c2 (fun r => A i p * B j q * C k r * T_in p q r)))

/-- Linear independence of all `r` rows of a matrix `M : Fin r → Fin c → K` over any `OrderedField K`. -/
def FullRowRank {K : Type} (F : OrderedField K) {r c : Nat} (M : Fin r → Fin c → K) : Prop :=
  ∀ (v : Fin r → K), (∀ col : Fin c, sumFinF F r (fun row => F.mul (v row) (M row col)) = F.zero) →
    ∀ row : Fin r, v row = F.zero

/-- A `r × c` matrix `M` has rank `≤ k` if it has a rank-`k` factorization `M = P · Q`. -/
def MatrixRankLe {K : Type} (F : OrderedField K) (k : Nat) {r c : Nat} (M : Fin r → Fin c → K) : Prop :=
  ∃ (P : Fin r → Fin k → K) (Q : Fin k → Fin c → K),
    ∀ (i : Fin r) (j : Fin c), M i j = sumFinF F k (fun t => F.mul (P i t) (Q t j))

/-- Exact matrix rank equals `r` (when `r` is the row dimension): `MatrixRankLe r M ∧ FullRowRank M`. -/
def ExactRowRank {K : Type} (F : OrderedField K) {r c : Nat} (M : Fin r → Fin c → K) : Prop :=
  MatrixRankLe F r M ∧ FullRowRank F M

theorem matrixRankLe_rows {K : Type} (F : OrderedField K) {r c : Nat} (M : Fin r → Fin c → K) :
    MatrixRankLe F r M := by
  refine ⟨fun i t => if i = t then F.one else F.zero, fun t j => M t j, ?_⟩
  intro i j
  symm
  rw [sumFinF_single F r _ i]
  · simp [F.one_mul]
  · intro t ht
    simp [Ne.symm ht, F.zero_mul]

/-- The 3 bipartite flattenings of a 3-tensor `T : Tensor3 d d d` as `d × d^2` matrices over `K`. -/
def flatten0 {K : Type} (F : OrderedField K) {d : Nat} (T : Tensor3 d d d) :
    Fin d → Fin (d * d) → K :=
  fun i col =>
    if hd : 0 < d then
      F.ofInt (T i ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩ ⟨col.val % d, Nat.mod_lt _ hd⟩)
    else F.zero

def flatten1 {K : Type} (F : OrderedField K) {d : Nat} (T : Tensor3 d d d) :
    Fin d → Fin (d * d) → K :=
  fun j col =>
    if hd : 0 < d then
      F.ofInt (T ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩ j ⟨col.val % d, Nat.mod_lt _ hd⟩)
    else F.zero

def flatten2 {K : Type} (F : OrderedField K) {d : Nat} (T : Tensor3 d d d) :
    Fin d → Fin (d * d) → K :=
  fun k col =>
    if hd : 0 < d then
      F.ofInt (T ⟨col.val / d, Nat.div_lt_of_lt_mul col.isLt⟩ ⟨col.val % d, Nat.mod_lt _ hd⟩ k)
    else F.zero

private theorem pair_col_lt {d : Nat} (a b : Fin d) : a.val * d + b.val < d * d := by
  have h1 : a.val + 1 ≤ d := a.isLt
  have h2 : a.val * d + d = (a.val + 1) * d := by rw [Nat.succ_mul]
  have h3 : (a.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
  omega

private theorem pair_col_div {d : Nat} (a b : Fin d) : (a.val * d + b.val) / d = a.val := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.isLt, Nat.zero_add]

private theorem pair_col_mod {d : Nat} (a b : Fin d) : (a.val * d + b.val) % d = b.val := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

private theorem Y_diag_symm01 (d : Nat) (i j k : Fin d) : Y_diag d i j k = Y_diag d j i k := by
  simp only [Y_diag]
  split <;> split <;> omega

private theorem Y_diag_symm02 (d : Nat) (i j k : Fin d) : Y_diag d i j k = Y_diag d k j i := by
  simp only [Y_diag]
  split <;> split <;> omega

private theorem U_CW_symm01 (d : Nat) (i j k : Fin d) : U_CW d i j k = U_CW d j i k := by
  simp only [U_CW]
  omega

private theorem U_CW_symm02 (d : Nat) (i j k : Fin d) : U_CW d i j k = U_CW d k j i := by
  simp only [U_CW]
  have h1 : (if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val then (1 : Int) else 0) =
            (if i.val = 0 ∧ k.val = j.val ∧ 1 ≤ k.val then (1 : Int) else 0) := by
    split <;> split <;> omega
  have h2 : (if j.val = 0 ∧ i.val = k.val ∧ 1 ≤ i.val then (1 : Int) else 0) =
            (if j.val = 0 ∧ k.val = i.val ∧ 1 ≤ k.val then (1 : Int) else 0) := by
    split <;> split <;> omega
  have h3 : (if k.val = 0 ∧ i.val = j.val ∧ 1 ≤ i.val then (1 : Int) else 0) =
            (if k.val = 0 ∧ j.val = i.val ∧ 1 ≤ j.val then (1 : Int) else 0) := by
    split <;> split <;> omega
  omega

/-- Unconditional: `Y_diag d` has exact bipartite cut rank `d` across all 3 cuts! -/
theorem Y_diag_all_cuts_rank_d {K : Type} (F : OrderedField K) (d : Nat) (hd : 1 ≤ d) :
    ExactRowRank F (flatten0 F (Y_diag d)) ∧
    ExactRowRank F (flatten1 F (Y_diag d)) ∧
    ExactRowRank F (flatten2 F (Y_diag d)) := by
  have hd_pos : 0 < d := by omega
  have h0 : FullRowRank F (flatten0 F (Y_diag d)) := by
    intro v hv row
    have hcol := hv ⟨row.val * d + row.val, pair_col_lt row row⟩
    rw [sumFinF_single F d _ row] at hcol
    · simp only [flatten0, hd_pos, ↓reduceDIte, pair_col_div, pair_col_mod, Y_diag, and_self, ↓reduceIte] at hcol
      change F.mul (v row) (F.ofNat 1) = F.zero at hcol
      rw [F.ofNat_one, F.mul_one] at hcol
      exact hcol
    · intro r hr
      simp only [flatten0, hd_pos, ↓reduceDIte, pair_col_div, pair_col_mod, Y_diag]
      have hne : r.val ≠ row.val := fun heq => hr (Fin.ext heq)
      simp only [hne, false_and, ↓reduceIte]
      change F.mul (v r) F.zero = F.zero
      exact F.mul_zero _
  have h1 : FullRowRank F (flatten1 F (Y_diag d)) := by
    intro v hv row
    apply h0 v
    intro col
    have hcol := hv col
    have heq : (fun r => F.mul (v r) (flatten0 F (Y_diag d) r col)) =
               (fun r => F.mul (v r) (flatten1 F (Y_diag d) r col)) := by
      funext r
      simp only [flatten0, flatten1, hd_pos, ↓reduceDIte]
      rw [Y_diag_symm01]
    rw [heq]
    exact hcol
  have h2 : FullRowRank F (flatten2 F (Y_diag d)) := by
    intro v hv row
    apply h0 v
    intro col
    have hcol := hv col
    have heq : (fun r => F.mul (v r) (flatten0 F (Y_diag d) r col)) =
               (fun r => F.mul (v r) (flatten2 F (Y_diag d) r col)) := by
      funext r
      simp only [flatten0, flatten2, hd_pos, ↓reduceDIte]
      rw [Y_diag_symm02, Y_diag_symm01]
    rw [heq]
    exact hcol
  exact ⟨⟨matrixRankLe_rows F _, h0⟩, ⟨matrixRankLe_rows F _, h1⟩, ⟨matrixRankLe_rows F _, h2⟩⟩

private theorem flatten0_pair {K : Type} (F : OrderedField K) {d : Nat} (hd : 0 < d)
    (T : Tensor3 d d d) (r a b : Fin d) :
    flatten0 F T r ⟨a.val * d + b.val, pair_col_lt a b⟩ = F.ofInt (T r a b) := by
  simp only [flatten0, hd, ↓reduceDIte]
  exact congrArg F.ofInt (congr (congrArg (T r) (Fin.ext (pair_col_div a b))) (Fin.ext (pair_col_mod a b)))

/-- Unconditional: `U_CW d` ALSO has exact bipartite cut rank `d` across all 3 cuts for `d ≥ 2`! -/
theorem U_CW_all_cuts_rank_d {K : Type} (F : OrderedField K) (d : Nat) (hd : 2 ≤ d) :
    ExactRowRank F (flatten0 F (U_CW d)) ∧
    ExactRowRank F (flatten1 F (U_CW d)) ∧
    ExactRowRank F (flatten2 F (U_CW d)) := by
  have hd_pos : 0 < d := by omega
  have h0 : FullRowRank F (flatten0 F (U_CW d)) := by
    intro v hv row
    by_cases hr0 : row.val = 0
    · let oneF : Fin d := ⟨1, by omega⟩
      have hcol := hv ⟨oneF.val * d + oneF.val, pair_col_lt oneF oneF⟩
      rw [sumFinF_single F d _ row] at hcol
      · rw [flatten0_pair F hd_pos] at hcol
        have hu : U_CW d row oneF oneF = 1 := by
          simp [U_CW, hr0, oneF]
        rw [hu] at hcol
        change F.mul (v row) (F.ofNat 1) = F.zero at hcol
        rw [F.ofNat_one, F.mul_one] at hcol
        exact hcol
      · intro r hr
        rw [flatten0_pair F hd_pos]
        have hr_ne : r.val ≠ 0 := fun h => hr (Fin.ext (h.trans hr0.symm))
        have hu : U_CW d r oneF oneF = 0 := by
          simp [U_CW, hr_ne, oneF]
        rw [hu]
        change F.mul (v r) F.zero = F.zero
        exact F.mul_zero _
    · let zeroF : Fin d := ⟨0, hd_pos⟩
      have hcol := hv ⟨zeroF.val * d + row.val, pair_col_lt zeroF row⟩
      rw [sumFinF_single F d _ row] at hcol
      · rw [flatten0_pair F hd_pos] at hcol
        have hr_ge1 : 1 ≤ row.val := by omega
        have hu : U_CW d row zeroF row = 1 := by
          simp [U_CW, hr0, hr_ge1, zeroF]
        rw [hu] at hcol
        change F.mul (v row) (F.ofNat 1) = F.zero at hcol
        rw [F.ofNat_one, F.mul_one] at hcol
        exact hcol
      · intro r hr
        rw [flatten0_pair F hd_pos]
        have hr_ne : r.val ≠ row.val := fun h => hr (Fin.ext h)
        have hu : U_CW d r zeroF row = 0 := by
          simp [U_CW, hr0, hr_ne, zeroF]
        rw [hu]
        change F.mul (v r) F.zero = F.zero
        exact F.mul_zero _
  have h1 : FullRowRank F (flatten1 F (U_CW d)) := by
    intro v hv row
    apply h0 v
    intro col
    have hcol := hv col
    have heq : (fun r => F.mul (v r) (flatten0 F (U_CW d) r col)) =
               (fun r => F.mul (v r) (flatten1 F (U_CW d) r col)) := by
      funext r
      simp only [flatten0, flatten1, hd_pos, ↓reduceDIte]
      rw [U_CW_symm01]
    rw [heq]
    exact hcol
  have h2 : FullRowRank F (flatten2 F (U_CW d)) := by
    intro v hv row
    apply h0 v
    intro col
    have hcol := hv col
    have heq : (fun r => F.mul (v r) (flatten0 F (U_CW d) r col)) =
               (fun r => F.mul (v r) (flatten2 F (U_CW d) r col)) := by
      funext r
      simp only [flatten0, flatten2, hd_pos, ↓reduceDIte]
      rw [U_CW_symm02, U_CW_symm01]
    rw [heq]
    exact hcol
  exact ⟨⟨matrixRankLe_rows F _, h0⟩, ⟨matrixRankLe_rows F _, h1⟩, ⟨matrixRankLe_rows F _, h2⟩⟩

/-- Unconditional explicit local restriction witness:
    `U_CW(d)` is a tensor restriction of the direct sum of the 3 pairwise wires
    `Wire12(d-1) ⊕ (Wire20(d-1) ⊕ Wire01(d-1))`! -/
theorem U_CW_restricts_from_three_wires (d : Nat) (hd : 2 ≤ d) :
    RestrictsTo3 (U_CW d) (DSum3 (Wire12 (d - 1)) (DSum3 (Wire20 (d - 1)) (Wire01 (d - 1)))) := by
  let m := d - 1
  have hm : 1 ≤ m := by omega
  let A : Fin d → Fin (1 + (m + m)) → Int := fun i p =>
    if p.val = 0 then (if i.val = 0 then 1 else 0)
    else if p.val < 1 + m then (if i.val = p.val then 1 else 0)
    else (if i.val = p.val - m then 1 else 0)
  let B : Fin d → Fin (m + (1 + m)) → Int := fun j q =>
    if q.val < m then (if j.val = q.val + 1 then 1 else 0)
    else if q.val = m then (if j.val = 0 then 1 else 0)
    else (if j.val = q.val - m then 1 else 0)
  let C : Fin d → Fin (m + (m + 1)) → Int := fun k r =>
    if r.val < m then (if k.val = r.val + 1 then 1 else 0)
    else if r.val < m + m then (if k.val = r.val - m + 1 then 1 else 0)
    else (if k.val = 0 then 1 else 0)
  refine ⟨A, B, C, ?_⟩
  intro i j k
  let T := DSum3 (Wire12 m) (DSum3 (Wire20 m) (Wire01 m))
  let F_pqr : Fin (1 + (m + m)) → Fin (m + (1 + m)) → Fin (m + (m + 1)) → Int :=
    fun p q r => A i p * B j q * C k r * T p q r
  -- Clean exact characterization of T on the 3 disjoint blocks of p!
  have hT1 : ∀ (p : Fin (1 + (m + m))) (q : Fin (m + (1 + m))) (r : Fin (m + (m + 1))),
      p.val = 0 → T p q r = if q.val < m ∧ r.val < m ∧ q.val = r.val then 1 else 0 := by
    intro p q r hp
    simp only [T, DSum3, Wire12]
    split
    · split <;> split <;> omega
    · split
      · omega
      · split <;> omega
  have hT2 : ∀ (p : Fin (1 + (m + m))) (q : Fin (m + (1 + m))) (r : Fin (m + (m + 1))),
      1 ≤ p.val → p.val < 1 + m →
      T p q r = if q.val = m ∧ m ≤ r.val ∧ r.val < m + m ∧ p.val - 1 = r.val - m then 1 else 0 := by
    intro p q r hp1 hp2
    simp only [T, DSum3, Wire20]
    split
    · omega
    · split
      · split
        · split <;> split <;> omega
        · split
          · omega
          · split <;> omega
      · split <;> omega
  have hT3 : ∀ (p : Fin (1 + (m + m))) (q : Fin (m + (1 + m))) (r : Fin (m + (m + 1))),
      1 + m ≤ p.val →
      T p q r = if m + 1 ≤ q.val ∧ r.val = m + m ∧ p.val - m = q.val - m then 1 else 0 := by
    intro p q r hp1
    have hr_lt : r.val < m + (m + 1) := r.isLt
    simp only [T, DSum3, Wire01]
    split
    · omega
    · split
      · split
        · omega
        · split
          · split <;> split <;> omega
          · split <;> omega
      · split <;> omega
  -- Clean exact characterization of F_pqr on the 3 blocks (direct factor evaluation, O(1) branches)!
  have hF1 : ∀ p q r, p.val = 0 →
      F_pqr p q r = if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val ∧ q.val = j.val - 1 ∧ r.val = j.val - 1 then 1 else 0 := by
    intro p q r hp
    have hj_lt : j.val < d := j.isLt
    by_cases hc : i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val ∧ q.val = j.val - 1 ∧ r.val = j.val - 1
    · rcases hc with ⟨hi0, hjk, hj1, hq, hr⟩
      have hA : A i p = 1 := by dsimp only [A]; rw [if_pos hp, if_pos hi0]
      have hB : B j q = 1 := by dsimp only [B]; rw [if_pos (by omega), if_pos (by omega)]
      have hC : C k r = 1 := by dsimp only [C]; rw [if_pos (by omega), if_pos (by omega)]
      have hT : T p q r = 1 := by rw [hT1 p q r hp]; exact if_pos ⟨by omega, by omega, by omega⟩
      rw [if_pos ⟨hi0, hjk, hj1, hq, hr⟩]
      dsimp only [F_pqr]
      rw [hA, hB, hC, hT]; rfl
    · rw [if_neg hc]
      dsimp only [F_pqr]
      by_cases hT : q.val < m ∧ r.val < m ∧ q.val = r.val
      · by_cases hi0 : i.val = 0
        · by_cases hjq : j.val = q.val + 1
          · by_cases hkr : k.val = r.val + 1
            · exact False.elim (hc ⟨hi0, by omega, by omega, by omega, by omega⟩)
            · have hC0 : C k r = 0 := by dsimp only [C]; rw [if_pos hT.2.1, if_neg hkr]
              rw [hC0, Int.mul_zero, Int.zero_mul]
          · have hB0 : B j q = 0 := by dsimp only [B]; rw [if_pos hT.1, if_neg hjq]
            rw [hB0, Int.mul_zero, Int.zero_mul, Int.zero_mul]
        · have hA0 : A i p = 0 := by dsimp only [A]; rw [if_pos hp, if_neg hi0]
          rw [hA0, Int.zero_mul, Int.zero_mul, Int.zero_mul]
      · have hT0 : T p q r = 0 := by rw [hT1 p q r hp]; exact if_neg hT
        rw [hT0, Int.mul_zero]
  have hF2 : ∀ p q r, 1 ≤ p.val → p.val < 1 + m →
      F_pqr p q r = if j.val = 0 ∧ i.val = k.val ∧ i.val = p.val ∧ q.val = m ∧ r.val = m + (p.val - 1) then 1 else 0 := by
    intro p q r hp1 hp2
    have hp0 : ¬ (p.val = 0) := by omega
    by_cases hc : j.val = 0 ∧ i.val = k.val ∧ i.val = p.val ∧ q.val = m ∧ r.val = m + (p.val - 1)
    · rcases hc with ⟨hj0, hik, hip, hqm, hrp⟩
      have hA : A i p = 1 := by dsimp only [A]; rw [if_neg hp0, if_pos hp2, if_pos hip]
      have hB : B j q = 1 := by dsimp only [B]; rw [if_neg (by omega), if_pos hqm, if_pos hj0]
      have hC : C k r = 1 := by
        dsimp only [C]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      have hT : T p q r = 1 := by
        rw [hT2 p q r hp1 hp2]; exact if_pos ⟨hqm, by omega, by omega, by omega⟩
      rw [if_pos ⟨hj0, hik, hip, hqm, hrp⟩]
      dsimp only [F_pqr]
      rw [hA, hB, hC, hT]; rfl
    · rw [if_neg hc]
      dsimp only [F_pqr]
      by_cases hT : q.val = m ∧ m ≤ r.val ∧ r.val < m + m ∧ p.val - 1 = r.val - m
      · by_cases hip : i.val = p.val
        · by_cases hj0 : j.val = 0
          · by_cases hkr : k.val = r.val - m + 1
            · exact False.elim (hc ⟨hj0, by omega, hip, hT.1, by omega⟩)
            · have hC0 : C k r = 0 := by
                dsimp only [C]; rw [if_neg (by omega), if_pos hT.2.2.1, if_neg hkr]
              rw [hC0, Int.mul_zero, Int.zero_mul]
          · have hB0 : B j q = 0 := by
              dsimp only [B]; rw [if_neg (by omega), if_pos hT.1, if_neg hj0]
            rw [hB0, Int.mul_zero, Int.zero_mul, Int.zero_mul]
        · have hA0 : A i p = 0 := by
            dsimp only [A]; rw [if_neg hp0, if_pos hp2, if_neg hip]
          rw [hA0, Int.zero_mul, Int.zero_mul, Int.zero_mul]
      · have hT0 : T p q r = 0 := by rw [hT2 p q r hp1 hp2]; exact if_neg hT
        rw [hT0, Int.mul_zero]
  have hF3 : ∀ p q r, 1 + m ≤ p.val →
      F_pqr p q r = if k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m ∧ q.val = p.val ∧ r.val = m + m then 1 else 0 := by
    intro p q r hp1
    have hp0 : ¬ (p.val = 0) := by omega
    have hpn : ¬ (p.val < 1 + m) := by omega
    by_cases hc : k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m ∧ q.val = p.val ∧ r.val = m + m
    · rcases hc with ⟨hk0, hij, hip, hqp, hrm⟩
      have hA : A i p = 1 := by dsimp only [A]; rw [if_neg hp0, if_neg hpn, if_pos hip]
      have hB : B j q = 1 := by
        dsimp only [B]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hC : C k r = 1 := by
        dsimp only [C]; rw [if_neg (by omega), if_neg (by omega), if_pos hk0]
      have hT : T p q r = 1 := by
        rw [hT3 p q r hp1]; exact if_pos ⟨by omega, hrm, by omega⟩
      rw [if_pos ⟨hk0, hij, hip, hqp, hrm⟩]
      dsimp only [F_pqr]
      rw [hA, hB, hC, hT]; rfl
    · rw [if_neg hc]
      dsimp only [F_pqr]
      by_cases hT : m + 1 ≤ q.val ∧ r.val = m + m ∧ p.val - m = q.val - m
      · by_cases hip : i.val = p.val - m
        · by_cases hjq : j.val = q.val - m
          · by_cases hk0 : k.val = 0
            · exact False.elim (hc ⟨hk0, by omega, hip, by omega, hT.2.1⟩)
            · have hC0 : C k r = 0 := by
                dsimp only [C]; rw [if_neg (by omega), if_neg (by omega), if_neg hk0]
              rw [hC0, Int.mul_zero, Int.zero_mul]
          · have hB0 : B j q = 0 := by
              dsimp only [B]; rw [if_neg (by omega), if_neg (by omega), if_neg hjq]
            rw [hB0, Int.mul_zero, Int.zero_mul, Int.zero_mul]
        · have hA0 : A i p = 0 := by
            dsimp only [A]; rw [if_neg hp0, if_neg hpn, if_neg hip]
          rw [hA0, Int.zero_mul, Int.zero_mul, Int.zero_mul]
      · have hT0 : T p q r = 0 := by rw [hT3 p q r hp1]; exact if_neg hT
        rw [hT0, Int.mul_zero]
  -- Evaluate the double inner sum over (q, r) for each of the 3 blocks!
  have hB1 : ∀ (p : Fin (1 + (m + m))), p.val = 0 →
      sumFinInt (m + (1 + m)) (fun q => sumFinInt (m + (m + 1)) (fun r => F_pqr p q r)) =
      (if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val then 1 else 0) := by
    intro p hp
    by_cases hcond : i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val
    · have hj_lt : j.val - 1 < m := by have := j.isLt; omega
      let q0 : Fin (m + (1 + m)) := ⟨j.val - 1, by omega⟩
      let r0 : Fin (m + (m + 1)) := ⟨j.val - 1, by omega⟩
      rw [sumFinInt_single (m + (1 + m)) _ q0]
      · rw [sumFinInt_single (m + (m + 1)) _ r0]
        · rw [hF1 p q0 r0 hp]; simp [q0, r0, hcond]
        · intro r hr
          rw [hF1 p q0 r hp]
          have hne : r.val ≠ j.val - 1 := fun h => hr (Fin.ext h)
          simp [hne]
      · intro q hq
        apply sumFinInt_eq_zero; intro r
        rw [hF1 p q r hp]
        have hne : q.val ≠ j.val - 1 := fun h => hq (Fin.ext h)
        simp [hne]
    · simp only [hcond, ↓reduceIte]
      apply sumFinInt_eq_zero; intro q
      apply sumFinInt_eq_zero; intro r
      rw [hF1 p q r hp]
      split <;> omega
  have hB2 : ∀ (p : Fin (1 + (m + m))), 1 ≤ p.val → p.val < 1 + m →
      sumFinInt (m + (1 + m)) (fun q => sumFinInt (m + (m + 1)) (fun r => F_pqr p q r)) =
      (if j.val = 0 ∧ i.val = k.val ∧ i.val = p.val then 1 else 0) := by
    intro p hp1 hp2
    by_cases hcond : j.val = 0 ∧ i.val = k.val ∧ i.val = p.val
    · let q0 : Fin (m + (1 + m)) := ⟨m, by omega⟩
      let r0 : Fin (m + (m + 1)) := ⟨m + (p.val - 1), by omega⟩
      rw [sumFinInt_single (m + (1 + m)) _ q0]
      · rw [sumFinInt_single (m + (m + 1)) _ r0]
        · rw [hF2 p q0 r0 hp1 hp2]; simp [q0, r0, hcond]
        · intro r hr
          rw [hF2 p q0 r hp1 hp2]
          have hne : r.val ≠ m + (p.val - 1) := fun h => hr (Fin.ext h)
          simp [hne]
      · intro q hq
        apply sumFinInt_eq_zero; intro r
        rw [hF2 p q r hp1 hp2]
        have hne : q.val ≠ m := fun h => hq (Fin.ext h)
        simp [hne]
    · simp only [hcond, ↓reduceIte]
      apply sumFinInt_eq_zero; intro q
      apply sumFinInt_eq_zero; intro r
      rw [hF2 p q r hp1 hp2]
      split <;> omega
  have hB3 : ∀ (p : Fin (1 + (m + m))), 1 + m ≤ p.val →
      sumFinInt (m + (1 + m)) (fun q => sumFinInt (m + (m + 1)) (fun r => F_pqr p q r)) =
      (if k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m then 1 else 0) := by
    intro p hp1
    have hp_lt : p.val < 1 + (m + m) := p.isLt
    by_cases hcond : k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m
    · let q0 : Fin (m + (1 + m)) := ⟨p.val, by omega⟩
      let r0 : Fin (m + (m + 1)) := ⟨m + m, by omega⟩
      rw [sumFinInt_single (m + (1 + m)) _ q0]
      · rw [sumFinInt_single (m + (m + 1)) _ r0]
        · rw [hF3 p q0 r0 hp1]; simp [q0, r0, hcond]
        · intro r hr
          rw [hF3 p q0 r hp1]
          have hne : r.val ≠ m + m := fun h => hr (Fin.ext h)
          simp [hne]
      · intro q hq
        apply sumFinInt_eq_zero; intro r
        rw [hF3 p q r hp1]
        have hne : q.val ≠ p.val := fun h => hq (Fin.ext h)
        simp [hne]
    · simp only [hcond, ↓reduceIte]
      apply sumFinInt_eq_zero; intro q
      apply sumFinInt_eq_zero; intro r
      rw [hF3 p q r hp1]
      split <;> omega
  -- Evaluate outer sum over p ∈ [0, 1 + m + m)
  have houter :
      sumFinInt (1 + (m + m)) (fun p => sumFinInt (m + (1 + m)) (fun q => sumFinInt (m + (m + 1)) (fun r => F_pqr p q r))) =
      sumFinInt (1 + (m + m)) (fun p =>
        (if p.val = 0 then (if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val then 1 else 0) else 0) +
        (if 1 ≤ p.val ∧ p.val < 1 + m then (if j.val = 0 ∧ i.val = k.val ∧ i.val = p.val then 1 else 0) else 0) +
        (if 1 + m ≤ p.val then (if k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m then 1 else 0) else 0)) := by
    apply sumFinInt_congr
    intro p
    by_cases hp0 : p.val = 0
    · rw [hB1 p hp0]; split <;> split <;> split <;> omega
    · by_cases hp2 : p.val < 1 + m
      · rw [hB2 p (by omega) hp2]; split <;> split <;> split <;> omega
      · rw [hB3 p (by omega)]; split <;> split <;> split <;> omega
  rw [houter, sumFinInt_add, sumFinInt_add]
  have hS1 :
      sumFinInt (1 + (m + m)) (fun p => if p.val = 0 then (if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val then (1 : Int) else 0) else 0) =
      (if i.val = 0 ∧ j.val = k.val ∧ 1 ≤ j.val then 1 else 0) := by
    rw [sumFinInt_single (1 + (m + m)) _ ⟨0, by omega⟩]
    · simp
    · intro p hp
      have : p.val ≠ 0 := fun h => hp (Fin.ext h)
      simp [this]
  have hS2 :
      sumFinInt (1 + (m + m)) (fun p => if 1 ≤ p.val ∧ p.val < 1 + m then (if j.val = 0 ∧ i.val = k.val ∧ i.val = p.val then (1 : Int) else 0) else 0) =
      (if j.val = 0 ∧ i.val = k.val ∧ 1 ≤ i.val then 1 else 0) := by
    by_cases hcond : j.val = 0 ∧ i.val = k.val ∧ 1 ≤ i.val
    · have hilt : i.val < 1 + (m + m) := by have := i.isLt; omega
      rw [sumFinInt_single (1 + (m + m)) _ ⟨i.val, hilt⟩]
      · have h1 : 1 ≤ i.val ∧ i.val < 1 + m := by have := i.isLt; omega
        have h2 : j.val = 0 ∧ i.val = k.val ∧ i.val = i.val := ⟨hcond.1, hcond.2.1, rfl⟩
        rw [if_pos h1, if_pos h2, if_pos hcond]
      · intro p hp
        have hne : i.val ≠ p.val := fun h => hp (Fin.ext h.symm)
        simp [hne]
    · rw [if_neg hcond]
      apply sumFinInt_eq_zero; intro p
      by_cases h1 : 1 ≤ p.val ∧ p.val < 1 + m
      · rw [if_pos h1]
        by_cases h2 : j.val = 0 ∧ i.val = k.val ∧ i.val = p.val
        · exact False.elim (hcond ⟨h2.1, h2.2.1, by omega⟩)
        · exact if_neg h2
      · exact if_neg h1
  have hS3 :
      sumFinInt (1 + (m + m)) (fun p => if 1 + m ≤ p.val then (if k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m then (1 : Int) else 0) else 0) =
      (if k.val = 0 ∧ i.val = j.val ∧ 1 ≤ i.val then 1 else 0) := by
    by_cases hcond : k.val = 0 ∧ i.val = j.val ∧ 1 ≤ i.val
    · have hilt : i.val + m < 1 + (m + m) := by have := i.isLt; omega
      rw [sumFinInt_single (1 + (m + m)) _ ⟨i.val + m, hilt⟩]
      · have h1 : 1 + m ≤ i.val + m := by omega
        have h2 : k.val = 0 ∧ i.val = j.val ∧ i.val = i.val + m - m := ⟨hcond.1, hcond.2.1, by omega⟩
        rw [if_pos h1, if_pos h2, if_pos hcond]
      · intro p hp
        by_cases hrange : 1 + m ≤ p.val
        · have hne : i.val ≠ p.val - m := by
            intro heq; apply hp; exact Fin.ext (by simp; omega)
          simp [hrange, hne]
        · simp [hrange]
    · rw [if_neg hcond]
      apply sumFinInt_eq_zero; intro p
      by_cases h1 : 1 + m ≤ p.val
      · rw [if_pos h1]
        by_cases h2 : k.val = 0 ∧ i.val = j.val ∧ i.val = p.val - m
        · exact False.elim (hcond ⟨h2.1, h2.2.1, by omega⟩)
        · exact if_neg h2
      · exact if_neg h1
  rw [hS1, hS2, hS3]
  rfl

/-- ATG Planar Spectral System on the unit equilateral triangle `{O, P1, P2}` (`Δ = 3/2`),
    packaging `atg_main.tex` Theorem `thm:geometric-cost` (lines 234-249) as a pure Lean structure. -/
structure PlanarSpectralSystem where
  K : Type
  F : OrderedField K
  L : LogScale K F
  /-- Normalized nonnegative spectral point `φ_S` on the unit equilateral triangle (`Δ(S) = 3/2`). -/
  φ : ∀ {a b c : Nat}, Tensor3 a b c → K
  φ_nonneg : ∀ {a b c} (T : Tensor3 a b c), F.le F.zero (φ T)
  φ_monotone : ∀ {a1 b1 c1 a2 b2 c2} (T1 : Tensor3 a1 b1 c1) (T2 : Tensor3 a2 b2 c2),
    RestrictsTo3 T1 T2 → F.le (φ T1) (φ T2)
  φ_dsum : ∀ {a1 b1 c1 a2 b2 c2} (T1 : Tensor3 a1 b1 c1) (T2 : Tensor3 a2 b2 c2),
    φ (DSum3 T1 T2) = F.add (φ T1) (φ T2)
  φ_prod : ∀ {a1 b1 c1 a2 b2 c2} (T1 : Tensor3 a1 b1 c1) (T2 : Tensor3 a2 b2 c2),
    φ (Prod3 T1 T2) = F.mul (φ T1) (φ T2)
  /-- Compatibility & diagonal value on full triangle (`Δ = 3/2`): `H(D_{O,P1,P2}(d)) = (3/2) log2 d`,
      equivalently `φ(Y_diag d) = d`. -/
  φ_diag : ∀ d, 1 ≤ d → φ (Y_diag d) = F.ofNat d
  /-- Compatibility & wire values on unit edges (`Δ = 1`): `H(Wire(m)) = 1 · log2 m`,
      equivalently `φ(Wire(m))^3 = m^2` (since `φ_S = m^{1 / (3/2)} = m^{2/3}`). -/
  φ_wire01 : ∀ m, 1 ≤ m → F.npow (φ (Wire01 m)) 3 = F.npow (F.ofNat m) 2
  φ_wire12 : ∀ m, 1 ≤ m → F.npow (φ (Wire12 m)) 3 = F.npow (F.ofNat m) 2
  φ_wire20 : ∀ m, 1 ≤ m → F.npow (φ (Wire20 m)) 3 = F.npow (F.ofNat m) 2

namespace PlanarSpectralSystem

/-- Additive logarithmic spectral price `H(T) = Δ(S) · log2(φ(T)) = (3/2) · log2(φ(T))`. -/
def H (S : PlanarSpectralSystem) {a b c : Nat} (T : Tensor3 a b c) : S.K :=
  S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.φ T))

theorem H_diag (S : PlanarSpectralSystem) (d : Nat) (hd : 1 ≤ d) :
    S.H (Y_diag d) = S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)) := by
  simp only [H, S.φ_diag d hd]

theorem φ_wires_eq (S : PlanarSpectralSystem) (m : Nat) (hm : 1 ≤ m) :
    S.φ (Wire12 m) = S.φ (Wire01 m) ∧ S.φ (Wire20 m) = S.φ (Wire01 m) := by
  have h12 : S.F.npow (S.φ (Wire12 m)) 3 = S.F.npow (S.φ (Wire01 m)) 3 := by
    rw [S.φ_wire12 m hm, S.φ_wire01 m hm]
  have h20 : S.F.npow (S.φ (Wire20 m)) 3 = S.F.npow (S.φ (Wire01 m)) 3 := by
    rw [S.φ_wire20 m hm, S.φ_wire01 m hm]
  have eq_of_cube : ∀ a b, S.F.le S.F.zero a → S.F.le S.F.zero b →
      S.F.npow a 3 = S.F.npow b 3 → a = b := by
    intro a b ha hb h3
    cases S.F.le_total a b with
    | inl hab =>
      by_cases heq : a = b
      · exact heq
      · have hlt : S.F.lt a b := (S.F.lt_iff a b).mpr ⟨hab, heq⟩
        have hb_pos : S.F.lt S.F.zero b := S.F.lt_of_le_of_lt ha hlt
        have h2_le : S.F.le (S.F.npow a 2) (S.F.npow b 2) := S.F.npow_le_npow ha hab 2
        have h3_lt : S.F.lt (S.F.npow a 3) (S.F.npow b 3) := by
          rw [S.F.npow_succ, S.F.npow_succ]
          exact S.F.lt_of_le_of_lt
            (S.F.mul_le_mul_of_nonneg_right ha h2_le)
            (S.F.mul_lt_mul_of_pos_left (S.F.npow_pos hb_pos 2) hlt)
        rw [h3] at h3_lt
        exact False.elim (S.F.lt_irrefl _ h3_lt)
    | inr hba =>
      by_cases heq : b = a
      · exact heq.symm
      · have hlt : S.F.lt b a := (S.F.lt_iff b a).mpr ⟨hba, heq⟩
        have ha_pos : S.F.lt S.F.zero a := S.F.lt_of_le_of_lt hb hlt
        have h2_le : S.F.le (S.F.npow b 2) (S.F.npow a 2) := S.F.npow_le_npow hb hba 2
        have h3_lt : S.F.lt (S.F.npow b 3) (S.F.npow a 3) := by
          rw [S.F.npow_succ, S.F.npow_succ]
          exact S.F.lt_of_le_of_lt
            (S.F.mul_le_mul_of_nonneg_right hb h2_le)
            (S.F.mul_lt_mul_of_pos_left (S.F.npow_pos ha_pos 2) hlt)
        rw [h3] at h3_lt
        exact False.elim (S.F.lt_irrefl _ h3_lt)
  exact ⟨eq_of_cube _ _ (S.φ_nonneg _) (S.φ_nonneg _) h12,
         eq_of_cube _ _ (S.φ_nonneg _) (S.φ_nonneg _) h20⟩

/-- Exact cubic spectral upper bound on `U_CW(d)`: `φ(U_CW d)^3 ≤ 27 * (d - 1)^2`. -/
theorem φ_U_CW_cube_le (S : PlanarSpectralSystem) (d : Nat) (hd : 2 ≤ d) :
    S.F.le (S.F.npow (S.φ (U_CW d)) 3)
           (S.F.mul (S.F.ofNat 27) (S.F.npow (S.F.ofNat (d - 1)) 2)) := by
  have hm : 1 ≤ d - 1 := by omega
  have hres := S.φ_monotone _ _ (U_CW_restricts_from_three_wires d hd)
  rw [S.φ_dsum, S.φ_dsum] at hres
  have ⟨h12, h20⟩ := S.φ_wires_eq (d - 1) hm
  rw [h12, h20] at hres
  have h3x : S.F.add (S.φ (Wire01 (d - 1))) (S.F.add (S.φ (Wire01 (d - 1))) (S.φ (Wire01 (d - 1)))) =
             S.F.mul (S.F.ofNat 3) (S.φ (Wire01 (d - 1))) := by
    have hof3 : S.F.ofNat 3 = S.F.add S.F.one (S.F.add S.F.one S.F.one) := by
      simp [OrderedField.ofNat, S.F.zero_add, S.F.add_assoc]
    rw [hof3, S.F.right_distrib, S.F.right_distrib, S.F.one_mul]
  rw [h3x] at hres
  have hcube := S.F.npow_le_npow (S.φ_nonneg (U_CW d)) hres 3
  rw [S.F.npow_mul_distrib, ← S.F.ofNat_npow, S.φ_wire01 (d - 1) hm] at hcube
  exact hcube

/-- Exact logarithmic upper bound on `U_CW(d)`: `H(U_CW d) ≤ log2(d - 1) + (3/2) log2 3`. -/
theorem H_U_CW_le (S : PlanarSpectralSystem) (d : Nat) (hd : 2 ≤ d)
    (hpos : S.F.lt S.F.zero (S.φ (U_CW d))) :
    S.F.le (S.H (U_CW d))
           (S.F.add (S.L.log2 (S.F.ofNat (d - 1)))
                    (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)))) := by
  have hcube := S.φ_U_CW_cube_le d hd
  have hcube_pos : S.F.lt S.F.zero (S.F.npow (S.φ (U_CW d)) 3) := S.F.npow_pos hpos 3
  have hlog := S.L.log2_le_of_le _ _ hcube_pos hcube
  have hm_pos : S.F.lt S.F.zero (S.F.ofNat (d - 1)) := S.F.ofNat_pos (by omega)
  have h3_pos : S.F.lt S.F.zero (S.F.ofNat 3) := S.F.ofNat_pos (by omega)
  have h2_pos : S.F.lt S.F.zero (S.F.ofNat 2) := S.F.ofNat_pos (by omega)
  rw [S.L.log2_npow _ hpos 3,
      S.L.log2_mul _ _ (S.F.ofNat_pos (by omega)) (S.F.npow_pos hm_pos 2),
      show S.F.ofNat 27 = S.F.npow (S.F.ofNat 3) 3 from by rw [← S.F.ofNat_npow],
      S.L.log2_npow _ h3_pos 3,
      S.L.log2_npow _ hm_pos 2] at hlog
  -- Divide both sides by 2 > 0!
  have hdiv := S.F.div_le_div_of_pos_right h2_pos hlog
  have h_lhs : S.F.div (S.F.mul (S.F.ofNat 3) (S.L.log2 (S.φ (U_CW d)))) (S.F.ofNat 2) =
               S.H (U_CW d) := by
    simp only [H, OrderedField.div]
    rw [S.F.mul_assoc, S.F.mul_comm (S.L.log2 _) (S.F.inv _), ← S.F.mul_assoc]
  have h_rhs : S.F.div (S.F.add (S.F.mul (S.F.ofNat 3) (S.L.log2 (S.F.ofNat 3)))
                                (S.F.mul (S.F.ofNat 2) (S.L.log2 (S.F.ofNat (d - 1))))) (S.F.ofNat 2) =
               S.F.add (S.L.log2 (S.F.ofNat (d - 1)))
                       (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3))) := by
    simp only [OrderedField.div]
    rw [S.F.right_distrib, S.F.add_comm]
    congr 1
    · rw [S.F.mul_comm (S.F.ofNat 2), S.F.mul_assoc,
          S.F.mul_inv_cancel _ (S.F.ne_of_gt h2_pos), S.F.mul_one]
    · rw [S.F.mul_assoc, S.F.mul_comm (S.L.log2 _) (S.F.inv _), ← S.F.mul_assoc]
  rw [h_lhs, h_rhs] at hdiv
  exact hdiv

end PlanarSpectralSystem

private theorem nat_27_mul_pred_sq_lt_cube (d : Nat) (hd : 25 ≤ d) :
    27 * (d - 1) ^ 2 < d ^ 3 := by
  have h1 : d = (d - 25) + 25 := by omega
  generalize hk : d - 25 = k
  have hd_eq : d = k + 25 := by omega
  have hpred : d - 1 = k + 24 := by omega
  rw [hpred, hd_eq]
  have hsq : ∀ x a : Nat, (x + a) * (x + a) = x * x + (2 * a) * x + a * a := by
    intro x a
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    have hcomm : x * a = a * x := Nat.mul_comm x a
    have htwo : (2 * a) * x = a * x + a * x := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have hexp1 : (k + 25) ^ 3 = k * k * k + 75 * (k * k) + 1875 * k + 15625 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hsq k 25, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have c1 : k * k * 25 = 25 * (k * k) := Nat.mul_comm _ _
    have c2 : (2 * 25) * k * k = 50 * (k * k) := Nat.mul_assoc 50 k k
    have c3 : (2 * 25) * k * 25 = 1250 * k := by
      rw [Nat.mul_assoc, Nat.mul_comm k 25, ← Nat.mul_assoc]
    have c4 : 25 * 25 * k = 625 * k := rfl
    have c5 : 25 * 25 * 25 = 15625 := rfl
    omega
  have hexp2 : 27 * (k + 24) ^ 2 = 27 * (k * k) + 1296 * k + 15552 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hsq k 24, Nat.mul_add, Nat.mul_add]
    have c1 : 27 * ((2 * 24) * k) = 1296 * k := by rw [← Nat.mul_assoc]
    have c2 : 27 * (24 * 24) = 15552 := rfl
    omega
  rw [hexp1, hexp2]
  omega

private theorem nat_27_mul_sq_lt_cube (d : Nat) (hd : 28 ≤ d) :
    27 * d ^ 2 < d ^ 3 := by
  have h1 : d ^ 3 = d * d ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.mul_comm (d * d) d]
  rw [h1]
  have hsq : 0 < d ^ 2 := by
    have : 0 < d := by omega
    exact Nat.pos_of_ne_zero (by intro h; have := (Nat.pow_eq_zero.mp h).1; omega)
  exact Nat.mul_lt_mul_of_pos_right (by omega) hsq

/-- **PILLAR 1 (`theorem_2d_triangle_3way_fan_beats_all_bipartite_cuts`)**:
    1. `[机证]` Unconditional: for every `d ≥ 2` and every `OrderedField K`, both `Y_diag d`
       and `U_CW d` have IDENTICAL exact bipartite cut rank `d` on all 3 cuts `{O}|{P1,P2}`,
       `{P1}|{O,P2}`, `{P2}|{O,P1}`.
    2. `[机证-条件于ATG公理]` For EVERY `S : PlanarSpectralSystem`:
       - Sharp threshold (`d ≥ 25`): `S.φ (U_CW d) < S.φ (Y_diag d)` (and `S.H (U_CW d) < S.H (Y_diag d)`
         whenever `0 < S.φ (U_CW d)`).
       - Exact `d ≥ 28` gap: `S.H (Y_diag d) - S.H (U_CW d) ≥ (1/2) log2 d - (3/2) log2 3 > 0`,
         and for every target gap `G : Nat`, taking `d = 27 * 4 ^ (G + 1)` achieves
         `S.H (Y_diag d) - S.H (U_CW d) ≥ G` (unbounded separation `→ ∞`)! -/
theorem theorem_2d_triangle_3way_fan_beats_all_bipartite_cuts
    (S : PlanarSpectralSystem) :
    -- (1) Identical bipartite cut ranks across all 3 cuts for all d ≥ 2
    (∀ d, 2 ≤ d →
      (ExactRowRank S.F (flatten0 S.F (Y_diag d)) ∧
       ExactRowRank S.F (flatten1 S.F (Y_diag d)) ∧
       ExactRowRank S.F (flatten2 S.F (Y_diag d))) ∧
      (ExactRowRank S.F (flatten0 S.F (U_CW d)) ∧
       ExactRowRank S.F (flatten1 S.F (U_CW d)) ∧
       ExactRowRank S.F (flatten2 S.F (U_CW d)))) ∧
    -- (2) Strict spectral separation for all d ≥ 25 (sharp) and hence all d ≥ 28
    (∀ d, 25 ≤ d → S.F.lt (S.φ (U_CW d)) (S.φ (Y_diag d))) ∧
    -- (3) Explicit (1/2) log2 d - (3/2) log2 3 > 0 gap for all d ≥ 28
    (∀ d, 28 ≤ d → S.F.lt S.F.zero (S.φ (U_CW d)) →
      S.F.lt S.F.zero
        (S.F.sub (S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                 (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)))) ∧
      S.F.le (S.F.sub (S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                      (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3))))
             (S.F.sub (S.H (Y_diag d)) (S.H (U_CW d)))) ∧
    -- (4) Unbounded gap: for every G : Nat, ∃ d ≥ 28 with H(Y_diag d) - H(U_CW d) ≥ G
    (∀ G : Nat, ∃ d : Nat, 28 ≤ d ∧
      (S.F.lt S.F.zero (S.φ (U_CW d)) →
        S.F.le (S.F.ofNat G) (S.F.sub (S.H (Y_diag d)) (S.H (U_CW d))))) := by
  have h1 : ∀ d, 2 ≤ d →
      (ExactRowRank S.F (flatten0 S.F (Y_diag d)) ∧
       ExactRowRank S.F (flatten1 S.F (Y_diag d)) ∧
       ExactRowRank S.F (flatten2 S.F (Y_diag d))) ∧
      (ExactRowRank S.F (flatten0 S.F (U_CW d)) ∧
       ExactRowRank S.F (flatten1 S.F (U_CW d)) ∧
       ExactRowRank S.F (flatten2 S.F (U_CW d))) := by
    intro d hd
    exact ⟨Y_diag_all_cuts_rank_d S.F d (by omega), U_CW_all_cuts_rank_d S.F d hd⟩
  have h2 : ∀ d, 25 ≤ d → S.F.lt (S.φ (U_CW d)) (S.φ (Y_diag d)) := by
    intro d hd
    have hcube := S.φ_U_CW_cube_le d (by omega)
    have hnat : 27 * (d - 1) ^ 2 < d ^ 3 := nat_27_mul_pred_sq_lt_cube d hd
    have hltK := S.F.ofNat_lt_ofNat hnat
    rw [S.F.ofNat_mul, S.F.ofNat_npow, S.F.ofNat_npow, ← S.φ_diag d (by omega)] at hltK
    exact S.F.lt_of_npow3_lt (S.φ_nonneg _) (S.F.lt_of_le_of_lt hcube hltK)
  have h_gap_lb : ∀ d, 28 ≤ d → S.F.lt S.F.zero (S.φ (U_CW d)) →
      S.F.lt S.F.zero
        (S.F.sub (S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                 (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)))) ∧
      S.F.le (S.F.sub (S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                      (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3))))
             (S.F.sub (S.H (Y_diag d)) (S.H (U_CW d))) := by
    intro d hd hpos
    have h2_pos : S.F.lt S.F.zero (S.F.ofNat 2) := S.F.ofNat_pos (by omega)
    have h3_pos : S.F.lt S.F.zero (S.F.ofNat 3) := S.F.ofNat_pos (by omega)
    have hd_pos : S.F.lt S.F.zero (S.F.ofNat d) := S.F.ofNat_pos (by omega)
    have hpred_pos : S.F.lt S.F.zero (S.F.ofNat (d - 1)) := S.F.ofNat_pos (by omega)
    -- Part A: (1/2) log2 d > (3/2) log2 3 since d > 27 = 3^3
    have hd27 : S.F.lt (S.F.ofNat 27) (S.F.ofNat d) := S.F.ofNat_lt_ofNat (by omega)
    have hlog27 : S.F.lt (S.L.log2 (S.F.ofNat 27)) (S.L.log2 (S.F.ofNat d)) :=
      S.L.log2_lt_of_lt _ _ (S.F.ofNat_pos (by omega)) hd27
    rw [show S.F.ofNat 27 = S.F.npow (S.F.ofNat 3) 3 from by rw [← S.F.ofNat_npow],
        S.L.log2_npow _ h3_pos 3] at hlog27
    have hhalf_pos : S.F.lt S.F.zero (S.F.div S.F.one (S.F.ofNat 2)) :=
      S.F.div_pos S.F.zero_lt_one h2_pos
    have hmul_lt := S.F.mul_lt_mul_of_pos_left hhalf_pos hlog27
    have h3half : S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.F.mul (S.F.ofNat 3) (S.L.log2 (S.F.ofNat 3))) =
                  S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)) := by
      simp only [OrderedField.div]
      rw [S.F.one_mul, ← S.F.mul_assoc, S.F.mul_comm (S.F.inv _) (S.F.ofNat 3)]
    rw [h3half] at hmul_lt
    have hpos_gap := (S.F.sub_pos_iff).mpr hmul_lt
    -- Part B: H(Y_diag d) - H(U_CW d) ≥ (3/2) log2 d - (log2 d + (3/2) log2 3) = (1/2) log2 d - (3/2) log2 3
    have hU := S.H_U_CW_le d (by omega) hpos
    have hlog_pred_le : S.F.le (S.L.log2 (S.F.ofNat (d - 1))) (S.L.log2 (S.F.ofNat d)) :=
      S.L.log2_le_of_le _ _ hpred_pos (S.F.ofNat_le_ofNat (by omega))
    have hU2 : S.F.le (S.H (U_CW d))
        (S.F.add (S.L.log2 (S.F.ofNat d))
                 (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)))) :=
      S.F.le_trans _ _ _ hU (S.F.add_le_add_right _ hlog_pred_le)
    have hneg := S.F.neg_le_neg hU2
    have hsub_le := S.F.add_le_add_left _ _ (S.H (Y_diag d)) hneg
    have hY := S.H_diag d (by omega)
    have hident :
        S.F.sub (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                (S.F.add (S.L.log2 (S.F.ofNat d))
                         (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)))) =
        S.F.sub (S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3))) := by
      have h3m2 : S.F.sub (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) S.F.one =
                  S.F.div S.F.one (S.F.ofNat 2) := by
        have h2eq : S.F.ofNat 3 = S.F.add S.F.one (S.F.ofNat 2) := by
          simp [OrderedField.ofNat, S.F.zero_add, S.F.add_comm]
        simp only [OrderedField.sub, OrderedField.div]
        rw [h2eq, S.F.right_distrib, S.F.mul_inv_cancel _ (S.F.ne_of_gt h2_pos),
            S.F.add_assoc, S.F.add_right_neg, S.F.add_zero]
      simp only [OrderedField.sub] at h3m2 ⊢
      rw [S.F.neg_add, ← S.F.add_assoc]
      congr 1
      have h1 : S.F.add (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                        (S.F.neg (S.L.log2 (S.F.ofNat d))) =
                S.F.mul (S.F.add (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.F.neg S.F.one))
                        (S.L.log2 (S.F.ofNat d)) := by
        rw [S.F.right_distrib, S.F.neg_mul, S.F.one_mul]
      rw [h1, h3m2]
    change S.F.le (S.F.sub (S.H (Y_diag d)) _) (S.F.sub (S.H (Y_diag d)) (S.H (U_CW d))) at hsub_le
    rw [hY, hident] at hsub_le
    rw [← hY] at hsub_le
    exact ⟨hpos_gap, hsub_le⟩
  have h4 : ∀ G : Nat, ∃ d : Nat, 28 ≤ d ∧
      (S.F.lt S.F.zero (S.φ (U_CW d)) →
        S.F.le (S.F.ofNat G) (S.F.sub (S.H (Y_diag d)) (S.H (U_CW d)))) := by
    intro G
    let d := 27 * 4 ^ (G + 1)
    have hd28 : 28 ≤ d := by
      have hpow : 4 ≤ 4 ^ (G + 1) := by
        induction G with
        | zero => decide
        | succ k ih =>
          rw [Nat.pow_succ]
          omega
      dsimp only [d]
      omega
    refine ⟨d, hd28, ?_⟩
    intro hpos
    have ⟨_, hlb⟩ := h_gap_lb d hd28 hpos
    -- Evaluate (1/2) log2 (27 * 4^(G+1)) - (3/2) log2 3 = G + 1 ≥ G!
    have h2_pos : S.F.lt S.F.zero (S.F.ofNat 2) := S.F.ofNat_pos (by omega)
    have h3_pos : S.F.lt S.F.zero (S.F.ofNat 3) := S.F.ofNat_pos (by omega)
    have h4pow_eq : 4 ^ (G + 1) = 2 ^ (2 * (G + 1)) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    have hlog_d : S.L.log2 (S.F.ofNat d) =
        S.F.add (S.F.mul (S.F.ofNat 3) (S.L.log2 (S.F.ofNat 3)))
                (S.F.ofNat (2 * (G + 1))) := by
      dsimp only [d]
      rw [h4pow_eq, S.F.ofNat_mul,
          S.L.log2_mul _ _ (S.F.ofNat_pos (by omega)) (S.F.ofNat_pos (Nat.one_le_two_pow)),
          show S.F.ofNat 27 = S.F.npow (S.F.ofNat 3) 3 from by rw [← S.F.ofNat_npow],
          S.L.log2_npow _ h3_pos 3, S.L.log2_pow2]
    have hval :
        S.F.sub (S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat d)))
                (S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3))) =
        S.F.ofNat (G + 1) := by
      rw [hlog_d, S.F.left_distrib]
      have hterm1 : S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.F.mul (S.F.ofNat 3) (S.L.log2 (S.F.ofNat 3))) =
                    S.F.mul (S.F.div (S.F.ofNat 3) (S.F.ofNat 2)) (S.L.log2 (S.F.ofNat 3)) := by
        simp only [OrderedField.div]
        rw [S.F.one_mul, ← S.F.mul_assoc, S.F.mul_comm (S.F.inv _) (S.F.ofNat 3)]
      have hterm2 : S.F.mul (S.F.div S.F.one (S.F.ofNat 2)) (S.F.ofNat (2 * (G + 1))) =
                    S.F.ofNat (G + 1) := by
        rw [S.F.ofNat_mul]
        simp only [OrderedField.div]
        rw [S.F.one_mul, ← S.F.mul_assoc, S.F.mul_comm (S.F.inv _) (S.F.ofNat 2),
            S.F.mul_inv_cancel _ (S.F.ne_of_gt h2_pos), S.F.one_mul]
      rw [hterm1, hterm2, S.F.add_comm, S.F.add_sub_cancel]
    rw [hval] at hlb
    exact S.F.le_trans _ _ _ (S.F.ofNat_le_ofNat (by omega)) hlb
  exact ⟨h1, h2, h_gap_lb, h4⟩

/-! ## Part 2 (Pillar 2): Unconditional `F_2` Direction Codes, Forney-Trott Cut Rank & Collapse -/

/-- Elements of `F_2^c` as functions `Fin c → Bool`. -/
abbrev Vec2 (c : Nat) := Fin c → Bool

def zeroVec (c : Nat) : Vec2 c := fun _ => false

def xorVec {c : Nat} (u v : Vec2 c) : Vec2 c := fun i => xor (u i) (v i)

def basisVec {c : Nat} (k : Fin c) : Vec2 c := fun i => i == k

/-- Boolean equality decision on `Vec2 c`. -/
def vecEqAux : (k : Nat) → (Fin k → Bool) → (Fin k → Bool) → Bool
  | 0, _, _ => true
  | k + 1, u, v =>
    (u ⟨k, Nat.lt_succ_self k⟩ == v ⟨k, Nat.lt_succ_self k⟩) &&
    vecEqAux k (fun i => u i.castSucc) (fun i => v i.castSucc)

def vecEq {c : Nat} (u v : Vec2 c) : Bool := vecEqAux c u v

theorem vecEqAux_iff (k : Nat) (u v : Vec2 k) : vecEqAux k u v = true ↔ u = v := by
  induction k with
  | zero =>
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; rfl
  | succ m ih =>
    simp only [vecEqAux, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨hlast, hrest⟩
      have hpre := (ih (fun i => u i.castSucc) (fun i => v i.castSucc)).mp hrest
      funext i
      by_cases hi : i.val = m
      · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
        rw [this]; exact hlast
      · have hlt : i.val < m := by omega
        have := congrFun hpre ⟨i.val, hlt⟩
        exact this
    · intro heq
      subst heq
      exact ⟨rfl, (ih _ _).mpr rfl⟩

theorem vecEq_iff {c : Nat} (u v : Vec2 c) : vecEq u v = true ↔ u = v :=
  vecEqAux_iff c u v

theorem vecEq_self {c : Nat} (u : Vec2 c) : vecEq u u = true := (vecEq_iff u u).mpr rfl

/-- Inner product `<u, v> ∈ F_2`. -/
def innerAux : (k : Nat) → Vec2 k → Vec2 k → Bool
  | 0, _, _ => false
  | k + 1, u, v =>
    xor (innerAux k (fun i => u i.castSucc) (fun i => v i.castSucc))
        (u ⟨k, Nat.lt_succ_self k⟩ && v ⟨k, Nat.lt_succ_self k⟩)

def inner {c : Nat} (u v : Vec2 c) : Bool := innerAux c u v

theorem xorVec_comm {c : Nat} (u v : Vec2 c) : xorVec u v = xorVec v u := by
  funext i; simp only [xorVec]; cases u i <;> cases v i <;> rfl

theorem xorVec_assoc {c : Nat} (u v w : Vec2 c) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; simp only [xorVec]; cases u i <;> cases v i <;> cases w i <;> rfl

theorem xorVec_zero_left {c : Nat} (u : Vec2 c) : xorVec (zeroVec c) u = u := by
  funext i; simp only [xorVec, zeroVec]; cases u i <;> rfl

theorem xorVec_zero_right {c : Nat} (u : Vec2 c) : xorVec u (zeroVec c) = u := by
  funext i; simp only [xorVec, zeroVec]; cases u i <;> rfl

theorem xorVec_self {c : Nat} (u : Vec2 c) : xorVec u u = zeroVec c := by
  funext i; simp only [xorVec, zeroVec]; cases u i <;> rfl

theorem xorVec_cancel_left {c : Nat} (a u v : Vec2 c) (h : xorVec a u = xorVec a v) : u = v := by
  have h1 := congrArg (xorVec a) h
  rw [← xorVec_assoc, ← xorVec_assoc, xorVec_self, xorVec_zero_left, xorVec_zero_left] at h1
  exact h1

theorem innerAux_zero_right (k : Nat) (u : Vec2 k) : innerAux k u (zeroVec k) = false := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [innerAux]
    have hpre : (fun i : Fin m => zeroVec (m + 1) i.castSucc) = zeroVec m := rfl
    have hlast : zeroVec (m + 1) ⟨m, Nat.lt_succ_self m⟩ = false := rfl
    rw [hpre, hlast, ih]; simp

theorem innerAux_zero_left (k : Nat) (v : Vec2 k) : innerAux k (zeroVec k) v = false := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [innerAux]
    have hpre : (fun i : Fin m => zeroVec (m + 1) i.castSucc) = zeroVec m := rfl
    have hlast : zeroVec (m + 1) ⟨m, Nat.lt_succ_self m⟩ = false := rfl
    rw [hpre, hlast, ih]; simp

theorem inner_zero_right {c : Nat} (u : Vec2 c) : inner u (zeroVec c) = false :=
  innerAux_zero_right c u

theorem innerAux_xor_right (k : Nat) (u v w : Vec2 k) :
    innerAux k u (xorVec v w) = xor (innerAux k u v) (innerAux k u w) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [innerAux, xorVec]
    have h1 := ih (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => w i.castSucc)
    change xor (innerAux m (fun i => u i.castSucc) (xorVec (fun i => v i.castSucc) (fun i => w i.castSucc)))
               (u ⟨m, Nat.lt_succ_self m⟩ && xor (v ⟨m, Nat.lt_succ_self m⟩) (w ⟨m, Nat.lt_succ_self m⟩)) = _
    rw [h1]
    cases innerAux m (fun i => u i.castSucc) (fun i => v i.castSucc) <;>
    cases innerAux m (fun i => u i.castSucc) (fun i => w i.castSucc) <;>
    cases u ⟨m, Nat.lt_succ_self m⟩ <;>
    cases v ⟨m, Nat.lt_succ_self m⟩ <;>
    cases w ⟨m, Nat.lt_succ_self m⟩ <;> rfl

theorem inner_xor_right {c : Nat} (u v w : Vec2 c) :
    inner u (xorVec v w) = xor (inner u v) (inner u w) :=
  innerAux_xor_right c u v w

theorem innerAux_xor_left (k : Nat) (u v w : Vec2 k) :
    innerAux k (xorVec u v) w = xor (innerAux k u w) (innerAux k v w) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [innerAux, xorVec]
    have h1 := ih (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => w i.castSucc)
    change xor (innerAux m (xorVec (fun i => u i.castSucc) (fun i => v i.castSucc)) (fun i => w i.castSucc))
               (xor (u ⟨m, Nat.lt_succ_self m⟩) (v ⟨m, Nat.lt_succ_self m⟩) && w ⟨m, Nat.lt_succ_self m⟩) = _
    rw [h1]
    cases innerAux m (fun i => u i.castSucc) (fun i => w i.castSucc) <;>
    cases innerAux m (fun i => v i.castSucc) (fun i => w i.castSucc) <;>
    cases u ⟨m, Nat.lt_succ_self m⟩ <;>
    cases v ⟨m, Nat.lt_succ_self m⟩ <;>
    cases w ⟨m, Nat.lt_succ_self m⟩ <;> rfl

theorem inner_xor_left {c : Nat} (u v w : Vec2 c) :
    inner (xorVec u v) w = xor (inner u w) (inner v w) :=
  innerAux_xor_left c u v w

theorem inner_basisVec_aux (k : Nat) (j : Fin k) (v : Vec2 k) :
    innerAux k (basisVec j) v = v j := by
  induction k with
  | zero => exact j.elim0
  | succ m ih =>
    simp only [innerAux]
    by_cases hjm : j.val = m
    · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      subst hj_eq
      have hrest : innerAux m (fun i => basisVec ⟨m, Nat.lt_succ_self m⟩ i.castSucc)
                              (fun i => v i.castSucc) = false := by
        have hzero : (fun i : Fin m => basisVec ⟨m, Nat.lt_succ_self m⟩ i.castSucc) = zeroVec m := by
          funext i
          simp only [basisVec, zeroVec, Fin.castSucc, beq_eq_false_iff_ne]
          intro heq
          have hv := congrArg Fin.val heq
          simp at hv
          omega
        rw [hzero]
        exact innerAux_zero_left m _
      rw [hrest]
      simp [basisVec]
    · have hj_lt : j.val < m := by omega
      let j' : Fin m := ⟨j.val, hj_lt⟩
      have hlast : basisVec j ⟨m, Nat.lt_succ_self m⟩ = false := by
        simp only [basisVec, beq_eq_false_iff_ne]
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      have hpre : (fun i : Fin m => basisVec j i.castSucc) = basisVec j' := by
        funext i
        simp only [basisVec, j']
        by_cases h : i.val = j.val
        · have h1 : i.castSucc = j := Fin.ext h
          have h2 : i = ⟨j.val, hj_lt⟩ := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : i.castSucc ≠ j := fun heq => h (congrArg Fin.val heq)
          have h2 : i ≠ ⟨j.val, hj_lt⟩ := fun heq => h (congrArg Fin.val heq)
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      rw [hpre, ih j' (fun i => v i.castSucc), hlast]
      simp only [Bool.false_and, Bool.xor_false]
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      rw [hj_eq]

theorem inner_basisVec {c : Nat} (j : Fin c) (v : Vec2 c) :
    inner (basisVec j) v = v j :=
  inner_basisVec_aux c j v

/-- Duplicate-free predicate on lists. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem NoDup.filter {α : Type} {xs : List α} (p : α → Bool) (h : NoDup xs) :
    NoDup (xs.filter p) := by
  induction h with
  | nil => exact NoDup.nil
  | cons hnot _ ih =>
    simp only [List.filter]
    split
    · exact NoDup.cons (fun hmem => hnot (List.mem_filter.mp hmem).1) ih
    · exact ih

theorem NoDup.map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (h : NoDup xs) : NoDup (xs.map f) := by
  induction h with
  | nil => exact NoDup.nil
  | cons hnot _ ih =>
    apply NoDup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      rw [hinj _ _ hfy] at hy
      exact hnot hy
    · exact ih

theorem NoDup.append {α : Type} {xs ys : List α} (hx : NoDup xs) (hy : NoDup ys)
    (hdisj : ∀ x, x ∈ xs → x ∉ ys) : NoDup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons hnot _ ih =>
    simp only [List.cons_append]
    apply NoDup.cons
    · intro hmem
      cases List.mem_append.mp hmem with
      | inl h1 => exact hnot h1
      | inr h2 => exact hdisj _ (List.Mem.head _) h2
    · exact ih (fun x hx => hdisj x (List.Mem.tail _ hx))

theorem nodup_length_le {α : Type} {xs ys : List α} (hx : NoDup xs) (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction hx generalizing ys with
  | nil => simp
  | cons hnot hrest ih =>
    rename_i x0 xs0
    have hmem : x0 ∈ ys := hsub x0 (List.Mem.head _)
    have hex : ∃ l1 l2, ys = l1 ++ x0 :: l2 := List.append_of_mem hmem
    rcases hex with ⟨l1, l2, hys⟩
    subst hys
    have hsub' : ∀ y, y ∈ xs0 → y ∈ l1 ++ l2 := by
      intro y hy
      have h1 := hsub y (List.Mem.tail _ hy)
      rcases List.mem_append.mp h1 with hL | hR
      · exact List.mem_append.mpr (Or.inl hL)
      · cases hR with
        | head => exact False.elim (hnot hy)
        | tail _ hR' => exact List.mem_append.mpr (Or.inr hR')
    have hle := ih hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

theorem nodup_length_eq_of_equiv {α : Type} {xs ys : List α}
    (hx : NoDup xs) (hy : NoDup ys) (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (nodup_length_le hx (fun x h => (hiff x).mp h))
    (nodup_length_le hy (fun x h => (hiff x).mpr h))

/-- Bijection between two duplicate-free lists implies equal length! -/
theorem nodup_card_eq_of_bij {α β : Type} {xs : List α} {ys : List β}
    (hx : NoDup xs) (hy : NoDup ys)
    (f : α → β) (g : β → α)
    (hf : ∀ a, a ∈ xs → f a ∈ ys)
    (hg : ∀ b, b ∈ ys → g b ∈ xs)
    (hfg : ∀ a, a ∈ xs → g (f a) = a)
    (hgf : ∀ b, b ∈ ys → f (g b) = b) :
    xs.length = ys.length := by
  have hmap_nd : NoDup (xs.map f) := by
    have aux : ∀ (l : List α), NoDup l → (∀ a, a ∈ l → a ∈ xs) → NoDup (l.map f) := by
      intro l hl hsub
      induction hl with
      | nil => exact NoDup.nil
      | cons hnot hrest ih =>
        rename_i x0 xs0
        apply NoDup.cons
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
          have ha_eq : y = x0 := by
            have h1 := hfg x0 (hsub x0 (List.Mem.head _))
            have h2 := hfg y (hsub y (List.Mem.tail _ hy))
            rw [← h2, hfy, h1]
          rw [ha_eq] at hy
          exact hnot hy
        · exact ih (fun a ha => hsub a (List.Mem.tail _ ha))
    exact aux xs hx (fun _ h => h)
  have heq_len := nodup_length_eq_of_equiv hmap_nd hy (by
    intro b
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨a, ha, rfl⟩
      exact hf a ha
    · intro hb
      exact List.mem_map.mpr ⟨g b, hg b hb, hgf b hb⟩)
  rw [List.length_map] at heq_len
  exact heq_len

/-- Complete enumeration of `Vec2 c` (`2^c` distinct vectors). -/
def snocVec {c : Nat} (b : Bool) (u : Vec2 c) : Vec2 (c + 1) :=
  fun i => if h : i.val < c then u ⟨i.val, h⟩ else b

def allVecs : (c : Nat) → List (Vec2 c)
  | 0 => [zeroVec 0]
  | c + 1 => (allVecs c).map (snocVec false) ++ (allVecs c).map (snocVec true)

theorem snocVec_inj {c : Nat} {b1 b2 : Bool} {u1 u2 : Vec2 c}
    (h : snocVec b1 u1 = snocVec b2 u2) : b1 = b2 ∧ u1 = u2 := by
  have hb : b1 = b2 := by
    have h1 := congrFun h ⟨c, Nat.lt_succ_self c⟩
    simp [snocVec] at h1
    exact h1
  have hu : u1 = u2 := by
    funext i
    have h1 := congrFun h i.castSucc
    simp [snocVec, Fin.castSucc, i.isLt] at h1
    exact h1
  exact ⟨hb, hu⟩

theorem allVecs_nodup (c : Nat) : NoDup (allVecs c) := by
  induction c with
  | zero => exact NoDup.cons (by simp) NoDup.nil
  | succ m ih =>
    simp only [allVecs]
    apply NoDup.append
    · exact ih.map (fun _ _ h => (snocVec_inj h).2)
    · exact ih.map (fun _ _ h => (snocVec_inj h).2)
    · intro x hx hy
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, hv⟩
      have := (snocVec_inj hv).1
      cases this

theorem mem_allVecs (c : Nat) (v : Vec2 c) : v ∈ allVecs c := by
  induction c with
  | zero =>
    simp only [allVecs, List.mem_singleton]
    funext i; exact i.elim0
  | succ m ih =>
    simp only [allVecs, List.mem_append, List.mem_map]
    let u : Vec2 m := fun i => v i.castSucc
    have hu : u ∈ allVecs m := ih u
    have hrec : v = snocVec (v ⟨m, Nat.lt_succ_self m⟩) u := by
      funext i
      simp only [snocVec, u]
      split
      · rfl
      · rename_i hge
        have hilt : i.val < m + 1 := i.isLt
        have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
        rw [this]
    cases hb : v ⟨m, Nat.lt_succ_self m⟩
    · left; exact ⟨u, hu, by rw [hb] at hrec; exact hrec.symm⟩
    · right; exact ⟨u, hu, by rw [hb] at hrec; exact hrec.symm⟩

theorem allVecs_length (c : Nat) : (allVecs c).length = 2 ^ c := by
  induction c with
  | zero => rfl
  | succ m ih =>
    simp only [allVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Partition counting lemma: if `xs` is NoDup, `ys` is NoDup, `φ` maps `xs` into `ys`,
    and every `y ∈ ys` has exact fiber size `k`, then `ys.length * k = xs.length`. -/
theorem nodup_partition_card {α β : Type} (eqB : β → β → Bool)
    (heqB : ∀ b1 b2, eqB b1 b2 = true ↔ b1 = b2)
    {xs : List α} {ys : List β} (hx : NoDup xs) (hy : NoDup ys)
    (φ : α → β) (hmap : ∀ a, a ∈ xs → φ a ∈ ys)
    (k : Nat) (hfib : ∀ b, b ∈ ys → (xs.filter (fun a => eqB (φ a) b)).length = k) :
    ys.length * k = xs.length := by
  -- Induction on ys, generalizing xs!
  induction hy generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons a _ => exact False.elim (List.not_mem_nil (hmap a (List.Mem.head _)))
  | cons hnot hrest ih =>
    rename_i y0 ys'
    have hsplit : xs.length =
        (xs.filter (fun a => eqB (φ a) y0)).length +
        (xs.filter (fun a => !(eqB (φ a) y0))).length := by
      clear ih hmap hfib hx hnot hrest
      induction xs with
      | nil => simp
      | cons a as iha =>
        simp only [List.filter, List.length_cons]
        cases eqB (φ a) y0 <;> simp <;> omega
    have hfib0 : (xs.filter (fun a => eqB (φ a) y0)).length = k := hfib y0 (List.Mem.head _)
    let xs' := xs.filter (fun a => !(eqB (φ a) y0))
    have hx' : NoDup xs' := hx.filter _
    have hmap' : ∀ a, a ∈ xs' → φ a ∈ ys' := by
      intro a ha
      have hmem_xs : a ∈ xs := (List.mem_filter.mp ha).1
      have hne_b : (!(eqB (φ a) y0)) = true := (List.mem_filter.mp ha).2
      have hne : φ a ≠ y0 := by
        intro heq
        rw [(heqB _ _).mpr heq] at hne_b
        cases hne_b
      cases hmap a hmem_xs with
      | head => exact False.elim (hne rfl)
      | tail _ ht => exact ht
    have hfib' : ∀ b, b ∈ ys' → (xs'.filter (fun a => eqB (φ a) b)).length = k := by
      intro b hb
      have hby0 : b ≠ y0 := fun heq => hnot (heq ▸ hb)
      have heq_f : xs'.filter (fun a => eqB (φ a) b) = xs.filter (fun a => eqB (φ a) b) := by
        dsimp only [xs']
        clear ih hmap hfib hx hnot hrest hsplit hfib0 hmap' hx'
        induction xs with
        | nil => rfl
        | cons a as iha =>
          simp only [List.filter]
          cases h1 : eqB (φ a) y0
          · simp only [Bool.not_false, List.filter]
            cases eqB (φ a) b <;> simp [iha]
          · simp only [Bool.not_true]
            have hfa : φ a = y0 := (heqB _ _).mp h1
            have h2 : eqB (φ a) b = false := by
              cases h2b : eqB (φ a) b
              · rfl
              · exact False.elim (hby0 (((heqB _ _).mp h2b).symm.trans hfa))
            rw [h2]
            exact iha
      rw [heq_f]
      exact hfib b (List.Mem.tail _ hb)
    have hrec := ih hx' hmap' hfib'
    simp only [List.length_cons]
    rw [Nat.succ_mul, hrec, Nat.add_comm]
    rw [hsplit, hfib0]

/-- Finite `F_2`-linear code `C ≤ F_2^c`. -/
structure LinearCode (c : Nat) where
  mem : Vec2 c → Bool
  mem_zero : mem (zeroVec c) = true
  mem_xor : ∀ u v, mem u = true → mem v = true → mem (xorVec u v) = true

namespace LinearCode

def elems {c : Nat} (C : LinearCode c) : List (Vec2 c) := (allVecs c).filter C.mem

def card {c : Nat} (C : LinearCode c) : Nat := C.elems.length

theorem elems_nodup {c : Nat} (C : LinearCode c) : NoDup C.elems :=
  (allVecs_nodup c).filter C.mem

theorem mem_elems_iff {c : Nat} (C : LinearCode c) (v : Vec2 c) :
    v ∈ C.elems ↔ C.mem v = true := by
  simp only [elems, List.mem_filter, mem_allVecs, true_and]

theorem card_pos {c : Nat} (C : LinearCode c) : 0 < C.card := by
  have hmem : zeroVec c ∈ C.elems := (C.mem_elems_iff _).mpr C.mem_zero
  cases h : C.elems with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp [card, h]

/-- Image of a `LinearCode c` under an `F_2`-linear map `φ : Vec2 c → Vec2 m`. -/
def imgCode {c m : Nat} (C : LinearCode c) (φ : Vec2 c → Vec2 m)
    (h0 : φ (zeroVec c) = zeroVec m)
    (hxor : ∀ u v, φ (xorVec u v) = xorVec (φ u) (φ v)) : LinearCode m where
  mem y := C.elems.any (fun x => vecEq (φ x) y)
  mem_zero := by
    rw [List.any_eq_true]
    exact ⟨zeroVec c, (C.mem_elems_iff _).mpr C.mem_zero, (vecEq_iff _ _).mpr h0⟩
  mem_xor y1 y2 h1 h2 := by
    rw [List.any_eq_true] at h1 h2 ⊢
    rcases h1 with ⟨x1, hx1, heq1⟩
    rcases h2 with ⟨x2, hx2, heq2⟩
    refine ⟨xorVec x1 x2, (C.mem_elems_iff _).mpr (C.mem_xor _ _ ((C.mem_elems_iff _).mp hx1) ((C.mem_elems_iff _).mp hx2)), ?_⟩
    rw [vecEq_iff, hxor, (vecEq_iff _ _).mp heq1, (vecEq_iff _ _).mp heq2]

theorem mem_imgCode_iff {c m : Nat} (C : LinearCode c) (φ : Vec2 c → Vec2 m)
    (h0 : φ (zeroVec c) = zeroVec m)
    (hxor : ∀ u v, φ (xorVec u v) = xorVec (φ u) (φ v)) (y : Vec2 m) :
    (C.imgCode φ h0 hxor).mem y = true ↔ ∃ x, C.mem x = true ∧ φ x = y := by
  simp only [imgCode, List.any_eq_true, mem_elems_iff, vecEq_iff]

/-- Kernel of an `F_2`-linear map `φ : Vec2 c → Vec2 m` restricted to `C`. -/
def kerCode {c m : Nat} (C : LinearCode c) (φ : Vec2 c → Vec2 m)
    (h0 : φ (zeroVec c) = zeroVec m)
    (hxor : ∀ u v, φ (xorVec u v) = xorVec (φ u) (φ v)) : LinearCode c where
  mem x := C.mem x && vecEq (φ x) (zeroVec m)
  mem_zero := by simp [C.mem_zero, h0, vecEq_self]
  mem_xor u v hu hv := by
    simp only [Bool.and_eq_true, vecEq_iff] at hu hv ⊢
    refine ⟨C.mem_xor u v hu.1 hv.1, ?_⟩
    rw [hxor, hu.2, hv.2, xorVec_self]

theorem mem_kerCode_iff {c m : Nat} (C : LinearCode c) (φ : Vec2 c → Vec2 m)
    (h0 : φ (zeroVec c) = zeroVec m)
    (hxor : ∀ u v, φ (xorVec u v) = xorVec (φ u) (φ v)) (x : Vec2 c) :
    (C.kerCode φ h0 hxor).mem x = true ↔ C.mem x = true ∧ φ x = zeroVec m := by
  simp only [kerCode, Bool.and_eq_true, vecEq_iff]

/-- **Master Rank-Nullity / Fiber-Counting Theorem on Finite `F_2`-Linear Codes (`[机证]`)**:
    `|img(C, φ)| * |ker(C, φ)| = |C|`. -/
theorem card_img_mul_ker {c m : Nat} (C : LinearCode c) (φ : Vec2 c → Vec2 m)
    (h0 : φ (zeroVec c) = zeroVec m)
    (hxor : ∀ u v, φ (xorVec u v) = xorVec (φ u) (φ v)) :
    (C.imgCode φ h0 hxor).card * (C.kerCode φ h0 hxor).card = C.card := by
  apply nodup_partition_card vecEq vecEq_iff C.elems_nodup (C.imgCode φ h0 hxor).elems_nodup φ
  · intro x hx
    rw [mem_elems_iff, mem_imgCode_iff]
    exact ⟨x, (C.mem_elems_iff _).mp hx, rfl⟩
  · intro y hy
    rcases (mem_imgCode_iff C φ h0 hxor y).mp ((mem_elems_iff _ _).mp hy) with ⟨x0, hx0, hfx0⟩
    -- Bijection between fiber {x ∈ C : φ x = y} and ker(C, φ): x ↦ xorVec x0 x!
    apply nodup_card_eq_of_bij (C.elems_nodup.filter _) (C.kerCode φ h0 hxor).elems_nodup
      (xorVec x0) (xorVec x0)
    · intro x hx
      have hmem_x : C.mem x = true := (C.mem_elems_iff _).mp (List.mem_filter.mp hx).1
      have hfx : φ x = y := (vecEq_iff _ _).mp (List.mem_filter.mp hx).2
      rw [mem_elems_iff, mem_kerCode_iff]
      refine ⟨C.mem_xor x0 x hx0 hmem_x, ?_⟩
      rw [hxor, hfx0, hfx, xorVec_self]
    · intro k hk
      have ⟨hmem_k, hfk⟩ := (mem_kerCode_iff C φ h0 hxor k).mp ((mem_elems_iff _ _).mp hk)
      rw [List.mem_filter, mem_elems_iff, vecEq_iff]
      refine ⟨C.mem_xor x0 k hx0 hmem_k, ?_⟩
      rw [hxor, hfx0, hfk, xorVec_zero_right]
    · intro x _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
    · intro k _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]

/-- Coordinate projection `π_S : Vec2 c → Vec2 c` (zeroing coordinates outside `S`). -/
def proj {c : Nat} (S : Fin c → Bool) (u : Vec2 c) : Vec2 c :=
  fun i => if S i then u i else false

def compCut {c : Nat} (S : Fin c → Bool) : Fin c → Bool := fun i => !(S i)

theorem proj_zero {c : Nat} (S : Fin c → Bool) : proj S (zeroVec c) = zeroVec c := by
  funext i; simp [proj, zeroVec]

theorem proj_xor {c : Nat} (S : Fin c → Bool) (u v : Vec2 c) :
    proj S (xorVec u v) = xorVec (proj S u) (proj S v) := by
  funext i; simp only [proj, xorVec]; cases S i <;> simp

theorem proj_idem {c : Nat} (S : Fin c → Bool) (u : Vec2 c) :
    proj S (proj S u) = proj S u := by
  funext i; simp only [proj]; cases S i <;> simp

theorem proj_comp_zero {c : Nat} (S : Fin c → Bool) (u : Vec2 c) :
    proj S (proj (compCut S) u) = zeroVec c := by
  funext i; simp only [proj, compCut, zeroVec]; by_cases h : S i = true <;> simp [h]

theorem xor_proj_comp {c : Nat} (S : Fin c → Bool) (u : Vec2 c) :
    xorVec (proj S u) (proj (compCut S) u) = u := by
  funext i; simp only [proj, compCut, xorVec]; by_cases h : S i = true <;> cases u i <;> simp [h]

/-- Combine `u` on `S` and `v` on `S^c`. -/
def combine {c : Nat} (S : Fin c → Bool) (u v : Vec2 c) : Vec2 c :=
  xorVec (proj S u) (proj (compCut S) v)

theorem proj_combine_left {c : Nat} (S : Fin c → Bool) (u v : Vec2 c) :
    proj S (combine S u v) = proj S u := by
  rw [combine, proj_xor, proj_idem, proj_comp_zero, xorVec_zero_right]

theorem proj_combine_right {c : Nat} (S : Fin c → Bool) (u v : Vec2 c) :
    proj (compCut S) (combine S u v) = proj (compCut S) v := by
  have hcomp : compCut (compCut S) = S := by
    funext i; simp [compCut]
  rw [combine, proj_xor, proj_idem]
  have h0 : proj (compCut S) (proj S u) = zeroVec c := by
    have := proj_comp_zero (compCut S) u
    rw [hcomp] at this
    exact this
  rw [h0, xorVec_zero_left]

/-- Projected code `π_S C` and kernel `K_S = {x ∈ C : π_S x = 0}`. -/
def projCode {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : LinearCode c :=
  C.imgCode (proj S) (proj_zero S) (proj_xor S)

def cutKerCode {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : LinearCode c :=
  C.kerCode (proj S) (proj_zero S) (proj_xor S)

theorem card_proj_mul_cutKer {c : Nat} (C : LinearCode c) (S : Fin c → Bool) :
    (C.projCode S).card * (C.cutKerCode S).card = C.card :=
  C.card_img_mul_ker (proj S) (proj_zero S) (proj_xor S)

/-- Two rows `u1, u2 ∈ π_S C` belong to the same flattening block iff `u1 ⊕ u2 ∈ K_{S^c}`. -/
def sameRowBlock {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (u1 u2 : Vec2 c) : Bool :=
  (C.cutKerCode (compCut S)).mem (xorVec u1 u2)

/-- Canonical representative of each row-support block in `π_S C`:
    the FIRST element of `(C.projCode S).elems` in the same coset of `K_{S^c}`! -/
def blockRepsAux {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : List (Vec2 c) → List (Vec2 c)
  | [] => []
  | u :: us =>
    let rest := blockRepsAux C S us
    if rest.any (fun r => sameRowBlock C S u r) then rest else u :: rest

def blockReps {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : List (Vec2 c) :=
  blockRepsAux C S (C.projCode S).elems

/-- Exact Forney-Trott cut rank `r_{T_C}(S)` = number of disjoint all-ones blocks in `M_{T_C, S}`. -/
def cutRank {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : Nat :=
  (blockReps C S).length

theorem mem_cutKer_comp_proj {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (x : Vec2 c)
    (hx : (C.cutKerCode (compCut S)).mem x = true) : proj S x = x := by
  have ⟨_, hpc⟩ := (mem_kerCode_iff C (proj (compCut S)) _ _ x).mp hx
  have h := xor_proj_comp S x
  rw [hpc, xorVec_zero_right] at h
  exact h

theorem blockRepsAux_subset {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (l : List (Vec2 c)) :
    ∀ r, r ∈ blockRepsAux C S l → r ∈ l := by
  induction l with
  | nil => intro r hr; cases hr
  | cons u us ih =>
    intro r hr
    simp only [blockRepsAux] at hr
    split at hr
    · exact List.Mem.tail _ (ih r hr)
    · cases hr with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih r ht)

theorem blockRepsAux_nodup {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (l : List (Vec2 c)) :
    NoDup (blockRepsAux C S l) := by
  induction l with
  | nil => exact NoDup.nil
  | cons u us ih =>
    simp only [blockRepsAux]
    split
    · exact ih
    · rename_i hnot
      apply NoDup.cons _ ih
      intro hmem
      apply hnot
      rw [List.any_eq_true]
      refine ⟨u, hmem, ?_⟩
      simp only [sameRowBlock, xorVec_self]
      exact (C.cutKerCode (compCut S)).mem_zero

theorem blockRepsAux_pairwise_distinct {c : Nat} (C : LinearCode c) (S : Fin c → Bool)
    (l : List (Vec2 c)) :
    ∀ r1 r2, r1 ∈ blockRepsAux C S l → r2 ∈ blockRepsAux C S l →
      sameRowBlock C S r1 r2 = true → r1 = r2 := by
  induction l with
  | nil => intro _ _ h1; cases h1
  | cons u us ih =>
    intro r1 r2 h1 h2 hsame
    simp only [blockRepsAux] at h1 h2
    split at h1
    · rename_i hyes
      simp only [hyes, ↓reduceIte] at h2
      exact ih r1 r2 h1 h2 hsame
    · rename_i hno
      simp only [hno] at h2
      cases h1 with
      | head =>
        cases h2 with
        | head => rfl
        | tail _ ht2 =>
          exfalso; apply hno
          rw [List.any_eq_true]
          exact ⟨r2, ht2, hsame⟩
      | tail _ ht1 =>
        cases h2 with
        | head =>
          exfalso; apply hno
          rw [List.any_eq_true]
          rw [sameRowBlock, xorVec_comm] at hsame
          exact ⟨r1, ht1, hsame⟩
        | tail _ ht2 => exact ih r1 r2 ht1 ht2 hsame

theorem blockRepsAux_covers {c : Nat} (C : LinearCode c) (S : Fin c → Bool)
    (l : List (Vec2 c)) :
    ∀ u, u ∈ l → ∃ r, r ∈ blockRepsAux C S l ∧ sameRowBlock C S u r = true := by
  induction l with
  | nil => intro u hu; cases hu
  | cons x xs ih =>
    intro u hu
    simp only [blockRepsAux]
    split
    · rename_i hyes
      cases hu with
      | head =>
        rcases List.any_eq_true.mp hyes with ⟨r, hr, hsame⟩
        exact ⟨r, hr, hsame⟩
      | tail _ ht => exact ih u ht
    · cases hu with
      | head =>
        refine ⟨x, List.Mem.head _, ?_⟩
        simp only [sameRowBlock, xorVec_self]
        exact (C.cutKerCode (compCut S)).mem_zero
      | tail _ ht =>
        rcases ih u ht with ⟨r, hr, hsame⟩
        exact ⟨r, List.Mem.tail _ hr, hsame⟩

/-- Map each `u ∈ π_S C` to its unique representative in `blockReps C S`. -/
def repOf {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (u : Vec2 c) : Vec2 c :=
  match (blockReps C S).find? (fun r => sameRowBlock C S u r) with
  | some r => r
  | none => zeroVec c

theorem repOf_spec {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (u : Vec2 c)
    (hu : u ∈ (C.projCode S).elems) :
    repOf C S u ∈ blockReps C S ∧ sameRowBlock C S u (repOf C S u) = true := by
  have hcov := blockRepsAux_covers C S (C.projCode S).elems u hu
  dsimp only [repOf, blockReps]
  cases hfind : (blockRepsAux C S (C.projCode S).elems).find? (fun r => sameRowBlock C S u r) with
  | none =>
    exfalso
    rcases hcov with ⟨r, hr, hsame⟩
    have := List.find?_eq_none.mp hfind r hr
    rw [hsame] at this
    exact this rfl
  | some r =>
    exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩

theorem sameRowBlock_trans {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (a b d : Vec2 c)
    (h1 : sameRowBlock C S a b = true) (h2 : sameRowBlock C S b d = true) :
    sameRowBlock C S a d = true := by
  simp only [sameRowBlock] at h1 h2 ⊢
  have hxor := (C.cutKerCode (compCut S)).mem_xor _ _ h1 h2
  have heq : xorVec (xorVec a b) (xorVec b d) = xorVec a d := by
    rw [xorVec_assoc, ← xorVec_assoc b b d, xorVec_self, xorVec_zero_left]
  rw [heq] at hxor
  exact hxor

/-- Exact block-counting formula: `r_{T_C}(S) * |K_{S^c}| = |π_S C|`. -/
theorem cutRank_mul_kerComp {c : Nat} (C : LinearCode c) (S : Fin c → Bool) :
    C.cutRank S * (C.cutKerCode (compCut S)).card = (C.projCode S).card := by
  apply nodup_partition_card vecEq vecEq_iff (C.projCode S).elems_nodup
    (blockRepsAux_nodup C S _) (repOf C S)
  · intro u hu; exact (repOf_spec C S u hu).1
  · intro r hr
    have hr_proj : r ∈ (C.projCode S).elems := blockRepsAux_subset C S _ r hr
    rcases (mem_imgCode_iff C (proj S) _ _ r).mp ((mem_elems_iff _ _).mp hr_proj) with ⟨x_r, hx_r, hpx_r⟩
    apply nodup_card_eq_of_bij ((C.projCode S).elems_nodup.filter _)
      (C.cutKerCode (compCut S)).elems_nodup (xorVec r) (xorVec r)
    · intro u hu
      have hu_proj : u ∈ (C.projCode S).elems := (List.mem_filter.mp hu).1
      have hrep_eq : repOf C S u = r := (vecEq_iff _ _).mp (List.mem_filter.mp hu).2
      have hsame := (repOf_spec C S u hu_proj).2
      rw [hrep_eq, sameRowBlock, xorVec_comm] at hsame
      exact (mem_elems_iff _ _).mpr hsame
    · intro k hk
      have hk_ker : (C.cutKerCode (compCut S)).mem k = true := (mem_elems_iff _ _).mp hk
      have ⟨hk_C, _⟩ := (mem_kerCode_iff C (proj (compCut S)) _ _ k).mp hk_ker
      have hpk : proj S k = k := mem_cutKer_comp_proj C S k hk_ker
      have hrk_proj : xorVec r k ∈ (C.projCode S).elems := by
        rw [mem_elems_iff]
        simp only [projCode]
        rw [mem_imgCode_iff]
        refine ⟨xorVec x_r k, C.mem_xor x_r k hx_r hk_C, ?_⟩
        rw [proj_xor, hpx_r, hpk]
      rw [List.mem_filter, vecEq_iff]
      refine ⟨hrk_proj, ?_⟩
      have ⟨hrep_mem, hrep_same⟩ := repOf_spec C S (xorVec r k) hrk_proj
      have hsame_r : sameRowBlock C S (xorVec r k) r = true := by
        simp only [sameRowBlock]
        have : xorVec (xorVec r k) r = k := by
          rw [xorVec_comm (xorVec r k), ← xorVec_assoc, xorVec_self, xorVec_zero_left]
        rw [this]
        exact hk_ker
      have hsame_rr : sameRowBlock C S (repOf C S (xorVec r k)) r = true := by
        have h1 : sameRowBlock C S (repOf C S (xorVec r k)) (xorVec r k) = true := by
          rw [sameRowBlock, xorVec_comm]; exact hrep_same
        exact sameRowBlock_trans C S _ _ _ h1 hsame_r
      exact blockRepsAux_pairwise_distinct C S _ _ _ hrep_mem hr hsame_rr
    · intro u _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
    · intro k _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]

/-- **FORNEY-TROTT EXACT CUT-RANK FORMULA (`[机证]` UNCONDITIONAL!)**:
    `r_{T_C}(S) * |C| = |π_S C| * |π_{S^c} C|`. -/
theorem theorem_forney_trott_cut_rank_identity {c : Nat} (C : LinearCode c) (S : Fin c → Bool) :
    C.cutRank S * C.card = (C.projCode S).card * (C.projCode (compCut S)).card := by
  have h1 := cutRank_mul_kerComp C S
  have h2 := card_proj_mul_cutKer C (compCut S)
  calc
    C.cutRank S * C.card
      = C.cutRank S * ((C.projCode (compCut S)).card * (C.cutKerCode (compCut S)).card) := by
          rw [h2]
    _ = (C.cutRank S * (C.cutKerCode (compCut S)).card) * (C.projCode (compCut S)).card := by
          rw [Nat.mul_comm (C.projCode (compCut S)).card, ← Nat.mul_assoc]
    _ = (C.projCode S).card * (C.projCode (compCut S)).card := by
          rw [h1]

theorem cutRank_pos {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : 0 < C.cutRank S := by
  have hft := theorem_forney_trott_cut_rank_identity C S
  have hp1 := (C.projCode S).card_pos
  have hp2 := (C.projCode (compCut S)).card_pos
  have hmul : 0 < (C.projCode S).card * (C.projCode (compCut S)).card := Nat.mul_pos hp1 hp2
  rw [← hft] at hmul
  exact Nat.pos_of_mul_pos_right hmul

/-- **Exact Linear-Algebraic Matrix Rank of Flattening `M_{T_C, S}` = `cutRank C S` (`[机证]`)**:
    Over ANY `OrderedField K`, the `|π_S C| × |π_{S^c} C|` flattening matrix of `T_C` has:
      (a) Rank `≤ cutRank C S` (explicit sum of `cutRank C S` rank-1 coset-block outer products), AND
      (b) An explicit `cutRank C S × cutRank C S` identity submatrix (hence full rank `≥ cutRank C S`). -/
def flatMat {K : Type} (F : OrderedField K) {c : Nat} (C : LinearCode c) (S : Fin c → Bool) :
    Fin (C.projCode S).card → Fin (C.projCode (compCut S)).card → K :=
  fun i j =>
    let u := (C.projCode S).elems.get ⟨i.val, i.isLt⟩
    let v := (C.projCode (compCut S)).elems.get ⟨j.val, j.isLt⟩
    if C.mem (combine S u v) then F.one else F.zero

theorem theorem_flattening_exact_matrix_rank {K : Type} (F : OrderedField K)
    {c : Nat} (C : LinearCode c) (S : Fin c → Bool) :
    MatrixRankLe F (C.cutRank S) (flatMat F C S) ∧
    (∃ (rIdx : Fin (C.cutRank S) → Fin (C.projCode S).card)
       (cIdx : Fin (C.cutRank S) → Fin (C.projCode (compCut S)).card),
       ∀ a b : Fin (C.cutRank S),
         flatMat F C S (rIdx a) (cIdx b) = if a = b then F.one else F.zero) := by
  let reps := blockReps C S
  have hreps_nd : NoDup reps := blockRepsAux_nodup C S _
  have hreps_sub : ∀ r, r ∈ reps → r ∈ (C.projCode S).elems := blockRepsAux_subset C S _
  -- Helper: u ∈ π_S C has (combine S u v ∈ C) ↔ (combine S (repOf C S u) v ∈ C)!
  have hblock_iff : ∀ u v, u ∈ (C.projCode S).elems → v ∈ (C.projCode (compCut S)).elems →
      (C.mem (combine S u v) = true ↔ C.mem (combine S (repOf C S u) v) = true) := by
    intro u v hu _
    have hsame := (repOf_spec C S u hu).2
    have ⟨hkerC, hkerPc⟩ := (mem_kerCode_iff C (proj (compCut S)) _ _ (xorVec u (repOf C S u))).mp hsame
    have hps_u : proj S u = u := by
      rcases (mem_imgCode_iff C (proj S) _ _ u).mp ((mem_elems_iff _ _).mp hu) with ⟨x, _, rfl⟩
      exact proj_idem S x
    have hps_r : proj S (repOf C S u) = repOf C S u := by
      have hr_mem := hreps_sub _ (repOf_spec C S u hu).1
      rcases (mem_imgCode_iff C (proj S) _ _ _).mp ((mem_elems_iff _ _).mp hr_mem) with ⟨x, _, hpx⟩
      rw [← hpx, proj_idem]
    have hcomb_xor : xorVec (combine S u v) (combine S (repOf C S u) v) = xorVec u (repOf C S u) := by
      simp only [combine]
      rw [hps_u, hps_r]
      have hcancel : xorVec (xorVec u (proj (compCut S) v)) (xorVec (repOf C S u) (proj (compCut S) v)) =
                     xorVec u (repOf C S u) := by
        rw [xorVec_assoc, ← xorVec_assoc (proj (compCut S) v),
            xorVec_comm (proj (compCut S) v) (repOf C S u),
            xorVec_assoc (repOf C S u), xorVec_self, xorVec_zero_right]
      exact hcancel
    constructor
    · intro h1
      have h2 := C.mem_xor _ _ h1 hkerC
      rw [← hcomb_xor, ← xorVec_assoc, xorVec_self, xorVec_zero_left] at h2
      exact h2
    · intro h1
      have h2 := C.mem_xor _ _ h1 hkerC
      rw [← hcomb_xor, xorVec_comm (combine S u v), ← xorVec_assoc, xorVec_self, xorVec_zero_left] at h2
      exact h2
  -- Part A: Rank ≤ cutRank C S via indicator outer products over t ∈ Fin (cutRank C S)
  have hle : MatrixRankLe F (C.cutRank S) (flatMat F C S) := by
    let P : Fin (C.projCode S).card → Fin (C.cutRank S) → K := fun i t =>
      let u := (C.projCode S).elems.get ⟨i.val, i.isLt⟩
      let r := reps.get ⟨t.val, t.isLt⟩
      if vecEq (repOf C S u) r then F.one else F.zero
    let Q : Fin (C.cutRank S) → Fin (C.projCode (compCut S)).card → K := fun t j =>
      let r := reps.get ⟨t.val, t.isLt⟩
      let v := (C.projCode (compCut S)).elems.get ⟨j.val, j.isLt⟩
      if C.mem (combine S r v) then F.one else F.zero
    refine ⟨P, Q, ?_⟩
    intro i j
    let u := (C.projCode S).elems.get ⟨i.val, i.isLt⟩
    let v := (C.projCode (compCut S)).elems.get ⟨j.val, j.isLt⟩
    have hu : u ∈ (C.projCode S).elems := List.get_mem _ _
    have hv : v ∈ (C.projCode (compCut S)).elems := List.get_mem _ _
    have hrep_mem : repOf C S u ∈ reps := (repOf_spec C S u hu).1
    -- Find unique index t0 in reps equal to repOf C S u
    have hidx : ∃ t0 : Fin (C.cutRank S), reps.get ⟨t0.val, t0.isLt⟩ = repOf C S u := by
      rcases List.get_of_mem hrep_mem with ⟨t0, ht0⟩
      exact ⟨t0, ht0⟩
    rcases hidx with ⟨t0, ht0⟩
    symm
    rw [sumFinF_single F (C.cutRank S) _ t0]
    · simp only [P, Q, flatMat]
      change F.mul (if vecEq (repOf C S u) (reps.get ⟨t0.val, t0.isLt⟩) then F.one else F.zero)
                   (if C.mem (combine S (reps.get ⟨t0.val, t0.isLt⟩) v) then F.one else F.zero) =
             if C.mem (combine S u v) then F.one else F.zero
      simp only [ht0, vecEq_self, ↓reduceIte, F.one_mul]
      by_cases hcv : C.mem (combine S u v) = true
      · have hrv := (hblock_iff u v hu hv).mp hcv
        simp [hcv, hrv]
      · have hrv : C.mem (combine S (repOf C S u) v) = false := by
          cases h : C.mem (combine S (repOf C S u) v)
          · rfl
          · exact False.elim (hcv ((hblock_iff u v hu hv).mpr h))
        have hcvf : C.mem (combine S u v) = false := by
          cases h : C.mem (combine S u v)
          · rfl
          · exact False.elim (hcv h)
        simp [hcvf, hrv]
    · intro t ht
      simp only [P]
      have hne : repOf C S u ≠ reps.get ⟨t.val, t.isLt⟩ := by
        intro heq
        rw [← ht0] at heq
        -- By NoDup reps, equal elements have equal indices!
        have hinj : ∀ (l : List (Vec2 c)), NoDup l → ∀ (a b : Fin l.length), l.get a = l.get b → a = b := by
          intro l hl
          induction hl with
          | nil => intro a; exact a.elim0
          | cons hnot _ ihl =>
            intro a b hab
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => rfl
              | succ b' =>
                simp at hab
                rw [hab] at hnot
                exact False.elim (hnot (List.get_mem _ b'))
            | succ a' =>
              cases b using Fin.cases with
              | zero =>
                simp at hab
                rw [← hab] at hnot
                exact False.elim (hnot (List.get_mem _ a'))
              | succ b' =>
                simp at hab
                exact congrArg Fin.succ (ihl a' b' hab)
        exact ht (hinj reps hreps_nd t0 t heq).symm
      have hveq : vecEq (repOf C S u) (reps.get ⟨t.val, t.isLt⟩) = false := by
        cases hv : vecEq (repOf C S u) (reps.get ⟨t.val, t.isLt⟩)
        · rfl
        · exact False.elim (hne ((vecEq_iff _ _).mp hv))
      change F.mul (if vecEq (repOf C S u) (reps.get ⟨t.val, t.isLt⟩) then F.one else F.zero) _ = F.zero
      simp only [hveq, Bool.false_eq_true, ↓reduceIte, F.zero_mul]
  -- Part B: Explicit cutRank × cutRank identity submatrix!
  have hsubmat : ∃ (rIdx : Fin (C.cutRank S) → Fin (C.projCode S).card)
                   (cIdx : Fin (C.cutRank S) → Fin (C.projCode (compCut S)).card),
                   ∀ a b : Fin (C.cutRank S),
                     flatMat F C S (rIdx a) (cIdx b) = if a = b then F.one else F.zero := by
    -- Helper: find index of an element in a list
    have findIdx : ∀ {α : Type} (eqA : α → α → Bool) (_ : ∀ x y, eqA x y = true ↔ x = y)
        (l : List α) (x : α), x ∈ l → ∃ idx : Fin l.length, l.get idx = x := by
      intro α _ _ l x hx
      exact List.get_of_mem hx
    -- For each a : Fin (cutRank C S), reps[a] ∈ π_S C, so pick x_a ∈ C with proj S x_a = reps[a],
    -- and let c_a = proj (compCut S) x_a ∈ π_{S^c} C!
    have hrow_ex : ∀ a : Fin (C.cutRank S),
        ∃ i : Fin (C.projCode S).card, (C.projCode S).elems.get i = reps.get a := by
      intro a
      exact List.get_of_mem (hreps_sub _ (List.get_mem reps a))
    have hcol_ex : ∀ b : Fin (C.cutRank S),
        ∃ j : Fin (C.projCode (compCut S)).card,
          C.mem (combine S (reps.get b) ((C.projCode (compCut S)).elems.get j)) = true := by
      intro b
      have hb_mem := hreps_sub _ (List.get_mem reps b)
      rcases (mem_imgCode_iff C (proj S) _ _ _).mp ((mem_elems_iff _ _).mp hb_mem) with ⟨x, hxC, hpx⟩
      have hpc_mem : proj (compCut S) x ∈ (C.projCode (compCut S)).elems := by
        rw [mem_elems_iff]
        dsimp only [projCode]
        rw [mem_imgCode_iff]
        exact ⟨x, hxC, rfl⟩
      rcases List.get_of_mem hpc_mem with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [hj, combine, ← hpx, proj_idem, proj_idem, xor_proj_comp]
      exact hxC
    -- Extract witnesses cleanly via Classical.choose (standard Lean)
    let rIdx : Fin (C.cutRank S) → Fin (C.projCode S).card := fun a => Classical.choose (hrow_ex a)
    let cIdx : Fin (C.cutRank S) → Fin (C.projCode (compCut S)).card := fun b => Classical.choose (hcol_ex b)
    refine ⟨rIdx, cIdx, ?_⟩
    intro a b
    have hr_eq : (C.projCode S).elems.get (rIdx a) = reps.get a := Classical.choose_spec (hrow_ex a)
    have hc_ok : C.mem (combine S (reps.get b) ((C.projCode (compCut S)).elems.get (cIdx b))) = true :=
      Classical.choose_spec (hcol_ex b)
    change (if C.mem (combine S ((C.projCode S).elems.get (rIdx a))
                                ((C.projCode (compCut S)).elems.get (cIdx b))) = true
            then F.one else F.zero) = _
    rw [hr_eq]
    by_cases hab : a = b
    · subst hab
      rw [hc_ok, if_pos rfl, if_pos rfl]
    · simp only [hab, ↓reduceIte]
      have hfalse : C.mem (combine S (reps.get a) ((C.projCode (compCut S)).elems.get (cIdx b))) = false := by
        cases hmem : C.mem (combine S (reps.get a) ((C.projCode (compCut S)).elems.get (cIdx b)))
        · rfl
        · exfalso
          -- If both (reps[a], v_b) and (reps[b], v_b) are in C, their XOR = (reps[a] ⊕ reps[b], 0) ∈ K_{S^c}!
          have hxorC := C.mem_xor _ _ hmem hc_ok
          have hra_proj : proj S (reps.get a) = reps.get a := by
            rcases (mem_imgCode_iff C (proj S) _ _ _).mp ((mem_elems_iff _ _).mp (hreps_sub _ (List.get_mem reps a))) with ⟨x, _, hx⟩
            rw [← hx, proj_idem]
          have hrb_proj : proj S (reps.get b) = reps.get b := by
            rcases (mem_imgCode_iff C (proj S) _ _ _).mp ((mem_elems_iff _ _).mp (hreps_sub _ (List.get_mem reps b))) with ⟨x, _, hx⟩
            rw [← hx, proj_idem]
          have hcancel : xorVec (combine S (reps.get a) ((C.projCode (compCut S)).elems.get (cIdx b)))
                                (combine S (reps.get b) ((C.projCode (compCut S)).elems.get (cIdx b))) =
                         xorVec (reps.get a) (reps.get b) := by
            simp only [combine]
            rw [hra_proj, hrb_proj, xorVec_assoc,
                ← xorVec_assoc (proj (compCut S) _),
                xorVec_comm (proj (compCut S) _) (reps.get b),
                xorVec_assoc (reps.get b), xorVec_self, xorVec_zero_right]
          rw [hcancel] at hxorC
          have hpc0 : proj (compCut S) (xorVec (reps.get a) (reps.get b)) = zeroVec c := by
            rw [proj_xor, ← hra_proj, ← hrb_proj]
            have hcomp : compCut (compCut S) = S := by funext i; simp [compCut]
            have h0a : proj (compCut S) (proj S (reps.get a)) = zeroVec c := by
              have := proj_comp_zero (compCut S) (reps.get a); rw [hcomp] at this; exact this
            have h0b : proj (compCut S) (proj S (reps.get b)) = zeroVec c := by
              have := proj_comp_zero (compCut S) (reps.get b); rw [hcomp] at this; exact this
            rw [h0a, h0b, xorVec_self]
          have hsame : sameRowBlock C S (reps.get a) (reps.get b) = true :=
            (mem_kerCode_iff C (proj (compCut S)) _ _ _).mpr ⟨hxorC, hpc0⟩
          have heq_val := blockRepsAux_pairwise_distinct C S _ _ _
            (List.get_mem reps a) (List.get_mem reps b) hsame
          -- NoDup reps ⇒ a = b, contradicting hab!
          have hinj : ∀ (l : List (Vec2 c)), NoDup l → ∀ (p q : Fin l.length), l.get p = l.get q → p = q := by
            intro l hl
            induction hl with
            | nil => intro p; exact p.elim0
            | cons hnot _ ihl =>
              intro p q hpq
              cases p using Fin.cases with
              | zero =>
                cases q using Fin.cases with
                | zero => rfl
                | succ q' => simp at hpq; rw [hpq] at hnot; exact False.elim (hnot (List.get_mem _ q'))
              | succ p' =>
                cases q using Fin.cases with
                | zero => simp at hpq; rw [← hpq] at hnot; exact False.elim (hnot (List.get_mem _ p'))
                | succ q' => simp at hpq; exact congrArg Fin.succ (ihl p' q' hpq)
          exact hab (hinj reps hreps_nd a b heq_val)
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hle, hsubmat⟩

/-- Affine coset `D = b* + C ≤ F_2^c`. -/
structure AffineCode (c : Nat) where
  shift : Vec2 c
  lin : LinearCode c

namespace AffineCode

def mem {c : Nat} (D : AffineCode c) (x : Vec2 c) : Bool :=
  D.lin.mem (xorVec D.shift x)

def elems {c : Nat} (D : AffineCode c) : List (Vec2 c) := (allVecs c).filter D.mem

def card {c : Nat} (D : AffineCode c) : Nat := D.elems.length

def projElems {c : Nat} (D : AffineCode c) (S : Fin c → Bool) : List (Vec2 c) :=
  (allVecs c).filter (fun y => D.elems.any (fun x => vecEq (proj S x) y))

theorem shift_in_affine {c : Nat} (D : AffineCode c) : D.mem D.shift = true := by
  simp only [mem, xorVec_self]
  exact D.lin.mem_zero

/-- Affine Coset Invariance (`[机证]`): shifting `C` to `D = b* + C` preserves `|D|`, `|π_S D|`,
    `|π_{S^c} D|`, and the exact flattening matrix up to row/column permutation! -/
theorem theorem_affine_coset_invariance {c : Nat} (D : AffineCode c) (S : Fin c → Bool) :
    D.card = D.lin.card ∧
    (D.projElems S).length = (D.lin.projCode S).card ∧
    (D.projElems (compCut S)).length = (D.lin.projCode (compCut S)).card ∧
    (∀ u v, D.mem (combine S (xorVec (proj S D.shift) u) (xorVec (proj (compCut S) D.shift) v)) =
            D.lin.mem (combine S u v)) := by
  have hcard : D.card = D.lin.card := by
    apply nodup_card_eq_of_bij ((allVecs_nodup c).filter D.mem) D.lin.elems_nodup
      (xorVec D.shift) (xorVec D.shift)
    · intro x hx
      rw [mem_elems_iff]
      exact (List.mem_filter.mp hx).2
    · intro x hx
      rw [List.mem_filter]
      refine ⟨mem_allVecs c _, ?_⟩
      simp only [mem, ← xorVec_assoc, xorVec_self, xorVec_zero_left]
      exact (D.lin.mem_elems_iff _).mp hx
    · intro x _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
    · intro x _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
  have hproj : ∀ T : Fin c → Bool, (D.projElems T).length = (D.lin.projCode T).card := by
    intro T
    apply nodup_card_eq_of_bij ((allVecs_nodup c).filter _) (D.lin.projCode T).elems_nodup
      (xorVec (proj T D.shift)) (xorVec (proj T D.shift))
    · intro y hy
      have hany := (List.mem_filter.mp hy).2
      rcases List.any_eq_true.mp hany with ⟨x, hxD, hpx⟩
      have hx_mem : D.lin.mem (xorVec D.shift x) = true := (List.mem_filter.mp hxD).2
      rw [mem_elems_iff]
      simp only [projCode]
      rw [mem_imgCode_iff]
      refine ⟨xorVec D.shift x, hx_mem, ?_⟩
      rw [proj_xor, (vecEq_iff _ _).mp hpx]
    · intro y hy
      rcases (mem_imgCode_iff D.lin (proj T) _ _ y).mp ((mem_elems_iff _ _).mp hy) with ⟨x, hxC, hpx⟩
      rw [List.mem_filter]
      refine ⟨mem_allVecs c _, ?_⟩
      rw [List.any_eq_true]
      refine ⟨xorVec D.shift x, ?_, ?_⟩
      · simp only [elems, List.mem_filter]
        refine ⟨mem_allVecs c _, ?_⟩
        simp only [mem, ← xorVec_assoc, xorVec_self, xorVec_zero_left]
        exact hxC
      · rw [vecEq_iff, proj_xor, hpx]
    · intro y _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
    · intro y _; rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
  have hmat : ∀ u v,
      D.mem (combine S (xorVec (proj S D.shift) u) (xorVec (proj (compCut S) D.shift) v)) =
      D.lin.mem (combine S u v) := by
    intro u v
    simp only [mem, combine]
    rw [proj_xor, proj_idem, proj_xor, proj_idem]
    have hshift : D.shift = xorVec (proj S D.shift) (proj (compCut S) D.shift) :=
      (xor_proj_comp S D.shift).symm
    have hsimp :
        xorVec D.shift (xorVec (xorVec (proj S D.shift) (proj S u))
                               (xorVec (proj (compCut S) D.shift) (proj (compCut S) v))) =
        xorVec (proj S u) (proj (compCut S) v) := by
      funext i
      have hs := congrFun hshift i
      simp only [xorVec] at hs ⊢
      rw [hs]
      cases proj S D.shift i <;> cases proj (compCut S) D.shift i <;>
      cases proj S u i <;> cases proj (compCut S) v i <;> rfl
    rw [hsimp]
  exact ⟨hcard, hproj S, hproj (compCut S), hmat⟩

/-- 2-point graph tensor cut rank `|f(D)| ∈ {1, 2}` for a pending PN query `f : Vec2 c → Bool`. -/
def queryCutRank {c : Nat} (D : AffineCode c) (f : Vec2 c → Bool) : Nat :=
  (if D.elems.any (fun b => !(f b)) then 1 else 0) +
  (if D.elems.any (fun b => f b) then 1 else 0)

/-- **Rank-1 Determination Equivalence (`[机证]` UNCONDITIONAL!)**:
    A pending PN query `f : Vec2 c → Bool` is uniquely determined on `D = b* + C` without
    resolving unknown directions IFF its 2-point cut rank `|f(D)| = 1`!
    Moreover, for an affine PN query `f(b) = xor α (inner w b)`, `|f(D)| = 1 ↔ w ∈ C^⊥`. -/
theorem theorem_rank1_determination_iff {c : Nat} (D : AffineCode c) (f : Vec2 c → Bool) :
    ((∃ y : Bool, ∀ b, D.mem b = true → f b = y) ↔ D.queryCutRank f = 1) ∧
    (D.queryCutRank f = 1 ∨ D.queryCutRank f = 2) := by
  have hne : D.shift ∈ D.elems := by
    rw [elems, List.mem_filter]
    exact ⟨mem_allVecs c _, D.shift_in_affine⟩
  have hor : D.elems.any (fun b => !(f b)) = true ∨ D.elems.any (fun b => f b) = true := by
    cases hfs : f D.shift
    · left; exact List.any_eq_true.mpr ⟨D.shift, hne, by simp [hfs]⟩
    · right; exact List.any_eq_true.mpr ⟨D.shift, hne, by simp [hfs]⟩
  have h12 : D.queryCutRank f = 1 ∨ D.queryCutRank f = 2 := by
    simp only [queryCutRank]
    cases h0 : D.elems.any (fun b => !(f b)) <;> cases h1 : D.elems.any (fun b => f b)
    · rcases hor with ha | hb <;> simp_all
    · left; rfl
    · left; rfl
    · right; rfl
  have hiff : (∃ y : Bool, ∀ b, D.mem b = true → f b = y) ↔ D.queryCutRank f = 1 := by
    constructor
    · rintro ⟨y, hy⟩
      simp only [queryCutRank]
      cases y
      · have hno1 : D.elems.any (fun b => f b) = false := by
          cases h : D.elems.any (fun b => f b)
          · rfl
          · rcases List.any_eq_true.mp h with ⟨b, hb, hfb⟩
            have h1 := hy b (List.mem_filter.mp hb).2
            rw [h1] at hfb; cases hfb
        have hyes0 : D.elems.any (fun b => !(f b)) = true :=
          List.any_eq_true.mpr ⟨D.shift, hne, by rw [hy D.shift D.shift_in_affine]; rfl⟩
        simp [hyes0, hno1]
      · have hno0 : D.elems.any (fun b => !(f b)) = false := by
          cases h : D.elems.any (fun b => !(f b))
          · rfl
          · rcases List.any_eq_true.mp h with ⟨b, hb, hfb⟩
            have h1 := hy b (List.mem_filter.mp hb).2
            rw [h1] at hfb; cases hfb
        have hyes1 : D.elems.any (fun b => f b) = true :=
          List.any_eq_true.mpr ⟨D.shift, hne, by rw [hy D.shift D.shift_in_affine]⟩
        simp [hno0, hyes1]
    · intro hr1
      simp only [queryCutRank] at hr1
      cases h0 : D.elems.any (fun b => !(f b)) <;> cases h1 : D.elems.any (fun b => f b)
      · rcases hor with ha | hb <;> simp_all
      · refine ⟨true, ?_⟩
        intro b hb
        cases hfb : f b
        · exfalso
          have : D.elems.any (fun x => !(f x)) = true :=
            List.any_eq_true.mpr ⟨b, List.mem_filter.mpr ⟨mem_allVecs c _, hb⟩, by simp [hfb]⟩
          rw [this] at h0; cases h0
        · rfl
      · refine ⟨false, ?_⟩
        intro b hb
        cases hfb : f b
        · rfl
        · exfalso
          have : D.elems.any (fun x => f x) = true :=
            List.any_eq_true.mpr ⟨b, List.mem_filter.mpr ⟨mem_allVecs c _, hb⟩, hfb⟩
          rw [this] at h1; cases h1
      · simp [h0, h1] at hr1
  exact ⟨hiff, h12⟩

theorem affine_query_rank1_iff_orth {c : Nat} (D : AffineCode c) (α : Bool) (w : Vec2 c) :
    D.queryCutRank (fun b => xor α (inner w b)) = 1 ↔
    ∀ x, D.lin.mem x = true → inner w x = false := by
  rw [← (theorem_rank1_determination_iff D (fun b => xor α (inner w b))).1]
  constructor
  · rintro ⟨y, hy⟩ x hx
    have h1 := hy D.shift D.shift_in_affine
    have h2 := hy (xorVec D.shift x) (by
      simp only [mem, ← xorVec_assoc, xorVec_self, xorVec_zero_left]
      exact hx)
    rw [inner_xor_right] at h2
    rw [← h1] at h2
    cases h_a : α <;> cases h_s : inner w D.shift <;> cases h_x : inner w x <;> simp_all
  · intro horth
    refine ⟨xor α (inner w D.shift), ?_⟩
    intro b hb
    have h1 := horth (xorVec D.shift b) hb
    rw [inner_xor_right] at h1
    have hEq : inner w b = inner w D.shift := by
      cases h_s : inner w D.shift <;> cases h_b : inner w b <;> simp_all
    rw [hEq]

end AffineCode

/-- Restricting a `LinearCode c` by one linear equation `<ℓ, x> = 0`. -/
def restrictCode {c : Nat} (C : LinearCode c) (ℓ : Vec2 c) : LinearCode c where
  mem x := C.mem x && !(inner ℓ x)
  mem_zero := by simp [C.mem_zero, inner_zero_right]
  mem_xor u v hu hv := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu hv ⊢
    refine ⟨C.mem_xor u v hu.1 hv.1, ?_⟩
    rw [inner_xor_right, hu.2, hv.2]; rfl

theorem mem_restrictCode_iff {c : Nat} (C : LinearCode c) (ℓ x : Vec2 c) :
    (restrictCode C ℓ).mem x = true ↔ C.mem x = true ∧ inner ℓ x = false := by
  simp only [restrictCode, Bool.and_eq_true, Bool.not_eq_true']

/-- Restricting an `AffineCode c` by fixing `<ℓ, b> = <ℓ, b*>` preserves `b* ∈ D'` and yields
    `D' = b* + restrictCode C ℓ`. -/
def restrictAffine {c : Nat} (D : AffineCode c) (ℓ : Vec2 c) : AffineCode c :=
  ⟨D.shift, restrictCode D.lin ℓ⟩

theorem restrictAffine_mem_iff {c : Nat} (D : AffineCode c) (ℓ b : Vec2 c) :
    (restrictAffine D ℓ).mem b = true ↔ D.mem b = true ∧ inner ℓ b = inner ℓ D.shift := by
  simp only [restrictAffine, AffineCode.mem, mem_restrictCode_iff, inner_xor_right]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases h_s : inner ℓ D.shift <;> cases h_b : inner ℓ b <;> simp_all
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]; cases inner ℓ D.shift <;> rfl

/-- Exact Halving Theorem (`[机证]`): adding one independent linear constraint `ℓ ∉ C^⊥`
    drops `dim(C)` by 1, i.e., `2 * |restrictCode C ℓ| = |C|`. -/
theorem card_restrictCode_halves {c : Nat} (C : LinearCode c) (ℓ : Vec2 c)
    (hindep : ∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) :
    2 * (restrictCode C ℓ).card = C.card := by
  let φ : Vec2 c → Vec2 1 := fun x _ => inner ℓ x
  have h0 : φ (zeroVec c) = zeroVec 1 := by
    funext _; simp [φ, zeroVec, inner_zero_right]
  have hxor : ∀ u v, φ (xorVec u v) = xorVec (φ u) (φ v) := by
    intro u v; funext _; simp [φ, xorVec, inner_xor_right]
  have hrn := C.card_img_mul_ker φ h0 hxor
  -- Kernel of φ equals restrictCode C ℓ
  have hker_eq : (C.kerCode φ h0 hxor).card = (restrictCode C ℓ).card := by
    apply nodup_length_eq_of_equiv (C.kerCode φ h0 hxor).elems_nodup (restrictCode C ℓ).elems_nodup
    intro x
    rw [mem_elems_iff, mem_elems_iff, mem_kerCode_iff, mem_restrictCode_iff]
    constructor
    · intro ⟨hx, hfx⟩
      exact ⟨hx, congrFun hfx ⟨0, Nat.zero_lt_one⟩⟩
    · intro ⟨hx, hix⟩
      refine ⟨hx, ?_⟩
      funext i
      have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [this]; exact hix
  -- Image of φ is ALL of Vec2 1 (cardinality 2)!
  have himg_eq : (C.imgCode φ h0 hxor).card = 2 := by
    have heq_all : (C.imgCode φ h0 hxor).card = (allVecs 1).length := by
      apply nodup_length_eq_of_equiv (C.imgCode φ h0 hxor).elems_nodup (allVecs_nodup 1)
      intro y
      simp only [mem_elems_iff, mem_imgCode_iff, mem_allVecs, iff_true]
      cases hy : y ⟨0, Nat.zero_lt_one⟩
      · refine ⟨zeroVec c, C.mem_zero, ?_⟩
        funext i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hi, hy]; exact inner_zero_right ℓ
      · rcases hindep with ⟨x0, hx0, hix0⟩
        refine ⟨x0, hx0, ?_⟩
        funext i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hi, hy]; exact hix0
    rw [heq_all, allVecs_length]
  rw [himg_eq, hker_eq] at hrn
  exact hrn

/-- **Adaptive Collapse Cascade Theorem (`[机证]` UNCONDITIONAL!)**:
    Fixing 1 linear functional `ℓ(b) = ℓ(b*)` (`ℓ ∉ C^⊥`) on `D = b* + C`:
      1. Halves the surviving direction space: `2 * |C'| = |C|` and `2 * |D'| = |D|`;
      2. Simultaneously collapses ALL `k` pending affine PN queries `f_i(b) = α_i ⊕ <w_i, b>`
         with `w_i ∈ span(C^⊥ ∪ {ℓ})` (i.e., `w_i ⊕ ℓ ∈ C^⊥`) from cut-rank `2` to cut-rank `1`! -/
theorem theorem_adaptive_collapse_law {c : Nat} (D : AffineCode c) (ℓ : Vec2 c)
    (hindep : ∃ x0, D.lin.mem x0 = true ∧ inner ℓ x0 = true)
    (k : Nat) (α : Fin k → Bool) (w : Fin k → Vec2 c)
    (hspan : ∀ i : Fin k, ∀ x, D.lin.mem x = true → inner (xorVec (w i) ℓ) x = false) :
    2 * (restrictCode D.lin ℓ).card = D.lin.card ∧
    2 * (restrictAffine D ℓ).card = D.card ∧
    (∀ i : Fin k, D.queryCutRank (fun b => xor (α i) (inner (w i) b)) = 2) ∧
    (∀ i : Fin k, (restrictAffine D ℓ).queryCutRank (fun b => xor (α i) (inner (w i) b)) = 1) := by
  have hhalf := card_restrictCode_halves D.lin ℓ hindep
  have hhalf_aff : 2 * (restrictAffine D ℓ).card = D.card := by
    have h1 := (AffineCode.theorem_affine_coset_invariance (restrictAffine D ℓ) (fun _ => true)).1
    have h2 := (AffineCode.theorem_affine_coset_invariance D (fun _ => true)).1
    rw [h1, h2]
    exact hhalf
  have hbefore : ∀ i : Fin k, D.queryCutRank (fun b => xor (α i) (inner (w i) b)) = 2 := by
    intro i
    rcases (AffineCode.theorem_rank1_determination_iff D (fun b => xor (α i) (inner (w i) b))).2 with hr1 | hr2
    · exfalso
      have horth := (AffineCode.affine_query_rank1_iff_orth D (α i) (w i)).mp hr1
      rcases hindep with ⟨x0, hx0, hix0⟩
      have hdiff := hspan i x0 hx0
      rw [inner_xor_left, horth x0 hx0, hix0] at hdiff
      cases hdiff
    · exact hr2
  have hafter : ∀ i : Fin k, (restrictAffine D ℓ).queryCutRank (fun b => xor (α i) (inner (w i) b)) = 1 := by
    intro i
    rw [AffineCode.affine_query_rank1_iff_orth]
    intro x hx
    have ⟨hxC, hix⟩ := (mem_restrictCode_iff D.lin ℓ x).mp hx
    have hdiff := hspan i x hxC
    rw [inner_xor_left, hix] at hdiff
    cases h_w : inner (w i) x <;> simp_all
  exact ⟨hhalf, hhalf_aff, hbefore, hafter⟩

/-- **Concrete `cdd102` 26-cell Step-182 5-PN Collapse Witness (`[机证]`)**:
    `D_182 = (0, 1) + span{(1, 1)} ≤ F_2^2`, with 5 pending PNs `(0,1) ↦ 01100`, `(1,0) ↦ 10011`.
    All 5 pending PNs have cut-rank `2` on `D_182` and ALL 5 collapse simultaneously to cut-rank `1`
    upon fixing the single COMM direction `b_109 = 0`! -/
def cdd102_C182 : LinearCode 2 where
  mem v := v ⟨0, by omega⟩ == v ⟨1, by omega⟩
  mem_zero := rfl
  mem_xor u v hu hv := by
    simp only [xorVec, beq_iff_eq] at hu hv ⊢
    rw [hu, hv]

def cdd102_bstar : Vec2 2 := fun i => if i.val = 1 then true else false

def cdd102_D182 : AffineCode 2 := ⟨cdd102_bstar, cdd102_C182⟩

def cdd102_ell : Vec2 2 := basisVec ⟨0, by omega⟩

def cdd102_pn_alpha : Fin 5 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false

def cdd102_pn_w : Fin 5 → Vec2 2 := fun _ => cdd102_ell

theorem witness_cdd102_26cell_5pn_collapse :
    cdd102_D182.card = 2 ∧
    (restrictAffine cdd102_D182 cdd102_ell).card = 1 ∧
    (∀ i : Fin 5, cdd102_D182.queryCutRank (fun b => xor (cdd102_pn_alpha i) (inner (cdd102_pn_w i) b)) = 2) ∧
    (∀ i : Fin 5, (restrictAffine cdd102_D182 cdd102_ell).queryCutRank
      (fun b => xor (cdd102_pn_alpha i) (inner (cdd102_pn_w i) b)) = 1) := by
  have hindep : ∃ x0, cdd102_C182.mem x0 = true ∧ inner cdd102_ell x0 = true := by
    refine ⟨fun _ => true, rfl, ?_⟩
    simp [cdd102_ell, inner_basisVec]
  have hspan : ∀ i : Fin 5, ∀ x, cdd102_C182.mem x = true →
      inner (xorVec (cdd102_pn_w i) cdd102_ell) x = false := by
    intro i x _
    simp only [cdd102_pn_w, xorVec_self]
    exact innerAux_zero_left 2 x
  have ⟨h1, h2, h3, h4⟩ := theorem_adaptive_collapse_law cdd102_D182 cdd102_ell hindep 5
    cdd102_pn_alpha cdd102_pn_w hspan
  have hcard2 : cdd102_D182.card = 2 := by decide
  refine ⟨hcard2, ?_, h3, h4⟩
  omega

/-- **PILLAR 2 Master Theorem (`theorem_abelian_direction_code_cut_rank_and_collapse`) (`[机证]`)**:
    Packages Forney-Trott cut rank, exact flattening matrix rank, affine coset invariance,
    rank-1 determination equivalence, adaptive collapse cascade, and the `cdd102` 5-PN witness. -/
theorem theorem_abelian_direction_code_cut_rank_and_collapse :
    (∀ {c : Nat} (C : LinearCode c) (S : Fin c → Bool),
      C.cutRank S * C.card = (C.projCode S).card * (C.projCode (compCut S)).card) ∧
    (∀ {c : Nat} (D : AffineCode c) (S : Fin c → Bool),
      D.card = D.lin.card ∧
      (D.projElems S).length = (D.lin.projCode S).card ∧
      (D.projElems (compCut S)).length = (D.lin.projCode (compCut S)).card) ∧
    (∀ {c : Nat} (D : AffineCode c) (f : Vec2 c → Bool),
      (∃ y : Bool, ∀ b, D.mem b = true → f b = y) ↔ D.queryCutRank f = 1) ∧
    (∀ {c : Nat} (D : AffineCode c) (ℓ : Vec2 c),
      (∃ x0, D.lin.mem x0 = true ∧ inner ℓ x0 = true) →
      ∀ (k : Nat) (α : Fin k → Bool) (w : Fin k → Vec2 c),
        (∀ i : Fin k, ∀ x, D.lin.mem x = true → inner (xorVec (w i) ℓ) x = false) →
        2 * (restrictCode D.lin ℓ).card = D.lin.card ∧
        (∀ i : Fin k, D.queryCutRank (fun b => xor (α i) (inner (w i) b)) = 2) ∧
        (∀ i : Fin k, (restrictAffine D ℓ).queryCutRank (fun b => xor (α i) (inner (w i) b)) = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c C S; exact theorem_forney_trott_cut_rank_identity C S
  · intro c D S
    have h := AffineCode.theorem_affine_coset_invariance D S
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro c D f; exact (AffineCode.theorem_rank1_determination_iff D f).1
  · intro c D ℓ hindep k α w hspan
    have h := theorem_adaptive_collapse_law D ℓ hindep k α w hspan
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end LinearCode

/-! ## Part 3 (Pillar 3): Cut-Rank Trichotomy, BK State-Observer Monotonicity & Segment Extrusion -/

open LinearCode

private theorem proj_card_under_constraint {c : Nat} (C : LinearCode c) (S : Fin c → Bool) (ℓ : Vec2 c)
    (hindep : ∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) :
    ((∀ x, (C.cutKerCode S).mem x = true → inner ℓ x = false) →
      2 * ((restrictCode C ℓ).projCode S).card = (C.projCode S).card) ∧
    ((∃ x, (C.cutKerCode S).mem x = true ∧ inner ℓ x = true) →
      ((restrictCode C ℓ).projCode S).card = (C.projCode S).card) := by
  have hhalfC : 2 * (restrictCode C ℓ).card = C.card := card_restrictCode_halves C ℓ hindep
  have hrn1 := C.card_proj_mul_cutKer S
  have hrn2 := (restrictCode C ℓ).card_proj_mul_cutKer S
  -- Notice (restrictCode C ℓ).cutKerCode S has identical elements to restrictCode (C.cutKerCode S) ℓ!
  have hker_eq : ((restrictCode C ℓ).cutKerCode S).card = (restrictCode (C.cutKerCode S) ℓ).card := by
    apply nodup_length_eq_of_equiv ((restrictCode C ℓ).cutKerCode S).elems_nodup
      (restrictCode (C.cutKerCode S) ℓ).elems_nodup
    intro x
    rw [mem_elems_iff, mem_elems_iff]
    simp only [cutKerCode]
    rw [mem_kerCode_iff, mem_restrictCode_iff, mem_restrictCode_iff, mem_kerCode_iff]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  have hKpos : 0 < (C.cutKerCode S).card := (C.cutKerCode S).card_pos
  constructor
  · intro hall
    have hK_same : ((restrictCode C ℓ).cutKerCode S).card = (C.cutKerCode S).card := by
      rw [hker_eq]
      apply nodup_length_eq_of_equiv (restrictCode (C.cutKerCode S) ℓ).elems_nodup
        (C.cutKerCode S).elems_nodup
      intro x
      rw [mem_elems_iff, mem_elems_iff, mem_restrictCode_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hall x h⟩⟩
    have hmul : (2 * ((restrictCode C ℓ).projCode S).card) * (C.cutKerCode S).card =
                (C.projCode S).card * (C.cutKerCode S).card := by
      calc
        (2 * ((restrictCode C ℓ).projCode S).card) * (C.cutKerCode S).card
          = 2 * (((restrictCode C ℓ).projCode S).card * ((restrictCode C ℓ).cutKerCode S).card) := by
              rw [Nat.mul_assoc, hK_same]
        _ = 2 * (restrictCode C ℓ).card := by rw [hrn2]
        _ = C.card := hhalfC
        _ = (C.projCode S).card * (C.cutKerCode S).card := hrn1.symm
    exact Nat.eq_of_mul_eq_mul_right hKpos hmul
  · intro hex
    have hK_half : 2 * ((restrictCode C ℓ).cutKerCode S).card = (C.cutKerCode S).card := by
      rw [hker_eq]
      exact card_restrictCode_halves (C.cutKerCode S) ℓ hex
    have hmul : ((restrictCode C ℓ).projCode S).card * (C.cutKerCode S).card =
                (C.projCode S).card * (C.cutKerCode S).card := by
      calc
        ((restrictCode C ℓ).projCode S).card * (C.cutKerCode S).card
          = ((restrictCode C ℓ).projCode S).card * (2 * ((restrictCode C ℓ).cutKerCode S).card) := by
              rw [hK_half]
        _ = 2 * (((restrictCode C ℓ).projCode S).card * ((restrictCode C ℓ).cutKerCode S).card) := by
              rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        _ = 2 * (restrictCode C ℓ).card := by rw [hrn2]
        _ = C.card := hhalfC
        _ = (C.projCode S).card * (C.cutKerCode S).card := hrn1.symm
    exact Nat.eq_of_mul_eq_mul_right hKpos hmul

/-- **Exact Three-Way Cut-Rank Trichotomy (`[机证]` UNCONDITIONAL!)**:
    Under adding one independent linear constraint `ℓ ∉ C^⊥` (`C' = restrictCode C ℓ`),
    on ANY cut `S`, the Forney-Trott cut rank obeys:
      - Case A (`K_S ⊆ ker ℓ ∧ K_{S^c} ⊆ ker ℓ`): `2 * r_{C'}(S) = r_C(S)` (halves!)
      - Case B (exactly one of `K_S, K_{S^c} ⊆ ker ℓ`): `r_{C'}(S) = r_C(S)` (unchanged!)
      - Case C (`K_S ⊈ ker ℓ ∧ K_{S^c} ⊈ ker ℓ`): `r_{C'}(S) = 2 * r_C(S)` (doubles!)
    In particular, whenever `K_S ⊆ ker ℓ ∨ K_{S^c} ⊆ ker ℓ`, `r_{C'}(S) ≤ r_C(S)`! -/
theorem theorem_cut_rank_constraint_trichotomy {c : Nat} (C : LinearCode c) (S : Fin c → Bool)
    (ℓ : Vec2 c) (hindep : ∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) :
    let C' := restrictCode C ℓ
    ((∀ x, (C.cutKerCode S).mem x = true → inner ℓ x = false) →
     (∀ x, (C.cutKerCode (compCut S)).mem x = true → inner ℓ x = false) →
     2 * C'.cutRank S = C.cutRank S) ∧
    (((∀ x, (C.cutKerCode S).mem x = true → inner ℓ x = false) ∧
      (∃ x, (C.cutKerCode (compCut S)).mem x = true ∧ inner ℓ x = true)) ∨
     ((∃ x, (C.cutKerCode S).mem x = true ∧ inner ℓ x = true) ∧
      (∀ x, (C.cutKerCode (compCut S)).mem x = true → inner ℓ x = false)) →
     C'.cutRank S = C.cutRank S) ∧
    ((∃ x, (C.cutKerCode S).mem x = true ∧ inner ℓ x = true) →
     (∃ x, (C.cutKerCode (compCut S)).mem x = true ∧ inner ℓ x = true) →
     C'.cutRank S = 2 * C.cutRank S) := by
  intro C'
  have hhalfC : 2 * C'.card = C.card := card_restrictCode_halves C ℓ hindep
  have hftC := theorem_forney_trott_cut_rank_identity C S
  have hftC' := theorem_forney_trott_cut_rank_identity C' S
  have hS := proj_card_under_constraint C S ℓ hindep
  have hSc := proj_card_under_constraint C (compCut S) ℓ hindep
  have hCpos : 0 < C.card := C.card_pos
  have hC'pos : 0 < C'.card := C'.card_pos
  refine ⟨?_, ?_, ?_⟩
  · intro hallS hallSc
    have hpS := hS.1 hallS
    have hpSc := hSc.1 hallSc
    have hmul : (2 * C'.cutRank S) * C.card = C.cutRank S * C.card := by
      calc
        (2 * C'.cutRank S) * C.card
          = (2 * C'.cutRank S) * (2 * C'.card) := by rw [hhalfC]
        _ = 4 * (C'.cutRank S * C'.card) := by
              rw [Nat.mul_assoc 2, ← Nat.mul_assoc (C'.cutRank S) 2,
                  Nat.mul_comm (C'.cutRank S) 2, Nat.mul_assoc 2 (C'.cutRank S),
                  ← Nat.mul_assoc 2 2]
        _ = 4 * ((C'.projCode S).card * (C'.projCode (compCut S)).card) := by rw [hftC']
        _ = (2 * (C'.projCode S).card) * (2 * (C'.projCode (compCut S)).card) := by
              have h4 : ∀ a b : Nat, 4 * (a * b) = (2 * a) * (2 * b) := by
                intro a b
                have : 4 = 2 * 2 := rfl
                rw [this, Nat.mul_assoc 2 2, ← Nat.mul_assoc 2 a,
                    Nat.mul_comm 2 a, Nat.mul_assoc a 2, ← Nat.mul_assoc 2 a,
                    Nat.mul_comm 2 a]
              exact h4 _ _
        _ = (C.projCode S).card * (C.projCode (compCut S)).card := by rw [hpS, hpSc]
        _ = C.cutRank S * C.card := by rw [← hftC]
    exact Nat.eq_of_mul_eq_mul_right hCpos hmul
  · intro hor
    have hmul : C'.cutRank S * C.card = C.cutRank S * C.card := by
      rcases hor with ⟨hallS, hexSc⟩ | ⟨hexS, hallSc⟩
      · have hpS := hS.1 hallS
        have hpSc := hSc.2 hexSc
        calc
          C'.cutRank S * C.card
            = C'.cutRank S * (2 * C'.card) := by rw [hhalfC]
          _ = 2 * (C'.cutRank S * C'.card) := by
                rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
          _ = 2 * ((C'.projCode S).card * (C'.projCode (compCut S)).card) := by rw [hftC']
          _ = (2 * (C'.projCode S).card) * (C'.projCode (compCut S)).card := by rw [← Nat.mul_assoc]
          _ = (C.projCode S).card * (C.projCode (compCut S)).card := by rw [hpS, hpSc]
          _ = C.cutRank S * C.card := by rw [← hftC]
      · have hpS := hS.2 hexS
        have hpSc := hSc.1 hallSc
        calc
          C'.cutRank S * C.card
            = C'.cutRank S * (2 * C'.card) := by rw [hhalfC]
          _ = 2 * (C'.cutRank S * C'.card) := by
                rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
          _ = 2 * ((C'.projCode S).card * (C'.projCode (compCut S)).card) := by rw [hftC']
          _ = (C'.projCode S).card * (2 * (C'.projCode (compCut S)).card) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
          _ = (C.projCode S).card * (C.projCode (compCut S)).card := by rw [hpS, hpSc]
          _ = C.cutRank S * C.card := by rw [← hftC]
    exact Nat.eq_of_mul_eq_mul_right hCpos hmul
  · intro hexS hexSc
    have hpS := hS.2 hexS
    have hpSc := hSc.2 hexSc
    have hmul : C'.cutRank S * C'.card = (2 * C.cutRank S) * C'.card := by
      calc
        C'.cutRank S * C'.card
          = (C'.projCode S).card * (C'.projCode (compCut S)).card := hftC'
        _ = (C.projCode S).card * (C.projCode (compCut S)).card := by rw [hpS, hpSc]
        _ = C.cutRank S * C.card := by rw [← hftC]
        _ = C.cutRank S * (2 * C'.card) := by rw [hhalfC]
        _ = (2 * C.cutRank S) * C'.card := by
              rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact Nat.eq_of_mul_eq_mul_right hC'pos hmul

/-- **Falsified Naive Monotonicity Counterexample (`[机证]` / `[证伪]`)**:
    Without a full-state vertex `z_*`, imposing the non-local parity constraint `x_0 ⊕ x_1 = 0`
    on `C = F_2^2` strictly INCREASES cut rank across `{0} | {1}` from `1` to `2`! -/
def fullCode (c : Nat) : LinearCode c where
  mem _ := true
  mem_zero := rfl
  mem_xor _ _ _ _ := rfl

theorem witness_parity_constraint_increases_cut_rank :
    let C := fullCode 2
    let S : Fin 2 → Bool := fun i => i.val == 0
    let ℓ : Vec2 2 := fun _ => true
    C.cutRank S = 1 ∧ (restrictCode C ℓ).cutRank S = 2 := by
  decide

/-- **Monotonicity Corollary 1: Single-Coordinate Direction Resolution (`[机证]`)**:
    Resolving a single coordinate `b_j = v` (`ℓ = basisVec j`) NEVER hits Case C on ANY cut `S`,
    so `r_{C'}(S) ≤ r_C(S)` monotonically for EVERY code `C` and EVERY cut `S`! -/
theorem theorem_single_coord_cut_rank_monotone {c : Nat} (C : LinearCode c) (S : Fin c → Bool)
    (j : Fin c) (hindep : ∃ x0, C.mem x0 = true ∧ inner (basisVec j) x0 = true) :
    (restrictCode C (basisVec j)).cutRank S ≤ C.cutRank S := by
  have ⟨hA, hB, _⟩ := theorem_cut_rank_constraint_trichotomy C S (basisVec j) hindep
  cases hSj : S j
  · -- j ∈ S^c ⇒ every x ∈ K_{S^c} has x j = false!
    have hallSc : ∀ x, (C.cutKerCode (compCut S)).mem x = true → inner (basisVec j) x = false := by
      intro x hx
      rw [inner_basisVec]
      have ⟨_, hpc⟩ := (mem_kerCode_iff C (proj (compCut S)) _ _ x).mp hx
      have h1 := congrFun hpc j
      simp [proj, compCut, hSj, zeroVec] at h1
      exact h1
    by_cases hS : ∀ x, (C.cutKerCode S).mem x = true → inner (basisVec j) x = false
    · have := hA hS hallSc; omega
    · have hexS : ∃ x, (C.cutKerCode S).mem x = true ∧ inner (basisVec j) x = true := by
        -- Decide via finite list search over (C.cutKerCode S).elems!
        cases hany : (C.cutKerCode S).elems.any (fun x => inner (basisVec j) x)
        · exfalso; apply hS; intro x hx
          have hmem := (mem_elems_iff _ _).mpr hx
          cases hix : inner (basisVec j) x
          · rfl
          · have := List.any_eq_true.mpr ⟨x, hmem, hix⟩
            rw [this] at hany; cases hany
        · rcases List.any_eq_true.mp hany with ⟨x, hx, hix⟩
          exact ⟨x, (mem_elems_iff _ _).mp hx, hix⟩
      have := hB (Or.inr ⟨hexS, hallSc⟩); omega
  · -- j ∈ S ⇒ every x ∈ K_S has x j = false!
    have hallS : ∀ x, (C.cutKerCode S).mem x = true → inner (basisVec j) x = false := by
      intro x hx
      rw [inner_basisVec]
      have ⟨_, hp⟩ := (mem_kerCode_iff C (proj S) _ _ x).mp hx
      have h1 := congrFun hp j
      simp [proj, hSj, zeroVec] at h1
      exact h1
    by_cases hSc : ∀ x, (C.cutKerCode (compCut S)).mem x = true → inner (basisVec j) x = false
    · have := hA hallS hSc; omega
    · have hexSc : ∃ x, (C.cutKerCode (compCut S)).mem x = true ∧ inner (basisVec j) x = true := by
        cases hany : (C.cutKerCode (compCut S)).elems.any (fun x => inner (basisVec j) x)
        · exfalso; apply hSc; intro x hx
          have hmem := (mem_elems_iff _ _).mpr hx
          cases hix : inner (basisVec j) x
          · rfl
          · have := List.any_eq_true.mpr ⟨x, hmem, hix⟩
            rw [this] at hany; cases hany
        · rcases List.any_eq_true.mp hany with ⟨x, hx, hix⟩
          exact ⟨x, (mem_elems_iff _ _).mp hx, hix⟩
      have := hB (Or.inl ⟨hallS, hexSc⟩); omega

/-- **BK State-Observer Code Property**:
    A cut `S` is `StateDetermining C S` if the state vertex `z_*` lies on one side of `S`
    (so either `K_S = {0}` or `K_{S^c} = {0}`: knowing the state side uniquely determines the
    entire codeword `x ∈ C`!). Every hyperplane cut of `T_BK = ∑_{b∈D} e_b ⊗ ⨂_i e_{f_i(b)}`
    satisfies this because all coordinates of `b` reside at the single Euclidean point `z_*`. -/
def StateDetermining {c : Nat} (C : LinearCode c) (S : Fin c → Bool) : Prop :=
  (∀ x, (C.cutKerCode S).mem x = true → x = zeroVec c) ∨
  (∀ x, (C.cutKerCode (compCut S)).mem x = true → x = zeroVec c)

theorem stateDetermining_subcode {c : Nat} {C C' : LinearCode c} (S : Fin c → Bool)
    (hsub : ∀ x, C'.mem x = true → C.mem x = true)
    (hdet : StateDetermining C S) : StateDetermining C' S := by
  rcases hdet with hL | hR
  · left; intro x hx
    have ⟨h1, h2⟩ := (mem_kerCode_iff C' (proj S) _ _ x).mp hx
    exact hL x ((mem_kerCode_iff C (proj S) _ _ x).mpr ⟨hsub x h1, h2⟩)
  · right; intro x hx
    have ⟨h1, h2⟩ := (mem_kerCode_iff C' (proj (compCut S)) _ _ x).mp hx
    exact hR x ((mem_kerCode_iff C (proj (compCut S)) _ _ x).mpr ⟨hsub x h1, h2⟩)

/-- **Monotonicity Corollary 2: Unconditional Cut-Rank Monotonicity for BK State-Observer Codes (`[机证]`)**:
    For ANY `StateDetermining C S` cut and ANY independent `ANN` linear equation `ℓ`,
    `r_{C'}(S) ≤ r_C(S)` (and in fact `r_{T_BK}(S) = |π_{S^c} C|` when `z_* ∈ S`)! -/
theorem theorem_bk_state_code_cut_rank_monotone {c : Nat} (C : LinearCode c) (S : Fin c → Bool)
    (hdet : StateDetermining C S) (ℓ : Vec2 c)
    (hindep : ∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) :
    (restrictCode C ℓ).cutRank S ≤ C.cutRank S := by
  have ⟨hA, hB, _⟩ := theorem_cut_rank_constraint_trichotomy C S ℓ hindep
  rcases hdet with hL | hR
  · have hallS : ∀ x, (C.cutKerCode S).mem x = true → inner ℓ x = false := by
      intro x hx; rw [hL x hx]; exact inner_zero_right ℓ
    by_cases hSc : ∀ x, (C.cutKerCode (compCut S)).mem x = true → inner ℓ x = false
    · have := hA hallS hSc; omega
    · have hexSc : ∃ x, (C.cutKerCode (compCut S)).mem x = true ∧ inner ℓ x = true := by
        cases hany : (C.cutKerCode (compCut S)).elems.any (fun x => inner ℓ x)
        · exfalso; apply hSc; intro x hx
          cases hix : inner ℓ x
          · rfl
          · have := List.any_eq_true.mpr ⟨x, (mem_elems_iff _ _).mpr hx, hix⟩
            rw [this] at hany; cases hany
        · rcases List.any_eq_true.mp hany with ⟨x, hx, hix⟩
          exact ⟨x, (mem_elems_iff _ _).mp hx, hix⟩
      have := hB (Or.inl ⟨hallS, hexSc⟩); omega
  · have hallSc : ∀ x, (C.cutKerCode (compCut S)).mem x = true → inner ℓ x = false := by
      intro x hx; rw [hR x hx]; exact inner_zero_right ℓ
    by_cases hS : ∀ x, (C.cutKerCode S).mem x = true → inner ℓ x = false
    · have := hA hS hallSc; omega
    · have hexS : ∃ x, (C.cutKerCode S).mem x = true ∧ inner ℓ x = true := by
        cases hany : (C.cutKerCode S).elems.any (fun x => inner ℓ x)
        · exfalso; apply hS; intro x hx
          cases hix : inner ℓ x
          · rfl
          · have := List.any_eq_true.mpr ⟨x, (mem_elems_iff _ _).mpr hx, hix⟩
            rw [this] at hany; cases hany
        · rcases List.any_eq_true.mp hany with ⟨x, hx, hix⟩
          exact ⟨x, (mem_elems_iff _ _).mp hx, hix⟩
      have := hB (Or.inr ⟨hexS, hallSc⟩); omega

/-- Weighted hyperplane-chamber cut list representing the exact Gaussian cut integral
    `H_C(x) = ∑_{(S, w) ∈ chambers} w · log2 r_{T_C}(S)` (`atg_main.tex` §18, Thm. `thm:cut`). -/
structure CutChamber (c : Nat) (K : Type) where
  cut : Fin c → Bool
  weight : K

/-- ATG Gaussian-Cut & Segment-Extrusion Spectral System (`atg_main.tex` §18, Thm. `thm:cut` & Lem. `lem:extrusion`),
    packaged as a pure Lean structure with zero custom postulates. -/
structure GaussianCodeSpectralSystem (c : Nat) where
  K : Type
  F : OrderedField K
  L : LogScale K F
  chambers : List (CutChamber c K)
  weights_nonneg : ∀ ch, ch ∈ chambers → F.le F.zero ch.weight

namespace GaussianCodeSpectralSystem

def sumChambers {c : Nat} (G : GaussianCodeSpectralSystem c) (C : LinearCode c) :
    List (CutChamber c G.K) → G.K
  | [] => G.F.zero
  | ch :: rest =>
    G.F.add (G.F.mul ch.weight (G.L.log2 (G.F.ofNat (C.cutRank ch.cut))))
            (G.sumChambers C rest)

/-- Gaussian cut-integral spectral price `H_C(x)` (`atg_main.tex` eq. `eq:cut`). -/
def H_code {c : Nat} (G : GaussianCodeSpectralSystem c) (C : LinearCode c) : G.K :=
  G.sumChambers C G.chambers

/-- Segment-extrusion spectral price `H(T_C^{{0,v}}(x)) = H_C(x) + ‖v‖ · log2 |C|`
    (`atg_main.tex` Lem. `lem:extrusion`, line 7093). -/
def H_extrude {c : Nat} (G : GaussianCodeSpectralSystem c) (v_norm : G.K) (C : LinearCode c) : G.K :=
  G.F.add (G.H_code C) (G.F.mul v_norm (G.L.log2 (G.F.ofNat C.card)))

theorem sumChambers_le {c : Nat} (G : GaussianCodeSpectralSystem c) (C1 C2 : LinearCode c)
    (l : List (CutChamber c G.K))
    (hw : ∀ ch, ch ∈ l → G.F.le G.F.zero ch.weight)
    (hle : ∀ ch, ch ∈ l → C1.cutRank ch.cut ≤ C2.cutRank ch.cut) :
    G.F.le (G.sumChambers C1 l) (G.sumChambers C2 l) := by
  induction l with
  | nil => exact G.F.le_refl G.F.zero
  | cons ch rest ih =>
    simp only [sumChambers]
    have hch_w := hw ch (List.Mem.head _)
    have hch_r := hle ch (List.Mem.head _)
    have hr1_pos : G.F.lt G.F.zero (G.F.ofNat (C1.cutRank ch.cut)) :=
      G.F.ofNat_pos (C1.cutRank_pos ch.cut)
    have hlog_le : G.F.le (G.L.log2 (G.F.ofNat (C1.cutRank ch.cut)))
                          (G.L.log2 (G.F.ofNat (C2.cutRank ch.cut))) :=
      G.L.log2_le_of_le _ _ hr1_pos (G.F.ofNat_le_ofNat hch_r)
    have hterm_le := G.F.mul_le_mul_of_nonneg_left hch_w hlog_le
    have hrest_le := ih (fun x hx => hw x (List.Mem.tail _ hx))
                        (fun x hx => hle x (List.Mem.tail _ hx))
    exact G.F.add_le_add hterm_le hrest_le

/-- Chain of `k` independent linear `ANN` constraints on `C`. -/
def applyConstraints {c : Nat} : LinearCode c → List (Vec2 c) → LinearCode c
  | C, [] => C
  | C, ℓ :: rest => applyConstraints (restrictCode C ℓ) rest

def IndepChain {c : Nat} : LinearCode c → List (Vec2 c) → Prop
  | _, [] => True
  | C, ℓ :: rest =>
    (∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) ∧
    IndepChain (restrictCode C ℓ) rest

/-- **PILLAR 3 (`theorem_atg_segment_extrusion_and_gaussian_cut_monotone`) (`[机证-条件于ATG公理]`)**:
    Given ANY `G : GaussianCodeSpectralSystem c`:
      1. For ONE independent `ANN` linear equation `ℓ` on a BK state-observer code `C`
         (all chambers state-determining) and any displacement `‖v‖ ≥ 0`:
           - `H_code C' ≤ H_code C`, AND
           - `H_extrude ‖v‖ C' + ‖v‖ ≤ H_extrude ‖v‖ C` (strict decrease by `≥ ‖v‖` when `‖v‖ > 0`!).
      2. For ANY chain of `k` independent `ANN` equations `ℓ_1, ..., ℓ_k`:
           - `H_code C_k ≤ H_code C`, AND
           - `H_extrude ‖v‖ C_k + k · ‖v‖ ≤ H_extrude ‖v‖ C`!
      3. For ANY single-coordinate direction resolution `b_j = v` on ANY code `C` (even WITHOUT a state vertex!):
           - `H_code C' ≤ H_code C`, AND
           - `H_extrude ‖v‖ C' + ‖v‖ ≤ H_extrude ‖v‖ C`! -/
theorem theorem_atg_segment_extrusion_and_gaussian_cut_monotone
    {c : Nat} (G : GaussianCodeSpectralSystem c) (v_norm : G.K) :
    -- (1) Single independent ANN constraint on BK state-observer code
    (∀ (C : LinearCode c) (ℓ : Vec2 c),
      (∀ ch, ch ∈ G.chambers → StateDetermining C ch.cut) →
      (∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) →
      G.F.le (G.H_code (restrictCode C ℓ)) (G.H_code C) ∧
      G.F.le (G.F.add (G.H_extrude v_norm (restrictCode C ℓ)) v_norm) (G.H_extrude v_norm C)) ∧
    -- (2) Inductive chain of k independent ANN constraints
    (∀ (C : LinearCode c) (ls : List (Vec2 c)),
      (∀ ch, ch ∈ G.chambers → StateDetermining C ch.cut) →
      IndepChain C ls →
      G.F.le (G.H_code (applyConstraints C ls)) (G.H_code C) ∧
      G.F.le (G.F.add (G.H_extrude v_norm (applyConstraints C ls))
                      (G.F.mul (G.F.ofNat ls.length) v_norm))
             (G.H_extrude v_norm C)) ∧
    -- (3) Single-coordinate resolution on ANY code (no state vertex required!)
    (∀ (C : LinearCode c) (j : Fin c),
      (∃ x0, C.mem x0 = true ∧ inner (basisVec j) x0 = true) →
      G.F.le (G.H_code (restrictCode C (basisVec j))) (G.H_code C) ∧
      G.F.le (G.F.add (G.H_extrude v_norm (restrictCode C (basisVec j))) v_norm)
             (G.H_extrude v_norm C)) := by
  -- Helper: from H_code C' ≤ H_code C and 2 * |C'| = |C|, deduce H_extrude v C' + v ≤ H_extrude v C
  have hstep_ext : ∀ (C C' : LinearCode c),
      G.F.le (G.H_code C') (G.H_code C) →
      2 * C'.card = C.card →
      G.F.le (G.F.add (G.H_extrude v_norm C') v_norm) (G.H_extrude v_norm C) := by
    intro C C' hH hhalf
    have hlogC : G.L.log2 (G.F.ofNat C.card) = G.F.add G.F.one (G.L.log2 (G.F.ofNat C'.card)) := by
      rw [← hhalf, G.F.ofNat_mul,
          G.L.log2_mul _ _ (G.F.ofNat_pos (by omega)) (G.F.ofNat_pos C'.card_pos),
          G.L.log2_two]
    simp only [H_extrude]
    rw [hlogC, G.F.left_distrib, G.F.mul_one]
    have hrearr : G.F.add (G.F.add (G.H_code C') (G.F.mul v_norm (G.L.log2 (G.F.ofNat C'.card)))) v_norm =
                  G.F.add (G.H_code C') (G.F.add v_norm (G.F.mul v_norm (G.L.log2 (G.F.ofNat C'.card)))) := by
      rw [G.F.add_assoc, G.F.add_comm (G.F.mul _ _) v_norm]
    rw [hrearr]
    exact G.F.add_le_add_right _ hH
  have h1 : ∀ (C : LinearCode c) (ℓ : Vec2 c),
      (∀ ch, ch ∈ G.chambers → StateDetermining C ch.cut) →
      (∃ x0, C.mem x0 = true ∧ inner ℓ x0 = true) →
      G.F.le (G.H_code (restrictCode C ℓ)) (G.H_code C) ∧
      G.F.le (G.F.add (G.H_extrude v_norm (restrictCode C ℓ)) v_norm) (G.H_extrude v_norm C) := by
    intro C ℓ hdet hindep
    have hH : G.F.le (G.H_code (restrictCode C ℓ)) (G.H_code C) :=
      G.sumChambers_le _ _ G.chambers G.weights_nonneg (fun ch hch =>
        theorem_bk_state_code_cut_rank_monotone C ch.cut (hdet ch hch) ℓ hindep)
    exact ⟨hH, hstep_ext C (restrictCode C ℓ) hH (card_restrictCode_halves C ℓ hindep)⟩
  have h2 : ∀ (C : LinearCode c) (ls : List (Vec2 c)),
      (∀ ch, ch ∈ G.chambers → StateDetermining C ch.cut) →
      IndepChain C ls →
      G.F.le (G.H_code (applyConstraints C ls)) (G.H_code C) ∧
      G.F.le (G.F.add (G.H_extrude v_norm (applyConstraints C ls))
                      (G.F.mul (G.F.ofNat ls.length) v_norm))
             (G.H_extrude v_norm C) := by
    intro C ls
    induction ls generalizing C with
    | nil =>
      intro _ _
      simp only [applyConstraints, List.length_nil, G.F.ofNat_zero, G.F.zero_mul, G.F.add_zero]
      exact ⟨G.F.le_refl _, G.F.le_refl _⟩
    | cons ℓ rest ih =>
      intro hdet ⟨hindep, hrest⟩
      have ⟨hH1, hE1⟩ := h1 C ℓ hdet hindep
      have hdet' : ∀ ch, ch ∈ G.chambers → StateDetermining (restrictCode C ℓ) ch.cut :=
        fun ch hch => stateDetermining_subcode ch.cut
          (fun x hx => ((mem_restrictCode_iff C ℓ x).mp hx).1) (hdet ch hch)
      have ⟨hH2, hE2⟩ := ih (restrictCode C ℓ) hdet' hrest
      refine ⟨G.F.le_trans _ _ _ hH2 hH1, ?_⟩
      simp only [applyConstraints, List.length_cons, G.F.ofNat_succ, G.F.right_distrib, G.F.one_mul]
      rw [← G.F.add_assoc]
      exact G.F.le_trans _ _ _ (G.F.add_le_add_right v_norm hE2) hE1
  have h3 : ∀ (C : LinearCode c) (j : Fin c),
      (∃ x0, C.mem x0 = true ∧ inner (basisVec j) x0 = true) →
      G.F.le (G.H_code (restrictCode C (basisVec j))) (G.H_code C) ∧
      G.F.le (G.F.add (G.H_extrude v_norm (restrictCode C (basisVec j))) v_norm)
             (G.H_extrude v_norm C) := by
    intro C j hindep
    have hH : G.F.le (G.H_code (restrictCode C (basisVec j))) (G.H_code C) :=
      G.sumChambers_le _ _ G.chambers G.weights_nonneg (fun ch _ =>
        theorem_single_coord_cut_rank_monotone C ch.cut j hindep)
    exact ⟨hH, hstep_ext C (restrictCode C (basisVec j)) hH (card_restrictCode_halves C (basisVec j) hindep)⟩
  exact ⟨h1, h2, h3⟩

end GaussianCodeSpectralSystem

/-! ## Part 4 (Pillar 4): Two-Phase Matrix-Product BK Circuit Spectral Gap (`atg_main.tex` §17) -/

section TwoPhaseCircuitGap

variable {K : Type} (F : OrderedField K)

/-- Exact rational detour-vs-chord identity for controller `D` (`atg_main.tex` lines 6701-6704):
    With `b = 2/3`, `h_B = 1/8`, and any `δ ≥ 0`:
    `1/8 - (2/3 - δ) / (16 * (1 - (2/3 - δ))) = 9*δ / (16*(1 + 3*δ)) = (9/16)*δ - (27/16)*δ^2 / (1 + 3*δ)
     ≥ (9/16)*δ - (27/16)*δ^2`! -/
theorem theorem_detour_D_exact_rational_identity (δ : K) (hδ : F.le F.zero δ) :
    let hB := F.div F.one (F.ofNat 8)
    let b := F.div (F.ofNat 2) (F.ofNat 3)
    let x := F.sub b δ
    let g_x := F.div x (F.mul (F.ofNat 16) (F.sub F.one x))
    let denom := F.add F.one (F.mul (F.ofNat 3) δ)
    F.sub hB g_x = F.div (F.mul (F.ofNat 9) δ) (F.mul (F.ofNat 16) denom) ∧
    F.le (F.sub (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ)
                (F.mul (F.div (F.ofNat 27) (F.ofNat 16)) (F.mul δ δ)))
         (F.sub hB g_x) := by
  intro hB b x g_x denom
  have h3_pos : F.lt F.zero (F.ofNat 3) := F.ofNat_pos (by omega)
  have h8_pos : F.lt F.zero (F.ofNat 8) := F.ofNat_pos (by omega)
  have h16_pos : F.lt F.zero (F.ofNat 16) := F.ofNat_pos (by omega)
  have h3_ne : F.ofNat 3 ≠ F.zero := F.ne_of_gt h3_pos
  have h8_ne : F.ofNat 8 ≠ F.zero := F.ne_of_gt h8_pos
  have h16_ne : F.ofNat 16 ≠ F.zero := F.ne_of_gt h16_pos
  have hdenom_ge1 : F.le F.one denom := by
    dsimp only [denom]
    have h3δ : F.le F.zero (F.mul (F.ofNat 3) δ) := F.mul_nonneg _ _ (F.ofNat_nonneg 3) hδ
    have h1 := F.add_le_add_left _ _ F.one h3δ
    rw [F.add_zero] at h1
    exact h1
  have hdenom_pos : F.lt F.zero denom := F.lt_of_lt_of_le F.zero_lt_one hdenom_ge1
  have hdenom_ne : denom ≠ F.zero := F.ne_of_gt hdenom_pos
  have h16d_pos : F.lt F.zero (F.mul (F.ofNat 16) denom) := F.mul_pos h16_pos hdenom_pos
  have h16d_ne : F.mul (F.ofNat 16) denom ≠ F.zero := F.ne_of_gt h16d_pos
  -- Verify 3 * (1 - x) = denom and 3 * x = 2 - 3*δ
  have h3x : F.mul (F.ofNat 3) x = F.sub (F.ofNat 2) (F.mul (F.ofNat 3) δ) := by
    dsimp only [x, b]
    rw [F.mul_sub, F.mul_comm (F.ofNat 3), F.div_mul_cancel h3_ne]
  have h3omx : F.mul (F.ofNat 3) (F.sub F.one x) = denom := by
    dsimp only [denom]
    rw [F.mul_sub, F.mul_one, h3x]
    have h3eq : F.ofNat 3 = F.add F.one (F.ofNat 2) := by
      simp [OrderedField.ofNat, F.zero_add, F.add_comm]
    simp only [OrderedField.sub]
    rw [h3eq, F.neg_add, F.neg_neg, F.add_assoc, ← F.add_assoc (F.ofNat 2),
        F.add_right_neg, F.zero_add]
  have homx_ne : F.sub F.one x ≠ F.zero := by
    intro h0
    rw [h0, F.mul_zero] at h3omx
    exact hdenom_ne h3omx.symm
  have h16omx_ne : F.mul (F.ofNat 16) (F.sub F.one x) ≠ F.zero := by
    intro h0
    have h1 := congrArg (F.mul (F.ofNat 3)) h0
    rw [F.mul_zero, ← F.mul_assoc, F.mul_comm (F.ofNat 3) (F.ofNat 16), F.mul_assoc, h3omx] at h1
    exact h16d_ne h1
  -- Exact identity: (hB - g_x) * (16 * denom) = 9 * δ
  have hcross : F.mul (F.sub hB g_x) (F.mul (F.ofNat 16) denom) = F.mul (F.ofNat 9) δ := by
    rw [F.sub_mul]
    -- Term 1: hB * (16 * denom) = 2 * denom
    have ht1 : F.mul hB (F.mul (F.ofNat 16) denom) = F.mul (F.ofNat 2) denom := by
      dsimp only [hB]
      have h16eq : F.ofNat 16 = F.mul (F.ofNat 8) (F.ofNat 2) := by rw [← F.ofNat_mul]
      rw [h16eq, ← F.mul_assoc, ← F.mul_assoc, F.div_mul_cancel h8_ne, F.one_mul]
    -- Term 2: g_x * (16 * denom) = 3 * x = 2 - 3*δ
    have ht2 : F.mul g_x (F.mul (F.ofNat 16) denom) = F.sub (F.ofNat 2) (F.mul (F.ofNat 3) δ) := by
      dsimp only [g_x]
      have hrew : F.mul (F.ofNat 16) denom = F.mul (F.mul (F.ofNat 16) (F.sub F.one x)) (F.ofNat 3) := by
        rw [← h3omx, F.mul_assoc, F.mul_comm (F.sub F.one x) (F.ofNat 3)]
      rw [hrew, ← F.mul_assoc, F.div_mul_cancel h16omx_ne, F.mul_comm, h3x]
    rw [ht1, ht2]
    dsimp only [denom]
    rw [F.left_distrib, F.mul_one, ← F.mul_assoc, ← F.ofNat_mul]
    -- (2 + 6*δ) - (2 - 3*δ) = 9*δ
    simp only [OrderedField.sub]
    rw [F.neg_add, F.neg_neg,
        F.add_assoc (F.ofNat 2), ← F.add_assoc (F.mul (F.ofNat 6) δ) (F.neg (F.ofNat 2)),
        F.add_comm (F.mul (F.ofNat 6) δ) (F.neg (F.ofNat 2)),
        F.add_assoc (F.neg (F.ofNat 2)),
        ← F.add_assoc (F.ofNat 2) (F.neg (F.ofNat 2)),
        F.add_right_neg, F.zero_add,
        ← F.right_distrib, ← F.ofNat_add]
  have hident : F.sub hB g_x = F.div (F.mul (F.ofNat 9) δ) (F.mul (F.ofNat 16) denom) := by
    rw [← hcross, F.mul_div_cancel h16d_ne]
  -- Lower bound: (9/16)*δ - (27/16)*δ^2 ≤ (9*δ) / (16 * denom)
  -- Multiply by 16 * denom > 0:
  -- LHS * (16 * denom) = (9*δ - 27*δ^2) * (1 + 3*δ) = 9*δ - 81*δ^3 ≤ 9*δ = RHS * (16 * denom)!
  have hlb : F.le (F.sub (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ)
                         (F.mul (F.div (F.ofNat 27) (F.ofNat 16)) (F.mul δ δ)))
                  (F.sub hB g_x) := by
    rw [hident, F.le_div_iff_mul_le h16d_pos]
    have hmul_lhs :
        F.mul (F.sub (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ)
                     (F.mul (F.div (F.ofNat 27) (F.ofNat 16)) (F.mul δ δ)))
              (F.mul (F.ofNat 16) denom) =
        F.sub (F.mul (F.ofNat 9) δ) (F.mul (F.ofNat 81) (F.mul (F.mul δ δ) δ)) := by
      rw [F.sub_mul]
      have ha : F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) (F.mul (F.ofNat 16) denom) =
                F.mul (F.mul (F.ofNat 9) δ) denom := by
        rw [← F.mul_assoc, F.mul_assoc (F.div _ _), F.mul_comm δ (F.ofNat 16),
            ← F.mul_assoc (F.div _ _), F.div_mul_cancel h16_ne]
      have hb : F.mul (F.mul (F.div (F.ofNat 27) (F.ofNat 16)) (F.mul δ δ)) (F.mul (F.ofNat 16) denom) =
                F.mul (F.mul (F.ofNat 27) (F.mul δ δ)) denom := by
        rw [← F.mul_assoc, F.mul_assoc (F.div _ _), F.mul_comm (F.mul δ δ) (F.ofNat 16),
            ← F.mul_assoc (F.div _ _), F.div_mul_cancel h16_ne]
      rw [ha, hb]
      dsimp only [denom]
      rw [F.left_distrib, F.mul_one, F.left_distrib, F.mul_one]
      have hc1 : F.mul (F.mul (F.ofNat 9) δ) (F.mul (F.ofNat 3) δ) = F.mul (F.ofNat 27) (F.mul δ δ) := by
        rw [F.mul_assoc (F.ofNat 9), ← F.mul_assoc δ (F.ofNat 3), F.mul_comm δ (F.ofNat 3),
            F.mul_assoc (F.ofNat 3), ← F.mul_assoc (F.ofNat 9), ← F.ofNat_mul]
      have hc2 : F.mul (F.mul (F.ofNat 27) (F.mul δ δ)) (F.mul (F.ofNat 3) δ) =
                 F.mul (F.ofNat 81) (F.mul (F.mul δ δ) δ) := by
        rw [F.mul_assoc (F.ofNat 27), ← F.mul_assoc (F.mul δ δ) (F.ofNat 3),
            F.mul_comm (F.mul δ δ) (F.ofNat 3), F.mul_assoc (F.ofNat 3),
            ← F.mul_assoc (F.ofNat 27), ← F.ofNat_mul]
      rw [hc1, hc2]
      simp only [OrderedField.sub]
      rw [F.neg_add, F.add_assoc (F.mul (F.ofNat 9) δ),
          ← F.add_assoc (F.mul (F.ofNat 27) (F.mul δ δ)),
          F.add_right_neg, F.zero_add]
    rw [hmul_lhs]
    have hcub : F.le F.zero (F.mul (F.ofNat 81) (F.mul (F.mul δ δ) δ)) :=
      F.mul_nonneg _ _ (F.ofNat_nonneg 81) (F.mul_nonneg _ _ (F.mul_nonneg _ _ hδ hδ) hδ)
    have h1 := F.add_le_add_left _ _ (F.mul (F.ofNat 9) δ) (F.neg_le_neg hcub)
    rw [F.neg_zero, F.add_zero] at h1
    exact h1
  exact ⟨hident, hlb⟩

/-- Exact line-6713 algebraic excess identity (`atg_main.tex` §17, lines 6711-6719):
    Substituting `N = n_C + n_D + n_E + n_F + n_aux` rewrites `W_exc - L_exc` identically! -/
theorem theorem_two_phase_excess_identity
    (hA hB bA bB nC nD nE nF nAux δ K2 Kaux errRem : K) :
    let N := F.add nC (F.add nD (F.add nE (F.add nF nAux)))
    let W_exc := F.add (F.mul hA bA) (F.mul hB bB)
    let L_exc :=
      F.add (F.mul hA nE)
      (F.add (F.mul (F.add hA (F.mul K2 (F.mul δ δ))) nF)
      (F.add (F.mul hB nC)
      (F.add (F.mul (F.add (F.sub hB (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ))
                           (F.mul K2 (F.mul δ δ))) nD)
      (F.add (F.mul Kaux nAux) errRem))))
    F.sub W_exc L_exc =
      F.add (F.mul (F.sub hA hB) (F.sub bA (F.add nE nF)))
      (F.add (F.mul hB (F.sub (F.add bA bB) N))
      (F.sub (F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) nD)
             (F.add (F.mul (F.mul K2 (F.mul δ δ)) (F.add nD nF))
                    (F.add (F.mul (F.sub Kaux hB) nAux) errRem)))) := by
  intro N W_exc L_exc
  -- Verify equality by proving both sides + L_exc = W_exc!
  -- Wait: even cleaner, prove LHS + RHS_neg = 0 via direct expansion!
  -- Let s := (9/16)*δ, q := K2*δ^2
  let s := F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ
  let q := F.mul K2 (F.mul δ δ)
  -- Show RHS + L_exc = W_exc, then subtract L_exc from both sides!
  suffices hsum : F.add
      (F.add (F.mul (F.sub hA hB) (F.sub bA (F.add nE nF)))
      (F.add (F.mul hB (F.sub (F.add bA bB) N))
      (F.sub (F.mul s nD)
             (F.add (F.mul q (F.add nD nF))
                    (F.add (F.mul (F.sub Kaux hB) nAux) errRem)))))
      L_exc = W_exc by
    rw [← hsum, F.add_sub_cancel]
  -- Expand L_exc into a clean sum of terms matching the subtracted terms in RHS:
  have hL_split : L_exc =
      F.add (F.add (F.mul hA (F.add nE nF)) (F.mul hB (F.add nC (F.add nD nAux))))
      (F.sub (F.add (F.mul q (F.add nD nF)) (F.add (F.mul (F.sub Kaux hB) nAux) errRem))
             (F.mul s nD)) := by
    -- Show both sides + s*nD are equal!
    apply F.add_right_cancel (c := F.mul s nD)
    have hrhs_c :
        F.add (F.add (F.add (F.mul hA (F.add nE nF)) (F.mul hB (F.add nC (F.add nD nAux))))
                     (F.sub (F.add (F.mul q (F.add nD nF)) (F.add (F.mul (F.sub Kaux hB) nAux) errRem))
                            (F.mul s nD))) (F.mul s nD) =
        F.add (F.add (F.mul hA (F.add nE nF)) (F.mul hB (F.add nC (F.add nD nAux))))
              (F.add (F.mul q (F.add nD nF)) (F.add (F.mul (F.sub Kaux hB) nAux) errRem)) := by
      rw [F.add_assoc, F.sub_add_cancel]
    rw [hrhs_c]
    -- Expand all products cleanly using distributivity
    dsimp only [L_exc]
    have h1 : F.mul (F.add hA q) nF = F.add (F.mul hA nF) (F.mul q nF) := F.right_distrib hA q nF
    have h2 : F.mul (F.add (F.sub hB s) q) nD =
              F.add (F.sub (F.mul hB nD) (F.mul s nD)) (F.mul q nD) := by
      rw [F.right_distrib, F.sub_mul]
    have h3 : F.mul hA (F.add nE nF) = F.add (F.mul hA nE) (F.mul hA nF) := F.left_distrib hA nE nF
    have h4 : F.mul hB (F.add nC (F.add nD nAux)) =
              F.add (F.mul hB nC) (F.add (F.mul hB nD) (F.mul hB nAux)) := by
      rw [F.left_distrib, F.left_distrib]
    have h5 : F.mul q (F.add nD nF) = F.add (F.mul q nD) (F.mul q nF) := F.left_distrib q nD nF
    have h6 : F.add (F.mul hB nAux) (F.mul (F.sub Kaux hB) nAux) = F.mul Kaux nAux := by
      rw [F.sub_mul, F.add_comm, F.sub_add_cancel]
    rw [h1, h2, h3, h4, h5]
    -- Abelian group identity on 7 atoms:
    -- a1=hA*nE, a2=hA*nF, a3=q*nF, a4=hB*nC, a5=hB*nD, a6=q*nD, a7=Kaux*nAux, a8=errRem, a9=s*nD
    -- First cancel -a9 + a9 on LHS!
    have hlhs_cancel :
        F.add (F.add (F.mul hA nE)
              (F.add (F.add (F.mul hA nF) (F.mul q nF))
              (F.add (F.mul hB nC)
              (F.add (F.add (F.sub (F.mul hB nD) (F.mul s nD)) (F.mul q nD))
              (F.add (F.mul Kaux nAux) errRem))))) (F.mul s nD) =
        F.add (F.mul hA nE)
        (F.add (F.mul hA nF)
        (F.add (F.mul q nF)
        (F.add (F.mul hB nC)
        (F.add (F.mul hB nD)
        (F.add (F.mul q nD)
        (F.add (F.mul Kaux nAux) errRem)))))) := by
      -- Pull s*nD inside to cancel F.sub (hB*nD) (s*nD)
      have hmove : ∀ u v, F.add (F.add (F.sub u (F.mul s nD)) v) (F.mul s nD) = F.add u v := by
        intro u v
        rw [F.add_comm (F.sub u _) v, F.add_assoc, F.sub_add_cancel, F.add_comm]
      have hr : ∀ a b c d e f,
          F.add (F.add a (F.add b (F.add c (F.add d e)))) f =
          F.add a (F.add b (F.add c (F.add (F.add d f) e))) := by
        intro a b c d e f
        rw [F.add_assoc a, F.add_assoc b, F.add_assoc c, F.add_assoc d,
            F.add_comm e f, ← F.add_assoc d]
      rw [hr, hmove, F.add_assoc (F.mul hA nF), F.add_assoc (F.mul hB nD)]
    rw [hlhs_cancel]
    -- Now rearrange RHS using h6 (hB*nAux + (Kaux-hB)*nAux = Kaux*nAux)!
    have hrhs_rearr :
        F.add (F.add (F.add (F.mul hA nE) (F.mul hA nF))
                     (F.add (F.mul hB nC) (F.add (F.mul hB nD) (F.mul hB nAux))))
              (F.add (F.add (F.mul q nD) (F.mul q nF))
                     (F.add (F.mul (F.sub Kaux hB) nAux) errRem)) =
        F.add (F.mul hA nE)
        (F.add (F.mul hA nF)
        (F.add (F.mul q nF)
        (F.add (F.mul hB nC)
        (F.add (F.mul hB nD)
        (F.add (F.mul q nD)
        (F.add (F.mul Kaux nAux) errRem)))))) := by
      -- Combine hB*nAux + (Kaux-hB)*nAux = Kaux*nAux
      rw [F.add_assoc (F.mul hA nE), F.add_assoc (F.mul hA nE)]
      congr 1
      rw [F.add_assoc (F.mul hA nF)]
      congr 1
      -- Remaining: (hB*nC + (hB*nD + hB*nAux)) + ((q*nD + q*nF) + ((Kaux-hB)*nAux + errRem))
      --          = q*nF + (hB*nC + (hB*nD + (q*nD + (Kaux*nAux + errRem))))
      rw [F.add_comm (F.mul q nD) (F.mul q nF), F.add_assoc (F.mul q nF),
          F.add_comm (F.add (F.mul hB nC) _) (F.add (F.mul q nF) _),
          F.add_assoc (F.mul q nF)]
      congr 1
      -- Remaining: (q*nD + ((Kaux-hB)*nAux + errRem)) + (hB*nC + (hB*nD + hB*nAux))
      --          = hB*nC + (hB*nD + (q*nD + (Kaux*nAux + errRem)))
      rw [F.add_comm (F.add (F.mul q nD) _), F.add_assoc (F.mul hB nC)]
      congr 1
      rw [F.add_assoc (F.mul hB nD)]
      congr 1
      -- Remaining: hB*nAux + (q*nD + ((Kaux-hB)*nAux + errRem)) = q*nD + (Kaux*nAux + errRem)
      rw [← F.add_assoc (F.mul hB nAux) (F.mul q nD), F.add_comm (F.mul hB nAux) (F.mul q nD),
          F.add_assoc (F.mul q nD)]
      congr 1
      rw [← F.add_assoc, h6]
    rw [hrhs_rearr]
  -- Now substitute hL_split into hsum and cancel the (s*nD - Q) + (Q - s*nD) terms!
  rw [hL_split]
  let Q := F.add (F.mul q (F.add nD nF)) (F.add (F.mul (F.sub Kaux hB) nAux) errRem)
  have hQ_cancel : F.add (F.sub (F.mul s nD) Q) (F.sub Q (F.mul s nD)) = F.zero := by
    simp only [OrderedField.sub]
    rw [F.add_assoc (F.mul s nD), ← F.add_assoc (F.neg Q) Q, F.add_left_neg, F.zero_add,
        F.add_right_neg]
  let P1 := F.mul (F.sub hA hB) (F.sub bA (F.add nE nF))
  let P2 := F.mul hB (F.sub (F.add bA bB) N)
  let R1 := F.add (F.mul hA (F.add nE nF)) (F.mul hB (F.add nC (F.add nD nAux)))
  have hcancel_all :
      F.add (F.add P1 (F.add P2 (F.sub (F.mul s nD) Q))) (F.add R1 (F.sub Q (F.mul s nD))) =
      F.add (F.add P1 P2) R1 := by
    rw [← F.add_assoc P1 P2, F.add_assoc (F.add P1 P2),
        F.add_comm (F.sub (F.mul s nD) Q) (F.add R1 _),
        F.add_assoc R1, F.add_comm (F.sub Q (F.mul s nD)) (F.sub (F.mul s nD) Q),
        hQ_cancel, F.add_zero]
  rw [hcancel_all]
  -- Finally prove (hA-hB)*(bA - (nE+nF)) + hB*(bA+bB - N) + hA*(nE+nF) + hB*(nC+nD+nAux) = hA*bA + hB*bB!
  have hN_split : N = F.add (F.add nE nF) (F.add nC (F.add nD nAux)) := by
    dsimp only [N]
    calc
      F.add nC (F.add nD (F.add nE (F.add nF nAux)))
        = F.add nC (F.add nD (F.add (F.add nE nF) nAux)) := by rw [F.add_assoc nE nF nAux]
      _ = F.add nC (F.add (F.add nE nF) (F.add nD nAux)) := by
            rw [← F.add_assoc nD (F.add nE nF), F.add_comm nD (F.add nE nF), F.add_assoc (F.add nE nF)]
      _ = F.add (F.add nE nF) (F.add nC (F.add nD nAux)) := by
            rw [← F.add_assoc nC (F.add nE nF), F.add_comm nC (F.add nE nF), F.add_assoc (F.add nE nF)]
  dsimp only [P1, P2, R1, W_exc]
  rw [hN_split, F.sub_mul, F.mul_sub, F.mul_sub, F.mul_sub, F.left_distrib hB bA bB,
      F.left_distrib hB (F.add nE nF)]
  -- Let A1=hA*bA, A2=hA*(nE+nF), B1=hB*bA, B2=hB*bB, B3=hB*(nE+nF), B4=hB*(nC+nD+nAux):
  -- ((A1 - A2) - (B1 - B3)) + ((B1 + B2) - (B3 + B4)) + (A2 + B4) = A1 + B2!
  generalize F.mul hA bA = A1
  generalize F.mul hA (F.add nE nF) = A2
  generalize F.mul hB bA = B1
  generalize F.mul hB bB = B2
  generalize F.mul hB (F.add nE nF) = B3
  generalize F.mul hB (F.add nC (F.add nD nAux)) = B4
  -- Cancel -A2 with +A2, -B4 with +B4, -B1 with +B1, +B3 with -B3!
  simp only [OrderedField.sub]
  rw [F.neg_add, F.neg_neg, F.neg_add]
  -- Move A2 and B4 next to their negatives
  -- Step 1: ((A1 + -A2) + (-B1 + B3)) + ((B1 + B2) + (-B3 + -B4)) + (A2 + B4)
  have hcancel1 : F.add (F.add (F.add A1 (F.neg A2)) (F.add (F.neg B1) B3))
                        (F.add (F.add B1 B2) (F.add (F.neg B3) (F.neg B4))) =
                  F.add (F.add A1 B2) (F.add (F.neg A2) (F.neg B4)) := by
    -- Cancel -B1 with B1 and B3 with -B3:
    have hmid : F.add (F.add (F.neg B1) B3) (F.add (F.add B1 B2) (F.add (F.neg B3) (F.neg B4))) =
                F.add B2 (F.neg B4) := by
      have hB1 : F.add (F.add (F.neg B1) B3) (F.add B1 B2) = F.add B3 B2 := by
        rw [F.add_assoc (F.neg B1), ← F.add_assoc B3 B1, F.add_comm B3 B1,
            F.add_assoc B1 B3 B2, ← F.add_assoc (F.neg B1) B1, F.add_left_neg, F.zero_add]
      rw [← F.add_assoc (F.add (F.neg B1) B3) (F.add B1 B2), hB1,
          F.add_assoc B3 B2, F.add_comm B2 (F.add (F.neg B3) (F.neg B4)),
          F.add_assoc (F.neg B3), ← F.add_assoc B3 (F.neg B3),
          F.add_right_neg, F.zero_add, F.add_comm]
    rw [F.add_assoc (F.add A1 (F.neg A2)), hmid,
        F.add_assoc A1 (F.neg A2), ← F.add_assoc (F.neg A2) B2,
        F.add_comm (F.neg A2) B2, F.add_assoc B2 (F.neg A2), ← F.add_assoc A1]
  rw [hcancel1, F.add_assoc (F.add A1 B2)]
  have hAB : F.add (F.add (F.neg A2) (F.neg B4)) (F.add A2 B4) = F.zero := by
    rw [F.add_assoc (F.neg A2), F.add_comm A2 B4, ← F.add_assoc (F.neg B4) B4,
        F.add_left_neg, F.zero_add, F.add_left_neg]
  rw [hAB, F.add_zero]

/-- **PILLAR 4 (`theorem_two_phase_matrix_bk_spectral_gap`) (`[机证]` UNCONDITIONAL!)**:
    Constructive machine-checked proof of `atg_main.tex` §17 Lemma B1 (lines 6713-6729):
    When a two-phase matrix-product BK evaluator is blinded to `n_D > 0` bits of Phase-A
    controller state `D` in Phase B, with `n_F ≤ M * n_D` (`M ≥ 0`), quadratic constant
    `K2 > 0`, and explicit constructive choices:
      `δ = 9 / (32 * K2 * (1 + M)) > 0`,
      `c = 9 * δ / 32 = 81 / (1024 * K2 * (1 + M)) > 0`,
    every payload satisfying `b_A ≥ n_E + n_F - c * n_D`, `b_A + b_B ≥ N - c * n_D`,
    and `(K_aux - 1/8) * n_aux + err_rem ≤ (9 * δ / 128) * n_D` satisfies the STRICT
    POSITIVE SPECTRAL GAP:
      `(w - L) / η^2 ≥ (9 * δ / 128) * n_D = (81 / (4096 * K2 * (1 + M))) * n_D > 0`,
    and hence `w - L ≥ (81 / (4096 * K2 * (1 + M))) * η^2 * n_D > 0`! -/
theorem theorem_two_phase_matrix_bk_spectral_gap
    (M K2 Kaux η nC nD nE nF nAux bA bB errRem : K)
    (hM : F.le F.zero M) (hK2 : F.lt F.zero K2) (hη : F.lt F.zero η) (hnD : F.lt F.zero nD)
    (hnF : F.le nF (F.mul M nD)) :
    let hA := F.div F.one (F.ofNat 2)
    let hB := F.div F.one (F.ofNat 8)
    let N := F.add nC (F.add nD (F.add nE (F.add nF nAux)))
    let δ := F.div (F.ofNat 9) (F.mul (F.ofNat 32) (F.mul K2 (F.add F.one M)))
    let c := F.div (F.mul (F.ofNat 9) δ) (F.ofNat 32)
    let W_exc := F.add (F.mul hA bA) (F.mul hB bB)
    let L_exc :=
      F.add (F.mul hA nE)
      (F.add (F.mul (F.add hA (F.mul K2 (F.mul δ δ))) nF)
      (F.add (F.mul hB nC)
      (F.add (F.mul (F.add (F.sub hB (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ))
                           (F.mul K2 (F.mul δ δ))) nD)
      (F.add (F.mul Kaux nAux) errRem))))
    let w := F.add N (F.mul (F.mul η η) W_exc)
    let L := F.add N (F.mul (F.mul η η) L_exc)
    F.le (F.sub (F.add nE nF) (F.mul c nD)) bA →
    F.le (F.sub N (F.mul c nD)) (F.add bA bB) →
    F.le (F.add (F.mul (F.sub Kaux hB) nAux) errRem)
         (F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128)) nD) →
    F.lt F.zero δ ∧
    F.lt F.zero c ∧
    F.lt F.zero (F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M)))) nD) ∧
    F.le (F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M)))) nD)
         (F.sub W_exc L_exc) ∧
    F.lt F.zero (F.sub w L) := by
  intro hA hB N δ c W_exc L_exc w L hbA hbAB haux
  have h1pM_pos : F.lt F.zero (F.add F.one M) := by
    have h1 := F.add_le_add_left F.zero M F.one hM
    rw [F.add_zero] at h1
    exact F.lt_of_lt_of_le F.zero_lt_one h1
  have hK1M_pos : F.lt F.zero (F.mul K2 (F.add F.one M)) := F.mul_pos hK2 h1pM_pos
  have h32_pos : F.lt F.zero (F.ofNat 32) := F.ofNat_pos (by omega)
  have h16_pos : F.lt F.zero (F.ofNat 16) := F.ofNat_pos (by omega)
  have h128_pos : F.lt F.zero (F.ofNat 128) := F.ofNat_pos (by omega)
  have h4096_pos : F.lt F.zero (F.ofNat 4096) := F.ofNat_pos (by omega)
  have h9_pos : F.lt F.zero (F.ofNat 9) := F.ofNat_pos (by omega)
  have h81_pos : F.lt F.zero (F.ofNat 81) := F.ofNat_pos (by omega)
  have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
  have h8_pos : F.lt F.zero (F.ofNat 8) := F.ofNat_pos (by omega)
  have h32K1M_pos : F.lt F.zero (F.mul (F.ofNat 32) (F.mul K2 (F.add F.one M))) :=
    F.mul_pos h32_pos hK1M_pos
  have hδ_pos : F.lt F.zero δ := F.div_pos h9_pos h32K1M_pos
  have hc_pos : F.lt F.zero c := F.div_pos (F.mul_pos h9_pos hδ_pos) h32_pos
  have h4096K1M_pos : F.lt F.zero (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M))) :=
    F.mul_pos h4096_pos hK1M_pos
  have hgap_pos : F.lt F.zero
      (F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M)))) nD) :=
    F.mul_pos (F.div_pos h81_pos h4096K1M_pos) hnD
  -- Exact identity: (9 * δ) / 128 = 81 / (4096 * K2 * (1 + M))
  have h9δ128 : F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128) =
                F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M))) := by
    have h4096_eq : F.ofNat 4096 = F.mul (F.ofNat 32) (F.ofNat 128) := by rw [← F.ofNat_mul]
    have h81_eq : F.ofNat 81 = F.mul (F.ofNat 9) (F.ofNat 9) := by rw [← F.ofNat_mul]
    have hcross : F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128))
                        (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M))) = F.ofNat 81 := by
      rw [h4096_eq, F.mul_comm (F.ofNat 32) (F.ofNat 128), F.mul_assoc (F.ofNat 128),
          ← F.mul_assoc, F.div_mul_cancel (F.ne_of_gt h128_pos),
          F.mul_assoc (F.ofNat 9) δ, F.div_mul_cancel (F.ne_of_gt h32K1M_pos), ← h81_eq]
    rw [← hcross, F.mul_div_cancel (F.ne_of_gt h4096K1M_pos)]
  -- Step 1: Rewrite W_exc - L_exc via theorem_two_phase_excess_identity!
  have hid := theorem_two_phase_excess_identity F hA hB bA bB nC nD nE nF nAux δ K2 Kaux errRem
  -- Step 2: Bound term 1 + term 2 ≥ -hA * c * nD
  have hhA_ge_hB : F.le F.zero (F.sub hA hB) := by
    rw [F.sub_nonneg_iff]
    dsimp only [hA, hB]
    rw [F.div_le_iff_le_mul h8_pos]
    have : F.mul (F.div F.one (F.ofNat 2)) (F.ofNat 8) = F.ofNat 4 := by
      have h82 : F.ofNat 8 = F.mul (F.ofNat 2) (F.ofNat 4) := by rw [← F.ofNat_mul]
      rw [h82, ← F.mul_assoc, F.div_mul_cancel (F.ne_of_gt h2_pos), F.one_mul]
    rw [this]
    have h14 : F.le (F.ofNat 1) (F.ofNat 4) := F.ofNat_le_ofNat (by omega)
    rw [F.ofNat_one] at h14
    exact h14
  have hhB_nonneg : F.le F.zero hB := F.le_of_lt (F.div_pos F.zero_lt_one h8_pos)
  have hdiffA : F.le (F.neg (F.mul c nD)) (F.sub bA (F.add nE nF)) := by
    have h1 := F.add_le_add_right (F.neg (F.add nE nF)) hbA
    simp only [OrderedField.sub] at h1 ⊢
    rw [F.add_comm (F.add nE nF), F.add_assoc, F.add_right_neg, F.add_zero] at h1
    exact h1
  have hdiffAB : F.le (F.neg (F.mul c nD)) (F.sub (F.add bA bB) N) := by
    have h1 := F.add_le_add_right (F.neg N) hbAB
    simp only [OrderedField.sub] at h1 ⊢
    rw [F.add_comm N, F.add_assoc, F.add_right_neg, F.add_zero] at h1
    exact h1
  have ht12 : F.le (F.neg (F.mul (F.mul hA c) nD))
                   (F.add (F.mul (F.sub hA hB) (F.sub bA (F.add nE nF)))
                          (F.mul hB (F.sub (F.add bA bB) N))) := by
    have hm1 := F.mul_le_mul_of_nonneg_left hhA_ge_hB hdiffA
    have hm2 := F.mul_le_mul_of_nonneg_left hhB_nonneg hdiffAB
    have hsum := F.add_le_add hm1 hm2
    have hsimp : F.add (F.mul (F.sub hA hB) (F.neg (F.mul c nD)))
                       (F.mul hB (F.neg (F.mul c nD))) =
                 F.neg (F.mul (F.mul hA c) nD) := by
      rw [← F.right_distrib, F.sub_add_cancel, F.mul_neg, F.mul_assoc]
    rw [hsimp] at hsum
    exact hsum
  -- Exact value: hA * c = (9 * δ) / 64 = (18 * δ) / 128
  have hhAc : F.mul hA c = F.div (F.mul (F.ofNat 18) δ) (F.ofNat 128) := by
    dsimp only [hA, c]
    have hcross : F.mul (F.mul (F.div F.one (F.ofNat 2)) (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 32)))
                        (F.ofNat 128) = F.mul (F.ofNat 18) δ := by
      have h128 : F.ofNat 128 = F.mul (F.ofNat 2) (F.mul (F.ofNat 32) (F.ofNat 2)) := by
        rw [← F.ofNat_mul, ← F.ofNat_mul]
      calc
        F.mul (F.mul (F.div F.one (F.ofNat 2)) (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 32))) (F.ofNat 128)
          = F.mul (F.mul (F.div F.one (F.ofNat 2)) (F.ofNat 2))
                  (F.mul (F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 32)) (F.ofNat 32)) (F.ofNat 2)) := by
              rw [h128]
              generalize F.div F.one (F.ofNat 2) = x1
              generalize F.div (F.mul (F.ofNat 9) δ) (F.ofNat 32) = x2
              rw [F.mul_assoc x1 x2, ← F.mul_assoc x2 (F.ofNat 2), F.mul_comm x2 (F.ofNat 2),
                  F.mul_assoc (F.ofNat 2) x2, ← F.mul_assoc x1 (F.ofNat 2),
                  ← F.mul_assoc x2 (F.ofNat 32)]
        _ = F.mul (F.ofNat 18) δ := by
              rw [F.div_mul_cancel (F.ne_of_gt h2_pos), F.one_mul,
                  F.div_mul_cancel (F.ne_of_gt h32_pos),
                  F.mul_comm _ (F.ofNat 2), ← F.mul_assoc, ← F.ofNat_mul]
    rw [← hcross, F.mul_div_cancel (F.ne_of_gt h128_pos)]
  -- Step 3: Bound quadratic term K2 * δ^2 * (nD + nF) ≤ (9 * δ / 32) * nD = (36 * δ / 128) * nD!
  have hquad : F.le (F.mul (F.mul K2 (F.mul δ δ)) (F.add nD nF))
                    (F.mul (F.div (F.mul (F.ofNat 36) δ) (F.ofNat 128)) nD) := by
    have hnDF : F.le (F.add nD nF) (F.mul (F.add F.one M) nD) := by
      rw [F.right_distrib, F.one_mul]
      exact F.add_le_add_left _ _ nD hnF
    have hKδ2_nonneg : F.le F.zero (F.mul K2 (F.mul δ δ)) :=
      F.mul_nonneg _ _ (F.le_of_lt hK2) (F.mul_nonneg _ _ (F.le_of_lt hδ_pos) (F.le_of_lt hδ_pos))
    have h1 := F.mul_le_mul_of_nonneg_left hKδ2_nonneg hnDF
    have heq_quad : F.mul (F.mul K2 (F.mul δ δ)) (F.mul (F.add F.one M) nD) =
                    F.mul (F.div (F.mul (F.ofNat 36) δ) (F.ofNat 128)) nD := by
      have hcoef : F.mul (F.mul K2 (F.mul δ δ)) (F.add F.one M) =
                   F.div (F.mul (F.ofNat 36) δ) (F.ofNat 128) := by
        have hcross : F.mul (F.mul (F.mul K2 (F.mul δ δ)) (F.add F.one M)) (F.ofNat 128) =
                      F.mul (F.ofNat 36) δ := by
          have h128 : F.ofNat 128 = F.mul (F.ofNat 32) (F.ofNat 4) := by rw [← F.ofNat_mul]
          rw [h128]
          have hre : F.mul (F.mul (F.mul K2 (F.mul δ δ)) (F.add F.one M)) (F.mul (F.ofNat 32) (F.ofNat 4)) =
                     F.mul (F.mul δ (F.mul (F.ofNat 32) (F.mul K2 (F.add F.one M)))) (F.mul (F.ofNat 4) δ) := by
            let A := F.mul K2 (F.add F.one M)
            have h1 : F.mul (F.mul K2 (F.mul δ δ)) (F.add F.one M) = F.mul A (F.mul δ δ) := by
              dsimp only [A]
              rw [F.mul_assoc K2 (F.mul δ δ), F.mul_comm (F.mul δ δ) (F.add F.one M), ← F.mul_assoc K2]
            rw [h1]
            change F.mul (F.mul A (F.mul δ δ)) (F.mul (F.ofNat 32) (F.ofNat 4)) =
                   F.mul (F.mul δ (F.mul (F.ofNat 32) A)) (F.mul (F.ofNat 4) δ)
            calc
              F.mul (F.mul A (F.mul δ δ)) (F.mul (F.ofNat 32) (F.ofNat 4))
                = F.mul (F.mul A (F.ofNat 32)) (F.mul (F.mul δ δ) (F.ofNat 4)) := by
                    rw [F.mul_assoc A (F.mul δ δ), ← F.mul_assoc (F.mul δ δ) (F.ofNat 32),
                        F.mul_comm (F.mul δ δ) (F.ofNat 32), F.mul_assoc (F.ofNat 32), ← F.mul_assoc A]
              _ = F.mul (F.mul (F.ofNat 32) A) (F.mul δ (F.mul (F.ofNat 4) δ)) := by
                    rw [F.mul_comm A (F.ofNat 32), F.mul_assoc δ δ (F.ofNat 4), F.mul_comm δ (F.ofNat 4)]
              _ = F.mul (F.mul δ (F.mul (F.ofNat 32) A)) (F.mul (F.ofNat 4) δ) := by
                    rw [← F.mul_assoc (F.mul (F.ofNat 32) A) δ, F.mul_comm (F.mul (F.ofNat 32) A) δ]
          rw [hre, F.div_mul_cancel (F.ne_of_gt h32K1M_pos), ← F.mul_assoc, ← F.ofNat_mul]
        rw [← hcross, F.mul_div_cancel (F.ne_of_gt h128_pos)]
      rw [← F.mul_assoc, hcoef]
    rw [heq_quad] at h1
    exact h1
  -- Step 4: Combine all 4 terms cleanly using common denominator 128!
  -- (72 - 18 - 36 - 9) / 128 * δ * nD = (9 / 128) * δ * nD!
  have h72 : F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ = F.div (F.mul (F.ofNat 72) δ) (F.ofNat 128) := by
    have hcross : F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) (F.ofNat 128) = F.mul (F.ofNat 72) δ := by
      have h128 : F.ofNat 128 = F.mul (F.ofNat 16) (F.ofNat 8) := by rw [← F.ofNat_mul]
      rw [h128, ← F.mul_assoc, F.mul_assoc (F.div _ _), F.mul_comm δ (F.ofNat 16),
          ← F.mul_assoc (F.div _ _), F.div_mul_cancel (F.ne_of_gt h16_pos),
          F.mul_comm _ (F.ofNat 8), ← F.mul_assoc (F.ofNat 8), ← F.ofNat_mul,
          show 8 * 9 = 72 from rfl]
    rw [← hcross, F.mul_div_cancel (F.ne_of_gt h128_pos)]
  have hneg_quad_aux :
      F.le (F.neg (F.add (F.mul (F.div (F.mul (F.ofNat 36) δ) (F.ofNat 128)) nD)
                         (F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128)) nD)))
           (F.neg (F.add (F.mul (F.mul K2 (F.mul δ δ)) (F.add nD nF))
                         (F.add (F.mul (F.sub Kaux hB) nAux) errRem))) :=
    F.neg_le_neg (F.add_le_add hquad haux)
  have hcombine := F.add_le_add ht12 (F.add_le_add_left _ _ (F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) nD) hneg_quad_aux)
  -- Reassociate LHS of hid to match hcombine's RHS
  have hrhs_eq :
      F.add (F.add (F.mul (F.sub hA hB) (F.sub bA (F.add nE nF)))
                   (F.mul hB (F.sub (F.add bA bB) N)))
            (F.sub (F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) nD)
                   (F.add (F.mul (F.mul K2 (F.mul δ δ)) (F.add nD nF))
                          (F.add (F.mul (F.sub Kaux hB) nAux) errRem))) =
      F.sub W_exc L_exc := by
    rw [hid, F.add_assoc]
  change F.le _ (F.add (F.add (F.mul (F.sub hA hB) (F.sub bA (F.add nE nF)))
                              (F.mul hB (F.sub (F.add bA bB) N)))
                       (F.sub (F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) nD)
                              (F.add (F.mul (F.mul K2 (F.mul δ δ)) (F.add nD nF))
                                     (F.add (F.mul (F.sub Kaux hB) nAux) errRem)))) at hcombine
  rw [hrhs_eq] at hcombine
  -- Simplify LHS of hcombine = (9*δ/128) * nD!
  have hlhs_simp :
      F.add (F.neg (F.mul (F.mul hA c) nD))
            (F.add (F.mul (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ) nD)
                   (F.neg (F.add (F.mul (F.div (F.mul (F.ofNat 36) δ) (F.ofNat 128)) nD)
                                 (F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128)) nD)))) =
      F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128)) nD := by
    rw [hhAc, h72]
    let u := F.mul (F.div δ (F.ofNat 128)) nD
    have hfac : ∀ k : Nat, F.mul (F.div (F.mul (F.ofNat k) δ) (F.ofNat 128)) nD = F.mul (F.ofNat k) u := by
      intro k
      dsimp only [u, OrderedField.div]
      rw [F.mul_assoc (F.ofNat k), F.mul_assoc (F.ofNat k)]
    rw [hfac 18, hfac 72, hfac 36, hfac 9]
    -- -18u + (72u + -(36u + 9u)) = 9u!
    have h72eq : F.ofNat 72 = F.add (F.ofNat 18) (F.add (F.ofNat 36) (F.add (F.ofNat 9) (F.ofNat 9))) := by
      rw [← F.ofNat_add, ← F.ofNat_add, ← F.ofNat_add]
    rw [h72eq, F.right_distrib, F.right_distrib, F.right_distrib, F.neg_add]
    let a18 := F.mul (F.ofNat 18) u
    let a36 := F.mul (F.ofNat 36) u
    let a9 := F.mul (F.ofNat 9) u
    change F.add (F.neg a18) (F.add (F.add a18 (F.add a36 (F.add a9 a9))) (F.add (F.neg a36) (F.neg a9))) = a9
    have h1 : F.add (F.neg a18) (F.add (F.add a18 (F.add a36 (F.add a9 a9))) (F.add (F.neg a36) (F.neg a9))) =
              F.add (F.add a36 (F.add a9 a9)) (F.add (F.neg a36) (F.neg a9)) := by
      rw [← F.add_assoc (F.neg a18), ← F.add_assoc (F.neg a18) a18, F.add_left_neg, F.zero_add]
    rw [h1]
    have h2 : F.add (F.add a36 (F.add a9 a9)) (F.add (F.neg a36) (F.neg a9)) =
              F.add (F.add a9 a9) (F.neg a9) := by
      rw [F.add_assoc a36, ← F.add_assoc (F.add a9 a9) (F.neg a36),
          F.add_comm (F.add a9 a9) (F.neg a36), F.add_assoc (F.neg a36),
          ← F.add_assoc a36 (F.neg a36), F.add_right_neg, F.zero_add]
    rw [h2, F.add_assoc, F.add_right_neg, F.add_zero]
  rw [hlhs_simp, h9δ128] at hcombine
  -- Finally, w - L = η^2 * (W_exc - L_exc) > 0!
  have hwL_pos : F.lt F.zero (F.sub w L) := by
    have hsub : F.sub w L = F.mul (F.mul η η) (F.sub W_exc L_exc) := by
      dsimp only [w, L]
      rw [F.mul_sub]
      simp only [OrderedField.sub]
      rw [F.neg_add, F.add_assoc N, ← F.add_assoc (F.mul _ W_exc) (F.neg N),
          F.add_comm (F.mul _ W_exc) (F.neg N),
          F.add_assoc (F.neg N), ← F.add_assoc N (F.neg N),
          F.add_right_neg, F.zero_add]
    rw [hsub]
    exact F.mul_pos (F.mul_pos hη hη) (F.lt_of_lt_of_le hgap_pos hcombine)
  exact ⟨hδ_pos, hc_pos, hgap_pos, hcombine, hwL_pos⟩

/-- **Phase-B-Alone Spectral Gap (`atg_main.tex` §17, lines 6731-6740) (`[机证]`)**:
    With no followers (`n_E = n_F = b_A = 0`), `N = n_C + n_D + n_aux`, `b_B ≥ N - c * n_D`,
    and `n_aux < (1 - c) * n_D`, the exact gap satisfies:
    `h_B * (b_B - n_C - 2 * n_aux) ≥ h_B * ((1 - c) * n_D - n_aux) > 0`. -/
theorem theorem_phase_B_alone_spectral_gap
    (c nC nD nAux bB : K)
    (hbB : F.le (F.sub (F.add nC (F.add nD nAux)) (F.mul c nD)) bB)
    (haux : F.lt nAux (F.mul (F.sub F.one c) nD)) :
    let hB := F.div F.one (F.ofNat 8)
    let gap := F.mul hB (F.sub bB (F.add nC (F.mul (F.ofNat 2) nAux)))
    F.le (F.mul hB (F.sub (F.mul (F.sub F.one c) nD) nAux)) gap ∧
    F.lt F.zero gap := by
  intro hB gap
  have h8_pos : F.lt F.zero (F.ofNat 8) := F.ofNat_pos (by omega)
  have hhB_pos : F.lt F.zero hB := F.div_pos F.zero_lt_one h8_pos
  have hdiff : F.le (F.sub (F.mul (F.sub F.one c) nD) nAux)
                    (F.sub bB (F.add nC (F.mul (F.ofNat 2) nAux))) := by
    have h1 := F.add_le_add_right (F.neg (F.add nC (F.mul (F.ofNat 2) nAux))) hbB
    have hlhs : F.add (F.sub (F.add nC (F.add nD nAux)) (F.mul c nD))
                      (F.neg (F.add nC (F.mul (F.ofNat 2) nAux))) =
                F.sub (F.mul (F.sub F.one c) nD) nAux := by
      rw [F.sub_mul, F.one_mul]
      have h2aux : F.mul (F.ofNat 2) nAux = F.add nAux nAux := by
        simp [OrderedField.ofNat, F.zero_add, F.right_distrib, F.one_mul]
      rw [h2aux]
      simp only [OrderedField.sub]
      rw [F.neg_add, F.neg_add]
      -- (nC + (nD + nAux) + -c*nD) + (-nC + (-nAux + -nAux)) = (nD + -c*nD) + -nAux
      have hc1 : F.add (F.add nC (F.add nD nAux)) (F.add (F.neg nC) (F.add (F.neg nAux) (F.neg nAux))) =
                 F.add nD (F.neg nAux) := by
        rw [F.add_assoc nC, ← F.add_assoc (F.add nD nAux) (F.neg nC),
            F.add_comm (F.add nD nAux) (F.neg nC), F.add_assoc (F.neg nC),
            ← F.add_assoc nC (F.neg nC), F.add_right_neg, F.zero_add,
            F.add_assoc nD nAux, ← F.add_assoc nAux (F.neg nAux),
            F.add_right_neg, F.zero_add]
      rw [F.add_assoc (F.add nC (F.add nD nAux)) (F.neg (F.mul c nD)),
          F.add_comm (F.neg (F.mul c nD)) (F.add (F.neg nC) _),
          ← F.add_assoc (F.add nC (F.add nD nAux)), hc1,
          F.add_assoc nD, F.add_comm (F.neg nAux) (F.neg (F.mul c nD)), ← F.add_assoc nD]
    rw [hlhs] at h1
    exact h1
  have hle := F.mul_le_mul_of_nonneg_left (F.le_of_lt hhB_pos) hdiff
  have hpos_inner : F.lt F.zero (F.sub (F.mul (F.sub F.one c) nD) nAux) :=
    (F.sub_pos_iff).mpr haux
  have hpos := F.lt_of_lt_of_le (F.mul_pos hhB_pos hpos_inner) hle
  exact ⟨hle, hpos⟩

end TwoPhaseCircuitGap

/-! ## Part 5: Master Packaging Theorem (`track45d_atg_multicut_and_code_bk_master`) -/

theorem track45d_atg_multicut_and_code_bk_master :
    -- Pillar 1: 2D Equilateral Triangle Separation (ATG §1.2)
    (∀ (S : PlanarSpectralSystem),
      (∀ d, 2 ≤ d →
        ExactRowRank S.F (flatten0 S.F (Y_diag d)) ∧
        ExactRowRank S.F (flatten0 S.F (U_CW d))) ∧
      (∀ d, 25 ≤ d → S.F.lt (S.φ (U_CW d)) (S.φ (Y_diag d))) ∧
      (∀ G : Nat, ∃ d : Nat, 28 ≤ d ∧
        (S.F.lt S.F.zero (S.φ (U_CW d)) →
          S.F.le (S.F.ofNat G) (S.F.sub (S.H (Y_diag d)) (S.H (U_CW d)))))) ∧
    -- Pillar 2: Unconditional F_2 Direction Codes, Forney-Trott, & 5-PN Collapse Witness
    ((∀ {c : Nat} (C : LinearCode c) (S : Fin c → Bool),
        C.cutRank S * C.card = (C.projCode S).card * (C.projCode (compCut S)).card) ∧
     (cdd102_D182.card = 2 ∧ (restrictAffine cdd102_D182 cdd102_ell).card = 1 ∧
      (∀ i : Fin 5, cdd102_D182.queryCutRank (fun b => xor (cdd102_pn_alpha i) (inner (cdd102_pn_w i) b)) = 2) ∧
      (∀ i : Fin 5, (restrictAffine cdd102_D182 cdd102_ell).queryCutRank
        (fun b => xor (cdd102_pn_alpha i) (inner (cdd102_pn_w i) b)) = 1))) ∧
    -- Pillar 3: Parity Entanglement Counterexample + ATG Segment Extrusion Decrease
    (((fullCode 2).cutRank (fun i => i.val == 0) = 1 ∧
      (restrictCode (fullCode 2) (fun _ => true)).cutRank (fun i => i.val == 0) = 2) ∧
     (∀ {c : Nat} (G : GaussianCodeSpectralSystem c) (v_norm : G.K),
       ∀ (C : LinearCode c) (ls : List (Vec2 c)),
         (∀ ch, ch ∈ G.chambers → StateDetermining C ch.cut) →
         GaussianCodeSpectralSystem.IndepChain C ls →
         G.F.le (G.F.add (G.H_extrude v_norm (GaussianCodeSpectralSystem.applyConstraints C ls))
                         (G.F.mul (G.F.ofNat ls.length) v_norm))
                (G.H_extrude v_norm C))) ∧
    -- Pillar 4: Two-Phase Matrix-Product BK Circuit Spectral Gap (ATG §17)
    (∀ {K : Type} (F : OrderedField K) (M K2 Kaux η nC nD nE nF nAux bA bB errRem : K),
      F.le F.zero M → F.lt F.zero K2 → F.lt F.zero η → F.lt F.zero nD →
      F.le nF (F.mul M nD) →
      let hA := F.div F.one (F.ofNat 2)
      let hB := F.div F.one (F.ofNat 8)
      let N := F.add nC (F.add nD (F.add nE (F.add nF nAux)))
      let δ := F.div (F.ofNat 9) (F.mul (F.ofNat 32) (F.mul K2 (F.add F.one M)))
      let c := F.div (F.mul (F.ofNat 9) δ) (F.ofNat 32)
      let W_exc := F.add (F.mul hA bA) (F.mul hB bB)
      let L_exc :=
        F.add (F.mul hA nE)
        (F.add (F.mul (F.add hA (F.mul K2 (F.mul δ δ))) nF)
        (F.add (F.mul hB nC)
        (F.add (F.mul (F.add (F.sub hB (F.mul (F.div (F.ofNat 9) (F.ofNat 16)) δ))
                             (F.mul K2 (F.mul δ δ))) nD)
        (F.add (F.mul Kaux nAux) errRem))))
      F.le (F.sub (F.add nE nF) (F.mul c nD)) bA →
      F.le (F.sub N (F.mul c nD)) (F.add bA bB) →
      F.le (F.add (F.mul (F.sub Kaux hB) nAux) errRem)
           (F.mul (F.div (F.mul (F.ofNat 9) δ) (F.ofNat 128)) nD) →
      F.lt F.zero (F.sub (F.add N (F.mul (F.mul η η) W_exc))
                         (F.add N (F.mul (F.mul η η) L_exc)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    have ⟨h1, h2, _, h4⟩ := theorem_2d_triangle_3way_fan_beats_all_bipartite_cuts S
    exact ⟨fun d hd => ⟨(h1 d hd).1.1, (h1 d hd).2.1⟩, h2, h4⟩
  · exact ⟨fun C S => theorem_forney_trott_cut_rank_identity C S, witness_cdd102_26cell_5pn_collapse⟩
  · refine ⟨witness_parity_constraint_increases_cut_rank, ?_⟩
    intro c G v_norm C ls hdet hchain
    exact ((G.theorem_atg_segment_extrusion_and_gaussian_cut_monotone v_norm).2.1 C ls hdet hchain).2
  · intro K F M K2 Kaux η nC nD nE nF nAux bA bB errRem hM hK2 hη hnD hnF hA hB N δ c W_exc L_exc hbA hbAB haux
    exact (theorem_two_phase_matrix_bk_spectral_gap F M K2 Kaux η nC nD nE nF nAux bA bB errRem
      hM hK2 hη hnD hnF hbA hbAB haux).2.2.2.2

end S8S10.ATGMultiCutAndCodeBK
