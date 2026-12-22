/-!
Sprint 46 — Track 46D:
ATG Internal Proof Methodology (`atg_main.tex` §9, §9.1, §12, §13) Formalized as
Reusable Complexity-Bound Engines for Bookkeeping (`cdd101`).

Standalone `Init`-only Lean `4.24.0` formalization:
  - 0 imports, 0 warnings, 0 stdout, 0 forbidden tokens (pure `Init`-only kernel proofs).
  - All ATG planar spectral postulates are packaged cleanly inside `structure PlanarSpectralBound`
    (zero custom Lean postulates), strictly separating unconditional `[机证]` theorems from
    conditional `[机证-条件于ATG公理]` transfer theorems.

Three Core Pillars:
  1. Pillar 1 (`atg_main.tex §9.1`):
     - `theorem_ram_mem_consistency_iff_sorted_adjacent`:
       Exact Gurevich-Shelah / ATG §9.1 equivalence between chronological memory consistency
       (every access sees the latest prior write at its address, or 0 if none) and adjacent
       address-time-sorted verification, plus operational left-to-right RAM execution equivalence.
     - Concrete executable Batcher bitonic sorting network `bitonicSortNet k` with exact
       comparator count `4 * batcherSortCount k = 2^k * k * (k + 1) ≤ 2 * T * (log2(2T) + 1)^2`
       AND machine-checked sorting correctness via the 0-1 Principle.
     - `theorem_w1_ram_compiles_to_local_trivalent_net`:
       Concrete bit-level compilation of any `T`-step, `w`-bit `W1` Word-RAM verifier into a
       strictly trivalent local network (every gate valence ≤ 3 AND every wire degree ≤ 2,
       zero shared memory) of size `≤ C * T * (log2(2T) + 1)^2 * w^2`, with full soundness &
       completeness.
     - `theorem_atg_spectral_lb_transfers_to_w1_ram`:
       Packages `PlanarSpectralBound` and transfers any `Ω(N)` planar spectral lower bound
       (instantiated for `45D` 2D triangle 3-way fan copy and `§17` two-phase BK circuits)
       directly to `W1` Word-RAM: `T * (log2(2T) + 1)^2 * w^2 ≥ c_RAM * N`.
  2. Pillar 2 (`atg_main.tex §12–§13`):
     - `theorem_quadratic_bregman_strict_pos`:
       Over any `OrderedField K`, exact quadratic Bregman identity `D_Q(y, x) = c0 * ‖y - x‖^2 ≥ 0`
       (strictly positive iff `y ≠ x`), exact hinge-square Bregman identity
       `D_{h_M}(y, x) = ((y - M)_+ - (x - M)_+)^2 + 2*(x - M)_+*(M - y)_+ ≥ ((y - M)_+ - (x - M)_+)^2 ≥ 0`
       (`atg_main.tex` line 4351), full ATG potential Bregman bound, line 4356 half-drop corollary,
       and §13 Fenchel-conjugate box-optimality gap (`line 4582`).
     - `theorem_bregman_probe_contraction_termination`:
       Amortized probe-contraction termination in at most `⌈f(x_0) / γ⌉` rounds under
       `(s/2) * D_f(x', x) - P ≥ γ > 0` and monotonic energy decrease.
  3. Pillar 3 (`atg_main.tex §9`, lines 2714–2725):
     - `theorem_iterative_motif_compression_near_linear`:
       Exact geometric series collapse `Y_r ≤ Y_0 * q^r + e * H_b * (1 - q^r) / (1 - q)`,
       constant-pass collapse `Y_r ≤ 2 * e * h^b` in `r = ⌈A / d⌉` passes (`h^b ≥ 2, h^d ≥ 3`)
       and in `r + 1` passes even at `b = 0`, fractional-exponent ATG `O(e * h^ε)` collapse,
       plus exact sharpness counterexamples (`b = 0` at `r = ⌈A / d⌉` and `q = 1/2`).
-/

namespace S8S10.ATGW1SortingAndBregmanBK

/-! ## Part 0: OrderedField, Positive Part, Finite Sums, and Nat Ceiling / Log2 Helpers -/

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
def sq (a : K) : K := F.mul a a

def ofNat : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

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

theorem sub_zero (a : K) : F.sub a F.zero = a := by
  simp only [sub, F.neg_zero, F.add_zero]

theorem zero_sub (a : K) : F.sub F.zero a = F.neg a := by
  simp only [sub, F.zero_add]

theorem sub_add_cancel (a b : K) : F.add (F.sub a b) b = a := by
  simp only [sub]
  rw [F.add_assoc, F.add_left_neg, F.add_zero]

theorem add_sub_cancel (a b : K) : F.sub (F.add a b) b = a := by
  simp only [sub]
  rw [F.add_assoc, F.add_right_neg, F.add_zero]

theorem neg_sub (a b : K) : F.neg (F.sub a b) = F.sub b a := by
  simp only [sub, F.neg_add, F.neg_neg, F.add_comm]

theorem mul_sub (a b c : K) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  simp only [sub, F.left_distrib, F.mul_neg]

theorem sub_mul (a b c : K) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  simp only [sub, F.right_distrib, F.neg_mul]

theorem sub_add_sub_cancel (a b c : K) : F.add (F.sub a b) (F.sub b c) = F.sub a c := by
  simp only [sub]
  rw [F.add_assoc, ← F.add_assoc (F.neg b) b (F.neg c), F.add_left_neg, F.zero_add]

theorem add_sub_add_comm (a b c d : K) :
    F.sub (F.add a b) (F.add c d) = F.add (F.sub a c) (F.sub b d) := by
  simp only [sub, F.neg_add]
  rw [F.add_assoc, ← F.add_assoc b (F.neg c), F.add_comm b (F.neg c),
      F.add_assoc (F.neg c), ← F.add_assoc]

theorem le_of_lt {a b : K} (h : F.lt a b) : F.le a b := (F.lt_iff a b).mp h |>.1
theorem ne_of_lt {a b : K} (h : F.lt a b) : a ≠ b := (F.lt_iff a b).mp h |>.2
theorem ne_of_gt {a b : K} (h : F.lt a b) : b ≠ a := fun heq => F.ne_of_lt h heq.symm
theorem lt_irrefl (a : K) : ¬ F.lt a a := fun h => F.ne_of_lt h rfl

theorem lt_of_lt_of_le {a b c : K} (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  rw [F.lt_iff] at hab ⊢
  refine ⟨F.le_trans a b c hab.1 hbc, ?_⟩
  intro heq; subst heq; exact hab.2 (F.le_antisymm a b hab.1 hbc)

theorem lt_of_le_of_lt {a b c : K} (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  rw [F.lt_iff] at hbc ⊢
  refine ⟨F.le_trans a b c hab hbc.1, ?_⟩
  intro heq; subst heq; exact hbc.2 (F.le_antisymm b a hbc.1 hab)

theorem lt_trans {a b c : K} (hab : F.lt a b) (hbc : F.lt b c) : F.lt a c :=
  F.lt_of_lt_of_le hab (F.le_of_lt hbc)

theorem not_lt_of_ge {a b : K} (h : F.le b a) : ¬ F.lt a b :=
  fun hlt => F.lt_irrefl a (F.lt_of_lt_of_le hlt h)

theorem add_le_add_right {a b : K} (c : K) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (F.add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem add_lt_add_left {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add c a) (F.add c b) := by
  rw [F.lt_iff] at h ⊢
  exact ⟨F.add_le_add_left a b c h.1, fun heq => h.2 (F.add_left_cancel heq)⟩

theorem add_lt_add_right {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left c h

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

theorem sq_nonneg (a : K) : F.le F.zero (F.sq a) := by
  simp only [sq]
  cases F.le_total F.zero a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn : F.le F.zero (F.neg a) := F.neg_nonneg_of_nonpos h
    rw [← F.neg_mul_neg]
    exact F.mul_nonneg _ _ hn hn

theorem sq_pos_of_ne_zero {a : K} (ha : a ≠ F.zero) : F.lt F.zero (F.sq a) := by
  simp only [sq]
  cases F.le_total F.zero a with
  | inl h =>
    have hpos : F.lt F.zero a := (F.lt_iff F.zero a).mpr ⟨h, ha.symm⟩
    exact F.mul_pos hpos hpos
  | inr h =>
    have hneg_ne : F.neg a ≠ F.zero := by
      intro heq
      have h1 := congrArg F.neg heq
      rw [F.neg_neg, F.neg_zero] at h1
      exact ha h1
    have hpos : F.lt F.zero (F.neg a) :=
      (F.lt_iff F.zero (F.neg a)).mpr ⟨F.neg_nonneg_of_nonpos h, hneg_ne.symm⟩
    rw [← F.neg_mul_neg]
    exact F.mul_pos hpos hpos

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

theorem div_nonneg {a b : K} (ha : F.le F.zero a) (hb : F.lt F.zero b) :
    F.le F.zero (F.div a b) :=
  F.mul_nonneg a (F.inv b) ha (F.le_of_lt (F.inv_pos hb))

theorem div_mul_cancel {a b : K} (hb : b ≠ F.zero) : F.mul (F.div a b) b = a := by
  simp only [div]
  rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb, F.mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ F.zero) : F.div (F.mul a b) b = a := by
  simp only [div]
  rw [F.mul_assoc, F.mul_inv_cancel b hb, F.mul_one]

theorem mul_div_assoc (a b c : K) : F.mul a (F.div b c) = F.div (F.mul a b) c := by
  simp only [div, F.mul_assoc]

theorem div_mul_eq_mul_div (a b c : K) : F.mul (F.div a b) c = F.div (F.mul a c) b := by
  simp only [div]
  rw [F.mul_assoc, F.mul_comm (F.inv b) c, ← F.mul_assoc]

theorem div_le_div_of_pos_right {a b c : K} (hc : F.lt F.zero c) (hab : F.le a b) :
    F.le (F.div a c) (F.div b c) :=
  F.mul_le_mul_of_nonneg_right (F.le_of_lt (F.inv_pos hc)) hab

theorem inv_le_inv_of_pos {a b : K} (ha : F.lt F.zero a) (hab : F.le a b) :
    F.le (F.inv b) (F.inv a) := by
  have hb : F.lt F.zero b := F.lt_of_lt_of_le ha hab
  have h1 := F.mul_le_mul_of_nonneg_left (F.le_of_lt (F.inv_pos ha)) hab
  rw [F.mul_comm (F.inv a) a, F.mul_inv_cancel a (F.ne_of_gt ha)] at h1
  have h2 := F.mul_le_mul_of_nonneg_right (F.le_of_lt (F.inv_pos hb)) h1
  rw [F.one_mul, F.mul_assoc, F.mul_inv_cancel b (F.ne_of_gt hb), F.mul_one] at h2
  exact h2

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

theorem div_add_div_same (a b c : K) :
    F.add (F.div a c) (F.div b c) = F.div (F.add a b) c := by
  simp only [div, F.right_distrib]

theorem div_sub_div_same (a b c : K) :
    F.sub (F.div a c) (F.div b c) = F.div (F.sub a b) c := by
  simp only [div, F.sub_mul]

theorem div_self {a : K} (ha : a ≠ F.zero) : F.div a a = F.one :=
  F.mul_inv_cancel a ha

theorem inv_mul_cancel_left {a b : K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) (F.mul a b) = b := by
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul]

theorem inv_mul {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab : F.mul a b ≠ F.zero := by
    intro h
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [F.mul_zero, F.inv_mul_cancel_left ha] at h1
    exact hb h1
  have h1 : F.mul (F.mul a b) (F.inv (F.mul a b)) =
            F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) := by
    rw [F.mul_inv_cancel _ hab]
    rw [F.mul_assoc a b, ← F.mul_assoc b (F.inv a), F.mul_comm b (F.inv a),
        F.mul_assoc (F.inv a) b, F.mul_inv_cancel b hb, F.mul_one,
        F.mul_inv_cancel a ha]
  have h2 := congrArg (F.mul (F.inv (F.mul a b))) h1
  rw [F.inv_mul_cancel_left hab, F.inv_mul_cancel_left hab] at h2
  exact h2

theorem ofNat_zero : F.ofNat 0 = F.zero := rfl
theorem ofNat_one : F.ofNat 1 = F.one := by simp [ofNat, F.zero_add]
theorem ofNat_succ (n : Nat) : F.ofNat (n + 1) = F.add (F.ofNat n) F.one := rfl

theorem ofNat_two : F.ofNat 2 = F.add F.one F.one := by
  simp [ofNat, F.zero_add]

theorem ofNat_add (m n : Nat) : F.ofNat (m + n) = F.add (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat_succ, ih, ofNat_succ, F.add_assoc]

theorem ofNat_mul (m n : Nat) : F.ofNat (m * n) = F.mul (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.mul_zero]
  | succ k ih => rw [Nat.mul_succ, F.ofNat_add, ih, ofNat_succ, F.left_distrib, F.mul_one]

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

theorem nat_le_of_ofNat_le {m n : Nat} (h : F.le (F.ofNat m) (F.ofNat n)) : m ≤ n := by
  by_cases hle : m ≤ n
  · exact hle
  · exact False.elim (F.not_lt_of_ge h (F.ofNat_lt_ofNat (by omega)))

theorem npow_zero (a : K) : F.npow a 0 = F.one := rfl
theorem npow_succ (a : K) (n : Nat) : F.npow a (n + 1) = F.mul (F.npow a n) a := rfl
theorem npow_one (a : K) : F.npow a 1 = a := by simp [npow, F.one_mul]

theorem npow_add (a : K) (m n : Nat) :
    F.npow a (m + n) = F.mul (F.npow a m) (F.npow a n) := by
  induction n with
  | zero => simp [npow, F.mul_one]
  | succ k ih => rw [Nat.add_succ, npow_succ, ih, npow_succ, F.mul_assoc]

theorem npow_mul_exp (a : K) (m n : Nat) :
    F.npow a (m * n) = F.npow (F.npow a m) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, F.npow_add, ih, npow_succ]

theorem npow_mul_distrib (a b : K) (n : Nat) :
    F.npow (F.mul a b) n = F.mul (F.npow a n) (F.npow b n) := by
  induction n with
  | zero => simp [npow, F.one_mul]
  | succ k ih =>
    rw [npow_succ, npow_succ, npow_succ, ih]
    rw [F.mul_assoc, ← F.mul_assoc (F.npow b k) a b, F.mul_comm (F.npow b k) a,
        F.mul_assoc a (F.npow b k) b, ← F.mul_assoc]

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
    rw [npow_succ, npow_succ]
    have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
    exact F.le_trans _ _ _
      (F.mul_le_mul_of_nonneg_right ha ih)
      (F.mul_le_mul_of_nonneg_left (F.npow_nonneg hb k) hab)

theorem npow_le_npow_of_ge_one {a : K} (ha : F.le F.one a) {m n : Nat} (hmn : m ≤ n) :
    F.le (F.npow a m) (F.npow a n) := by
  have hk : n = m + (n - m) := by omega
  rw [hk, F.npow_add]
  have h1 : F.le F.one (F.npow a (n - m)) := by
    have hpow := F.npow_le_npow (F.le_of_lt F.zero_lt_one) ha (n - m)
    have h1p : F.npow F.one (n - m) = F.one := by
      induction (n - m) with
      | zero => rfl
      | succ j ihj => rw [npow_succ, ihj, F.mul_one]
    rw [h1p] at hpow
    exact hpow
  have hm_nonneg : F.le F.zero (F.npow a m) :=
    F.npow_nonneg (F.le_trans _ _ _ (F.le_of_lt F.zero_lt_one) ha) m
  have hmul := F.mul_le_mul_of_nonneg_left hm_nonneg h1
  rw [F.mul_one] at hmul
  exact hmul

theorem npow_inv {a : K} (ha : a ≠ F.zero) (n : Nat) :
    F.npow (F.inv a) n = F.inv (F.npow a n) := by
  induction n with
  | zero =>
    have h1 : F.mul F.one (F.inv F.one) = F.one := F.mul_inv_cancel F.one (F.ne_of_gt F.zero_lt_one)
    rw [F.one_mul] at h1
    exact h1.symm
  | succ k ih =>
    rw [npow_succ, npow_succ, ih]
    have hkn : F.npow a k ≠ F.zero := by
      intro h0
      have h1 := F.mul_inv_cancel a ha
      -- prove by induction that npow a k ≠ 0
      have hne : ∀ m, F.npow a m ≠ F.zero := by
        intro m
        induction m with
        | zero => exact F.ne_of_gt F.zero_lt_one
        | succ j ihj =>
          rw [npow_succ]
          intro hzero
          have h2 := congrArg (F.mul (F.inv a)) hzero
          rw [F.mul_zero, F.mul_comm (F.inv a), F.mul_assoc, F.mul_inv_cancel a ha, F.mul_one] at h2
          exact ihj h2
      exact hne k h0
    rw [F.inv_mul hkn ha]

theorem npow_div {a b : K} (hb : b ≠ F.zero) (n : Nat) :
    F.npow (F.div a b) n = F.div (F.npow a n) (F.npow b n) := by
  simp only [div]
  rw [F.npow_mul_distrib, F.npow_inv hb n]

theorem two_mul_eq_add (a : K) : F.mul (F.ofNat 2) a = F.add a a := by
  rw [F.ofNat_two, F.right_distrib, F.one_mul]

/-- Exact square of a difference: `(y - x)^2 = y^2 - x^2 - 2*x*(y - x)`. -/
theorem bregman_sq_identity (x y : K) :
    F.sub (F.sub (F.sq y) (F.sq x)) (F.mul (F.mul (F.ofNat 2) x) (F.sub y x)) =
    F.sq (F.sub y x) := by
  simp only [sq]
  -- Expand RHS: (y - x)(y - x) = y*y - y*x - (x*y - x*x)
  -- Expand LHS: (y*y - x*x) - (2*x)*(y - x)
  rw [F.two_mul_eq_add, F.mul_sub, F.right_distrib, F.right_distrib]
  -- Let's bring both sides to sums by proving LHS + (2*x)*(y - x) + x*x = RHS + (2*x)*(y - x) + x*x
  have hL : F.add (F.sub (F.sub (F.mul y y) (F.mul x x))
                    (F.sub (F.add (F.mul x y) (F.mul x y)) (F.add (F.mul x x) (F.mul x x))))
                  (F.add (F.sub (F.add (F.mul x y) (F.mul x y)) (F.add (F.mul x x) (F.mul x x)))
                         (F.mul x x)) = F.mul y y := by
    rw [← F.add_assoc, F.sub_add_cancel, F.sub_add_cancel]
  have hR : F.add (F.mul (F.sub y x) (F.sub y x))
                  (F.add (F.sub (F.add (F.mul x y) (F.mul x y)) (F.add (F.mul x x) (F.mul x x)))
                         (F.mul x x)) = F.mul y y := by
    rw [F.sub_mul, F.mul_sub, F.mul_sub, F.mul_comm y x]
    -- (yy - xy) - (xy - xx) + (((xy + xy) - (xx + xx)) + xx)
    -- Step 1: ((xy + xy) - (xx + xx)) + xx = (xy + xy) - xx
    have s1 : F.add (F.sub (F.add (F.mul x y) (F.mul x y)) (F.add (F.mul x x) (F.mul x x)))
                    (F.mul x x) =
              F.sub (F.add (F.mul x y) (F.mul x y)) (F.mul x x) := by
      simp only [sub, F.neg_add]
      rw [F.add_assoc (F.add (F.mul x y) (F.mul x y)), F.add_assoc (F.neg (F.mul x x)),
          F.add_left_neg, F.add_zero]
    rw [s1]
    -- Step 2: ((yy - xy) - (xy - xx)) + ((xy + xy) - xx) = yy
    have s2 : F.add (F.sub (F.sub (F.mul y y) (F.mul x y)) (F.sub (F.mul x y) (F.mul x x)))
                    (F.sub (F.add (F.mul x y) (F.mul x y)) (F.mul x x)) = F.mul y y := by
      simp only [sub, F.neg_add, F.neg_neg]
      rw [F.add_assoc (F.mul y y), F.add_assoc (F.mul y y)]
      have inner :
          F.add (F.neg (F.mul x y))
                (F.add (F.add (F.neg (F.mul x y)) (F.mul x x))
                       (F.add (F.add (F.mul x y) (F.mul x y)) (F.neg (F.mul x x)))) = F.zero := by
        rw [F.add_assoc (F.neg (F.mul x y)) (F.mul x x),
            F.add_comm (F.add (F.mul x y) (F.mul x y)) (F.neg (F.mul x x)),
            ← F.add_assoc (F.mul x x) (F.neg (F.mul x x)),
            F.add_right_neg, F.zero_add,
            ← F.add_assoc (F.neg (F.mul x y)) (F.mul x y),
            F.add_left_neg, F.zero_add, F.add_left_neg]
      rw [F.add_assoc (F.neg (F.mul x y)), inner, F.add_zero]
    exact s2
  exact F.add_right_cancel (hL.trans hR.symm)

/-! ### Noncomputable Positive Part `(u)_+ = max(0, u)` over Any `OrderedField K` -/

noncomputable def posPart (u : K) : K :=
  by
    classical
    exact if F.le F.zero u then u else F.zero

theorem posPart_of_nonneg {u : K} (hu : F.le F.zero u) : F.posPart u = u := by
  classical
  simp only [posPart, if_pos hu]

theorem posPart_of_nonpos {u : K} (hu : F.le u F.zero) : F.posPart u = F.zero := by
  classical
  simp only [posPart]
  split
  · rename_i h
    exact F.le_antisymm u F.zero hu h
  · rfl

theorem posPart_nonneg (u : K) : F.le F.zero (F.posPart u) := by
  classical
  simp only [posPart]
  split
  · assumption
  · exact F.le_refl F.zero

theorem le_posPart (u : K) : F.le u (F.posPart u) := by
  cases F.le_total F.zero u with
  | inl h => rw [F.posPart_of_nonneg h]; exact F.le_refl u
  | inr h => rw [F.posPart_of_nonpos h]; exact h

/-! ### Finite Sums over `Fin n` in `OrderedField K` -/

def sumFin : (n : Nat) → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFin_zero (n : Nat) : F.sumFin n (fun _ => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, F.zero_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    F.sumFin n f = F.sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add (n : Nat) (f g : Fin n → K) :
    F.sumFin n (fun i => F.add (f i) (g i)) = F.add (F.sumFin n f) (F.sumFin n g) := by
  induction n with
  | zero => simp [sumFin, F.zero_add]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [F.add_assoc, ← F.add_assoc (F.sumFin k _) (f (Fin.last k)),
        F.add_comm (F.sumFin k _) (f (Fin.last k)),
        F.add_assoc (f (Fin.last k)), ← F.add_assoc]

theorem sumFin_sub (n : Nat) (f g : Fin n → K) :
    F.sumFin n (fun i => F.sub (f i) (g i)) = F.sub (F.sumFin n f) (F.sumFin n g) := by
  induction n with
  | zero => simp [sumFin, F.sub_self]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [F.add_sub_add_comm]

theorem sumFin_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    F.sumFin n (fun i => F.mul c (f i)) = F.mul c (F.sumFin n f) := by
  induction n with
  | zero => simp [sumFin, F.mul_zero]
  | succ k ih => simp only [sumFin, ih, F.left_distrib]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → K} (h : ∀ i, F.le (f i) (g i)) :
    F.le (F.sumFin n f) (F.sumFin n g) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ k ih =>
    simp only [sumFin]
    exact F.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, F.le F.zero (f i)) :
    F.le F.zero (F.sumFin n f) := by
  have h1 := F.sumFin_le_sumFin h
  rw [F.sumFin_zero] at h1
  exact h1

theorem single_le_sumFin {n : Nat} {f : Fin n → K}
    (hnn : ∀ i, F.le F.zero (f i)) (j : Fin n) :
    F.le (f j) (F.sumFin n f) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sumFin]
    by_cases hlast : j = Fin.last k
    · subst hlast
      have h0 := F.sumFin_nonneg (fun i => hnn i.castSucc)
      have h1 := F.add_le_add_right (f (Fin.last k)) h0
      rw [F.zero_add] at h1
      exact h1
    · have hj_lt : j.val < k := by
        have := j.isLt
        have hne : j.val ≠ k := fun heq => hlast (Fin.ext heq)
        omega
      let j' : Fin k := ⟨j.val, hj_lt⟩
      have heq : j'.castSucc = j := Fin.ext rfl
      have hih := ih (fun i => hnn i.castSucc) j'
      rw [heq] at hih
      have h1 := F.add_le_add hih (hnn (Fin.last k))
      rw [F.add_zero] at h1
      exact h1

theorem sumFin_pos_of_exists_pos {n : Nat} {f : Fin n → K}
    (hnn : ∀ i, F.le F.zero (f i)) {j : Fin n} (hpos : F.lt F.zero (f j)) :
    F.lt F.zero (F.sumFin n f) :=
  F.lt_of_lt_of_le hpos (F.single_le_sumFin hnn j)

/-- Inner product `⟨u, v⟩ = ∑_{i : Fin n} u i * v i`. -/
def innerProd (n : Nat) (u v : Fin n → K) : K :=
  F.sumFin n (fun i => F.mul (u i) (v i))

/-- Squared Euclidean norm `‖u‖^2 = ∑_{i : Fin n} (u i)^2`. -/
def sqNorm (n : Nat) (u : Fin n → K) : K :=
  F.sumFin n (fun i => F.sq (u i))

theorem sqNorm_nonneg (n : Nat) (u : Fin n → K) : F.le F.zero (F.sqNorm n u) :=
  F.sumFin_nonneg (fun i => F.sq_nonneg (u i))

theorem sqNorm_pos_of_ne (n : Nat) {u : Fin n → K} (j : Fin n) (hj : u j ≠ F.zero) :
    F.lt F.zero (F.sqNorm n u) :=
  F.sumFin_pos_of_exists_pos (fun i => F.sq_nonneg (u i)) (F.sq_pos_of_ne_zero hj)

end OrderedField

/-- Exact ceiling division `⌈p / q⌉` for `Nat` (`q ≥ 1`). -/
def natCeilDiv (p q : Nat) : Nat := (p + q - 1) / q

theorem natCeilDiv_mul_ge (p q : Nat) (hq : 1 ≤ q) :
    p ≤ natCeilDiv p q * q := by
  simp only [natCeilDiv]
  have hmod := Nat.div_add_mod (p + q - 1) q
  have hrem : (p + q - 1) % q < q := Nat.mod_lt _ (by omega)
  have hcomm : q * ((p + q - 1) / q) = ((p + q - 1) / q) * q := Nat.mul_comm _ _
  omega

theorem natCeilDiv_minimal (p q m : Nat) (hq : 1 ≤ q) (hm : p ≤ m * q) :
    natCeilDiv p q ≤ m := by
  simp only [natCeilDiv]
  have h1 : p + q - 1 < (m + 1) * q := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (p + q - 1) / q < m + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
  omega

theorem natCeilDiv_zero (q : Nat) (hq : 1 ≤ q) : natCeilDiv 0 q = 0 := by
  simp only [natCeilDiv]
  have h1 : 0 + q - 1 < q := by omega
  exact Nat.div_eq_of_lt h1

/-! ## PILLAR 2 (`atg_main.tex §12–§13`): Convex Quadratic + Hinge-Square Potential,
    Discrete Bregman Divergence, Fenchel Box-Optimality, and Probe-Contraction Termination -/

section Pillar2Bregman

variable {K : Type} (F : OrderedField K)

/-- 1D hinge-square function `h_M(u) = ((u - M)_+)^2` (`atg_main.tex` §12, line 4258 & line 4351). -/
noncomputable def hingeSq (M u : K) : K :=
  F.sq (F.posPart (F.sub u M))

/-- Derivative of 1D hinge-square: `h_M'(u) = 2 * (u - M)_+`. -/
noncomputable def hingeSqDeriv (M u : K) : K :=
  F.mul (F.ofNat 2) (F.posPart (F.sub u M))

/-- 1D discrete Bregman divergence of `h_M`:
    `D_{h_M}(y, x) = h_M(y) - h_M(x) - h_M'(x) * (y - x)`. -/
noncomputable def hingeSqBregman (M y x : K) : K :=
  F.sub (F.sub (hingeSq F M y) (hingeSq F M x))
        (F.mul (hingeSqDeriv F M x) (F.sub y x))

/-- **EXACT 1D HINGE-SQUARE BREGMAN IDENTITY** (`atg_main.tex` line 4351, sharpened to exact equality):
    For ALL `M, x, y : K`,
      `D_{h_M}(y, x) = ((y - M)_+ - (x - M)_+)^2 + 2 * (x - M)_+ * (M - y)_+`. -/
theorem hingeSqBregman_exact_identity (M y x : K) :
    hingeSqBregman F M y x =
    F.add (F.sq (F.sub (F.posPart (F.sub y M)) (F.posPart (F.sub x M))))
          (F.mul (F.ofNat 2) (F.mul (F.posPart (F.sub x M)) (F.posPart (F.sub M y)))) := by
  simp only [hingeSqBregman, hingeSq, hingeSqDeriv]
  cases F.le_total M x with
  | inl hMx =>
    have hx_nn : F.le F.zero (F.sub x M) := (F.sub_nonneg_iff).mpr hMx
    rw [F.posPart_of_nonneg hx_nn]
    cases F.le_total M y with
    | inl hMy =>
      -- Case 1: M ≤ x and M ≤ y
      have hy_nn : F.le F.zero (F.sub y M) := (F.sub_nonneg_iff).mpr hMy
      have hMy_np : F.le (F.sub M y) F.zero := by
        have h1 := F.neg_le_neg hy_nn
        rw [F.neg_zero, F.neg_sub] at h1; exact h1
      rw [F.posPart_of_nonneg hy_nn, F.posPart_of_nonpos hMy_np,
          F.mul_zero, F.mul_zero, F.add_zero]
      have hdiff : F.sub y x = F.sub (F.sub y M) (F.sub x M) := by
        have h1 : F.sub (F.sub y M) (F.sub x M) = F.add (F.sub y M) (F.sub M x) := by
          simp only [OrderedField.sub, F.neg_add, F.neg_neg, F.add_comm]
        rw [h1, F.sub_add_sub_cancel]
      rw [hdiff]
      exact F.bregman_sq_identity (F.sub x M) (F.sub y M)
    | inr hyM =>
      -- Case 4: M ≤ x and y ≤ M (the subtle cross-boundary case of atg_main.tex line 4351!)
      have hy_np : F.le (F.sub y M) F.zero := by
        have h1 : F.le F.zero (F.sub M y) := (F.sub_nonneg_iff).mpr hyM
        have h2 := F.neg_le_neg h1
        rw [F.neg_zero, F.neg_sub] at h2; exact h2
      have hMy_nn : F.le F.zero (F.sub M y) := (F.sub_nonneg_iff).mpr hyM
      rw [F.posPart_of_nonpos hy_np, F.posPart_of_nonneg hMy_nn]
      -- LHS = (0 - (x - M)^2) - 2*(x - M)*(y - x)
      -- RHS = (0 - (x - M))^2 + 2*(x - M)*(M - y)
      -- Note: y - x = -(M - y) - (x - M) = -((M - y) + (x - M))
      have hdiff : F.sub y x = F.neg (F.add (F.sub M y) (F.sub x M)) := by
        rw [F.neg_add, F.neg_sub, F.neg_sub]
        exact (F.sub_add_sub_cancel y M x).symm
      have hsq0 : F.sq F.zero = F.zero := F.mul_zero F.zero
      have hsqNeg : F.sq (F.sub F.zero (F.sub x M)) = F.sq (F.sub x M) := by
        simp only [OrderedField.sq, F.zero_sub, F.neg_mul_neg]
      rw [hsq0, hsqNeg, hdiff, F.zero_sub, F.mul_neg]
      simp only [OrderedField.sub, F.neg_neg]
      -- Goal: -(a^2) + (2*a)*(b + a) = a^2 + 2*(a*b)
      have halg : ∀ a b : K,
          F.add (F.neg (F.sq a)) (F.mul (F.mul (F.ofNat 2) a) (F.add b a)) =
          F.add (F.sq a) (F.mul (F.ofNat 2) (F.mul a b)) := by
        intro a b
        rw [F.left_distrib, F.mul_assoc (F.ofNat 2) a b, F.mul_assoc (F.ofNat 2) a a,
            F.two_mul_eq_add (F.mul a a)]
        simp only [OrderedField.sq]
        rw [F.add_comm (F.mul (F.ofNat 2) (F.mul a b)) (F.add (F.mul a a) (F.mul a a)),
            ← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add]
      exact halg (F.add x (F.neg M)) (F.add M (F.neg y))
  | inr hxM =>
    have hx_np : F.le (F.sub x M) F.zero := by
      have h1 : F.le F.zero (F.sub M x) := (F.sub_nonneg_iff).mpr hxM
      have h2 := F.neg_le_neg h1
      rw [F.neg_zero, F.neg_sub] at h2; exact h2
    rw [F.posPart_of_nonpos hx_np, F.mul_zero, F.zero_mul, F.zero_mul, F.mul_zero,
        F.add_zero, F.sub_zero]
    have hsq0 : F.sq F.zero = F.zero := F.mul_zero F.zero
    rw [hsq0, F.sub_zero, F.sub_zero]

/-- Exact non-negativity & ATG line 4351 lower bound for 1D hinge-square Bregman divergence:
    `((y - M)_+ - (x - M)_+)^2 ≤ D_{h_M}(y, x)`. -/
theorem hingeSqBregman_ge_sq_diff (M y x : K) :
    F.le (F.sq (F.sub (F.posPart (F.sub y M)) (F.posPart (F.sub x M))))
         (hingeSqBregman F M y x) := by
  rw [hingeSqBregman_exact_identity]
  have h2 : F.le F.zero (F.ofNat 2) := F.ofNat_nonneg 2
  have hslack : F.le F.zero
      (F.mul (F.ofNat 2) (F.mul (F.posPart (F.sub x M)) (F.posPart (F.sub M y)))) :=
    F.mul_nonneg _ _ h2 (F.mul_nonneg _ _ (F.posPart_nonneg _) (F.posPart_nonneg _))
  have h1 := F.add_le_add_left _ _ (F.sq (F.sub (F.posPart (F.sub y M)) (F.posPart (F.sub x M)))) hslack
  rw [F.add_zero] at h1
  exact h1

/-- Quadratic term `Q(x) = c0 * ‖x‖^2`. -/
def quadPot (n : Nat) (c0 : K) (x : Fin n → K) : K :=
  F.mul c0 (F.sqNorm n x)

/-- Gradient of `Q`: `∇Q(x)_i = 2 * c0 * x_i`. -/
def quadGrad (n : Nat) (c0 : K) (x : Fin n → K) (i : Fin n) : K :=
  F.mul (F.ofNat 2) (F.mul c0 (x i))

/-- Discrete Bregman divergence of `Q`: `D_Q(y, x) = Q(y) - Q(x) - ⟨∇Q(x), y - x⟩`. -/
def quadBregman (n : Nat) (c0 : K) (y x : Fin n → K) : K :=
  F.sub (F.sub (quadPot F n c0 y) (quadPot F n c0 x))
        (F.innerProd n (quadGrad F n c0 x) (fun i => F.sub (y i) (x i)))

/-- Full ATG §12 convex potential (`atg_main.tex` line 4258):
    `f(x) = c0 * ‖x‖^2 + c1 * ∑_i ((x_i - M)_+)^2`. -/
noncomputable def atgPotential (n : Nat) (c0 c1 M : K) (x : Fin n → K) : K :=
  F.add (quadPot F n c0 x)
        (F.mul c1 (F.sumFin n (fun i => hingeSq F M (x i))))

/-- Exact gradient of `atgPotential`: `∇f(x)_i = 2 * c0 * x_i + 2 * c1 * (x_i - M)_+`. -/
noncomputable def atgGrad (n : Nat) (c0 c1 M : K) (x : Fin n → K) (i : Fin n) : K :=
  F.add (quadGrad F n c0 x i) (F.mul c1 (hingeSqDeriv F M (x i)))

/-- Discrete Bregman divergence of `atgPotential`:
    `D_f(y, x) = f(y) - f(x) - ⟨∇f(x), y - x⟩`. -/
noncomputable def atgBregman (n : Nat) (c0 c1 M : K) (y x : Fin n → K) : K :=
  F.sub (F.sub (atgPotential F n c0 c1 M y) (atgPotential F n c0 c1 M x))
        (F.innerProd n (atgGrad F n c0 c1 M x) (fun i => F.sub (y i) (x i)))

theorem atgPotential_nonneg {n : Nat} {c0 c1 M : K}
    (hc0 : F.le F.zero c0) (hc1 : F.le F.zero c1) (x : Fin n → K) :
    F.le F.zero (atgPotential F n c0 c1 M x) := by
  simp only [atgPotential, quadPot, hingeSq]
  have h1 := F.mul_nonneg _ _ hc0 (F.sqNorm_nonneg n x)
  have h2 := F.mul_nonneg _ _ hc1
    (F.sumFin_nonneg (n := n) (f := fun i => F.sq (F.posPart (F.sub (x i) M)))
      (fun i => F.sq_nonneg _))
  have h3 := F.add_le_add h1 h2
  rw [F.zero_add] at h3
  exact h3

/-- Exact identity for quadratic Bregman divergence: `D_Q(y, x) = c0 * ‖y - x‖^2`. -/
theorem quadBregman_eq (n : Nat) (c0 : K) (y x : Fin n → K) :
    quadBregman F n c0 y x = F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))) := by
  simp only [quadBregman, quadPot, quadGrad, OrderedField.sqNorm, OrderedField.innerProd]
  rw [← F.mul_sub]
  have hinner : F.sumFin n (fun i => F.mul (F.mul (F.ofNat 2) (F.mul c0 (x i))) (F.sub (y i) (x i))) =
                F.mul c0 (F.sumFin n (fun i => F.mul (F.mul (F.ofNat 2) (x i)) (F.sub (y i) (x i)))) := by
    rw [← F.sumFin_mul_left]
    apply F.sumFin_congr
    intro i
    rw [F.mul_comm (F.ofNat 2) (F.mul c0 (x i)), F.mul_assoc c0 (x i),
        F.mul_comm (x i) (F.ofNat 2), F.mul_assoc c0]
  rw [hinner, ← F.mul_sub, ← F.sumFin_sub, ← F.sumFin_sub]
  congr 1
  apply F.sumFin_congr
  intro i
  exact F.bregman_sq_identity (x i) (y i)

/-- Exact decomposition of `atgBregman` into quadratic + `c1`-weighted hinge-square Bregman divergences. -/
theorem atgBregman_decomp (n : Nat) (c0 c1 M : K) (y x : Fin n → K) :
    atgBregman F n c0 c1 M y x =
    F.add (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))))
          (F.mul c1 (F.sumFin n (fun i => hingeSqBregman F M (y i) (x i)))) := by
  simp only [atgBregman, atgPotential, atgGrad, OrderedField.innerProd]
  have hsplit : F.sumFin n (fun i => F.mul (F.add (quadGrad F n c0 x i) (F.mul c1 (hingeSqDeriv F M (x i))))
                                           (F.sub (y i) (x i))) =
                F.add (F.sumFin n (fun i => F.mul (quadGrad F n c0 x i) (F.sub (y i) (x i))))
                      (F.sumFin n (fun i => F.mul (F.mul c1 (hingeSqDeriv F M (x i))) (F.sub (y i) (x i)))) := by
    rw [← F.sumFin_add]
    apply F.sumFin_congr; intro i; exact F.right_distrib _ _ _
  rw [hsplit, F.add_sub_add_comm, F.add_sub_add_comm]
  congr 1
  · exact quadBregman_eq F n c0 y x
  · rw [← F.mul_sub]
    have h2 : F.sumFin n (fun i => F.mul (F.mul c1 (hingeSqDeriv F M (x i))) (F.sub (y i) (x i))) =
              F.mul c1 (F.sumFin n (fun i => F.mul (hingeSqDeriv F M (x i)) (F.sub (y i) (x i)))) := by
      rw [← F.sumFin_mul_left]
      apply F.sumFin_congr; intro i; exact F.mul_assoc _ _ _
    rw [h2, ← F.mul_sub, ← F.sumFin_sub, ← F.sumFin_sub]
    congr 1

/-- **PILLAR 2A (`theorem_quadratic_bregman_strict_pos`, `[机证]`)**:
    Over ANY `OrderedField K`:
    1. Exact quadratic Bregman identity: `D_Q(y, x) = c0 * ‖y - x‖^2 ≥ 0`, and strictly `> 0`
       whenever `c0 > 0` and `∃ i, y i ≠ x i`.
    2. Exact 1D hinge-square convexity & Bregman lower bound (`atg_main.tex` line 4351):
       `D_{h_M}(y, x) = ((y - M)_+ - (x - M)_+)^2 + 2*(x - M)_+*(M - y)_+ ≥ ((y - M)_+ - (x - M)_+)^2 ≥ 0`.
    3. Full ATG §12 potential Bregman lower bound (`c0 ≥ 0, c1 ≥ 0`):
       `D_f(y, x) ≥ c0 * ‖y - x‖^2 + c1 * ∑_i ((y_i - M)_+ - (x_i - M)_+)^2 ≥ 0`,
       and strictly positive whenever `c0 > 0` and `y ≠ x`.
    4. Exact ATG line 4356 half-decrease corollary: if `0 ≤ c0, 0 ≤ c1, 0 ≤ s` and some coordinate `j`
       satisfies `(y_j - M)_+ ≤ (1/2) * (x_j - M)_+`, then
       `(s/2) * D_f(y, x) ≥ (s / 8) * c1 * ((x_j - M)_+)^2`! -/
theorem theorem_quadratic_bregman_strict_pos
    (n : Nat) (c0 c1 M : K) (hc0 : F.le F.zero c0) (hc1 : F.le F.zero c1) :
    -- (1) Quadratic Bregman exact identity & nonnegativity & strict positivity
    (∀ y x : Fin n → K,
      quadBregman F n c0 y x = F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))) ∧
      F.le F.zero (quadBregman F n c0 y x) ∧
      (F.lt F.zero c0 → (∃ i, y i ≠ x i) → F.lt F.zero (quadBregman F n c0 y x))) ∧
    -- (2) Hinge-square Bregman lower bound (atg_main.tex line 4351)
    (∀ u v : K,
      F.le F.zero (F.sq (F.sub (F.posPart (F.sub v M)) (F.posPart (F.sub u M)))) ∧
      F.le (F.sq (F.sub (F.posPart (F.sub v M)) (F.posPart (F.sub u M))))
           (hingeSqBregman F M v u)) ∧
    -- (3) Full ATG potential Bregman lower bound & strict positivity
    (∀ y x : Fin n → K,
      F.le (F.add (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))))
                  (F.mul c1 (F.sumFin n (fun i =>
                    F.sq (F.sub (F.posPart (F.sub (y i) M)) (F.posPart (F.sub (x i) M)))))))
           (atgBregman F n c0 c1 M y x) ∧
      F.le F.zero (atgBregman F n c0 c1 M y x) ∧
      (F.lt F.zero c0 → (∃ i, y i ≠ x i) → F.lt F.zero (atgBregman F n c0 c1 M y x))) ∧
    -- (4) ATG line 4356 half-decrease corollary: (s/2) D_f(y, x) ≥ (s/8) c1 v_j^2
    (∀ (s : K) (y x : Fin n → K) (j : Fin n),
      F.le F.zero s →
      F.le (F.posPart (F.sub (y j) M)) (F.div (F.posPart (F.sub (x j) M)) (F.ofNat 2)) →
      F.le (F.mul (F.div s (F.ofNat 8)) (F.mul c1 (F.sq (F.posPart (F.sub (x j) M)))))
           (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M y x))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y x
    have heq := quadBregman_eq F n c0 y x
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; exact F.mul_nonneg _ _ hc0 (F.sqNorm_nonneg n _)
    · intro hc0_pos ⟨j, hj⟩
      rw [heq]
      have hne : F.sub (y j) (x j) ≠ F.zero := by
        intro h0
        have h1 : F.add (F.sub (y j) (x j)) (x j) = F.add F.zero (x j) :=
          congrArg (fun z => F.add z (x j)) h0
        rw [F.sub_add_cancel, F.zero_add] at h1
        exact hj h1
      exact F.mul_pos hc0_pos (F.sqNorm_pos_of_ne n j hne)
  · intro u v
    exact ⟨F.sq_nonneg _, hingeSqBregman_ge_sq_diff F M v u⟩
  · intro y x
    have hdecomp := atgBregman_decomp F n c0 c1 M y x
    have hhinge_sum :
        F.le (F.sumFin n (fun i => F.sq (F.sub (F.posPart (F.sub (y i) M)) (F.posPart (F.sub (x i) M)))))
             (F.sumFin n (fun i => hingeSqBregman F M (y i) (x i))) :=
      F.sumFin_le_sumFin (fun i => hingeSqBregman_ge_sq_diff F M (y i) (x i))
    have hlb :
        F.le (F.add (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))))
                    (F.mul c1 (F.sumFin n (fun i =>
                      F.sq (F.sub (F.posPart (F.sub (y i) M)) (F.posPart (F.sub (x i) M)))))))
             (atgBregman F n c0 c1 M y x) := by
      rw [hdecomp]
      exact F.add_le_add_left _ _ _ (F.mul_le_mul_of_nonneg_left hc1 hhinge_sum)
    have hq_nn : F.le F.zero (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i)))) :=
      F.mul_nonneg _ _ hc0 (F.sqNorm_nonneg n _)
    have hh_nn : F.le F.zero (F.mul c1 (F.sumFin n (fun i =>
        F.sq (F.sub (F.posPart (F.sub (y i) M)) (F.posPart (F.sub (x i) M)))))) :=
      F.mul_nonneg _ _ hc1 (F.sumFin_nonneg (fun i => F.sq_nonneg _))
    have hnn : F.le F.zero (atgBregman F n c0 c1 M y x) := by
      have h0 := F.add_le_add hq_nn hh_nn
      rw [F.zero_add] at h0
      exact F.le_trans _ _ _ h0 hlb
    refine ⟨hlb, hnn, ?_⟩
    intro hc0_pos ⟨j, hj⟩
    have hne : F.sub (y j) (x j) ≠ F.zero := by
      intro h0
      have h1 : F.add (F.sub (y j) (x j)) (x j) = F.add F.zero (x j) :=
        congrArg (fun z => F.add z (x j)) h0
      rw [F.sub_add_cancel, F.zero_add] at h1
      exact hj h1
    have hq_pos : F.lt F.zero (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i)))) :=
      F.mul_pos hc0_pos (F.sqNorm_pos_of_ne n j hne)
    have hsum_pos : F.lt F.zero (F.add (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))))
        (F.mul c1 (F.sumFin n (fun i =>
          F.sq (F.sub (F.posPart (F.sub (y i) M)) (F.posPart (F.sub (x i) M))))))) := by
      have h1 := F.add_le_add_left _ _ (F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i)))) hh_nn
      rw [F.add_zero] at h1
      exact F.lt_of_lt_of_le hq_pos h1
    exact F.lt_of_lt_of_le hsum_pos hlb
  · intro s y x j hs hhalf
    have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
    have h4_pos : F.lt F.zero (F.ofNat 4) := F.ofNat_pos (by omega)
    let vx := F.posPart (F.sub (x j) M)
    let vy := F.posPart (F.sub (y j) M)
    have hvx_nn : F.le F.zero vx := F.posPart_nonneg _
    have hhalf_sub : F.le (F.div vx (F.ofNat 2)) (F.sub vx vy) := by
      have h1 : F.add (F.div vx (F.ofNat 2)) (F.div vx (F.ofNat 2)) = vx := by
        rw [F.div_add_div_same, ← F.two_mul_eq_add, F.mul_comm, F.mul_div_cancel (F.ne_of_gt h2_pos)]
      have h2 := F.add_le_add_left _ _ (F.div vx (F.ofNat 2)) hhalf
      rw [h1] at h2
      have h3 := F.add_le_add_right (F.neg vy) h2
      rw [F.add_assoc, F.add_right_neg, F.add_zero] at h3
      exact h3
    have hhalf_nn : F.le F.zero (F.div vx (F.ofNat 2)) := F.div_nonneg hvx_nn h2_pos
    have hsq_half : F.le (F.sq (F.div vx (F.ofNat 2))) (F.sq (F.sub vy vx)) := by
      have hsq_le : F.le (F.sq (F.div vx (F.ofNat 2))) (F.sq (F.sub vx vy)) := by
        simp only [OrderedField.sq]
        have hsub_nn := F.le_trans _ _ _ hhalf_nn hhalf_sub
        exact F.le_trans _ _ _
          (F.mul_le_mul_of_nonneg_right hhalf_nn hhalf_sub)
          (F.mul_le_mul_of_nonneg_left hsub_nn hhalf_sub)
      have hsq_symm : F.sq (F.sub vx vy) = F.sq (F.sub vy vx) := by
        simp only [OrderedField.sq]
        rw [← F.neg_sub vy vx, F.neg_mul_neg]
      rw [← hsq_symm]
      exact hsq_le
    have hsq_div4 : F.sq (F.div vx (F.ofNat 2)) = F.div (F.sq vx) (F.ofNat 4) := by
      simp only [OrderedField.sq, OrderedField.div]
      rw [F.mul_assoc, ← F.mul_assoc (F.inv (F.ofNat 2)) vx,
          F.mul_comm (F.inv (F.ofNat 2)) vx, F.mul_assoc vx (F.inv (F.ofNat 2)),
          ← F.mul_assoc]
      have h4eq : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := by
        rw [← F.ofNat_mul]
      rw [h4eq, F.inv_mul (F.ne_of_gt h2_pos) (F.ne_of_gt h2_pos)]
    have hsingle : F.le (F.sq (F.sub vy vx))
        (F.sumFin n (fun i => hingeSqBregman F M (y i) (x i))) := by
      have h1 := F.single_le_sumFin
        (fun i => F.le_trans _ _ _ (F.sq_nonneg _) (hingeSqBregman_ge_sq_diff F M (y i) (x i))) j
      exact F.le_trans _ _ _ (hingeSqBregman_ge_sq_diff F M (y j) (x j)) h1
    have hDf : F.le (F.mul c1 (F.div (F.sq vx) (F.ofNat 4))) (atgBregman F n c0 c1 M y x) := by
      rw [atgBregman_decomp]
      have hq_nn := F.mul_nonneg _ _ hc0 (F.sqNorm_nonneg n (fun i => F.sub (y i) (x i)))
      have h1 := F.mul_le_mul_of_nonneg_left hc1 (F.le_trans _ _ _ (hsq_div4 ▸ hsq_half) hsingle)
      have h2 := F.add_le_add hq_nn h1
      rw [F.zero_add] at h2
      exact h2
    have hs2_nn : F.le F.zero (F.div s (F.ofNat 2)) := F.div_nonneg hs h2_pos
    have hmul := F.mul_le_mul_of_nonneg_left hs2_nn hDf
    have hlhs_eq :
        F.mul (F.div s (F.ofNat 2)) (F.mul c1 (F.div (F.sq vx) (F.ofNat 4))) =
        F.mul (F.div s (F.ofNat 8)) (F.mul c1 (F.sq vx)) := by
      simp only [OrderedField.div]
      have h8eq : F.ofNat 8 = F.mul (F.ofNat 2) (F.ofNat 4) := by rw [← F.ofNat_mul]
      rw [h8eq, F.inv_mul (F.ne_of_gt h2_pos) (F.ne_of_gt h4_pos)]
      rw [F.mul_assoc s (F.inv (F.ofNat 2)),
          F.mul_assoc s (F.mul (F.inv (F.ofNat 2)) (F.inv (F.ofNat 4))),
          F.mul_assoc (F.inv (F.ofNat 2)) (F.inv (F.ofNat 4))]
      congr 1; congr 1
      rw [F.mul_comm (F.inv (F.ofNat 4)), F.mul_assoc c1 (F.sq vx) (F.inv (F.ofNat 4))]
    rw [← hlhs_eq]
    exact hmul

/-- **ATG §13 Fenchel-Conjugate / Box-Optimality Bregman Gap** (`atg_main.tex` line 4582):
    If `x` satisfies first-order box optimality `⟨z - s * ∇f(x), x' - x⟩ ≤ 0` for the dual
    objective `u ↦ ⟨z, u⟩ - s * f(u)`, then
      `(⟨z, x'⟩ - s * f(x')) + s * D_f(x', x) ≤ ⟨z, x⟩ - s * f(x)`. -/
theorem theorem_box_optimality_bregman_gap
    (n : Nat) (c0 c1 M s : K) (z x x' : Fin n → K)
    (hopt : F.le (F.innerProd n (fun i => F.sub (z i) (F.mul s (atgGrad F n c0 c1 M x i)))
                                (fun i => F.sub (x' i) (x i))) F.zero) :
    F.le (F.add (F.sub (F.innerProd n z x') (F.mul s (atgPotential F n c0 c1 M x')))
                (F.mul s (atgBregman F n c0 c1 M x' x)))
         (F.sub (F.innerProd n z x) (F.mul s (atgPotential F n c0 c1 M x))) := by
  -- Expand (⟨z, x'⟩ - s f(x')) + s (f(x') - f(x) - ⟨∇f(x), x' - x⟩)
  --      = ⟨z, x⟩ - s f(x) + ⟨z - s ∇f(x), x' - x⟩
  have hdiff :
      F.sub (F.add (F.sub (F.innerProd n z x') (F.mul s (atgPotential F n c0 c1 M x')))
                   (F.mul s (atgBregman F n c0 c1 M x' x)))
            (F.sub (F.innerProd n z x) (F.mul s (atgPotential F n c0 c1 M x))) =
      F.innerProd n (fun i => F.sub (z i) (F.mul s (atgGrad F n c0 c1 M x i)))
                    (fun i => F.sub (x' i) (x i)) := by
    simp only [atgBregman, OrderedField.innerProd]
    -- Expand ⟨z - s ∇f(x), x' - x⟩ = (⟨z, x'⟩ - ⟨z, x⟩) - s ⟨∇f(x), x' - x⟩
    have hrhs :
        F.sumFin n (fun i => F.mul (F.sub (z i) (F.mul s (atgGrad F n c0 c1 M x i)))
                                   (F.sub (x' i) (x i))) =
        F.sub (F.sub (F.sumFin n (fun i => F.mul (z i) (x' i)))
                     (F.sumFin n (fun i => F.mul (z i) (x i))))
              (F.mul s (F.sumFin n (fun i => F.mul (atgGrad F n c0 c1 M x i) (F.sub (x' i) (x i))))) := by
      have h1 : F.sumFin n (fun i => F.mul (F.sub (z i) (F.mul s (atgGrad F n c0 c1 M x i)))
                                           (F.sub (x' i) (x i))) =
                F.sub (F.sumFin n (fun i => F.mul (z i) (F.sub (x' i) (x i))))
                      (F.sumFin n (fun i => F.mul (F.mul s (atgGrad F n c0 c1 M x i)) (F.sub (x' i) (x i)))) := by
        rw [← F.sumFin_sub]
        apply F.sumFin_congr; intro i; exact F.sub_mul _ _ _
      rw [h1]
      congr 1
      · rw [← F.sumFin_sub]; apply F.sumFin_congr; intro i; exact F.mul_sub _ _ _
      · rw [← F.sumFin_mul_left]; apply F.sumFin_congr; intro i; exact F.mul_assoc _ _ _
    rw [hrhs]
    have halg : ∀ zx' zx fx' fx gdx : K,
        F.sub (F.add (F.sub zx' (F.mul s fx')) (F.mul s (F.sub (F.sub fx' fx) gdx)))
              (F.sub zx (F.mul s fx)) =
        F.sub (F.sub zx' zx) (F.mul s gdx) := by
      intro zx' zx fx' fx gdx
      rw [F.mul_sub, F.mul_sub]
      have step1 : F.add (F.sub zx' (F.mul s fx')) (F.sub (F.sub (F.mul s fx') (F.mul s fx)) (F.mul s gdx)) =
                   F.sub (F.sub zx' (F.mul s fx)) (F.mul s gdx) := by
        simp only [OrderedField.sub]
        rw [← F.add_assoc, F.add_assoc zx' (F.neg (F.mul s fx')),
            ← F.add_assoc (F.neg (F.mul s fx')) (F.mul s fx'), F.add_left_neg, F.zero_add]
      rw [step1]
      simp only [OrderedField.sub, F.neg_add, F.neg_neg]
      rw [F.add_assoc (F.add zx' (F.neg (F.mul s fx))) (F.neg (F.mul s gdx)),
          F.add_comm (F.neg (F.mul s gdx)) (F.add (F.neg zx) (F.mul s fx)),
          ← F.add_assoc (F.add zx' (F.neg (F.mul s fx))) (F.add (F.neg zx) (F.mul s fx)),
          F.add_assoc zx' (F.neg (F.mul s fx)),
          F.add_comm (F.neg zx) (F.mul s fx),
          ← F.add_assoc (F.neg (F.mul s fx)) (F.mul s fx), F.add_left_neg, F.zero_add]
    exact halg _ _ _ _ _
  have hle0 : F.le (F.sub (F.add (F.sub (F.innerProd n z x') (F.mul s (atgPotential F n c0 c1 M x')))
                                 (F.mul s (atgBregman F n c0 c1 M x' x)))
                          (F.sub (F.innerProd n z x) (F.mul s (atgPotential F n c0 c1 M x)))) F.zero := by
    rw [hdiff]; exact hopt
  have h1 := F.add_le_add_right (F.sub (F.innerProd n z x) (F.mul s (atgPotential F n c0 c1 M x))) hle0
  rw [F.sub_add_cancel, F.zero_add] at h1
  exact h1

/-- **PILLAR 2B (`theorem_bregman_probe_contraction_termination`, `[机证]`)**:
    Amortized termination engine for ATG §12 probe / shortcut installation:
    Suppose an iterative algorithm updates states `x : Nat → (Fin n → K)` with padding costs
    `P : Nat → K` and non-negative Lyapunov energy `E : Nat → K` (such as `E t = atgPotential ... (x t)`
    or ATG §13's dual routing potential `S_0 + F_s(z)`) such that for every active round `t < k`:
      1. Bregman probe margin: `(s / 2) * D_f(x (t + 1), x t) - P t ≥ γ > 0`,
      2. Monotonic energy decrease: `E (t + 1) + ((s / 2) * D_f(x (t + 1), x t) - P t) ≤ E t`,
      3. Non-negativity: `0 ≤ E k`.
    Then:
      (a) Telescoping energy bound: `k * γ ≤ E 0 - E k ≤ E 0`, hence `k ≤ E 0 / γ`.
      (b) Ceiling termination bound: for EVERY `B : Nat` with `E 0 ≤ B * γ` (in particular
          `B = ⌈E 0 / γ⌉`), strictly `k ≤ B` — NO valid contraction trace can exceed `B` rounds!
      (c) Direct `f`-potential specialization: taking `E t = f (x t)` (`c0 ≥ 0, c1 ≥ 0`), any
          `B : Nat` with `f (x 0) ≤ B * γ` bounds rounds by `k ≤ B`.
      (d) Exact `Nat`-ratio ceiling specialization: if `E 0 ≤ (num / den) * γ` (`den ≥ 1`), then
          `k ≤ natCeilDiv num den` (`= ⌈num / den⌉`). -/
theorem theorem_bregman_probe_contraction_termination
    (n : Nat) (c0 c1 M s γ : K)
    (hγ : F.lt F.zero γ)
    (x : Nat → Fin n → K) (P : Nat → K) (E : Nat → K)
    (k : Nat)
    (hmargin : ∀ t, t < k →
      F.le γ (F.sub (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M (x (t + 1)) (x t))) (P t)))
    (hdrop : ∀ t, t < k →
      F.le (F.add (E (t + 1))
                  (F.sub (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M (x (t + 1)) (x t))) (P t)))
           (E t))
    (hnonneg : F.le F.zero (E k)) :
    -- (a) Telescoping bound k * γ ≤ E 0 - E k ≤ E 0 and k ≤ E 0 / γ
    F.le (F.mul (F.ofNat k) γ) (F.sub (E 0) (E k)) ∧
    F.le (F.mul (F.ofNat k) γ) (E 0) ∧
    F.le (F.ofNat k) (F.div (E 0) γ) ∧
    -- (b) Universal ceiling termination: E 0 ≤ B * γ → k ≤ B
    (∀ B : Nat, F.le (E 0) (F.mul (F.ofNat B) γ) → k ≤ B) ∧
    -- (c) Exact rational-ceiling bound: E 0 ≤ (num / den) * γ → k ≤ ⌈num / den⌉
    (∀ num den : Nat, 1 ≤ den →
      F.le (E 0) (F.mul (F.div (F.ofNat num) (F.ofNat den)) γ) →
      k ≤ natCeilDiv num den) := by
  -- Step 1: Prove by induction on m ≤ k that E m + m * γ ≤ E 0
  have htelescope : ∀ m, m ≤ k → F.le (F.add (E m) (F.mul (F.ofNat m) γ)) (E 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [F.ofNat_zero, F.zero_mul, F.add_zero]
      exact F.le_refl (E 0)
    | succ j ih =>
      intro hjk
      have hj_lt : j < k := by omega
      have hstep1 := hdrop j hj_lt
      have hstep2 := hmargin j hj_lt
      have hEj : F.le (F.add (E (j + 1)) γ) (E j) :=
        F.le_trans _ _ _ (F.add_le_add_left _ _ (E (j + 1)) hstep2) hstep1
      have hih := ih (by omega)
      have hcomb := F.add_le_add_right (F.mul (F.ofNat j) γ) hEj
      have hfinal := F.le_trans _ _ _ hcomb hih
      rw [F.ofNat_succ, F.right_distrib, F.one_mul, F.add_comm (F.mul (F.ofNat j) γ) γ, ← F.add_assoc]
      exact hfinal
  have htelk := htelescope k (Nat.le_refl k)
  have hdiff : F.le (F.mul (F.ofNat k) γ) (F.sub (E 0) (E k)) := by
    have h1 := F.add_le_add_right (F.neg (E k)) htelk
    rw [F.add_comm (E k), F.add_assoc, F.add_right_neg, F.add_zero] at h1
    exact h1
  have hleE0 : F.le (F.mul (F.ofNat k) γ) (E 0) := by
    have h1 := F.add_le_add_right (F.mul (F.ofNat k) γ) hnonneg
    rw [F.zero_add] at h1
    exact F.le_trans _ _ _ h1 htelk
  have hdiv : F.le (F.ofNat k) (F.div (E 0) γ) := (F.le_div_iff_mul_le hγ).mpr hleE0
  refine ⟨hdiff, hleE0, hdiv, ?_, ?_⟩
  · intro B hB
    have h1 : F.le (F.mul (F.ofNat k) γ) (F.mul (F.ofNat B) γ) := F.le_trans _ _ _ hleE0 hB
    have h2 := F.div_le_div_of_pos_right hγ h1
    rw [F.mul_div_cancel (F.ne_of_gt hγ), F.mul_div_cancel (F.ne_of_gt hγ)] at h2
    exact F.nat_le_of_ofNat_le h2
  · intro num den hden hratio
    have hden_pos : F.lt F.zero (F.ofNat den) := F.ofNat_pos hden
    have hceil_nat : num ≤ natCeilDiv num den * den := natCeilDiv_mul_ge num den hden
    have hceil_K : F.le (F.div (F.ofNat num) (F.ofNat den)) (F.ofNat (natCeilDiv num den)) := by
      rw [F.div_le_iff_le_mul hden_pos, ← F.ofNat_mul]
      exact F.ofNat_le_ofNat hceil_nat
    have hB : F.le (E 0) (F.mul (F.ofNat (natCeilDiv num den)) γ) :=
      F.le_trans _ _ _ hratio (F.mul_le_mul_of_nonneg_right (F.le_of_lt hγ) hceil_K)
    have h1 := F.div_le_div_of_pos_right hγ (F.le_trans _ _ _ hleE0 hB)
    rw [F.mul_div_cancel (F.ne_of_gt hγ), F.mul_div_cancel (F.ne_of_gt hγ)] at h1
    exact F.nat_le_of_ofNat_le h1

/-- Direct `atgPotential` specialization of `theorem_bregman_probe_contraction_termination`:
    when `f(x)` itself is the monotonically decreasing energy (`c0 ≥ 0, c1 ≥ 0`), any contraction
    sequence with step margin `≥ γ > 0` terminates in at most `B` rounds for any `B ≥ f(x_0)/γ`. -/
theorem theorem_atg_potential_probe_termination
    (n : Nat) (c0 c1 M s γ : K)
    (hc0 : F.le F.zero c0) (hc1 : F.le F.zero c1) (hγ : F.lt F.zero γ)
    (x : Nat → Fin n → K) (P : Nat → K) (k : Nat)
    (hmargin : ∀ t, t < k →
      F.le γ (F.sub (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M (x (t + 1)) (x t))) (P t)))
    (hdrop : ∀ t, t < k →
      F.le (F.add (atgPotential F n c0 c1 M (x (t + 1)))
                  (F.sub (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M (x (t + 1)) (x t))) (P t)))
           (atgPotential F n c0 c1 M (x t)))
    (B : Nat) (hB : F.le (atgPotential F n c0 c1 M (x 0)) (F.mul (F.ofNat B) γ)) :
    k ≤ B :=
  (theorem_bregman_probe_contraction_termination F n c0 c1 M s γ hγ x P
    (fun t => atgPotential F n c0 c1 M (x t)) k hmargin hdrop
    (atgPotential_nonneg F hc0 hc1 (x k))).2.2.2.1 B hB

end Pillar2Bregman

/-! ## PILLAR 3 (`atg_main.tex §9`, lines 2714–2725):
    Constant-Pass Iterative Motif Compression Collapse to Near-Linear Size -/

section Pillar3MotifCompression

variable {K : Type} (F : OrderedField K)

/-- Exact closed-form geometric contraction bound for affine shrinking recurrence
    `Y (k + 1) ≤ (Y k / H_a + e) * H_b` (`0 < H_b < H_a`, `q = H_b / H_a < 1`):
    for EVERY `r : Nat`,
      `Y r ≤ Y 0 * q^r + e * H_b * ((1 - q^r) / (1 - q))`. -/
theorem theorem_iterative_compression_closed_form
    (H_a H_b e : K) (Y : Nat → K)
    (hHb_pos : F.lt F.zero H_b)
    (hHb_lt_Ha : F.lt H_b H_a)
    (hstep : ∀ k, F.le (Y (k + 1)) (F.mul (F.add (F.div (Y k) H_a) e) H_b)) :
    ∀ r : Nat,
      F.le (Y r)
           (F.add (F.mul (Y 0) (F.npow (F.div H_b H_a) r))
                  (F.mul (F.mul e H_b)
                         (F.div (F.sub F.one (F.npow (F.div H_b H_a) r))
                                (F.sub F.one (F.div H_b H_a))))) := by
  let q := F.div H_b H_a
  have hHa_pos : F.lt F.zero H_a := F.lt_trans hHb_pos hHb_lt_Ha
  have hq_pos : F.lt F.zero q := F.div_pos hHb_pos hHa_pos
  have hq_lt_one : F.lt q F.one := by
    have h1 : F.lt (F.div H_b H_a) (F.div H_a H_a) :=
      F.mul_lt_mul_of_pos_right (F.inv_pos hHa_pos) hHb_lt_Ha
    rw [F.div_self (F.ne_of_gt hHa_pos)] at h1
    exact h1
  have h1mq_pos : F.lt F.zero (F.sub F.one q) := (F.sub_pos_iff).mpr hq_lt_one
  intro r
  induction r with
  | zero =>
    rw [F.npow_zero, F.mul_one, F.sub_self, OrderedField.div, F.zero_mul, F.mul_zero, F.add_zero]
    exact F.le_refl (Y 0)
  | succ k ih =>
    have h1 := hstep k
    rw [F.right_distrib, F.div_mul_eq_mul_div, ← F.mul_div_assoc] at h1
    have h2 := F.mul_le_mul_of_nonneg_right (F.le_of_lt hq_pos) ih
    have h3 := F.add_le_add_right (F.mul e H_b) h2
    have hcomb := F.le_trans _ _ _ h1 h3
    -- Simplify RHS: (Y 0 * q^k + (e * H_b) * ((1 - q^k)/(1 - q))) * q + e * H_b
    --             = Y 0 * q^(k+1) + (e * H_b) * ((1 - q^(k+1))/(1 - q))
    have hgeom :
        F.add (F.mul (F.div (F.sub F.one (F.npow q k)) (F.sub F.one q)) q) F.one =
        F.div (F.sub F.one (F.npow q (k + 1))) (F.sub F.one q) := by
      have hne : F.sub F.one q ≠ F.zero := F.ne_of_gt h1mq_pos
      have hadd := F.div_add_div_same (F.mul (F.sub F.one (F.npow q k)) q) (F.sub F.one q) (F.sub F.one q)
      rw [F.div_self hne] at hadd
      rw [F.div_mul_eq_mul_div, hadd]
      congr 1
      rw [F.sub_mul, F.one_mul, F.npow_succ]
      -- (q - q^k * q) + (1 - q) = 1 - q^k * q
      simp only [OrderedField.sub]
      rw [F.add_comm q (F.neg (F.mul (F.npow q k) q)), F.add_assoc,
          F.add_comm F.one (F.neg q), ← F.add_assoc q (F.neg q) F.one,
          F.add_right_neg, F.zero_add, F.add_comm]
    rw [F.right_distrib, F.mul_assoc (Y 0), ← F.npow_succ,
        F.add_assoc, F.mul_assoc (F.mul e H_b)] at hcomb
    have htail :
        F.add (F.mul (F.mul e H_b) (F.mul (F.div (F.sub F.one (F.npow q k)) (F.sub F.one q)) q))
              (F.mul e H_b) =
        F.mul (F.mul e H_b) (F.div (F.sub F.one (F.npow q (k + 1))) (F.sub F.one q)) := by
      rw [← hgeom, F.left_distrib, F.mul_one]
    rw [htail] at hcomb
    exact hcomb

/-- **PILLAR 3 (`theorem_iterative_motif_compression_near_linear`, `[机证]`)**:
    ATG `§9` (lines 2714–2725) constant-pass iterative motif compression collapse:
    Given a scale parameter `h` (`1 < h`), positive base size `e ≥ 0`, integer exponents `a, b, d, A`
    with `1 ≤ d` and `b + d ≤ a` (so `a - b ≥ d > 0`), initial size `Y 0 ≤ e * h^A`, and
    single-pass shrinking `Y (k + 1) ≤ (Y k / h^a + e) * h^b`, let `r := natCeilDiv A d = ⌈A / d⌉`:
    1. **Exact `2 * e * h^b` collapse in `r = ⌈A / d⌉` passes** whenever `2 ≤ h^b` and `3 ≤ h^d`
       (in particular for ALL `h ≥ 3, b ≥ 1, d ≥ 1`, matching ATG `§9` where `b = 4κ > 0, h → ∞`):
       `Y r ≤ 2 * e * h^b`.
    2. **Exact `2 * e * h^b` collapse even at `b = 0` (`1 ≤ h^b`)** in `r + 1 = ⌈A / d⌉ + 1` passes
       whenever `3 ≤ h^d`:
       `Y (r + 1) ≤ 2 * e * h^b`.
    3. **Universal `2 ≤ h^d` bound in `r = ⌈A / d⌉` passes**:
       `Y r ≤ 3 * e * h^b`. -/
theorem theorem_iterative_motif_compression_near_linear
    (h e : K) (a b d A : Nat) (Y : Nat → K)
    (hh : F.lt F.one h)
    (he : F.le F.zero e)
    (hd : 1 ≤ d)
    (hgap : b + d ≤ a)
    (hinit : F.le (Y 0) (F.mul e (F.npow h A)))
    (hstep : ∀ k, F.le (Y (k + 1)) (F.mul (F.add (F.div (Y k) (F.npow h a)) e) (F.npow h b))) :
    let r := natCeilDiv A d
    -- (1) Exact 2 * e * h^b collapse in r = ⌈A / d⌉ passes when 2 ≤ h^b and 3 ≤ h^d
    (F.le (F.ofNat 2) (F.npow h b) → F.le (F.ofNat 3) (F.npow h d) →
      F.le (Y r) (F.mul (F.ofNat 2) (F.mul e (F.npow h b)))) ∧
    -- (2) Exact 2 * e * h^b collapse in r + 1 passes even at b = 0 when 3 ≤ h^d
    (F.le (F.ofNat 3) (F.npow h d) →
      F.le (Y (r + 1)) (F.mul (F.ofNat 2) (F.mul e (F.npow h b)))) ∧
    -- (3) Universal 3 * e * h^b collapse in r = ⌈A / d⌉ passes whenever 2 ≤ h^d
    (F.le (F.ofNat 2) (F.npow h d) →
      F.le (Y r) (F.mul (F.ofNat 3) (F.mul e (F.npow h b)))) := by
  intro r
  have hh_pos : F.lt F.zero h := F.lt_trans F.zero_lt_one hh
  have hh_ge1 : F.le F.one h := F.le_of_lt hh
  have hHa_pos : F.lt F.zero (F.npow h a) := F.npow_pos hh_pos a
  have hHb_pos : F.lt F.zero (F.npow h b) := F.npow_pos hh_pos b
  have hHd_pos : F.lt F.zero (F.npow h d) := F.npow_pos hh_pos d
  have hHb_ge1 : F.le F.one (F.npow h b) := by
    have h := F.npow_le_npow_of_ge_one hh_ge1 (Nat.zero_le b)
    rw [F.npow_zero] at h; exact h
  -- Rewrite q = h^b / h^a = 1 / h^(a - b) ≤ 1 / h^d
  have hHa_split : F.npow h a = F.mul (F.npow h b) (F.npow h (a - b)) := by
    rw [← F.npow_add, show b + (a - b) = a from by omega]
  have hq_eq : F.div (F.npow h b) (F.npow h a) = F.inv (F.npow h (a - b)) := by
    rw [hHa_split]
    have hbn : F.npow h b ≠ F.zero := F.ne_of_gt hHb_pos
    have hdn : F.npow h (a - b) ≠ F.zero := F.ne_of_gt (F.npow_pos hh_pos (a - b))
    simp only [OrderedField.div]
    rw [F.inv_mul hbn hdn, ← F.mul_assoc, F.mul_inv_cancel _ hbn, F.one_mul]
  have hHab_pos : F.lt F.zero (F.npow h (a - b)) := F.npow_pos hh_pos (a - b)
  have hHd_le_Hab : F.le (F.npow h d) (F.npow h (a - b)) :=
    F.npow_le_npow_of_ge_one hh_ge1 (by omega)
  have hHb_lt_Ha : F.lt (F.npow h b) (F.npow h a) := by
    rw [hHa_split]
    have h1_lt : F.lt F.one (F.npow h (a - b)) := by
      have hgt0 : 1 ≤ a - b := by omega
      have h1_lt_h : F.lt F.one h := hh
      have hpow_ge : F.le h (F.npow h (a - b)) := by
        have h := F.npow_le_npow_of_ge_one hh_ge1 hgt0
        rw [F.npow_one] at h; exact h
      exact F.lt_of_lt_of_le h1_lt_h hpow_ge
    have hmul := F.mul_lt_mul_of_pos_left hHb_pos h1_lt
    rw [F.mul_one] at hmul
    exact hmul
  have hclosed := theorem_iterative_compression_closed_form F (F.npow h a) (F.npow h b) e Y hHb_pos hHb_lt_Ha hstep
  let q := F.div (F.npow h b) (F.npow h a)
  have hq_pos : F.lt F.zero q := F.div_pos hHb_pos hHa_pos
  have hq_le_invd : F.le q (F.inv (F.npow h d)) := by
    rw [show q = F.inv (F.npow h (a - b)) from hq_eq]
    exact F.inv_le_inv_of_pos hHd_pos hHd_le_Hab
  -- First-term bound: Y 0 * q^m ≤ e * h^A / h^(m*(a - b))
  have hfirst_bound : ∀ m : Nat,
      F.le (F.mul (Y 0) (F.npow q m))
           (F.div (F.mul e (F.npow h A)) (F.npow h (m * (a - b)))) := by
    intro m
    have h1 := F.mul_le_mul_of_nonneg_right (F.npow_nonneg (F.le_of_lt hq_pos) m) hinit
    have hpow_q : F.npow q m = F.inv (F.npow h (m * (a - b))) := by
      rw [show q = F.inv (F.npow h (a - b)) from hq_eq,
          F.npow_inv (F.ne_of_gt hHab_pos) m, ← F.npow_mul_exp, Nat.mul_comm]
    rw [OrderedField.div, ← hpow_q]
    exact h1
  -- For m = r = ⌈A / d⌉, A ≤ r * d ≤ r * (a - b), so Y 0 * q^r ≤ e
  have hAr : A ≤ r * (a - b) := by
    have h1 : A ≤ r * d := natCeilDiv_mul_ge A d hd
    have h2 : r * d ≤ r * (a - b) := Nat.mul_le_mul_left r (by omega)
    omega
  have hfirst_r : F.le (F.mul (Y 0) (F.npow q r)) e := by
    have h1 := hfirst_bound r
    have hpow_le : F.le (F.npow h A) (F.npow h (r * (a - b))) :=
      F.npow_le_npow_of_ge_one hh_ge1 hAr
    have hden_pos := F.npow_pos hh_pos (r * (a - b))
    have h2 : F.le (F.div (F.mul e (F.npow h A)) (F.npow h (r * (a - b)))) e := by
      rw [F.div_le_iff_le_mul hden_pos]
      exact F.mul_le_mul_of_nonneg_left he hpow_le
    exact F.le_trans _ _ _ h1 h2
  -- Helper: (1 - q^m) / (1 - q) ≤ 1 / (1 - q)
  have hgeom_le_inv : ∀ m : Nat,
      F.le (F.div (F.sub F.one (F.npow q m)) (F.sub F.one q))
           (F.inv (F.sub F.one q)) := by
    intro m
    have hq_lt1 : F.lt q F.one := by
      have h1 := F.mul_lt_mul_of_pos_right (F.inv_pos hHa_pos) hHb_lt_Ha
      rw [F.mul_inv_cancel _ (F.ne_of_gt hHa_pos)] at h1; exact h1
    have h1mq_pos : F.lt F.zero (F.sub F.one q) := (F.sub_pos_iff).mpr hq_lt1
    have hnum_le : F.le (F.sub F.one (F.npow q m)) F.one := by
      have hqm_nn := F.npow_nonneg (F.le_of_lt hq_pos) m
      have hneg := F.neg_le_neg hqm_nn
      rw [F.neg_zero] at hneg
      have h1 := F.add_le_add_left _ _ F.one hneg
      rw [F.add_zero] at h1; exact h1
    have h2 := F.div_le_div_of_pos_right h1mq_pos hnum_le
    simp only [OrderedField.div, F.one_mul] at h2 ⊢
    exact h2
  -- Helper: if 3 ≤ h^d then 1 / (1 - q) ≤ 3 / 2
  have hinv_le_3_2 : F.le (F.ofNat 3) (F.npow h d) →
      F.le (F.inv (F.sub F.one q)) (F.div (F.ofNat 3) (F.ofNat 2)) := by
    intro h3
    have h3_pos : F.lt F.zero (F.ofNat 3) := F.ofNat_pos (by omega)
    have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
    have hq_le_third : F.le q (F.inv (F.ofNat 3)) :=
      F.le_trans _ _ _ hq_le_invd (F.inv_le_inv_of_pos h3_pos h3)
    have h1mq_ge : F.le (F.div (F.ofNat 2) (F.ofNat 3)) (F.sub F.one q) := by
      have hneg := F.neg_le_neg hq_le_third
      have h1 := F.add_le_add_left _ _ F.one hneg
      have h23 : F.sub F.one (F.inv (F.ofNat 3)) = F.div (F.ofNat 2) (F.ofNat 3) := by
        have hone : F.one = F.div (F.ofNat 3) (F.ofNat 3) := (F.div_self (F.ne_of_gt h3_pos)).symm
        have hinv : F.inv (F.ofNat 3) = F.div F.one (F.ofNat 3) := by simp [OrderedField.div, F.one_mul]
        rw [hone, hinv, F.div_sub_div_same]
        congr 1
        have h3eq : F.ofNat 3 = F.add (F.ofNat 2) F.one := rfl
        rw [h3eq, F.add_sub_cancel]
      rw [← h23]
      exact h1
    have h23_pos : F.lt F.zero (F.div (F.ofNat 2) (F.ofNat 3)) := F.div_pos h2_pos h3_pos
    have hinv_le := F.inv_le_inv_of_pos h23_pos h1mq_ge
    have hinv23 : F.inv (F.div (F.ofNat 2) (F.ofNat 3)) = F.div (F.ofNat 3) (F.ofNat 2) := by
      have hmul : F.mul (F.div (F.ofNat 2) (F.ofNat 3)) (F.div (F.ofNat 3) (F.ofNat 2)) = F.one := by
        simp only [OrderedField.div]
        rw [F.mul_assoc, ← F.mul_assoc (F.inv (F.ofNat 3)) (F.ofNat 3),
            F.mul_comm (F.inv (F.ofNat 3)) (F.ofNat 3), F.mul_inv_cancel _ (F.ne_of_gt h3_pos),
            F.one_mul, F.mul_inv_cancel _ (F.ne_of_gt h2_pos)]
      have hne := F.ne_of_gt h23_pos
      have h2 := congrArg (F.mul (F.inv (F.div (F.ofNat 2) (F.ofNat 3)))) hmul
      rw [F.inv_mul_cancel_left hne, F.mul_one] at h2
      exact h2.symm
    rw [hinv23] at hinv_le
    exact hinv_le
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2 ≤ h^b ∧ 3 ≤ h^d → Y r ≤ 2 * e * h^b
    intro hHb2 hHd3
    have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
    have hcl := hclosed r
    have hgeom32 : F.le (F.div (F.sub F.one (F.npow q r)) (F.sub F.one q))
                        (F.div (F.ofNat 3) (F.ofNat 2)) :=
      F.le_trans _ _ _ (hgeom_le_inv r) (hinv_le_3_2 hHd3)
    have he_le_half : F.le e (F.mul (F.mul e (F.npow h b)) (F.div F.one (F.ofNat 2))) := by
      have h1 : F.le F.one (F.mul (F.npow h b) (F.div F.one (F.ofNat 2))) := by
        have h2 := F.mul_le_mul_of_nonneg_right (F.le_of_lt (F.div_pos F.zero_lt_one h2_pos)) hHb2
        rw [F.mul_div_assoc, F.mul_one, F.div_self (F.ne_of_gt h2_pos)] at h2
        exact h2
      have h3 := F.mul_le_mul_of_nonneg_left he h1
      rw [F.mul_one, ← F.mul_assoc] at h3
      exact h3
    have hterm1 := F.le_trans _ _ _ hfirst_r he_le_half
    have hterm2 := F.mul_le_mul_of_nonneg_left (F.mul_nonneg _ _ he (F.le_of_lt hHb_pos)) hgeom32
    have hsum := F.le_trans _ _ _ hcl (F.add_le_add hterm1 hterm2)
    rw [← F.left_distrib, F.div_add_div_same] at hsum
    have h13 : F.add F.one (F.ofNat 3) = F.ofNat 4 := by
      rw [F.add_comm]; rfl
    have h42 : F.div (F.ofNat 4) (F.ofNat 2) = F.ofNat 2 := by
      have h4 : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := by rw [← F.ofNat_mul]
      rw [h4, F.mul_div_cancel (F.ne_of_gt h2_pos)]
    rw [h13, h42, F.mul_comm] at hsum
    exact hsum
  · -- (2) 3 ≤ h^d → Y (r + 1) ≤ 2 * e * h^b (even when b = 0!)
    intro hHd3
    have h3_pos : F.lt F.zero (F.ofNat 3) := F.ofNat_pos (by omega)
    have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
    have hcl := hclosed (r + 1)
    -- First term: Y 0 * q^(r+1) = (Y 0 * q^r) * q ≤ e * (1/3) ≤ (e * h^b) * (1/2)
    have hfirst_r1 : F.le (F.mul (Y 0) (F.npow q (r + 1)))
                          (F.mul (F.mul e (F.npow h b)) (F.div F.one (F.ofNat 2))) := by
      rw [F.npow_succ, ← F.mul_assoc]
      have h1 := F.mul_le_mul_of_nonneg_right (F.le_of_lt hq_pos) hfirst_r
      have hq_le_half : F.le q (F.div F.one (F.ofNat 2)) := by
        have hq_le_third : F.le q (F.inv (F.ofNat 3)) :=
          F.le_trans _ _ _ hq_le_invd (F.inv_le_inv_of_pos h3_pos hHd3)
        have hthird_le_half : F.le (F.inv (F.ofNat 3)) (F.inv (F.ofNat 2)) :=
          F.inv_le_inv_of_pos h2_pos (F.ofNat_le_ofNat (by omega))
        have hhalf_eq : F.inv (F.ofNat 2) = F.div F.one (F.ofNat 2) := by
          simp [OrderedField.div, F.one_mul]
        rw [← hhalf_eq]
        exact F.le_trans _ _ _ hq_le_third hthird_le_half
      have h2 := F.mul_le_mul_of_nonneg_left he hq_le_half
      have h3 : F.le (F.mul e (F.div F.one (F.ofNat 2)))
                     (F.mul (F.mul e (F.npow h b)) (F.div F.one (F.ofNat 2))) := by
        have he_le : F.le e (F.mul e (F.npow h b)) := by
          have hm := F.mul_le_mul_of_nonneg_left he hHb_ge1
          rw [F.mul_one] at hm; exact hm
        exact F.mul_le_mul_of_nonneg_right (F.le_of_lt (F.div_pos F.zero_lt_one h2_pos)) he_le
      exact F.le_trans _ _ _ (F.le_trans _ _ _ h1 h2) h3
    have hgeom32 := F.le_trans _ _ _ (hgeom_le_inv (r + 1)) (hinv_le_3_2 hHd3)
    have hterm2 := F.mul_le_mul_of_nonneg_left (F.mul_nonneg _ _ he (F.le_of_lt hHb_pos)) hgeom32
    have hsum := F.le_trans _ _ _ hcl (F.add_le_add hfirst_r1 hterm2)
    rw [← F.left_distrib, F.div_add_div_same] at hsum
    have h13 : F.add F.one (F.ofNat 3) = F.ofNat 4 := by rw [F.add_comm]; rfl
    have h42 : F.div (F.ofNat 4) (F.ofNat 2) = F.ofNat 2 := by
      have h4 : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := by rw [← F.ofNat_mul]
      rw [h4, F.mul_div_cancel (F.ne_of_gt h2_pos)]
    rw [h13, h42, F.mul_comm] at hsum
    exact hsum
  · -- (3) 2 ≤ h^d → Y r ≤ 3 * e * h^b
    intro hHd2
    have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
    have hcl := hclosed r
    have hq_le_half : F.le q (F.inv (F.ofNat 2)) :=
      F.le_trans _ _ _ hq_le_invd (F.inv_le_inv_of_pos h2_pos hHd2)
    have h1mq_ge : F.le (F.inv (F.ofNat 2)) (F.sub F.one q) := by
      have hneg := F.neg_le_neg hq_le_half
      have h1 := F.add_le_add_left _ _ F.one hneg
      have h12 : F.sub F.one (F.inv (F.ofNat 2)) = F.inv (F.ofNat 2) := by
        have hone : F.one = F.div (F.ofNat 2) (F.ofNat 2) := (F.div_self (F.ne_of_gt h2_pos)).symm
        have hinv : F.inv (F.ofNat 2) = F.div F.one (F.ofNat 2) := by simp [OrderedField.div, F.one_mul]
        rw [hone, hinv, F.div_sub_div_same]
        congr 1
        rw [F.ofNat_two, F.add_sub_cancel]
      rw [← h12]
      exact h1
    have hinv_le2 : F.le (F.inv (F.sub F.one q)) (F.ofNat 2) := by
      have hinv_pos : F.lt F.zero (F.inv (F.ofNat 2)) := F.inv_pos h2_pos
      have h1 := F.inv_le_inv_of_pos hinv_pos h1mq_ge
      have hinv_inv : F.inv (F.inv (F.ofNat 2)) = F.ofNat 2 := by
        have hne := F.ne_of_gt hinv_pos
        have hmul : F.mul (F.inv (F.ofNat 2)) (F.ofNat 2) = F.one := by
          rw [F.mul_comm, F.mul_inv_cancel _ (F.ne_of_gt h2_pos)]
        have h2 := congrArg (F.mul (F.inv (F.inv (F.ofNat 2)))) hmul
        rw [F.inv_mul_cancel_left hne, F.mul_one] at h2
        exact h2.symm
      rw [hinv_inv] at h1
      exact h1
    have hgeom2 := F.le_trans _ _ _ (hgeom_le_inv r) hinv_le2
    have hterm1 : F.le (F.mul (Y 0) (F.npow q r)) (F.mul e (F.npow h b)) := by
      have he_le : F.le e (F.mul e (F.npow h b)) := by
        have hm := F.mul_le_mul_of_nonneg_left he hHb_ge1
        rw [F.mul_one] at hm; exact hm
      exact F.le_trans _ _ _ hfirst_r he_le
    have hterm2 := F.mul_le_mul_of_nonneg_left (F.mul_nonneg _ _ he (F.le_of_lt hHb_pos)) hgeom2
    have hsum := F.le_trans _ _ _ hcl (F.add_le_add hterm1 hterm2)
    have h12 : F.add (F.mul e (F.npow h b)) (F.mul (F.mul e (F.npow h b)) (F.ofNat 2)) =
               F.mul (F.ofNat 3) (F.mul e (F.npow h b)) := by
      rw [F.mul_comm (F.mul e (F.npow h b)) (F.ofNat 2),
          show F.ofNat 3 = F.add F.one (F.ofNat 2) from by rw [F.add_comm]; rfl,
          F.right_distrib, F.one_mul]
    rw [h12] at hsum
    exact hsum

/-- **ATG §9 Fractional-Exponent Near-Linear Collapse** (`atg_main.tex` lines 2718–2725):
    Modeling fractional powers `h^{p/M} = hUnit^p` (`h = hUnit^M`, e.g., `b = 4κ < ε/2 < ε`):
    if `b_num + d_num ≤ a_num` (`d_num ≥ 1`), `hUnit^{b_num} ≥ 2`, `hUnit^{d_num} ≥ 3`, and
    `2 * hUnit^{b_num} ≤ hUnit^{eps_num}` (i.e. `h^{ε - b} ≥ 2`), then iterating the fixed
    constant `r = ⌈A_num / d_num⌉` passes collapses `Y 0 ≤ e * h^{A_num / M}` down to
    `Y r ≤ 2 * e * h^{b_num / M} ≤ e * h^{eps_num / M}` (`O(e * h^ε)`!). -/
theorem theorem_atg_sec9_fractional_exponent_collapse
    (hUnit e : K) (a_num b_num d_num A_num eps_num : Nat) (Y : Nat → K)
    (hh : F.lt F.one hUnit)
    (he : F.le F.zero e)
    (hd : 1 ≤ d_num)
    (hgap : b_num + d_num ≤ a_num)
    (hinit : F.le (Y 0) (F.mul e (F.npow hUnit A_num)))
    (hstep : ∀ k, F.le (Y (k + 1)) (F.mul (F.add (F.div (Y k) (F.npow hUnit a_num)) e) (F.npow hUnit b_num)))
    (hHb2 : F.le (F.ofNat 2) (F.npow hUnit b_num))
    (hHd3 : F.le (F.ofNat 3) (F.npow hUnit d_num))
    (heps : F.le (F.mul (F.ofNat 2) (F.npow hUnit b_num)) (F.npow hUnit eps_num)) :
    let r := natCeilDiv A_num d_num
    F.le (Y r) (F.mul (F.ofNat 2) (F.mul e (F.npow hUnit b_num))) ∧
    F.le (Y r) (F.mul e (F.npow hUnit eps_num)) := by
  intro r
  have h1 := (theorem_iterative_motif_compression_near_linear F hUnit e a_num b_num d_num A_num Y
    hh he hd hgap hinit hstep).1 hHb2 hHd3
  refine ⟨h1, ?_⟩
  have h2 : F.mul (F.ofNat 2) (F.mul e (F.npow hUnit b_num)) =
            F.mul e (F.mul (F.ofNat 2) (F.npow hUnit b_num)) := by
    rw [← F.mul_assoc, F.mul_comm (F.ofNat 2) e, F.mul_assoc]
  rw [h2] at h1
  exact F.le_trans _ _ _ h1 (F.mul_le_mul_of_nonneg_left he heps)

/-- **SHARPNESS / FALSIFICATION WITNESSES (`[证伪]`) for Pillar 3**:
    Proves that BOTH side conditions (`h^b ≥ 2` or `r + 1` passes; AND `h^d > 2`) are mathematically
    NECESSARY for the sharp `Y r ≤ 2 * e * h^b` bound:
    1. At `b = 0, a = 1, d = 1, A = 2, h = 10, e = 1, Y_0 = 100`: `r = ⌈2/1⌉ = 2` yields
       `Y_2 = 21/10 > 2 = 2 * e * h^0` strictly!
    2. At `q = 1/2` (`h = 2, a = 2, b = 1, d = 1`, exact recurrence `Y_{k+1} = (Y_k / 4 + e) * 2 = Y_k / 2 + 2e`):
       starting from any `Y_0 > 4e = 2 * e * h^1`, EVERY finite `r : Nat` obeys `Y_r > 2 * e * h^1` strictly! -/
theorem witness_compression_sharpness_boundaries :
    -- (1) Exact failure of Y_r ≤ 2*e*h^b at b = 0, r = ⌈A/d⌉ (h = 10, a = 1, d = 1, A = 2)
    (let h := F.ofNat 10
     let e := F.one
     let Y : Nat → K := fun k => Nat.rec (F.ofNat 100) (fun _ y => F.mul (F.add (F.div y h) e) F.one) k
     F.lt (F.mul (F.ofNat 2) (F.mul e (F.npow h 0))) (Y (natCeilDiv 2 1))) ∧
    -- (2) Exact failure of Y_r ≤ 2*e*h^b for EVERY finite r when q = 1/2 (h^d = 2) and Y_0 > 2*e*h^b
    (∀ (e : K) (Y : Nat → K),
      (∀ k, Y (k + 1) = F.mul (F.add (F.div (Y k) (F.npow (F.ofNat 2) 2)) e) (F.npow (F.ofNat 2) 1)) →
      F.lt (F.mul (F.ofNat 2) (F.mul e (F.npow (F.ofNat 2) 1))) (Y 0) →
      ∀ r : Nat, F.lt (F.mul (F.ofNat 2) (F.mul e (F.npow (F.ofNat 2) 1))) (Y r)) := by
  constructor
  · -- Compute Y 0 = 100, Y 1 = 11, Y 2 = 21/10 > 2
    have h10_pos : F.lt F.zero (F.ofNat 10) := F.ofNat_pos (by omega)
    have h10_ne : F.ofNat 10 ≠ F.zero := F.ne_of_gt h10_pos
    have hceil : natCeilDiv 2 1 = 2 := rfl
    rw [hceil]
    change F.lt (F.mul (F.ofNat 2) (F.mul F.one (F.npow (F.ofNat 10) 0)))
                (F.mul (F.add (F.div (F.mul (F.add (F.div (F.ofNat 100) (F.ofNat 10)) F.one) F.one) (F.ofNat 10)) F.one) F.one)
    rw [F.npow_zero, F.mul_one, F.mul_one, F.mul_one, F.mul_one]
    have hY1 : F.add (F.div (F.ofNat 100) (F.ofNat 10)) F.one = F.ofNat 11 := by
      have h100 : F.ofNat 100 = F.mul (F.ofNat 10) (F.ofNat 10) := by rw [← F.ofNat_mul]
      rw [h100, F.mul_div_cancel h10_ne]; rfl
    rw [hY1]
    have h2_eq : F.ofNat 2 = F.div (F.ofNat 20) (F.ofNat 10) := by
      have h20 : F.ofNat 20 = F.mul (F.ofNat 2) (F.ofNat 10) := by rw [← F.ofNat_mul]
      rw [h20, F.mul_div_cancel h10_ne]
    have h1_eq : F.one = F.div (F.ofNat 10) (F.ofNat 10) := (F.div_self h10_ne).symm
    rw [h2_eq, h1_eq, F.div_add_div_same, ← F.ofNat_add]
    exact F.mul_lt_mul_of_pos_right (F.inv_pos h10_pos) (F.ofNat_lt_ofNat (by omega))
  · intro e Y hrec hinit r
    have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by omega)
    have h2_ne : F.ofNat 2 ≠ F.zero := F.ne_of_gt h2_pos
    induction r with
    | zero => exact hinit
    | succ k ih =>
      rw [hrec k, F.npow_one, F.npow_succ, F.npow_one]
      rw [F.right_distrib, F.mul_comm e (F.ofNat 2)]
      have hdiv2 : F.mul (F.div (Y k) (F.mul (F.ofNat 2) (F.ofNat 2))) (F.ofNat 2) =
                   F.div (Y k) (F.ofNat 2) := by
        simp only [OrderedField.div]
        rw [F.inv_mul h2_ne h2_ne, F.mul_assoc, F.mul_assoc (F.inv (F.ofNat 2)),
            F.mul_comm (F.inv (F.ofNat 2)) (F.ofNat 2), F.mul_inv_cancel _ h2_ne, F.mul_one]
      rw [hdiv2]
      rw [F.npow_one] at ih
      have hhalf := F.mul_lt_mul_of_pos_right (F.inv_pos h2_pos) ih
      have hlhs : F.mul (F.mul (F.ofNat 2) (F.mul e (F.ofNat 2))) (F.inv (F.ofNat 2)) =
                  F.mul (F.ofNat 2) e := by
        rw [F.mul_assoc (F.ofNat 2) (F.mul e (F.ofNat 2)), F.mul_assoc e (F.ofNat 2),
            F.mul_inv_cancel _ h2_ne, F.mul_one]
      rw [hlhs] at hhalf
      have hadd := F.add_lt_add_right (F.mul (F.ofNat 2) e) hhalf
      have htarget : F.mul (F.ofNat 2) (F.mul (F.ofNat 2) e) =
                     F.add (F.mul (F.ofNat 2) e) (F.mul (F.ofNat 2) e) :=
        F.two_mul_eq_add (F.mul (F.ofNat 2) e)
      rw [htarget]
      exact hadd

end Pillar3MotifCompression

/-! ## PILLAR 1A (`atg_main.tex §9.1`): `W1` Word-RAM Trace, Chronological Memory Consistency,
    and Exact Equivalence to Address-Time-Sorted Adjacent Consistency -/

section Pillar1ARamMemoryEquiv

/-- Concrete `W1` Word-RAM memory access record (`atg_main.tex` §9.1, lines 2747–2756). -/
structure MemAccess where
  time      : Nat
  addr      : Nat
  isWrite   : Bool
  valBefore : Nat
  valAfter  : Nat
deriving DecidableEq, Repr

/-- Lexicographic order `(addr, time)` as a decidable Boolean comparator. -/
def addrTimeLe (a b : MemAccess) : Bool :=
  (a.addr < b.addr) || (a.addr == b.addr && a.time ≤ b.time)

/-- Propositional lexicographic order on `(addr, time)`. -/
def AddrTimeLeProp (a b : MemAccess) : Prop :=
  a.addr < b.addr ∨ (a.addr = b.addr ∧ a.time ≤ b.time)

theorem addrTimeLe_iff (a b : MemAccess) :
    addrTimeLe a b = true ↔ AddrTimeLeProp a b := by
  simp only [addrTimeLe, AddrTimeLeProp, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]

theorem addrTimeLe_refl (a : MemAccess) : addrTimeLe a a = true := by
  rw [addrTimeLe_iff]; exact Or.inr ⟨rfl, Nat.le_refl _⟩

theorem addrTimeLe_trans {a b c : MemAccess}
    (hab : addrTimeLe a b = true) (hbc : addrTimeLe b c = true) :
    addrTimeLe a c = true := by
  rw [addrTimeLe_iff] at hab hbc ⊢
  rcases hab with h1 | ⟨h1a, h1t⟩ <;> rcases hbc with h2 | ⟨h2a, h2t⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h1a.trans h2a, Nat.le_trans h1t h2t⟩

theorem addrTimeLe_total (a b : MemAccess) :
    addrTimeLe a b = true ∨ addrTimeLe b a = true := by
  rw [addrTimeLe_iff, addrTimeLe_iff]
  by_cases h1 : a.addr < b.addr
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b.addr < a.addr
    · exact Or.inr (Or.inl h2)
    · have ha : a.addr = b.addr := by omega
      by_cases ht : a.time ≤ b.time
      · exact Or.inl (Or.inr ⟨ha, ht⟩)
      · exact Or.inr (Or.inr ⟨ha.symm, by omega⟩)

/-- Pairwise distinct timestamps (every access in a RAM execution trace has a unique access number). -/
def DistinctTimes (tr : List MemAccess) : Prop :=
  tr.Pairwise (fun a b => a.time ≠ b.time)

/-- Strictly increasing chronological timestamps (execution order). -/
def ChronoOrdered (tr : List MemAccess) : Prop :=
  tr.Pairwise (fun a b => a.time < b.time)

theorem distinctTimes_of_chronoOrdered {tr : List MemAccess} (h : ChronoOrdered tr) :
    DistinctTimes tr :=
  List.Pairwise.imp (fun hlt => Nat.ne_of_lt hlt) h

theorem distinctTimes_perm {l1 l2 : List MemAccess} (hp : List.Perm l1 l2)
    (h1 : DistinctTimes l1) : DistinctTimes l2 := by
  induction hp with
  | nil => exact List.Pairwise.nil
  | cons x _ ih =>
    cases h1 with
    | cons hx htail =>
      refine List.Pairwise.cons ?_ (ih htail)
      intro y hy
      exact hx y ((List.Perm.mem_iff ‹_›).mpr hy)
  | swap x y l =>
    cases h1 with
    | cons hy hrest =>
      cases hrest with
      | cons hx hl =>
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hl)
        · intro z hz
          cases hz with
          | head => exact (hy x List.mem_cons_self).symm
          | tail _ hzl => exact hx z hzl
        · intro z hz
          exact hy z (List.mem_cons_of_mem x hz)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h1)

/-- Relational specification of the latest prior write at `(addr, t)` in trace `tr`
    (`0` if no prior write exists at `addr` before time `t`). -/
def LatestPriorWrite (tr : List MemAccess) (addr t v : Nat) : Prop :=
  ((∀ w ∈ tr, w.addr = addr → w.isWrite = true → w.time < t → False) ∧ v = 0)
  ∨
  (∃ w ∈ tr, w.addr = addr ∧ w.isWrite = true ∧ w.time < t ∧ w.valAfter = v ∧
    ∀ w' ∈ tr, w'.addr = addr → w'.isWrite = true → w'.time < t → w'.time ≤ w.time)

theorem latestPriorWrite_perm {l1 l2 : List MemAccess} (hp : List.Perm l1 l2)
    {addr t v : Nat} :
    LatestPriorWrite l1 addr t v ↔ LatestPriorWrite l2 addr t v := by
  have hmem : ∀ w, w ∈ l1 ↔ w ∈ l2 := fun w => hp.mem_iff
  simp only [LatestPriorWrite, hmem]

theorem latestPriorWrite_unique {tr : List MemAccess} (hdt : DistinctTimes tr)
    {addr t v1 v2 : Nat}
    (h1 : LatestPriorWrite tr addr t v1) (h2 : LatestPriorWrite tr addr t v2) :
    v1 = v2 := by
  have huniq : ∀ x ∈ tr, ∀ y ∈ tr, x.time = y.time → x = y := by
    clear h1 h2
    induction tr with
    | nil => intro x hx; cases hx
    | cons a rest ih =>
      cases hdt with
      | cons ha hrest =>
        intro x hx y hy hteq
        cases hx with
        | head =>
          cases hy with
          | head => rfl
          | tail _ hyr => exact False.elim (ha y hyr hteq)
        | tail _ hxr =>
          cases hy with
          | head => exact False.elim (ha x hxr hteq.symm)
          | tail _ hyr => exact ih hrest x hxr y hyr hteq
  rcases h1 with ⟨hno1, rfl⟩ | ⟨w1, hw1m, hw1a, hw1w, hw1t, rfl, hw1max⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨w2, hw2m, hw2a, hw2w, hw2t, _, _⟩
    · rfl
    · exact False.elim (hno1 w2 hw2m hw2a hw2w hw2t)
  · rcases h2 with ⟨hno2, _⟩ | ⟨w2, hw2m, hw2a, hw2w, hw2t, rfl, hw2max⟩
    · exact False.elim (hno2 w1 hw1m hw1a hw1w hw1t)
    · have hle1 : w2.time ≤ w1.time := hw1max w2 hw2m hw2a hw2w hw2t
      have hle2 : w1.time ≤ w2.time := hw2max w1 hw1m hw1a hw1w hw1t
      have heq : w1 = w2 := huniq w1 hw1m w2 hw2m (by omega)
      rw [heq]

/-- **Chronological Memory Consistency** (`ChronoConsistent tr`):
    every memory access `a ∈ tr` observes `a.valBefore` equal to the value of the latest prior
    write at `a.addr` (or `0` if none), and every read (`isWrite = false`) satisfies
    `a.valAfter = a.valBefore`. -/
def ChronoConsistent (tr : List MemAccess) : Prop :=
  ∀ a ∈ tr,
    LatestPriorWrite tr a.addr a.time a.valBefore ∧
    (a.isWrite = false → a.valAfter = a.valBefore)

theorem chronoConsistent_perm {l1 l2 : List MemAccess} (hp : List.Perm l1 l2) :
    ChronoConsistent l1 ↔ ChronoConsistent l2 := by
  constructor
  · intro h a ha
    have ⟨h1, h2⟩ := h a (hp.mem_iff.mpr ha)
    exact ⟨(latestPriorWrite_perm hp).mp h1, h2⟩
  · intro h a ha
    have ⟨h1, h2⟩ := h a (hp.mem_iff.mp ha)
    exact ⟨(latestPriorWrite_perm hp).mpr h1, h2⟩

/-- Operational left-to-right RAM memory state update starting from all-zero memory. -/
def ramMemUpdate (mem : Nat → Nat) (a : MemAccess) : Nat → Nat :=
  if a.isWrite then fun k => if k = a.addr then a.valAfter else mem k else mem

/-- Operational left-to-right execution consistency from initial memory `mem`. -/
def OperationalRamConsistentFrom (mem : Nat → Nat) : List MemAccess → Prop
  | [] => True
  | a :: rest =>
      a.valBefore = mem a.addr ∧
      (a.isWrite = false → a.valAfter = a.valBefore) ∧
      OperationalRamConsistentFrom (ramMemUpdate mem a) rest

/-- Operational left-to-right RAM consistency from zero-initialized memory. -/
def OperationalRamConsistent (tr : List MemAccess) : Prop :=
  OperationalRamConsistentFrom (fun _ => 0) tr

/-- Helper: memory value after executing chronological prefix `pref` from zero memory. -/
def ramMemAfter (pref : List MemAccess) : Nat → Nat :=
  pref.foldl ramMemUpdate (fun _ => 0)

theorem ramMemAfter_append_singleton (pref : List MemAccess) (a : MemAccess) :
    ramMemAfter (pref ++ [a]) = ramMemUpdate (ramMemAfter pref) a := by
  simp [ramMemAfter, List.foldl_append]

/-- Reverse induction principle for `List` (standalone `Init`-only helper). -/
theorem listReverseRecOn {α : Type} {motive : List α → Prop} (l : List α)
    (hnil : motive [])
    (hsnoc : ∀ (p : List α) (x : α), motive p → motive (p ++ [x])) :
    motive l := by
  have h : ∀ (r : List α), motive r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x rest ih =>
      rw [List.reverse_cons]
      exact hsnoc rest.reverse x ih
  have hrev := h l.reverse
  rw [List.reverse_reverse] at hrev
  exact hrev

theorem operationalRamConsistentFrom_append (mem : Nat → Nat) (p q : List MemAccess) :
    OperationalRamConsistentFrom mem (p ++ q) ↔
    OperationalRamConsistentFrom mem p ∧ OperationalRamConsistentFrom (p.foldl ramMemUpdate mem) q := by
  induction p generalizing mem with
  | nil => simp [OperationalRamConsistentFrom]
  | cons a rest ih =>
    simp only [List.cons_append, OperationalRamConsistentFrom, List.foldl_cons, ih]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem ramMemAfter_eq_latestPriorWrite (pref : List MemAccess)
    (hord : ChronoOrdered pref) (addr t : Nat)
    (hall : ∀ w ∈ pref, w.time < t) :
    LatestPriorWrite pref addr t (ramMemAfter pref addr) := by
  induction pref using listReverseRecOn with
  | hnil =>
    left
    refine ⟨?_, rfl⟩
    intro w hw; cases hw
  | hsnoc p x ih =>
    have hord_p : ChronoOrdered p := by
      have hp := List.pairwise_append.mp hord
      exact hp.1
    have hlt_px : ∀ w ∈ p, w.time < x.time := by
      have hp := List.pairwise_append.mp hord
      intro w hw
      exact hp.2.2 w hw x List.mem_cons_self
    have hall_p : ∀ w ∈ p, w.time < t := fun w hw => hall w (List.mem_append_left [x] hw)
    have hxt : x.time < t := hall x (List.mem_append_right p List.mem_cons_self)
    rw [ramMemAfter_append_singleton]
    simp only [ramMemUpdate]
    by_cases hxw : x.isWrite = true
    · simp only [hxw, ↓reduceIte]
      by_cases hxa : addr = x.addr
      · simp only [hxa, ↓reduceIte]
        right
        refine ⟨x, List.mem_append_right p List.mem_cons_self, rfl, hxw, hxt, rfl, ?_⟩
        intro w' hw' _ _ _
        cases List.mem_append.mp hw' with
        | inl hwp => exact Nat.le_of_lt (hlt_px w' hwp)
        | inr hwx =>
          have : w' = x := List.mem_singleton.mp hwx
          subst this; exact Nat.le_refl _
      · simp only [hxa, ↓reduceIte]
        rcases ih hord_p hall_p with ⟨hno, hv⟩ | ⟨w, hwm, hwa, hww, hwt, hwv, hwmax⟩
        · left
          refine ⟨?_, hv⟩
          intro w' hw' hw'a hw'w hw't
          cases List.mem_append.mp hw' with
          | inl hwp => exact hno w' hwp hw'a hw'w hw't
          | inr hwx =>
            have : w' = x := List.mem_singleton.mp hwx
            subst this; exact hxa hw'a.symm
        · right
          refine ⟨w, List.mem_append_left [x] hwm, hwa, hww, hwt, hwv, ?_⟩
          intro w' hw' hw'a hw'w hw't
          cases List.mem_append.mp hw' with
          | inl hwp => exact hwmax w' hwp hw'a hw'w hw't
          | inr hwx =>
            have : w' = x := List.mem_singleton.mp hwx
            subst this; exact False.elim (hxa hw'a.symm)
    · have hxwf : x.isWrite = false := by cases hx : x.isWrite <;> simp_all
      simp only [hxwf, Bool.false_eq_true, ↓reduceIte]
      rcases ih hord_p hall_p with ⟨hno, hv⟩ | ⟨w, hwm, hwa, hww, hwt, hwv, hwmax⟩
      · left
        refine ⟨?_, hv⟩
        intro w' hw' hw'a hw'w hw't
        cases List.mem_append.mp hw' with
        | inl hwp => exact hno w' hwp hw'a hw'w hw't
        | inr hwx =>
          have : w' = x := List.mem_singleton.mp hwx
          subst this; simp [hxwf] at hw'w
      · right
        refine ⟨w, List.mem_append_left [x] hwm, hwa, hww, hwt, hwv, ?_⟩
        intro w' hw' hw'a hw'w hw't
        cases List.mem_append.mp hw' with
        | inl hwp => exact hwmax w' hwp hw'a hw'w hw't
        | inr hwx =>
          have : w' = x := List.mem_singleton.mp hwx
          subst this; simp [hxwf] at hw'w

/-- For any chronologically ordered trace `tr`, declarative `ChronoConsistent tr`
    is equivalent to operational left-to-right RAM execution `OperationalRamConsistent tr`. -/
theorem chronoConsistent_iff_operational {tr : List MemAccess} (hord : ChronoOrdered tr) :
    ChronoConsistent tr ↔ OperationalRamConsistent tr := by
  induction tr using listReverseRecOn with
  | hnil =>
    constructor
    · intro _; trivial
    · intro _ a ha; cases ha
  | hsnoc p x ih =>
    have hsplit := List.pairwise_append.mp hord
    have hord_p : ChronoOrdered p := hsplit.1
    have hlt_px : ∀ w ∈ p, w.time < x.time := fun w hw => hsplit.2.2 w hw x List.mem_cons_self
    have hdt : DistinctTimes (p ++ [x]) := distinctTimes_of_chronoOrdered hord
    -- LatestPriorWrite on p ++ [x] at any a ∈ p ignores x since a.time < x.time!
    have hlpw_p : ∀ a ∈ p, ∀ v, LatestPriorWrite (p ++ [x]) a.addr a.time v ↔ LatestPriorWrite p a.addr a.time v := by
      intro a ha v
      have hax : a.time < x.time := hlt_px a ha
      constructor
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left; refine ⟨fun w hw => hno w (List.mem_append_left [x] hw), rfl⟩
        · cases List.mem_append.mp hwm with
          | inl hwp =>
            right
            refine ⟨w, hwp, hwa, hww, hwt, rfl, fun w' hw' => hwmax w' (List.mem_append_left [x] hw')⟩
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; omega
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left
          refine ⟨?_, rfl⟩
          intro w hw hwa hww hwt
          cases List.mem_append.mp hw with
          | inl hwp => exact hno w hwp hwa hww hwt
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; omega
        · right
          refine ⟨w, List.mem_append_left [x] hwm, hwa, hww, hwt, rfl, ?_⟩
          intro w' hw' hw'a hw'w hw't
          cases List.mem_append.mp hw' with
          | inl hwp => exact hwmax w' hwp hw'a hw'w hw't
          | inr hwx =>
            have : w' = x := List.mem_singleton.mp hwx
            subst this; omega
    -- LatestPriorWrite on p ++ [x] at x equals LatestPriorWrite on p at x (since ¬ x.time < x.time)!
    have hlpw_x : ∀ v, LatestPriorWrite (p ++ [x]) x.addr x.time v ↔ LatestPriorWrite p x.addr x.time v := by
      intro v
      constructor
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left; refine ⟨fun w hw => hno w (List.mem_append_left [x] hw), rfl⟩
        · cases List.mem_append.mp hwm with
          | inl hwp =>
            right; refine ⟨w, hwp, hwa, hww, hwt, rfl, fun w' hw' => hwmax w' (List.mem_append_left [x] hw')⟩
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; omega
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left
          refine ⟨?_, rfl⟩
          intro w hw hwa hww hwt
          cases List.mem_append.mp hw with
          | inl hwp => exact hno w hwp hwa hww hwt
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; omega
        · right
          refine ⟨w, List.mem_append_left [x] hwm, hwa, hww, hwt, rfl, ?_⟩
          intro w' hw' hw'a hw'w hw't
          cases List.mem_append.mp hw' with
          | inl hwp => exact hwmax w' hwp hw'a hw'w hw't
          | inr hwx =>
            have : w' = x := List.mem_singleton.mp hwx
            subst this; omega
    have hmem_lpw := ramMemAfter_eq_latestPriorWrite p hord_p x.addr x.time hlt_px
    simp only [OperationalRamConsistent] at ih ⊢
    rw [operationalRamConsistentFrom_append]
    simp only [OperationalRamConsistentFrom, and_true]
    constructor
    · intro hcc
      have hcc_p : ChronoConsistent p := by
        intro a ha
        have ⟨h1, h2⟩ := hcc a (List.mem_append_left [x] ha)
        exact ⟨(hlpw_p a ha _).mp h1, h2⟩
      have ⟨hx1, hx2⟩ := hcc x (List.mem_append_right p List.mem_cons_self)
      have hx_lpw_p : LatestPriorWrite p x.addr x.time x.valBefore := (hlpw_x _).mp hx1
      have hval_eq : x.valBefore = ramMemAfter p x.addr :=
        latestPriorWrite_unique (distinctTimes_of_chronoOrdered hord_p) hx_lpw_p hmem_lpw
      exact ⟨(ih hord_p).mp hcc_p, hval_eq, hx2⟩
    · intro ⟨hop_p, hval_eq, hxread⟩
      have hcc_p : ChronoConsistent p := (ih hord_p).mpr hop_p
      intro a ha
      cases List.mem_append.mp ha with
      | inl hap =>
        have ⟨h1, h2⟩ := hcc_p a hap
        exact ⟨(hlpw_p a hap _).mpr h1, h2⟩
      | inr hax =>
        have : a = x := List.mem_singleton.mp hax
        subst this
        refine ⟨(hlpw_x _).mpr ?_, hxread⟩
        rw [hval_eq]
        exact hmem_lpw

/-- Sortedness predicate for lexicographic `(addr, time)` order. -/
def SortedAddrTime (l : List MemAccess) : Prop :=
  l.Pairwise AddrTimeLeProp

/-- Insertion sort by `(addr, time)` (canonical reference sorter). -/
def insertAddrTime (x : MemAccess) : List MemAccess → List MemAccess
  | [] => [x]
  | y :: rest =>
      if addrTimeLe x y then x :: y :: rest else y :: insertAddrTime x rest

def sortByAddrTime : List MemAccess → List MemAccess
  | [] => []
  | x :: rest => insertAddrTime x (sortByAddrTime rest)

theorem insertAddrTime_perm (x : MemAccess) (l : List MemAccess) :
    List.Perm (x :: l) (insertAddrTime x l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y rest ih =>
    simp only [insertAddrTime]
    split
    · exact List.Perm.refl _
    · exact List.Perm.trans (List.Perm.swap y x rest) (List.Perm.cons y ih)

theorem sortByAddrTime_perm (tr : List MemAccess) :
    List.Perm tr (sortByAddrTime tr) := by
  induction tr with
  | nil => exact List.Perm.nil
  | cons x rest ih =>
    exact List.Perm.trans (List.Perm.cons x ih) (insertAddrTime_perm x (sortByAddrTime rest))

theorem insertAddrTime_sorted (x : MemAccess) {l : List MemAccess} (hl : SortedAddrTime l) :
    SortedAddrTime (insertAddrTime x l) := by
  induction l with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons y rest ih =>
    simp only [insertAddrTime]
    cases hl with
    | cons hy hrest =>
      by_cases hxy : addrTimeLe x y = true
      · simp only [hxy, ↓reduceIte]
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hy hrest)
        intro z hz
        cases hz with
        | head => exact (addrTimeLe_iff x y).mp hxy
        | tail _ hzr =>
          exact (addrTimeLe_iff x z).mp (addrTimeLe_trans hxy ((addrTimeLe_iff y z).mpr (hy z hzr)))
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
        have hyx : addrTimeLe y x = true := by
          cases addrTimeLe_total x y with
          | inl h => exact False.elim (hxy h)
          | inr h => exact h
        refine List.Pairwise.cons ?_ (ih hrest)
        intro z hz
        have hmem := (insertAddrTime_perm x rest).mem_iff.mpr hz
        cases hmem with
        | head => exact (addrTimeLe_iff y x).mp hyx
        | tail _ hzr => exact hy z hzr

theorem sortByAddrTime_sorted (tr : List MemAccess) :
    SortedAddrTime (sortByAddrTime tr) := by
  induction tr with
  | nil => exact List.Pairwise.nil
  | cons x rest ih => exact insertAddrTime_sorted x ih

/-- Uniqueness of `(addr, time)`-sorted permutation for any trace with distinct timestamps:
    ANY sorting algorithm or Batcher network produces the EXACT SAME sorted trace! -/
theorem sortedAddrTime_unique {l1 l2 : List MemAccess}
    (hp : List.Perm l1 l2) (hdt : DistinctTimes l1)
    (hs1 : SortedAddrTime l1) (hs2 : SortedAddrTime l2) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => exact List.Perm.nil_eq hp
  | cons a r1 ih =>
    cases l2 with
    | nil =>
      have hlen := hp.length_eq
      simp at hlen
    | cons b r2 =>
      cases hs1 with
      | cons ha1 hr1 =>
        cases hs2 with
        | cons hb2 hr2 =>
          cases hdt with
          | cons hdta hdtr1 =>
            have hdt2 := distinctTimes_perm hp (List.Pairwise.cons hdta hdtr1)
            have hab : a = b := by
              by_cases heq : a = b
              · exact heq
              · have hb_in : b ∈ r1 := by
                  have h := hp.mem_iff.mpr List.mem_cons_self
                  cases h with
                  | head => exact False.elim (heq rfl)
                  | tail _ hr => exact hr
                have ha_in : a ∈ r2 := by
                  have h := hp.mem_iff.mp List.mem_cons_self
                  cases h with
                  | head => exact False.elim (heq rfl)
                  | tail _ hr => exact hr
                have hle1 : AddrTimeLeProp a b := ha1 b hb_in
                have hle2 : AddrTimeLeProp b a := hb2 a ha_in
                have hne_t : a.time ≠ b.time := hdta b hb_in
                rcases hle1 with h1 | ⟨h1a, h1t⟩ <;> rcases hle2 with h2 | ⟨h2a, h2t⟩ <;> omega
            subst hab
            have hp_tail : List.Perm r1 r2 := List.Perm.cons_inv hp
            rw [ih hp_tail hdtr1 hr1 hr2]

/-- Adjacent pair consistency condition in an address-time-sorted trace:
    if `prev.addr = next.addr`, then `next.valBefore = prev.valAfter`;
    if `prev.addr ≠ next.addr` (`next` starts a new address block), then `next.valBefore = 0`. -/
def AdjPairOk (prev next : MemAccess) : Prop :=
  if prev.addr = next.addr then
    next.valBefore = prev.valAfter
  else
    next.valBefore = 0

/-- Linear adjacent scan over a sorted trace starting from optional predecessor `prev`. -/
def AdjListConsistent : Option MemAccess → List MemAccess → Prop
  | _, [] => True
  | none, a :: rest =>
      a.valBefore = 0 ∧
      (a.isWrite = false → a.valAfter = a.valBefore) ∧
      AdjListConsistent (some a) rest
  | some prev, a :: rest =>
      AdjPairOk prev a ∧
      (a.isWrite = false → a.valAfter = a.valBefore) ∧
      AdjListConsistent (some a) rest

/-- **Adjacent Sorted-Trace Consistency** (`SortedAdjacentConsistent tr sortedTr`):
    `sortedTr` is a permutation of `tr`, sorted lexicographically by `(addr, time)`,
    first access to each address has `valBefore = 0`, every read satisfies `valAfter = valBefore`,
    and consecutive accesses to the same address satisfy `next.valBefore = prev.valAfter`. -/
def SortedAdjacentConsistent (tr sortedTr : List MemAccess) : Prop :=
  List.Perm tr sortedTr ∧
  SortedAddrTime sortedTr ∧
  AdjListConsistent none sortedTr

private theorem adjListConsistent_append_singleton (prev : Option MemAccess)
    (p : List MemAccess) (x : MemAccess) :
    AdjListConsistent prev (p ++ [x]) ↔
    AdjListConsistent prev p ∧
    (match p.getLast? with
     | none =>
         match prev with
         | none => x.valBefore = 0
         | some pr => AdjPairOk pr x
     | some last => AdjPairOk last x) ∧
    (x.isWrite = false → x.valAfter = x.valBefore) := by
  induction p generalizing prev with
  | nil =>
    cases prev <;> simp [AdjListConsistent]
  | cons a rest ih =>
    cases prev with
    | none =>
      simp only [List.cons_append, AdjListConsistent, ih (some a)]
      cases rest with
      | nil =>
        simp only [List.getLast?_nil, List.getLast?_singleton, AdjListConsistent, true_and, and_true]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      | cons b rest' =>
        simp only [List.getLast?_cons_cons]
        exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩, fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
    | some pr =>
      simp only [List.cons_append, AdjListConsistent, ih (some a)]
      cases rest with
      | nil =>
        simp only [List.getLast?_nil, List.getLast?_singleton, AdjListConsistent, true_and, and_true]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      | cons b rest' =>
        simp only [List.getLast?_cons_cons]
        exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩, fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Core sorted-list equivalence via `listReverseRecOn`:
    on any `(addr, time)`-sorted trace with distinct timestamps, `ChronoConsistent s ↔ AdjListConsistent none s`. -/
theorem sorted_chronoConsistent_iff_adj {s : List MemAccess}
    (hs : SortedAddrTime s) (hdt : DistinctTimes s) :
    ChronoConsistent s ↔ AdjListConsistent none s := by
  induction s using listReverseRecOn with
  | hnil =>
    constructor
    · intro _; trivial
    · intro _ a ha; cases ha
  | hsnoc p x ih =>
    have hsplit_s := List.pairwise_append.mp hs
    have hs_p : SortedAddrTime p := hsplit_s.1
    have hle_px : ∀ y ∈ p, AddrTimeLeProp y x := fun y hy => hsplit_s.2.2 y hy x List.mem_cons_self
    have hsplit_dt := List.pairwise_append.mp hdt
    have hdt_p : DistinctTimes p := hsplit_dt.1
    have hne_px : ∀ y ∈ p, y.time ≠ x.time := fun y hy => hsplit_dt.2.2 y hy x List.mem_cons_self
    -- Key fact 1: every y ∈ p has either y.addr < x.addr OR (y.addr = x.addr ∧ y.time < x.time)
    have hlt_px : ∀ y ∈ p, y.addr < x.addr ∨ (y.addr = x.addr ∧ y.time < x.time) := by
      intro y hy
      rcases hle_px y hy with h1 | ⟨h1a, h1t⟩
      · exact Or.inl h1
      · have hne := hne_px y hy
        exact Or.inr ⟨h1a, by omega⟩
    -- Key fact 2: for every a ∈ p, LatestPriorWrite (p ++ [x]) a.addr a.time v ↔ LatestPriorWrite p a.addr a.time v
    have hlpw_p : ∀ a ∈ p, ∀ v, LatestPriorWrite (p ++ [x]) a.addr a.time v ↔ LatestPriorWrite p a.addr a.time v := by
      intro a ha v
      have hax := hlt_px a ha
      constructor
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left; refine ⟨fun w hw => hno w (List.mem_append_left [x] hw), rfl⟩
        · cases List.mem_append.mp hwm with
          | inl hwp =>
            right; refine ⟨w, hwp, hwa, hww, hwt, rfl, fun w' hw' => hwmax w' (List.mem_append_left [x] hw')⟩
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; rcases hax with h1 | ⟨_, h2⟩ <;> omega
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left
          refine ⟨?_, rfl⟩
          intro w hw hwa hww hwt
          cases List.mem_append.mp hw with
          | inl hwp => exact hno w hwp hwa hww hwt
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; rcases hax with h1 | ⟨_, h2⟩ <;> omega
        · right
          refine ⟨w, List.mem_append_left [x] hwm, hwa, hww, hwt, rfl, ?_⟩
          intro w' hw' hw'a hw'w hw't
          cases List.mem_append.mp hw' with
          | inl hwp => exact hwmax w' hwp hw'a hw'w hw't
          | inr hwx =>
            have : w' = x := List.mem_singleton.mp hwx
            subst this; rcases hax with h1 | ⟨_, h2⟩ <;> omega
    -- Key fact 3: LatestPriorWrite (p ++ [x]) x.addr x.time v ↔ LatestPriorWrite p x.addr x.time v
    have hlpw_x : ∀ v, LatestPriorWrite (p ++ [x]) x.addr x.time v ↔ LatestPriorWrite p x.addr x.time v := by
      intro v
      constructor
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left; refine ⟨fun w hw => hno w (List.mem_append_left [x] hw), rfl⟩
        · cases List.mem_append.mp hwm with
          | inl hwp =>
            right; refine ⟨w, hwp, hwa, hww, hwt, rfl, fun w' hw' => hwmax w' (List.mem_append_left [x] hw')⟩
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; omega
      · intro h
        rcases h with ⟨hno, rfl⟩ | ⟨w, hwm, hwa, hww, hwt, rfl, hwmax⟩
        · left
          refine ⟨?_, rfl⟩
          intro w hw hwa hww hwt
          cases List.mem_append.mp hw with
          | inl hwp => exact hno w hwp hwa hww hwt
          | inr hwx =>
            have : w = x := List.mem_singleton.mp hwx
            subst this; omega
        · right
          refine ⟨w, List.mem_append_left [x] hwm, hwa, hww, hwt, rfl, ?_⟩
          intro w' hw' hw'a hw'w hw't
          cases List.mem_append.mp hw' with
          | inl hwp => exact hwmax w' hwp hw'a hw'w hw't
          | inr hwx =>
            have : w' = x := List.mem_singleton.mp hwx
            subst this; omega
    -- Key fact 4: under ChronoConsistent p, characterize LatestPriorWrite p x.addr x.time v
    have hchar_x : ChronoConsistent p →
        ∀ v, LatestPriorWrite p x.addr x.time v ↔
          (match p.getLast? with
           | none => v = 0
           | some last => if last.addr = x.addr then v = last.valAfter else v = 0) := by
      intro hcc_p v
      induction p using listReverseRecOn with
      | hnil =>
        simp only [List.getLast?_nil, LatestPriorWrite]
        constructor
        · intro h
          rcases h with ⟨_, rfl⟩ | ⟨w, hw, _⟩
          · rfl
          · cases hw
        · intro hv; subst hv; left; exact ⟨(fun _ hw => by cases hw), rfl⟩
      | hsnoc p' last _ =>
        simp only [List.getLast?_concat]
        have hsplit_p' := List.pairwise_append.mp hs_p
        have hle_p'last : ∀ y ∈ p', AddrTimeLeProp y last :=
          fun y hy => hsplit_p'.2.2 y hy last List.mem_cons_self
        have hdt_split' := List.pairwise_append.mp hdt_p
        have hne_p'last : ∀ y ∈ p', y.time ≠ last.time :=
          fun y hy => hdt_split'.2.2 y hy last List.mem_cons_self
        have hlast_in : last ∈ p' ++ [last] := List.mem_append_right p' List.mem_cons_self
        by_cases haddr_eq : last.addr = x.addr
        · simp only [haddr_eq, ↓reduceIte]
          have hlast_lt_x : last.time < x.time := by
            rcases hlt_px last hlast_in with h1 | ⟨_, h2⟩ <;> omega
          have hall_le_last : ∀ w ∈ p' ++ [last], w.addr = x.addr → w.time ≤ last.time := by
            intro w hw hwa
            cases List.mem_append.mp hw with
            | inl hwp' =>
              rcases hle_p'last w hwp' with h1 | ⟨_, h2⟩ <;> omega
            | inr hwl =>
              have : w = last := List.mem_singleton.mp hwl
              subst this; exact Nat.le_refl _
          by_cases hlast_w : last.isWrite = true
          · -- Subcase 2a: last is a write at x.addr -> unique latest prior write!
            have hlpw_last : LatestPriorWrite (p' ++ [last]) x.addr x.time last.valAfter := by
              right
              exact ⟨last, hlast_in, haddr_eq, hlast_w, hlast_lt_x, rfl,
                fun w' hw' hw'a _ _ => hall_le_last w' hw' hw'a⟩
            constructor
            · intro hv; exact latestPriorWrite_unique hdt_p hv hlpw_last
            · intro hv; subst hv; exact hlpw_last
          · -- Subcase 2b: last is a read at x.addr -> same prior writes as for last!
            have hlast_rf : last.isWrite = false := by cases hw : last.isWrite <;> simp_all
            have ⟨hlast_lpw, hlast_read⟩ := hcc_p last hlast_in
            have hlast_val : last.valAfter = last.valBefore := hlast_read hlast_rf
            have hsame_writes : ∀ w ∈ p' ++ [last], w.addr = x.addr → w.isWrite = true →
                (w.time < x.time ↔ w.time < last.time) := by
              intro w hw hwa hww
              constructor
              · intro _
                cases List.mem_append.mp hw with
                | inl hwp' =>
                  have hne := hne_p'last w hwp'
                  have hle := hall_le_last w hw hwa
                  omega
                | inr hwl =>
                  have : w = last := List.mem_singleton.mp hwl
                  subst this; simp [hlast_rf] at hww
              · intro hlt; exact Nat.lt_trans hlt hlast_lt_x
            have hlpw_transfer : LatestPriorWrite (p' ++ [last]) x.addr x.time last.valAfter := by
              rw [hlast_val, ← haddr_eq]
              rcases hlast_lpw with ⟨hno, hv0⟩ | ⟨w, hwm, hwa, hww, hwt, hwv, hwmax⟩
              · left
                refine ⟨?_, hv0⟩
                intro w hw hwa hww hwt
                have hwt' := (hsame_writes w hw (hwa.trans haddr_eq) hww).mp hwt
                exact hno w hw hwa hww hwt'
              · right
                refine ⟨w, hwm, hwa, hww, Nat.lt_trans hwt hlast_lt_x, hwv, ?_⟩
                intro w' hw' hw'a hw'w hw't
                have hw't' := (hsame_writes w' hw' (hw'a.trans haddr_eq) hw'w).mp hw't
                exact hwmax w' hw' hw'a hw'w hw't'
            constructor
            · intro hv; exact latestPriorWrite_unique hdt_p hv hlpw_transfer
            · intro hv; subst hv; exact hlpw_transfer
        · -- Case 1: last.addr ≠ x.addr -> NO access in p' ++ [last] has addr = x.addr!
          simp only [haddr_eq, ↓reduceIte]
          have hlast_addr_lt : last.addr < x.addr := by
            rcases hlt_px last hlast_in with h1 | ⟨h1a, _⟩
            · exact h1
            · exact False.elim (haddr_eq h1a)
          have hno_addr : ∀ w ∈ p' ++ [last], w.addr ≠ x.addr := by
            intro w hw hwa
            cases List.mem_append.mp hw with
            | inl hwp' =>
              rcases hle_p'last w hwp' with h1 | ⟨h1a, _⟩ <;> omega
            | inr hwl =>
              have : w = last := List.mem_singleton.mp hwl
              subst this; omega
          constructor
          · intro hv
            rcases hv with ⟨_, rfl⟩ | ⟨w, hwm, hwa, _⟩
            · rfl
            · exact False.elim (hno_addr w hwm hwa)
          · intro hv; subst hv
            left
            exact ⟨fun w hw hwa _ _ => hno_addr w hw hwa, rfl⟩
    -- Put everything together with adjListConsistent_append_singleton!
    rw [adjListConsistent_append_singleton]
    constructor
    · intro hcc
      have hcc_p : ChronoConsistent p := by
        intro a ha
        have ⟨h1, h2⟩ := hcc a (List.mem_append_left [x] ha)
        exact ⟨(hlpw_p a ha _).mp h1, h2⟩
      have hadj_p : AdjListConsistent none p := (ih hs_p hdt_p).mp hcc_p
      have ⟨hx1, hx2⟩ := hcc x (List.mem_append_right p List.mem_cons_self)
      have hx_char := (hchar_x hcc_p x.valBefore).mp ((hlpw_x _).mp hx1)
      refine ⟨hadj_p, ?_, hx2⟩
      cases hp : p.getLast? with
      | none => rw [hp] at hx_char; exact hx_char
      | some last => rw [hp] at hx_char; exact hx_char
    · intro ⟨hadj_p, hxadj, hxread⟩
      have hcc_p : ChronoConsistent p := (ih hs_p hdt_p).mpr hadj_p
      intro a ha
      cases List.mem_append.mp ha with
      | inl hap =>
        have ⟨h1, h2⟩ := hcc_p a hap
        exact ⟨(hlpw_p a hap _).mpr h1, h2⟩
      | inr hax =>
        have haeq : a = x := List.mem_singleton.mp hax
        subst haeq
        refine ⟨(hlpw_x _).mpr ((hchar_x hcc_p a.valBefore).mpr ?_), hxread⟩
        cases hp : p.getLast? with
        | none => rw [hp] at hxadj; exact hxadj
        | some last => rw [hp] at hxadj; exact hxadj

/-- **PILLAR 1A MAIN THEOREM (`theorem_ram_mem_consistency_iff_sorted_adjacent`, `[机证]`)**:
    Exact Gurevich–Shelah / ATG `§9.1` memory-verification equivalence (ZERO axioms!):
    For EVERY RAM execution trace `tr` with distinct timestamps:
      1. `ChronoConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr)`.
      2. For ANY sorted permutation `sortedTr` of `tr` (including the output of Batcher's
         bitonic sorting network!), `sortedTr = sortByAddrTime tr` and
         `ChronoConsistent tr ↔ SortedAdjacentConsistent tr sortedTr`.
      3. When `tr` is chronologically ordered (`ChronoOrdered tr`), all three coincide:
         `OperationalRamConsistent tr ↔ ChronoConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr)`. -/
theorem theorem_ram_mem_consistency_iff_sorted_adjacent
    (tr : List MemAccess) (hdt : DistinctTimes tr) :
    (ChronoConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr)) ∧
    (∀ sortedTr, List.Perm tr sortedTr → SortedAddrTime sortedTr →
      sortedTr = sortByAddrTime tr ∧
      (ChronoConsistent tr ↔ SortedAdjacentConsistent tr sortedTr)) ∧
    (ChronoOrdered tr →
      (OperationalRamConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr))) := by
  have hperm := sortByAddrTime_perm tr
  have hsorted := sortByAddrTime_sorted tr
  have hdt_s := distinctTimes_perm hperm hdt
  have hiff_main : ChronoConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr) := by
    rw [chronoConsistent_perm hperm, sorted_chronoConsistent_iff_adj hsorted hdt_s]
    simp only [SortedAdjacentConsistent, hperm, hsorted, true_and]
  refine ⟨hiff_main, ?_, ?_⟩
  · intro sortedTr hp hs
    have heq : sortedTr = sortByAddrTime tr :=
      sortedAddrTime_unique (hp.symm.trans hperm) (distinctTimes_perm hp hdt) hs hsorted
    exact ⟨heq, heq ▸ hiff_main⟩
  · intro hord
    exact (chronoConsistent_iff_operational hord).symm.trans hiff_main

end Pillar1ARamMemoryEquiv

/-! ## PILLAR 1B (`atg_main.tex §9.1`, Batcher Bitonic Sorting Network):
    Concrete Comparator Network, Exact `O(N log^2(2N))` Count, and Verified 0-1 Principle Correctness -/

section Pillar1BBatcherSortNet

/-- A single compare-exchange wire comparator between indices `i < j` with direction `asc`. -/
structure Comparator where
  i   : Nat
  j   : Nat
  asc : Bool
deriving DecidableEq, Repr

/-- Shift a comparator's wire indices by `off`. -/
def shiftComp (off : Nat) (c : Comparator) : Comparator :=
  ⟨c.i + off, c.j + off, c.asc⟩

/-- Shift an entire comparator network by `off`. -/
def shiftNet (off : Nat) (net : List Comparator) : List Comparator :=
  net.map (shiftComp off)

/-- Bitonic split layer on `2 * half` wires: compares `(i, i + half)` for `i = 0 .. half - 1`. -/
def bitonicSplitNet (half : Nat) (asc : Bool) : List Comparator :=
  (List.range half).map (fun i => ⟨i, i + half, asc⟩)

/-- Batcher bitonic merge network on `2^k` wires (`atg_main.tex` §9.1, Batcher pp. 309–310). -/
def bitonicMergeNet : Nat → Bool → List Comparator
  | 0, _ => []
  | k + 1, asc =>
      bitonicSplitNet (2 ^ k) asc ++
      bitonicMergeNet k asc ++
      shiftNet (2 ^ k) (bitonicMergeNet k asc)

/-- Batcher bitonic sorting network on `2^k` wires. -/
def bitonicSortNetDir : Nat → Bool → List Comparator
  | 0, _ => []
  | k + 1, asc =>
      bitonicSortNetDir k true ++
      shiftNet (2 ^ k) (bitonicSortNetDir k false) ++
      bitonicMergeNet (k + 1) asc

/-- Canonical ascending Batcher bitonic sorting network on `2^k` wires. -/
def bitonicSortNet (k : Nat) : List Comparator :=
  bitonicSortNetDir k true

/-- Exact Batcher merge comparator count: `batcherMergeCount k = k * 2^(k-1)`. -/
def batcherMergeCount : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ k + 2 * batcherMergeCount k

/-- Exact Batcher sort comparator count: `batcherSortCount k = 2^k * k * (k + 1) / 4`. -/
def batcherSortCount : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * batcherSortCount k + batcherMergeCount (k + 1)

theorem bitonicSplitNet_length (half : Nat) (asc : Bool) :
    (bitonicSplitNet half asc).length = half := by
  simp [bitonicSplitNet]

theorem bitonicMergeNet_length (k : Nat) (asc : Bool) :
    (bitonicMergeNet k asc).length = batcherMergeCount k := by
  induction k generalizing asc with
  | zero => rfl
  | succ k ih =>
    simp only [bitonicMergeNet, batcherMergeCount, List.length_append, shiftNet, List.length_map,
      bitonicSplitNet_length, ih]
    omega

theorem bitonicSortNetDir_length (k : Nat) (asc : Bool) :
    (bitonicSortNetDir k asc).length = batcherSortCount k := by
  induction k generalizing asc with
  | zero => rfl
  | succ k ih =>
    simp only [bitonicSortNetDir, batcherSortCount, List.length_append, shiftNet, List.length_map,
      bitonicMergeNet_length, ih]
    omega

theorem bitonicSortNet_length (k : Nat) :
    (bitonicSortNet k).length = batcherSortCount k :=
  bitonicSortNetDir_length k true

/-- Exact closed form for Batcher merge comparators: `2 * batcherMergeCount k = k * 2^k`. -/
theorem batcherMergeCount_exact (k : Nat) :
    2 * batcherMergeCount k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [batcherMergeCount, Nat.pow_succ]
    have h1 : 2 * (2 ^ k + 2 * batcherMergeCount k) = 2 ^ k * 2 + 2 * (2 * batcherMergeCount k) := by
      omega
    rw [h1, ih, Nat.add_mul, Nat.one_mul]
    have h2 : k * (2 ^ k * 2) = 2 * (k * 2 ^ k) := by
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    omega

/-- Exact closed form for Batcher sort comparators: `4 * batcherSortCount k = 2^k * k * (k + 1)`. -/
theorem batcherSortCount_exact (k : Nat) :
    4 * batcherSortCount k = 2 ^ k * k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [batcherSortCount]
    have h1 : 4 * (2 * batcherSortCount k + batcherMergeCount (k + 1)) =
              2 * (4 * batcherSortCount k) + 2 * (2 * batcherMergeCount (k + 1)) := by omega
    rw [h1, ih, batcherMergeCount_exact (k + 1)]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have e1 : 2 * (2 ^ k * k * (k + 1)) = 2 * 2 ^ k * (k * (k + 1)) := by
      rw [Nat.mul_assoc (2 ^ k) k (k + 1), ← Nat.mul_assoc 2 (2 ^ k)]
    have e2 : 2 * ((k + 1) * (2 * 2 ^ k)) = 2 * 2 ^ k * (2 * (k + 1)) := by
      rw [Nat.mul_comm (k + 1) (2 * 2 ^ k), ← Nat.mul_assoc,
          Nat.mul_comm 2 (2 * 2 ^ k), Nat.mul_assoc (2 * 2 ^ k)]
    have e3 : 2 * 2 ^ k * (k + 1) * (k + 1 + 1) = 2 * 2 ^ k * ((k + 1) * (k + 2)) := by
      rw [Nat.mul_assoc]
    have e4 : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by
      rw [← Nat.add_mul, Nat.mul_comm]
    rw [e1, e2, e3, ← Nat.mul_add, e4]

/-- Power-of-2 padding exponent `nextPow2Exp T := Nat.log2 T + 1` satisfies `T < 2^k ≤ 2 * T`
    and `batcherSortCount k ≤ T * (Nat.log2 (2 * T) + 1)^2` for all `T ≥ 1`. -/
def nextPow2Exp (T : Nat) : Nat := Nat.log2 T + 1

theorem pow2_le_of_log2 {T : Nat} (hT : 1 ≤ T) : 2 ^ Nat.log2 T ≤ T :=
  (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

theorem lt_pow2_nextPow2Exp (T : Nat) : T < 2 ^ nextPow2Exp T := by
  simp only [nextPow2Exp]
  cases T with
  | zero => simp
  | succ m =>
    have h := (Nat.log2_lt (by omega : m + 1 ≠ 0)).mp (Nat.lt_succ_self (Nat.log2 (m + 1)))
    exact h

theorem pow2_nextPow2Exp_le_two_mul {T : Nat} (hT : 1 ≤ T) :
    2 ^ nextPow2Exp T ≤ 2 * T := by
  simp only [nextPow2Exp, Nat.pow_succ]
  have h := pow2_le_of_log2 hT
  omega

theorem nextPow2Exp_le_log2_two_mul {T : Nat} (hT : 1 ≤ T) :
    nextPow2Exp T ≤ Nat.log2 (2 * T) := by
  simp only [nextPow2Exp]
  have h1 : 2 ^ (Nat.log2 T + 1) ≤ 2 * T := by
    rw [Nat.pow_succ]
    have := pow2_le_of_log2 hT
    omega
  exact (Nat.le_log2 (by omega)).mpr h1

/-- Explicit `O(T * (log2(2T) + 1)^2)` comparator bound for Batcher bitonic sorting on `2^(nextPow2Exp T)` wires. -/
theorem batcherSortCount_O_T_log2_sq {T : Nat} (hT : 1 ≤ T) :
    batcherSortCount (nextPow2Exp T) ≤ T * (Nat.log2 (2 * T) + 1) ^ 2 := by
  have h4 := batcherSortCount_exact (nextPow2Exp T)
  have hN := pow2_nextPow2Exp_le_two_mul hT
  have hk := nextPow2Exp_le_log2_two_mul hT
  let L := Nat.log2 (2 * T) + 1
  have hk1 : nextPow2Exp T ≤ L := by omega
  have hk2 : nextPow2Exp T + 1 ≤ L := by omega
  have hmul1 : nextPow2Exp T * (nextPow2Exp T + 1) ≤ L * L :=
    Nat.mul_le_mul hk1 hk2
  have hmul2 : 2 ^ nextPow2Exp T * (nextPow2Exp T * (nextPow2Exp T + 1)) ≤ (2 * T) * (L * L) :=
    Nat.mul_le_mul hN hmul1
  rw [← Nat.mul_assoc] at hmul2
  rw [← h4] at hmul2
  have hsq : L ^ 2 = L * L := by simp [Nat.pow_succ, Nat.pow_zero]
  rw [hsq]
  have hassoc : 2 * T * (L * L) = 2 * (T * (L * L)) := Nat.mul_assoc 2 T (L * L)
  omega

/-- Every comparator in `bitonicSortNet k` has strictly valid wire indices `c.i < c.j < 2^k`. -/
def ValidComp (n : Nat) (c : Comparator) : Prop := c.i < c.j ∧ c.j < n

theorem bitonicSplitNet_valid (half : Nat) (asc : Bool) :
    ∀ c ∈ bitonicSplitNet half asc, ValidComp (2 * half) c := by
  intro c hc
  simp only [bitonicSplitNet, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨i, hi, rfl⟩
  simp only [ValidComp]
  exact ⟨by omega, by omega⟩

theorem shiftNet_valid {n off : Nat} {net : List Comparator}
    (h : ∀ c ∈ net, ValidComp n c) :
    ∀ c ∈ shiftNet off net, ValidComp (off + n) c := by
  intro c hc
  simp only [shiftNet, List.mem_map] at hc
  rcases hc with ⟨c0, hc0, rfl⟩
  have ⟨h1, h2⟩ := h c0 hc0
  exact ⟨by simp [shiftComp]; omega, by simp [shiftComp]; omega⟩

theorem bitonicMergeNet_valid (k : Nat) (asc : Bool) :
    ∀ c ∈ bitonicMergeNet k asc, ValidComp (2 ^ k) c := by
  induction k generalizing asc with
  | zero => intro c hc; cases hc
  | succ k ih =>
    intro c hc
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [bitonicMergeNet, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · have ⟨h1, h2⟩ := bitonicSplitNet_valid (2 ^ k) asc c hc
      exact ⟨h1, by omega⟩
    · have ⟨h1, h2⟩ := ih asc c hc
      exact ⟨h1, by omega⟩
    · have ⟨h1, h2⟩ := shiftNet_valid (off := 2 ^ k) (ih asc) c hc
      exact ⟨h1, by omega⟩

theorem bitonicSortNetDir_valid (k : Nat) (asc : Bool) :
    ∀ c ∈ bitonicSortNetDir k asc, ValidComp (2 ^ k) c := by
  induction k generalizing asc with
  | zero => intro c hc; cases hc
  | succ k ih =>
    intro c hc
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [bitonicSortNetDir, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · have ⟨h1, h2⟩ := ih true c hc
      exact ⟨h1, by omega⟩
    · have ⟨h1, h2⟩ := shiftNet_valid (off := 2 ^ k) (ih false) c hc
      exact ⟨h1, by omega⟩
    · exact bitonicMergeNet_valid (k + 1) asc c hc

/-- Apply one comparator `c` under decidable order `le` to list `xs`. -/
def applyComp {α : Type} (le : α → α → Bool) (c : Comparator) (xs : List α) : List α :=
  if hi : c.i < xs.length then
    if hj : c.j < xs.length then
      let x := xs[c.i]
      let y := xs[c.j]
      let ok := if c.asc then le x y else le y x
      if ok then xs else (xs.set c.i y).set c.j x
    else xs
  else xs

/-- Execute a list of comparators sequentially. -/
def runCompNet {α : Type} (le : α → α → Bool) (net : List Comparator) (xs : List α) : List α :=
  net.foldl (fun acc c => applyComp le c acc) xs

theorem applyComp_length {α : Type} (le : α → α → Bool) (c : Comparator) (xs : List α) :
    (applyComp le c xs).length = xs.length := by
  simp only [applyComp]
  split
  · split
    · cases c.asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp
    · rfl
  · rfl

theorem runCompNet_length {α : Type} (le : α → α → Bool) (net : List Comparator) (xs : List α) :
    (runCompNet le net xs).length = xs.length := by
  induction net generalizing xs with
  | nil => rfl
  | cons c rest ih =>
    change (runCompNet le rest (applyComp le c xs)).length = xs.length
    rw [ih, applyComp_length]

theorem runCompNet_append {α : Type} (le : α → α → Bool)
    (n1 n2 : List Comparator) (xs : List α) :
    runCompNet le (n1 ++ n2) xs = runCompNet le n2 (runCompNet le n1 xs) := by
  simp [runCompNet, List.foldl_append]

private theorem perm_swap_head {α : Type} (a : α) (rest : List α) {j : Nat} (hj : j < rest.length) :
    List.Perm (a :: rest) (rest[j]'hj :: rest.set j a) := by
  induction rest generalizing j a with
  | nil => simp at hj
  | cons b tl ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero]
      exact List.Perm.swap b a tl
    | succ k =>
      simp only [List.getElem_cons_succ, List.set_cons_succ]
      have hk : k < tl.length := by simp at hj; omega
      have h1 := ih a hk
      exact List.Perm.trans (List.Perm.swap b a tl)
        (List.Perm.trans (List.Perm.cons b h1) (List.Perm.swap (tl[k]'hk) b (tl.set k a)))

/-- Swapping two distinct indices `i < j < xs.length` preserves `List.Perm`. -/
theorem perm_swap_indices {α : Type} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    List.Perm xs ((xs.set i xs[j]).set j xs[i]) := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ]
        have hj' : j' < rest.length := by simp at hj; omega
        exact perm_swap_head a rest hj'
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ, List.set_cons_succ]
        have hj' : j' < rest.length := by simp at hj; omega
        exact List.Perm.cons a (ih (by omega) hj')

theorem applyComp_perm {α : Type} (le : α → α → Bool) (c : Comparator) (xs : List α)
    (hvalid : ValidComp xs.length c) :
    List.Perm xs (applyComp le c xs) := by
  simp only [applyComp]
  have hi : c.i < xs.length := Nat.lt_trans hvalid.1 hvalid.2
  have hj : c.j < xs.length := hvalid.2
  rw [dif_pos hi, dif_pos hj]
  cases c.asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
  · exact List.Perm.refl xs
  · exact perm_swap_indices xs hvalid.1 hj
  · exact List.Perm.refl xs
  · exact perm_swap_indices xs hvalid.1 hj

theorem runCompNet_perm {α : Type} (le : α → α → Bool) (net : List Comparator) (xs : List α)
    (hvalid : ∀ c ∈ net, ValidComp xs.length c) :
    List.Perm xs (runCompNet le net xs) := by
  induction net generalizing xs with
  | nil => exact List.Perm.refl xs
  | cons c rest ih =>
    simp only [runCompNet, List.foldl_cons]
    have hc : ValidComp xs.length c := hvalid c List.mem_cons_self
    have hp1 := applyComp_perm le c xs hc
    have hrest : ∀ c' ∈ rest, ValidComp (applyComp le c xs).length c' := by
      intro c' hc'
      rw [applyComp_length]
      exact hvalid c' (List.mem_cons_of_mem c hc')
    exact hp1.trans (ih (applyComp le c xs) hrest)

/-- Boolean order `false ≤ true` (`ble a b = !a || b`). -/
def ble (a b : Bool) : Bool := !a || b

/-- Commutation of a comparator with any monotone Boolean threshold `f : α → Bool`
    (the algebraic heart of Knuth's 0-1 Principle). -/
theorem map_applyComp {α : Type} (le : α → α → Bool) (f : α → Bool) (c : Comparator) (xs : List α)
    (htot : ∀ u v, le u v = true ∨ le v u = true)
    (hmono : ∀ u v, le u v = true → ble (f u) (f v) = true)
    (hvalid : ValidComp xs.length c) :
    (applyComp le c xs).map f = applyComp ble c (xs.map f) := by
  have hi : c.i < xs.length := Nat.lt_trans hvalid.1 hvalid.2
  have hj : c.j < xs.length := hvalid.2
  have him : c.i < (xs.map f).length := by simp [hi]
  have hjm : c.j < (xs.map f).length := by simp [hj]
  simp only [applyComp, dif_pos hi, dif_pos hj, dif_pos him, dif_pos hjm, List.getElem_map]
  have hset_same : ∀ (bs : List Bool) (a b : Bool) (h1 : c.i < bs.length) (h2 : c.j < bs.length),
      bs[c.i]'h1 = a → bs[c.j]'h2 = b → a = b →
      (bs.set c.i b).set c.j a = bs := by
    intro bs a b h1 h2 ha hb hab
    subst hab
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    by_cases hkj : c.j = k
    · subst hkj; simp [hb]
    · by_cases hki : c.i = k
      · subst hki; simp [hkj, ha]
      · simp [hkj, hki]
  cases hc : c.asc
  · -- asc = false
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlyx : le xs[c.j] xs[c.i] = true
    · have hbyx := hmono _ _ hlyx
      simp only [hlyx, hbyx, ↓reduceIte]
    · have hlxy : le xs[c.i] xs[c.j] = true := by
        cases htot xs[c.i] xs[c.j] with
        | inl h => exact h
        | inr h => exact False.elim (hlyx h)
      have hbxy := hmono _ _ hlxy
      simp only [hlyx, Bool.false_eq_true, ↓reduceIte, List.map_set]
      by_cases hbyx : ble (f xs[c.j]) (f xs[c.i]) = true
      · simp only [hbyx, ↓reduceIte]
        have hfeq : f xs[c.i] = f xs[c.j] := by
          cases hfi : f xs[c.i] <;> cases hfj : f xs[c.j] <;> simp_all [ble]
        exact hset_same (xs.map f) (f xs[c.i]) (f xs[c.j]) him hjm (by simp) (by simp) hfeq
      · simp only [hbyx, Bool.false_eq_true, ↓reduceIte]
  · -- asc = true
    simp only [↓reduceIte]
    by_cases hlxy : le xs[c.i] xs[c.j] = true
    · have hbxy := hmono _ _ hlxy
      simp only [hlxy, hbxy, ↓reduceIte]
    · have hlyx : le xs[c.j] xs[c.i] = true := by
        cases htot xs[c.i] xs[c.j] with
        | inl h => exact False.elim (hlxy h)
        | inr h => exact h
      have hbyx := hmono _ _ hlyx
      simp only [hlxy, Bool.false_eq_true, ↓reduceIte, List.map_set]
      by_cases hbxy : ble (f xs[c.i]) (f xs[c.j]) = true
      · simp only [hbxy, ↓reduceIte]
        have hfeq : f xs[c.i] = f xs[c.j] := by
          cases hfi : f xs[c.i] <;> cases hfj : f xs[c.j] <;> simp_all [ble]
        exact hset_same (xs.map f) (f xs[c.i]) (f xs[c.j]) him hjm (by simp) (by simp) hfeq
      · simp only [hbxy, Bool.false_eq_true, ↓reduceIte]

theorem map_runCompNet {α : Type} (le : α → α → Bool) (f : α → Bool)
    (net : List Comparator) (xs : List α)
    (htot : ∀ u v, le u v = true ∨ le v u = true)
    (hmono : ∀ u v, le u v = true → ble (f u) (f v) = true)
    (hvalid : ∀ c ∈ net, ValidComp xs.length c) :
    (runCompNet le net xs).map f = runCompNet ble net (xs.map f) := by
  induction net generalizing xs with
  | nil => rfl
  | cons c rest ih =>
    change (runCompNet le rest (applyComp le c xs)).map f =
           runCompNet ble rest (applyComp ble c (xs.map f))
    have hc := hvalid c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, ValidComp (applyComp le c xs).length c' := by
      intro c' hc'; rw [applyComp_length]; exact hvalid c' (List.mem_cons_of_mem c hc')
    rw [ih (applyComp le c xs) hrest, map_applyComp le f c xs htot hmono hc]

/-- **0-1 Principle (`theorem_zero_one_principle`, `[机证]`)**:
    For any comparator network `net` valid on `N` wires and any decidable total preorder `le`,
    if `net` sorts every `Bool` list of length `N`, then `net` sorts EVERY list of length `N`! -/
theorem theorem_zero_one_principle {α : Type} (le : α → α → Bool) (net : List Comparator) (N : Nat)
    (hrefl : ∀ x, le x x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htot : ∀ x y, le x y = true ∨ le y x = true)
    (hvalid : ∀ c ∈ net, ValidComp N c)
    (hbool : ∀ bs : List Bool, bs.length = N →
      (runCompNet ble net bs).Pairwise (fun a b => ble a b = true)) :
    ∀ xs : List α, xs.length = N →
      (runCompNet le net xs).Pairwise (fun a b => le a b = true) := by
  intro xs hlen
  have hval_xs : ∀ c ∈ net, ValidComp xs.length c := by rw [hlen]; exact hvalid
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  let x := (runCompNet le net xs)[i]
  let f : α → Bool := fun z => le x z
  have hmono : ∀ u v, le u v = true → ble (f u) (f v) = true := by
    intro u v huv
    simp only [ble, f]
    cases hxu : le x u with
    | false => rfl
    | true => simp [htrans x u v hxu huv]
  have hmap := map_runCompNet le f net xs htot hmono hval_xs
  have hbp := hbool (xs.map f) (by simp [hlen])
  rw [← hmap, List.pairwise_iff_getElem] at hbp
  have him : i < ((runCompNet le net xs).map f).length := by simp [hi]
  have hjm : j < ((runCompNet le net xs).map f).length := by simp [hj]
  have hpair := hbp i j him hjm hij
  simp only [List.getElem_map, f, ble] at hpair
  rw [hrefl x] at hpair
  simpa using hpair

/-- Shifted comparator network operates strictly on the slice `mid` in `pref ++ mid ++ suff`. -/
theorem applyComp_shift_slice {α : Type} (le : α → α → Bool)
    (pref mid suff : List α) (c : Comparator) (hvalid : ValidComp mid.length c) :
    applyComp le (shiftComp pref.length c) (pref ++ mid ++ suff) =
    pref ++ applyComp le c mid ++ suff := by
  have hi : c.i < mid.length := Nat.lt_trans hvalid.1 hvalid.2
  have hj : c.j < mid.length := hvalid.2
  have hi_pm : c.i + pref.length < (pref ++ mid).length := by simp [List.length_append]; omega
  have hj_pm : c.j + pref.length < (pref ++ mid).length := by simp [List.length_append]; omega
  have hi_tot : c.i + pref.length < (pref ++ mid ++ suff).length := by
    simp [List.length_append]; omega
  have hj_tot : c.j + pref.length < (pref ++ mid ++ suff).length := by
    simp [List.length_append]; omega
  have hget_i : (pref ++ mid ++ suff)[c.i + pref.length]'hi_tot = mid[c.i]'hi := by
    rw [List.getElem_append_left hi_pm, List.getElem_append_right (by omega)]
    have heq : c.i + pref.length - pref.length = c.i := by omega
    simp [heq]
  have hget_j : (pref ++ mid ++ suff)[c.j + pref.length]'hj_tot = mid[c.j]'hj := by
    rw [List.getElem_append_left hj_pm, List.getElem_append_right (by omega)]
    have heq : c.j + pref.length - pref.length = c.j := by omega
    simp [heq]
  have hset_mid : ∀ (l : List α) (idx : Nat) (v : α),
      idx < l.length →
      (pref ++ l ++ suff).set (idx + pref.length) v = pref ++ l.set idx v ++ suff := by
    intro l idx v hidx
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    by_cases hkeq : idx + pref.length = k
    · subst hkeq
      rw [List.getElem_set_self]
      rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega)]
      have heq : idx + pref.length - pref.length = idx := by omega
      simp [heq]
    · rw [List.getElem_set_ne hkeq]
      by_cases hk_pref : k < pref.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk_pref,
            List.getElem_append_left (by simp; omega), List.getElem_append_left hk_pref]
      · by_cases hk_pm : k < pref.length + l.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
              List.getElem_set_ne (by omega)]
        · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp
  simp only [applyComp, shiftComp, dif_pos hi, dif_pos hj, dif_pos hi_tot, dif_pos hj_tot,
    hget_i, hget_j]
  cases c.asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
  · rfl
  · rw [hset_mid mid c.i mid[c.j] hi, hset_mid (mid.set c.i mid[c.j]) c.j mid[c.i] (by simp [hj])]
  · rfl
  · rw [hset_mid mid c.i mid[c.j] hi, hset_mid (mid.set c.i mid[c.j]) c.j mid[c.i] (by simp [hj])]

theorem runCompNet_shift_slice {α : Type} (le : α → α → Bool)
    (pref mid suff : List α) (net : List Comparator)
    (hvalid : ∀ c ∈ net, ValidComp mid.length c) :
    runCompNet le (shiftNet pref.length net) (pref ++ mid ++ suff) =
    pref ++ runCompNet le net mid ++ suff := by
  induction net generalizing mid with
  | nil => rfl
  | cons c rest ih =>
    change runCompNet le (shiftNet pref.length rest) (applyComp le (shiftComp pref.length c) (pref ++ mid ++ suff)) =
           pref ++ runCompNet le rest (applyComp le c mid) ++ suff
    have hc := hvalid c List.mem_cons_self
    rw [applyComp_shift_slice le pref mid suff c hc]
    have hrest : ∀ c' ∈ rest, ValidComp (applyComp le c mid).length c' := by
      intro c' hc'; rw [applyComp_length]; exact hvalid c' (List.mem_cons_of_mem c hc')
    exact ih (applyComp le c mid) hrest

theorem runCompNet_prefix_slice {α : Type} (le : α → α → Bool)
    (mid suff : List α) (net : List Comparator)
    (hvalid : ∀ c ∈ net, ValidComp mid.length c) :
    runCompNet le net (mid ++ suff) = runCompNet le net mid ++ suff := by
  have hshift_zero : ∀ ns : List Comparator, shiftNet 0 ns = ns := by
    intro ns
    induction ns with
    | nil => rfl
    | cons c rest ih =>
      simp only [shiftNet, List.map_cons] at ih ⊢
      cases c; simp [shiftComp, ih]
  have h := runCompNet_shift_slice le [] mid suff net hvalid
  simp only [List.length_nil, List.nil_append, hshift_zero] at h
  exact h

/-- Explicit characterization of `bitonicSplitNet half asc` on `Bool` lists `lo ++ hi` (`lo.length = hi.length = half`):
    produces `lo' ++ hi'` where `lo'[i] = min/max` and `hi'[i] = max/min` pointwise! -/
theorem runCompNet_bitonicSplit_bool (half : Nat) (asc : Bool) (lo hi : List Bool)
    (hlo : lo.length = half) (hhi : hi.length = half) :
    runCompNet ble (bitonicSplitNet half asc) (lo ++ hi) =
    (List.ofFn (fun i : Fin half =>
      if asc then (lo[i.val]'(by omega) && hi[i.val]'(by omega))
      else (lo[i.val]'(by omega) || hi[i.val]'(by omega)))) ++
    (List.ofFn (fun i : Fin half =>
      if asc then (lo[i.val]'(by omega) || hi[i.val]'(by omega))
      else (lo[i.val]'(by omega) && hi[i.val]'(by omega)))) := by
  have hlen_m : ∀ m, (runCompNet ble ((List.range m).map (fun i => ⟨i, i + half, asc⟩)) (lo ++ hi)).length = half + half := by
    intro m; rw [runCompNet_length, List.length_append, hlo, hhi]
  have hgen : ∀ m, m ≤ half →
      let ys := runCompNet ble ((List.range m).map (fun i => ⟨i, i + half, asc⟩)) (lo ++ hi)
      (∀ idx (hidx : idx < half),
        ys[idx]'(by rw [hlen_m m]; omega) =
          if idx < m then
            (if asc then (lo[idx]'(by omega) && hi[idx]'(by omega))
             else (lo[idx]'(by omega) || hi[idx]'(by omega)))
          else lo[idx]'(by omega)) ∧
      (∀ idx (hidx : idx < half),
        ys[idx + half]'(by rw [hlen_m m]; omega) =
          if idx < m then
            (if asc then (lo[idx]'(by omega) || hi[idx]'(by omega))
             else (lo[idx]'(by omega) && hi[idx]'(by omega)))
          else hi[idx]'(by omega)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · intro idx hidx
        simp only [runCompNet, List.range_zero, List.map_nil, List.foldl_nil,
          Nat.not_lt_zero, ↓reduceIte, List.getElem_append_left (by omega : idx < lo.length)]
      · intro idx hidx
        simp only [runCompNet, List.range_zero, List.map_nil, List.foldl_nil,
          Nat.not_lt_zero, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        have heq : idx + half - lo.length = idx := by omega
        simp [heq]
    | succ m ih =>
      intro hm
      have ⟨hget_lo, hget_hi⟩ := ih (by omega)
      let prev := runCompNet ble ((List.range m).map (fun i => ⟨i, i + half, asc⟩)) (lo ++ hi)
      have hplen : prev.length = half + half := hlen_m m
      have hm_lt : m < half := by omega
      have h1 : m < prev.length := by omega
      have h2 : m + half < prev.length := by omega
      have hp_m : prev[m]'h1 = lo[m]'(by omega) := by
        have := hget_lo m hm_lt; simp [Nat.lt_irrefl] at this; exact this
      have hp_mh : prev[m + half]'h2 = hi[m]'(by omega) := by
        have := hget_hi m hm_lt; simp [Nat.lt_irrefl] at this; exact this
      have hstep_eq :
          runCompNet ble ((List.range (m + 1)).map (fun i => ⟨i, i + half, asc⟩)) (lo ++ hi) =
          applyComp ble ⟨m, m + half, asc⟩ prev := by
        rw [List.range_succ, List.map_append, List.map_singleton, runCompNet_append]
        rfl
      refine ⟨?_, ?_⟩
      · intro idx hidx
        simp only [hstep_eq, applyComp, dif_pos h1, dif_pos h2, hp_m, hp_mh]
        by_cases hidx_m : idx = m
        · subst hidx_m
          simp only [Nat.lt_succ_self, ↓reduceIte]
          cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
          · rename_i hcond
            rw [hp_m]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
          · rename_i hcond
            rw [List.getElem_set_ne (by omega), List.getElem_set_self]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
          · rename_i hcond
            rw [hp_m]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
          · rename_i hcond
            rw [List.getElem_set_ne (by omega), List.getElem_set_self]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
        · have hlt_iff : (idx < m + 1) ↔ (idx < m) := by omega
          simp only [hlt_iff]
          rw [← hget_lo idx hidx]
          cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
          · rfl
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          · rfl
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      · intro idx hidx
        simp only [hstep_eq, applyComp, dif_pos h1, dif_pos h2, hp_m, hp_mh]
        by_cases hidx_m : idx = m
        · subst hidx_m
          simp only [Nat.lt_succ_self, ↓reduceIte]
          cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
          · rename_i hcond
            rw [hp_mh]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
          · rename_i hcond
            rw [List.getElem_set_self]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
          · rename_i hcond
            rw [hp_mh]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
          · rename_i hcond
            rw [List.getElem_set_self]
            cases ha : lo[idx]'(by omega) <;> cases hb : hi[idx]'(by omega) <;> simp_all [ble]
        · have hlt_iff : (idx < m + 1) ↔ (idx < m) := by omega
          simp only [hlt_iff]
          rw [← hget_hi idx hidx]
          cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
          · rfl
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          · rfl
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have ⟨hlo_g, hhi_g⟩ := hgen half (Nat.le_refl half)
  have hlen_tot := hlen_m half
  apply List.ext_getElem
  · simp [bitonicSplitNet, hlen_tot]
  · intro idx h1 h2
    have hidx_tot : idx < half + half := by
      simp only [bitonicSplitNet] at h1
      rw [hlen_tot] at h1; exact h1
    by_cases hlt : idx < half
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      have h := hlo_g idx hlt
      simp only [hlt, ↓reduceIte] at h
      exact h
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hidx' : idx - half < half := by omega
      have h := hhi_g (idx - half) hidx'
      simp only [hidx', ↓reduceIte] at h
      have heq : idx - half + half = idx := by omega
      simpa [heq] using h

/-- Boolean sorted predicates (`false* ++ true*` for asc, `true* ++ false*` for desc). -/
def BoolSorted (asc : Bool) (bs : List Bool) : Prop :=
  if asc then bs.Pairwise (fun a b => ble a b = true)
  else bs.Pairwise (fun a b => ble b a = true)

/-- Concrete block characterization of Boolean bitonic sequences:
    either `false^a ++ true^b ++ false^c` or `true^a ++ false^b ++ true^c`. -/
def BoolBitonic (bs : List Bool) : Prop :=
  ∃ a b : Nat, a + b ≤ bs.length ∧
    ((∀ i (hi : i < bs.length), bs[i] = decide (a ≤ i ∧ i < a + b)) ∨
     (∀ i (hi : i < bs.length), bs[i] = !(decide (a ≤ i ∧ i < a + b))))

theorem boolSorted_iff_getElem (asc : Bool) (bs : List Bool) :
    BoolSorted asc bs ↔
    (∀ i j (hi : i < bs.length) (hj : j < bs.length), i < j →
      if asc then (bs[i] = true → bs[j] = true)
      else (bs[j] = true → bs[i] = true)) := by
  simp only [BoolSorted]
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_iff_getElem]
    constructor <;> intro h i j hi hj hij
    · intro hbj; have := h i j hi hj hij; cases hbi : bs[i] <;> simp_all [ble]
    · cases hbj : bs[j]
      · simp [ble]
      · simp [ble, h i j hi hj hij hbj]
  · simp only [↓reduceIte, List.pairwise_iff_getElem]
    constructor <;> intro h i j hi hj hij
    · intro hbi; have := h i j hi hj hij; cases hbj : bs[j] <;> simp_all [ble]
    · cases hbi : bs[i]
      · simp [ble]
      · simp [ble, h i j hi hj hij hbi]

theorem boolBitonic_of_sorted_append (lo hi : List Bool)
    (hlo : BoolSorted true lo) (hhi : BoolSorted false hi) :
    BoolBitonic (lo ++ hi) := by
  -- Find first true in lo (a) and count of trues in lo + hi (b)
  have hsorted_asc : ∀ l : List Bool, BoolSorted true l →
      ∃ k, k ≤ l.length ∧ ∀ i (hi : i < l.length), l[i] = decide (k ≤ i) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, Nat.le_refl 0, fun i hi => by simp at hi⟩
    | cons x rest ih =>
      intro hs
      simp only [BoolSorted, ↓reduceIte] at hs
      cases hs with
      | cons hx hrest =>
        cases x with
        | false =>
          obtain ⟨k, hk, hspec⟩ := ih (by simpa [BoolSorted] using hrest)
          refine ⟨k + 1, by simp; omega, ?_⟩
          intro i hi
          cases i with
          | zero => simp
          | succ i' =>
            simp only [List.getElem_cons_succ, hspec i' (by simp at hi; omega)]
            by_cases h : k ≤ i' <;> simp [h, show (k + 1 ≤ i' + 1) ↔ (k ≤ i') by omega]
        | true =>
          refine ⟨0, Nat.zero_le _, ?_⟩
          intro i hi
          cases i with
          | zero => simp
          | succ i' =>
            simp only [List.getElem_cons_succ, Nat.zero_le, decide_true]
            have hmem : rest[i']'(by simp at hi; omega) ∈ rest := List.getElem_mem _
            have hb := hx _ hmem
            cases hr : rest[i']'(by simp at hi; omega) <;> simp_all [ble]
  have hsorted_desc : ∀ l : List Bool, BoolSorted false l →
      ∃ k, k ≤ l.length ∧ ∀ i (hi : i < l.length), l[i] = decide (i < k) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, Nat.le_refl 0, fun i hi => by simp at hi⟩
    | cons x rest ih =>
      intro hs
      simp only [BoolSorted, Bool.false_eq_true, ↓reduceIte] at hs
      cases hs with
      | cons hx hrest =>
        cases x with
        | true =>
          obtain ⟨k, hk, hspec⟩ := ih (by simpa [BoolSorted] using hrest)
          refine ⟨k + 1, by simp; omega, ?_⟩
          intro i hi
          cases i with
          | zero => simp
          | succ i' =>
            simp only [List.getElem_cons_succ, hspec i' (by simp at hi; omega)]
            by_cases h : i' < k <;> simp [h, show (i' + 1 < k + 1) ↔ (i' < k) by omega]
        | false =>
          refine ⟨0, Nat.zero_le _, ?_⟩
          intro i hi
          cases i with
          | zero => simp
          | succ i' =>
            simp only [List.getElem_cons_succ, Nat.not_lt_zero, decide_false]
            have hmem : rest[i']'(by simp at hi; omega) ∈ rest := List.getElem_mem _
            have hb := hx _ hmem
            cases hr : rest[i']'(by simp at hi; omega) <;> simp_all [ble]
  obtain ⟨k1, hk1, hlo_spec⟩ := hsorted_asc lo hlo
  obtain ⟨k2, hk2, hhi_spec⟩ := hsorted_desc hi hhi
  refine ⟨k1, (lo.length - k1) + k2, by simp; omega, Or.inl ?_⟩
  intro i hi_lt
  by_cases hlt : i < lo.length
  · rw [List.getElem_append_left hlt, hlo_spec i hlt]
    by_cases h : k1 ≤ i <;> simp [h, show i < k1 + (lo.length - k1 + k2) by omega]
  · rw [List.getElem_append_right (by omega), hhi_spec (i - lo.length) (by simp at hi_lt; omega)]
    have hge : k1 ≤ i := by omega
    by_cases h : i - lo.length < k2 <;>
      simp [h, hge, show (i < k1 + (lo.length - k1 + k2)) ↔ (i - lo.length < k2) by omega]

/-- A constant Boolean list (`all false` or `all true`) is invariant under any valid comparator network. -/
theorem runCompNet_const_bool (net : List Comparator) (b : Bool) (bs : List Bool)
    (hvalid : ∀ c ∈ net, ValidComp bs.length c)
    (hconst : ∀ i (hi : i < bs.length), bs[i] = b) :
    runCompNet ble net bs = bs := by
  have hperm := runCompNet_perm ble net bs hvalid
  apply List.ext_getElem (by rw [runCompNet_length])
  intro i hi1 hi2
  have hmem : (runCompNet ble net bs)[i]'hi1 ∈ bs := hperm.mem_iff.mpr (List.getElem_mem hi1)
  rcases List.getElem_of_mem hmem with ⟨j, hj, hjeq⟩
  rw [← hjeq, hconst j hj, hconst i hi2]

/-- Positive-interval bitonic split helper (zero nested unfolding, fast `omega` proof). -/
private theorem bitonicSplit_pos_case (half : Nat) (u v : List Bool) (a b : Nat)
    (hu : u.length = half) (hv : v.length = half) (hab : a + b ≤ half + half)
    (hu_spec : ∀ i (hi_lt : i < half), u[i]'(by rw [hu]; exact hi_lt) = decide (a ≤ i ∧ i < a + b))
    (hv_spec : ∀ i (hi_lt : i < half), v[i]'(by rw [hv]; exact hi_lt) = decide (a ≤ i + half ∧ i + half < a + b)) :
    let mn := List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) && v[i.val]'(by rw [hv]; exact i.isLt))
    let mx := List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) || v[i.val]'(by rw [hv]; exact i.isLt))
    BoolBitonic mn ∧ BoolBitonic mx ∧
    ((∀ i (hi_lt : i < half), mn[i]'(by rw [List.length_ofFn]; exact hi_lt) = false) ∨
     (∀ i (hi_lt : i < half), mx[i]'(by rw [List.length_ofFn]; exact hi_lt) = true)) := by
  have b_eq_iff : ∀ (x y : Bool), (x = true ↔ y = true) → x = y := by
    intro x y h; cases x <;> cases y <;> simp_all
  by_cases hbm : b ≤ half
  · have hmn_false : ∀ i (hi_lt : i < half),
        (List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) && v[i.val]'(by rw [hv]; exact i.isLt)))[i]'(by rw [List.length_ofFn]; exact hi_lt) = false := by
      intro i hi_lt
      rw [List.getElem_ofFn, hu_spec i hi_lt, hv_spec i hi_lt]
      by_cases h1 : a ≤ i ∧ i < a + b
      · have h2 : ¬ (a ≤ i + half ∧ i + half < a + b) := by omega
        simp [h1, h2]
      · simp [h1]
    have hmn_bit : BoolBitonic (List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) && v[i.val]'(by rw [hv]; exact i.isLt))) := by
      refine ⟨0, 0, by simp, Or.inl ?_⟩
      intro i hi_lt
      have hi' : i < half := by rw [List.length_ofFn] at hi_lt; exact hi_lt
      rw [hmn_false i hi']; simp
    have hmx_bit : BoolBitonic (List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) || v[i.val]'(by rw [hv]; exact i.isLt))) := by
      by_cases hcase1 : a + b ≤ half
      · refine ⟨a, b, by rw [List.length_ofFn]; omega, Or.inl ?_⟩
        intro i hi_lt
        have hi' : i < half := by rw [List.length_ofFn] at hi_lt; exact hi_lt
        rw [List.getElem_ofFn, hu_spec i hi', hv_spec i hi']
        apply b_eq_iff
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      · by_cases hcase2 : half ≤ a
        · refine ⟨a - half, b, by rw [List.length_ofFn]; omega, Or.inl ?_⟩
          intro i hi_lt
          have hi' : i < half := by rw [List.length_ofFn] at hi_lt; exact hi_lt
          rw [List.getElem_ofFn, hu_spec i hi', hv_spec i hi']
          apply b_eq_iff
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega
        · refine ⟨a + b - half, half - b, by rw [List.length_ofFn]; omega, Or.inr ?_⟩
          intro i hi_lt
          have hi' : i < half := by rw [List.length_ofFn] at hi_lt; exact hi_lt
          rw [List.getElem_ofFn, hu_spec i hi', hv_spec i hi']
          apply b_eq_iff
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          omega
    exact ⟨hmn_bit, hmx_bit, Or.inl hmn_false⟩
  · have hmx_true : ∀ i (hi_lt : i < half),
        (List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) || v[i.val]'(by rw [hv]; exact i.isLt)))[i]'(by rw [List.length_ofFn]; exact hi_lt) = true := by
      intro i hi_lt
      rw [List.getElem_ofFn, hu_spec i hi_lt, hv_spec i hi_lt]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    have hmx_bit : BoolBitonic (List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) || v[i.val]'(by rw [hv]; exact i.isLt))) := by
      refine ⟨0, half, by rw [List.length_ofFn]; omega, Or.inl ?_⟩
      intro i hi_lt
      have hi' : i < half := by rw [List.length_ofFn] at hi_lt; exact hi_lt
      rw [hmx_true i hi']; simp [hi']
    have hmn_bit : BoolBitonic (List.ofFn (fun i : Fin half => u[i.val]'(by rw [hu]; exact i.isLt) && v[i.val]'(by rw [hv]; exact i.isLt))) := by
      refine ⟨a, b - half, by rw [List.length_ofFn]; omega, Or.inl ?_⟩
      intro i hi_lt
      have hi' : i < half := by rw [List.length_ofFn] at hi_lt; exact hi_lt
      rw [List.getElem_ofFn, hu_spec i hi', hv_spec i hi']
      apply b_eq_iff
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    exact ⟨hmn_bit, hmx_bit, Or.inr hmx_true⟩

/-- Core bitonic split invariant on `2 * half` Booleans:
    both resulting halves are `BoolBitonic`, and EITHER the lower half is all `!asc`
    OR the upper half is all `asc`. -/
theorem bitonicSplit_bool_invariant (half : Nat) (asc : Bool) (lo hi : List Bool)
    (hlo : lo.length = half) (hhi : hi.length = half)
    (hbit : BoolBitonic (lo ++ hi)) :
    let lo' := List.ofFn (fun i : Fin half =>
      if asc then (lo[i.val]'(by omega) && hi[i.val]'(by omega))
      else (lo[i.val]'(by omega) || hi[i.val]'(by omega)))
    let hi' := List.ofFn (fun i : Fin half =>
      if asc then (lo[i.val]'(by omega) || hi[i.val]'(by omega))
      else (lo[i.val]'(by omega) && hi[i.val]'(by omega)))
    BoolBitonic lo' ∧ BoolBitonic hi' ∧
    ((∀ i (hi_lt : i < half), lo'[i]'(by rw [List.length_ofFn]; exact hi_lt) = !asc) ∨
     (∀ i (hi_lt : i < half), hi'[i]'(by rw [List.length_ofFn]; exact hi_lt) = asc)) := by
  have hbit_not : ∀ (l : List Bool), BoolBitonic l → BoolBitonic (l.map (!·)) := by
    intro l ⟨a, b, hab, hor⟩
    refine ⟨a, b, by simp [hab], ?_⟩
    rcases hor with h | h
    · right; intro i hi_lt; simp [List.getElem_map, h i (by simp at hi_lt; exact hi_lt)]
    · left; intro i hi_lt; simp [List.getElem_map, h i (by simp at hi_lt; exact hi_lt)]
  rcases hbit with ⟨a, b, hab, hor⟩
  have hlen_tot : (lo ++ hi).length = half + half := by rw [List.length_append, hlo, hhi]
  rw [hlen_tot] at hab
  rcases hor with hpos | hneg
  · have hlo_s : ∀ i (hi_lt : i < half), lo[i]'(by rw [hlo]; exact hi_lt) = decide (a ≤ i ∧ i < a + b) := by
      intro i hi_lt
      have h := hpos i (by rw [hlen_tot]; omega)
      rw [List.getElem_append_left (by rw [hlo]; exact hi_lt)] at h; exact h
    have hhi_s : ∀ i (hi_lt : i < half), hi[i]'(by rw [hhi]; exact hi_lt) = decide (a ≤ i + half ∧ i + half < a + b) := by
      intro i hi_lt
      have h := hpos (i + half) (by rw [hlen_tot]; omega)
      rw [List.getElem_append_right (by rw [hlo]; omega)] at h
      have heq : i + half - lo.length = i := by rw [hlo]; omega
      simpa [heq] using h
    have ⟨hmn_b, hmx_b, hconst⟩ := bitonicSplit_pos_case half lo hi a b hlo hhi hab hlo_s hhi_s
    cases asc
    · refine ⟨by simpa using hmx_b, by simpa using hmn_b, ?_⟩
      rcases hconst with hmn | hmx
      · right; intro i hi_lt; simpa using hmn i hi_lt
      · left; intro i hi_lt; simpa using hmx i hi_lt
    · refine ⟨by simpa using hmn_b, by simpa using hmx_b, ?_⟩
      rcases hconst with hmn | hmx
      · left; intro i hi_lt; simpa using hmn i hi_lt
      · right; intro i hi_lt; simpa using hmx i hi_lt
  · let loN := lo.map (!·)
    let hiN := hi.map (!·)
    have hloN : loN.length = half := by simp [loN, hlo]
    have hhiN : hiN.length = half := by simp [hiN, hhi]
    have hlo_s : ∀ i (hi_lt : i < half), loN[i]'(by rw [hloN]; exact hi_lt) = decide (a ≤ i ∧ i < a + b) := by
      intro i hi_lt
      have h := hneg i (by rw [hlen_tot]; omega)
      rw [List.getElem_append_left (by rw [hlo]; exact hi_lt)] at h
      simp only [loN, List.getElem_map, h, Bool.not_not]
    have hhi_s : ∀ i (hi_lt : i < half), hiN[i]'(by rw [hhiN]; exact hi_lt) = decide (a ≤ i + half ∧ i + half < a + b) := by
      intro i hi_lt
      have h := hneg (i + half) (by rw [hlen_tot]; omega)
      rw [List.getElem_append_right (by rw [hlo]; omega)] at h
      have heq : i + half - lo.length = i := by rw [hlo]; omega
      have h' : hi[i]'(by rw [hhi]; exact hi_lt) = !decide (a ≤ i + half ∧ i + half < a + b) := by
        simpa [heq] using h
      simp only [hiN, List.getElem_map, h', Bool.not_not]
    have ⟨hmn_b, hmx_b, hconst⟩ := bitonicSplit_pos_case half loN hiN a b hloN hhiN hab hlo_s hhi_s
    have hdm_or :
        (List.ofFn (fun i : Fin half => loN[i.val]'(by rw [hloN]; exact i.isLt) && hiN[i.val]'(by rw [hhiN]; exact i.isLt))).map (!·) =
        List.ofFn (fun i : Fin half => lo[i.val]'(by omega) || hi[i.val]'(by omega)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn, loN, hiN, Bool.not_and, Bool.not_not]
    have hdm_and :
        (List.ofFn (fun i : Fin half => loN[i.val]'(by rw [hloN]; exact i.isLt) || hiN[i.val]'(by rw [hhiN]; exact i.isLt))).map (!·) =
        List.ofFn (fun i : Fin half => lo[i.val]'(by omega) && hi[i.val]'(by omega)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn, loN, hiN, Bool.not_or, Bool.not_not]
    have hor_bit := hdm_or ▸ hbit_not _ hmn_b
    have hand_bit := hdm_and ▸ hbit_not _ hmx_b
    have hmn_to_or : ∀ i (hi_lt : i < half),
        (List.ofFn (fun j : Fin half => loN[j.val]'(by rw [hloN]; exact j.isLt) && hiN[j.val]'(by rw [hhiN]; exact j.isLt)))[i]'(by rw [List.length_ofFn]; exact hi_lt) = false →
        (List.ofFn (fun j : Fin half => lo[j.val]'(by omega) || hi[j.val]'(by omega)))[i]'(by rw [List.length_ofFn]; exact hi_lt) = true := by
      intro i hi_lt h
      rw [List.getElem_ofFn] at h ⊢
      simp only [loN, hiN, List.getElem_map] at h
      cases ha : lo[i]'(by omega) <;> cases hb : hi[i]'(by omega) <;> simp_all
    have hmx_to_and : ∀ i (hi_lt : i < half),
        (List.ofFn (fun j : Fin half => loN[j.val]'(by rw [hloN]; exact j.isLt) || hiN[j.val]'(by rw [hhiN]; exact j.isLt)))[i]'(by rw [List.length_ofFn]; exact hi_lt) = true →
        (List.ofFn (fun j : Fin half => lo[j.val]'(by omega) && hi[j.val]'(by omega)))[i]'(by rw [List.length_ofFn]; exact hi_lt) = false := by
      intro i hi_lt h
      rw [List.getElem_ofFn] at h ⊢
      simp only [loN, hiN, List.getElem_map] at h
      cases ha : lo[i]'(by omega) <;> cases hb : hi[i]'(by omega) <;> simp_all
    cases asc
    · refine ⟨by simpa using hor_bit, by simpa using hand_bit, ?_⟩
      rcases hconst with hmn | hmx
      · left; intro i hi_lt; simpa using hmn_to_or i hi_lt (hmn i hi_lt)
      · right; intro i hi_lt; simpa using hmx_to_and i hi_lt (hmx i hi_lt)
    · refine ⟨by simpa using hand_bit, by simpa using hor_bit, ?_⟩
      rcases hconst with hmn | hmx
      · right; intro i hi_lt; simpa using hmn_to_or i hi_lt (hmn i hi_lt)
      · left; intro i hi_lt; simpa using hmx_to_and i hi_lt (hmx i hi_lt)

/-- `bitonicMergeNet k asc` sorts any `BoolBitonic` sequence of length `2^k`. -/
theorem bitonicMergeNet_sorts_bool (k : Nat) (asc : Bool) (bs : List Bool)
    (hlen : bs.length = 2 ^ k) (hbit : BoolBitonic bs) :
    BoolSorted asc (runCompNet ble (bitonicMergeNet k asc) bs) := by
  induction k generalizing asc bs with
  | zero =>
    have h1 : bs.length = 1 := by simpa using hlen
    rw [boolSorted_iff_getElem]
    intro i j hi hj hij
    simp only [bitonicMergeNet, runCompNet, List.foldl_nil] at hi hj
    omega
  | succ k ih =>
    let half := 2 ^ k
    have hpow : 2 ^ (k + 1) = half + half := by simp [half, Nat.pow_succ]; omega
    let lo := bs.take half
    let hi := bs.drop half
    have hlo : lo.length = half := by simp [lo, hlen, hpow]
    have hhi : hi.length = half := by simp [hi, hlen, hpow]
    have hbs_eq : bs = lo ++ hi := (List.take_append_drop half bs).symm
    rw [hbs_eq] at hbit ⊢
    simp only [bitonicMergeNet, runCompNet_append]
    rw [runCompNet_bitonicSplit_bool half asc lo hi hlo hhi]
    have ⟨hlo'_bit, hhi'_bit, hconst⟩ := bitonicSplit_bool_invariant half asc lo hi hlo hhi hbit
    let lo' := List.ofFn (fun i : Fin half =>
      if asc then (lo[i.val]'(by omega) && hi[i.val]'(by omega))
      else (lo[i.val]'(by omega) || hi[i.val]'(by omega)))
    let hi' := List.ofFn (fun i : Fin half =>
      if asc then (lo[i.val]'(by omega) || hi[i.val]'(by omega))
      else (lo[i.val]'(by omega) && hi[i.val]'(by omega)))
    have hlo'_len : lo'.length = 2 ^ k := by simp [lo', half]
    have hhi'_len : hi'.length = 2 ^ k := by simp [hi', half]
    have hval_k := bitonicMergeNet_valid k asc
    rw [runCompNet_prefix_slice ble lo' hi' (bitonicMergeNet k asc) (by rw [hlo'_len]; exact hval_k)]
    have hlo''_len : (runCompNet ble (bitonicMergeNet k asc) lo').length = half := by
      rw [runCompNet_length, hlo'_len]
    have hshift :
        runCompNet ble (shiftNet half (bitonicMergeNet k asc))
          (runCompNet ble (bitonicMergeNet k asc) lo' ++ hi') =
        runCompNet ble (bitonicMergeNet k asc) lo' ++ runCompNet ble (bitonicMergeNet k asc) hi' := by
      have h := runCompNet_shift_slice ble (runCompNet ble (bitonicMergeNet k asc) lo') hi' []
        (bitonicMergeNet k asc) (by rw [hhi'_len]; exact hval_k)
      simp only [List.append_nil, hlo''_len] at h
      exact h
    rw [hshift]
    have hs_lo := ih asc lo' hlo'_len hlo'_bit
    have hs_hi := ih asc hi' hhi'_len hhi'_bit
    rw [boolSorted_iff_getElem] at hs_lo hs_hi ⊢
    intro i j hi_lt hj_lt hij
    let A := runCompNet ble (bitonicMergeNet k asc) lo'
    let B := runCompNet ble (bitonicMergeNet k asc) hi'
    have hA_len : A.length = half := hlo''_len
    have hB_len : B.length = half := by rw [runCompNet_length, hhi'_len]
    have hAB_len : (A ++ B).length = half + half := by rw [List.length_append, hA_len, hB_len]
    have hi_tot : i < half + half := hAB_len ▸ hi_lt
    have hj_tot : j < half + half := hAB_len ▸ hj_lt
    change if asc then ((A ++ B)[i]'hi_lt = true → (A ++ B)[j]'hj_lt = true)
           else ((A ++ B)[j]'hj_lt = true → (A ++ B)[i]'hi_lt = true)
    by_cases hiA : i < half
    · by_cases hjA : j < half
      · rw [List.getElem_append_left (by rw [hA_len]; exact hiA),
            List.getElem_append_left (by rw [hA_len]; exact hjA)]
        exact hs_lo i j (by rw [hA_len]; exact hiA) (by rw [hA_len]; exact hjA) hij
      · rw [List.getElem_append_left (by rw [hA_len]; exact hiA),
            List.getElem_append_right (by rw [hA_len]; omega)]
        rcases hconst with hlo_c | hhi_c
        · have hA_eq : A = lo' :=
            runCompNet_const_bool (bitonicMergeNet k asc) (!asc) lo'
              (by rw [hlo'_len]; exact hval_k)
              (fun idx hidx => hlo_c idx (by rw [hlo'_len] at hidx; exact hidx))
          have hAi : A[i]'(by rw [hA_len]; exact hiA) = !asc := by
            simp only [hA_eq]
            exact hlo_c i hiA
          cases asc <;> simp [hAi]
        · have hB_eq : B = hi' :=
            runCompNet_const_bool (bitonicMergeNet k asc) asc hi'
              (by rw [hhi'_len]; exact hval_k)
              (fun idx hidx => hhi_c idx (by rw [hhi'_len] at hidx; exact hidx))
          have hjB : j - A.length < half := by rw [hA_len]; omega
          have hBj : B[j - A.length]'(by rw [hB_len]; exact hjB) = asc := by
            simp only [hB_eq]
            exact hhi_c (j - A.length) hjB
          cases asc <;> simp [hBj]
    · rw [List.getElem_append_right (by rw [hA_len]; omega),
          List.getElem_append_right (by rw [hA_len]; omega)]
      exact hs_hi (i - A.length) (j - A.length)
        (by rw [hA_len, hB_len]; omega) (by rw [hA_len, hB_len]; omega) (by omega)

/-- `bitonicSortNetDir k asc` sorts ANY `Bool` list of length `2^k` in direction `asc`. -/
theorem bitonicSortNetDir_sorts_bool (k : Nat) (asc : Bool) (bs : List Bool)
    (hlen : bs.length = 2 ^ k) :
    BoolSorted asc (runCompNet ble (bitonicSortNetDir k asc) bs) := by
  induction k generalizing asc bs with
  | zero =>
    rw [boolSorted_iff_getElem]
    intro i j hi hj hij
    simp only [bitonicSortNetDir, runCompNet, List.foldl_nil] at hi hj
    omega
  | succ k ih =>
    let half := 2 ^ k
    have hpow : 2 ^ (k + 1) = half + half := by simp [half, Nat.pow_succ]; omega
    let lo := bs.take half
    let hi := bs.drop half
    have hlo : lo.length = half := by simp [lo, hlen, hpow]
    have hhi : hi.length = half := by simp [hi, hlen, hpow]
    have hbs_eq : bs = lo ++ hi := (List.take_append_drop half bs).symm
    rw [hbs_eq]
    simp only [bitonicSortNetDir, runCompNet_append]
    rw [runCompNet_prefix_slice ble lo hi (bitonicSortNetDir k true)
          (by rw [hlo]; exact bitonicSortNetDir_valid k true)]
    have hlo'_len : (runCompNet ble (bitonicSortNetDir k true) lo).length = half := by
      rw [runCompNet_length, hlo]
    have hshift :
        runCompNet ble (shiftNet half (bitonicSortNetDir k false))
          (runCompNet ble (bitonicSortNetDir k true) lo ++ hi) =
        runCompNet ble (bitonicSortNetDir k true) lo ++ runCompNet ble (bitonicSortNetDir k false) hi := by
      have h := runCompNet_shift_slice ble (runCompNet ble (bitonicSortNetDir k true) lo) hi []
        (bitonicSortNetDir k false) (by rw [hhi]; exact bitonicSortNetDir_valid k false)
      simp only [List.append_nil, hlo'_len] at h
      exact h
    rw [hshift]
    have hs_lo := ih true lo hlo
    have hs_hi := ih false hi hhi
    have hbit := boolBitonic_of_sorted_append _ _ hs_lo hs_hi
    have hlen' : (runCompNet ble (bitonicSortNetDir k true) lo ++
                  runCompNet ble (bitonicSortNetDir k false) hi).length = 2 ^ (k + 1) := by
      simp [List.length_append, runCompNet_length, hlo, hhi, hpow]
    exact bitonicMergeNet_sorts_bool (k + 1) asc _ hlen' hbit

/-- **END-TO-END VERIFIED BATCHER BITONIC SORTING NETWORK ON RAM TRACES (`[机证]`)**:
    For EVERY `k : Nat` and EVERY RAM trace `tr` of length `2^k`:
      1. Exact comparator count: `4 * (bitonicSortNet k).length = 2^k * k * (k + 1)`.
      2. Permutation invariant: `List.Perm tr (runCompNet addrTimeLe (bitonicSortNet k) tr)`.
      3. Sortedness: `SortedAddrTime (runCompNet addrTimeLe (bitonicSortNet k) tr)`.
      4. If `DistinctTimes tr`, the Batcher network output equals `sortByAddrTime tr` AND
         `ChronoConsistent tr ↔ SortedAdjacentConsistent tr (runCompNet addrTimeLe (bitonicSortNet k) tr)`! -/
theorem theorem_batcher_sortnet_verifies_ram_trace (k : Nat) (tr : List MemAccess)
    (hlen : tr.length = 2 ^ k) :
    4 * (bitonicSortNet k).length = 2 ^ k * k * (k + 1) ∧
    List.Perm tr (runCompNet addrTimeLe (bitonicSortNet k) tr) ∧
    SortedAddrTime (runCompNet addrTimeLe (bitonicSortNet k) tr) ∧
    (DistinctTimes tr →
      runCompNet addrTimeLe (bitonicSortNet k) tr = sortByAddrTime tr ∧
      (ChronoConsistent tr ↔ SortedAdjacentConsistent tr (runCompNet addrTimeLe (bitonicSortNet k) tr))) := by
  have hcnt : 4 * (bitonicSortNet k).length = 2 ^ k * k * (k + 1) := by
    rw [bitonicSortNet_length]; exact batcherSortCount_exact k
  have hval := bitonicSortNetDir_valid k true
  have hperm : List.Perm tr (runCompNet addrTimeLe (bitonicSortNet k) tr) :=
    runCompNet_perm addrTimeLe (bitonicSortNet k) tr (by rw [hlen]; exact hval)
  have hpw : (runCompNet addrTimeLe (bitonicSortNet k) tr).Pairwise (fun a b => addrTimeLe a b = true) :=
    theorem_zero_one_principle addrTimeLe (bitonicSortNet k) (2 ^ k)
      addrTimeLe_refl (fun _ _ _ => addrTimeLe_trans) addrTimeLe_total hval
      (fun bs hbs => by simpa [BoolSorted, bitonicSortNet] using bitonicSortNetDir_sorts_bool k true bs hbs)
      tr hlen
  have hsorted : SortedAddrTime (runCompNet addrTimeLe (bitonicSortNet k) tr) :=
    List.Pairwise.imp (fun h => (addrTimeLe_iff _ _).mp h) hpw
  refine ⟨hcnt, hperm, hsorted, ?_⟩
  intro hdt
  exact (theorem_ram_mem_consistency_iff_sorted_adjacent tr hdt).2.1 _ hperm hsorted

end Pillar1BBatcherSortNet

/-! ## PILLAR 1C (`atg_main.tex §9.1`): Local Trivalent Gate Library, Strict Degree Reduction
    (Gate Valence ≤ 3 AND Wire Degree ≤ 2), and Concrete Bit-Level `W1` Word-RAM Compiler -/

section Pillar1CTrivalentCompiler

/-- Primitive constant-valence (≤ 3) zero-shared-memory local Boolean gate kinds. -/
inductive GateKind where
  | const0    -- pins: [a]       checks a = false
  | const1    -- pins: [a]       checks a = true
  | copy      -- pins: [a, b]    checks b = a
  | notGate   -- pins: [a, b]    checks b = !a
  | fanout3   -- pins: [a, b, c] checks b = a ∧ c = a
  | andGate   -- pins: [a, b, c] checks c = (a && b)
  | orGate    -- pins: [a, b, c] checks c = (a || b)
  | xnorGate  -- pins: [a, b, c] checks c = (a == b)
  | impGate   -- pins: [a, b, c] checks c = (!a || b)
deriving DecidableEq, Repr

def GateKind.arity : GateKind → Nat
  | .const0   => 1
  | .const1   => 1
  | .copy     => 2
  | .notGate  => 2
  | .fanout3  => 3
  | .andGate  => 3
  | .orGate   => 3
  | .xnorGate => 3
  | .impGate  => 3

theorem GateKind.arity_le_three (k : GateKind) : k.arity ≤ 3 := by
  cases k <;> decide

/-- A single local gate touching at most 3 bit-wires (strictly trivalent, zero shared memory). -/
structure LocalGate where
  kind    : GateKind
  pins    : List Nat
  h_arity : pins.length = kind.arity
deriving DecidableEq, Repr

theorem LocalGate.valence_le_three (g : LocalGate) : g.pins.length ≤ 3 := by
  rw [g.h_arity]; exact g.kind.arity_le_three

/-- Purely local Boolean evaluation of a `LocalGate` on a wire assignment `σ : Nat → Bool`. -/
def LocalGate.eval (g : LocalGate) (σ : Nat → Bool) : Bool :=
  match g.kind, g.pins with
  | .const0,   [a]       => !(σ a)
  | .const1,   [a]       => σ a
  | .copy,     [a, b]    => σ b == σ a
  | .notGate,  [a, b]    => σ b == !(σ a)
  | .fanout3,  [a, b, c] => (σ b == σ a) && (σ c == σ a)
  | .andGate,  [a, b, c] => σ c == (σ a && σ b)
  | .orGate,   [a, b, c] => σ c == (σ a || σ b)
  | .xnorGate, [a, b, c] => σ c == (σ a == σ b)
  | .impGate,  [a, b, c] => σ c == (!(σ a) || σ b)
  | _,         _         => false

def mkConst0   (a : Nat)       : LocalGate := ⟨.const0,   [a],       rfl⟩
def mkConst1   (a : Nat)       : LocalGate := ⟨.const1,   [a],       rfl⟩
def mkCopy     (a b : Nat)     : LocalGate := ⟨.copy,     [a, b],    rfl⟩
def mkNot      (a b : Nat)     : LocalGate := ⟨.notGate,  [a, b],    rfl⟩
def mkFanout3  (a b c : Nat)   : LocalGate := ⟨.fanout3,  [a, b, c], rfl⟩
def mkAnd      (a b c : Nat)   : LocalGate := ⟨.andGate,  [a, b, c], rfl⟩
def mkOr       (a b c : Nat)   : LocalGate := ⟨.orGate,   [a, b, c], rfl⟩
def mkXnor     (a b c : Nat)   : LocalGate := ⟨.xnorGate, [a, b, c], rfl⟩
def mkImp      (a b c : Nat)   : LocalGate := ⟨.impGate,  [a, b, c], rfl⟩

/-- Strict locality: `g.eval` depends ONLY on wire values at `g.pins` (zero shared memory!). -/
theorem LocalGate.eval_ext (g : LocalGate) {σ₁ σ₂ : Nat → Bool}
    (h : ∀ p ∈ g.pins, σ₁ p = σ₂ p) :
    g.eval σ₁ = g.eval σ₂ := by
  rcases g with ⟨kind, pins, har⟩
  cases kind <;> (
    rcases pins with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [GateKind.arity] at har
    all_goals (
      simp only [LocalGate.eval]
      try rw [h a (by simp)]
      try rw [h b (by simp)]
      try rw [h c (by simp)]
    )
  )

/-- A local valence-≤-3 circuit over wires `0 .. numWires - 1`. -/
structure LocalCircuit where
  numWires : Nat
  gates    : List LocalGate
  h_bounds : ∀ g ∈ gates, ∀ p ∈ g.pins, p < numWires

/-- Total network size (gates + wires). -/
def LocalCircuit.size (c : LocalCircuit) : Nat := c.gates.length + c.numWires

/-- Satisfaction predicate: every local gate evaluates to `true`. -/
def LocalCircuit.satisfies (c : LocalCircuit) (σ : Nat → Bool) : Prop :=
  ∀ g ∈ c.gates, g.eval σ = true

/-- Wire assignment agreement on all wires `< n`. -/
def AgreesBelow (n : Nat) (σ₁ σ₂ : Nat → Bool) : Prop :=
  ∀ w, w < n → σ₁ w = σ₂ w

theorem agreesBelow_refl (n : Nat) (σ : Nat → Bool) : AgreesBelow n σ σ := fun _ _ => rfl

theorem agreesBelow_trans {n : Nat} {σ₁ σ₂ σ₃ : Nat → Bool}
    (h1 : AgreesBelow n σ₁ σ₂) (h2 : AgreesBelow n σ₂ σ₃) : AgreesBelow n σ₁ σ₃ :=
  fun w hw => (h1 w hw).trans (h2 w hw)

theorem agreesBelow_mono {m n : Nat} (hmn : m ≤ n) {σ₁ σ₂ : Nat → Bool}
    (h : AgreesBelow n σ₁ σ₂) : AgreesBelow m σ₁ σ₂ :=
  fun w hw => h w (Nat.lt_of_lt_of_le hw hmn)

theorem LocalCircuit.satisfies_of_agreesBelow (c : LocalCircuit) {σ₁ σ₂ : Nat → Bool}
    (h : AgreesBelow c.numWires σ₁ σ₂) :
    c.satisfies σ₁ ↔ c.satisfies σ₂ := by
  constructor <;> intro hsat g hg
  · rw [← g.eval_ext (fun p hp => h p (c.h_bounds g hg p hp))]; exact hsat g hg
  · rw [g.eval_ext (fun p hp => h p (c.h_bounds g hg p hp))]; exact hsat g hg

/-- Wire degree: total number of gate-pin incidences on wire `v`. -/
def pinCountIn (v : Nat) (pins : List Nat) : Nat :=
  pins.countP (fun p => p == v)

def wireDegreeGates (v : Nat) : List LocalGate → Nat
  | [] => 0
  | g :: gs => pinCountIn v g.pins + wireDegreeGates v gs

def LocalCircuit.wireDegree (c : LocalCircuit) (v : Nat) : Nat :=
  wireDegreeGates v c.gates

/-- **Strict Graph-Trivalence**:
    every gate has valence `≤ 3` AND every wire has degree `≤ 2` (so every wire connects at most
    two gate ports — a genuine trivalent tensor-network graph with zero hidden high-fanout buses!). -/
def LocalCircuit.isStrictlyTrivalent (c : LocalCircuit) : Prop :=
  (∀ g ∈ c.gates, g.pins.length ≤ 3) ∧ (∀ v, c.wireDegree v ≤ 2)

theorem wireDegreeGates_append (v : Nat) (g1 g2 : List LocalGate) :
    wireDegreeGates v (g1 ++ g2) = wireDegreeGates v g1 + wireDegreeGates v g2 := by
  induction g1 with
  | nil => simp [wireDegreeGates]
  | cons g rest ih => simp [wireDegreeGates, ih, Nat.add_assoc]

theorem pinCountIn_le_length (v : Nat) (pins : List Nat) : pinCountIn v pins ≤ pins.length := by
  simp only [pinCountIn]
  induction pins with
  | nil => simp
  | cons p rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases (p == v) <;> simp <;> omega

theorem pinCountIn_eq_zero_of_not_mem {v : Nat} {pins : List Nat} (h : v ∉ pins) :
    pinCountIn v pins = 0 := by
  simp only [pinCountIn]
  induction pins with
  | nil => rfl
  | cons p rest ih =>
    have hne : p ≠ v := fun heq => h (heq ▸ List.mem_cons_self)
    have hrest : v ∉ rest := fun hm => h (List.mem_cons_of_mem p hm)
    simp [hne, ih hrest]

theorem wireDegreeGates_zero_of_ge (c : LocalCircuit) {v : Nat} (hv : c.numWires ≤ v) :
    wireDegreeGates v c.gates = 0 := by
  have h : ∀ gs : List LocalGate, (∀ g ∈ gs, ∀ p ∈ g.pins, p < v) → wireDegreeGates v gs = 0 := by
    intro gs hlt
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      simp only [wireDegreeGates]
      have h0 : pinCountIn v g.pins = 0 :=
        pinCountIn_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl v (hlt g List.mem_cons_self v hm))
      rw [h0, Nat.zero_add]
      exact ih (fun g' hg' => hlt g' (List.mem_cons_of_mem g hg'))
  exact h c.gates (fun g hg p hp => Nat.lt_of_lt_of_le (c.h_bounds g hg p hp) hv)

/-! #### Strict Trivalent Degree Reduction (`wireDegree ≤ 2` via `fanout3` trees) -/

/-- Replace occurrences of wire `v` in a pin list: the 0-th occurrence stays `v`,
    and the `(k+1)`-th occurrence becomes `base + k`. -/
def replacePins (v base : Nat) : Nat → List Nat → List Nat × Nat
  | occ, [] => ([], occ)
  | occ, p :: rest =>
      if p == v then
        let p' := if occ == 0 then v else base + (occ - 1)
        let (rest', occ') := replacePins v base (occ + 1) rest
        (p' :: rest', occ')
      else
        let (rest', occ') := replacePins v base occ rest
        (p :: rest', occ')

theorem replacePins_length (v base occ : Nat) (pins : List Nat) :
    (replacePins v base occ pins).1.length = pins.length := by
  induction pins generalizing occ with
  | nil => rfl
  | cons p rest ih =>
    simp only [replacePins]
    split <;> simp [ih]

theorem replacePins_occ (v base occ : Nat) (pins : List Nat) :
    (replacePins v base occ pins).2 = occ + pinCountIn v pins := by
  induction pins generalizing occ with
  | nil => simp [replacePins, pinCountIn]
  | cons p rest ih =>
    simp only [replacePins, pinCountIn, List.countP_cons] at ih ⊢
    cases hp : (p == v)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega
    · simp only [↓reduceIte, ih]; omega

theorem replacePins_bounds (v base occ : Nat) (pins : List Nat) (M : Nat)
    (hM : ∀ p ∈ pins, p < M) (hbase : base + occ + pinCountIn v pins ≤ M + 1) :
    ∀ p ∈ (replacePins v base occ pins).1, p < M := by
  induction pins generalizing occ with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    simp only [replacePins]
    have hpM : p < M := hM p List.mem_cons_self
    have hrM : ∀ q ∈ rest, q < M := fun q hq => hM q (List.mem_cons_of_mem p hq)
    cases hpv : (p == v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro q hq
      cases hq with
      | head => exact hpM
      | tail _ hqr =>
        have hpc : pinCountIn v (p :: rest) = pinCountIn v rest := by
          simp [pinCountIn, hpv]
        exact ih occ hrM (by omega) q hqr
    · simp only [↓reduceIte]
      have hpeq : p = v := eq_of_beq hpv
      have hpc : pinCountIn v (p :: rest) = pinCountIn v rest + 1 := by
        simp [pinCountIn, hpv]
      intro q hq
      cases hq with
      | head =>
        cases occ with
        | zero => simp [hpeq ▸ hpM]
        | succ j => simp; omega
      | tail _ hqr =>
        exact ih (occ + 1) hrM (by omega) q hqr

theorem replacePins_count_other (v base occ w : Nat) (pins : List Nat)
    (hw_ne : w ≠ v) (hw_lt : w < base) :
    pinCountIn w (replacePins v base occ pins).1 = pinCountIn w pins := by
  induction pins generalizing occ with
  | nil => rfl
  | cons p rest ih =>
    simp only [replacePins]
    cases hpv : (p == v)
    · simp only [Bool.false_eq_true, ↓reduceIte, pinCountIn, List.countP_cons]
      have := ih occ; simp only [pinCountIn] at this; rw [this]
    · simp only [↓reduceIte, pinCountIn, List.countP_cons]
      have hpeq : p = v := eq_of_beq hpv
      have hpw : (p == w) = false := beq_false_of_ne (fun h => hw_ne (h.symm.trans hpeq))
      have hne_fresh : ∀ k, ((if occ == 0 then v else base + k) == w) = false := by
        intro k
        split
        · exact beq_false_of_ne (Ne.symm hw_ne)
        · exact beq_false_of_ne (by omega)
      rw [hpw, hne_fresh]
      have := ih (occ + 1); simp only [pinCountIn] at this; rw [this]

theorem replacePins_count_v (v base occ : Nat) (pins : List Nat) (hv_lt : v < base) :
    pinCountIn v (replacePins v base occ pins).1 =
    if occ = 0 ∧ 1 ≤ pinCountIn v pins then 1 else 0 := by
  induction pins generalizing occ with
  | nil => simp [replacePins, pinCountIn]
  | cons p rest ih =>
    simp only [replacePins]
    cases hpv : (p == v)
    · simp only [Bool.false_eq_true, ↓reduceIte, pinCountIn, List.countP_cons, hpv]
      have h1 := ih occ
      simp only [pinCountIn] at h1
      simpa using h1
    · simp only [↓reduceIte, pinCountIn, List.countP_cons, hpv]
      have h1 := ih (occ + 1)
      simp only [pinCountIn] at h1
      have h0 : (if occ + 1 = 0 ∧ 1 ≤ List.countP (fun p => p == v) rest then 1 else 0) = 0 := by
        simp
      rw [h0] at h1
      rw [h1]
      cases occ with
      | zero => simp
      | succ k =>
        have hne : (base + k == v) = false := beq_false_of_ne (by omega)
        simp [hne]

theorem replacePins_count_fresh (v base occ k : Nat) (pins : List Nat)
    (hbounds : ∀ p ∈ pins, p < base) :
    pinCountIn (base + k) (replacePins v base occ pins).1 =
    if occ ≤ k + 1 ∧ k + 1 < occ + pinCountIn v pins then 1 else 0 := by
  induction pins generalizing occ with
  | nil => simp [replacePins, pinCountIn]
  | cons p rest ih =>
    have hp_lt : p < base := hbounds p List.mem_cons_self
    have hr_lt : ∀ q ∈ rest, q < base := fun q hq => hbounds q (List.mem_cons_of_mem p hq)
    simp only [replacePins]
    cases hpv : (p == v)
    · simp only [Bool.false_eq_true, ↓reduceIte, pinCountIn, List.countP_cons, hpv]
      have hpne : (p == base + k) = false := beq_false_of_ne (by omega)
      rw [hpne]
      simpa [pinCountIn] using ih occ hr_lt
    · simp only [↓reduceIte, pinCountIn, List.countP_cons, hpv]
      have hpeq : p = v := eq_of_beq hpv
      have hrest := ih (occ + 1) hr_lt
      simp only [pinCountIn] at hrest
      rw [hrest]
      cases occ with
      | zero =>
        have hvne : (v == base + k) = false := beq_false_of_ne (by omega)
        simp only [beq_self_eq_true, ↓reduceIte, hvne, Bool.false_eq_true, Nat.add_zero]
        split <;> split <;> omega
      | succ j =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          split <;> split <;> omega
        · have hne : base + j ≠ base + k := by omega
          simp only [hne, ↓reduceIte]
          split <;> split <;> omega

theorem LocalGate.eval_of_map_eq (g1 g2 : LocalGate) (σ₁ σ₂ : Nat → Bool)
    (hk : g1.kind = g2.kind) (hm : g1.pins.map σ₁ = g2.pins.map σ₂) :
    g1.eval σ₁ = g2.eval σ₂ := by
  rcases g1 with ⟨k1, p1, h1⟩
  rcases g2 with ⟨k2, p2, h2⟩
  simp only at hk hm
  subst hk
  cases k1 <;> (
    rcases p1 with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, _ | _⟩⟩⟩ <;> simp [GateKind.arity] at h1
    all_goals (
      rcases p2 with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, _ | _⟩⟩⟩ <;> simp [GateKind.arity] at h2
      all_goals (
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
        simp only [LocalGate.eval]
        try rcases hm with ⟨e1, e2, e3⟩
        try rcases hm with ⟨e1, e2⟩
        try rw [hm]
        try rw [e1]
        try rw [e2]
        try rw [e3]
      )
    )
  )

theorem replacePins_eval_eq (v base occ : Nat) (g : LocalGate) (σ : Nat → Bool)
    (hagree : ∀ k, k + 1 < occ + pinCountIn v g.pins → σ (base + k) = σ v) :
    let g' : LocalGate := ⟨g.kind, (replacePins v base occ g.pins).1,
      by rw [replacePins_length, g.h_arity]⟩
    g'.eval σ = g.eval σ := by
  have hmap : ∀ (ps : List Nat) (o : Nat),
      (∀ k, k + 1 < o + pinCountIn v ps → σ (base + k) = σ v) →
      (replacePins v base o ps).1.map σ = ps.map σ := by
    intro ps
    induction ps with
    | nil => intro o _; rfl
    | cons p rest ih =>
      intro o hag
      simp only [replacePins]
      cases hpv : (p == v)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
        have hpc : pinCountIn v (p :: rest) = pinCountIn v rest := by simp [pinCountIn, hpv]
        rw [ih o (by rw [← hpc]; exact hag)]
      · simp only [↓reduceIte, List.map_cons]
        have hpeq : p = v := eq_of_beq hpv
        have hpc : pinCountIn v (p :: rest) = pinCountIn v rest + 1 := by simp [pinCountIn, hpv]
        have hhead : σ (if o == 0 then v else base + (o - 1)) = σ p := by
          rw [hpeq]
          cases o with
          | zero => simp
          | succ j => simp [hag j (by omega)]
        rw [hhead, ih (o + 1) (fun k hk => hag k (by omega))]
  exact LocalGate.eval_of_map_eq _ g σ σ rfl (hmap g.pins occ hagree)

/-- Rewrite all occurrences of wire `v` across a list of gates. -/
def replaceGates (v base : Nat) : Nat → List LocalGate → List LocalGate × Nat
  | occ, [] => ([], occ)
  | occ, g :: rest =>
      let res := replacePins v base occ g.pins
      let g' : LocalGate := ⟨g.kind, res.1, by rw [replacePins_length, g.h_arity]⟩
      let restRes := replaceGates v base res.2 rest
      (g' :: restRes.1, restRes.2)

theorem replaceGates_length (v base occ : Nat) (gs : List LocalGate) :
    (replaceGates v base occ gs).1.length = gs.length := by
  induction gs generalizing occ with
  | nil => rfl
  | cons g rest ih => simp [replaceGates, ih]

theorem replaceGates_occ (v base occ : Nat) (gs : List LocalGate) :
    (replaceGates v base occ gs).2 = occ + wireDegreeGates v gs := by
  induction gs generalizing occ with
  | nil => simp [replaceGates, wireDegreeGates]
  | cons g rest ih =>
    simp only [replaceGates, wireDegreeGates]
    rw [ih, replacePins_occ]
    omega

theorem replaceGates_bounds (v base occ M : Nat) (gs : List LocalGate)
    (hM : ∀ g ∈ gs, ∀ p ∈ g.pins, p < M)
    (hbase : base + occ + wireDegreeGates v gs ≤ M + 1) :
    ∀ g ∈ (replaceGates v base occ gs).1, ∀ p ∈ g.pins, p < M := by
  induction gs generalizing occ with
  | nil => intro g hg; cases hg
  | cons g rest ih =>
    simp only [replaceGates]
    intro g' hg'
    cases hg' with
    | head =>
      exact replacePins_bounds v base occ g.pins M
        (hM g List.mem_cons_self) (by simp only [wireDegreeGates] at hbase; omega)
    | tail _ hgr =>
      have hocc := replacePins_occ v base occ g.pins
      exact ih (replacePins v base occ g.pins).2
        (fun g1 hg1 => hM g1 (List.mem_cons_of_mem g hg1))
        (by simp only [wireDegreeGates] at hbase; omega) g' hgr

theorem replaceGates_deg_other (v base occ w : Nat) (gs : List LocalGate)
    (hw_ne : w ≠ v) (hw_lt : w < base) :
    wireDegreeGates w (replaceGates v base occ gs).1 = wireDegreeGates w gs := by
  induction gs generalizing occ with
  | nil => rfl
  | cons g rest ih =>
    simp only [replaceGates, wireDegreeGates, replacePins_count_other v base occ w g.pins hw_ne hw_lt, ih]

theorem replaceGates_deg_v (v base occ : Nat) (gs : List LocalGate) (hv_lt : v < base) :
    wireDegreeGates v (replaceGates v base occ gs).1 =
    if occ = 0 ∧ 1 ≤ wireDegreeGates v gs then 1 else 0 := by
  induction gs generalizing occ with
  | nil => simp [replaceGates, wireDegreeGates]
  | cons g rest ih =>
    simp only [replaceGates, wireDegreeGates, replacePins_count_v v base occ g.pins hv_lt,
      ih, replacePins_occ]
    split <;> split <;> split <;> omega

theorem replaceGates_deg_fresh (v base occ k : Nat) (gs : List LocalGate)
    (hbounds : ∀ g ∈ gs, ∀ p ∈ g.pins, p < base) :
    wireDegreeGates (base + k) (replaceGates v base occ gs).1 =
    if occ ≤ k + 1 ∧ k + 1 < occ + wireDegreeGates v gs then 1 else 0 := by
  induction gs generalizing occ with
  | nil => simp [replaceGates, wireDegreeGates]
  | cons g rest ih =>
    simp only [replaceGates, wireDegreeGates]
    rw [replacePins_count_fresh v base occ k g.pins (hbounds g List.mem_cons_self),
        ih (replacePins v base occ g.pins).2 (fun g' hg' => hbounds g' (List.mem_cons_of_mem g hg')),
        replacePins_occ]
    split <;> split <;> split <;> omega

theorem replaceGates_sat_iff (v base occ : Nat) (gs : List LocalGate) (σ : Nat → Bool)
    (hagree : ∀ k, k + 1 < occ + wireDegreeGates v gs → σ (base + k) = σ v) :
    (∀ g ∈ (replaceGates v base occ gs).1, g.eval σ = true) ↔
    (∀ g ∈ gs, g.eval σ = true) := by
  induction gs generalizing occ with
  | nil => simp [replaceGates]
  | cons g rest ih =>
    simp only [replaceGates, List.forall_mem_cons]
    have hhead := replacePins_eval_eq v base occ g σ
      (fun k hk => hagree k (by simp only [wireDegreeGates]; omega))
    have htail := ih (replacePins v base occ g.pins).2
      (fun k hk => hagree k (by rw [replacePins_occ] at hk; simp only [wireDegreeGates]; omega))
    rw [hhead, htail]

/-- Balanced/chain `fanout3` gadget connecting `root` to `m + 2` distinct leaf wires
    `leafBase + 0, ..., leafBase + m + 1`, using `m` internal link wires
    `linkBase + 0, ..., linkBase + m - 1` (`m + 1` total `fanout3` gates!).
    Every endpoint (`root` and each leaf) has degree EXACTLY `1` inside `fanoutChain`;
    every internal link wire has degree EXACTLY `2` inside `fanoutChain`! -/
def fanoutChain (root leafBase linkBase : Nat) : Nat → List LocalGate
  | 0 => [mkFanout3 root leafBase (leafBase + 1)]
  | m + 1 => mkFanout3 root leafBase linkBase :: fanoutChain linkBase (leafBase + 1) (linkBase + 1) m

theorem fanoutChain_length (root leafBase linkBase m : Nat) :
    (fanoutChain root leafBase linkBase m).length = m + 1 := by
  induction m generalizing root leafBase linkBase with
  | zero => rfl
  | succ m ih => simp [fanoutChain, ih]

theorem fanoutChain_bounds (root leafBase linkBase m M : Nat)
    (hroot : root < M) (hleaf : leafBase + m + 2 ≤ M) (hlink : linkBase + m ≤ M) :
    ∀ g ∈ fanoutChain root leafBase linkBase m, ∀ p ∈ g.pins, p < M := by
  induction m generalizing root leafBase linkBase with
  | zero =>
    intro g hg p hp
    simp only [fanoutChain, List.mem_singleton] at hg
    subst hg
    simp only [mkFanout3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  | succ m ih =>
    intro g hg p hp
    simp only [fanoutChain, List.mem_cons] at hg
    rcases hg with rfl | htail
    · simp only [mkFanout3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
    · exact ih linkBase (leafBase + 1) (linkBase + 1) (by omega) (by omega) (by omega) g htail p hp

theorem fanoutChain_deg (root leafBase linkBase m w : Nat)
    (hroot_leaf : root < leafBase ∨ leafBase + m + 2 ≤ root)
    (hroot_link : root < linkBase)
    (hdisj : leafBase + m + 2 ≤ linkBase) :
    wireDegreeGates w (fanoutChain root leafBase linkBase m) =
      (if w = root then 1 else 0) +
      (if leafBase ≤ w ∧ w < leafBase + m + 2 then 1 else 0) +
      (if linkBase ≤ w ∧ w < linkBase + m then 2 else 0) := by
  have h1g : ∀ a b c : Nat,
      pinCountIn w [a, b, c] = (if a = w then 1 else 0) + (if b = w then 1 else 0) + (if c = w then 1 else 0) := by
    intro a b c
    simp only [pinCountIn, List.countP_cons, List.countP_nil, beq_iff_eq]
    omega
  induction m generalizing root leafBase linkBase with
  | zero =>
    simp only [fanoutChain, wireDegreeGates, mkFanout3, Nat.add_zero, h1g]
    by_cases hw1 : w = root
    · subst hw1
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · by_cases hw2 : w = leafBase
      · subst hw2
        rw [if_neg (Ne.symm hw1), if_pos rfl, if_neg (by omega), if_neg hw1, if_pos (by omega), if_neg (by omega)]
      · by_cases hw3 : w = leafBase + 1
        · subst hw3
          rw [if_neg (Ne.symm hw1), if_neg (Ne.symm hw2), if_pos rfl, if_neg hw1, if_pos (by omega), if_neg (by omega)]
        · rw [if_neg (Ne.symm hw1), if_neg (Ne.symm hw2), if_neg (Ne.symm hw3), if_neg hw1, if_neg (by omega), if_neg (by omega)]
  | succ m ih =>
    simp only [fanoutChain, wireDegreeGates, mkFanout3, h1g]
    rw [ih linkBase (leafBase + 1) (linkBase + 1) (Or.inr (by omega)) (by omega) (by omega)]
    by_cases hw1 : w = root
    · subst hw1
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · by_cases hw2 : w = leafBase
      · subst hw2
        rw [if_neg (Ne.symm hw1), if_pos rfl, if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg hw1, if_pos (by omega), if_neg (by omega)]
      · by_cases hw3 : w = linkBase
        · subst hw3
          rw [if_neg (Ne.symm hw1), if_neg (Ne.symm hw2), if_pos rfl,
              if_neg (by omega), if_neg (by omega), if_neg hw1, if_neg (by omega), if_pos (by omega)]
        · have hl_iff : (leafBase + 1 ≤ w ∧ w < leafBase + 1 + m + 2) ↔
                        (leafBase ≤ w ∧ w < leafBase + (m + 1) + 2) := by omega
          have hk_iff : (linkBase + 1 ≤ w ∧ w < linkBase + 1 + m) ↔
                        (linkBase ≤ w ∧ w < linkBase + (m + 1)) := by omega
          rw [if_neg (Ne.symm hw1), if_neg (Ne.symm hw2), if_neg (Ne.symm hw3), if_neg hw3,
              if_neg hw1]
          simp only [hl_iff, hk_iff]
          omega

theorem fanoutChain_sat_forces (root leafBase linkBase m : Nat) (σ : Nat → Bool)
    (hsat : ∀ g ∈ fanoutChain root leafBase linkBase m, g.eval σ = true) :
    ∀ k, k < m + 2 → σ (leafBase + k) = σ root := by
  induction m generalizing root leafBase linkBase with
  | zero =>
    have h0 := hsat (mkFanout3 root leafBase (leafBase + 1)) List.mem_cons_self
    simp only [mkFanout3, LocalGate.eval, Bool.and_eq_true, beq_iff_eq] at h0
    intro k hk
    cases k with
    | zero => simpa using h0.1
    | succ k' =>
      cases k' with
      | zero => exact h0.2
      | succ _ => omega
  | succ m ih =>
    have h0 := hsat (mkFanout3 root leafBase linkBase) List.mem_cons_self
    simp only [mkFanout3, LocalGate.eval, Bool.and_eq_true, beq_iff_eq] at h0
    have htail := ih linkBase (leafBase + 1) (linkBase + 1)
      (fun g hg => hsat g (List.mem_cons_of_mem _ hg))
    intro k hk
    cases k with
    | zero => simpa using h0.1
    | succ k' =>
      have hk' : k' < m + 2 := by omega
      have h1 := htail k' hk'
      rw [h0.2] at h1
      have heq : leafBase + 1 + k' = leafBase + (k' + 1) := by omega
      rw [← heq]; exact h1

theorem fanoutChain_sat_of_const (root leafBase linkBase m : Nat) (σ : Nat → Bool)
    (hleaf : ∀ k, k < m + 2 → σ (leafBase + k) = σ root)
    (hlink : ∀ k, k < m → σ (linkBase + k) = σ root) :
    ∀ g ∈ fanoutChain root leafBase linkBase m, g.eval σ = true := by
  induction m generalizing root leafBase linkBase with
  | zero =>
    intro g hg
    simp only [fanoutChain, List.mem_singleton] at hg
    subst hg
    simp only [mkFanout3, LocalGate.eval, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by simpa using hleaf 0 (by omega), hleaf 1 (by omega)⟩
  | succ m ih =>
    intro g hg
    simp only [fanoutChain, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · simp only [mkFanout3, LocalGate.eval, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by simpa using hleaf 0 (by omega), by simpa using hlink 0 (by omega)⟩
    · have hlink0 : σ linkBase = σ root := by simpa using hlink 0 (by omega)
      refine ih linkBase (leafBase + 1) (linkBase + 1) ?_ ?_ g hrest
      · intro k hk
        rw [hlink0]
        have heq : leafBase + 1 + k = leafBase + (k + 1) := by omega
        rw [heq]; exact hleaf (k + 1) (by omega)
      · intro k hk
        rw [hlink0]
        have heq : linkBase + 1 + k = linkBase + (k + 1) := by omega
        rw [heq]; exact hlink (k + 1) (by omega)

/-- Split one high-degree wire `v` (`wireDegree c v = d ≥ 3`) into degree-2 wires using
    `d - 2` `fanout3` gates and `2*d - 4` fresh wires, leaving `v` itself with degree `2` and
    every other wire's degree unchanged! -/
def splitWire (c : LocalCircuit) (v : Nat) : LocalCircuit :=
  let d := c.wireDegree v
  if hd : d ≤ 2 then c
  else if hv : v < c.numWires then
    let base := c.numWires
    let m := d - 3  -- so m + 2 = d - 1 fresh leaves, m = d - 3 internal links, m + 1 = d - 2 fanout3 gates
    let linkBase := base + (d - 1)
    let newNumWires := base + (2 * d - 4)
    let gs1 := (replaceGates v base 0 c.gates).1
    let gs2 := fanoutChain v base linkBase m
    { numWires := newNumWires
      gates := gs1 ++ gs2
      h_bounds := by
        intro g hg p hp
        cases List.mem_append.mp hg with
        | inl hg1 =>
          have hdeq : d = wireDegreeGates v c.gates := rfl
          exact replaceGates_bounds v base 0 newNumWires c.gates
            (fun g' hg' q hq => Nat.lt_of_lt_of_le (c.h_bounds g' hg' q hq) (by dsimp only [newNumWires, base]; omega))
            (by dsimp only [newNumWires, base]; omega) g hg1 p hp
        | inr hg2 =>
          exact fanoutChain_bounds v base linkBase m newNumWires
            (by omega) (by omega) (by omega) g hg2 p hp }
  else c

theorem splitWire_numWires_ge (c : LocalCircuit) (v : Nat) :
    c.numWires ≤ (splitWire c v).numWires := by
  simp only [splitWire]
  split
  · exact Nat.le_refl _
  · split
    · dsimp only; omega
    · exact Nat.le_refl _

theorem splitWire_gates_length (c : LocalCircuit) (v : Nat) :
    (splitWire c v).gates.length ≤ c.gates.length + c.wireDegree v := by
  simp only [splitWire]
  split
  · omega
  · split
    · simp only [List.length_append, replaceGates_length, fanoutChain_length]; omega
    · omega

theorem splitWire_numWires_le (c : LocalCircuit) (v : Nat) :
    (splitWire c v).numWires ≤ c.numWires + 2 * c.wireDegree v := by
  simp only [splitWire]
  split
  · omega
  · split
    · dsimp only; omega
    · omega

theorem splitWire_deg (c : LocalCircuit) (v w : Nat) :
    (w = v → (splitWire c v).wireDegree w ≤ 2) ∧
    (w ≠ v → w < c.numWires → (splitWire c v).wireDegree w = c.wireDegree w) ∧
    (c.numWires ≤ w → (splitWire c v).wireDegree w ≤ 2) := by
  simp only [splitWire]
  by_cases hd : c.wireDegree v ≤ 2
  · rw [dif_pos hd]
    refine ⟨fun h => h ▸ hd, fun _ _ => rfl, fun hw => ?_⟩
    have h0 := wireDegreeGates_zero_of_ge c hw
    simp only [LocalCircuit.wireDegree, h0]; omega
  · rw [dif_neg hd]
    by_cases hv : v < c.numWires
    · rw [dif_pos hv]
      simp only [LocalCircuit.wireDegree, wireDegreeGates_append]
      have hd3 : 3 ≤ wireDegreeGates v c.gates := by simp only [LocalCircuit.wireDegree] at hd; omega
      have hfc := fanoutChain_deg v c.numWires (c.numWires + (wireDegreeGates v c.gates - 1))
        (wireDegreeGates v c.gates - 3) w (Or.inl hv) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro hwv; subst hwv
        rw [replaceGates_deg_v w c.numWires 0 c.gates hv, hfc,
            if_pos ⟨rfl, by omega⟩, if_pos rfl, if_neg (by omega), if_neg (by omega)]
        omega
      · intro hne hw_lt
        rw [replaceGates_deg_other v c.numWires 0 w c.gates hne hw_lt, hfc,
            if_neg hne, if_neg (by omega), if_neg (by omega)]
        omega
      · intro hw_ge
        have hk : c.numWires + (w - c.numWires) = w := by omega
        have hfr := replaceGates_deg_fresh v c.numWires 0 (w - c.numWires) c.gates c.h_bounds
        rw [hk] at hfr
        rw [hfr, hfc]
        have hne : w ≠ v := by omega
        rw [if_neg hne]
        by_cases hleaf : c.numWires ≤ w ∧ w < c.numWires + (wireDegreeGates v c.gates - 1)
        · have hc1 : 0 ≤ w - c.numWires + 1 ∧ w - c.numWires + 1 < 0 + wireDegreeGates v c.gates := by omega
          have hc2 : c.numWires ≤ w ∧ w < c.numWires + (wireDegreeGates v c.gates - 3) + 2 := by omega
          have hc3 : ¬ (c.numWires + (wireDegreeGates v c.gates - 1) ≤ w ∧
                        w < c.numWires + (wireDegreeGates v c.gates - 1) + (wireDegreeGates v c.gates - 3)) := by omega
          rw [if_pos hc1, if_pos hc2, if_neg hc3]; omega
        · have hc1 : ¬ (0 ≤ w - c.numWires + 1 ∧ w - c.numWires + 1 < 0 + wireDegreeGates v c.gates) := by omega
          have hc2 : ¬ (c.numWires ≤ w ∧ w < c.numWires + (wireDegreeGates v c.gates - 3) + 2) := by omega
          rw [if_neg hc1, if_neg hc2]
          by_cases hlink : c.numWires + (wireDegreeGates v c.gates - 1) ≤ w ∧
                           w < c.numWires + (wireDegreeGates v c.gates - 1) + (wireDegreeGates v c.gates - 3)
          · rw [if_pos hlink]; omega
          · rw [if_neg hlink]; omega
    · rw [dif_neg hv]
      have h0v := wireDegreeGates_zero_of_ge c (by omega : c.numWires ≤ v)
      exact False.elim (hd (by simp only [LocalCircuit.wireDegree, h0v]; omega))

theorem splitWire_equisat (c : LocalCircuit) (v : Nat) (σ : Nat → Bool) :
    (∃ σ', AgreesBelow c.numWires σ σ' ∧ (splitWire c v).satisfies σ') ↔ c.satisfies σ := by
  simp only [splitWire]
  by_cases hd : c.wireDegree v ≤ 2
  · rw [dif_pos hd]
    constructor
    · rintro ⟨σ', hag, hsat⟩; exact (c.satisfies_of_agreesBelow hag).mpr hsat
    · intro hsat; exact ⟨σ, agreesBelow_refl _ _, hsat⟩
  · rw [dif_neg hd]
    by_cases hv : v < c.numWires
    · rw [dif_pos hv]
      have hd3 : 3 ≤ wireDegreeGates v c.gates := by simp only [LocalCircuit.wireDegree] at hd; omega
      constructor
      · rintro ⟨σ', hag, hsat⟩
        have hsat1 : ∀ g ∈ (replaceGates v c.numWires 0 c.gates).1, g.eval σ' = true :=
          fun g hg => hsat g (List.mem_append_left _ hg)
        have hsat2 : ∀ g ∈ fanoutChain v c.numWires (c.numWires + (wireDegreeGates v c.gates - 1))
            (wireDegreeGates v c.gates - 3), g.eval σ' = true :=
          fun g hg => hsat g (List.mem_append_right _ hg)
        have hforces := fanoutChain_sat_forces v c.numWires (c.numWires + (wireDegreeGates v c.gates - 1))
          (wireDegreeGates v c.gates - 3) σ' hsat2
        have hagree_fresh : ∀ k, k + 1 < 0 + wireDegreeGates v c.gates → σ' (c.numWires + k) = σ' v := by
          intro k hk
          exact hforces k (by omega)
        have hsat_orig' : c.satisfies σ' :=
          (replaceGates_sat_iff v c.numWires 0 c.gates σ' hagree_fresh).mp hsat1
        exact (c.satisfies_of_agreesBelow hag).mpr hsat_orig'
      · intro hsat
        let σ' : Nat → Bool := fun w => if w < c.numWires then σ w else σ v
        have hag : AgreesBelow c.numWires σ σ' := fun w hw => by simp [σ', hw]
        have hsat_orig' : c.satisfies σ' := (c.satisfies_of_agreesBelow hag).mp hsat
        have hσ'v : σ' v = σ v := by simp only [σ', if_pos hv]
        refine ⟨σ', hag, ?_⟩
        intro g hg
        cases List.mem_append.mp hg with
        | inl hg1 =>
          have hagree_fresh : ∀ k, k + 1 < 0 + wireDegreeGates v c.gates → σ' (c.numWires + k) = σ' v := by
            intro k _
            rw [hσ'v]
            simp only [σ', if_neg (by omega : ¬ (c.numWires + k < c.numWires))]
          exact (replaceGates_sat_iff v c.numWires 0 c.gates σ' hagree_fresh).mpr hsat_orig' g hg1
        | inr hg2 =>
          exact fanoutChain_sat_of_const v c.numWires (c.numWires + (wireDegreeGates v c.gates - 1))
            (wireDegreeGates v c.gates - 3) σ'
            (fun k _ => by rw [hσ'v]; simp only [σ', if_neg (by omega : ¬ (c.numWires + k < c.numWires))])
            (fun k _ => by rw [hσ'v]; simp only [σ', if_neg (by omega : ¬ (c.numWires + (wireDegreeGates v c.gates - 1) + k < c.numWires))])
            g hg2
    · rw [dif_neg hv]
      have h0v := wireDegreeGates_zero_of_ge c (by omega : c.numWires ≤ v)
      exact False.elim (hd (by simp only [LocalCircuit.wireDegree, h0v]; omega))

private def sumPinCount (n : Nat) (ps : List Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumPinCount k ps + pinCountIn k ps

private theorem sumPinCount_le_length (m : Nat) (ps : List Nat) :
    sumPinCount m ps ≤ ps.length := by
  induction ps with
  | nil =>
    induction m with
    | zero => exact Nat.le_refl 0
    | succ k ih => simpa [sumPinCount, pinCountIn] using ih
  | cons p rest ih =>
    have hsplit : ∀ j, sumPinCount j (p :: rest) = (if p < j then 1 else 0) + sumPinCount j rest := by
      intro j
      induction j with
      | zero => rfl
      | succ k ihj =>
        simp only [sumPinCount, ihj, pinCountIn, List.countP_cons, beq_iff_eq]
        split <;> split <;> split <;> omega
    rw [hsplit m]
    simp only [List.length_cons]
    split <;> omega

/-- Sum of `wireDegreeGates v gs` over `v < n` is bounded by `3 * gs.length`. -/
def sumWireDeg (n : Nat) (gs : List LocalGate) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumWireDeg k gs + wireDegreeGates k gs

theorem sumWireDeg_le_three_mul (n : Nat) (gs : List LocalGate) :
    sumWireDeg n gs ≤ 3 * gs.length := by
  induction gs with
  | nil =>
    have h0 : ∀ m, sumWireDeg m [] = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => simp [sumWireDeg, wireDegreeGates, ih]
    simp [h0]
  | cons g rest ih =>
    have hadd : ∀ m, sumWireDeg m (g :: rest) = sumPinCount m g.pins + sumWireDeg m rest := by
      intro m
      induction m with
      | zero => rfl
      | succ k ihk =>
        simp only [sumWireDeg, sumPinCount, wireDegreeGates, ihk]
        omega
    rw [hadd n]
    have h1 := sumPinCount_le_length n g.pins
    have h2 := g.valence_le_three
    simp only [List.length_cons]
    omega

/-- Compile ANY `LocalCircuit` into a **strictly trivalent** local network (`isStrictlyTrivalent`:
    every gate has valence `≤ 3` AND every wire has degree `≤ 2`), iterating `splitWire` over
    all original wires `0 .. c.numWires - 1`. -/
def splitWiresUpTo (c : LocalCircuit) : Nat → LocalCircuit
  | 0 => c
  | k + 1 => splitWire (splitWiresUpTo c k) k

def circuitToStrictlyTrivalent (c : LocalCircuit) : LocalCircuit :=
  splitWiresUpTo c c.numWires

/-- **STRICT GRAPH-TRIVALENCE REDUCTION THEOREM (`theorem_circuit_to_strictly_trivalent`, `[机证]`)**:
    Every local valence-≤-3 circuit `c` compiles into a **strictly trivalent** network
    `c' = circuitToStrictlyTrivalent c` satisfying:
      1. `c'.isStrictlyTrivalent` (every gate valence `≤ 3` AND every wire degree `≤ 2`!).
      2. `c'.gates.length ≤ 4 * c.gates.length` and `c'.numWires ≤ c.numWires + 6 * c.gates.length`
         (so `c'.size ≤ c.numWires + 10 * c.gates.length ≤ 10 * c.size`).
      3. Exact satisfiability preservation on all original wires `0 .. c.numWires - 1`. -/
theorem theorem_circuit_to_strictly_trivalent (c : LocalCircuit) :
    let c' := circuitToStrictlyTrivalent c
    c'.isStrictlyTrivalent ∧
    c'.gates.length ≤ 4 * c.gates.length ∧
    c'.numWires ≤ c.numWires + 6 * c.gates.length ∧
    c.numWires ≤ c'.numWires ∧
    (∀ σ : Nat → Bool, (∃ σ', AgreesBelow c.numWires σ σ' ∧ c'.satisfies σ') ↔ c.satisfies σ) := by
  have hinv : ∀ k, k ≤ c.numWires →
      let ck := splitWiresUpTo c k
      c.numWires ≤ ck.numWires ∧
      ck.gates.length ≤ c.gates.length + sumWireDeg k c.gates ∧
      ck.numWires ≤ c.numWires + 2 * sumWireDeg k c.gates ∧
      (∀ w, w < k → ck.wireDegree w ≤ 2) ∧
      (∀ w, k ≤ w → w < c.numWires → ck.wireDegree w = c.wireDegree w) ∧
      (∀ w, c.numWires ≤ w → ck.wireDegree w ≤ 2) ∧
      (∀ σ, (∃ σ', AgreesBelow c.numWires σ σ' ∧ ck.satisfies σ') ↔ c.satisfies σ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Nat.le_refl _, by simp [splitWiresUpTo, sumWireDeg], by simp [splitWiresUpTo, sumWireDeg],
        fun _ h => by omega, fun _ _ _ => rfl, ?_, ?_⟩
      · intro w hw
        have h0 := wireDegreeGates_zero_of_ge c hw
        simp only [splitWiresUpTo, LocalCircuit.wireDegree, h0]; omega
      · intro σ
        constructor
        · rintro ⟨σ', hag, hsat⟩; exact (c.satisfies_of_agreesBelow hag).mpr hsat
        · intro hsat; exact ⟨σ, agreesBelow_refl _ _, hsat⟩
    | succ k ih =>
      intro hk
      have ⟨hge, hgl, hnw, hlt_deg, hmid_deg, hhi_deg, heq⟩ := ih (by omega)
      let ck := splitWiresUpTo c k
      have hk_orig_deg : ck.wireDegree k = c.wireDegree k := hmid_deg k (Nat.le_refl k) (by omega)
      have hck_ge : c.numWires ≤ ck.numWires := hge
      have hck_gl : ck.gates.length ≤ c.gates.length + sumWireDeg k c.gates := hgl
      have hck_nw : ck.numWires ≤ c.numWires + 2 * sumWireDeg k c.gates := hnw
      have hge' : c.numWires ≤ (splitWire ck k).numWires :=
        Nat.le_trans hck_ge (splitWire_numWires_ge ck k)
      have hgl' : (splitWire ck k).gates.length ≤ c.gates.length + sumWireDeg (k + 1) c.gates := by
        have h1 := splitWire_gates_length ck k
        rw [hk_orig_deg] at h1
        simp only [sumWireDeg, LocalCircuit.wireDegree] at h1 ⊢
        omega
      have hnw' : (splitWire ck k).numWires ≤ c.numWires + 2 * sumWireDeg (k + 1) c.gates := by
        have h1 := splitWire_numWires_le ck k
        rw [hk_orig_deg] at h1
        simp only [sumWireDeg, LocalCircuit.wireDegree] at h1 ⊢
        omega
      simp only [splitWiresUpTo]
      refine ⟨hge', hgl', hnw', ?_, ?_, ?_, ?_⟩
      · intro w hw
        by_cases hwk : w = k
        · exact (splitWire_deg ck k w).1 hwk
        · have h1 := (splitWire_deg ck k w).2.1 hwk (by omega)
          rw [h1]; exact hlt_deg w (by omega)
      · intro w hwk1 hwlt
        have hne : w ≠ k := by omega
        rw [(splitWire_deg ck k w).2.1 hne (by omega)]
        exact hmid_deg w (by omega) hwlt
      · intro w hw
        by_cases hw_ck : w < ck.numWires
        · rw [(splitWire_deg ck k w).2.1 (by omega) hw_ck]
          exact hhi_deg w hw
        · exact (splitWire_deg ck k w).2.2 (by omega)
      · intro σ
        constructor
        · rintro ⟨σ'', hag, hsat⟩
          have hsat_ck : ∃ σ', AgreesBelow ck.numWires σ'' σ' ∧ (splitWire ck k).satisfies σ' :=
            ⟨σ'', agreesBelow_refl _ _, hsat⟩
          have hck_sat : ck.satisfies σ'' := (splitWire_equisat ck k σ'').mp hsat_ck
          exact (heq σ).mp ⟨σ'', hag, hck_sat⟩
        · intro hsat
          obtain ⟨σ1, hag1, hsat1⟩ := (heq σ).mpr hsat
          obtain ⟨σ2, hag2, hsat2⟩ := (splitWire_equisat ck k σ1).mpr hsat1
          exact ⟨σ2, agreesBelow_trans hag1 (agreesBelow_mono hck_ge hag2), hsat2⟩
  have ⟨hge, hgl, hnw, hlt_deg, _, hhi_deg, heq⟩ := hinv c.numWires (Nat.le_refl _)
  have hsum := sumWireDeg_le_three_mul c.numWires c.gates
  simp only [circuitToStrictlyTrivalent]
  refine ⟨⟨fun g _ => g.valence_le_three, ?_⟩, by omega, by omega, hge, heq⟩
  intro v
  by_cases hv : v < c.numWires
  · exact hlt_deg v hv
  · exact hhi_deg v (by omega)

/-! #### Bit-Level Binary Encoding & Verified Trivalent Circuit Builder Primitives -/

/-- Little-endian binary decoding of `b` bits `f 0, ..., f (b - 1)`. -/
def natOfBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | b + 1, f => natOfBits b f + (if f b then 2 ^ b else 0)

/-- `i`-th bit of natural number `x`. -/
def bitOfNat (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1

theorem natOfBits_congr (b : Nat) {f g : Nat → Bool} (h : ∀ i, i < b → f i = g i) :
    natOfBits b f = natOfBits b g := by
  induction b with
  | zero => rfl
  | succ k ih =>
    simp only [natOfBits, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem natOfBits_lt (b : Nat) (f : Nat → Bool) : natOfBits b f < 2 ^ b := by
  induction b with
  | zero => simp [natOfBits]
  | succ k ih =>
    simp only [natOfBits, Nat.pow_succ]
    cases f k <;> simp <;> omega

theorem natOfBits_eq_zero_iff (b : Nat) (f : Nat → Bool) :
    natOfBits b f = 0 ↔ ∀ i, i < b → f i = false := by
  induction b with
  | zero => simp [natOfBits]
  | succ k ih =>
    simp only [natOfBits]
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    constructor
    · intro h i hi
      cases hfk : f k
      · simp only [hfk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        by_cases hik : i = k
        · subst hik; exact hfk
        · exact (ih.mp h) i (by omega)
      · simp only [hfk, ↓reduceIte] at h; omega
    · intro h
      have hfk : f k = false := h k (Nat.lt_succ_self k)
      rw [hfk]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih.mpr (fun i hi => h i (by omega))

theorem natOfBits_eq_iff (b : Nat) (f g : Nat → Bool) :
    natOfBits b f = natOfBits b g ↔ ∀ i, i < b → f i = g i := by
  constructor
  · induction b with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro heq i hi
      simp only [natOfBits] at heq
      have hlt1 := natOfBits_lt k f
      have hlt2 := natOfBits_lt k g
      have htop : f k = g k := by
        cases hf : f k <;> cases hg : g k <;> simp_all <;> omega
      by_cases hik : i = k
      · subst hik; exact htop
      · rw [htop] at heq
        have hlo : natOfBits k f = natOfBits k g := by omega
        exact ih hlo i (by omega)
  · exact natOfBits_congr b

theorem natOfBits_le_succ_iff (k : Nat) (f g : Nat → Bool) :
    natOfBits (k + 1) f ≤ natOfBits (k + 1) g ↔
    (f k = false ∧ g k = true) ∨ (f k = g k ∧ natOfBits k f ≤ natOfBits k g) := by
  simp only [natOfBits]
  have h1 := natOfBits_lt k f
  have h2 := natOfBits_lt k g
  cases hf : f k <;> cases hg : g k <;> simp <;> omega

theorem natOfBits_split_add (a b : Nat) (f : Nat → Bool) :
    natOfBits (a + b) f = natOfBits a f + 2 ^ a * natOfBits b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [natOfBits]
  | succ k ih =>
    rw [Nat.add_succ, natOfBits, ih, natOfBits, Nat.mul_add]
    have hpow : 2 ^ (a + k) = 2 ^ a * 2 ^ k := Nat.pow_add 2 a k
    cases f (a + k) <;> simp [hpow] <;> omega

theorem natOfBits_bitOfNat (b x : Nat) (hx : x < 2 ^ b) :
    natOfBits b (bitOfNat x) = x := by
  induction b generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ k ih =>
    simp only [natOfBits, bitOfNat]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdiv_lt : x / 2 ^ k < 2 := by
      rw [hpow] at hx
      exact Nat.div_lt_of_lt_mul (by omega)
    have hrem_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
    have hmod_bits : ∀ i, i < k → bitOfNat x i = bitOfNat (x % 2 ^ k) i := by
      intro i hi
      simp only [bitOfNat]
      have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, show i + (k - i) = k by omega]
      have hdiv_mod : (x % 2 ^ k) / 2 ^ i = (x / 2 ^ i) % 2 ^ (k - i) := by
        rw [hsplit]
        have hpos1 : 0 < 2 ^ i := Nat.two_pow_pos i
        have hpos2 : 0 < 2 ^ (k - i) := Nat.two_pow_pos (k - i)
        have h1 := Nat.div_add_mod x (2 ^ i * 2 ^ (k - i))
        have h2 := Nat.div_add_mod (x / 2 ^ i) (2 ^ (k - i))
        have h3 := Nat.div_add_mod x (2 ^ i)
        have hq : x / (2 ^ i * 2 ^ (k - i)) = (x / 2 ^ i) / 2 ^ (k - i) :=
          (Nat.div_div_eq_div_mul x (2 ^ i) (2 ^ (k - i))).symm
        have hrem_eq : x % (2 ^ i * 2 ^ (k - i)) = 2 ^ i * ((x / 2 ^ i) % 2 ^ (k - i)) + x % 2 ^ i := by
          have : 2 ^ i * 2 ^ (k - i) * (x / (2 ^ i * 2 ^ (k - i))) =
                 2 ^ i * (2 ^ (k - i) * ((x / 2 ^ i) / 2 ^ (k - i))) := by
            rw [hq, Nat.mul_assoc]
          have : 2 ^ i * (x / 2 ^ i) =
                 2 ^ i * (2 ^ (k - i) * ((x / 2 ^ i) / 2 ^ (k - i))) + 2 ^ i * ((x / 2 ^ i) % 2 ^ (k - i)) := by
            rw [← Nat.mul_add, h2]
          omega
        rw [hrem_eq, Nat.mul_add_div hpos1, Nat.div_eq_of_lt (Nat.mod_lt x hpos1), Nat.add_zero]
      rw [hdiv_mod]
      have h2div : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        have hk1 : k - i = (k - i - 1) + 1 := by omega
        have hstep : 2 ^ (k - i) = 2 ^ ((k - i - 1) + 1) := congrArg (2 ^ ·) hk1
        rw [hstep, Nat.pow_succ, Nat.mul_comm]
      rw [h2div, Nat.mod_mul_right_mod]
    have hlow : natOfBits k (bitOfNat x) = x % 2 ^ k := by
      rw [natOfBits_congr k hmod_bits, ih (x % 2 ^ k) hrem_lt]
    rw [hlow]
    have hdm := Nat.div_add_mod x (2 ^ k)
    by_cases hq0 : x / 2 ^ k = 0
    · rw [hq0] at hdm
      simp only [Nat.mul_zero, Nat.zero_add] at hdm
      have hcond : ¬ ((x / 2 ^ k % 2 == 1) = true) := by rw [hq0]; intro h; cases h
      rw [if_neg hcond, Nat.add_zero]
      exact hdm
    · have hgt : 1 ≤ x / 2 ^ k := Nat.pos_of_ne_zero hq0
      have hle : x / 2 ^ k ≤ 1 := Nat.le_of_lt_succ hdiv_lt
      have hq1 : x / 2 ^ k = 1 := Nat.le_antisymm hle hgt
      rw [hq1] at hdm
      simp only [Nat.mul_one] at hdm
      have hcond : (x / 2 ^ k % 2 == 1) = true := by rw [hq1]; rfl
      rw [if_pos hcond, Nat.add_comm]
      exact hdm

/-- Update wire assignment `σ` at wire `w` to `b`. -/
def updateWire (σ : Nat → Bool) (w : Nat) (b : Bool) : Nat → Bool :=
  fun u => if u = w then b else σ u

theorem agreesBelow_updateWire {n w : Nat} (hw : n ≤ w) (σ : Nat → Bool) (b : Bool) :
    AgreesBelow n σ (updateWire σ w b) := by
  intro u hu
  simp only [updateWire, if_neg (by omega : u ≠ w)]

/-- Non-dependent circuit builder state (`numWires` + `gates`) for fast, proof-free recursive
    gadget construction; lifted to `LocalCircuit` once `h_bounds` is proved. -/
structure RawCircuit where
  numWires : Nat
  gates    : List LocalGate

def RawCircuit.wellFormed (c : RawCircuit) : Prop :=
  ∀ g ∈ c.gates, ∀ p ∈ g.pins, p < c.numWires

def RawCircuit.satisfies (c : RawCircuit) (σ : Nat → Bool) : Prop :=
  ∀ g ∈ c.gates, g.eval σ = true

def RawCircuit.toLocalCircuit (c : RawCircuit) (hwf : c.wellFormed) : LocalCircuit :=
  { numWires := c.numWires, gates := c.gates, h_bounds := hwf }

theorem RawCircuit.satisfies_of_agreesBelow (c : RawCircuit) (hwf : c.wellFormed)
    {σ₁ σ₂ : Nat → Bool} (h : AgreesBelow c.numWires σ₁ σ₂) :
    c.satisfies σ₁ ↔ c.satisfies σ₂ := by
  constructor <;> intro hsat g hg
  · rw [← g.eval_ext (fun p hp => h p (hwf g hg p hp))]; exact hsat g hg
  · rw [g.eval_ext (fun p hp => h p (hwf g hg p hp))]; exact hsat g hg

/-- Atomic RawCircuit operations (zero dependent proofs inside definitions!). -/
def rawAddGate (c : RawCircuit) (g : LocalGate) : RawCircuit :=
  { numWires := c.numWires, gates := g :: c.gates }

def rawFresh (c : RawCircuit) (mkG : Nat → LocalGate) : RawCircuit × Nat :=
  ({ numWires := c.numWires + 1, gates := mkG c.numWires :: c.gates }, c.numWires)

def rawConst1 (c : RawCircuit) : RawCircuit × Nat := rawFresh c mkConst1
def rawNot    (c : RawCircuit) (a : Nat) : RawCircuit × Nat := rawFresh c (mkNot a)
def rawAnd    (c : RawCircuit) (a b : Nat) : RawCircuit × Nat := rawFresh c (mkAnd a b)
def rawOr     (c : RawCircuit) (a b : Nat) : RawCircuit × Nat := rawFresh c (mkOr a b)
def rawXnor   (c : RawCircuit) (a b : Nat) : RawCircuit × Nat := rawFresh c (mkXnor a b)
def rawAssert1 (c : RawCircuit) (a : Nat) : RawCircuit := rawAddGate c (mkConst1 a)
def rawAssert0 (c : RawCircuit) (a : Nat) : RawCircuit := rawAddGate c (mkConst0 a)

/-- Universal specification for a fresh-wire unary/binary/const gadget. -/
private theorem rawFresh_spec (c : RawCircuit) (mkG : Nat → LocalGate) (f : (Nat → Bool) → Bool)
    (hwf : c.wellFormed)
    (hpins : ∀ p ∈ (mkG c.numWires).pins, p < c.numWires + 1)
    (heval : ∀ σ, (mkG c.numWires).eval σ = (σ c.numWires == f σ))
    (hfext : ∀ σ₁ σ₂, AgreesBelow c.numWires σ₁ σ₂ → f σ₁ = f σ₂) :
    let r := rawFresh c mkG
    r.1.wellFormed ∧
    r.1.numWires = c.numWires + 1 ∧
    r.1.gates.length = c.gates.length + 1 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = f σ) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') := by
  refine ⟨?_, rfl, rfl, Nat.lt_succ_self _, ?_, ?_⟩
  · intro g hg p hp
    cases hg with
    | head => exact hpins p hp
    | tail _ hgr => exact Nat.lt_trans (hwf g hgr p hp) (Nat.lt_succ_self _)
  · intro σ hsat
    have h0 := hsat (mkG c.numWires) List.mem_cons_self
    rw [heval σ, beq_iff_eq] at h0
    exact ⟨fun g hg => hsat g (List.mem_cons_of_mem _ hg), h0⟩
  · intro σ hsat
    let σ' := updateWire σ c.numWires (f σ)
    have hag : AgreesBelow c.numWires σ σ' := agreesBelow_updateWire (Nat.le_refl _) σ _
    refine ⟨σ', hag, ?_⟩
    intro g hg
    cases hg with
    | head =>
      rw [heval σ', beq_iff_eq, ← hfext σ σ' hag]
      simp only [σ', updateWire, ↓reduceIte]
    | tail _ hgr =>
      exact (c.satisfies_of_agreesBelow hwf hag).mp hsat g hgr

theorem rawConst1_spec (c : RawCircuit) (hwf : c.wellFormed) :
    let r := rawConst1 c
    r.1.wellFormed ∧ r.1.numWires = c.numWires + 1 ∧ r.1.gates.length = c.gates.length + 1 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = true) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') :=
  rawFresh_spec c mkConst1 (fun _ => true) hwf
    (by intro p hp; simp [mkConst1] at hp; omega)
    (fun σ => by simp [mkConst1, LocalGate.eval])
    (fun _ _ _ => rfl)

theorem rawNot_spec (c : RawCircuit) (a : Nat) (hwf : c.wellFormed) (ha : a < c.numWires) :
    let r := rawNot c a
    r.1.wellFormed ∧ r.1.numWires = c.numWires + 1 ∧ r.1.gates.length = c.gates.length + 1 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = !(σ a)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') :=
  rawFresh_spec c (mkNot a) (fun σ => !(σ a)) hwf
    (by intro p hp; simp [mkNot] at hp; rcases hp with rfl | rfl <;> omega)
    (fun _ => rfl)
    (fun _ _ hag => by dsimp only; rw [hag a ha])

theorem rawAnd_spec (c : RawCircuit) (a b : Nat) (hwf : c.wellFormed)
    (ha : a < c.numWires) (hb : b < c.numWires) :
    let r := rawAnd c a b
    r.1.wellFormed ∧ r.1.numWires = c.numWires + 1 ∧ r.1.gates.length = c.gates.length + 1 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = (σ a && σ b)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') :=
  rawFresh_spec c (mkAnd a b) (fun σ => σ a && σ b) hwf
    (by intro p hp; simp [mkAnd] at hp; rcases hp with rfl | rfl | rfl <;> omega)
    (fun _ => rfl)
    (fun _ _ hag => by dsimp only; rw [hag a ha, hag b hb])

theorem rawOr_spec (c : RawCircuit) (a b : Nat) (hwf : c.wellFormed)
    (ha : a < c.numWires) (hb : b < c.numWires) :
    let r := rawOr c a b
    r.1.wellFormed ∧ r.1.numWires = c.numWires + 1 ∧ r.1.gates.length = c.gates.length + 1 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = (σ a || σ b)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') :=
  rawFresh_spec c (mkOr a b) (fun σ => σ a || σ b) hwf
    (by intro p hp; simp [mkOr] at hp; rcases hp with rfl | rfl | rfl <;> omega)
    (fun _ => rfl)
    (fun _ _ hag => by dsimp only; rw [hag a ha, hag b hb])

theorem rawXnor_spec (c : RawCircuit) (a b : Nat) (hwf : c.wellFormed)
    (ha : a < c.numWires) (hb : b < c.numWires) :
    let r := rawXnor c a b
    r.1.wellFormed ∧ r.1.numWires = c.numWires + 1 ∧ r.1.gates.length = c.gates.length + 1 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = (σ a == σ b)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') :=
  rawFresh_spec c (mkXnor a b) (fun σ => σ a == σ b) hwf
    (by intro p hp; simp [mkXnor] at hp; rcases hp with rfl | rfl | rfl <;> omega)
    (fun _ => rfl)
    (fun _ _ hag => by dsimp only; rw [hag a ha, hag b hb])

theorem rawAssert1_spec (c : RawCircuit) (a : Nat) (hwf : c.wellFormed) (ha : a < c.numWires) :
    (rawAssert1 c a).wellFormed ∧
    (rawAssert1 c a).numWires = c.numWires ∧
    (rawAssert1 c a).gates.length = c.gates.length + 1 ∧
    (∀ σ, (rawAssert1 c a).satisfies σ ↔ c.satisfies σ ∧ σ a = true) := by
  refine ⟨?_, rfl, rfl, fun σ => ?_⟩
  · intro g hg p hp
    cases hg with
    | head => simp only [mkConst1, List.mem_singleton] at hp; subst hp; exact ha
    | tail _ hgr => exact hwf g hgr p hp
  · constructor
    · intro hsat; exact ⟨fun g hg => hsat g (List.mem_cons_of_mem _ hg), hsat (mkConst1 a) List.mem_cons_self⟩
    · rintro ⟨hsat, ha1⟩ g hg
      cases hg with
      | head => exact ha1
      | tail _ hgr => exact hsat g hgr

theorem rawAssert0_spec (c : RawCircuit) (a : Nat) (hwf : c.wellFormed) (ha : a < c.numWires) :
    (rawAssert0 c a).wellFormed ∧
    (rawAssert0 c a).numWires = c.numWires ∧
    (rawAssert0 c a).gates.length = c.gates.length + 1 ∧
    (∀ σ, (rawAssert0 c a).satisfies σ ↔ c.satisfies σ ∧ σ a = false) := by
  refine ⟨?_, rfl, rfl, fun σ => ?_⟩
  · intro g hg p hp
    cases hg with
    | head => simp only [mkConst0, List.mem_singleton] at hp; subst hp; exact ha
    | tail _ hgr => exact hwf g hgr p hp
  · constructor
    · intro hsat
      have h0 := hsat (mkConst0 a) List.mem_cons_self
      simp only [mkConst0, LocalGate.eval, Bool.not_eq_true'] at h0
      exact ⟨fun g hg => hsat g (List.mem_cons_of_mem _ hg), h0⟩
    · rintro ⟨hsat, ha0⟩ g hg
      cases hg with
      | head => simp [mkConst0, LocalGate.eval, ha0]
      | tail _ hgr => exact hsat g hgr

/-- 2-to-1 MUX gadget (`4` gates, `4` wires): `out = if sel then b else a`. -/
def rawMux (c : RawCircuit) (sel a b : Nat) : RawCircuit × Nat :=
  let r1 := rawNot c sel
  let r2 := rawAnd r1.1 r1.2 a
  let r3 := rawAnd r2.1 sel b
  rawOr r3.1 r2.2 r3.2

theorem rawMux_spec (c : RawCircuit) (sel a b : Nat) (hwf : c.wellFormed)
    (hs : sel < c.numWires) (ha : a < c.numWires) (hb : b < c.numWires) :
    let r := rawMux c sel a b
    r.1.wellFormed ∧ r.1.numWires = c.numWires + 4 ∧ r.1.gates.length = c.gates.length + 4 ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧ σ r.2 = if σ sel then σ b else σ a) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') := by
  simp only [rawMux]
  let r1 := rawNot c sel
  have h1 := rawNot_spec c sel hwf hs
  change r1.1.wellFormed ∧ r1.1.numWires = c.numWires + 1 ∧ r1.1.gates.length = c.gates.length + 1 ∧
    r1.2 < r1.1.numWires ∧ (∀ σ, r1.1.satisfies σ → c.satisfies σ ∧ σ r1.2 = !(σ sel)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r1.1.satisfies σ') at h1
  let r2 := rawAnd r1.1 r1.2 a
  have h2 := rawAnd_spec r1.1 r1.2 a h1.1 h1.2.2.2.1 (by omega)
  change r2.1.wellFormed ∧ r2.1.numWires = r1.1.numWires + 1 ∧ r2.1.gates.length = r1.1.gates.length + 1 ∧
    r2.2 < r2.1.numWires ∧ (∀ σ, r2.1.satisfies σ → r1.1.satisfies σ ∧ σ r2.2 = (σ r1.2 && σ a)) ∧
    (∀ σ, r1.1.satisfies σ → ∃ σ', AgreesBelow r1.1.numWires σ σ' ∧ r2.1.satisfies σ') at h2
  let r3 := rawAnd r2.1 sel b
  have h3 := rawAnd_spec r2.1 sel b h2.1 (by omega) (by omega)
  change r3.1.wellFormed ∧ r3.1.numWires = r2.1.numWires + 1 ∧ r3.1.gates.length = r2.1.gates.length + 1 ∧
    r3.2 < r3.1.numWires ∧ (∀ σ, r3.1.satisfies σ → r2.1.satisfies σ ∧ σ r3.2 = (σ sel && σ b)) ∧
    (∀ σ, r2.1.satisfies σ → ∃ σ', AgreesBelow r2.1.numWires σ σ' ∧ r3.1.satisfies σ') at h3
  have h4 := rawOr_spec r3.1 r2.2 r3.2 h3.1 (by omega) h3.2.2.2.1
  have h4_nw : (rawOr r3.1 r2.2 r3.2).1.numWires = r3.1.numWires + 1 := h4.2.1
  have h4_gl : (rawOr r3.1 r2.2 r3.2).1.gates.length = r3.1.gates.length + 1 := h4.2.2.1
  refine ⟨h4.1,
    by change (rawOr r3.1 r2.2 r3.2).1.numWires = c.numWires + 4; omega,
    by change (rawOr r3.1 r2.2 r3.2).1.gates.length = c.gates.length + 4; omega,
    h4.2.2.2.1, ?_, ?_⟩
  · intro σ hsat
    have ⟨hs3, ho4⟩ := h4.2.2.2.2.1 σ hsat
    have ⟨hs2, ho3⟩ := h3.2.2.2.2.1 σ hs3
    have ⟨hs1, ho2⟩ := h2.2.2.2.2.1 σ hs2
    have ⟨hs0, ho1⟩ := h1.2.2.2.2.1 σ hs1
    refine ⟨hs0, ?_⟩
    rw [ho4, ho2, ho3, ho1]
    cases σ sel <;> cases σ a <;> cases σ b <;> rfl
  · intro σ hsat
    obtain ⟨σ1, hag1, hs1⟩ := h1.2.2.2.2.2 σ hsat
    obtain ⟨σ2, hag2, hs2⟩ := h2.2.2.2.2.2 σ1 hs1
    obtain ⟨σ3, hag3, hs3⟩ := h3.2.2.2.2.2 σ2 hs2
    obtain ⟨σ4, hag4, hs4⟩ := h4.2.2.2.2.2 σ3 hs3
    exact ⟨σ4, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
      (agreesBelow_trans (agreesBelow_mono (by omega) hag3) (agreesBelow_mono (by omega) hag4))), hs4⟩

/-- `b`-bit word equality gadget (`2*b + 1` gates, `2*b + 1` wires). -/
def rawWordEq (c : RawCircuit) : Nat → (Nat → Nat) → (Nat → Nat) → RawCircuit × Nat
  | 0, _, _ => rawConst1 c
  | k + 1, u, v =>
      let rPrev := rawWordEq c k u v
      let rBit := rawXnor rPrev.1 (u k) (v k)
      rawAnd rBit.1 rPrev.2 rBit.2

theorem rawWordEq_spec (c : RawCircuit) (b : Nat) (u v : Nat → Nat) (hwf : c.wellFormed)
    (hu : ∀ i, i < b → u i < c.numWires) (hv : ∀ i, i < b → v i < c.numWires) :
    let r := rawWordEq c b u v
    r.1.wellFormed ∧ r.1.numWires = c.numWires + (2 * b + 1) ∧
    r.1.gates.length = c.gates.length + (2 * b + 1) ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧
      σ r.2 = decide (natOfBits b (fun i => σ (u i)) = natOfBits b (fun i => σ (v i)))) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') := by
  induction b with
  | zero =>
    have h := rawConst1_spec c hwf
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    intro σ hsat
    have ⟨hs, ho⟩ := h.2.2.2.2.1 σ hsat
    exact ⟨hs, by simp only [natOfBits]; exact ho⟩
  | succ k ih =>
    simp only [rawWordEq]
    have hp := ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
    have hbit := rawXnor_spec (rawWordEq c k u v).1 (u k) (v k) hp.1
      (Nat.lt_of_lt_of_le (hu k (Nat.lt_succ_self k)) (by omega))
      (Nat.lt_of_lt_of_le (hv k (Nat.lt_succ_self k)) (by omega))
    have hand := rawAnd_spec (rawXnor (rawWordEq c k u v).1 (u k) (v k)).1 (rawWordEq c k u v).2
      (rawXnor (rawWordEq c k u v).1 (u k) (v k)).2 hbit.1
      (Nat.lt_trans hp.2.2.2.1 (by omega)) hbit.2.2.2.1
    refine ⟨hand.1, by omega, by omega, hand.2.2.2.1, ?_, ?_⟩
    · intro σ hsat
      have ⟨hs_b, ho_a⟩ := hand.2.2.2.2.1 σ hsat
      have ⟨hs_p, ho_b⟩ := hbit.2.2.2.2.1 σ hs_b
      have ⟨hs_c, ho_p⟩ := hp.2.2.2.2.1 σ hs_p
      refine ⟨hs_c, ?_⟩
      rw [ho_a, ho_p, ho_b]
      have hiff : natOfBits (k + 1) (fun i => σ (u i)) = natOfBits (k + 1) (fun i => σ (v i)) ↔
                  natOfBits k (fun i => σ (u i)) = natOfBits k (fun i => σ (v i)) ∧ σ (u k) = σ (v k) := by
        rw [natOfBits_eq_iff, natOfBits_eq_iff]
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ i hi
          by_cases hik : i = k
          · subst hik; exact h2
          · exact h1 i (by omega)
      by_cases h1 : natOfBits k (fun i => σ (u i)) = natOfBits k (fun i => σ (v i)) <;>
      by_cases h2 : σ (u k) = σ (v k) <;>
      simp [h1, h2, hiff]
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hp.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hbit.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hand.2.2.2.2.2 σ2 hs2
      exact ⟨σ3, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
        (agreesBelow_mono (by omega) hag3)), hs3⟩

/-- `b`-bit word zero test gadget (`2*b + 1` gates, `2*b + 1` wires). -/
def rawWordZero (c : RawCircuit) : Nat → (Nat → Nat) → RawCircuit × Nat
  | 0, _ => rawConst1 c
  | k + 1, u =>
      let rPrev := rawWordZero c k u
      let rNot := rawNot rPrev.1 (u k)
      rawAnd rNot.1 rPrev.2 rNot.2

theorem rawWordZero_spec (c : RawCircuit) (b : Nat) (u : Nat → Nat) (hwf : c.wellFormed)
    (hu : ∀ i, i < b → u i < c.numWires) :
    let r := rawWordZero c b u
    r.1.wellFormed ∧ r.1.numWires = c.numWires + (2 * b + 1) ∧
    r.1.gates.length = c.gates.length + (2 * b + 1) ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧
      σ r.2 = decide (natOfBits b (fun i => σ (u i)) = 0)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') := by
  induction b with
  | zero =>
    have h := rawConst1_spec c hwf
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    intro σ hsat
    have ⟨hs, ho⟩ := h.2.2.2.2.1 σ hsat
    exact ⟨hs, by simp only [natOfBits]; exact ho⟩
  | succ k ih =>
    simp only [rawWordZero]
    have hp := ih (fun i hi => hu i (by omega))
    have hnot := rawNot_spec (rawWordZero c k u).1 (u k) hp.1
      (Nat.lt_of_lt_of_le (hu k (Nat.lt_succ_self k)) (by omega))
    have hand := rawAnd_spec (rawNot (rawWordZero c k u).1 (u k)).1 (rawWordZero c k u).2
      (rawNot (rawWordZero c k u).1 (u k)).2 hnot.1
      (Nat.lt_trans hp.2.2.2.1 (by omega)) hnot.2.2.2.1
    refine ⟨hand.1, by omega, by omega, hand.2.2.2.1, ?_, ?_⟩
    · intro σ hsat
      have ⟨hs_n, ho_a⟩ := hand.2.2.2.2.1 σ hsat
      have ⟨hs_p, ho_n⟩ := hnot.2.2.2.2.1 σ hs_n
      have ⟨hs_c, ho_p⟩ := hp.2.2.2.2.1 σ hs_p
      refine ⟨hs_c, ?_⟩
      rw [ho_a, ho_p, ho_n]
      have hiff : natOfBits (k + 1) (fun i => σ (u i)) = 0 ↔
                  natOfBits k (fun i => σ (u i)) = 0 ∧ σ (u k) = false := by
        rw [natOfBits_eq_zero_iff, natOfBits_eq_zero_iff]
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ i hi
          by_cases hik : i = k
          · subst hik; exact h2
          · exact h1 i (by omega)
      by_cases h1 : natOfBits k (fun i => σ (u i)) = 0 <;>
      cases h2 : σ (u k) <;>
      simp [h1, h2, hiff]
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hp.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hnot.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hand.2.2.2.2.2 σ2 hs2
      exact ⟨σ3, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
        (agreesBelow_mono (by omega) hag3)), hs3⟩

/-- `b`-bit unsigned `≤` comparator gadget (`5*b + 1` gates, `5*b + 1` wires). -/
def rawWordLe (c : RawCircuit) : Nat → (Nat → Nat) → (Nat → Nat) → RawCircuit × Nat
  | 0, _, _ => rawConst1 c
  | k + 1, u, v =>
      let rPrev := rawWordLe c k u v
      let rNa := rawNot rPrev.1 (u k)
      let rLt := rawAnd rNa.1 rNa.2 (v k)
      let rEq := rawXnor rLt.1 (u k) (v k)
      let rEqLe := rawAnd rEq.1 rEq.2 rPrev.2
      rawOr rEqLe.1 rLt.2 rEqLe.2

theorem rawWordLe_spec (c : RawCircuit) (b : Nat) (u v : Nat → Nat) (hwf : c.wellFormed)
    (hu : ∀ i, i < b → u i < c.numWires) (hv : ∀ i, i < b → v i < c.numWires) :
    let r := rawWordLe c b u v
    r.1.wellFormed ∧ r.1.numWires = c.numWires + (5 * b + 1) ∧
    r.1.gates.length = c.gates.length + (5 * b + 1) ∧
    r.2 < r.1.numWires ∧
    (∀ σ, r.1.satisfies σ → c.satisfies σ ∧
      σ r.2 = decide (natOfBits b (fun i => σ (u i)) ≤ natOfBits b (fun i => σ (v i)))) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ r.1.satisfies σ') := by
  induction b with
  | zero =>
    have h := rawConst1_spec c hwf
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    intro σ hsat
    have ⟨hs, ho⟩ := h.2.2.2.2.1 σ hsat
    exact ⟨hs, by simp only [natOfBits]; exact ho⟩
  | succ k ih =>
    simp only [rawWordLe]
    have hp := ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
    have hna := rawNot_spec (rawWordLe c k u v).1 (u k) hp.1
      (Nat.lt_of_lt_of_le (hu k (Nat.lt_succ_self k)) (by omega))
    have hlt := rawAnd_spec (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k) hna.1 hna.2.2.2.1
      (Nat.lt_of_lt_of_le (hv k (Nat.lt_succ_self k)) (by omega))
    have heq := rawXnor_spec (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k) hlt.1
      (Nat.lt_of_lt_of_le (hu k (Nat.lt_succ_self k)) (by omega))
      (Nat.lt_of_lt_of_le (hv k (Nat.lt_succ_self k)) (by omega))
    have heqle := rawAnd_spec (rawXnor (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k)).1
      (rawXnor (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k)).2
      (rawWordLe c k u v).2 heq.1 heq.2.2.2.1
      (Nat.lt_of_lt_of_le hp.2.2.2.1 (by omega))
    have hor := rawOr_spec (rawAnd (rawXnor (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k)).1
      (rawXnor (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k)).2
      (rawWordLe c k u v).2).1
      (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).2
      (rawAnd (rawXnor (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k)).1
      (rawXnor (rawAnd (rawNot (rawWordLe c k u v).1 (u k)).1
      (rawNot (rawWordLe c k u v).1 (u k)).2 (v k)).1 (u k) (v k)).2
      (rawWordLe c k u v).2).2 heqle.1
      (Nat.lt_of_lt_of_le hlt.2.2.2.1 (by omega)) heqle.2.2.2.1
    refine ⟨hor.1, by omega, by omega, hor.2.2.2.1, ?_, ?_⟩
    · intro σ hsat
      have ⟨hs4, ho5⟩ := hor.2.2.2.2.1 σ hsat
      have ⟨hs3, ho4⟩ := heqle.2.2.2.2.1 σ hs4
      have ⟨hs2, ho3⟩ := heq.2.2.2.2.1 σ hs3
      have ⟨hs1, ho2⟩ := hlt.2.2.2.2.1 σ hs2
      have ⟨hs0, ho1⟩ := hna.2.2.2.2.1 σ hs1
      have ⟨hsc, hop⟩ := hp.2.2.2.2.1 σ hs0
      refine ⟨hsc, ?_⟩
      rw [ho5, ho2, ho4, ho3, ho1, hop]
      have hiff := natOfBits_le_succ_iff k (fun i => σ (u i)) (fun i => σ (v i))
      cases h1 : σ (u k) <;> cases h2 : σ (v k) <;>
        by_cases h3 : natOfBits k (fun i => σ (u i)) ≤ natOfBits k (fun i => σ (v i)) <;>
        simp [h1, h2, h3, hiff]
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hp.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hna.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hlt.2.2.2.2.2 σ2 hs2
      obtain ⟨σ4, hag4, hs4⟩ := heq.2.2.2.2.2 σ3 hs3
      obtain ⟨σ5, hag5, hs5⟩ := heqle.2.2.2.2.2 σ4 hs4
      obtain ⟨σ6, hag6, hs6⟩ := hor.2.2.2.2.2 σ5 hs5
      exact ⟨σ6, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
        (agreesBelow_trans (agreesBelow_mono (by omega) hag3)
        (agreesBelow_trans (agreesBelow_mono (by omega) hag4)
        (agreesBelow_trans (agreesBelow_mono (by omega) hag5)
        (agreesBelow_mono (by omega) hag6))))), hs6⟩

/-- Record bit-width for a `w`-bit `W1` Word-RAM:
    `time (w+1 bits) ++ addr (w+1 bits) ++ isWrite (1 bit) ++ valBefore (w bits) ++ valAfter (w bits) = 4*w + 3` bits. -/
def recBits (w : Nat) : Nat := 4 * w + 3

/-- Decode a `MemAccess` from a record wire map `r : Nat → Nat` under bit assignment `σ`. -/
def decodeRec (w : Nat) (r : Nat → Nat) (σ : Nat → Bool) : MemAccess :=
  { time      := natOfBits (w + 1) (fun i => σ (r i))
    addr      := natOfBits (w + 1) (fun i => σ (r (w + 1 + i)))
    isWrite   := σ (r (2 * w + 2))
    valBefore := natOfBits w (fun i => σ (r (2 * w + 3 + i)))
    valAfter  := natOfBits w (fun i => σ (r (3 * w + 3 + i))) }

theorem decodeRec_ext (w : Nat) (r : Nat → Nat) {σ₁ σ₂ : Nat → Bool}
    (h : ∀ j, j < recBits w → σ₁ (r j) = σ₂ (r j)) :
    decodeRec w r σ₁ = decodeRec w r σ₂ := by
  simp only [decodeRec, recBits] at h ⊢
  congr 1
  · exact natOfBits_congr (w + 1) (fun i hi => h i (by omega))
  · exact natOfBits_congr (w + 1) (fun i hi => h (w + 1 + i) (by omega))
  · exact h (2 * w + 2) (by omega)
  · exact natOfBits_congr w (fun i hi => h (2 * w + 3 + i) (by omega))
  · exact natOfBits_congr w (fun i hi => h (3 * w + 3 + i) (by omega))

theorem decodeRec_congr_wires (w : Nat) (r1 r2 : Nat → Nat) (σ : Nat → Bool)
    (h : ∀ j, j < recBits w → σ (r1 j) = σ (r2 j)) :
    decodeRec w r1 σ = decodeRec w r2 σ := by
  simp only [decodeRec, recBits] at h ⊢
  congr 1
  · exact natOfBits_congr (w + 1) (fun i hi => h i (by omega))
  · exact natOfBits_congr (w + 1) (fun i hi => h (w + 1 + i) (by omega))
  · exact h (2 * w + 2) (by omega)
  · exact natOfBits_congr w (fun i hi => h (2 * w + 3 + i) (by omega))
  · exact natOfBits_congr w (fun i hi => h (3 * w + 3 + i) (by omega))

/-- Key property of `(time, addr)` bit layout: unsigned `2*(w+1)`-bit `≤` IS `addrTimeLe`! -/
theorem addrTimeLe_decodeRec_iff (w : Nat) (r1 r2 : Nat → Nat) (σ : Nat → Bool) :
    addrTimeLe (decodeRec w r1 σ) (decodeRec w r2 σ) =
    decide (natOfBits (2 * (w + 1)) (fun i => σ (r1 i)) ≤
            natOfBits (2 * (w + 1)) (fun i => σ (r2 i))) := by
  have h2w : 2 * (w + 1) = (w + 1) + (w + 1) := by omega
  rw [h2w, natOfBits_split_add (w + 1) (w + 1) (fun i => σ (r1 i)),
      natOfBits_split_add (w + 1) (w + 1) (fun i => σ (r2 i))]
  have ht1 : natOfBits (w + 1) (fun i => σ (r1 i)) < 2 ^ (w + 1) := natOfBits_lt _ _
  have ht2 : natOfBits (w + 1) (fun i => σ (r2 i)) < 2 ^ (w + 1) := natOfBits_lt _ _
  have hpos : 0 < 2 ^ (w + 1) := Nat.two_pow_pos (w + 1)
  let a1 := natOfBits (w + 1) (fun i => σ (r1 (w + 1 + i)))
  let a2 := natOfBits (w + 1) (fun i => σ (r2 (w + 1 + i)))
  let t1 := natOfBits (w + 1) (fun i => σ (r1 i))
  let t2 := natOfBits (w + 1) (fun i => σ (r2 i))
  have hiff : (a1 < a2 ∨ (a1 = a2 ∧ t1 ≤ t2)) ↔ t1 + 2 ^ (w + 1) * a1 ≤ t2 + 2 ^ (w + 1) * a2 := by
    constructor
    · rintro (h | ⟨ha, ht⟩)
      · have h1 : a1 + 1 ≤ a2 := h
        have h2 : 2 ^ (w + 1) * (a1 + 1) ≤ 2 ^ (w + 1) * a2 := Nat.mul_le_mul_left _ h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      · rw [ha]; omega
    · intro hle
      by_cases hlt : a1 < a2
      · exact Or.inl hlt
      · by_cases heq : a1 = a2
        · rw [heq] at hle; exact Or.inr ⟨heq, by omega⟩
        · have hgt : a2 + 1 ≤ a1 := by omega
          have h2 : 2 ^ (w + 1) * (a2 + 1) ≤ 2 ^ (w + 1) * a1 := Nat.mul_le_mul_left _ hgt
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
  have b_eq : ∀ (x y : Bool), (x = true ↔ y = true) → x = y := by
    intro x y h; cases x <;> cases y <;> simp_all
  apply b_eq
  rw [addrTimeLe_iff, decide_eq_true_eq]
  simp only [AddrTimeLeProp, decodeRec]
  exact hiff

/-- Conditional swap of `m` bit-pairs `(r1 j, r2 j)` controlled by `swap` (`8 * m` gates, `8 * m` wires). -/
def rawSwapBits (c : RawCircuit) (swap : Nat) (r1 r2 : Nat → Nat) :
    Nat → RawCircuit × (Nat → Nat) × (Nat → Nat)
  | 0 => (c, fun _ => 0, fun _ => 0)
  | m + 1 =>
      let prev := rawSwapBits c swap r1 r2 m
      let mx1 := rawMux prev.1 swap (r1 m) (r2 m)
      let mx2 := rawMux mx1.1 swap (r2 m) (r1 m)
      (mx2.1,
       fun j => if j = m then mx1.2 else prev.2.1 j,
       fun j => if j = m then mx2.2 else prev.2.2 j)

theorem rawSwapBits_spec (c : RawCircuit) (swap : Nat) (r1 r2 : Nat → Nat) (m : Nat)
    (hwf : c.wellFormed) (hsw : swap < c.numWires)
    (hr1 : ∀ j, j < m → r1 j < c.numWires) (hr2 : ∀ j, j < m → r2 j < c.numWires) :
    let res := rawSwapBits c swap r1 r2 m
    res.1.wellFormed ∧
    res.1.numWires = c.numWires + 8 * m ∧
    res.1.gates.length = c.gates.length + 8 * m ∧
    (∀ j, j < m → res.2.1 j < res.1.numWires ∧ res.2.2 j < res.1.numWires) ∧
    (∀ σ, res.1.satisfies σ → c.satisfies σ ∧
      ∀ j, j < m →
        σ (res.2.1 j) = (if σ swap then σ (r2 j) else σ (r1 j)) ∧
        σ (res.2.2 j) = (if σ swap then σ (r1 j) else σ (r2 j))) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ res.1.satisfies σ') := by
  induction m with
  | zero =>
    refine ⟨hwf, by simp [rawSwapBits], by simp [rawSwapBits], fun _ h => by omega,
      fun σ h => ⟨h, fun _ hlt => by omega⟩,
      fun σ h => ⟨σ, agreesBelow_refl _ _, h⟩⟩
  | succ m ih =>
    simp only [rawSwapBits]
    have hp := ih (fun j hj => hr1 j (by omega)) (fun j hj => hr2 j (by omega))
    have hm1 := rawMux_spec (rawSwapBits c swap r1 r2 m).1 swap (r1 m) (r2 m) hp.1
      (Nat.lt_of_lt_of_le hsw (by omega))
      (Nat.lt_of_lt_of_le (hr1 m (Nat.lt_succ_self m)) (by omega))
      (Nat.lt_of_lt_of_le (hr2 m (Nat.lt_succ_self m)) (by omega))
    have hm2 := rawMux_spec (rawMux (rawSwapBits c swap r1 r2 m).1 swap (r1 m) (r2 m)).1 swap (r2 m) (r1 m) hm1.1
      (Nat.lt_of_lt_of_le hsw (by omega))
      (Nat.lt_of_lt_of_le (hr2 m (Nat.lt_succ_self m)) (by omega))
      (Nat.lt_of_lt_of_le (hr1 m (Nat.lt_succ_self m)) (by omega))
    refine ⟨hm2.1, by omega, by omega, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; simp only [↓reduceIte]; exact ⟨by omega, hm2.2.2.2.1⟩
      · simp only [hjm, ↓reduceIte]
        have ⟨hb1, hb2⟩ := hp.2.2.2.1 j (by omega)
        exact ⟨by omega, by omega⟩
    · intro σ hsat
      have ⟨hs1, ho2⟩ := hm2.2.2.2.2.1 σ hsat
      have ⟨hsp, ho1⟩ := hm1.2.2.2.2.1 σ hs1
      have ⟨hsc, hop⟩ := hp.2.2.2.2.1 σ hsp
      refine ⟨hsc, ?_⟩
      intro j hj
      by_cases hjm : j = m
      · subst hjm; simp only [↓reduceIte]; exact ⟨ho1, ho2⟩
      · simp only [hjm, ↓reduceIte]; exact hop j (by omega)
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hp.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hm1.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hm2.2.2.2.2.2 σ2 hs2
      exact ⟨σ3, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
        (agreesBelow_mono (by omega) hag3)), hs3⟩

/-- Concrete bit-level record comparator gadget for a single Batcher comparator `(i, j, asc)`
    (`42*w + 36` trivalent gates, `42*w + 36` fresh wires!). -/
def rawRecordComp (c : RawCircuit) (w : Nat) (r1 r2 : Nat → Nat) (asc : Bool) :
    RawCircuit × (Nat → Nat) × (Nat → Nat) :=
  let rOk := if asc then rawWordLe c (2 * (w + 1)) r1 r2 else rawWordLe c (2 * (w + 1)) r2 r1
  let rSw := rawNot rOk.1 rOk.2
  rawSwapBits rSw.1 rSw.2 r1 r2 (recBits w)

theorem rawRecordComp_spec (c : RawCircuit) (w : Nat) (r1 r2 : Nat → Nat) (asc : Bool)
    (hwf : c.wellFormed)
    (hr1 : ∀ j, j < recBits w → r1 j < c.numWires)
    (hr2 : ∀ j, j < recBits w → r2 j < c.numWires) :
    let res := rawRecordComp c w r1 r2 asc
    res.1.wellFormed ∧
    res.1.numWires = c.numWires + (42 * w + 36) ∧
    res.1.gates.length = c.gates.length + (42 * w + 36) ∧
    (∀ j, j < recBits w → res.2.1 j < res.1.numWires ∧ res.2.2 j < res.1.numWires) ∧
    (∀ σ, res.1.satisfies σ → c.satisfies σ ∧
      let a := decodeRec w r1 σ
      let b := decodeRec w r2 σ
      let ok := if asc then addrTimeLe a b else addrTimeLe b a
      decodeRec w res.2.1 σ = (if ok then a else b) ∧
      decodeRec w res.2.2 σ = (if ok then b else a)) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ res.1.satisfies σ') := by
  have hkey1 : ∀ i, i < 2 * (w + 1) → r1 i < c.numWires := fun i hi => hr1 i (by simp [recBits]; omega)
  have hkey2 : ∀ i, i < 2 * (w + 1) → r2 i < c.numWires := fun i hi => hr2 i (by simp [recBits]; omega)
  cases asc
  · simp only [rawRecordComp, Bool.false_eq_true, ↓reduceIte]
    have hle := rawWordLe_spec c (2 * (w + 1)) r2 r1 hwf hkey2 hkey1
    have hsw := rawNot_spec (rawWordLe c (2 * (w + 1)) r2 r1).1 (rawWordLe c (2 * (w + 1)) r2 r1).2 hle.1 hle.2.2.2.1
    have hsp := rawSwapBits_spec (rawNot (rawWordLe c (2 * (w + 1)) r2 r1).1 (rawWordLe c (2 * (w + 1)) r2 r1).2).1
      (rawNot (rawWordLe c (2 * (w + 1)) r2 r1).1 (rawWordLe c (2 * (w + 1)) r2 r1).2).2 r1 r2 (recBits w) hsw.1 hsw.2.2.2.1
      (fun j hj => Nat.lt_of_lt_of_le (hr1 j hj) (by omega))
      (fun j hj => Nat.lt_of_lt_of_le (hr2 j hj) (by omega))
    have hnw1 := hle.2.1; have hgl1 := hle.2.2.1
    have hnw2 := hsw.2.1; have hgl2 := hsw.2.2.1
    have hnw3 := hsp.2.1; have hgl3 := hsp.2.2.1
    refine ⟨hsp.1, by simp only [recBits] at hnw3 ⊢; omega, by simp only [recBits] at hgl3 ⊢; omega, hsp.2.2.2.1, ?_, ?_⟩
    · intro σ hsat
      have ⟨hssw, hbits⟩ := hsp.2.2.2.2.1 σ hsat
      have ⟨hsok, hosw⟩ := hsw.2.2.2.2.1 σ hssw
      have ⟨hsc, hook⟩ := hle.2.2.2.2.1 σ hsok
      refine ⟨hsc, ?_, ?_⟩
      · rw [addrTimeLe_decodeRec_iff, ← hook]
        cases hok : σ (rawWordLe c (2 * (w + 1)) r2 r1).2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).1; rw [hosw, hok] at this; exact this
        · simp only [↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).1; rw [hosw, hok] at this; exact this
      · rw [addrTimeLe_decodeRec_iff, ← hook]
        cases hok : σ (rawWordLe c (2 * (w + 1)) r2 r1).2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).2; rw [hosw, hok] at this; exact this
        · simp only [↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).2; rw [hosw, hok] at this; exact this
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hle.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hsw.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hsp.2.2.2.2.2 σ2 hs2
      exact ⟨σ3, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
        (agreesBelow_mono (by omega) hag3)), hs3⟩
  · simp only [rawRecordComp, ↓reduceIte]
    have hle := rawWordLe_spec c (2 * (w + 1)) r1 r2 hwf hkey1 hkey2
    have hsw := rawNot_spec (rawWordLe c (2 * (w + 1)) r1 r2).1 (rawWordLe c (2 * (w + 1)) r1 r2).2 hle.1 hle.2.2.2.1
    have hsp := rawSwapBits_spec (rawNot (rawWordLe c (2 * (w + 1)) r1 r2).1 (rawWordLe c (2 * (w + 1)) r1 r2).2).1
      (rawNot (rawWordLe c (2 * (w + 1)) r1 r2).1 (rawWordLe c (2 * (w + 1)) r1 r2).2).2 r1 r2 (recBits w) hsw.1 hsw.2.2.2.1
      (fun j hj => Nat.lt_of_lt_of_le (hr1 j hj) (by omega))
      (fun j hj => Nat.lt_of_lt_of_le (hr2 j hj) (by omega))
    have hnw1 := hle.2.1; have hgl1 := hle.2.2.1
    have hnw2 := hsw.2.1; have hgl2 := hsw.2.2.1
    have hnw3 := hsp.2.1; have hgl3 := hsp.2.2.1
    refine ⟨hsp.1, by simp only [recBits] at hnw3 ⊢; omega, by simp only [recBits] at hgl3 ⊢; omega, hsp.2.2.2.1, ?_, ?_⟩
    · intro σ hsat
      have ⟨hssw, hbits⟩ := hsp.2.2.2.2.1 σ hsat
      have ⟨hsok, hosw⟩ := hsw.2.2.2.2.1 σ hssw
      have ⟨hsc, hook⟩ := hle.2.2.2.2.1 σ hsok
      refine ⟨hsc, ?_, ?_⟩
      · rw [addrTimeLe_decodeRec_iff, ← hook]
        cases hok : σ (rawWordLe c (2 * (w + 1)) r1 r2).2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).1; rw [hosw, hok] at this; exact this
        · simp only [↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).1; rw [hosw, hok] at this; exact this
      · rw [addrTimeLe_decodeRec_iff, ← hook]
        cases hok : σ (rawWordLe c (2 * (w + 1)) r1 r2).2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).2; rw [hosw, hok] at this; exact this
        · simp only [↓reduceIte]
          apply decodeRec_congr_wires; intro j hj; have := (hbits j hj).2; rw [hosw, hok] at this; exact this
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hle.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hsw.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hsp.2.2.2.2.2 σ2 hs2
      exact ⟨σ3, agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
        (agreesBelow_mono (by omega) hag3)), hs3⟩

/-- Compile an entire comparator network `net : List Comparator` onto `slots : List (Nat → Nat)`
    of bit-level records (`net.length * (42*w + 36)` trivalent gates!). -/
def rawCompileCompNet (w : Nat) : List Comparator → RawCircuit → List (Nat → Nat) → RawCircuit × List (Nat → Nat)
  | [], c, slots => (c, slots)
  | comp :: rest, c, slots =>
      if hi : comp.i < slots.length then
        if hj : comp.j < slots.length then
          let r1 := slots[comp.i]
          let r2 := slots[comp.j]
          let res := rawRecordComp c w r1 r2 comp.asc
          let slots' := (slots.set comp.i res.2.1).set comp.j res.2.2
          rawCompileCompNet w rest res.1 slots'
        else rawCompileCompNet w rest c slots
      else rawCompileCompNet w rest c slots

theorem rawCompileCompNet_spec (w : Nat) (net : List Comparator) (c : RawCircuit) (slots : List (Nat → Nat))
    (hwf : c.wellFormed)
    (hslots : ∀ r ∈ slots, ∀ j, j < recBits w → r j < c.numWires)
    (hvalid : ∀ comp ∈ net, ValidComp slots.length comp) :
    let res := rawCompileCompNet w net c slots
    res.1.wellFormed ∧
    res.1.numWires = c.numWires + net.length * (42 * w + 36) ∧
    res.1.gates.length = c.gates.length + net.length * (42 * w + 36) ∧
    res.2.length = slots.length ∧
    (∀ r ∈ res.2, ∀ j, j < recBits w → r j < res.1.numWires) ∧
    (∀ σ, res.1.satisfies σ → c.satisfies σ ∧
      res.2.map (fun r => decodeRec w r σ) =
      runCompNet addrTimeLe net (slots.map (fun r => decodeRec w r σ))) ∧
    (∀ σ, c.satisfies σ → ∃ σ', AgreesBelow c.numWires σ σ' ∧ res.1.satisfies σ') := by
  induction net generalizing c slots with
  | nil =>
    refine ⟨hwf, by simp [rawCompileCompNet], by simp [rawCompileCompNet], rfl, hslots,
      fun σ h => ⟨h, rfl⟩, fun σ h => ⟨σ, agreesBelow_refl _ _, h⟩⟩
  | cons comp rest ih =>
    have hc := hvalid comp List.mem_cons_self
    have hi : comp.i < slots.length := Nat.lt_trans hc.1 hc.2
    have hj : comp.j < slots.length := hc.2
    simp only [rawCompileCompNet, dif_pos hi, dif_pos hj]
    have hcomp := rawRecordComp_spec c w slots[comp.i] slots[comp.j] comp.asc hwf
      (hslots _ (List.getElem_mem hi)) (hslots _ (List.getElem_mem hj))
    let rc := rawRecordComp c w slots[comp.i] slots[comp.j] comp.asc
    have hcomp_nw : rc.1.numWires = c.numWires + (42 * w + 36) := hcomp.2.1
    have hcomp_gl : rc.1.gates.length = c.gates.length + (42 * w + 36) := hcomp.2.2.1
    let slots' := (slots.set comp.i rc.2.1).set comp.j rc.2.2
    have hlen' : slots'.length = slots.length := by simp [slots']
    have hslots' : ∀ r ∈ slots', ∀ j, j < recBits w → r j < rc.1.numWires := by
      intro r hr j hj_lt
      rcases List.getElem_of_mem hr with ⟨idx, hidx, rfl⟩
      by_cases h1 : comp.j = idx
      · subst h1; simp only [slots', List.getElem_set_self]; exact (hcomp.2.2.2.1 j hj_lt).2
      · by_cases h2 : comp.i = idx
        · subst h2; simp only [slots', List.getElem_set_ne h1, List.getElem_set_self]
          exact (hcomp.2.2.2.1 j hj_lt).1
        · simp only [slots', List.getElem_set_ne h1, List.getElem_set_ne h2]
          exact Nat.lt_of_lt_of_le (hslots slots[idx] (List.getElem_mem _) j hj_lt) (by omega)
    have hval_rest : ∀ c' ∈ rest, ValidComp slots'.length c' := by
      rw [hlen']; exact fun c' hc' => hvalid c' (List.mem_cons_of_mem _ hc')
    have hih := ih rc.1 slots' hcomp.1 hslots' hval_rest
    refine ⟨hih.1, ?_, ?_, hih.2.2.2.1.trans hlen', hih.2.2.2.2.1, ?_, ?_⟩
    · have hih_nw : (rawCompileCompNet w rest rc.1 slots').1.numWires = rc.1.numWires + rest.length * (42 * w + 36) := hih.2.1
      change (rawCompileCompNet w rest rc.1 slots').1.numWires = c.numWires + (comp :: rest).length * (42 * w + 36)
      rw [hih_nw, hcomp_nw]; simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · have hih_gl : (rawCompileCompNet w rest rc.1 slots').1.gates.length = rc.1.gates.length + rest.length * (42 * w + 36) := hih.2.2.1
      change (rawCompileCompNet w rest rc.1 slots').1.gates.length = c.gates.length + (comp :: rest).length * (42 * w + 36)
      rw [hih_gl, hcomp_gl]; simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · intro σ hsat
      have ⟨hsrc, hmap_rest⟩ := hih.2.2.2.2.2.1 σ hsat
      have ⟨hsc, hd1, hd2⟩ := hcomp.2.2.2.2.1 σ hsrc
      refine ⟨hsc, ?_⟩
      change (rawCompileCompNet w rest rc.1 slots').2.map (fun r => decodeRec w r σ) =
             runCompNet addrTimeLe rest (applyComp addrTimeLe comp (slots.map (fun r => decodeRec w r σ)))
      rw [hmap_rest]
      congr 1
      let l := slots.map (fun r => decodeRec w r σ)
      have him : comp.i < l.length := by simp [l, hi]
      have hjm : comp.j < l.length := by simp [l, hj]
      let ok : Bool := if comp.asc then addrTimeLe l[comp.i] l[comp.j] else addrTimeLe l[comp.j] l[comp.i]
      have happly_eq : applyComp addrTimeLe comp l = if ok then l else (l.set comp.i l[comp.j]).set comp.j l[comp.i] := by
        simp only [applyComp, dif_pos him, dif_pos hjm, ok]
      have hd1' : decodeRec w rc.2.1 σ = if ok then l[comp.i] else l[comp.j] := by
        simpa [l, ok] using hd1
      have hd2' : decodeRec w rc.2.2 σ = if ok then l[comp.j] else l[comp.i] := by
        simpa [l, ok] using hd2
      have hmap_slots' : slots'.map (fun r => decodeRec w r σ) =
          (l.set comp.i (decodeRec w rc.2.1 σ)).set comp.j (decodeRec w rc.2.2 σ) := by
        simp [slots', l, List.map_set]
      rw [happly_eq, hmap_slots', hd1', hd2']
      cases ok
      · simp
      · apply List.ext_getElem (by simp)
        intro idx h1 h2
        by_cases h1j : comp.j = idx
        · subst h1j; simp
        · by_cases h1i : comp.i = idx
          · subst h1i; simp
          · simp
    · intro σ hsat
      obtain ⟨σ1, hag1, hs1⟩ := hcomp.2.2.2.2.2 σ hsat
      obtain ⟨σ2, hag2, hs2⟩ := hih.2.2.2.2.2.2 σ1 hs1
      exact ⟨σ2, agreesBelow_trans hag1 (agreesBelow_mono (by omega) hag2), hs2⟩

/-- Bit-level adjacent consistency checker for a single record `r` given optional predecessor `prev`
    (`≤ 8*w + 15` trivalent gates, `≤ 8*w + 13` fresh wires). -/
def rawCheckSlot (w : Nat) (c : RawCircuit) (prev : Option (Nat → Nat)) (r : Nat → Nat) : RawCircuit :=
  let rZero := rawWordZero c w (fun i => r (2 * w + 3 + i))
  let rReadEq := rawWordEq rZero.1 w (fun i => r (3 * w + 3 + i)) (fun i => r (2 * w + 3 + i))
  let rReadOk := rawOr rReadEq.1 (r (2 * w + 2)) rReadEq.2
  let c1 := rawAssert1 rReadOk.1 rReadOk.2
  match prev with
  | none => rawAssert1 c1 rZero.2
  | some pr =>
      let rSame := rawWordEq c1 (w + 1) (fun i => pr (w + 1 + i)) (fun i => r (w + 1 + i))
      let rEqPrev := rawWordEq rSame.1 w (fun i => r (2 * w + 3 + i)) (fun i => pr (3 * w + 3 + i))
      let rAdjOk := rawMux rEqPrev.1 rSame.2 rZero.2 rEqPrev.2
      rawAssert1 rAdjOk.1 rAdjOk.2

theorem rawCheckSlot_spec (w : Nat) (c : RawCircuit) (prev : Option (Nat → Nat)) (r : Nat → Nat)
    (hwf : c.wellFormed)
    (hprev : ∀ pr, prev = some pr → ∀ j, j < recBits w → pr j < c.numWires)
    (hr : ∀ j, j < recBits w → r j < c.numWires) :
    let c' := rawCheckSlot w c prev r
    c'.wellFormed ∧
    c.numWires ≤ c'.numWires ∧
    c'.numWires ≤ c.numWires + (8 * w + 15) ∧
    c'.gates.length ≤ c.gates.length + (8 * w + 17) ∧
    (∀ σ, c'.satisfies σ → c.satisfies σ ∧
      (match prev with
       | none => (decodeRec w r σ).valBefore = 0
       | some pr => AdjPairOk (decodeRec w pr σ) (decodeRec w r σ)) ∧
      ((decodeRec w r σ).isWrite = false → (decodeRec w r σ).valAfter = (decodeRec w r σ).valBefore)) ∧
    (∀ σ, c.satisfies σ →
      (match prev with
       | none => (decodeRec w r σ).valBefore = 0
       | some pr => AdjPairOk (decodeRec w pr σ) (decodeRec w r σ)) →
      ((decodeRec w r σ).isWrite = false → (decodeRec w r σ).valAfter = (decodeRec w r σ).valBefore) →
      ∃ σ', AgreesBelow c.numWires σ σ' ∧ c'.satisfies σ') := by
  simp only [rawCheckSlot]
  have hvb : ∀ i, i < w → r (2 * w + 3 + i) < c.numWires := fun i hi => hr _ (by simp [recBits]; omega)
  have hva : ∀ i, i < w → r (3 * w + 3 + i) < c.numWires := fun i hi => hr _ (by simp [recBits]; omega)
  have hiw : r (2 * w + 2) < c.numWires := hr _ (by simp [recBits]; omega)
  have hz := rawWordZero_spec c w (fun i => r (2 * w + 3 + i)) hwf hvb
  let rZero := rawWordZero c w (fun i => r (2 * w + 3 + i))
  have hz_nw : rZero.1.numWires = c.numWires + (2 * w + 1) := hz.2.1
  have hz_gl : rZero.1.gates.length = c.gates.length + (2 * w + 1) := hz.2.2.1
  have hz_out : rZero.2 < rZero.1.numWires := hz.2.2.2.1
  have hre := rawWordEq_spec rZero.1 w (fun i => r (3 * w + 3 + i)) (fun i => r (2 * w + 3 + i)) hz.1
    (fun i hi => Nat.lt_of_lt_of_le (hva i hi) (by omega))
    (fun i hi => Nat.lt_of_lt_of_le (hvb i hi) (by omega))
  let rReadEq := rawWordEq rZero.1 w (fun i => r (3 * w + 3 + i)) (fun i => r (2 * w + 3 + i))
  have hre_nw : rReadEq.1.numWires = rZero.1.numWires + (2 * w + 1) := hre.2.1
  have hre_gl : rReadEq.1.gates.length = rZero.1.gates.length + (2 * w + 1) := hre.2.2.1
  have hre_out : rReadEq.2 < rReadEq.1.numWires := hre.2.2.2.1
  have hro := rawOr_spec rReadEq.1 (r (2 * w + 2)) rReadEq.2 hre.1
    (Nat.lt_of_lt_of_le hiw (by omega)) hre_out
  let rReadOk := rawOr rReadEq.1 (r (2 * w + 2)) rReadEq.2
  have hro_nw : rReadOk.1.numWires = rReadEq.1.numWires + 1 := hro.2.1
  have hro_gl : rReadOk.1.gates.length = rReadEq.1.gates.length + 1 := hro.2.2.1
  have hro_out : rReadOk.2 < rReadOk.1.numWires := hro.2.2.2.1
  have ha1 := rawAssert1_spec rReadOk.1 rReadOk.2 hro.1 hro_out
  let c1 := rawAssert1 rReadOk.1 rReadOk.2
  have ha1_nw : c1.numWires = rReadOk.1.numWires := ha1.2.1
  have ha1_gl : c1.gates.length = rReadOk.1.gates.length + 1 := ha1.2.2.1
  cases prev with
  | none =>
    have ha2 := rawAssert1_spec c1 rZero.2 ha1.1 (Nat.lt_of_lt_of_le hz_out (by omega))
    have ha2_nw : (rawAssert1 c1 rZero.2).numWires = c1.numWires := ha2.2.1
    have ha2_gl : (rawAssert1 c1 rZero.2).gates.length = c1.gates.length + 1 := ha2.2.2.1
    refine ⟨ha2.1, by change c.numWires ≤ (rawAssert1 c1 rZero.2).numWires; omega,
      by change (rawAssert1 c1 rZero.2).numWires ≤ c.numWires + (8 * w + 15); omega,
      by change (rawAssert1 c1 rZero.2).gates.length ≤ c.gates.length + (8 * w + 17); omega, ?_, ?_⟩
    · intro σ hsat
      have ⟨hs1, hz1⟩ := (ha2.2.2.2 σ).mp hsat
      have ⟨hsro, hro1⟩ := (ha1.2.2.2 σ).mp hs1
      have ⟨hsre, hor_v⟩ := hro.2.2.2.2.1 σ hsro
      have ⟨hsz, hre_v⟩ := hre.2.2.2.2.1 σ hsre
      have ⟨hsc, hz_v⟩ := hz.2.2.2.2.1 σ hsz
      refine ⟨hsc, ?_, ?_⟩
      · rw [hz_v] at hz1; exact of_decide_eq_true hz1
      · intro hrf
        rw [hor_v, hre_v] at hro1
        simp only [decodeRec] at hrf ⊢
        rw [hrf, Bool.false_or] at hro1
        exact of_decide_eq_true hro1
    · intro σ hsc hvb0 hread
      obtain ⟨σ1, hag1, hs1⟩ := hz.2.2.2.2.2 σ hsc
      obtain ⟨σ2, hag2, hs2⟩ := hre.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hro.2.2.2.2.2 σ2 hs2
      have hag13 : AgreesBelow c.numWires σ σ3 :=
        agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
          (agreesBelow_mono (by omega) hag3))
      have hrec_eq : decodeRec w r σ3 = decodeRec w r σ :=
        (decodeRec_ext w r (fun j hj => hag13 _ (hr j hj))).symm
      have ⟨hs2', hor_v⟩ := hro.2.2.2.2.1 σ3 hs3
      have ⟨hs1', hre_v⟩ := hre.2.2.2.2.1 σ3 hs2'
      have ⟨_, hz_v⟩ := hz.2.2.2.2.1 σ3 hs1'
      have hro1 : σ3 rReadOk.2 = true := by
        rw [hor_v, hre_v]
        cases hiw3 : σ3 (r (2 * w + 2))
        · have hrf : (decodeRec w r σ).isWrite = false := by rw [← hrec_eq]; exact hiw3
          have heq := hread hrf
          rw [← hrec_eq] at heq
          simp [decodeRec] at heq; simp [heq]
        · simp
      have hz1 : σ3 rZero.2 = true := by
        rw [hz_v]
        rw [← hrec_eq] at hvb0
        simp [decodeRec] at hvb0; simp [hvb0]
      exact ⟨σ3, hag13, (ha2.2.2.2 σ3).mpr ⟨(ha1.2.2.2 σ3).mpr ⟨hs3, hro1⟩, hz1⟩⟩
  | some pr =>
    have hpr := hprev pr rfl
    have hsame := rawWordEq_spec c1 (w + 1) (fun i => pr (w + 1 + i)) (fun i => r (w + 1 + i)) ha1.1
      (fun i hi => Nat.lt_of_lt_of_le (hpr _ (by simp [recBits]; omega)) (by omega))
      (fun i hi => Nat.lt_of_lt_of_le (hr _ (by simp [recBits]; omega)) (by omega))
    let rSame := rawWordEq c1 (w + 1) (fun i => pr (w + 1 + i)) (fun i => r (w + 1 + i))
    have hsame_nw : rSame.1.numWires = c1.numWires + (2 * (w + 1) + 1) := hsame.2.1
    have hsame_gl : rSame.1.gates.length = c1.gates.length + (2 * (w + 1) + 1) := hsame.2.2.1
    have hsame_out : rSame.2 < rSame.1.numWires := hsame.2.2.2.1
    have heqp := rawWordEq_spec rSame.1 w (fun i => r (2 * w + 3 + i)) (fun i => pr (3 * w + 3 + i)) hsame.1
      (fun i hi => Nat.lt_of_lt_of_le (hvb i hi) (by omega))
      (fun i hi => Nat.lt_of_lt_of_le (hpr _ (by simp [recBits]; omega)) (by omega))
    let rEqPrev := rawWordEq rSame.1 w (fun i => r (2 * w + 3 + i)) (fun i => pr (3 * w + 3 + i))
    have heqp_nw : rEqPrev.1.numWires = rSame.1.numWires + (2 * w + 1) := heqp.2.1
    have heqp_gl : rEqPrev.1.gates.length = rSame.1.gates.length + (2 * w + 1) := heqp.2.2.1
    have heqp_out : rEqPrev.2 < rEqPrev.1.numWires := heqp.2.2.2.1
    have hmx := rawMux_spec rEqPrev.1 rSame.2 rZero.2 rEqPrev.2 heqp.1
      (Nat.lt_of_lt_of_le hsame_out (by omega))
      (Nat.lt_of_lt_of_le hz_out (by omega))
      heqp_out
    let rAdjOk := rawMux rEqPrev.1 rSame.2 rZero.2 rEqPrev.2
    have hmx_nw : rAdjOk.1.numWires = rEqPrev.1.numWires + 4 := hmx.2.1
    have hmx_gl : rAdjOk.1.gates.length = rEqPrev.1.gates.length + 4 := hmx.2.2.1
    have hmx_out : rAdjOk.2 < rAdjOk.1.numWires := hmx.2.2.2.1
    have ha2 := rawAssert1_spec rAdjOk.1 rAdjOk.2 hmx.1 hmx_out
    have ha2_nw : (rawAssert1 rAdjOk.1 rAdjOk.2).numWires = rAdjOk.1.numWires := ha2.2.1
    have ha2_gl : (rawAssert1 rAdjOk.1 rAdjOk.2).gates.length = rAdjOk.1.gates.length + 1 := ha2.2.2.1
    refine ⟨ha2.1, by change c.numWires ≤ (rawAssert1 rAdjOk.1 rAdjOk.2).numWires; omega,
      by change (rawAssert1 rAdjOk.1 rAdjOk.2).numWires ≤ c.numWires + (8 * w + 15); omega,
      by change (rawAssert1 rAdjOk.1 rAdjOk.2).gates.length ≤ c.gates.length + (8 * w + 17); omega, ?_, ?_⟩
    · intro σ hsat
      have ⟨hsmx, hmx1⟩ := (ha2.2.2.2 σ).mp hsat
      have ⟨hseqp, hmx_v⟩ := hmx.2.2.2.2.1 σ hsmx
      have ⟨hssame, heqp_v⟩ := heqp.2.2.2.2.1 σ hseqp
      have ⟨hsc1, hsame_v⟩ := hsame.2.2.2.2.1 σ hssame
      have ⟨hsro, hro1⟩ := (ha1.2.2.2 σ).mp hsc1
      have ⟨hsre, hor_v⟩ := hro.2.2.2.2.1 σ hsro
      have ⟨hsz, hre_v⟩ := hre.2.2.2.2.1 σ hsre
      have ⟨hsc, hz_v⟩ := hz.2.2.2.2.1 σ hsz
      refine ⟨hsc, ?_, ?_⟩
      · rw [hmx_v, hsame_v, hz_v, heqp_v] at hmx1
        simp only [AdjPairOk, decodeRec]
        by_cases ha : natOfBits (w + 1) (fun i => σ (pr (w + 1 + i))) =
                      natOfBits (w + 1) (fun i => σ (r (w + 1 + i)))
        · simp only [ha, ↓reduceIte, decide_true] at hmx1 ⊢
          exact of_decide_eq_true hmx1
        · simp only [ha, ↓reduceIte, decide_false, Bool.false_eq_true] at hmx1 ⊢
          exact of_decide_eq_true hmx1
      · intro hrf
        rw [hor_v, hre_v] at hro1
        simp only [decodeRec] at hrf ⊢
        rw [hrf, Bool.false_or] at hro1
        exact of_decide_eq_true hro1
    · intro σ hsc hadj hread
      obtain ⟨σ1, hag1, hs1⟩ := hz.2.2.2.2.2 σ hsc
      obtain ⟨σ2, hag2, hs2⟩ := hre.2.2.2.2.2 σ1 hs1
      obtain ⟨σ3, hag3, hs3⟩ := hro.2.2.2.2.2 σ2 hs2
      have hag13 : AgreesBelow c.numWires σ σ3 :=
        agreesBelow_trans hag1 (agreesBelow_trans (agreesBelow_mono (by omega) hag2)
          (agreesBelow_mono (by omega) hag3))
      have hrec3 : decodeRec w r σ3 = decodeRec w r σ :=
        (decodeRec_ext w r (fun j hj => hag13 _ (hr j hj))).symm
      have hro1 : σ3 rReadOk.2 = true := by
        have ⟨hs2', hor_v⟩ := hro.2.2.2.2.1 σ3 hs3
        have ⟨_, hre_v⟩ := hre.2.2.2.2.1 σ3 hs2'
        rw [hor_v, hre_v]
        cases hiw3 : σ3 (r (2 * w + 2))
        · have hrf : (decodeRec w r σ).isWrite = false := by rw [← hrec3]; exact hiw3
          have heq := hread hrf
          rw [← hrec3] at heq; simp [decodeRec] at heq; simp [heq]
        · simp
      have hsc1 : c1.satisfies σ3 := (ha1.2.2.2 σ3).mpr ⟨hs3, hro1⟩
      obtain ⟨σ4, hag4, hs4⟩ := hsame.2.2.2.2.2 σ3 hsc1
      obtain ⟨σ5, hag5, hs5⟩ := heqp.2.2.2.2.2 σ4 hs4
      obtain ⟨σ6, hag6, hs6⟩ := hmx.2.2.2.2.2 σ5 hs5
      have hag_all : AgreesBelow c.numWires σ σ6 :=
        agreesBelow_trans hag13 (agreesBelow_trans (agreesBelow_mono (by omega) hag4)
          (agreesBelow_trans (agreesBelow_mono (by omega) hag5) (agreesBelow_mono (by omega) hag6)))
      have hrec6 : decodeRec w r σ6 = decodeRec w r σ :=
        (decodeRec_ext w r (fun j hj => hag_all _ (hr j hj))).symm
      have hpr6 : decodeRec w pr σ6 = decodeRec w pr σ :=
        (decodeRec_ext w pr (fun j hj => hag_all _ (hpr j hj))).symm
      have hmx1 : σ6 rAdjOk.2 = true := by
        have ⟨hseqp, hmx_v⟩ := hmx.2.2.2.2.1 σ6 hs6
        have ⟨hssame, heqp_v⟩ := heqp.2.2.2.2.1 σ6 hseqp
        have ⟨hsc1', hsame_v⟩ := hsame.2.2.2.2.1 σ6 hssame
        have ⟨hsro', _⟩ := (ha1.2.2.2 σ6).mp hsc1'
        have ⟨hsre', _⟩ := hro.2.2.2.2.1 σ6 hsro'
        have ⟨hsz', _⟩ := hre.2.2.2.2.1 σ6 hsre'
        have ⟨_, hz_v⟩ := hz.2.2.2.2.1 σ6 hsz'
        rw [hmx_v, hsame_v, hz_v, heqp_v]
        dsimp only at hadj
        rw [← hrec6, ← hpr6] at hadj
        simp only [AdjPairOk, decodeRec] at hadj
        by_cases ha : natOfBits (w + 1) (fun i => σ6 (pr (w + 1 + i))) =
                      natOfBits (w + 1) (fun i => σ6 (r (w + 1 + i)))
        · simp only [ha, ↓reduceIte] at hadj; simp [ha, hadj]
        · simp only [ha, ↓reduceIte] at hadj; simp [ha, hadj]
      exact ⟨σ6, hag_all, (ha2.2.2.2 σ6).mpr ⟨hs6, hmx1⟩⟩

/-- Bit-level linear adjacent checker over all sorted record slots. -/
def rawCheckAdjList (w : Nat) : Option (Nat → Nat) → List (Nat → Nat) → RawCircuit → RawCircuit
  | _, [], c => c
  | prev, r :: rest, c => rawCheckAdjList w (some r) rest (rawCheckSlot w c prev r)

theorem rawCheckAdjList_spec (w : Nat) (prev : Option (Nat → Nat)) (slots : List (Nat → Nat)) (c : RawCircuit)
    (hwf : c.wellFormed)
    (hprev : ∀ pr, prev = some pr → ∀ j, j < recBits w → pr j < c.numWires)
    (hslots : ∀ r ∈ slots, ∀ j, j < recBits w → r j < c.numWires) :
    let c' := rawCheckAdjList w prev slots c
    c'.wellFormed ∧
    c.numWires ≤ c'.numWires ∧
    c'.numWires ≤ c.numWires + slots.length * (8 * w + 15) ∧
    c'.gates.length ≤ c.gates.length + slots.length * (8 * w + 17) ∧
    (∀ σ, c'.satisfies σ → c.satisfies σ ∧
      AdjListConsistent (prev.map (fun pr => decodeRec w pr σ)) (slots.map (fun r => decodeRec w r σ))) ∧
    (∀ σ, c.satisfies σ →
      AdjListConsistent (prev.map (fun pr => decodeRec w pr σ)) (slots.map (fun r => decodeRec w r σ)) →
      ∃ σ', AgreesBelow c.numWires σ σ' ∧ c'.satisfies σ') := by
  induction slots generalizing prev c with
  | nil =>
    refine ⟨hwf, Nat.le_refl _, by simp [rawCheckAdjList], by simp [rawCheckAdjList],
      fun σ h => ⟨h, by simp [AdjListConsistent]⟩,
      fun σ h _ => ⟨σ, agreesBelow_refl _ _, h⟩⟩
  | cons r rest ih =>
    simp only [rawCheckAdjList]
    have hr := hslots r List.mem_cons_self
    have h1 := rawCheckSlot_spec w c prev r hwf hprev hr
    let c1 := rawCheckSlot w c prev r
    have h1_ge : c.numWires ≤ c1.numWires := h1.2.1
    have h1_nw : c1.numWires ≤ c.numWires + (8 * w + 15) := h1.2.2.1
    have h1_gl : c1.gates.length ≤ c.gates.length + (8 * w + 17) := h1.2.2.2.1
    have hih := ih (some r) c1 h1.1
      (fun pr hpr j hj => by cases hpr; exact Nat.lt_of_lt_of_le (hr j hj) h1_ge)
      (fun r' hr' j hj => Nat.lt_of_lt_of_le (hslots r' (List.mem_cons_of_mem _ hr') j hj) h1_ge)
    have hih_nw : (rawCheckAdjList w (some r) rest c1).numWires ≤ c1.numWires + rest.length * (8 * w + 15) := hih.2.2.1
    have hih_gl : (rawCheckAdjList w (some r) rest c1).gates.length ≤ c1.gates.length + rest.length * (8 * w + 17) := hih.2.2.2.1
    refine ⟨hih.1, Nat.le_trans h1_ge hih.2.1, ?_, ?_, ?_, ?_⟩
    · change (rawCheckAdjList w (some r) rest c1).numWires ≤ c.numWires + (r :: rest).length * (8 * w + 15)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · change (rawCheckAdjList w (some r) rest c1).gates.length ≤ c.gates.length + (r :: rest).length * (8 * w + 17)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · intro σ hsat
      have ⟨hsc1, hadj_rest⟩ := hih.2.2.2.2.1 σ hsat
      have ⟨hsc, hfirst, hread⟩ := h1.2.2.2.2.1 σ hsc1
      refine ⟨hsc, ?_⟩
      cases prev with
      | none => exact ⟨hfirst, hread, hadj_rest⟩
      | some pr => exact ⟨hfirst, hread, hadj_rest⟩
    · intro σ hsc hadj
      have htail : AdjListConsistent (some (decodeRec w r σ)) (rest.map (fun r' => decodeRec w r' σ)) := by
        cases prev with
        | none => exact hadj.2.2
        | some pr => exact hadj.2.2
      obtain ⟨σ1, hag1, hs1⟩ : ∃ σ1, AgreesBelow c.numWires σ σ1 ∧ c1.satisfies σ1 := by
        cases prev with
        | none => exact h1.2.2.2.2.2 σ hsc hadj.1 hadj.2.1
        | some pr => exact h1.2.2.2.2.2 σ hsc hadj.1 hadj.2.1
      have hrest_eq : rest.map (fun r' => decodeRec w r' σ1) = rest.map (fun r' => decodeRec w r' σ) := by
        apply List.map_congr_left
        intro r' hr'
        exact (decodeRec_ext w r' (fun j hj => hag1 _ (hslots r' (List.mem_cons_of_mem _ hr') j hj))).symm
      have hr_eq : decodeRec w r σ1 = decodeRec w r σ :=
        (decodeRec_ext w r (fun j hj => hag1 _ (hr j hj))).symm
      have hadj1 : AdjListConsistent (some (decodeRec w r σ1)) (rest.map (fun r' => decodeRec w r' σ1)) := by
        rw [hr_eq, hrest_eq]; exact htail
      obtain ⟨σ2, hag2, hs2⟩ := hih.2.2.2.2.2 σ1 hs1 hadj1
      exact ⟨σ2, agreesBelow_trans hag1 (agreesBelow_mono h1_ge hag2), hs2⟩

/-- Fix `b` wires `u 0 .. u (b-1)` to the exact binary representation of `val` (`b` gates, `0` wires). -/
def rawAssertConstWord : Nat → (Nat → Nat) → Nat → RawCircuit → RawCircuit
  | 0, _, _, c => c
  | k + 1, u, val, c =>
      let c1 := rawAssertConstWord k u val c
      if bitOfNat val k then rawAssert1 c1 (u k) else rawAssert0 c1 (u k)

theorem rawAssertConstWord_spec (b : Nat) (u : Nat → Nat) (val : Nat) (hval : val < 2 ^ b)
    (c : RawCircuit) (hwf : c.wellFormed) (hu : ∀ i, i < b → u i < c.numWires) :
    let c' := rawAssertConstWord b u val c
    c'.wellFormed ∧ c'.numWires = c.numWires ∧ c'.gates.length = c.gates.length + b ∧
    (∀ σ, c'.satisfies σ ↔ c.satisfies σ ∧ natOfBits b (fun i => σ (u i)) = val) := by
  have hbits : ∀ m, m ≤ b →
      let cm := rawAssertConstWord m u val c
      cm.wellFormed ∧ cm.numWires = c.numWires ∧ cm.gates.length = c.gates.length + m ∧
      (∀ σ, cm.satisfies σ ↔ c.satisfies σ ∧ ∀ i, i < m → σ (u i) = bitOfNat val i) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hwf, rfl, by simp [rawAssertConstWord], fun σ => by simp [rawAssertConstWord]⟩
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      simp only [rawAssertConstWord]
      cases hb : bitOfNat val k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha := rawAssert0_spec (rawAssertConstWord k u val c) (u k) hp.1
          (by rw [hp.2.1]; exact hu k (by omega))
        refine ⟨ha.1, by omega, by omega, fun σ => ?_⟩
        rw [ha.2.2.2, hp.2.2.2]
        constructor
        · rintro ⟨⟨hsc, hlow⟩, htop⟩
          refine ⟨hsc, fun i hi => ?_⟩
          by_cases hik : i = k
          · subst hik; rw [hb]; exact htop
          · exact hlow i (by omega)
        · rintro ⟨hsc, hall⟩
          exact ⟨⟨hsc, fun i hi => hall i (by omega)⟩, by rw [← hb]; exact hall k (Nat.lt_succ_self k)⟩
      · simp only [↓reduceIte]
        have ha := rawAssert1_spec (rawAssertConstWord k u val c) (u k) hp.1
          (by rw [hp.2.1]; exact hu k (by omega))
        refine ⟨ha.1, by omega, by omega, fun σ => ?_⟩
        rw [ha.2.2.2, hp.2.2.2]
        constructor
        · rintro ⟨⟨hsc, hlow⟩, htop⟩
          refine ⟨hsc, fun i hi => ?_⟩
          by_cases hik : i = k
          · subst hik; rw [hb]; exact htop
          · exact hlow i (by omega)
        · rintro ⟨hsc, hall⟩
          exact ⟨⟨hsc, fun i hi => hall i (by omega)⟩, by rw [← hb]; exact hall k (Nat.lt_succ_self k)⟩
  have h := hbits b (Nat.le_refl b)
  refine ⟨h.1, h.2.1, h.2.2.1, fun σ => ?_⟩
  rw [h.2.2.2 σ]
  have heq_iff : natOfBits b (fun i => σ (u i)) = val ↔ ∀ i, i < b → σ (u i) = bitOfNat val i := by
    have hnb : natOfBits b (bitOfNat val) = val := natOfBits_bitOfNat b val hval
    constructor
    · intro hval_eq
      rw [← hnb] at hval_eq
      exact (natOfBits_eq_iff b (fun i => σ (u i)) (bitOfNat val)).mp hval_eq
    · intro hbits_eq
      rw [natOfBits_congr b hbits_eq, hnb]
  rw [heq_iff]

/-- Canonical initial wire layout for slot `s`: contiguous block `[s * recBits w, (s + 1) * recBits w)`. -/
def slotLayout (w s : Nat) : Nat → Nat := fun j => s * recBits w + j

/-- Deterministic padding record at slot `i ≥ T`: `time = i`, `addr = 2^w`, `isWrite = false`,
    `valBefore = 0`, `valAfter = 0`. -/
def padRecord (w i : Nat) : MemAccess :=
  { time := i, addr := 2 ^ w, isWrite := false, valBefore := 0, valAfter := 0 }

/-- Pad a `T`-step trace `tr` to length `N = 2^k` (`T ≤ N`) using deterministic sentinel records
    at disjoint address `2^w`. -/
def padTrace (w N : Nat) (tr : List MemAccess) : List MemAccess :=
  tr ++ (List.range (N - tr.length)).map (fun j => padRecord w (tr.length + j))

theorem padTrace_length (w N : Nat) (tr : List MemAccess) (h : tr.length ≤ N) :
    (padTrace w N tr).length = N := by
  simp [padTrace]; omega

/-- Padding with sentinel records at disjoint address `2^w` preserves `ChronoConsistent` EXACTLY! -/
theorem chronoConsistent_padTrace_iff (w N : Nat) (tr : List MemAccess)
    (haddr : ∀ a ∈ tr, a.addr < 2 ^ w) :
    ChronoConsistent tr ↔ ChronoConsistent (padTrace w N tr) := by
  simp only [padTrace]
  have hdisj : ∀ a ∈ tr, ∀ b ∈ (List.range (N - tr.length)).map (fun j => padRecord w (tr.length + j)),
      a.addr ≠ b.addr := by
    intro a ha b hb
    simp only [List.mem_map, List.mem_range] at hb
    rcases hb with ⟨j, _, rfl⟩
    have := haddr a ha
    simp only [padRecord]; omega
  have hpad_no_write : ∀ b ∈ (List.range (N - tr.length)).map (fun j => padRecord w (tr.length + j)),
      b.isWrite = false ∧ b.valBefore = 0 ∧ b.valAfter = 0 := by
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    rcases hb with ⟨j, _, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · intro hcc a ha
    cases List.mem_append.mp ha with
    | inl hatr =>
      have ⟨hlpw, hread⟩ := hcc a hatr
      refine ⟨?_, hread⟩
      rcases hlpw with ⟨hno, hv0⟩ | ⟨wr, hwrm, hwra, hwrw, hwrt, hwrv, hwrmax⟩
      · left
        refine ⟨?_, hv0⟩
        intro wr hwr hwra hwrw hwrt
        cases List.mem_append.mp hwr with
        | inl h1 => exact hno wr h1 hwra hwrw hwrt
        | inr h2 => exact hdisj a hatr wr h2 hwra.symm
      · right
        refine ⟨wr, List.mem_append_left _ hwrm, hwra, hwrw, hwrt, hwrv, ?_⟩
        intro wr' hwr' hwr'a hwr'w hwr't
        cases List.mem_append.mp hwr' with
        | inl h1 => exact hwrmax wr' h1 hwr'a hwr'w hwr't
        | inr h2 => exact False.elim (hdisj a hatr wr' h2 hwr'a.symm)
    | inr hapad =>
      have ⟨hrf, hvb0, hva0⟩ := hpad_no_write a hapad
      refine ⟨Or.inl ⟨?_, hvb0⟩, fun _ => hva0.trans hvb0.symm⟩
      intro wr hwr hwra hwrw _
      cases List.mem_append.mp hwr with
      | inl h1 => exact hdisj wr h1 a hapad hwra
      | inr h2 =>
        have hwrf := (hpad_no_write wr h2).1
        simp [hwrf] at hwrw
  · intro hcc a hatr
    have ⟨hlpw, hread⟩ := hcc a (List.mem_append_left _ hatr)
    refine ⟨?_, hread⟩
    rcases hlpw with ⟨hno, hv0⟩ | ⟨wr, hwrm, hwra, hwrw, hwrt, hwrv, hwrmax⟩
    · left; exact ⟨fun wr hwr => hno wr (List.mem_append_left _ hwr), hv0⟩
    · cases List.mem_append.mp hwrm with
      | inl h1 =>
        right
        exact ⟨wr, h1, hwra, hwrw, hwrt, hwrv, fun wr' hwr' => hwrmax wr' (List.mem_append_left _ hwr')⟩
      | inr h2 => exact False.elim (hdisj a hatr wr h2 hwra.symm)

/-- Add timestamp and address-range / padding constraints on all `N` initial trace slots
    (`0 .. T - 1` real slots with `time = i, addr < 2^w`; `T .. N - 1` sentinel slots `padRecord w i`). -/
def rawCheckInitSlots (w T : Nat) : Nat → RawCircuit → RawCircuit
  | 0, c => c
  | i + 1, c =>
      let c0 := rawCheckInitSlots w T i c
      let r := slotLayout w i
      if i < T then
        -- Real slot: time = i, top bit of addr = false (so addr < 2^w)
        let c1 := rawAssertConstWord (w + 1) r i c0
        rawAssert0 c1 (r (w + 1 + w))
      else
        -- Padding slot: time = i, addr = 2^w, isWrite = false, valBefore = 0, valAfter = 0
        let c1 := rawAssertConstWord (w + 1) r i c0
        let c2 := rawAssertConstWord (w + 1) (fun j => r (w + 1 + j)) (2 ^ w) c1
        let c3 := rawAssert0 c2 (r (2 * w + 2))
        let c4 := rawAssertConstWord w (fun j => r (2 * w + 3 + j)) 0 c3
        rawAssertConstWord w (fun j => r (3 * w + 3 + j)) 0 c4

theorem rawCheckInitSlots_spec (w T m : Nat) (hm : m ≤ 2 ^ (w + 1))
    (c : RawCircuit) (hwf : c.wellFormed) (hsize : m * recBits w ≤ c.numWires) :
    let c' := rawCheckInitSlots w T m c
    c'.wellFormed ∧ c'.numWires = c.numWires ∧
    c'.gates.length ≤ c.gates.length + m * recBits w ∧
    (∀ σ, c'.satisfies σ ↔ c.satisfies σ ∧
      ∀ i, i < m →
        if i < T then
          (decodeRec w (slotLayout w i) σ).time = i ∧
          (decodeRec w (slotLayout w i) σ).addr < 2 ^ w
        else
          decodeRec w (slotLayout w i) σ = padRecord w i) := by
  induction m with
  | zero =>
    refine ⟨hwf, rfl, by simp [rawCheckInitSlots], fun σ => by simp [rawCheckInitSlots]⟩
  | succ m ih =>
    simp only [rawCheckInitSlots]
    have hp := ih (by omega) (by have : m * recBits w ≤ (m + 1) * recBits w := Nat.mul_le_mul_right _ (by omega); omega)
    let c0 := rawCheckInitSlots w T m c
    have hp_nw : c0.numWires = c.numWires := hp.2.1
    have hp_gl : c0.gates.length ≤ c.gates.length + m * recBits w := hp.2.2.1
    have hslot_lt : ∀ j, j < recBits w → slotLayout w m j < c0.numWires := by
      intro j hj
      rw [hp_nw]
      simp only [slotLayout]
      have hmul : (m + 1) * recBits w = m * recBits w + recBits w := by rw [Nat.add_mul, Nat.one_mul]
      omega
    by_cases hmT : m < T
    · simp only [hmT, ↓reduceIte]
      have hc1 := rawAssertConstWord_spec (w + 1) (slotLayout w m) m (by omega) c0 hp.1
        (fun j hj => hslot_lt j (by simp [recBits]; omega))
      let c1 := rawAssertConstWord (w + 1) (slotLayout w m) m c0
      have hc1_nw : c1.numWires = c0.numWires := hc1.2.1
      have hc1_gl : c1.gates.length = c0.gates.length + (w + 1) := hc1.2.2.1
      have hc2 := rawAssert0_spec c1 (slotLayout w m (w + 1 + w)) hc1.1
        (by rw [hc1_nw]; exact hslot_lt _ (by simp [recBits]; omega))
      have hc2_nw : (rawAssert0 c1 (slotLayout w m (w + 1 + w))).numWires = c1.numWires := hc2.2.1
      have hc2_gl : (rawAssert0 c1 (slotLayout w m (w + 1 + w))).gates.length = c1.gates.length + 1 := hc2.2.2.1
      refine ⟨hc2.1, by change (rawAssert0 c1 (slotLayout w m (w + 1 + w))).numWires = c.numWires; omega, ?_, fun σ => ?_⟩
      · have hmul : (m + 1) * recBits w = m * recBits w + recBits w := by rw [Nat.add_mul, Nat.one_mul]
        have hrb : recBits w = 4 * w + 3 := rfl
        change (rawAssert0 c1 (slotLayout w m (w + 1 + w))).gates.length ≤ c.gates.length + (m + 1) * recBits w
        omega
      · rw [hc2.2.2.2, hc1.2.2.2, hp.2.2.2]
        have haddr_lt_iff :
            (decodeRec w (slotLayout w m) σ).addr < 2 ^ w ↔ σ (slotLayout w m (w + 1 + w)) = false := by
          simp only [decodeRec, natOfBits]
          dsimp only
          have hlo := natOfBits_lt w (fun i => σ (slotLayout w m (w + 1 + i)))
          cases htop : σ (slotLayout w m (w + 1 + w)) <;> simp <;> omega
        constructor
        · rintro ⟨⟨⟨hsc, hprev⟩, htm⟩, htop⟩
          refine ⟨hsc, fun i hi => ?_⟩
          by_cases him : i = m
          · subst him; simp only [hmT, ↓reduceIte]
            exact ⟨htm, haddr_lt_iff.mpr htop⟩
          · exact hprev i (by omega)
        · rintro ⟨hsc, hall⟩
          have hm_prop := hall m (Nat.lt_succ_self m)
          simp only [hmT, ↓reduceIte] at hm_prop
          exact ⟨⟨⟨hsc, fun i hi => hall i (by omega)⟩, hm_prop.1⟩, haddr_lt_iff.mp hm_prop.2⟩
    · simp only [hmT, ↓reduceIte]
      have h2w_lt : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
      have h0_lt : 0 < 2 ^ w := Nat.two_pow_pos w
      have hc1 := rawAssertConstWord_spec (w + 1) (slotLayout w m) m (by omega) c0 hp.1
        (fun j hj => hslot_lt j (by simp [recBits]; omega))
      let c1 := rawAssertConstWord (w + 1) (slotLayout w m) m c0
      have hc1_nw : c1.numWires = c0.numWires := hc1.2.1
      have hc1_gl : c1.gates.length = c0.gates.length + (w + 1) := hc1.2.2.1
      have hc2 := rawAssertConstWord_spec (w + 1) (fun j => slotLayout w m (w + 1 + j)) (2 ^ w) h2w_lt c1 hc1.1
        (fun j hj => by rw [hc1_nw]; exact hslot_lt _ (by simp [recBits]; omega))
      let c2 := rawAssertConstWord (w + 1) (fun j => slotLayout w m (w + 1 + j)) (2 ^ w) c1
      have hc2_nw : c2.numWires = c1.numWires := hc2.2.1
      have hc2_gl : c2.gates.length = c1.gates.length + (w + 1) := hc2.2.2.1
      have hc3 := rawAssert0_spec c2 (slotLayout w m (2 * w + 2)) hc2.1
        (by rw [hc2_nw, hc1_nw]; exact hslot_lt _ (by simp [recBits]; omega))
      let c3 := rawAssert0 c2 (slotLayout w m (2 * w + 2))
      have hc3_nw : c3.numWires = c2.numWires := hc3.2.1
      have hc3_gl : c3.gates.length = c2.gates.length + 1 := hc3.2.2.1
      have hc4 := rawAssertConstWord_spec w (fun j => slotLayout w m (2 * w + 3 + j)) 0 h0_lt c3 hc3.1
        (fun j hj => by rw [hc3_nw, hc2_nw, hc1_nw]; exact hslot_lt _ (by simp [recBits]; omega))
      let c4 := rawAssertConstWord w (fun j => slotLayout w m (2 * w + 3 + j)) 0 c3
      have hc4_nw : c4.numWires = c3.numWires := hc4.2.1
      have hc4_gl : c4.gates.length = c3.gates.length + w := hc4.2.2.1
      have hc5 := rawAssertConstWord_spec w (fun j => slotLayout w m (3 * w + 3 + j)) 0 h0_lt c4 hc4.1
        (fun j hj => by rw [hc4_nw, hc3_nw, hc2_nw, hc1_nw]; exact hslot_lt _ (by simp [recBits]; omega))
      have hc5_nw : (rawAssertConstWord w (fun j => slotLayout w m (3 * w + 3 + j)) 0 c4).numWires = c4.numWires := hc5.2.1
      have hc5_gl : (rawAssertConstWord w (fun j => slotLayout w m (3 * w + 3 + j)) 0 c4).gates.length = c4.gates.length + w := hc5.2.2.1
      refine ⟨hc5.1, by change (rawAssertConstWord w (fun j => slotLayout w m (3 * w + 3 + j)) 0 c4).numWires = c.numWires; omega, ?_, fun σ => ?_⟩
      · have hmul : (m + 1) * recBits w = m * recBits w + recBits w := by rw [Nat.add_mul, Nat.one_mul]
        have hrb : recBits w = 4 * w + 3 := rfl
        change (rawAssertConstWord w (fun j => slotLayout w m (3 * w + 3 + j)) 0 c4).gates.length ≤ c.gates.length + (m + 1) * recBits w
        omega
      · rw [hc5.2.2.2, hc4.2.2.2, hc3.2.2.2, hc2.2.2.2, hc1.2.2.2, hp.2.2.2]
        have hpad_iff :
            decodeRec w (slotLayout w m) σ = padRecord w m ↔
            (natOfBits (w + 1) (fun j => σ (slotLayout w m j)) = m ∧
             natOfBits (w + 1) (fun j => σ (slotLayout w m (w + 1 + j))) = 2 ^ w ∧
             σ (slotLayout w m (2 * w + 2)) = false ∧
             natOfBits w (fun j => σ (slotLayout w m (2 * w + 3 + j))) = 0 ∧
             natOfBits w (fun j => σ (slotLayout w m (3 * w + 3 + j))) = 0) := by
          simp only [decodeRec, padRecord, MemAccess.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨⟨⟨hsc, hprev⟩, htm⟩, had⟩, hiw⟩, hvb⟩, hva⟩
          refine ⟨hsc, fun i hi => ?_⟩
          by_cases him : i = m
          · subst him; simp only [hmT, ↓reduceIte]
            exact hpad_iff.mpr ⟨htm, had, hiw, hvb, hva⟩
          · exact hprev i (by omega)
        · rintro ⟨hsc, hall⟩
          have hm_prop := hall m (Nat.lt_succ_self m)
          simp only [hmT, ↓reduceIte] at hm_prop
          have ⟨htm, had, hiw, hvb, hva⟩ := hpad_iff.mp hm_prop
          exact ⟨⟨⟨⟨⟨⟨hsc, fun i hi => hall i (by omega)⟩, htm⟩, had⟩, hiw⟩, hvb⟩, hva⟩

/-- **Concrete `W1` Word-RAM Machine Model (`atg_main.tex §9.1`)**:
    A `T`-step random-access machine with `w`-bit words (`1 ≤ T < 2^w`, `1 ≤ w`),
    where all `T` local processor transitions (ALU, shifts, jumps, read/write dispatch) are
    verified on the chronological trace wires `< T * recBits w` by a local valence-≤-3 CPU
    transition circuit `cpuStepCircuit` of `≤ stepBudget * T * w^2` gates and
    `≤ stepBudget * T * w^2` private internal wires (e.g., `T` step gadgets each of size
    `≤ stepBudget * w^2`!). -/
structure W1RamMachine where
  T              : Nat
  w              : Nat
  hT             : 1 ≤ T
  hw             : 1 ≤ w
  hT_fits        : T < 2 ^ w
  stepBudget     : Nat
  hBudget        : 1 ≤ stepBudget
  /-- Local valence-≤-3 CPU transition verifier circuit operating on the `T * recBits w`
      chronological trace wires (plus up to `stepBudget * T * w^2` private CPU state wires). -/
  cpuStepCircuit : LocalCircuit
  hCpuBaseWires  : T * recBits w ≤ cpuStepCircuit.numWires
  hCpuWiresLe    : cpuStepCircuit.numWires ≤ T * recBits w + stepBudget * T * w ^ 2
  hCpuGatesLe    : cpuStepCircuit.gates.length ≤ stepBudget * T * w ^ 2

/-- Remap a pin above threshold `cut` by adding offset `off` (leaves shared trace pins `< cut` fixed!). -/
def remapPin (cut off p : Nat) : Nat := if p < cut then p else p + off

def remapGate (cut off : Nat) (g : LocalGate) : LocalGate :=
  ⟨g.kind, g.pins.map (remapPin cut off), by simp [g.h_arity]⟩

/-- Append CPU step gates onto `c`, preserving trace wires `< T * recBits w` and mapping
    private CPU wires `≥ T * recBits w` into disjoint fresh wires `≥ c.numWires`! -/
def rawAttachCpuCircuit (M : W1RamMachine) (c : RawCircuit) : RawCircuit :=
  let cut := M.T * recBits M.w
  let off := c.numWires - cut
  let extraWires := M.cpuStepCircuit.numWires - cut
  { numWires := c.numWires + extraWires
    gates := M.cpuStepCircuit.gates.map (remapGate cut off) ++ c.gates }

theorem rawAttachCpuCircuit_spec (M : W1RamMachine) (c : RawCircuit)
    (hwf : c.wellFormed) (hcut : M.T * recBits M.w ≤ c.numWires) :
    let c' := rawAttachCpuCircuit M c
    c'.wellFormed ∧
    c'.numWires = c.numWires + (M.cpuStepCircuit.numWires - M.T * recBits M.w) ∧
    c'.gates.length = c.gates.length + M.cpuStepCircuit.gates.length ∧
    (∀ σ, c'.satisfies σ → c.satisfies σ ∧
      ∃ σ_cpu, AgreesBelow (M.T * recBits M.w) σ σ_cpu ∧ M.cpuStepCircuit.satisfies σ_cpu) ∧
    (∀ σ, c.satisfies σ →
      (∃ σ_cpu, AgreesBelow (M.T * recBits M.w) σ σ_cpu ∧ M.cpuStepCircuit.satisfies σ_cpu) →
      ∃ σ', AgreesBelow c.numWires σ σ' ∧ c'.satisfies σ') := by
  let cut := M.T * recBits M.w
  let off := c.numWires - cut
  have hcpu_base := M.hCpuBaseWires
  have hwf' : (rawAttachCpuCircuit M c).wellFormed := by
    intro g hg p hp
    cases List.mem_append.mp hg with
    | inl hmap =>
      simp only [List.mem_map] at hmap
      rcases hmap with ⟨g0, hg0, rfl⟩
      simp only [remapGate, List.mem_map] at hp
      rcases hp with ⟨p0, hp0, rfl⟩
      have hp0_lt := M.cpuStepCircuit.h_bounds g0 hg0 p0 hp0
      simp only [remapPin, rawAttachCpuCircuit]
      split <;> omega
    | inr hcg =>
      exact Nat.lt_of_lt_of_le (hwf g hcg p hp) (by simp [rawAttachCpuCircuit])
  refine ⟨hwf', rfl, by simp [rawAttachCpuCircuit, Nat.add_comm], ?_, ?_⟩
  · intro σ hsat
    refine ⟨fun g hg => hsat g (List.mem_append_right _ hg), ?_⟩
    let σ_cpu : Nat → Bool := fun p => σ (remapPin cut off p)
    refine ⟨σ_cpu, fun p hp => by simp only [σ_cpu, remapPin, cut, if_pos hp], ?_⟩
    intro g0 hg0
    have hg_sat := hsat (remapGate cut off g0)
      (List.mem_append_left _ (List.mem_map.mpr ⟨g0, hg0, rfl⟩))
    have hmap_eq : (remapGate cut off g0).pins.map σ = g0.pins.map σ_cpu := by
      simp [remapGate, List.map_map, Function.comp_def, σ_cpu]
    rw [← LocalGate.eval_of_map_eq (remapGate cut off g0) g0 σ σ_cpu rfl hmap_eq]
    exact hg_sat
  · intro σ hsc ⟨σ_cpu, hag_cpu, hsat_cpu⟩
    let σ' : Nat → Bool := fun w => if w < c.numWires then σ w else σ_cpu (w - off)
    have hag : AgreesBelow c.numWires σ σ' := fun w hw => by simp [σ', hw]
    refine ⟨σ', hag, ?_⟩
    intro g hg
    cases List.mem_append.mp hg with
    | inl hmap =>
      simp only [List.mem_map] at hmap
      rcases hmap with ⟨g0, hg0, rfl⟩
      have hmap_eq : (remapGate cut off g0).pins.map σ' = g0.pins.map σ_cpu := by
        simp only [remapGate, List.map_map]
        apply List.map_congr_left
        intro p0 _
        simp only [Function.comp_def, remapPin, σ']
        by_cases hp : p0 < cut
        · simp only [hp, ↓reduceIte, show p0 < c.numWires by omega]
          exact hag_cpu p0 hp
        · have hge : ¬ (p0 + off < c.numWires) := by omega
          have hsub : p0 + off - off = p0 := by omega
          simp only [hp, ↓reduceIte, hge, hsub]
      rw [LocalGate.eval_of_map_eq (remapGate cut off g0) g0 σ' σ_cpu rfl hmap_eq]
      exact hsat_cpu g0 hg0
    | inr hcg =>
      exact (c.satisfies_of_agreesBelow hwf hag).mp hsc g hcg

/-- **Full Compilation of a `T`-Step `W1` Word-RAM Machine to a Strictly-Trivalent Local Network**:
    1. Allocate `N = 2^(nextPow2Exp T)` chronological record slots (`T < N ≤ 2*T`), each `recBits w = 4*w + 3` bits.
    2. Constrain real slots (`0 .. T-1`: `time = i, addr < 2^w`) and sentinel slots (`T .. N-1`: `padRecord w i`).
    3. Wire the bit-level Batcher bitonic sorting network `bitonicSortNet (nextPow2Exp T)` (`O(T log^2(2T))` comparators).
    4. Wire the linear bit-level adjacent memory-consistency checker on the sorted outputs.
    5. Attach the local CPU transition verifier `M.cpuStepCircuit` on the chronological trace wires.
    6. Apply `circuitToStrictlyTrivalent` so EVERY gate has valence `≤ 3` AND EVERY wire has degree `≤ 2`! -/
def compileW1RamRaw (M : W1RamMachine) : RawCircuit :=
  let k := nextPow2Exp M.T
  let N := 2 ^ k
  let c0 : RawCircuit := { numWires := N * recBits M.w, gates := [] }
  let c1 := rawCheckInitSlots M.w M.T N c0
  let initSlots : List (Nat → Nat) := (List.range N).map (slotLayout M.w)
  let sorted := rawCompileCompNet M.w (bitonicSortNet k) c1 initSlots
  let c2 := rawCheckAdjList M.w none sorted.2 sorted.1
  rawAttachCpuCircuit M c2

theorem compileW1RamRaw_wellFormed (M : W1RamMachine) : (compileW1RamRaw M).wellFormed := by
  simp only [compileW1RamRaw]
  let k := nextPow2Exp M.T
  let N := 2 ^ k
  have hT_lt_N : M.T < N := lt_pow2_nextPow2Exp M.T
  have hN_le_2T : N ≤ 2 * M.T := pow2_nextPow2Exp_le_two_mul M.hT
  have hN_fits : N ≤ 2 ^ (M.w + 1) := by
    have := M.hT_fits; rw [Nat.pow_succ]; omega
  let c0 : RawCircuit := { numWires := N * recBits M.w, gates := [] }
  have hwf0 : c0.wellFormed := fun _ h => by cases h
  have hc1 := rawCheckInitSlots_spec M.w M.T N hN_fits c0 hwf0 (Nat.le_refl _)
  let initSlots : List (Nat → Nat) := (List.range N).map (slotLayout M.w)
  have hinit_len : initSlots.length = N := by simp [initSlots]
  have hinit_wf : ∀ r ∈ initSlots, ∀ j, j < recBits M.w → r j < (rawCheckInitSlots M.w M.T N c0).numWires := by
    intro r hr j hj
    rw [hc1.2.1]
    simp only [initSlots, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨s, hs, rfl⟩
    simp only [slotLayout, c0]
    have h1 : (s + 1) * recBits M.w ≤ N * recBits M.w := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hsort := rawCompileCompNet_spec M.w (bitonicSortNet k) (rawCheckInitSlots M.w M.T N c0)
    initSlots hc1.1 hinit_wf (by rw [hinit_len]; exact bitonicSortNetDir_valid k true)
  let sorted := rawCompileCompNet M.w (bitonicSortNet k) (rawCheckInitSlots M.w M.T N c0) initSlots
  have hadj' := rawCheckAdjList_spec M.w none sorted.2 sorted.1 hsort.1 (fun _ h => by cases h) hsort.2.2.2.2.1
  have hcut : M.T * recBits M.w ≤ (rawCheckAdjList M.w none sorted.2 sorted.1).numWires := by
    have hmul : M.T * recBits M.w ≤ N * recBits M.w := Nat.mul_le_mul_right _ (Nat.le_of_lt hT_lt_N)
    have h1 : sorted.1.numWires ≤ (rawCheckAdjList M.w none sorted.2 sorted.1).numWires := hadj'.2.1
    have h2 : sorted.1.numWires = (rawCheckInitSlots M.w M.T N c0).numWires + (bitonicSortNet k).length * (42 * M.w + 36) := hsort.2.1
    have h3 : (rawCheckInitSlots M.w M.T N c0).numWires = N * recBits M.w := hc1.2.1
    omega
  exact (rawAttachCpuCircuit_spec M _ hadj'.1 hcut).1

/-- Compiled strictly-trivalent local network for a `W1` Word-RAM machine `M`. -/
def compileW1RamToTrivalentNet (M : W1RamMachine) : LocalCircuit :=
  circuitToStrictlyTrivalent ((compileW1RamRaw M).toLocalCircuit (compileW1RamRaw_wellFormed M))

/-- Explicit compilation constant `compileConst B := 11 * (B + 150)`. -/
def compileConst (stepBudget : Nat) : Nat := 11 * (stepBudget + 150)

/-- A `T`-step chronological RAM trace `tr` is encoded on the first `T * recBits w` wires of `σ`. -/
def TraceEncodesOn (w T : Nat) (tr : List MemAccess) (σ : Nat → Bool) : Prop :=
  ∃ hlen : tr.length = T, ∀ i (hi : i < T), decodeRec w (slotLayout w i) σ = tr[i]'(hlen.symm ▸ hi)

/-- **PILLAR 1C MAIN THEOREM (`theorem_w1_ram_compiles_to_local_trivalent_net`, `[机证]`)**:
    Every `T`-step, `w`-bit `W1` Word-RAM machine `M` compiles constructively into a
    **strictly trivalent, zero-shared-memory local network** `net := compileW1RamToTrivalentNet M`:
      1. **Strict graph-trivalence**: `net.isStrictlyTrivalent` (every gate has valence `≤ 3`
         AND every wire has degree `≤ 2` — zero shared memory, zero unbounded fan-out!).
      2. **Exact size bound**: `net.size ≤ compileConst M.stepBudget * M.T * (Nat.log2 (2 * M.T) + 1)^2 * M.w^2`.
      3. **Exact soundness & completeness**: for any bit assignment `σ` on the `T * recBits w`
         chronological trace wires encoding a `T`-step trace `tr`:
         `(∃ σ_ext, AgreesBelow (M.T * recBits M.w) σ σ_ext ∧ net.satisfies σ_ext)`
         **IFF**
         `(∀ i (hi : i < tr.length), tr[i].time = i ∧ tr[i].addr < 2^M.w) ∧`
         `(∃ σ_cpu, AgreesBelow (M.T * recBits M.w) σ σ_cpu ∧ M.cpuStepCircuit.satisfies σ_cpu) ∧`
         `ChronoConsistent tr` (and hence `OperationalRamConsistent tr`!)! -/
theorem theorem_w1_ram_compiles_to_local_trivalent_net (M : W1RamMachine) :
    let net := compileW1RamToTrivalentNet M
    net.isStrictlyTrivalent ∧
    net.size ≤ compileConst M.stepBudget * M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2 ∧
    (∀ (tr : List MemAccess) (σ : Nat → Bool),
      TraceEncodesOn M.w M.T tr σ →
      ((∃ σ_ext, AgreesBelow (M.T * recBits M.w) σ σ_ext ∧ net.satisfies σ_ext) ↔
       ((∀ i (hi : i < tr.length), tr[i].time = i ∧ tr[i].addr < 2 ^ M.w) ∧
        (∃ σ_cpu, AgreesBelow (M.T * recBits M.w) σ σ_cpu ∧ M.cpuStepCircuit.satisfies σ_cpu) ∧
        ChronoConsistent tr))) := by
  let k := nextPow2Exp M.T
  let N := 2 ^ k
  have hT_pos : 1 ≤ M.T := M.hT
  have hw_pos : 1 ≤ M.w := M.hw
  have hT_lt_N : M.T < N := lt_pow2_nextPow2Exp M.T
  have hN_le_2T : N ≤ 2 * M.T := pow2_nextPow2Exp_le_two_mul hT_pos
  have hN_fits : N ≤ 2 ^ (M.w + 1) := by have := M.hT_fits; rw [Nat.pow_succ]; omega
  let c0 : RawCircuit := { numWires := N * recBits M.w, gates := [] }
  have hwf0 : c0.wellFormed := fun _ h => by cases h
  let c1 := rawCheckInitSlots M.w M.T N c0
  have hc1 := rawCheckInitSlots_spec M.w M.T N hN_fits c0 hwf0 (Nat.le_refl _)
  let initSlots : List (Nat → Nat) := (List.range N).map (slotLayout M.w)
  have hinit_len : initSlots.length = N := by simp [initSlots]
  have hinit_wf : ∀ r ∈ initSlots, ∀ j, j < recBits M.w → r j < c1.numWires := by
    intro r hr j hj
    rw [hc1.2.1]
    simp only [initSlots, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨s, hs, rfl⟩
    simp only [slotLayout, c0]
    have h1 : (s + 1) * recBits M.w ≤ N * recBits M.w := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hsort := rawCompileCompNet_spec M.w (bitonicSortNet k) c1 initSlots hc1.1 hinit_wf
    (by rw [hinit_len]; exact bitonicSortNetDir_valid k true)
  let sorted := rawCompileCompNet M.w (bitonicSortNet k) c1 initSlots
  have hadj := rawCheckAdjList_spec M.w none sorted.2 sorted.1 hsort.1 (fun _ h => by cases h) hsort.2.2.2.2.1
  let c2 := rawCheckAdjList M.w none sorted.2 sorted.1
  have hcut : M.T * recBits M.w ≤ c2.numWires := by
    have hmul : M.T * recBits M.w ≤ N * recBits M.w := Nat.mul_le_mul_right _ (Nat.le_of_lt hT_lt_N)
    have h1 : sorted.1.numWires ≤ c2.numWires := hadj.2.1
    have h2 : sorted.1.numWires = c1.numWires + (bitonicSortNet k).length * (42 * M.w + 36) := hsort.2.1
    have h3 : c1.numWires = N * recBits M.w := hc1.2.1
    omega
  have hcpu := rawAttachCpuCircuit_spec M c2 hadj.1 hcut
  let raw := compileW1RamRaw M
  let pre := raw.toLocalCircuit (compileW1RamRaw_wellFormed M)
  have htri := theorem_circuit_to_strictly_trivalent pre
  have hL_ge1 : 1 ≤ Nat.log2 (2 * M.T) + 1 := by omega
  let L := Nat.log2 (2 * M.T) + 1
  have hL2_ge1 : 1 ≤ L ^ 2 := by
    have : L ^ 2 = L * L := by simp [Nat.pow_succ, Nat.pow_zero]
    rw [this]; exact Nat.mul_le_mul hL_ge1 hL_ge1
  have hw_le_w2 : M.w ≤ M.w ^ 2 := by
    have : M.w ^ 2 = M.w * M.w := by simp [Nat.pow_succ, Nat.pow_zero]
    rw [this]; exact Nat.le_mul_of_pos_right M.w (by omega)
  have hbatch_le : (bitonicSortNet k).length ≤ M.T * L ^ 2 := by
    rw [bitonicSortNet_length]; exact batcherSortCount_O_T_log2_sq hT_pos
  have hTL2w2_ge_Tw : M.T * M.w ≤ M.T * L ^ 2 * M.w ^ 2 := by
    have h1 : M.T ≤ M.T * L ^ 2 := Nat.le_mul_of_pos_right M.T (by omega)
    exact Nat.mul_le_mul h1 hw_le_w2
  have hTL2w2_ge_TL2w : M.T * L ^ 2 * M.w ≤ M.T * L ^ 2 * M.w ^ 2 :=
    Nat.mul_le_mul_left (M.T * L ^ 2) hw_le_w2
  have hTL2w2_ge_Tw2 : M.T * M.w ^ 2 ≤ M.T * L ^ 2 * M.w ^ 2 := by
    have h1 : M.T ≤ M.T * L ^ 2 := Nat.le_mul_of_pos_right M.T (by omega)
    exact Nat.mul_le_mul_right (M.w ^ 2) h1
  have h2m_assoc : ∀ (a b c d : Nat), a * b * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    rw [Nat.mul_assoc a b (c * d), ← Nat.mul_assoc b c d, Nat.mul_comm b c,
        Nat.mul_assoc c b d, ← Nat.mul_assoc a c (b * d)]
  have hpre_gates : pre.gates.length ≤ (M.stepBudget + 150) * (M.T * L ^ 2 * M.w ^ 2) := by
    have hg_raw : pre.gates.length = c2.gates.length + M.cpuStepCircuit.gates.length := hcpu.2.2.1
    have hg_c2 : c2.gates.length ≤ sorted.1.gates.length + N * (8 * M.w + 17) := by
      have := hadj.2.2.2.1; rw [hsort.2.2.2.1, hinit_len] at this; exact this
    have hg_sort : sorted.1.gates.length = c1.gates.length + (bitonicSortNet k).length * (42 * M.w + 36) :=
      hsort.2.2.1
    have hg_c1 : c1.gates.length ≤ N * recBits M.w := by simpa [c0] using hc1.2.2.1
    have h1 : N * recBits M.w ≤ 14 * (M.T * M.w) := by
      have hrb : recBits M.w ≤ 7 * M.w := by simp [recBits]; omega
      have hmul := Nat.mul_le_mul hN_le_2T hrb
      have heq : 2 * M.T * (7 * M.w) = 14 * (M.T * M.w) := h2m_assoc 2 M.T 7 M.w
      omega
    have h2 : (bitonicSortNet k).length * (42 * M.w + 36) ≤ 78 * (M.T * L ^ 2 * M.w) := by
      have hcw : 42 * M.w + 36 ≤ 78 * M.w := by omega
      have hmul := Nat.mul_le_mul hbatch_le hcw
      have heq : M.T * L ^ 2 * (78 * M.w) = 78 * (M.T * L ^ 2 * M.w) := by
        rw [Nat.mul_comm 78 M.w, ← Nat.mul_assoc, Nat.mul_comm (M.T * L ^ 2) M.w,
            Nat.mul_comm (M.w * (M.T * L ^ 2)) 78, Nat.mul_comm M.w (M.T * L ^ 2)]
      omega
    have h3 : N * (8 * M.w + 17) ≤ 50 * (M.T * M.w) := by
      have hcw : 8 * M.w + 17 ≤ 25 * M.w := by omega
      have hmul := Nat.mul_le_mul hN_le_2T hcw
      have heq : 2 * M.T * (25 * M.w) = 50 * (M.T * M.w) := h2m_assoc 2 M.T 25 M.w
      omega
    have h4 : M.cpuStepCircuit.gates.length ≤ M.stepBudget * (M.T * M.w ^ 2) := by
      have := M.hCpuGatesLe; rw [Nat.mul_assoc] at this; exact this
    have h5 : M.stepBudget * (M.T * M.w ^ 2) ≤ M.stepBudget * (M.T * L ^ 2 * M.w ^ 2) :=
      Nat.mul_le_mul_left M.stepBudget hTL2w2_ge_Tw2
    rw [Nat.add_mul]
    omega
  have hpre_wires : pre.numWires ≤ (M.stepBudget + 150) * (M.T * L ^ 2 * M.w ^ 2) := by
    have hw_raw : pre.numWires = c2.numWires + (M.cpuStepCircuit.numWires - M.T * recBits M.w) := hcpu.2.1
    have hw_c2 : c2.numWires ≤ sorted.1.numWires + N * (8 * M.w + 15) := by
      have := hadj.2.2.1; rw [hsort.2.2.2.1, hinit_len] at this; exact this
    have hw_sort : sorted.1.numWires = c1.numWires + (bitonicSortNet k).length * (42 * M.w + 36) :=
      hsort.2.1
    have hw_c1 : c1.numWires = N * recBits M.w := hc1.2.1
    have h1 : N * recBits M.w ≤ 14 * (M.T * M.w) := by
      have hrb : recBits M.w ≤ 7 * M.w := by simp [recBits]; omega
      have hmul := Nat.mul_le_mul hN_le_2T hrb
      have heq : 2 * M.T * (7 * M.w) = 14 * (M.T * M.w) := h2m_assoc 2 M.T 7 M.w
      omega
    have h2 : (bitonicSortNet k).length * (42 * M.w + 36) ≤ 78 * (M.T * L ^ 2 * M.w) := by
      have hcw : 42 * M.w + 36 ≤ 78 * M.w := by omega
      have hmul := Nat.mul_le_mul hbatch_le hcw
      have heq : M.T * L ^ 2 * (78 * M.w) = 78 * (M.T * L ^ 2 * M.w) := by
        rw [Nat.mul_comm 78 M.w, ← Nat.mul_assoc, Nat.mul_comm (M.T * L ^ 2) M.w,
            Nat.mul_comm (M.w * (M.T * L ^ 2)) 78, Nat.mul_comm M.w (M.T * L ^ 2)]
      omega
    have h3 : N * (8 * M.w + 15) ≤ 46 * (M.T * M.w) := by
      have hcw : 8 * M.w + 15 ≤ 23 * M.w := by omega
      have hmul := Nat.mul_le_mul hN_le_2T hcw
      have heq : 2 * M.T * (23 * M.w) = 46 * (M.T * M.w) := h2m_assoc 2 M.T 23 M.w
      omega
    have h4 : M.cpuStepCircuit.numWires - M.T * recBits M.w ≤ M.stepBudget * (M.T * M.w ^ 2) := by
      have := M.hCpuWiresLe; rw [Nat.mul_assoc] at this; omega
    have h5 : M.stepBudget * (M.T * M.w ^ 2) ≤ M.stepBudget * (M.T * L ^ 2 * M.w ^ 2) :=
      Nat.mul_le_mul_left M.stepBudget hTL2w2_ge_Tw2
    rw [Nat.add_mul]
    omega
  have hsize_bound :
      (compileW1RamToTrivalentNet M).size ≤
      compileConst M.stepBudget * M.T * L ^ 2 * M.w ^ 2 := by
    have hgl : (compileW1RamToTrivalentNet M).gates.length ≤ 4 * pre.gates.length := htri.2.1
    have hnw : (compileW1RamToTrivalentNet M).numWires ≤ pre.numWires + 6 * pre.gates.length := htri.2.2.1
    simp only [LocalCircuit.size, compileConst]
    have hmul_assoc : 11 * (M.stepBudget + 150) * M.T * L ^ 2 * M.w ^ 2 =
                      11 * ((M.stepBudget + 150) * (M.T * L ^ 2 * M.w ^ 2)) := by
      rw [Nat.mul_assoc (11 * (M.stepBudget + 150)) M.T (L ^ 2),
          Nat.mul_assoc (11 * (M.stepBudget + 150)) (M.T * L ^ 2) (M.w ^ 2),
          Nat.mul_assoc 11 (M.stepBudget + 150)]
    rw [hmul_assoc]
    omega
  refine ⟨htri.1, hsize_bound, ?_⟩
  intro tr σ ⟨htr_len, htr_enc⟩
  have hT_le_pre : M.T * recBits M.w ≤ pre.numWires := by
    have hpre_nw : pre.numWires = c2.numWires + (M.cpuStepCircuit.numWires - M.T * recBits M.w) := hcpu.2.1
    omega
  have hdecode_pad : ∀ σ',
      AgreesBelow (M.T * recBits M.w) σ σ' →
      (∀ i, M.T ≤ i → i < N → decodeRec M.w (slotLayout M.w i) σ' = padRecord M.w i) →
      initSlots.map (fun r => decodeRec M.w r σ') = padTrace M.w N tr := by
    intro σ' hag hpad
    apply List.ext_getElem
    · simp [initSlots, padTrace, htr_len]; omega
    · intro i h1 h2
      have hiN : i < N := by simp [initSlots] at h1; exact h1
      simp only [initSlots, padTrace, List.getElem_map, List.getElem_range]
      by_cases hiT : i < M.T
      · rw [List.getElem_append_left (by omega)]
        have heq_rec : decodeRec M.w (slotLayout M.w i) σ' = decodeRec M.w (slotLayout M.w i) σ := by
          apply decodeRec_ext; intro j hj
          have hidx : slotLayout M.w i j < M.T * recBits M.w := by
            simp only [slotLayout]
            have h1 : (i + 1) * recBits M.w ≤ M.T * recBits M.w := Nat.mul_le_mul_right _ hiT
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          exact (hag _ hidx).symm
        rw [heq_rec, htr_enc i hiT]
      · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
        rw [hpad i (by omega) hiN]
        have heq_t : tr.length + (i - tr.length) = i := by omega
        rw [heq_t]
  have hpad_dt : (∀ i (hi : i < tr.length), tr[i].time = i) →
      DistinctTimes (padTrace M.w N tr) := by
    intro htime
    rw [DistinctTimes, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hplen : (padTrace M.w N tr).length = N := padTrace_length M.w N tr (by omega)
    have hi_time : (padTrace M.w N tr)[i].time = i := by
      by_cases hiT : i < M.T
      · simp only [padTrace, List.getElem_append_left (by omega : i < tr.length)]
        exact htime i (by omega)
      · simp only [padTrace, List.getElem_append_right (by omega : tr.length ≤ i),
          List.getElem_map, List.getElem_range, padRecord]
        omega
    have hj_time : (padTrace M.w N tr)[j].time = j := by
      by_cases hjT : j < M.T
      · simp only [padTrace, List.getElem_append_left (by omega : j < tr.length)]
        exact htime j (by omega)
      · simp only [padTrace, List.getElem_append_right (by omega : tr.length ≤ j),
          List.getElem_map, List.getElem_range, padRecord]
        omega
    omega
  constructor
  · rintro ⟨σ_ext, hag_ext, hsat_net⟩
    have hsat_pre : pre.satisfies σ_ext :=
      (htri.2.2.2.2 σ_ext).mp ⟨σ_ext, agreesBelow_refl _ _, hsat_net⟩
    have ⟨hsc2, hcpu_ex⟩ := hcpu.2.2.2.1 σ_ext hsat_pre
    have ⟨hssort, hadj_ok⟩ := hadj.2.2.2.2.1 σ_ext hsc2
    have ⟨hsc1, hsort_eq⟩ := hsort.2.2.2.2.2.1 σ_ext hssort
    have ⟨_, hinit_ok⟩ := (hc1.2.2.2 σ_ext).mp hsc1
    have hreal_ok : ∀ i (hi : i < tr.length), tr[i].time = i ∧ tr[i].addr < 2 ^ M.w := by
      intro i hi
      have hiT : i < M.T := by omega
      have h1 := hinit_ok i (Nat.lt_trans hiT hT_lt_N)
      simp only [hiT, ↓reduceIte] at h1
      have heq_rec : decodeRec M.w (slotLayout M.w i) σ_ext = tr[i] := by
        rw [← htr_enc i hiT]
        apply decodeRec_ext; intro j hj
        have hidx : slotLayout M.w i j < M.T * recBits M.w := by
          simp only [slotLayout]
          have h2 : (i + 1) * recBits M.w ≤ M.T * recBits M.w := Nat.mul_le_mul_right _ hiT
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        exact (hag_ext _ hidx).symm
      rw [heq_rec] at h1
      exact h1
    have hpad_ok : ∀ i, M.T ≤ i → i < N → decodeRec M.w (slotLayout M.w i) σ_ext = padRecord M.w i := by
      intro i hiT hiN
      have h1 := hinit_ok i hiN
      simp only [show ¬ (i < M.T) by omega, ↓reduceIte] at h1
      exact h1
    have hinit_eq_pad : initSlots.map (fun r => decodeRec M.w r σ_ext) = padTrace M.w N tr :=
      hdecode_pad σ_ext hag_ext hpad_ok
    rw [hinit_eq_pad] at hsort_eq
    have hbatch := theorem_batcher_sortnet_verifies_ram_trace k (padTrace M.w N tr)
      (padTrace_length M.w N tr (by omega))
    have hdt := hpad_dt (fun i hi => (hreal_ok i hi).1)
    have hsac : SortedAdjacentConsistent (padTrace M.w N tr)
        (runCompNet addrTimeLe (bitonicSortNet k) (padTrace M.w N tr)) := by
      refine ⟨hbatch.2.1, hbatch.2.2.1, ?_⟩
      rw [← hsort_eq]
      exact hadj_ok
    have hcc_pad : ChronoConsistent (padTrace M.w N tr) := (hbatch.2.2.2 hdt).2.mpr hsac
    have haddr_tr : ∀ a ∈ tr, a.addr < 2 ^ M.w := by
      intro a ha
      rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
      exact (hreal_ok i hi).2
    have hcc_tr : ChronoConsistent tr := (chronoConsistent_padTrace_iff M.w N tr haddr_tr).mpr hcc_pad
    obtain ⟨σ_cpu, hag_cpu, hsat_cpu⟩ := hcpu_ex
    exact ⟨hreal_ok, ⟨σ_cpu, agreesBelow_trans hag_ext hag_cpu, hsat_cpu⟩, hcc_tr⟩
  · rintro ⟨hreal_ok, ⟨σ_cpu, hag_cpu, hsat_cpu⟩, hcc_tr⟩
    let σ0 : Nat → Bool := fun wire =>
      if wire < M.T * recBits M.w then σ wire
      else
        let s := wire / recBits M.w
        let j := wire % recBits M.w
        if j < M.w + 1 then bitOfNat s j
        else if j < 2 * M.w + 2 then bitOfNat (2 ^ M.w) (j - (M.w + 1))
        else false
    have hag0 : AgreesBelow (M.T * recBits M.w) σ σ0 := fun u hu => by simp [σ0, hu]
    have hslot_pad : ∀ i, M.T ≤ i → i < N → decodeRec M.w (slotLayout M.w i) σ0 = padRecord M.w i := by
      intro i hiT hiN
      have hrb_pos : 0 < recBits M.w := by simp [recBits]
      have hwire_ge : ∀ j, j < recBits M.w → ¬ (i * recBits M.w + j < M.T * recBits M.w) := by
        intro j _
        have h1 : M.T * recBits M.w ≤ i * recBits M.w := Nat.mul_le_mul_right _ hiT
        omega
      have hdiv_mod : ∀ j, j < recBits M.w →
          (i * recBits M.w + j) / recBits M.w = i ∧ (i * recBits M.w + j) % recBits M.w = j := by
        intro j hj
        constructor
        · rw [Nat.mul_comm, Nat.mul_add_div hrb_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
        · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp only [decodeRec, padRecord, MemAccess.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hbits : ∀ j, j < M.w + 1 → σ0 (slotLayout M.w i j) = bitOfNat i j := by
          intro j hj
          have hjr : j < recBits M.w := by simp [recBits]; omega
          have ⟨hd, hm⟩ := hdiv_mod j hjr
          simp only [σ0, slotLayout, if_neg (hwire_ge j hjr), hd, hm, if_pos hj]
        rw [natOfBits_congr (M.w + 1) hbits]
        exact natOfBits_bitOfNat (M.w + 1) i (by omega)
      · have hbits : ∀ j, j < M.w + 1 → σ0 (slotLayout M.w i (M.w + 1 + j)) = bitOfNat (2 ^ M.w) j := by
          intro j hj
          have hjr : M.w + 1 + j < recBits M.w := by simp [recBits]; omega
          have ⟨hd, hm⟩ := hdiv_mod (M.w + 1 + j) hjr
          simp only [σ0, slotLayout, if_neg (hwire_ge _ hjr), hd, hm,
            if_neg (by omega : ¬ (M.w + 1 + j < M.w + 1)),
            if_pos (by omega : M.w + 1 + j < 2 * M.w + 2)]
          have hsub : M.w + 1 + j - (M.w + 1) = j := by omega
          rw [hsub]
        rw [natOfBits_congr (M.w + 1) hbits]
        exact natOfBits_bitOfNat (M.w + 1) (2 ^ M.w) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos M.w; omega)
      · have hjr : 2 * M.w + 2 < recBits M.w := by simp [recBits]; omega
        have ⟨hd, hm⟩ := hdiv_mod (2 * M.w + 2) hjr
        simp only [σ0, slotLayout, if_neg (hwire_ge _ hjr), hd, hm,
          if_neg (by omega : ¬ (2 * M.w + 2 < M.w + 1)),
          if_neg (by omega : ¬ (2 * M.w + 2 < 2 * M.w + 2))]
      · rw [natOfBits_eq_zero_iff]
        intro j hj
        have hjr : 2 * M.w + 3 + j < recBits M.w := by simp [recBits]; omega
        have ⟨hd, hm⟩ := hdiv_mod (2 * M.w + 3 + j) hjr
        simp only [σ0, slotLayout, if_neg (hwire_ge _ hjr), hd, hm,
          if_neg (by omega : ¬ (2 * M.w + 3 + j < M.w + 1)),
          if_neg (by omega : ¬ (2 * M.w + 3 + j < 2 * M.w + 2))]
      · rw [natOfBits_eq_zero_iff]
        intro j hj
        have hjr : 3 * M.w + 3 + j < recBits M.w := by simp [recBits]; omega
        have ⟨hd, hm⟩ := hdiv_mod (3 * M.w + 3 + j) hjr
        simp only [σ0, slotLayout, if_neg (hwire_ge _ hjr), hd, hm,
          if_neg (by omega : ¬ (3 * M.w + 3 + j < M.w + 1)),
          if_neg (by omega : ¬ (3 * M.w + 3 + j < 2 * M.w + 2))]
    have hsat_c1 : c1.satisfies σ0 := by
      refine (hc1.2.2.2 σ0).mpr ⟨(fun _ h => by cases h), fun i hiN => ?_⟩
      by_cases hiT : i < M.T
      · simp only [hiT, ↓reduceIte]
        have heq_rec : decodeRec M.w (slotLayout M.w i) σ0 = tr[i]'(htr_len.symm ▸ hiT) := by
          rw [← htr_enc i hiT]
          apply decodeRec_ext; intro j hj
          have hidx : slotLayout M.w i j < M.T * recBits M.w := by
            simp only [slotLayout]
            have h1 : (i + 1) * recBits M.w ≤ M.T * recBits M.w := Nat.mul_le_mul_right _ hiT
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          exact (hag0 _ hidx).symm
        rw [heq_rec]; exact hreal_ok i (htr_len.symm ▸ hiT)
      · simp only [hiT, ↓reduceIte]; exact hslot_pad i (by omega) hiN
    obtain ⟨σ1, hag1, hsat_sort⟩ := hsort.2.2.2.2.2.2 σ0 hsat_c1
    have hag01 : AgreesBelow (M.T * recBits M.w) σ σ1 :=
      agreesBelow_trans hag0 (agreesBelow_mono (by rw [hc1.2.1]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hT_lt_N)) hag1)
    have hinit_eq1 : initSlots.map (fun r => decodeRec M.w r σ1) = padTrace M.w N tr := by
      have hpad1 : ∀ i, M.T ≤ i → i < N → decodeRec M.w (slotLayout M.w i) σ1 = padRecord M.w i := by
        intro i hiT hiN
        rw [← hslot_pad i hiT hiN]
        apply decodeRec_ext; intro j hj
        have hidx : slotLayout M.w i j < c1.numWires := by
          rw [hc1.2.1]; simp only [slotLayout, c0]
          have h1 : (i + 1) * recBits M.w ≤ N * recBits M.w := Nat.mul_le_mul_right _ hiN
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact (hag1 _ hidx).symm
      exact hdecode_pad σ1 hag01 hpad1
    have hsorted_eq1 : sorted.2.map (fun r => decodeRec M.w r σ1) =
        runCompNet addrTimeLe (bitonicSortNet k) (padTrace M.w N tr) := by
      rw [(hsort.2.2.2.2.2.1 σ1 hsat_sort).2, hinit_eq1]
    have haddr_tr : ∀ a ∈ tr, a.addr < 2 ^ M.w := by
      intro a ha; rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩; exact (hreal_ok i hi).2
    have hcc_pad := (chronoConsistent_padTrace_iff M.w N tr haddr_tr).mp hcc_tr
    have hbatch := theorem_batcher_sortnet_verifies_ram_trace k (padTrace M.w N tr)
      (padTrace_length M.w N tr (by omega))
    have hsac := (hbatch.2.2.2 (hpad_dt (fun i hi => (hreal_ok i hi).1))).2.mp hcc_pad
    have hadj_ok1 : AdjListConsistent none (sorted.2.map (fun r => decodeRec M.w r σ1)) := by
      rw [hsorted_eq1]; exact hsac.2.2
    obtain ⟨σ2, hag2, hsat_c2⟩ := hadj.2.2.2.2.2 σ1 hsat_sort hadj_ok1
    have hag02 : AgreesBelow (M.T * recBits M.w) σ σ2 :=
      agreesBelow_trans hag01 (agreesBelow_mono (by
        have h1 : sorted.1.numWires = c1.numWires + (bitonicSortNet k).length * (42 * M.w + 36) := hsort.2.1
        have h2 : c1.numWires = N * recBits M.w := hc1.2.1
        have h3 : M.T * recBits M.w ≤ N * recBits M.w := Nat.mul_le_mul_right _ (Nat.le_of_lt hT_lt_N)
        omega) hag2)
    have hcpu_ex2 : ∃ σ_c, AgreesBelow (M.T * recBits M.w) σ2 σ_c ∧ M.cpuStepCircuit.satisfies σ_c :=
      ⟨σ_cpu, fun u hu => (hag02 u hu).symm.trans (hag_cpu u hu), hsat_cpu⟩
    obtain ⟨σ3, hag3, hsat_raw⟩ := hcpu.2.2.2.2 σ2 hsat_c2 hcpu_ex2
    obtain ⟨σ4, hag4, hsat_net⟩ := (htri.2.2.2.2 σ3).mpr hsat_raw
    exact ⟨σ4, agreesBelow_trans hag02 (agreesBelow_trans (agreesBelow_mono hcut hag3)
      (agreesBelow_mono hT_le_pre hag4)), hsat_net⟩

end Pillar1CTrivalentCompiler

/-! ## PILLAR 1D (`atg_main.tex §9.1` + Sprint 45D Transfer):
    Abstract `PlanarSpectralBound` Structure (Zero Custom Postulates) and Transfer Theorem
    to General Random-Access `W1` Word-RAM -/

section Pillar1DSpectralTransfer

/-- **Packaged Planar Spectral Bound (`PlanarSpectralBound`, zero custom Lean postulates!)**:
    Cleanly abstracts the two ingredients of an ATG multi-copy planar spectral lower bound
    (such as Sprint `45D`'s 2D equilateral-triangle 3-way fan copy `Y_diag(d)` vs `U_CW(d)`,
    or `atg_main.tex §17`'s two-phase matrix-product BK circuit gap) without declaring any
    custom Lean postulate:
      1. Any strictly-trivalent local network `net` realizing the BK observation tensor at scale `N`
         has spectral price bounded above by `gateSpectralCap * net.size`.
      2. The BK observation tensor at scale `N ≥ N0` has planar spectral lower bound
         `alpha * N ≤ bkSpectralPrice N` (`alpha > 0`). -/
structure PlanarSpectralBound (K : Type) (F : OrderedField K) where
  bkSpectralPrice : Nat → K
  gateSpectralCap : K
  gateSpectralCap_pos : F.lt F.zero gateSpectralCap
  realizes_bk : Nat → LocalCircuit → Prop
  spectral_le_trivalent_size : ∀ (N : Nat) (net : LocalCircuit),
    net.isStrictlyTrivalent → realizes_bk N net →
    F.le (bkSpectralPrice N) (F.mul gateSpectralCap (F.ofNat net.size))
  alpha : K
  alpha_pos : F.lt F.zero alpha
  N0 : Nat
  spectral_lb : ∀ N, N0 ≤ N → F.le (F.mul alpha (F.ofNat N)) (bkSpectralPrice N)

/-- **PILLAR 1D MAIN TRANSFER THEOREM (`theorem_atg_spectral_lb_transfers_to_w1_ram`, `[机证-条件于ATG公理]`)**:
    For ANY `OrderedField K`, ANY packaged `B : PlanarSpectralBound K F`, and ANY `W1` Word-RAM
    machine `M` (step count `T`, word width `w`, CPU step budget `stepBudget`) whose compiled
    strictly-trivalent verifier network realizes the BK observation tensor at scale `N ≥ B.N0`:
      `c_RAM * N ≤ T * (log2(2T) + 1)^2 * w^2`,
    with explicit strictly positive constant
      `c_RAM := B.alpha / (compileConst M.stepBudget * B.gateSpectralCap) > 0`!
    This directly breaks the shared-pointer barrier that stopped `31F` & `40D/40E`: random-access
    pointers in `W1 / W2-IO` cannot evade a planar spectral lower bound by more than a
    `O((log2(2T) + 1)^2 * w^2)` Batcher-sorting factor! -/
theorem theorem_atg_spectral_lb_transfers_to_w1_ram
    {K : Type} (F : OrderedField K) (B : PlanarSpectralBound K F)
    (M : W1RamMachine) (N : Nat) (hN : B.N0 ≤ N)
    (hreal : B.realizes_bk N (compileW1RamToTrivalentNet M)) :
    let c_RAM := F.div B.alpha (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap)
    F.lt F.zero c_RAM ∧
    F.le (F.mul c_RAM (F.ofNat N))
         (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2)) := by
  have hcomp := theorem_w1_ram_compiles_to_local_trivalent_net M
  have hC_pos : F.lt F.zero (F.ofNat (compileConst M.stepBudget)) :=
    F.ofNat_pos (by simp [compileConst]; omega)
  have hden_pos : F.lt F.zero (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap) :=
    F.mul_pos hC_pos B.gateSpectralCap_pos
  have hc_pos : F.lt F.zero (F.div B.alpha (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap)) :=
    F.div_pos B.alpha_pos hden_pos
  refine ⟨hc_pos, ?_⟩
  -- Chain: alpha * N ≤ bkSpectralPrice N ≤ gateSpectralCap * net.size
  --        ≤ gateSpectralCap * (compileConst * T * (log2(2T)+1)^2 * w^2)
  have h1 : F.le (F.mul B.alpha (F.ofNat N)) (B.bkSpectralPrice N) := B.spectral_lb N hN
  have h2 : F.le (B.bkSpectralPrice N) (F.mul B.gateSpectralCap (F.ofNat (compileW1RamToTrivalentNet M).size)) :=
    B.spectral_le_trivalent_size N (compileW1RamToTrivalentNet M) hcomp.1 hreal
  have h3_nat : (compileW1RamToTrivalentNet M).size ≤
      compileConst M.stepBudget * (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2) := by
    have hsz := hcomp.2.1
    rw [Nat.mul_assoc (compileConst M.stepBudget) M.T,
        Nat.mul_assoc (compileConst M.stepBudget) (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2)] at hsz
    exact hsz
  have h3 : F.le (F.ofNat (compileW1RamToTrivalentNet M).size)
                 (F.mul (F.ofNat (compileConst M.stepBudget))
                        (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2))) := by
    rw [← F.ofNat_mul]; exact F.ofNat_le_ofNat h3_nat
  have h4 := F.mul_le_mul_of_nonneg_left (F.le_of_lt B.gateSpectralCap_pos) h3
  have hchain : F.le (F.mul B.alpha (F.ofNat N))
                     (F.mul (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap)
                            (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2))) := by
    have hcomm : F.mul B.gateSpectralCap
                   (F.mul (F.ofNat (compileConst M.stepBudget))
                          (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2))) =
                 F.mul (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap)
                   (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2)) := by
      rw [← F.mul_assoc, F.mul_comm B.gateSpectralCap]
    rw [← hcomm]
    exact F.le_trans _ _ _ (F.le_trans _ _ _ h1 h2) h4
  -- Divide both sides by den = compileConst * gateSpectralCap > 0
  have hdiv := F.div_le_div_of_pos_right hden_pos hchain
  rw [F.mul_comm (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap),
      F.mul_div_cancel (F.ne_of_gt hden_pos),
      ← F.div_mul_eq_mul_div] at hdiv
  exact hdiv

/-- **Instantiation 1 — Sprint 45D `§1.2` 2D Equilateral Triangle Multi-Copy 3-Way Fan Copy**:
    If `N` independent copies of the 3-way fan copy obstruction (`d ≥ 28`, per-copy spectral gap
    `Δ_fan > 0`, e.g. `(1/2) log2 d - (3/2) log2 3 > 0`) are realized by a `W1` Word-RAM machine `M`,
    then `T * (log2(2T) + 1)^2 * w^2 ≥ (Δ_fan / (compileConst * gateCap)) * N`. -/
theorem corollary_45d_triangle_fan_transfers_to_w1_ram
    {K : Type} (F : OrderedField K)
    (Δ_fan gateCap : K) (hΔ : F.lt F.zero Δ_fan) (hg : F.lt F.zero gateCap)
    (realizes : Nat → LocalCircuit → Prop)
    (hcap : ∀ N net, net.isStrictlyTrivalent → realizes N net →
      F.le (F.mul Δ_fan (F.ofNat N)) (F.mul gateCap (F.ofNat net.size)))
    (M : W1RamMachine) (N : Nat) (hreal : realizes N (compileW1RamToTrivalentNet M)) :
    F.le (F.mul (F.div Δ_fan (F.mul (F.ofNat (compileConst M.stepBudget)) gateCap)) (F.ofNat N))
         (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2)) :=
  (theorem_atg_spectral_lb_transfers_to_w1_ram F
    { bkSpectralPrice := fun n => F.mul Δ_fan (F.ofNat n)
      gateSpectralCap := gateCap
      gateSpectralCap_pos := hg
      realizes_bk := realizes
      spectral_le_trivalent_size := hcap
      alpha := Δ_fan
      alpha_pos := hΔ
      N0 := 0
      spectral_lb := fun _ _ => F.le_refl _ }
    M N (Nat.zero_le N) hreal).2

/-- **Instantiation 2 — Sprint 45D / `atg_main.tex §17` Two-Phase Matrix-Product BK Circuit Gap**:
    With `45D` Pillar 4's exact constructive constant `α_17 = (81 / (4096 * K2 * (1 + M_p))) * η^2 > 0`
    for `n_D = N` blinded matrix-product demands, any `W1` Word-RAM realizing the §17 BK tensor obeys
      `(α_17 / (compileConst * gateCap)) * N ≤ T * (log2(2T) + 1)^2 * w^2`! -/
theorem corollary_sec17_two_phase_bk_transfers_to_w1_ram
    {K : Type} (F : OrderedField K)
    (K2 M_p η gateCap : K)
    (hK2 : F.lt F.zero K2) (hMp : F.le F.zero M_p) (hη : F.lt F.zero η) (hg : F.lt F.zero gateCap)
    (realizes : Nat → LocalCircuit → Prop)
    (hcap : ∀ N net, net.isStrictlyTrivalent → realizes N net →
      F.le (F.mul (F.mul (F.div (F.ofNat 81)
                           (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M_p))))
                         (F.sq η))
                  (F.ofNat N))
           (F.mul gateCap (F.ofNat net.size)))
    (M : W1RamMachine) (N : Nat) (hreal : realizes N (compileW1RamToTrivalentNet M)) :
    let α17 := F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M_p)))) (F.sq η)
    F.lt F.zero α17 ∧
    F.le (F.mul (F.div α17 (F.mul (F.ofNat (compileConst M.stepBudget)) gateCap)) (F.ofNat N))
         (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2)) := by
  have h1Mp : F.lt F.zero (F.add F.one M_p) := by
    have h1 := F.add_le_add_left _ _ F.one hMp
    rw [F.add_zero] at h1
    exact F.lt_of_lt_of_le F.zero_lt_one h1
  have hden : F.lt F.zero (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M_p))) :=
    F.mul_pos (F.ofNat_pos (by omega)) (F.mul_pos hK2 h1Mp)
  have hα : F.lt F.zero
      (F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M_p)))) (F.sq η)) :=
    F.mul_pos (F.div_pos (F.ofNat_pos (by omega)) hden) (F.mul_pos hη hη)
  refine ⟨hα, ?_⟩
  exact (theorem_atg_spectral_lb_transfers_to_w1_ram F
    { bkSpectralPrice := fun n =>
        F.mul (F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M_p)))) (F.sq η)) (F.ofNat n)
      gateSpectralCap := gateCap
      gateSpectralCap_pos := hg
      realizes_bk := realizes
      spectral_le_trivalent_size := hcap
      alpha := F.mul (F.div (F.ofNat 81) (F.mul (F.ofNat 4096) (F.mul K2 (F.add F.one M_p)))) (F.sq η)
      alpha_pos := hα
      N0 := 0
      spectral_lb := fun _ _ => F.le_refl _ }
    M N (Nat.zero_le N) hreal).2

end Pillar1DSpectralTransfer

/-! ## MASTER THEOREM: `track46d_atg_methodology_master`
    Bundling All 3 ATG Methodology Pillars (`§9.1` W1 Word-RAM Batcher-Trivalent Compiler & Spectral
    Transfer + `§12–§13` Bregman Potential & Probe-Contraction Termination + `§9` Constant-Pass
    Iterative Motif Compression Collapse) -/

/-- **MASTER THEOREM (`track46d_atg_methodology_master`)**:
    Cleanly packages all three `atg_main.tex` internal proof-methodology engines formalized in
    Track 46D (`0` imports, `0` gaps, `0` custom Lean postulates):
      - **Pillar 1 (`§9.1`, `[机证]` + `[机证-条件于ATG公理]`)**:
        (1a) `ChronoConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr)` for every
             `DistinctTimes tr` (and operational left-to-right RAM execution equivalence);
        (1b) Concrete Batcher bitonic sorting network `bitonicSortNet k` with exact comparator count
             `4 * length = 2^k * k * (k + 1)` and 0-1-principle verified RAM trace sorting;
        (1c) Constructive compilation of every `T`-step, `w`-bit `W1` Word-RAM machine `M` into a
             strictly-trivalent (`valence ≤ 3`, `wireDegree ≤ 2`, zero shared memory) local network
             of size `≤ compileConst M.stepBudget * T * (log2(2T) + 1)^2 * w^2`;
        (1d) Planar spectral lower bound transfer: any packaged `PlanarSpectralBound` forces
             `T * (log2(2T) + 1)^2 * w^2 ≥ c_RAM * N` with `c_RAM > 0`.
      - **Pillar 2 (`§12–§13`, `[机证]`)**:
        Exact quadratic + hinge-square Bregman divergence positivity (`atg_main.tex` lines 4351 & 4356),
        Fenchel box-optimality gap (`line 4582`), and amortized probe-contraction termination in at
        most `⌈E 0 / γ⌉` rounds.
      - **Pillar 3 (`§9`, `[机证]`)**:
        Constant-pass iterative motif compression collapse (`r = ⌈A / d⌉` passes shrink
        `Y 0 ≤ e * h^A` down to `Y r ≤ 2 * e * h^b` for `h^b ≥ 2, h^d ≥ 3`, and `Y (r + 1) ≤ 2 * e * h^b`
        even at `b = 0`), plus sharpness boundary falsification witnesses. -/
theorem track46d_atg_methodology_master
    {K : Type} (F : OrderedField K) :
    -- Pillar 1A: Exact Gurevich-Shelah / ATG §9.1 memory consistency iff sorted-adjacent
    (∀ tr : List MemAccess, DistinctTimes tr →
      (ChronoConsistent tr ↔ SortedAdjacentConsistent tr (sortByAddrTime tr))) ∧
    -- Pillar 1B: Exact Batcher bitonic sorting network count & verified RAM trace sorting
    (∀ (k : Nat) (tr : List MemAccess), tr.length = 2 ^ k →
      4 * (bitonicSortNet k).length = 2 ^ k * k * (k + 1) ∧
      List.Perm tr (runCompNet addrTimeLe (bitonicSortNet k) tr) ∧
      SortedAddrTime (runCompNet addrTimeLe (bitonicSortNet k) tr)) ∧
    -- Pillar 1C: Strictly-trivalent local network compilation of every W1 Word-RAM machine
    (∀ M : W1RamMachine,
      (compileW1RamToTrivalentNet M).isStrictlyTrivalent ∧
      (compileW1RamToTrivalentNet M).size ≤
        compileConst M.stepBudget * M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2) ∧
    -- Pillar 1D: Planar spectral lower bound transfer to W1 Word-RAM
    (∀ (B : PlanarSpectralBound K F) (M : W1RamMachine) (N : Nat),
      B.N0 ≤ N → B.realizes_bk N (compileW1RamToTrivalentNet M) →
      let c_RAM := F.div B.alpha (F.mul (F.ofNat (compileConst M.stepBudget)) B.gateSpectralCap)
      F.lt F.zero c_RAM ∧
      F.le (F.mul c_RAM (F.ofNat N))
           (F.ofNat (M.T * (Nat.log2 (2 * M.T) + 1) ^ 2 * M.w ^ 2))) ∧
    -- Pillar 2A: Quadratic + hinge-square Bregman strict positivity (atg_main.tex line 4351)
    (∀ (n : Nat) (c0 c1 M_thr : K), F.le F.zero c0 → F.le F.zero c1 →
      (∀ y x : Fin n → K,
        quadBregman F n c0 y x = F.mul c0 (F.sqNorm n (fun i => F.sub (y i) (x i))) ∧
        F.le F.zero (atgBregman F n c0 c1 M_thr y x)) ∧
      (∀ u v : K,
        F.le (F.sq (F.sub (F.posPart (F.sub v M_thr)) (F.posPart (F.sub u M_thr))))
             (hingeSqBregman F M_thr v u))) ∧
    -- Pillar 2B: Bregman probe-contraction termination in ≤ ⌈E 0 / γ⌉ rounds
    (∀ (n : Nat) (c0 c1 M_thr s γ : K) (_ : F.lt F.zero γ)
      (x : Nat → Fin n → K) (P E : Nat → K) (k : Nat),
      (∀ t, t < k → F.le γ (F.sub (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M_thr (x (t + 1)) (x t))) (P t))) →
      (∀ t, t < k → F.le (F.add (E (t + 1)) (F.sub (F.mul (F.div s (F.ofNat 2)) (atgBregman F n c0 c1 M_thr (x (t + 1)) (x t))) (P t))) (E t)) →
      F.le F.zero (E k) →
      ∀ B_rounds : Nat, F.le (E 0) (F.mul (F.ofNat B_rounds) γ) → k ≤ B_rounds) ∧
    -- Pillar 3: Constant-pass iterative motif compression collapse (atg_main.tex §9)
    (∀ (h e : K) (a b d A : Nat) (Y : Nat → K),
      F.lt F.one h → F.le F.zero e → 1 ≤ d → b + d ≤ a →
      F.le (Y 0) (F.mul e (F.npow h A)) →
      (∀ j, F.le (Y (j + 1)) (F.mul (F.add (F.div (Y j) (F.npow h a)) e) (F.npow h b))) →
      F.le (F.ofNat 2) (F.npow h b) → F.le (F.ofNat 3) (F.npow h d) →
      F.le (Y (natCeilDiv A d)) (F.mul (F.ofNat 2) (F.mul e (F.npow h b)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tr hdt; exact (theorem_ram_mem_consistency_iff_sorted_adjacent tr hdt).1
  · intro k tr hlen
    have h := theorem_batcher_sortnet_verifies_ram_trace k tr hlen
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro M
    have h := theorem_w1_ram_compiles_to_local_trivalent_net M
    exact ⟨h.1, h.2.1⟩
  · intro B M N hN hreal
    exact theorem_atg_spectral_lb_transfers_to_w1_ram F B M N hN hreal
  · intro n c0 c1 M_thr hc0 hc1
    have h := theorem_quadratic_bregman_strict_pos F n c0 c1 M_thr hc0 hc1
    exact ⟨fun y x => ⟨(h.1 y x).1, (h.2.2.1 y x).2.1⟩, fun u v => (h.2.1 u v).2⟩
  · intro n c0 c1 M_thr s γ hγ x P E k hm hd hnn B_rounds hB
    exact (theorem_bregman_probe_contraction_termination F n c0 c1 M_thr s γ hγ x P E k hm hd hnn).2.2.2.1 B_rounds hB
  · intro h e a b d A Y hh he hd hgap hinit hstep hHb2 hHd3
    exact (theorem_iterative_motif_compression_near_linear F h e a b d A Y hh he hd hgap hinit hstep).1 hHb2 hHd3

end S8S10.ATGW1SortingAndBregmanBK
