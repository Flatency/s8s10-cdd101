/-!
# Sprint 36 — Track 36O (`Candidate 101` / `s8s10-cdd101`):
# Division IV (Deep Pure Mathematics):
# Exact Structure of the Base-Point Stabilizer `Stab_F(1) ≅ F × F`
# & Homology-Zero `ANN` Coset Geometry

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO Mathlib, ZERO external imports,
- ZERO incomplete proofs, ZERO custom postulates, ZERO native kernel bypasses;
  depends strictly on standard Lean 4 foundations (`[propext, Classical.choice, Quot.sound]`).

## Mathematical Architecture
- **Part 1 — Exact Reduced Dyadic Rationals `Dyad` (`ℤ[1/2]`), `floorNat`, `dyadFloorLog2`,
  & Brown–Geoghegan Dyadic Staircase `φ : [0, ∞) ≃ [0, 1)`**:
  - Exact canonical dyadic arithmetic, strict total order, exact dyadic scaling `2^s · x`,
  - Constructive floor `floorNat`, exact base-2 exponent bracket `2^s ≤ y < 2^{s+1}`,
  - Exact dyadic staircase `staircase : [0, ∞) → [0, 1)` and inverse `staircaseInv : [0, 1) → [0, ∞)`,
    bijectivity, strict monotonicity, piecewise-affine law on `[n, n+1]`, and exact
    integer-shift equivariance `φ(x + b) = 1 - 2^{-b} (1 - φ(x))`.
- **Part 2 — Piecewise-Dyadic-Affine Homeomorphism Group `PAHomeo`, Thompson's Group `F`,
  Log-Slope 1-Cocycle `J_g`, & Constructive Grid Builder `PAHomeo.ofGrid`**:
  - Canonical knot lists, `eval`, `rSlope`, `lSlope`, `a0`, `tailShift`, `IsIntegerTail`,
    exact `inv`, exact `comp`, functional extensionality `ext_eval`, group laws,
    Thompson generators `genX m`, derived subgroup `[F, F]` (`InDerivedSubgroup`,
    `inDerivedSubgroup_conj`), concrete commutator `comm01 = [x_0, x_1]`,
  - Log-slope 1-cocycle `J_g`, norms `B(g)`, `V(g)`,
  - Bundled Thompson's group `ThompsonF := { g : PAHomeo // g.IsIntegerTail }`,
  - Constructive universal builder `PAHomeo.ofGrid`.
- **Part 3 — Headline 1: Exact Direct-Product Decomposition `Stab_F(1) ≅ F_{(0,1]} × F_{[1,∞)} ≅ F × F`**:
  - Subgroups `F_L`, `F_R`, elementwise commutativity, trivial intersection `F_L ∩ F_R = {id}`,
  - Explicit splitting projections `projL`, `projR` proving unique decomposition `q = q_L ∘ q_R`,
  - Explicit group isomorphism `phiR` (`lift1`) / `phiRInv` (`unlift1`) : `F ≃ F_R ∩ F`
    (and `PAHomeo ≃ F_R`),
  - Explicit group isomorphism `phiL` / `phiLInv` (Brown–Geoghegan staircase conjugation) : `F ≃ F_L`,
  - **`theorem_stab1_exact_direct_product`**: full algebraic decomposition `Stab_F(1) ≅ F × F`.
- **Part 4 — Headline 2 & 3: Homology-Zero `ANN` Subgroup `Stab_F^0(1)` & Closed-UTLC `AltS1` Law**:
  - **`theorem_sh_inf_factors_through_right_component`**: `sh_∞(q_L) = 0`, `sh_∞(q) = sh_∞(q_R)`,
    `a_0(q_R) = 0`, `a_0(q) = a_0(q_L)`, `Stab_F^0(1) ≅ F × ker_F(sh_∞)`,
  - **`theorem_utlc_ann_exact_characterization`**: exact closed-UTLC `ANN` structure & `AltS1`
    variation/obstruction law (`|a_0(Q_rel)| = |a_0(q_L)| ≤ V(q_L)`, `a_0 ≠ 0 → q_L ≠ id ∧ Q_rel ∉ F_R`),
  - Concrete kernel-certified witness `altS1Witness = phiL(x_0) ∘ [x_0, x_1] ∈ Stab_F^0(1)`.
- **Part 5 — Headlines 4, 5, & 6: Coset Geometry `Stab_F(1) \ F ≃ Dyad_{>0}`, Non-Normality &
  Trivial Normal Core, and Breakpoint Decoupling at `1`**:
  - Explicit ≤3-knot transitivity witness `reachDyad : Dyad_{>0} → ThompsonF`,
  - **`theorem_coset_space_bijection_dyadPos`**: explicit `F`-equivariant bijection
    `Stab_F(1) \ F ≃ Dyad_{>0}` and `ANN` coset equality criterion,
  - **`theorem_stab1_not_normal_and_trivial_core`**: `⋂_{g ∈ F} g Stab_F(1) g⁻¹ = {id}`,
    non-normality of `Stab_F(1)`, `Stab_F^0(1)`, and `Stab_F(1) ∩ [F, F]` (Reviewer §4),
  - **`theorem_breakpoint_decoupling_at_one`**: `J_q(1) = log₂ q'_{R,+}(1) - log₂ q'_{L,-}(1)`,
    off-`1` decoupling, global additivity `J_q = J_{q_L} + J_{q_R}`, exact `B` and `V` formulas.
- **Part 6 — Unified Master Theorem (`stabilizer_product_and_ann_coset_geometry_master`)**.
-/

namespace S8S10.StabilizerProductAndAnnCosetGeometry

/-! ============================================================================
    PART 1 — Exact Reduced Dyadic Rationals `Dyad` (`ℤ[1/2]`), `floorNat`,
             `dyadFloorLog2`, and Brown–Geoghegan Dyadic Staircase `φ`
    ============================================================================ -/

/-- Exact integer power of two `2^n : Int`. -/
def pow2 (n : Nat) : Int :=
  ((2 ^ n : Nat) : Int)

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl

theorem pow2_succ (n : Nat) : pow2 (n + 1) = pow2 n * 2 := by
  simp [pow2, Nat.pow_succ]

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow2_succ]
    omega

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  simp [pow2, Nat.pow_add]

theorem int_mul_cancel_pos_right {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hab | hc0
  · omega
  · omega

theorem int_lt_of_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

theorem int_le_of_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hgt hc
    omega

/-- Strong induction on `Nat` (pure `Init`). -/
theorem natStrongInd {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have h : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      apply step
      intro r hr
      exact ih r (by omega)
  intro n
  exact h (n + 1) n (by omega)

/-- Canonical reduced dyadic rational representing `num / 2^exp ∈ ℤ[1/2]`. -/
structure Dyad where
  num : Int
  exp : Nat
  reduced : exp = 0 ∨ num % 2 ≠ 0

theorem Dyad.ext {a b : Dyad} (hn : a.num = b.num) (he : a.exp = b.exp) : a = b := by
  cases a; cases b; simp at hn he; subst hn; subst he; rfl

instance : DecidableEq Dyad := fun a b =>
  if hn : a.num = b.num then
    if he : a.exp = b.exp then
      isTrue (Dyad.ext hn he)
    else
      isFalse (fun h => he (by cases h; rfl))
  else
    isFalse (fun h => hn (by cases h; rfl))

theorem Dyad.ext_val {a b : Dyad}
    (h : a.num * pow2 b.exp = b.num * pow2 a.exp) : a = b := by
  by_cases hle : a.exp ≤ b.exp
  · obtain ⟨d, hd⟩ : ∃ d, b.exp = a.exp + d := ⟨b.exp - a.exp, by omega⟩
    cases d with
    | zero =>
      have he : a.exp = b.exp := by omega
      rw [he] at h
      exact Dyad.ext (int_mul_cancel_pos_right (pow2_pos b.exp) h) he
    | succ d' =>
      have h1 : (a.num * pow2 (d' + 1)) * pow2 a.exp = b.num * pow2 a.exp := by
        rw [Int.mul_assoc, Int.mul_comm (pow2 (d' + 1)), ← pow2_add, ← hd]
        exact h
      have h2 : a.num * pow2 (d' + 1) = b.num :=
        int_mul_cancel_pos_right (pow2_pos a.exp) h1
      have hb_even : b.num % 2 = 0 := by
        rw [← h2, pow2_succ, ← Int.mul_assoc]
        omega
      rcases b.reduced with hb0 | hbodd
      · omega
      · exact False.elim (hbodd hb_even)
  · obtain ⟨d, hd⟩ : ∃ d, a.exp = b.exp + d := ⟨a.exp - b.exp, by omega⟩
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : a.num * pow2 b.exp = (b.num * pow2 (d' + 1)) * pow2 b.exp := by
        rw [Int.mul_assoc, Int.mul_comm (pow2 (d' + 1)), ← pow2_add, ← hd]
        exact h
      have h2 : a.num = b.num * pow2 (d' + 1) :=
        int_mul_cancel_pos_right (pow2_pos b.exp) h1
      have ha_even : a.num % 2 = 0 := by
        rw [h2, pow2_succ, ← Int.mul_assoc]
        omega
      rcases a.reduced with ha0 | haodd
      · omega
      · exact False.elim (haodd ha_even)

/-- Normalize `(p, k)` representing `p / 2^k` into canonical `Dyad`. -/
def Dyad.mkNorm (p : Int) : Nat → Dyad
  | 0 => ⟨p, 0, Or.inl rfl⟩
  | k + 1 =>
    if h : p % 2 = 0 then
      Dyad.mkNorm (p / 2) k
    else
      ⟨p, k + 1, Or.inr h⟩

theorem Dyad.mkNorm_spec (p : Int) (k : Nat) :
    (Dyad.mkNorm p k).num * pow2 k = p * pow2 (Dyad.mkNorm p k).exp := by
  induction k generalizing p with
  | zero => simp [Dyad.mkNorm]
  | succ k ih =>
    unfold Dyad.mkNorm
    split
    · next h =>
      have hih := ih (p / 2)
      have hp : p = (p / 2) * 2 := by omega
      rw [pow2_succ, ← Int.mul_assoc, hih, Int.mul_right_comm, ← hp]
    · simp

def Dyad.ofInt (z : Int) : Dyad := ⟨z, 0, Or.inl rfl⟩
def Dyad.ofNat (n : Nat) : Dyad := Dyad.ofInt (n : Int)
def Dyad.zero : Dyad := Dyad.ofInt 0
def Dyad.one : Dyad := Dyad.ofInt 1

def Dyad.lt (a b : Dyad) : Prop :=
  a.num * pow2 b.exp < b.num * pow2 a.exp

def Dyad.le (a b : Dyad) : Prop :=
  a.num * pow2 b.exp ≤ b.num * pow2 a.exp

instance : LT Dyad := ⟨Dyad.lt⟩
instance : LE Dyad := ⟨Dyad.le⟩

instance (a b : Dyad) : Decidable (Dyad.lt a b) :=
  inferInstanceAs (Decidable (a.num * pow2 b.exp < b.num * pow2 a.exp))

instance (a b : Dyad) : Decidable (Dyad.le a b) :=
  inferInstanceAs (Decidable (a.num * pow2 b.exp ≤ b.num * pow2 a.exp))

instance (a b : Dyad) : Decidable (a < b) := inferInstanceAs (Decidable (Dyad.lt a b))
instance (a b : Dyad) : Decidable (a ≤ b) := inferInstanceAs (Decidable (Dyad.le a b))

theorem Dyad.le_refl (a : Dyad) : a ≤ a := Int.le_refl _
theorem Dyad.lt_irrefl (a : Dyad) : ¬ (a < a) := Int.lt_irrefl _
theorem Dyad.le_of_lt {a b : Dyad} (h : a < b) : a ≤ b := Int.le_of_lt h
theorem Dyad.le_antisymm {a b : Dyad} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Dyad.ext_val (Int.le_antisymm h1 h2)

theorem Dyad.lt_asymm {a b : Dyad} (h : a < b) : ¬ (b < a) := fun h2 =>
  Int.lt_irrefl _ (Int.lt_trans h h2)

theorem Dyad.ne_of_lt {a b : Dyad} (h : a < b) : a ≠ b := fun heq => by
  subst heq; exact Dyad.lt_irrefl a h

theorem Dyad.lt_trans {a b c : Dyad} (h1 : a < b) (h2 : b < c) : a < c := by
  apply int_lt_of_mul_pos_right (pow2_pos b.exp)
  have m1 := Int.mul_lt_mul_of_pos_right h1 (pow2_pos c.exp)
  have m2 := Int.mul_lt_mul_of_pos_right h2 (pow2_pos a.exp)
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  rw [Int.mul_right_comm b.num (pow2 a.exp) (pow2 c.exp)] at m1
  exact Int.lt_trans m1 m2

theorem Dyad.le_trans {a b c : Dyad} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply int_le_of_mul_pos_right (pow2_pos b.exp)
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos c.exp))
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos a.exp))
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  rw [Int.mul_right_comm b.num (pow2 a.exp) (pow2 c.exp)] at m1
  exact Int.le_trans m1 m2

theorem Dyad.lt_of_lt_of_le {a b c : Dyad} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply int_lt_of_mul_pos_right (pow2_pos b.exp)
  have m1 := Int.mul_lt_mul_of_pos_right h1 (pow2_pos c.exp)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos a.exp))
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  rw [Int.mul_right_comm b.num (pow2 a.exp) (pow2 c.exp)] at m1
  exact Int.lt_of_lt_of_le m1 m2

theorem Dyad.lt_of_le_of_lt {a b c : Dyad} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply int_lt_of_mul_pos_right (pow2_pos b.exp)
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos c.exp))
  have m2 := Int.mul_lt_mul_of_pos_right h2 (pow2_pos a.exp)
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  rw [Int.mul_right_comm b.num (pow2 a.exp) (pow2 c.exp)] at m1
  exact Int.lt_of_le_of_lt m1 m2

theorem Dyad.lt_trichotomy (a b : Dyad) : a < b ∨ a = b ∨ b < a := by
  change a.num * pow2 b.exp < b.num * pow2 a.exp ∨ a = b ∨ b.num * pow2 a.exp < a.num * pow2 b.exp
  by_cases h1 : a.num * pow2 b.exp < b.num * pow2 a.exp
  · exact Or.inl h1
  · by_cases h2 : b.num * pow2 a.exp < a.num * pow2 b.exp
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (Dyad.ext_val (by omega)))

theorem Dyad.not_le {a b : Dyad} : ¬ (a ≤ b) ↔ b < a := by
  change ¬ (a.num * pow2 b.exp ≤ b.num * pow2 a.exp) ↔ b.num * pow2 a.exp < a.num * pow2 b.exp
  omega

theorem Dyad.not_lt {a b : Dyad} : ¬ (a < b) ↔ b ≤ a := by
  change ¬ (a.num * pow2 b.exp < b.num * pow2 a.exp) ↔ b.num * pow2 a.exp ≤ a.num * pow2 b.exp
  omega

theorem Dyad.le_iff_lt_or_eq {a b : Dyad} : a ≤ b ↔ a < b ∨ a = b := by
  constructor
  · intro h
    rcases Dyad.lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exact False.elim ((Dyad.not_le.mpr hgt) h)
  · rintro (hlt | heq)
    · exact Dyad.le_of_lt hlt
    · subst heq; exact Dyad.le_refl a

theorem Dyad.zero_le_iff (a : Dyad) : Dyad.zero ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * pow2 a.exp ≤ a.num * pow2 0 ↔ 0 ≤ a.num; simp

theorem Dyad.zero_lt_iff (a : Dyad) : Dyad.zero < a ↔ 0 < a.num := by
  change (0 : Int) * pow2 a.exp < a.num * pow2 0 ↔ 0 < a.num; simp

def Dyad.add (a b : Dyad) : Dyad :=
  Dyad.mkNorm (a.num * pow2 b.exp + b.num * pow2 a.exp) (a.exp + b.exp)

def Dyad.neg (a : Dyad) : Dyad :=
  ⟨-a.num, a.exp, by rcases a.reduced with h0 | hodd; exact Or.inl h0; exact Or.inr (by omega)⟩

def Dyad.sub (a b : Dyad) : Dyad := Dyad.add a (Dyad.neg b)

instance : Add Dyad := ⟨Dyad.add⟩
instance : Neg Dyad := ⟨Dyad.neg⟩
instance : Sub Dyad := ⟨Dyad.sub⟩

theorem Dyad.add_spec (a b : Dyad) :
    (a + b).num * pow2 (a.exp + b.exp) =
      (a.num * pow2 b.exp + b.num * pow2 a.exp) * pow2 (a + b).exp :=
  Dyad.mkNorm_spec _ _

theorem Dyad.neg_num (a : Dyad) : (-a).num = -a.num := rfl
theorem Dyad.neg_exp (a : Dyad) : (-a).exp = a.exp := rfl
theorem Dyad.sub_eq_add_neg (a b : Dyad) : a - b = a + (-b) := rfl

theorem Dyad.add_comm (a b : Dyad) : a + b = b + a := by
  apply Dyad.ext_val
  apply int_mul_cancel_pos_right (pow2_pos (a.exp + b.exp))
  have ha := Dyad.add_spec a b
  have hb := Dyad.add_spec b a
  rw [Nat.add_comm b.exp a.exp] at hb
  calc
    (a + b).num * pow2 (b + a).exp * pow2 (a.exp + b.exp)
        = ((a + b).num * pow2 (a.exp + b.exp)) * pow2 (b + a).exp := Int.mul_right_comm _ _ _
    _ = (a.num * pow2 b.exp + b.num * pow2 a.exp) * pow2 (a + b).exp * pow2 (b + a).exp := by rw [ha]
    _ = (b.num * pow2 a.exp + a.num * pow2 b.exp) * pow2 (b + a).exp * pow2 (a + b).exp := by
          rw [Int.add_comm (a.num * pow2 b.exp), Int.mul_right_comm]
    _ = ((b + a).num * pow2 (a.exp + b.exp)) * pow2 (a + b).exp := by rw [← hb]
    _ = (b + a).num * pow2 (a + b).exp * pow2 (a.exp + b.exp) := Int.mul_right_comm _ _ _

theorem Dyad.add_zero (a : Dyad) : a + Dyad.zero = a := by
  apply Dyad.ext_val
  have ha := Dyad.add_spec a Dyad.zero
  simp [Dyad.zero, Dyad.ofInt] at ha
  exact ha

theorem Dyad.zero_add (a : Dyad) : Dyad.zero + a = a := by
  rw [Dyad.add_comm, Dyad.add_zero]

theorem Dyad.add_assoc (a b c : Dyad) : (a + b) + c = a + (b + c) := by
  apply Dyad.ext_val
  apply int_mul_cancel_pos_right (pow2_pos (a.exp + b.exp + c.exp))
  have hab := Dyad.add_spec a b
  have hbc := Dyad.add_spec b c
  have hL := Dyad.add_spec (a + b) c
  have hR := Dyad.add_spec a (b + c)
  have lhs_val : ((a + b) + c).num * pow2 (a.exp + b.exp + c.exp) =
      (a.num * pow2 b.exp * pow2 c.exp + b.num * pow2 a.exp * pow2 c.exp +
       c.num * pow2 a.exp * pow2 b.exp) * pow2 ((a + b) + c).exp := by
    apply int_mul_cancel_pos_right (pow2_pos (a + b).exp)
    calc
      ((a + b) + c).num * pow2 (a.exp + b.exp + c.exp) * pow2 (a + b).exp
          = (((a + b) + c).num * pow2 ((a + b).exp + c.exp)) * pow2 (a.exp + b.exp) := by
            rw [pow2_add (a.exp + b.exp), pow2_add (a + b).exp]; ac_rfl
      _ = ((a + b).num * pow2 c.exp + c.num * pow2 (a + b).exp) * pow2 ((a + b) + c).exp *
            pow2 (a.exp + b.exp) := by rw [hL]
      _ = (((a + b).num * pow2 (a.exp + b.exp)) * pow2 c.exp +
           c.num * pow2 (a.exp + b.exp) * pow2 (a + b).exp) * pow2 ((a + b) + c).exp := by
            rw [Int.mul_right_comm, Int.add_mul, Int.mul_right_comm (a + b).num,
                Int.mul_right_comm c.num]
      _ = ((a.num * pow2 b.exp + b.num * pow2 a.exp) * pow2 (a + b).exp * pow2 c.exp +
           c.num * (pow2 a.exp * pow2 b.exp) * pow2 (a + b).exp) * pow2 ((a + b) + c).exp := by
            rw [hab, pow2_add]
      _ = (a.num * pow2 b.exp * pow2 c.exp + b.num * pow2 a.exp * pow2 c.exp +
           c.num * pow2 a.exp * pow2 b.exp) * pow2 ((a + b) + c).exp * pow2 (a + b).exp := by
            simp only [Int.add_mul]; ac_rfl
  have rhs_val : (a + (b + c)).num * pow2 (a.exp + b.exp + c.exp) =
      (a.num * pow2 b.exp * pow2 c.exp + b.num * pow2 a.exp * pow2 c.exp +
       c.num * pow2 a.exp * pow2 b.exp) * pow2 (a + (b + c)).exp := by
    apply int_mul_cancel_pos_right (pow2_pos (b + c).exp)
    calc
      (a + (b + c)).num * pow2 (a.exp + b.exp + c.exp) * pow2 (b + c).exp
          = ((a + (b + c)).num * pow2 (a.exp + (b + c).exp)) * pow2 (b.exp + c.exp) := by
            rw [Nat.add_assoc, pow2_add a.exp (b.exp + c.exp), pow2_add a.exp (b + c).exp]; ac_rfl
      _ = (a.num * pow2 (b + c).exp + (b + c).num * pow2 a.exp) * pow2 (a + (b + c)).exp *
            pow2 (b.exp + c.exp) := by rw [hR]
      _ = (a.num * pow2 (b.exp + c.exp) * pow2 (b + c).exp +
           ((b + c).num * pow2 (b.exp + c.exp)) * pow2 a.exp) * pow2 (a + (b + c)).exp := by
            rw [Int.mul_right_comm, Int.add_mul, Int.mul_right_comm a.num,
                Int.mul_right_comm (b + c).num]
      _ = (a.num * (pow2 b.exp * pow2 c.exp) * pow2 (b + c).exp +
           (b.num * pow2 c.exp + c.num * pow2 b.exp) * pow2 (b + c).exp * pow2 a.exp) *
            pow2 (a + (b + c)).exp := by rw [hbc, pow2_add]
      _ = (a.num * pow2 b.exp * pow2 c.exp + b.num * pow2 a.exp * pow2 c.exp +
           c.num * pow2 a.exp * pow2 b.exp) * pow2 (a + (b + c)).exp * pow2 (b + c).exp := by
            simp only [Int.add_mul]; ac_rfl
  calc
    ((a + b) + c).num * pow2 (a + (b + c)).exp * pow2 (a.exp + b.exp + c.exp)
        = (((a + b) + c).num * pow2 (a.exp + b.exp + c.exp)) * pow2 (a + (b + c)).exp :=
          Int.mul_right_comm _ _ _
    _ = (a.num * pow2 b.exp * pow2 c.exp + b.num * pow2 a.exp * pow2 c.exp +
         c.num * pow2 a.exp * pow2 b.exp) * pow2 ((a + b) + c).exp * pow2 (a + (b + c)).exp := by
          rw [lhs_val]
    _ = (a.num * pow2 b.exp * pow2 c.exp + b.num * pow2 a.exp * pow2 c.exp +
         c.num * pow2 a.exp * pow2 b.exp) * pow2 (a + (b + c)).exp * pow2 ((a + b) + c).exp :=
          Int.mul_right_comm _ _ _
    _ = ((a + (b + c)).num * pow2 (a.exp + b.exp + c.exp)) * pow2 ((a + b) + c).exp := by
          rw [← rhs_val]
    _ = (a + (b + c)).num * pow2 ((a + b) + c).exp * pow2 (a.exp + b.exp + c.exp) :=
          Int.mul_right_comm _ _ _

theorem Dyad.add_neg_self (a : Dyad) : a + (-a) = Dyad.zero := by
  apply Dyad.ext_val
  apply int_mul_cancel_pos_right (pow2_pos (a.exp + a.exp))
  have ha := Dyad.add_spec a (-a)
  have h0 : a.num * pow2 a.exp + (-a.num) * pow2 a.exp = 0 := by rw [Int.neg_mul]; omega
  simp [Dyad.zero, Dyad.ofInt]
  change (a + -a).num * pow2 (a.exp + (-a).exp) = 0
  rw [ha, Dyad.neg_num, Dyad.neg_exp, h0, Int.zero_mul]

theorem Dyad.neg_add_self (a : Dyad) : (-a) + a = Dyad.zero := by
  rw [Dyad.add_comm, Dyad.add_neg_self]

theorem Dyad.sub_self (a : Dyad) : a - a = Dyad.zero := Dyad.add_neg_self a

theorem Dyad.sub_zero (a : Dyad) : a - Dyad.zero = a := by
  have hz : -Dyad.zero = Dyad.zero := Dyad.ext (by decide) rfl
  rw [Dyad.sub_eq_add_neg, hz, Dyad.add_zero]

theorem Dyad.add_sub_cancel (a b : Dyad) : a + (b - a) = b := by
  rw [Dyad.sub_eq_add_neg, Dyad.add_comm b (-a), ← Dyad.add_assoc, Dyad.add_neg_self, Dyad.zero_add]

theorem Dyad.sub_add_cancel (a b : Dyad) : (a + b) - b = a := by
  rw [Dyad.sub_eq_add_neg, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]

theorem Dyad.sub_add_cancel_left (a b : Dyad) : (a + b) - a = b := by
  rw [Dyad.add_comm a b, Dyad.sub_add_cancel]

theorem Dyad.sub_add_sub (a b c : Dyad) : (b - a) + (c - b) = c - a := by
  rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg]
  rw [Dyad.add_comm b (-a), Dyad.add_assoc, ← Dyad.add_assoc b, Dyad.add_comm b c,
      Dyad.add_assoc c b (-b), Dyad.add_neg_self, Dyad.add_zero, Dyad.add_comm]

theorem Dyad.neg_neg (a : Dyad) : -(-a) = a := Dyad.ext (by simp [Dyad.neg_num]) rfl

theorem Dyad.neg_add (a b : Dyad) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = Dyad.zero := by
    rw [Dyad.add_assoc, ← Dyad.add_assoc b, Dyad.add_comm b (-a),
        Dyad.add_assoc (-a) b (-b), Dyad.add_neg_self, Dyad.add_zero, Dyad.add_neg_self]
  calc
    -(a + b) = -(a + b) + Dyad.zero := (Dyad.add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (Dyad.add_assoc _ _ _).symm
    _ = Dyad.zero + ((-a) + (-b)) := by rw [Dyad.neg_add_self]
    _ = (-a) + (-b) := Dyad.zero_add _

theorem Dyad.neg_sub (a b : Dyad) : -(a - b) = b - a := by
  rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.neg_neg, Dyad.add_comm, ← Dyad.sub_eq_add_neg]

theorem Dyad.add_left_cancel {a b c : Dyad} (h : c + a = c + b) : a = b := by
  have h' : (-c) + (c + a) = (-c) + (c + b) := by rw [h]
  rw [← Dyad.add_assoc, ← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add, Dyad.zero_add] at h'
  exact h'

theorem Dyad.add_right_cancel {a b c : Dyad} (h : a + c = b + c) : a = b := by
  rw [Dyad.add_comm a c, Dyad.add_comm b c] at h
  exact Dyad.add_left_cancel h

theorem Dyad.add_lt_add_left {a b : Dyad} (c : Dyad) (h : a < b) : c + a < c + b := by
  apply int_lt_of_mul_pos_right (pow2_pos (c.exp + a.exp))
  apply int_lt_of_mul_pos_right (pow2_pos (c.exp + b.exp))
  have hca := Dyad.add_spec c a
  have hcb := Dyad.add_spec c b
  have step1 : (c + a).num * pow2 (c + b).exp * pow2 (c.exp + a.exp) * pow2 (c.exp + b.exp) =
      (c.num * pow2 a.exp * pow2 b.exp + a.num * pow2 c.exp * pow2 b.exp) *
        pow2 c.exp * pow2 (c + a).exp * pow2 (c + b).exp := by
    calc
      (c + a).num * pow2 (c + b).exp * pow2 (c.exp + a.exp) * pow2 (c.exp + b.exp)
          = ((c + a).num * pow2 (c.exp + a.exp)) * pow2 (c + b).exp * pow2 (c.exp + b.exp) := by
            rw [Int.mul_right_comm (c + a).num]
      _ = (c.num * pow2 a.exp + a.num * pow2 c.exp) * pow2 (c + a).exp * pow2 (c + b).exp *
            (pow2 c.exp * pow2 b.exp) := by rw [hca, pow2_add]
      _ = (c.num * pow2 a.exp + a.num * pow2 c.exp) * pow2 b.exp * pow2 c.exp *
            pow2 (c + a).exp * pow2 (c + b).exp := by ac_rfl
      _ = (c.num * pow2 a.exp * pow2 b.exp + a.num * pow2 c.exp * pow2 b.exp) *
            pow2 c.exp * pow2 (c + a).exp * pow2 (c + b).exp := by rw [Int.add_mul]
  have step2 : (c + b).num * pow2 (c + a).exp * pow2 (c.exp + a.exp) * pow2 (c.exp + b.exp) =
      (c.num * pow2 a.exp * pow2 b.exp + b.num * pow2 c.exp * pow2 a.exp) *
        pow2 c.exp * pow2 (c + a).exp * pow2 (c + b).exp := by
    calc
      (c + b).num * pow2 (c + a).exp * pow2 (c.exp + a.exp) * pow2 (c.exp + b.exp)
          = ((c + b).num * pow2 (c.exp + b.exp)) * pow2 (c + a).exp * pow2 (c.exp + a.exp) := by
            ac_rfl
      _ = (c.num * pow2 b.exp + b.num * pow2 c.exp) * pow2 (c + b).exp * pow2 (c + a).exp *
            (pow2 c.exp * pow2 a.exp) := by rw [hcb, pow2_add]
      _ = (c.num * pow2 b.exp + b.num * pow2 c.exp) * pow2 a.exp * pow2 c.exp *
            pow2 (c + a).exp * pow2 (c + b).exp := by ac_rfl
      _ = (c.num * pow2 a.exp * pow2 b.exp + b.num * pow2 c.exp * pow2 a.exp) *
            pow2 c.exp * pow2 (c + a).exp * pow2 (c + b).exp := by
            rw [Int.add_mul, Int.mul_right_comm c.num]
  rw [step1, step2]
  have hlt1 : a.num * pow2 c.exp * pow2 b.exp < b.num * pow2 c.exp * pow2 a.exp := by
    rw [Int.mul_right_comm a.num, Int.mul_right_comm b.num]
    exact Int.mul_lt_mul_of_pos_right h (pow2_pos c.exp)
  have hlt2 : c.num * pow2 a.exp * pow2 b.exp + a.num * pow2 c.exp * pow2 b.exp <
      c.num * pow2 a.exp * pow2 b.exp + b.num * pow2 c.exp * pow2 a.exp := by omega
  have hlt3 := Int.mul_lt_mul_of_pos_right hlt2 (pow2_pos c.exp)
  have hlt4 := Int.mul_lt_mul_of_pos_right hlt3 (pow2_pos (c + a).exp)
  exact Int.mul_lt_mul_of_pos_right hlt4 (pow2_pos (c + b).exp)

theorem Dyad.add_le_add_left {a b : Dyad} (c : Dyad) (h : a ≤ b) : c + a ≤ c + b := by
  rcases Dyad.le_iff_lt_or_eq.mp h with hlt | heq
  · exact Dyad.le_of_lt (Dyad.add_lt_add_left c hlt)
  · subst heq; exact Dyad.le_refl _

theorem Dyad.add_lt_add_right {a b : Dyad} (c : Dyad) (h : a < b) : a + c < b + c := by
  rw [Dyad.add_comm a c, Dyad.add_comm b c]
  exact Dyad.add_lt_add_left c h

theorem Dyad.add_le_add_right {a b : Dyad} (c : Dyad) (h : a ≤ b) : a + c ≤ b + c := by
  rw [Dyad.add_comm a c, Dyad.add_comm b c]
  exact Dyad.add_le_add_left c h

theorem Dyad.sub_pos_iff (a b : Dyad) : Dyad.zero < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := Dyad.add_lt_add_left a h
    rw [Dyad.add_zero, Dyad.add_sub_cancel] at h1; exact h1
  · intro h
    have h1 := Dyad.add_lt_add_right (-a) h
    rw [Dyad.add_neg_self, ← Dyad.sub_eq_add_neg] at h1; exact h1

theorem Dyad.sub_nonneg_iff (a b : Dyad) : Dyad.zero ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := Dyad.add_le_add_left a h
    rw [Dyad.add_zero, Dyad.add_sub_cancel] at h1; exact h1
  · intro h
    have h1 := Dyad.add_le_add_right (-a) h
    rw [Dyad.add_neg_self, ← Dyad.sub_eq_add_neg] at h1; exact h1

theorem Dyad.ofInt_add (a b : Int) : Dyad.ofInt a + Dyad.ofInt b = Dyad.ofInt (a + b) := by
  apply Dyad.ext_val
  have h := Dyad.add_spec (Dyad.ofInt a) (Dyad.ofInt b)
  simp [Dyad.ofInt] at h ⊢
  exact h

theorem Dyad.ofInt_sub (a b : Int) : Dyad.ofInt a - Dyad.ofInt b = Dyad.ofInt (a - b) := by
  apply Dyad.ext_val
  have h := Dyad.add_spec (Dyad.ofInt a) (-Dyad.ofInt b)
  change (Dyad.ofInt a + (-Dyad.ofInt b)).num * pow2 0 =
    (a - b) * pow2 (Dyad.ofInt a + (-Dyad.ofInt b)).exp
  simp only [Dyad.ofInt, Dyad.neg_num, Dyad.neg_exp, Nat.add_zero, pow2_zero, Int.mul_one] at h ⊢
  rw [h]
  have hab : a + -b = a - b := by omega
  rw [hab]

theorem Dyad.ofNat_add_ofNat (a b : Nat) : Dyad.ofNat a + Dyad.ofNat b = Dyad.ofNat (a + b) :=
  Dyad.ofInt_add (a : Int) (b : Int)

theorem Dyad.ofNat_sub_ofNat (a b : Nat) :
    Dyad.ofNat a - Dyad.ofNat b = Dyad.ofInt ((a : Int) - (b : Int)) :=
  Dyad.ofInt_sub (a : Int) (b : Int)

theorem Dyad.ofNat_le_iff (a b : Nat) : Dyad.ofNat a ≤ Dyad.ofNat b ↔ a ≤ b := by
  change ((a : Int) * pow2 0 ≤ (b : Int) * pow2 0) ↔ a ≤ b; simp

theorem Dyad.ofNat_lt_iff (a b : Nat) : Dyad.ofNat a < Dyad.ofNat b ↔ a < b := by
  change ((a : Int) * pow2 0 < (b : Int) * pow2 0) ↔ a < b; simp

/-- Exact dyadic scaling `2^s · x` for any `s : Int` and `x : Dyad`. -/
def Dyad.mulPow2 (s : Int) (x : Dyad) : Dyad :=
  if s ≥ 0 then
    Dyad.mkNorm (x.num * pow2 s.toNat) x.exp
  else
    Dyad.mkNorm x.num (x.exp + (-s).toNat)

theorem Dyad.mulPow2_nonneg_spec {s : Int} (hs : 0 ≤ s) (x : Dyad) :
    (Dyad.mulPow2 s x).num * pow2 x.exp =
      x.num * pow2 s.toNat * pow2 (Dyad.mulPow2 s x).exp := by
  unfold Dyad.mulPow2; rw [if_pos hs]; exact Dyad.mkNorm_spec _ _

theorem Dyad.mulPow2_neg_spec {s : Int} (hs : s < 0) (x : Dyad) :
    (Dyad.mulPow2 s x).num * pow2 (x.exp + (-s).toNat) =
      x.num * pow2 (Dyad.mulPow2 s x).exp := by
  unfold Dyad.mulPow2; have hns : ¬ (s ≥ 0) := by omega
  rw [if_neg hns]; exact Dyad.mkNorm_spec _ _

theorem Dyad.mulPow2_spec_diff (s : Int) (p n : Nat) (hspn : s = (p : Int) - (n : Int)) (x : Dyad) :
    (Dyad.mulPow2 s x).num * pow2 (x.exp + n) =
      x.num * pow2 p * pow2 (Dyad.mulPow2 s x).exp := by
  by_cases hs : 0 ≤ s
  · have h := Dyad.mulPow2_nonneg_spec hs x
    have hpn : p = s.toNat + n := by omega
    rw [pow2_add x.exp n, ← Int.mul_assoc, h, hpn, pow2_add s.toNat n]; ac_rfl
  · have hlt : s < 0 := by omega
    have h := Dyad.mulPow2_neg_spec hlt x
    have hnp : n = p + (-s).toNat := by omega
    calc
      (Dyad.mulPow2 s x).num * pow2 (x.exp + n)
          = ((Dyad.mulPow2 s x).num * pow2 (x.exp + (-s).toNat)) * pow2 p := by
            rw [hnp, pow2_add x.exp (p + (-s).toNat), pow2_add p (-s).toNat, pow2_add x.exp (-s).toNat]
            ac_rfl
      _ = x.num * pow2 p * pow2 (Dyad.mulPow2 s x).exp := by rw [h]; ac_rfl

theorem Dyad.mulPow2_zero_exp (x : Dyad) : Dyad.mulPow2 0 x = x := by
  apply Dyad.ext_val
  have h := Dyad.mulPow2_nonneg_spec (by omega : (0 : Int) ≤ 0) x
  simpa using h

theorem Dyad.mulPow2_zero_val (s : Int) : Dyad.mulPow2 s Dyad.zero = Dyad.zero := by
  apply Dyad.ext_val
  by_cases hs : 0 ≤ s
  · have h := Dyad.mulPow2_nonneg_spec hs Dyad.zero
    simpa [Dyad.zero, Dyad.ofInt] using h
  · have h := Dyad.mulPow2_neg_spec (by omega : s < 0) Dyad.zero
    have h0 : (Dyad.mulPow2 s Dyad.zero).num * pow2 (0 + (-s).toNat) = 0 := by
      simpa [Dyad.zero, Dyad.ofInt] using h
    have hnum : (Dyad.mulPow2 s Dyad.zero).num = 0 :=
      int_mul_cancel_pos_right (pow2_pos (0 + (-s).toNat)) (by simpa using h0)
    change (Dyad.mulPow2 s Dyad.zero).num * pow2 0 = 0 * pow2 (Dyad.mulPow2 s Dyad.zero).exp
    rw [hnum]; simp

theorem Dyad.mulPow2_mulPow2 (s t : Int) (x : Dyad) :
    Dyad.mulPow2 s (Dyad.mulPow2 t x) = Dyad.mulPow2 (s + t) x := by
  obtain ⟨ps, ns, hs⟩ : ∃ p n : Nat, s = (p : Int) - (n : Int) :=
    if h : 0 ≤ s then ⟨s.toNat, 0, by omega⟩ else ⟨0, (-s).toNat, by omega⟩
  obtain ⟨pt, nt, ht⟩ : ∃ p n : Nat, t = (p : Int) - (n : Int) :=
    if h : 0 ≤ t then ⟨t.toNat, 0, by omega⟩ else ⟨0, (-t).toNat, by omega⟩
  have hst : s + t = ((ps + pt : Nat) : Int) - ((ns + nt : Nat) : Int) := by omega
  let y := Dyad.mulPow2 t x
  let z1 := Dyad.mulPow2 s y
  let z2 := Dyad.mulPow2 (s + t) x
  have hy := Dyad.mulPow2_spec_diff t pt nt ht x
  have hz1 := Dyad.mulPow2_spec_diff s ps ns hs y
  have hz2 := Dyad.mulPow2_spec_diff (s + t) (ps + pt) (ns + nt) hst x
  apply Dyad.ext_val
  apply int_mul_cancel_pos_right (pow2_pos (x.exp + (ns + nt)))
  apply int_mul_cancel_pos_right (pow2_pos y.exp)
  have hL : z1.num * pow2 (x.exp + (ns + nt)) * pow2 y.exp =
      x.num * pow2 (ps + pt) * pow2 z1.exp * pow2 y.exp := by
    calc
      z1.num * pow2 (x.exp + (ns + nt)) * pow2 y.exp
          = (z1.num * pow2 (y.exp + ns)) * pow2 (x.exp + nt) := by
            rw [pow2_add x.exp (ns + nt), pow2_add ns nt, pow2_add y.exp ns, pow2_add x.exp nt]; ac_rfl
      _ = (y.num * pow2 ps * pow2 z1.exp) * pow2 (x.exp + nt) := by rw [hz1]
      _ = (y.num * pow2 (x.exp + nt)) * pow2 ps * pow2 z1.exp := by
            rw [Int.mul_right_comm (y.num * pow2 ps), Int.mul_right_comm y.num]
      _ = (x.num * pow2 pt * pow2 y.exp) * pow2 ps * pow2 z1.exp := by rw [hy]
      _ = x.num * pow2 (ps + pt) * pow2 z1.exp * pow2 y.exp := by
            rw [pow2_add ps pt, Int.mul_right_comm (x.num * pow2 pt),
                Int.mul_assoc x.num, Int.mul_comm (pow2 pt) (pow2 ps),
                Int.mul_right_comm (x.num * (pow2 ps * pow2 pt))]
  calc
    z1.num * pow2 z2.exp * pow2 (x.exp + (ns + nt)) * pow2 y.exp
        = (z1.num * pow2 (x.exp + (ns + nt)) * pow2 y.exp) * pow2 z2.exp := by
          rw [Int.mul_right_comm z1.num, Int.mul_right_comm _ (pow2 z2.exp)]
    _ = (x.num * pow2 (ps + pt) * pow2 z1.exp * pow2 y.exp) * pow2 z2.exp := by rw [hL]
    _ = (x.num * pow2 (ps + pt) * pow2 z2.exp) * pow2 z1.exp * pow2 y.exp := by
          rw [Int.mul_right_comm _ (pow2 y.exp), Int.mul_right_comm _ (pow2 z1.exp)]
    _ = (z2.num * pow2 (x.exp + (ns + nt))) * pow2 z1.exp * pow2 y.exp := by rw [← hz2]
    _ = z2.num * pow2 z1.exp * pow2 (x.exp + (ns + nt)) * pow2 y.exp := by
          rw [Int.mul_right_comm z2.num]

theorem Dyad.mulPow2_add (s : Int) (x y : Dyad) :
    Dyad.mulPow2 s (x + y) = Dyad.mulPow2 s x + Dyad.mulPow2 s y := by
  obtain ⟨p, n, hs⟩ : ∃ p n : Nat, s = (p : Int) - (n : Int) :=
    if h : 0 ≤ s then ⟨s.toNat, 0, by omega⟩ else ⟨0, (-s).toNat, by omega⟩
  let sx := Dyad.mulPow2 s x
  let sy := Dyad.mulPow2 s y
  let sxy := Dyad.mulPow2 s (x + y)
  have hx := Dyad.mulPow2_spec_diff s p n hs x
  have hy := Dyad.mulPow2_spec_diff s p n hs y
  have hxy := Dyad.mulPow2_spec_diff s p n hs (x + y)
  have hab := Dyad.add_spec x y
  have hsab := Dyad.add_spec sx sy
  apply Dyad.ext_val
  apply int_mul_cancel_pos_right (pow2_pos (x.exp + y.exp + n))
  apply int_mul_cancel_pos_right (pow2_pos (x + y).exp)
  apply int_mul_cancel_pos_right (pow2_pos (sx.exp + sy.exp))
  have hL : sxy.num * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp =
      (x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 sxy.exp * pow2 (x + y).exp := by
    calc
      sxy.num * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp
          = (sxy.num * pow2 ((x + y).exp + n)) * pow2 (x.exp + y.exp) := by
            rw [pow2_add (x.exp + y.exp) n, pow2_add (x + y).exp n]; ac_rfl
      _ = ((x + y).num * pow2 p * pow2 sxy.exp) * pow2 (x.exp + y.exp) := by rw [hxy]
      _ = ((x + y).num * pow2 (x.exp + y.exp)) * pow2 p * pow2 sxy.exp := by
            rw [Int.mul_right_comm ((x + y).num * pow2 p), Int.mul_right_comm (x + y).num]
      _ = ((x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 (x + y).exp) * pow2 p * pow2 sxy.exp := by
            rw [hab]
      _ = (x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 sxy.exp * pow2 (x + y).exp := by
            rw [Int.mul_right_comm (x.num * pow2 y.exp + y.num * pow2 x.exp),
                Int.mul_right_comm _ (pow2 (x + y).exp)]
  have hR : (sx + sy).num * pow2 (x.exp + y.exp + n) * pow2 (sx.exp + sy.exp) =
      (x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 (sx + sy).exp *
        pow2 (sx.exp + sy.exp) := by
    calc
      (sx + sy).num * pow2 (x.exp + y.exp + n) * pow2 (sx.exp + sy.exp)
          = ((sx + sy).num * pow2 (sx.exp + sy.exp)) * pow2 (x.exp + y.exp + n) :=
            Int.mul_right_comm _ _ _
      _ = (sx.num * pow2 sy.exp + sy.num * pow2 sx.exp) * pow2 (sx + sy).exp *
            pow2 (x.exp + y.exp + n) := by rw [hsab]
      _ = (sx.num * pow2 (x.exp + y.exp + n) * pow2 sy.exp +
           sy.num * pow2 (x.exp + y.exp + n) * pow2 sx.exp) * pow2 (sx + sy).exp := by
            rw [Int.mul_right_comm, Int.add_mul, Int.mul_right_comm sx.num,
                Int.mul_right_comm sy.num]
      _ = ((sx.num * pow2 (x.exp + n)) * pow2 y.exp * pow2 sy.exp +
           (sy.num * pow2 (y.exp + n)) * pow2 x.exp * pow2 sx.exp) * pow2 (sx + sy).exp := by
            have e1 : sx.num * pow2 (x.exp + y.exp + n) * pow2 sy.exp =
                (sx.num * pow2 (x.exp + n)) * pow2 y.exp * pow2 sy.exp := by
              rw [pow2_add (x.exp + y.exp) n, pow2_add x.exp y.exp, pow2_add x.exp n]; ac_rfl
            have e2 : sy.num * pow2 (x.exp + y.exp + n) * pow2 sx.exp =
                (sy.num * pow2 (y.exp + n)) * pow2 x.exp * pow2 sx.exp := by
              rw [pow2_add (x.exp + y.exp) n, pow2_add x.exp y.exp, pow2_add y.exp n]; ac_rfl
            rw [e1, e2]
      _ = (x.num * pow2 p * pow2 sx.exp * pow2 y.exp * pow2 sy.exp +
           y.num * pow2 p * pow2 sy.exp * pow2 x.exp * pow2 sx.exp) * pow2 (sx + sy).exp := by
            rw [hx, hy]
      _ = (x.num * pow2 y.exp * pow2 p * pow2 (sx.exp + sy.exp) +
           y.num * pow2 x.exp * pow2 p * pow2 (sx.exp + sy.exp)) * pow2 (sx + sy).exp := by
            rw [pow2_add sx.exp sy.exp]
            have t1 : x.num * pow2 p * pow2 sx.exp * pow2 y.exp * pow2 sy.exp =
                x.num * pow2 y.exp * pow2 p * (pow2 sx.exp * pow2 sy.exp) := by
              rw [Int.mul_right_comm (x.num * pow2 p), Int.mul_right_comm x.num,
                  Int.mul_assoc (x.num * pow2 y.exp * pow2 p)]
            have t2 : y.num * pow2 p * pow2 sy.exp * pow2 x.exp * pow2 sx.exp =
                y.num * pow2 x.exp * pow2 p * (pow2 sx.exp * pow2 sy.exp) := by
              rw [Int.mul_right_comm (y.num * pow2 p), Int.mul_right_comm y.num,
                  Int.mul_assoc (y.num * pow2 x.exp * pow2 p), Int.mul_comm (pow2 sy.exp)]
            rw [t1, t2]
      _ = (x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 (sx + sy).exp *
            pow2 (sx.exp + sy.exp) := by
            rw [← Int.add_mul, ← Int.add_mul, Int.mul_right_comm _ (pow2 (sx.exp + sy.exp))]
  calc
    sxy.num * pow2 (sx + sy).exp * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp * pow2 (sx.exp + sy.exp)
        = (sxy.num * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp) * pow2 (sx + sy).exp *
            pow2 (sx.exp + sy.exp) := by
          rw [Int.mul_right_comm sxy.num (pow2 (sx + sy).exp),
              Int.mul_right_comm _ (pow2 (sx + sy).exp)]
    _ = ((x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 sxy.exp * pow2 (x + y).exp) *
          pow2 (sx + sy).exp * pow2 (sx.exp + sy.exp) := by rw [hL]
    _ = ((x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 (sx + sy).exp *
          pow2 (sx.exp + sy.exp)) * pow2 sxy.exp * pow2 (x + y).exp := by
          rw [Int.mul_right_comm _ (pow2 (x + y).exp),
              Int.mul_right_comm _ (pow2 (x + y).exp),
              Int.mul_right_comm _ (pow2 sxy.exp),
              Int.mul_right_comm _ (pow2 sxy.exp)]
    _ = ((sx + sy).num * pow2 (x.exp + y.exp + n) * pow2 (sx.exp + sy.exp)) *
          pow2 sxy.exp * pow2 (x + y).exp := by rw [← hR]
    _ = (sx + sy).num * pow2 sxy.exp * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp *
          pow2 (sx.exp + sy.exp) := by
          rw [Int.mul_right_comm _ (pow2 (sx.exp + sy.exp)),
              Int.mul_right_comm (sx + sy).num (pow2 (x.exp + y.exp + n)),
              Int.mul_right_comm _ (pow2 (sx.exp + sy.exp))]

theorem Dyad.mulPow2_neg (s : Int) (x : Dyad) :
    Dyad.mulPow2 s (-x) = -(Dyad.mulPow2 s x) := by
  have h : Dyad.mulPow2 s x + Dyad.mulPow2 s (-x) = Dyad.zero := by
    rw [← Dyad.mulPow2_add, Dyad.add_neg_self, Dyad.mulPow2_zero_val]
  calc
    Dyad.mulPow2 s (-x) = -(Dyad.mulPow2 s x) + (Dyad.mulPow2 s x + Dyad.mulPow2 s (-x)) := by
      rw [← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add]
    _ = -(Dyad.mulPow2 s x) := by rw [h, Dyad.add_zero]

theorem Dyad.mulPow2_sub (s : Int) (x y : Dyad) :
    Dyad.mulPow2 s (x - y) = Dyad.mulPow2 s x - Dyad.mulPow2 s y := by
  rw [Dyad.sub_eq_add_neg, Dyad.mulPow2_add, Dyad.mulPow2_neg, ← Dyad.sub_eq_add_neg]

theorem Dyad.mulPow2_pos_of_pos (s : Int) {x : Dyad} (hx : Dyad.zero < x) :
    Dyad.zero < Dyad.mulPow2 s x := by
  rw [Dyad.zero_lt_iff] at hx ⊢
  obtain ⟨p, n, hs⟩ : ∃ p n : Nat, s = (p : Int) - (n : Int) :=
    if h : 0 ≤ s then ⟨s.toNat, 0, by omega⟩ else ⟨0, (-s).toNat, by omega⟩
  have hspec := Dyad.mulPow2_spec_diff s p n hs x
  apply int_lt_of_mul_pos_right (pow2_pos (x.exp + n))
  rw [Int.zero_mul, hspec]
  exact Int.mul_pos (Int.mul_pos hx (pow2_pos p)) (pow2_pos (Dyad.mulPow2 s x).exp)

theorem Dyad.mulPow2_nonneg_of_nonneg (s : Int) {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.zero ≤ Dyad.mulPow2 s x := by
  rcases Dyad.le_iff_lt_or_eq.mp hx with hlt | heq
  · exact Dyad.le_of_lt (Dyad.mulPow2_pos_of_pos s hlt)
  · rw [← heq, Dyad.mulPow2_zero_val]; exact Dyad.le_refl _

theorem Dyad.mulPow2_strictMono (s : Int) {a b : Dyad} (h : a < b) :
    Dyad.mulPow2 s a < Dyad.mulPow2 s b := by
  rw [← Dyad.sub_pos_iff] at h ⊢
  rw [← Dyad.mulPow2_sub]
  exact Dyad.mulPow2_pos_of_pos s h

theorem Dyad.mulPow2_mono (s : Int) {a b : Dyad} (h : a ≤ b) :
    Dyad.mulPow2 s a ≤ Dyad.mulPow2 s b := by
  rcases Dyad.le_iff_lt_or_eq.mp h with hlt | heq
  · exact Dyad.le_of_lt (Dyad.mulPow2_strictMono s hlt)
  · subst heq; exact Dyad.le_refl _

theorem Dyad.mulPow2_exp_strictMono {x : Dyad} (hx : Dyad.zero < x) {s t : Int} (hst : s < t) :
    Dyad.mulPow2 s x < Dyad.mulPow2 t x := by
  rw [Dyad.zero_lt_iff] at hx
  obtain ⟨d, hd⟩ : ∃ d : Nat, t = s + ((d + 1 : Nat) : Int) :=
    ⟨(t - s - 1).toNat, by omega⟩
  rw [hd, Int.add_comm s, ← Dyad.mulPow2_mulPow2]
  let y := Dyad.mulPow2 s x
  have hy : 0 < y.num := (Dyad.zero_lt_iff y).mp (Dyad.mulPow2_pos_of_pos s ((Dyad.zero_lt_iff x).mpr hx))
  have hspec := Dyad.mulPow2_nonneg_spec (by omega : (0 : Int) ≤ ((d + 1 : Nat) : Int)) y
  change y.num * pow2 (Dyad.mulPow2 ((d + 1 : Nat) : Int) y).exp <
    (Dyad.mulPow2 ((d + 1 : Nat) : Int) y).num * pow2 y.exp
  rw [hspec]
  have hpow : 1 < pow2 (((d + 1 : Nat) : Int).toNat) := by
    have ht : (((d + 1 : Nat) : Int).toNat) = d + 1 := by omega
    rw [ht, pow2_succ]; have hp := pow2_pos d; omega
  have h1 : y.num * 1 < y.num * pow2 (((d + 1 : Nat) : Int).toNat) :=
    Int.mul_lt_mul_of_pos_left hpow hy
  rw [Int.mul_one] at h1
  exact Int.mul_lt_mul_of_pos_right h1 (pow2_pos _)

theorem Dyad.mulPow2_exp_inj {x : Dyad} (hx : Dyad.zero < x) {s t : Int}
    (h : Dyad.mulPow2 s x = Dyad.mulPow2 t x) : s = t := by
  by_cases hlt : s < t
  · exact False.elim (Dyad.ne_of_lt (Dyad.mulPow2_exp_strictMono hx hlt) h)
  · by_cases hgt : t < s
    · exact False.elim (Dyad.ne_of_lt (Dyad.mulPow2_exp_strictMono hx hgt) h.symm)
    · omega

theorem Dyad.mulPow2_one_eq_add_self (x : Dyad) : Dyad.mulPow2 1 x = x + x := by
  apply Dyad.ext_val
  have hadd := Dyad.add_spec x x
  have hm := Dyad.mulPow2_nonneg_spec (by omega : (0 : Int) ≤ 1) x
  apply int_mul_cancel_pos_right (pow2_pos (x.exp + x.exp))
  calc
    (Dyad.mulPow2 1 x).num * pow2 (x + x).exp * pow2 (x.exp + x.exp)
        = ((Dyad.mulPow2 1 x).num * pow2 x.exp) * pow2 x.exp * pow2 (x + x).exp := by
          rw [pow2_add]; ac_rfl
    _ = (x.num * pow2 (1 : Int).toNat * pow2 (Dyad.mulPow2 1 x).exp) * pow2 x.exp *
          pow2 (x + x).exp := by rw [hm]
    _ = (x.num * pow2 x.exp + x.num * pow2 x.exp) * pow2 (x + x).exp *
          pow2 (Dyad.mulPow2 1 x).exp := by
          have hp1 : pow2 (1 : Int).toNat = 2 := by decide
          rw [hp1]
          have h2x : x.num * 2 = x.num + x.num := by omega
          have h1 : x.num * 2 * pow2 x.exp = x.num * pow2 x.exp + x.num * pow2 x.exp := by
            rw [h2x, Int.add_mul]
          calc
            x.num * 2 * pow2 (Dyad.mulPow2 1 x).exp * pow2 x.exp * pow2 (x + x).exp
                = (x.num * 2 * pow2 x.exp) * pow2 (x + x).exp * pow2 (Dyad.mulPow2 1 x).exp := by ac_rfl
            _ = _ := by rw [h1]
    _ = ((x + x).num * pow2 (x.exp + x.exp)) * pow2 (Dyad.mulPow2 1 x).exp := by rw [← hadd]
    _ = (x + x).num * pow2 (Dyad.mulPow2 1 x).exp * pow2 (x.exp + x.exp) := Int.mul_right_comm _ _ _

theorem Dyad.mulPow2_one_ofNat (n : Nat) :
    Dyad.mulPow2 1 (Dyad.ofNat n) = Dyad.ofNat (2 * n) := by
  rw [Dyad.mulPow2_one_eq_add_self, Dyad.ofNat_add_ofNat]
  congr 1; omega

theorem Dyad.mulPow2_sub_half (s : Int) :
    Dyad.mulPow2 s Dyad.one - Dyad.mulPow2 (s - 1) Dyad.one = Dyad.mulPow2 (s - 1) Dyad.one := by
  have hs : s = 1 + (s - 1) := by omega
  conv => lhs; lhs; rw [hs, ← Dyad.mulPow2_mulPow2, Dyad.mulPow2_one_eq_add_self]
  exact Dyad.sub_add_cancel _ _

theorem Dyad.mulPow2_one_le_iff (s : Int) (x : Dyad) :
    Dyad.mulPow2 s Dyad.one ≤ x ↔ Dyad.one ≤ Dyad.mulPow2 (-s) x := by
  constructor
  · intro h
    have h1 := Dyad.mulPow2_mono (-s) h
    rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : -s + s = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1; exact h1
  · intro h
    have h1 := Dyad.mulPow2_mono s h
    rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : s + -s = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1; exact h1

theorem Dyad.lt_mulPow2_one_iff (s : Int) (x : Dyad) :
    x < Dyad.mulPow2 s Dyad.one ↔ Dyad.mulPow2 (-s) x < Dyad.one := by
  constructor
  · intro h
    have h1 := Dyad.mulPow2_strictMono (-s) h
    rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : -s + s = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1; exact h1
  · intro h
    have h1 := Dyad.mulPow2_strictMono s h
    rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : s + -s = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1; exact h1

/-! ### Exact Floor `floorNat` & Base-2 Exponent Bracket `dyadFloorLog2` -/

/-- Exact natural-number floor `⌊x⌋` for non-negative `x : Dyad`. -/
def Dyad.floorNat (x : Dyad) : Nat :=
  x.num.toNat / (2 ^ x.exp)

theorem Dyad.ofNat_floorNat_le {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.ofNat x.floorNat ≤ x := by
  have hxnum : 0 ≤ x.num := (Dyad.zero_le_iff x).mp hx
  change ((x.num.toNat / (2 ^ x.exp) : Nat) : Int) * pow2 x.exp ≤ x.num * pow2 0
  rw [pow2_zero, Int.mul_one]
  unfold pow2
  have hdiv : (x.num.toNat / (2 ^ x.exp)) * (2 ^ x.exp) ≤ x.num.toNat :=
    Nat.div_mul_le_self x.num.toNat (2 ^ x.exp)
  have hcast : ((x.num.toNat : Nat) : Int) = x.num := Int.toNat_of_nonneg hxnum
  omega

theorem Dyad.lt_ofNat_floorNat_succ {x : Dyad} (hx : Dyad.zero ≤ x) :
    x < Dyad.ofNat (x.floorNat + 1) := by
  have hxnum : 0 ≤ x.num := (Dyad.zero_le_iff x).mp hx
  change x.num * pow2 0 < (((x.num.toNat / (2 ^ x.exp) + 1 : Nat) : Int)) * pow2 x.exp
  rw [pow2_zero, Int.mul_one]
  unfold pow2
  have hpos : 0 < 2 ^ x.exp := Nat.pow_pos (by decide : 0 < 2)
  have hmod : x.num.toNat % (2 ^ x.exp) < 2 ^ x.exp := Nat.mod_lt _ hpos
  have heq : (2 ^ x.exp) * (x.num.toNat / (2 ^ x.exp)) + x.num.toNat % (2 ^ x.exp) = x.num.toNat :=
    Nat.div_add_mod x.num.toNat (2 ^ x.exp)
  have hmul : (x.num.toNat / (2 ^ x.exp) + 1) * (2 ^ x.exp) =
      (2 ^ x.exp) * (x.num.toNat / (2 ^ x.exp)) + (2 ^ x.exp) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have hlt : x.num.toNat < (x.num.toNat / (2 ^ x.exp) + 1) * (2 ^ x.exp) := by omega
  have hcast : ((x.num.toNat : Nat) : Int) = x.num := Int.toNat_of_nonneg hxnum
  have hmul_int : (((x.num.toNat / (2 ^ x.exp) + 1 : Nat) : Int)) * ((2 ^ x.exp : Nat) : Int) =
      (((x.num.toNat / (2 ^ x.exp) + 1) * (2 ^ x.exp) : Nat) : Int) := by
    simp [Int.natCast_mul]
  rw [hmul_int]; omega

theorem Dyad.floorNat_unique {x : Dyad} {n : Nat}
    (h1 : Dyad.ofNat n ≤ x) (h2 : x < Dyad.ofNat (n + 1)) : x.floorNat = n := by
  have hx : Dyad.zero ≤ x := Dyad.le_trans ((Dyad.ofNat_le_iff 0 n).mpr (Nat.zero_le n)) h1
  have hf1 := Dyad.ofNat_floorNat_le hx
  have hf2 := Dyad.lt_ofNat_floorNat_succ hx
  have ha : n < x.floorNat + 1 := (Dyad.ofNat_lt_iff n (x.floorNat + 1)).mp (Dyad.lt_of_le_of_lt h1 hf2)
  have hb : x.floorNat < n + 1 := (Dyad.ofNat_lt_iff x.floorNat (n + 1)).mp (Dyad.lt_of_le_of_lt hf1 h2)
  omega

theorem Dyad.floorNat_ofNat (n : Nat) : (Dyad.ofNat n).floorNat = n :=
  Dyad.floorNat_unique (Dyad.le_refl _) ((Dyad.ofNat_lt_iff n (n + 1)).mpr (by omega))

theorem Dyad.floorNat_add_ofInt {x : Dyad} (hx : Dyad.zero ≤ x) (b : Int)
    (hnb : 0 ≤ (x.floorNat : Int) + b) :
    ((x + Dyad.ofInt b).floorNat : Int) = (x.floorNat : Int) + b := by
  let m : Nat := ((x.floorNat : Int) + b).toNat
  have hm : (m : Int) = (x.floorNat : Int) + b := Int.toNat_of_nonneg hnb
  have h1 : Dyad.ofNat m ≤ x + Dyad.ofInt b := by
    have heq : Dyad.ofNat m = Dyad.ofNat x.floorNat + Dyad.ofInt b := by
      change Dyad.ofInt (m : Int) = Dyad.ofInt (x.floorNat : Int) + Dyad.ofInt b
      rw [Dyad.ofInt_add, hm]
    rw [heq]
    exact Dyad.add_le_add_right (Dyad.ofInt b) (Dyad.ofNat_floorNat_le hx)
  have h2 : x + Dyad.ofInt b < Dyad.ofNat (m + 1) := by
    have heq : Dyad.ofNat (m + 1) = Dyad.ofNat (x.floorNat + 1) + Dyad.ofInt b := by
      change Dyad.ofInt ((m + 1 : Nat) : Int) = Dyad.ofInt ((x.floorNat + 1 : Nat) : Int) + Dyad.ofInt b
      rw [Dyad.ofInt_add]; congr 1; omega
    rw [heq]
    exact Dyad.add_lt_add_right (Dyad.ofInt b) (Dyad.lt_ofNat_floorNat_succ hx)
  have hfl := Dyad.floorNat_unique h1 h2
  omega

/-- Constructive fuel-based `⌊log₂ m⌋` for positive `m : Nat`. -/
def natFloorLog2Aux (m : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if m < 2 then 0 else 1 + natFloorLog2Aux (m / 2) fuel

def natFloorLog2 (m : Nat) : Nat := natFloorLog2Aux m m

theorem natFloorLog2Aux_spec (fuel m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ fuel) :
    2 ^ (natFloorLog2Aux m fuel) ≤ m ∧ m < 2 ^ (natFloorLog2Aux m fuel + 1) := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    unfold natFloorLog2Aux
    by_cases hlt : m < 2
    · rw [if_pos hlt]; simp; omega
    · rw [if_neg hlt]
      have hm2_pos : 1 ≤ m / 2 := by omega
      have hm2_le : m / 2 ≤ fuel := by omega
      have hih := ih (m / 2) hm2_pos hm2_le
      have hp1 : 2 ^ (1 + natFloorLog2Aux (m / 2) fuel) = 2 * 2 ^ (natFloorLog2Aux (m / 2) fuel) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have hp2 : 2 ^ (1 + natFloorLog2Aux (m / 2) fuel + 1) =
          2 * 2 ^ (natFloorLog2Aux (m / 2) fuel + 1) := by
        have heq : 1 + natFloorLog2Aux (m / 2) fuel + 1 = (natFloorLog2Aux (m / 2) fuel + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rw [hp1, hp2]; omega

theorem natFloorLog2_spec {m : Nat} (hm : 1 ≤ m) :
    2 ^ (natFloorLog2 m) ≤ m ∧ m < 2 ^ (natFloorLog2 m + 1) :=
  natFloorLog2Aux_spec m m hm (Nat.le_refl m)

/-- Exact integer exponent `s = ⌊log₂ y⌋` with `2^s ≤ y < 2^{s+1}` for any `y > 0`. -/
def Dyad.floorLog2 (y : Dyad) : Int :=
  (natFloorLog2 y.num.toNat : Int) - (y.exp : Int)

theorem Dyad.floorLog2_spec {y : Dyad} (hy : Dyad.zero < y) :
    Dyad.mulPow2 y.floorLog2 Dyad.one ≤ y ∧ y < Dyad.mulPow2 (y.floorLog2 + 1) Dyad.one := by
  have hynum : 0 < y.num := (Dyad.zero_lt_iff y).mp hy
  have h1 : 1 ≤ y.num.toNat := by omega
  have hcast : ((y.num.toNat : Nat) : Int) = y.num := Int.toNat_of_nonneg (by omega)
  have hlg := natFloorLog2_spec h1
  let k := natFloorLog2 y.num.toNat
  have hs1 : y.floorLog2 = (k : Int) - (y.exp : Int) := rfl
  have hs2 : y.floorLog2 + 1 = ((k + 1 : Nat) : Int) - (y.exp : Int) := by unfold Dyad.floorLog2; omega
  have hsp1 := Dyad.mulPow2_spec_diff y.floorLog2 k y.exp hs1 Dyad.one
  have hsp2 := Dyad.mulPow2_spec_diff (y.floorLog2 + 1) (k + 1) y.exp hs2 Dyad.one
  have hone_num : Dyad.one.num = 1 := rfl
  have hone_exp : Dyad.one.exp = 0 := rfl
  rw [hone_num, hone_exp, Nat.zero_add, Int.one_mul] at hsp1 hsp2
  constructor
  · change (Dyad.mulPow2 y.floorLog2 Dyad.one).num * pow2 y.exp ≤
      y.num * pow2 (Dyad.mulPow2 y.floorLog2 Dyad.one).exp
    rw [hsp1]
    have hle : pow2 k ≤ y.num := by unfold pow2; have := hlg.1; dsimp only [k]; omega
    exact Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (pow2_pos _))
  · change y.num * pow2 (Dyad.mulPow2 (y.floorLog2 + 1) Dyad.one).exp <
      (Dyad.mulPow2 (y.floorLog2 + 1) Dyad.one).num * pow2 y.exp
    rw [hsp2]
    have hlt : y.num < pow2 (k + 1) := by unfold pow2; have := hlg.2; dsimp only [k]; omega
    exact Int.mul_lt_mul_of_pos_right hlt (pow2_pos _)

/-! ### Brown–Geoghegan Dyadic Staircase `φ : [0, ∞) ≃ [0, 1)` -/

/-- Exact dyadic staircase homeomorphism `φ : [0, ∞) → [0, 1)`:
    for `x ∈ [n, n + 1]`, `φ(x) = (1 - 2^{-n}) + 2^{-(n+1)} (x - n)`. -/
def staircase (x : Dyad) : Dyad :=
  let n := x.floorNat
  (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one) +
    Dyad.mulPow2 (-((n + 1 : Nat) : Int)) (x - Dyad.ofNat n)

theorem staircase_on_unit {n : Nat} {x : Dyad}
    (hlo : Dyad.ofNat n ≤ x) (hhi : x ≤ Dyad.ofNat (n + 1)) :
    staircase x =
      (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one) +
        Dyad.mulPow2 (-((n + 1 : Nat) : Int)) (x - Dyad.ofNat n) := by
  rcases Dyad.le_iff_lt_or_eq.mp hhi with hlt | heq
  · have hfl := Dyad.floorNat_unique hlo hlt
    unfold staircase; rw [hfl]
  · subst heq
    unfold staircase; dsimp only
    rw [Dyad.floorNat_ofNat (n + 1), Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]
    have hd : Dyad.ofNat (n + 1) - Dyad.ofNat n = Dyad.one := by
      rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofInt, Dyad.one]; omega
    rw [hd]
    have hsub := Dyad.mulPow2_sub_half (-(n : Int))
    have hexp : -(n : Int) - 1 = -((n + 1 : Nat) : Int) := by omega
    rw [hexp] at hsub
    -- `1 - 2^{-(n+1)} = (1 - 2^{-n}) + 2^{-(n+1)}`
    have hadd : Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one +
        Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one =
        Dyad.mulPow2 (-(n : Int)) Dyad.one := by
      calc
        Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one +
            Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one
            = Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one +
                (Dyad.mulPow2 (-(n : Int)) Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) :=
              congrArg (Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one + ·) hsub.symm
        _ = Dyad.mulPow2 (-(n : Int)) Dyad.one := Dyad.add_sub_cancel _ _
    have h1 : (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one) +
        Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one =
        Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one := by
      rw [← hadd, Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc, Dyad.add_assoc,
          Dyad.neg_add_self, Dyad.add_zero, ← Dyad.sub_eq_add_neg]
    exact h1.symm

theorem staircase_ofNat (n : Nat) :
    staircase (Dyad.ofNat n) = Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one := by
  rw [staircase_on_unit (Dyad.le_refl _) ((Dyad.ofNat_le_iff n (n + 1)).mpr (by omega)),
      Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem staircase_zero : staircase Dyad.zero = Dyad.zero := by
  change staircase (Dyad.ofNat 0) = Dyad.zero
  rw [staircase_ofNat 0]
  simp [Dyad.mulPow2_zero_exp, Dyad.sub_self]

theorem staircase_one_sub (x : Dyad) :
    Dyad.one - staircase x =
      Dyad.mulPow2 (-(x.floorNat : Int)) Dyad.one -
        Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) (x - Dyad.ofNat x.floorNat) := by
  have haux : ∀ A B : Dyad, Dyad.one - ((Dyad.one - A) + B) = A - B := by
    intro A B
    rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.neg_sub, Dyad.sub_eq_add_neg,
        ← Dyad.add_assoc, Dyad.add_comm Dyad.one (A + -Dyad.one),
        Dyad.add_assoc A (-Dyad.one) Dyad.one, Dyad.neg_add_self, Dyad.add_zero,
        ← Dyad.sub_eq_add_neg]
  unfold staircase; dsimp only
  exact haux _ _

theorem staircase_bounds {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.one - Dyad.mulPow2 (-(x.floorNat : Int)) Dyad.one ≤ staircase x ∧
    staircase x < Dyad.one - Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) Dyad.one := by
  have hlo := Dyad.ofNat_floorNat_le hx
  have hhi := Dyad.lt_ofNat_floorNat_succ hx
  have h0_le : Dyad.zero ≤ x - Dyad.ofNat x.floorNat := (Dyad.sub_nonneg_iff _ _).mpr hlo
  have h_lt1 : x - Dyad.ofNat x.floorNat < Dyad.one := by
    have h1 := Dyad.add_lt_add_right (-Dyad.ofNat x.floorNat) hhi
    have h2 : Dyad.ofNat (x.floorNat + 1) - Dyad.ofNat x.floorNat = Dyad.one := by
      rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofInt, Dyad.one]; omega
    rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, h2] at h1; exact h1
  constructor
  · unfold staircase
    have hnn := Dyad.mulPow2_nonneg_of_nonneg (-((x.floorNat + 1 : Nat) : Int)) h0_le
    have h1 := Dyad.add_le_add_left (Dyad.one - Dyad.mulPow2 (-(x.floorNat : Int)) Dyad.one) hnn
    rw [Dyad.add_zero] at h1; exact h1
  · unfold staircase
    have hlt := Dyad.mulPow2_strictMono (-((x.floorNat + 1 : Nat) : Int)) h_lt1
    have h1 := Dyad.add_lt_add_left (Dyad.one - Dyad.mulPow2 (-(x.floorNat : Int)) Dyad.one) hlt
    have hright : (Dyad.one - Dyad.mulPow2 (-(x.floorNat : Int)) Dyad.one) +
        Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) Dyad.one =
        Dyad.one - Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) Dyad.one := by
      have hst := staircase_on_unit (n := x.floorNat) (x := Dyad.ofNat (x.floorNat + 1))
        ((Dyad.ofNat_le_iff _ _).mpr (by omega)) (Dyad.le_refl _)
      rw [staircase_ofNat (x.floorNat + 1)] at hst
      have hd : Dyad.ofNat (x.floorNat + 1) - Dyad.ofNat x.floorNat = Dyad.one := by
        rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofInt, Dyad.one]; omega
      rw [hd] at hst; exact hst.symm
    rw [hright] at h1; exact h1

theorem staircase_nonneg_lt_one {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.zero ≤ staircase x ∧ staircase x < Dyad.one := by
  have hb := staircase_bounds hx
  have h0le : Dyad.zero ≤ Dyad.one - Dyad.mulPow2 (-(x.floorNat : Int)) Dyad.one := by
    rw [Dyad.sub_nonneg_iff]
    by_cases hn : x.floorNat = 0
    · rw [hn]; simp [Dyad.mulPow2_zero_exp, Dyad.le_refl]
    · have hlt : -(x.floorNat : Int) < 0 := by omega
      have h1 := Dyad.mulPow2_exp_strictMono (by decide : Dyad.zero < Dyad.one) hlt
      rw [Dyad.mulPow2_zero_exp] at h1; exact Dyad.le_of_lt h1
  have hlt1 : Dyad.one - Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) Dyad.one < Dyad.one := by
    have hpos : Dyad.zero < Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) Dyad.one :=
      Dyad.mulPow2_pos_of_pos _ (by decide)
    have h1 := Dyad.add_lt_add_left (Dyad.one - Dyad.mulPow2 (-((x.floorNat + 1 : Nat) : Int)) Dyad.one) hpos
    rw [Dyad.add_zero, Dyad.add_comm, Dyad.add_sub_cancel] at h1; exact h1
  exact ⟨Dyad.le_trans h0le hb.1, Dyad.lt_trans hb.2 hlt1⟩

theorem staircase_strictMono {a b : Dyad} (ha : Dyad.zero ≤ a) (hab : a < b) :
    staircase a < staircase b := by
  have hb : Dyad.zero ≤ b := Dyad.le_of_lt (Dyad.lt_of_le_of_lt ha hab)
  have hna : Dyad.ofNat a.floorNat ≤ a := Dyad.ofNat_floorNat_le ha
  have hnb : b < Dyad.ofNat (b.floorNat + 1) := Dyad.lt_ofNat_floorNat_succ hb
  have hle_fl : a.floorNat ≤ b.floorNat := by
    have hlt := Dyad.lt_of_le_of_lt hna (Dyad.lt_trans hab hnb)
    have hnat := (Dyad.ofNat_lt_iff a.floorNat (b.floorNat + 1)).mp hlt
    omega
  by_cases heq : a.floorNat = b.floorNat
  · unfold staircase; rw [heq]
    apply Dyad.add_lt_add_left
    apply Dyad.mulPow2_strictMono
    exact Dyad.add_lt_add_right (-Dyad.ofNat b.floorNat) hab
  · have hlt_fl : a.floorNat + 1 ≤ b.floorNat := by omega
    have hba := (staircase_bounds ha).2
    have hbb := (staircase_bounds hb).1
    have hmid : Dyad.one - Dyad.mulPow2 (-((a.floorNat + 1 : Nat) : Int)) Dyad.one ≤
        Dyad.one - Dyad.mulPow2 (-(b.floorNat : Int)) Dyad.one := by
      have hpow : Dyad.mulPow2 (-(b.floorNat : Int)) Dyad.one ≤
          Dyad.mulPow2 (-((a.floorNat + 1 : Nat) : Int)) Dyad.one := by
        by_cases he : a.floorNat + 1 = b.floorNat
        · rw [he]; exact Dyad.le_refl _
        · exact Dyad.le_of_lt (Dyad.mulPow2_exp_strictMono (by decide) (by omega))
      rw [← Dyad.sub_nonneg_iff] at hpow ⊢
      have heq_sub : (Dyad.one - Dyad.mulPow2 (-(b.floorNat : Int)) Dyad.one) -
          (Dyad.one - Dyad.mulPow2 (-((a.floorNat + 1 : Nat) : Int)) Dyad.one) =
          Dyad.mulPow2 (-((a.floorNat + 1 : Nat) : Int)) Dyad.one -
            Dyad.mulPow2 (-(b.floorNat : Int)) Dyad.one := by
        have haux : ∀ A B : Dyad, (Dyad.one - B) - (Dyad.one - A) = A - B := by
          intro A B
          rw [Dyad.sub_eq_add_neg (Dyad.one - B), Dyad.neg_sub,
              Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg,
              Dyad.add_comm Dyad.one (-B), Dyad.add_assoc (-B) Dyad.one,
              ← Dyad.add_assoc Dyad.one A (-Dyad.one), Dyad.add_comm Dyad.one A,
              Dyad.add_assoc A Dyad.one (-Dyad.one), Dyad.add_neg_self, Dyad.add_zero,
              Dyad.add_comm (-B) A, ← Dyad.sub_eq_add_neg]
        exact haux _ _
      rw [heq_sub]; exact hpow
    exact Dyad.lt_of_lt_of_le (Dyad.lt_of_lt_of_le hba hmid) hbb

/-- Constructive shell finder for `d = 1 - y ∈ (0, 1]`: finds the unique `n : Nat`
    with `2^{-(n+1)} < d ≤ 2^{-n}`. -/
def findShellAux (d : Dyad) (n : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one < d then n
    else findShellAux d (n + 1) fuel

def staircaseShell (y : Dyad) : Nat :=
  findShellAux (Dyad.one - y) 0 (Dyad.one - y).exp

theorem findShellAux_spec (d : Dyad) (fuel n : Nat)
    (hle : d ≤ Dyad.mulPow2 (-(n : Int)) Dyad.one)
    (hlt : Dyad.mulPow2 (-((n + fuel + 1 : Nat) : Int)) Dyad.one < d) :
    let m := findShellAux d n fuel
    Dyad.mulPow2 (-((m + 1 : Nat) : Int)) Dyad.one < d ∧
    d ≤ Dyad.mulPow2 (-(m : Int)) Dyad.one := by
  induction fuel generalizing n with
  | zero =>
    simp only [findShellAux]
    exact ⟨by simpa using hlt, hle⟩
  | succ fuel ih =>
    unfold findShellAux
    by_cases hc : Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one < d
    · rw [if_pos hc]; exact ⟨hc, hle⟩
    · rw [if_neg hc]
      have hle' : d ≤ Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one := Dyad.not_lt.mp hc
      have hlt' : Dyad.mulPow2 (-(((n + 1) + fuel + 1 : Nat) : Int)) Dyad.one < d := by
        have heq : (n + 1) + fuel + 1 = n + (fuel + 1) + 1 := by omega
        rw [heq]; exact hlt
      exact ih (n + 1) hle' hlt'

theorem staircaseShell_spec {y : Dyad} (hy0 : Dyad.zero ≤ y) (hy1 : y < Dyad.one) :
    Dyad.one - Dyad.mulPow2 (-(staircaseShell y : Int)) Dyad.one ≤ y ∧
    y < Dyad.one - Dyad.mulPow2 (-((staircaseShell y + 1 : Nat) : Int)) Dyad.one := by
  let d := Dyad.one - y
  have hd_pos : Dyad.zero < d := (Dyad.sub_pos_iff y Dyad.one).mpr hy1
  have hd_le1 : d ≤ Dyad.mulPow2 (-(0 : Int)) Dyad.one := by
    simp only [Int.neg_zero, Dyad.mulPow2_zero_exp]
    have h1 := Dyad.add_le_add_left Dyad.one (show -y ≤ Dyad.zero by
      have h2 := Dyad.add_le_add_right (-y) hy0
      rw [Dyad.zero_add, Dyad.add_neg_self] at h2; exact h2)
    rw [Dyad.add_zero] at h1; exact h1
  have hd_gt : Dyad.mulPow2 (-((0 + d.exp + 1 : Nat) : Int)) Dyad.one < d := by
    have hdnum : 1 ≤ d.num := by have := (Dyad.zero_lt_iff d).mp hd_pos; omega
    have hge : Dyad.mulPow2 (-(d.exp : Int)) Dyad.one ≤ d := by
      have hsp := Dyad.mulPow2_spec_diff (-(d.exp : Int)) 0 d.exp (by omega) Dyad.one
      have hone_num : Dyad.one.num = 1 := rfl
      have hone_exp : Dyad.one.exp = 0 := rfl
      rw [hone_num, hone_exp, Nat.zero_add, pow2_zero, Int.mul_one] at hsp
      change (Dyad.mulPow2 (-(d.exp : Int)) Dyad.one).num * pow2 d.exp ≤
        d.num * pow2 (Dyad.mulPow2 (-(d.exp : Int)) Dyad.one).exp
      rw [hsp]
      exact Int.mul_le_mul_of_nonneg_right hdnum (Int.le_of_lt (pow2_pos _))
    have hlt := Dyad.mulPow2_exp_strictMono (by decide : Dyad.zero < Dyad.one)
      (show -((0 + d.exp + 1 : Nat) : Int) < -(d.exp : Int) by omega)
    exact Dyad.lt_of_lt_of_le hlt hge
  have hsp := findShellAux_spec d d.exp 0 hd_le1 hd_gt
  change Dyad.mulPow2 (-((staircaseShell y + 1 : Nat) : Int)) Dyad.one < Dyad.one - y ∧
    Dyad.one - y ≤ Dyad.mulPow2 (-(staircaseShell y : Int)) Dyad.one at hsp
  constructor
  · have h1 := Dyad.add_le_add_right y hsp.2
    rw [Dyad.add_comm (Dyad.one - y), Dyad.add_sub_cancel] at h1
    have h2 := Dyad.add_le_add_left (-Dyad.mulPow2 (-(staircaseShell y : Int)) Dyad.one) h1
    rw [← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add, Dyad.add_comm, ← Dyad.sub_eq_add_neg] at h2
    exact h2
  · have h1 := Dyad.add_lt_add_right y hsp.1
    rw [Dyad.add_comm (Dyad.one - y), Dyad.add_sub_cancel] at h1
    have h2 := Dyad.add_lt_add_left (-Dyad.mulPow2 (-((staircaseShell y + 1 : Nat) : Int)) Dyad.one) h1
    rw [← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add, Dyad.add_comm, ← Dyad.sub_eq_add_neg] at h2
    exact h2

theorem staircaseShell_unique {y : Dyad} {n : Nat}
    (hlo : Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one ≤ y)
    (hhi : y < Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) :
    staircaseShell y = n := by
  have hy0 : Dyad.zero ≤ y := by
    have h0le : Dyad.zero ≤ Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one := by
      rw [Dyad.sub_nonneg_iff]
      by_cases hn : n = 0
      · rw [hn]; simp [Dyad.mulPow2_zero_exp, Dyad.le_refl]
      · have h1 := Dyad.mulPow2_exp_strictMono (by decide : Dyad.zero < Dyad.one) (show -(n : Int) < 0 by omega)
        rw [Dyad.mulPow2_zero_exp] at h1; exact Dyad.le_of_lt h1
    exact Dyad.le_trans h0le hlo
  have hy1 : y < Dyad.one := by
    have hpos : Dyad.zero < Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one :=
      Dyad.mulPow2_pos_of_pos _ (by decide)
    have h1 := Dyad.add_lt_add_left (Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) hpos
    rw [Dyad.add_zero, Dyad.add_comm, Dyad.add_sub_cancel] at h1
    exact Dyad.lt_trans hhi h1
  have hsp := staircaseShell_spec hy0 hy1
  have hlt1 : Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one <
      Dyad.one - Dyad.mulPow2 (-((staircaseShell y + 1 : Nat) : Int)) Dyad.one :=
    Dyad.lt_of_le_of_lt hlo hsp.2
  have hlt2 : Dyad.one - Dyad.mulPow2 (-(staircaseShell y : Int)) Dyad.one <
      Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one :=
    Dyad.lt_of_le_of_lt hsp.1 hhi
  have hsub_lt : ∀ a b : Int,
      Dyad.one - Dyad.mulPow2 a Dyad.one < Dyad.one - Dyad.mulPow2 b Dyad.one → b < a := by
    intro a b h
    by_cases hba : b < a
    · exact hba
    · have hab : a ≤ b := by omega
      have hpow : Dyad.mulPow2 a Dyad.one ≤ Dyad.mulPow2 b Dyad.one := by
        by_cases he : a = b
        · rw [he]; exact Dyad.le_refl _
        · exact Dyad.le_of_lt (Dyad.mulPow2_exp_strictMono (by decide) (by omega))
      have h1 := Dyad.add_lt_add_left (-Dyad.one) h
      rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, ← Dyad.add_assoc, ← Dyad.add_assoc,
          Dyad.neg_add_self, Dyad.zero_add, Dyad.zero_add] at h1
      have h2 := Dyad.add_lt_add_left (Dyad.mulPow2 a Dyad.one) h1
      rw [Dyad.add_neg_self] at h2
      have h3 := Dyad.add_lt_add_right (Dyad.mulPow2 b Dyad.one) h2
      rw [Dyad.zero_add, Dyad.add_assoc, Dyad.neg_add_self, Dyad.add_zero] at h3
      exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hpow h3))
  have ha := hsub_lt (-(n : Int)) (-((staircaseShell y + 1 : Nat) : Int)) hlt1
  have hb := hsub_lt (-(staircaseShell y : Int)) (-((n + 1 : Nat) : Int)) hlt2
  omega

/-- Exact inverse dyadic staircase `φ⁻¹ : [0, 1) → [0, ∞)`. -/
def staircaseInv (y : Dyad) : Dyad :=
  let n := staircaseShell y
  Dyad.ofNat n +
    Dyad.mulPow2 ((n + 1 : Nat) : Int) (y - (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one))

theorem staircaseInv_on_shell {n : Nat} {y : Dyad}
    (hlo : Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one ≤ y)
    (hhi : y ≤ Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) :
    staircaseInv y =
      Dyad.ofNat n +
        Dyad.mulPow2 ((n + 1 : Nat) : Int) (y - (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one)) := by
  rcases Dyad.le_iff_lt_or_eq.mp hhi with hlt | heq
  · have hsh := staircaseShell_unique hlo hlt
    unfold staircaseInv; rw [hsh]
  · subst heq
    have hsh : staircaseShell (Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) = n + 1 := by
      apply staircaseShell_unique (Dyad.le_refl _)
      have h1 := Dyad.mulPow2_exp_strictMono (by decide : Dyad.zero < Dyad.one)
        (show -((n + 2 : Nat) : Int) < -((n + 1 : Nat) : Int) by omega)
      have h2 := Dyad.add_lt_add_left (Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) h1
      have h3 := Dyad.add_lt_add_right (-Dyad.mulPow2 (-((n + 2 : Nat) : Int)) Dyad.one) h2
      have hL : (Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) +
          Dyad.mulPow2 (-((n + 2 : Nat) : Int)) Dyad.one +
          (-Dyad.mulPow2 (-((n + 2 : Nat) : Int)) Dyad.one) =
          Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one := by
        rw [Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
      have hR : (Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) +
          Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one +
          (-Dyad.mulPow2 (-((n + 2 : Nat) : Int)) Dyad.one) =
          Dyad.one - Dyad.mulPow2 (-((n + 2 : Nat) : Int)) Dyad.one := by
        rw [Dyad.add_comm (Dyad.one - _), Dyad.add_sub_cancel, ← Dyad.sub_eq_add_neg]
      rw [hL, hR] at h3; exact h3
    unfold staircaseInv; dsimp only
    rw [hsh, Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]
    have hdiff : (Dyad.one - Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one) -
        (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one) =
        Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one := by
      have hst := staircase_on_unit (n := n) (x := Dyad.ofNat (n + 1))
        ((Dyad.ofNat_le_iff _ _).mpr (by omega)) (Dyad.le_refl _)
      rw [staircase_ofNat (n + 1)] at hst
      have hd : Dyad.ofNat (n + 1) - Dyad.ofNat n = Dyad.one := by
        rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofInt, Dyad.one]; omega
      rw [hd] at hst
      rw [hst, Dyad.sub_add_cancel_left]
    rw [hdiff, Dyad.mulPow2_mulPow2]
    have h0 : ((n + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp]
    exact (Dyad.ofNat_add_ofNat n 1).symm

theorem staircaseInv_staircase {x : Dyad} (hx : Dyad.zero ≤ x) :
    staircaseInv (staircase x) = x := by
  have hb := staircase_bounds hx
  have hsh := staircaseShell_unique hb.1 hb.2
  unfold staircaseInv; dsimp only
  rw [hsh]
  unfold staircase; dsimp only
  rw [Dyad.sub_add_cancel_left, Dyad.mulPow2_mulPow2]
  have h0 : ((x.floorNat + 1 : Nat) : Int) + -((x.floorNat + 1 : Nat) : Int) = 0 := by omega
  rw [h0, Dyad.mulPow2_zero_exp, Dyad.add_sub_cancel]

theorem staircaseInv_nonneg {y : Dyad} (hy0 : Dyad.zero ≤ y) (hy1 : y < Dyad.one) :
    Dyad.zero ≤ staircaseInv y := by
  have hsp := staircaseShell_spec hy0 hy1
  unfold staircaseInv
  have hdiff : Dyad.zero ≤ y - (Dyad.one - Dyad.mulPow2 (-(staircaseShell y : Int)) Dyad.one) :=
    (Dyad.sub_nonneg_iff _ _).mpr hsp.1
  have hm := Dyad.mulPow2_nonneg_of_nonneg ((staircaseShell y + 1 : Nat) : Int) hdiff
  have h0n : Dyad.zero ≤ Dyad.ofNat (staircaseShell y) := (Dyad.ofNat_le_iff 0 _).mpr (Nat.zero_le _)
  have h1 := Dyad.add_le_add_left (Dyad.ofNat (staircaseShell y)) hm
  rw [Dyad.add_zero] at h1
  exact Dyad.le_trans h0n h1

theorem staircase_staircaseInv {y : Dyad} (hy0 : Dyad.zero ≤ y) (hy1 : y < Dyad.one) :
    staircase (staircaseInv y) = y := by
  have hsp := staircaseShell_spec hy0 hy1
  let n := staircaseShell y
  let d := y - (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one)
  have hd_lo : Dyad.zero ≤ d := (Dyad.sub_nonneg_iff _ _).mpr hsp.1
  have hd_hi : d < Dyad.mulPow2 (-((n + 1 : Nat) : Int)) Dyad.one := by
    have h1 := Dyad.add_lt_add_right (-(Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one)) hsp.2
    have hst := staircase_on_unit (n := n) (x := Dyad.ofNat (n + 1))
      ((Dyad.ofNat_le_iff _ _).mpr (by omega)) (Dyad.le_refl _)
    rw [staircase_ofNat (n + 1)] at hst
    have hd1 : Dyad.ofNat (n + 1) - Dyad.ofNat n = Dyad.one := by
      rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofInt, Dyad.one]; omega
    rw [hd1] at hst
    rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, hst, Dyad.sub_add_cancel_left] at h1
    exact h1
  have hfrac_lo : Dyad.zero ≤ Dyad.mulPow2 ((n + 1 : Nat) : Int) d :=
    Dyad.mulPow2_nonneg_of_nonneg _ hd_lo
  have hfrac_hi : Dyad.mulPow2 ((n + 1 : Nat) : Int) d < Dyad.one := by
    have h1 := Dyad.mulPow2_strictMono ((n + 1 : Nat) : Int) hd_hi
    rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : ((n + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1; exact h1
  have hx_lo : Dyad.ofNat n ≤ staircaseInv y := by
    change Dyad.ofNat n ≤ Dyad.ofNat n + Dyad.mulPow2 ((n + 1 : Nat) : Int) d
    have h1 := Dyad.add_le_add_left (Dyad.ofNat n) hfrac_lo
    rw [Dyad.add_zero] at h1; exact h1
  have hx_hi : staircaseInv y < Dyad.ofNat (n + 1) := by
    change Dyad.ofNat n + Dyad.mulPow2 ((n + 1 : Nat) : Int) d < Dyad.ofNat (n + 1)
    have h1 := Dyad.add_lt_add_left (Dyad.ofNat n) hfrac_hi
    rw [show Dyad.ofNat n + Dyad.one = Dyad.ofNat (n + 1) from Dyad.ofNat_add_ofNat n 1] at h1
    exact h1
  rw [staircase_on_unit hx_lo (Dyad.le_of_lt hx_hi)]
  change (Dyad.one - Dyad.mulPow2 (-(n : Int)) Dyad.one) +
    Dyad.mulPow2 (-((n + 1 : Nat) : Int)) ((Dyad.ofNat n + Dyad.mulPow2 ((n + 1 : Nat) : Int) d) - Dyad.ofNat n) = y
  rw [Dyad.sub_add_cancel_left, Dyad.mulPow2_mulPow2]
  have h0 : -((n + 1 : Nat) : Int) + ((n + 1 : Nat) : Int) = 0 := by omega
  rw [h0, Dyad.mulPow2_zero_exp]
  exact Dyad.add_sub_cancel _ _

theorem staircaseInv_strictMono {a b : Dyad} (ha0 : Dyad.zero ≤ a) (hab : a < b) (hb1 : b < Dyad.one) :
    staircaseInv a < staircaseInv b := by
  have ha1 : a < Dyad.one := Dyad.lt_trans hab hb1
  have hb0 : Dyad.zero ≤ b := Dyad.le_of_lt (Dyad.lt_of_le_of_lt ha0 hab)
  by_cases hlt : staircaseInv a < staircaseInv b
  · exact hlt
  · have hle : staircaseInv b ≤ staircaseInv a := Dyad.not_lt.mp hlt
    rcases Dyad.le_iff_lt_or_eq.mp hle with hgt | heq
    · have hst := staircase_strictMono (staircaseInv_nonneg hb0 hb1) hgt
      rw [staircase_staircaseInv hb0 hb1, staircase_staircaseInv ha0 ha1] at hst
      exact False.elim (Dyad.lt_asymm hab hst)
    · have hst : staircase (staircaseInv b) = staircase (staircaseInv a) := congrArg staircase heq
      rw [staircase_staircaseInv hb0 hb1, staircase_staircaseInv ha0 ha1] at hst
      exact False.elim (Dyad.ne_of_lt hab hst.symm)

/-- Exact integer-shift equivariance of the Brown–Geoghegan staircase:
    for `x ≥ 0` and integer `b` with `⌊x⌋ + b ≥ 0`,
      `φ(x + b) = 1 - 2^{-b} · (1 - φ(x))`. -/
theorem staircase_add_ofInt {x : Dyad} (hx : Dyad.zero ≤ x) (b : Int)
    (hnb : 0 ≤ (x.floorNat : Int) + b) :
    staircase (x + Dyad.ofInt b) =
      Dyad.one - Dyad.mulPow2 (-b) (Dyad.one - staircase x) := by
  have hxb0 : Dyad.zero ≤ x + Dyad.ofInt b := by
    have hfl := Dyad.ofNat_floorNat_le hx
    have h1 := Dyad.add_le_add_right (Dyad.ofInt b) hfl
    have h0 : Dyad.zero ≤ Dyad.ofNat x.floorNat + Dyad.ofInt b := by
      change Dyad.zero ≤ Dyad.ofInt (x.floorNat : Int) + Dyad.ofInt b
      rw [Dyad.ofInt_add, Dyad.zero_le_iff]; exact hnb
    exact Dyad.le_trans h0 h1
  have hfl_eq := Dyad.floorNat_add_ofInt hx b hnb
  have h1s := staircase_one_sub (x + Dyad.ofInt b)
  have h2s := staircase_one_sub x
  have hdiff : (x + Dyad.ofInt b) - Dyad.ofNat (x + Dyad.ofInt b).floorNat =
      x - Dyad.ofNat x.floorNat := by
    have hnat : Dyad.ofNat (x + Dyad.ofInt b).floorNat = Dyad.ofNat x.floorNat + Dyad.ofInt b := by
      change Dyad.ofInt ((x + Dyad.ofInt b).floorNat : Int) = Dyad.ofInt (x.floorNat : Int) + Dyad.ofInt b
      rw [Dyad.ofInt_add, hfl_eq]
    rw [hnat, Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc x (Dyad.ofInt b),
        Dyad.add_comm (-Dyad.ofNat x.floorNat) (-Dyad.ofInt b),
        ← Dyad.add_assoc (Dyad.ofInt b) (-Dyad.ofInt b),
        Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
  have h_one_sub : Dyad.one - staircase (x + Dyad.ofInt b) =
      Dyad.mulPow2 (-b) (Dyad.one - staircase x) := by
    rw [h1s, h2s, hdiff, Dyad.mulPow2_sub (-b), Dyad.mulPow2_mulPow2, Dyad.mulPow2_mulPow2]
    have e1 : -b + -(x.floorNat : Int) = -((x + Dyad.ofInt b).floorNat : Int) := by omega
    have e2 : -b + -((x.floorNat + 1 : Nat) : Int) = -(((x + Dyad.ofInt b).floorNat + 1 : Nat) : Int) := by omega
    rw [e1, e2]
  have hfin : ∀ u v : Dyad, Dyad.one - u = v → u = Dyad.one - v := by
    intro u v h
    rw [← h, Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
  exact hfin _ _ h_one_sub

/-! ============================================================================
    PART 2 — Canonical Knot Lists, `PAHomeo`, `ThompsonF`, `J` 1-Cocycle,
             & Constructive Universal Grid Builder `PAHomeo.ofGrid`
    ============================================================================ -/

def ChainLt : Dyad → List (Dyad × Int) → Prop
  | _, [] => True
  | lo, (x, _) :: rest => lo < x ∧ ChainLt x rest

abbrev StrictlyPosSorted (ks : List (Dyad × Int)) : Prop :=
  ChainLt Dyad.zero ks

def AllNonzeroJumps : List (Dyad × Int) → Prop
  | [] => True
  | (_, j) :: rest => j ≠ 0 ∧ AllNonzeroJumps rest

theorem ChainLt.weaken {a b : Dyad} {ks : List (Dyad × Int)}
    (hab : a < b) (h : ChainLt b ks) : ChainLt a ks := by
  cases ks with
  | nil => trivial
  | cons p rest => exact ⟨Dyad.lt_trans hab h.1, h.2⟩

theorem ChainLt.weaken_le {a b : Dyad} {ks : List (Dyad × Int)}
    (hab : a ≤ b) (h : ChainLt b ks) : ChainLt a ks := by
  cases ks with
  | nil => trivial
  | cons p rest => exact ⟨Dyad.lt_of_le_of_lt hab h.1, h.2⟩

theorem ChainLt.mem_gt {lo : Dyad} {ks : List (Dyad × Int)}
    (h : ChainLt lo ks) {p : Dyad × Int} (hp : p ∈ ks) : lo < p.1 := by
  induction ks generalizing lo with
  | nil => cases hp
  | cons hd tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact h.1
    · exact Dyad.lt_trans h.1 (ih h.2 htl)

theorem AllNonzeroJumps.mem_ne_zero {ks : List (Dyad × Int)}
    (h : AllNonzeroJumps ks) {p : Dyad × Int} (hp : p ∈ ks) : p.2 ≠ 0 := by
  induction ks with
  | nil => cases hp
  | cons hd tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact h.1
    · exact ih h.2 htl

def lookupKnot : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => if q = x then j else lookupKnot rest q

theorem lookupKnot_of_le_lo {lo : Dyad} {ks : List (Dyad × Int)}
    (h : ChainLt lo ks) {q : Dyad} (hq : q ≤ lo) : lookupKnot ks q = 0 := by
  induction ks generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    have hlt : q < p.1 := Dyad.lt_of_le_of_lt hq h.1
    simp [lookupKnot, Dyad.ne_of_lt hlt]
    exact ih h.2 (Dyad.le_of_lt hlt)

theorem lookupKnot_mem {lo : Dyad} {ks : List (Dyad × Int)}
    (h : ChainLt lo ks) {x : Dyad} {j : Int} (hm : (x, j) ∈ ks) :
    lookupKnot ks x = j := by
  induction ks generalizing lo with
  | nil => cases hm
  | cons p rest ih =>
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; simp [lookupKnot]
    · have hgt : p.1 < x := ChainLt.mem_gt h.2 htl
      have hne : x ≠ p.1 := (Dyad.ne_of_lt hgt).symm
      simp [lookupKnot, hne]
      exact ih h.2 htl

theorem mem_of_lookupKnot_ne_zero {ks : List (Dyad × Int)} {q : Dyad}
    (h : lookupKnot ks q ≠ 0) : (q, lookupKnot ks q) ∈ ks := by
  induction ks with
  | nil => simp [lookupKnot] at h
  | cons p rest ih =>
    unfold lookupKnot at h ⊢
    by_cases hq : q = p.1
    · subst hq; simp
    · simp [hq] at h ⊢; exact Or.inr (ih h)

theorem knots_ext_lookup {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hxnz : AllNonzeroJumps xs)
    (hys : ChainLt lo ys) (hynz : AllNonzeroJumps ys)
    (heq : ∀ q, lookupKnot xs q = lookupKnot ys q) : xs = ys := by
  induction xs generalizing lo ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons p rest =>
      have h0 := heq p.1; simp [lookupKnot] at h0
      exact False.elim (hynz.1 h0.symm)
  | cons p rest ih =>
    cases ys with
    | nil =>
      have h0 := heq p.1; simp [lookupKnot] at h0
      exact False.elim (hxnz.1 h0)
    | cons q rest' =>
      rcases Dyad.lt_trichotomy p.1 q.1 with hlt | hpk | hgt
      · have h0 := heq p.1
        have hq0 : lookupKnot (q :: rest') p.1 = 0 := by
          simp [lookupKnot, Dyad.ne_of_lt hlt]
          exact lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hlt)
        rw [hq0] at h0; simp [lookupKnot] at h0
        exact False.elim (hxnz.1 h0)
      · have h0 := heq p.1; simp [lookupKnot, hpk] at h0
        have hpq : p = q := Prod.ext hpk h0
        subst hpq; congr 1
        apply ih hxs.2 hxnz.2 hys.2 hynz.2
        intro z
        by_cases hz : z = p.1
        · subst hz
          rw [lookupKnot_of_le_lo hxs.2 (Dyad.le_refl _), lookupKnot_of_le_lo hys.2 (Dyad.le_refl _)]
        · have hz' := heq z; simp [lookupKnot, hz] at hz'; exact hz'
      · have h0 := heq q.1
        have hp0 : lookupKnot (p :: rest) q.1 = 0 := by
          simp [lookupKnot, Dyad.ne_of_lt hgt]
          exact lookupKnot_of_le_lo hxs.2 (Dyad.le_of_lt hgt)
        rw [hp0] at h0; simp [lookupKnot] at h0
        exact False.elim (hynz.1 h0.symm)

def sumJumps : List (Dyad × Int) → Int
  | [] => 0
  | (_, j) :: rest => j + sumJumps rest

def sumJumpsGt : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => (if q < x then j else 0) + sumJumpsGt rest q

def sumJumpsGe : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => (if q ≤ x then j else 0) + sumJumpsGe rest q

def sumJumpsLe : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => (if x ≤ q then j else 0) + sumJumpsLe rest q

def sumAbsJumps : List (Dyad × Int) → Nat
  | [] => 0
  | (_, j) :: rest => j.natAbs + sumAbsJumps rest

theorem sumJumps_split (ks : List (Dyad × Int)) (q : Dyad) :
    sumJumpsLe ks q + sumJumpsGt ks q = sumJumps ks := by
  induction ks with
  | nil => simp [sumJumpsLe, sumJumpsGt, sumJumps]
  | cons p rest ih =>
    simp only [sumJumpsLe, sumJumpsGt, sumJumps]
    by_cases h : p.1 ≤ q
    · rw [if_pos h, if_neg (Dyad.not_lt.mpr h)]; omega
    · rw [if_neg h, if_pos (Dyad.not_le.mp h)]; omega

theorem sumJumpsGe_sub_Gt {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (q : Dyad) :
    sumJumpsGe ks q - sumJumpsGt ks q = lookupKnot ks q := by
  induction ks generalizing lo with
  | nil => simp [sumJumpsGe, sumJumpsGt, lookupKnot]
  | cons p rest ih =>
    simp only [sumJumpsGe, sumJumpsGt, lookupKnot]
    rcases Dyad.lt_trichotomy q p.1 with hlt | heq | hgt
    · rw [if_pos (Dyad.le_of_lt hlt), if_pos hlt, if_neg (Dyad.ne_of_lt hlt)]
      have hih := ih hs.2; omega
    · rw [heq, if_pos (Dyad.le_refl p.1), if_neg (Dyad.lt_irrefl p.1), if_pos rfl]
      have hih := ih hs.2; rw [heq] at hih
      have h0 := lookupKnot_of_le_lo hs.2 (Dyad.le_refl p.1); omega
    · rw [if_neg (Dyad.not_le.mpr hgt), if_neg (fun h => Dyad.lt_asymm hgt h),
          if_neg (Dyad.ne_of_lt hgt).symm]
      have hih := ih hs.2; omega

theorem sumJumpsGt_of_le_lo {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) {q : Dyad} (hq : q ≤ lo) :
    sumJumpsGt ks q = sumJumps ks := by
  induction ks generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    have hlt : q < p.1 := Dyad.lt_of_le_of_lt hq hs.1
    simp [sumJumpsGt, sumJumps, hlt]
    exact ih hs.2 (Dyad.le_of_lt hlt)

theorem sumJumpsLe_of_lt_all {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) {q : Dyad} (hq : q ≤ lo) :
    sumJumpsLe ks q = 0 := by
  have h1 := sumJumps_split ks q; have h2 := sumJumpsGt_of_le_lo hs hq; omega

def mergeKnotsFuel : Nat → List (Dyad × Int) → List (Dyad × Int) → List (Dyad × Int)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (x, j) :: xs, (y, k) :: ys =>
    if x < y then (x, j) :: mergeKnotsFuel f xs ((y, k) :: ys)
    else if y < x then (y, k) :: mergeKnotsFuel f ((x, j) :: xs) ys
    else
      let s := j + k
      if s = 0 then mergeKnotsFuel f xs ys else (x, s) :: mergeKnotsFuel f xs ys

def mergeKnots (xs ys : List (Dyad × Int)) : List (Dyad × Int) :=
  mergeKnotsFuel (xs.length + ys.length) xs ys

theorem mergeKnotsFuel_eq_of_ge {f₁ f₂ : Nat} {xs ys : List (Dyad × Int)}
    (h1 : xs.length + ys.length ≤ f₁) (h2 : xs.length + ys.length ≤ f₂) :
    mergeKnotsFuel f₁ xs ys = mergeKnotsFuel f₂ xs ys := by
  induction f₁ generalizing f₂ xs ys with
  | zero =>
    have hxs : xs = [] := by cases xs <;> simp at h1 ⊢
    have hys : ys = [] := by cases ys <;> simp at h1 ⊢
    subst hxs; subst hys; cases f₂ <;> rfl
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hxs : xs = [] := by cases xs <;> simp at h2 ⊢
      have hys : ys = [] := by cases ys <;> simp at h2 ⊢
      subst hxs; subst hys; rfl
    | succ f₂ =>
      cases xs with
      | nil => cases ys <;> rfl
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => rfl
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          unfold mergeKnotsFuel
          by_cases hxy : x < y
          · rw [if_pos hxy, if_pos hxy]; congr 1
            exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
          · rw [if_neg hxy, if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx, if_pos hyx]; congr 1
              exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
            · rw [if_neg hyx, if_neg hyx]
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0, if_pos hs0]
                exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
              · rw [if_neg hs0, if_neg hs0]; congr 1
                exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)

@[simp] theorem mergeKnots_nil_left (ys : List (Dyad × Int)) : mergeKnots [] ys = ys := by
  cases ys <;> rfl

@[simp] theorem mergeKnots_nil_right (xs : List (Dyad × Int)) : mergeKnots xs [] = xs := by
  cases xs <;> rfl

theorem mergeKnots_cons_cons (x : Dyad) (j : Int) (xs : List (Dyad × Int))
    (y : Dyad) (k : Int) (ys : List (Dyad × Int)) :
    mergeKnots ((x, j) :: xs) ((y, k) :: ys) =
      if x < y then (x, j) :: mergeKnots xs ((y, k) :: ys)
      else if y < x then (y, k) :: mergeKnots ((x, j) :: xs) ys
      else
        let s := j + k
        if s = 0 then mergeKnots xs ys else (x, s) :: mergeKnots xs ys := by
  have h1 : mergeKnots ((x, j) :: xs) ((y, k) :: ys) =
      mergeKnotsFuel ((xs.length + ys.length + 1) + 1) ((x, j) :: xs) ((y, k) :: ys) := by
    unfold mergeKnots; congr 1; simp only [List.length_cons]; omega
  rw [h1]
  change (if x < y then (x, j) :: mergeKnotsFuel (xs.length + ys.length + 1) xs ((y, k) :: ys)
    else if y < x then (y, k) :: mergeKnotsFuel (xs.length + ys.length + 1) ((x, j) :: xs) ys
    else
      let s := j + k
      if s = 0 then mergeKnotsFuel (xs.length + ys.length + 1) xs ys
      else (x, s) :: mergeKnotsFuel (xs.length + ys.length + 1) xs ys) = _
  by_cases hxy : x < y
  · rw [if_pos hxy, if_pos hxy]; rfl
  · rw [if_neg hxy, if_neg hxy]
    by_cases hyx : y < x
    · rw [if_pos hyx, if_pos hyx]; congr 1
      exact mergeKnotsFuel_eq_of_ge (by simp only [List.length_cons]; omega) (Nat.le_refl _)
    · rw [if_neg hyx, if_neg hyx]
      by_cases hs0 : j + k = 0
      · rw [if_pos hs0, if_pos hs0]
        exact mergeKnotsFuel_eq_of_ge (by omega) (Nat.le_refl _)
      · rw [if_neg hs0, if_neg hs0]; congr 1
        exact mergeKnotsFuel_eq_of_ge (by omega) (Nat.le_refl _)

theorem mergeKnots_chainLt {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) :
    ChainLt lo (mergeKnots xs ys) := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → ChainLt lo xs → ChainLt lo ys → ChainLt lo (mergeKnots xs ys) := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hys
      cases xs with
      | nil => rw [mergeKnots_nil_left]; exact hys
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => rw [mergeKnots_nil_right]; exact hxs
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            refine ⟨hxs.1, ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 ⟨hxy, hys.2⟩⟩
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              refine ⟨hys.1, ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2⟩
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]
                exact ChainLt.weaken hxs.1 (ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                  x xs' ys' rfl hxs.2 (heq ▸ hys.2))
              · rw [if_neg hs0]
                refine ⟨hxs.1, ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                  x xs' ys' rfl hxs.2 (heq ▸ hys.2)⟩
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hys

theorem mergeKnots_nonzero {xs ys : List (Dyad × Int)}
    (hx : AllNonzeroJumps xs) (hy : AllNonzeroJumps ys) :
    AllNonzeroJumps (mergeKnots xs ys) := by
  have hmain : ∀ n (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → AllNonzeroJumps xs → AllNonzeroJumps ys →
        AllNonzeroJumps (mergeKnots xs ys) := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro xs ys hn hx hy
      cases xs with
      | nil => rw [mergeKnots_nil_left]; exact hy
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => rw [mergeKnots_nil_right]; exact hx
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            exact ⟨hx.1, ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              xs' ((y, k) :: ys') rfl hx.2 hy⟩
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              exact ⟨hy.1, ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                ((x, j) :: xs') ys' rfl hx hy.2⟩
            · rw [if_neg hyx]
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]
                exact ih (xs'.length + ys'.length) (by simp at hn ⊢; omega) xs' ys' rfl hx.2 hy.2
              · rw [if_neg hs0]
                exact ⟨hs0, ih (xs'.length + ys'.length) (by simp at hn ⊢; omega) xs' ys' rfl hx.2 hy.2⟩
  exact hmain (xs.length + ys.length) xs ys rfl hx hy

theorem lookupKnot_mergeKnots {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) (z : Dyad) :
    lookupKnot (mergeKnots xs ys) z = lookupKnot xs z + lookupKnot ys z := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → ChainLt lo xs → ChainLt lo ys →
        lookupKnot (mergeKnots xs ys) z = lookupKnot xs z + lookupKnot ys z := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hys
      cases xs with
      | nil => simp [lookupKnot]
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => simp [lookupKnot]
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 ⟨hxy, hys.2⟩
            unfold lookupKnot
            by_cases hzx : z = x
            · rw [hzx]
              have h0 := lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hxy)
              simp [Dyad.ne_of_lt hxy, h0]
            · simp [hzx]; exact hih
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2
              unfold lookupKnot
              by_cases hzy : z = y
              · rw [hzy]
                have h0 := lookupKnot_of_le_lo hxs.2 (Dyad.le_of_lt hyx)
                simp [Dyad.ne_of_lt hyx, h0]
              · simp [hzy]; exact hih
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                x xs' ys' rfl hxs.2 (heq ▸ hys.2)
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]
                by_cases hzx : z = x
                · rw [hzx] at hih; rw [hzx]
                  have h0x := lookupKnot_of_le_lo hxs.2 (Dyad.le_refl x)
                  have h0y := lookupKnot_of_le_lo (heq ▸ hys.2) (Dyad.le_refl x)
                  rw [← heq]; simp [lookupKnot, hih, h0x, h0y, hs0]
                · have hzy : z ≠ y := by rw [← heq]; exact hzx
                  simp [lookupKnot, hzx, hzy, hih]
              · rw [if_neg hs0]
                by_cases hzx : z = x
                · rw [hzx, ← heq]; simp [lookupKnot]
                · have hzy : z ≠ y := by rw [← heq]; exact hzx
                  simp [lookupKnot, hzx, hzy, hih]
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hys

theorem sumJumpsGt_mergeKnots {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) (z : Dyad) :
    sumJumpsGt (mergeKnots xs ys) z = sumJumpsGt xs z + sumJumpsGt ys z := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → ChainLt lo xs → ChainLt lo ys →
        sumJumpsGt (mergeKnots xs ys) z = sumJumpsGt xs z + sumJumpsGt ys z := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hys
      cases xs with
      | nil => simp [sumJumpsGt]
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => simp [sumJumpsGt]
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 ⟨hxy, hys.2⟩
            simp only [sumJumpsGt] at hih ⊢; omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2
              simp only [sumJumpsGt] at hih ⊢; omega
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                x xs' ys' rfl hxs.2 (heq ▸ hys.2)
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]; simp only [sumJumpsGt, ← heq]
                by_cases hzx : z < x <;> simp [hzx] <;> omega
              · rw [if_neg hs0]; simp only [sumJumpsGt, ← heq]
                by_cases hzx : z < x <;> simp [hzx] <;> omega
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hys

theorem mem_mergeKnots_keys {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) {p : Dyad × Int}
    (hp : p ∈ mergeKnots xs ys) (hnz : AllNonzeroJumps (mergeKnots xs ys)) :
    p.1 ∈ xs.map Prod.fst ∨ p.1 ∈ ys.map Prod.fst := by
  have hm := mergeKnots_chainLt hxs hys
  have hlk := lookupKnot_mem hm hp
  have hp_ne : p.2 ≠ 0 := hnz.mem_ne_zero hp
  rw [lookupKnot_mergeKnots hxs hys p.1] at hlk
  by_cases hx0 : lookupKnot xs p.1 = 0
  · have hy0 : lookupKnot ys p.1 ≠ 0 := by omega
    exact Or.inr (List.mem_map.mpr ⟨(p.1, lookupKnot ys p.1), mem_of_lookupKnot_ne_zero hy0, rfl⟩)
  · exact Or.inl (List.mem_map.mpr ⟨(p.1, lookupKnot xs p.1), mem_of_lookupKnot_ne_zero hx0, rfl⟩)

/-! ### Piecewise-Dyadic-Affine Homeomorphism Group `PAHomeo` (`F_{ℝ₊}`) -/

structure PAHomeo where
  knots : List (Dyad × Int)
  sorted : StrictlyPosSorted knots
  nonzero : AllNonzeroJumps knots

theorem PAHomeo.ext {g h : PAHomeo} (heq : g.knots = h.knots) : g = h := by
  cases g; cases h; simp at heq; subst heq; rfl

instance : DecidableEq PAHomeo := fun g h =>
  if hk : g.knots = h.knots then isTrue (PAHomeo.ext hk)
  else isFalse (fun heq => hk (by cases heq; rfl))

def PAHomeo.a0 (g : PAHomeo) : Int := - sumJumps g.knots
def PAHomeo.rSlope (g : PAHomeo) (x : Dyad) : Int := - sumJumpsGt g.knots x
def PAHomeo.lSlope (g : PAHomeo) (x : Dyad) : Int := - sumJumpsGe g.knots x

theorem PAHomeo.rSlope_zero (g : PAHomeo) : g.rSlope Dyad.zero = g.a0 := by
  unfold PAHomeo.rSlope PAHomeo.a0
  rw [sumJumpsGt_of_le_lo g.sorted (Dyad.le_refl Dyad.zero)]

def evalFrom (curX curY : Dyad) (curS : Int) : List (Dyad × Int) → Dyad → Dyad
  | [], x => curY + Dyad.mulPow2 curS (x - curX)
  | (xk, jk) :: rest, x =>
    if x ≤ xk then curY + Dyad.mulPow2 curS (x - curX)
    else
      let nextY := curY + Dyad.mulPow2 curS (xk - curX)
      evalFrom xk nextY (curS + jk) rest x

def PAHomeo.eval (g : PAHomeo) (x : Dyad) : Dyad :=
  evalFrom Dyad.zero Dyad.zero g.a0 g.knots x

def tailAnchorFrom (curX curY : Dyad) (curS : Int) : List (Dyad × Int) → Dyad × Dyad
  | [] => (curX, curY)
  | (xk, jk) :: rest =>
    let nextY := curY + Dyad.mulPow2 curS (xk - curX)
    tailAnchorFrom xk nextY (curS + jk) rest

def PAHomeo.maxKnot (g : PAHomeo) : Dyad :=
  (tailAnchorFrom Dyad.zero Dyad.zero g.a0 g.knots).1

def PAHomeo.tailShift (g : PAHomeo) : Dyad :=
  let anc := tailAnchorFrom Dyad.zero Dyad.zero g.a0 g.knots
  anc.2 - anc.1

def PAHomeo.chi (g : PAHomeo) : Int × Dyad := (g.a0, g.tailShift)

/-- Exact Thompson's group `F` subgroup predicate inside `F_{ℝ₊}`: integer tail shift `b ∈ ℤ`. -/
def PAHomeo.IsIntegerTail (g : PAHomeo) : Prop := g.tailShift.exp = 0

def PAHomeo.id : PAHomeo := ⟨[], trivial, trivial⟩

theorem evalFrom_le_curX {curX curY : Dyad} {curS : Int} {ks : List (Dyad × Int)}
    (hs : ChainLt curX ks) {x : Dyad} (hx : x ≤ curX) :
    evalFrom curX curY curS ks x = curY + Dyad.mulPow2 curS (x - curX) := by
  cases ks with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨xk, jk⟩
    have hle : x ≤ xk := Dyad.le_of_lt (Dyad.lt_of_le_of_lt hx hs.1)
    simp [evalFrom, hle]

theorem evalFrom_at_curX {curX curY : Dyad} {curS : Int} {ks : List (Dyad × Int)}
    (hs : ChainLt curX ks) : evalFrom curX curY curS ks curX = curY := by
  rw [evalFrom_le_curX hs (Dyad.le_refl curX), Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem PAHomeo.eval_zero (g : PAHomeo) : g.eval Dyad.zero = Dyad.zero :=
  evalFrom_at_curX g.sorted

theorem PAHomeo.eval_nonpos (g : PAHomeo) {x : Dyad} (hx : x ≤ Dyad.zero) :
    g.eval x = Dyad.mulPow2 g.a0 x := by
  unfold PAHomeo.eval
  rw [evalFrom_le_curX g.sorted hx, Dyad.sub_zero, Dyad.zero_add]

theorem evalFrom_strictMono {curX curY : Dyad} {curS : Int} {ks : List (Dyad × Int)}
    (hs : ChainLt curX ks) {a b : Dyad} (hab : a < b) :
    evalFrom curX curY curS ks a < evalFrom curX curY curS ks b := by
  induction ks generalizing curX curY curS a b with
  | nil =>
    unfold evalFrom
    apply Dyad.add_lt_add_left; apply Dyad.mulPow2_strictMono
    exact Dyad.add_lt_add_right (-curX) hab
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    unfold evalFrom
    by_cases hbx : b ≤ xk
    · have hax : a ≤ xk := Dyad.le_of_lt (Dyad.lt_of_lt_of_le hab hbx)
      rw [if_pos hax, if_pos hbx]
      apply Dyad.add_lt_add_left; apply Dyad.mulPow2_strictMono
      exact Dyad.add_lt_add_right (-curX) hab
    · rw [if_neg hbx]
      have hxb : xk < b := Dyad.not_le.mp hbx
      by_cases hax : a ≤ xk
      · rw [if_pos hax]
        let nextY := curY + Dyad.mulPow2 curS (xk - curX)
        have h1 : curY + Dyad.mulPow2 curS (a - curX) ≤ nextY := by
          apply Dyad.add_le_add_left; apply Dyad.mulPow2_mono
          exact Dyad.add_le_add_right (-curX) hax
        have h2 : nextY < evalFrom xk nextY (curS + jk) rest b := by
          have hat := evalFrom_at_curX hs.2 (curY := nextY) (curS := curS + jk)
          have hlt := ih hs.2 hxb (curY := nextY) (curS := curS + jk)
          rw [hat] at hlt; exact hlt
        exact Dyad.lt_of_le_of_lt h1 h2
      · rw [if_neg hax]; exact ih hs.2 hab

theorem PAHomeo.eval_strictMono (g : PAHomeo) {a b : Dyad} (hab : a < b) :
    g.eval a < g.eval b := evalFrom_strictMono g.sorted hab

theorem PAHomeo.eval_mono (g : PAHomeo) {a b : Dyad} (hab : a ≤ b) :
    g.eval a ≤ g.eval b := by
  rcases Dyad.le_iff_lt_or_eq.mp hab with hlt | heq
  · exact Dyad.le_of_lt (g.eval_strictMono hlt)
  · subst heq; exact Dyad.le_refl _

theorem PAHomeo.eval_injective (g : PAHomeo) {a b : Dyad} (h : g.eval a = g.eval b) : a = b := by
  rcases Dyad.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (Dyad.ne_of_lt (g.eval_strictMono hlt) h)
  · exact heq
  · exact False.elim (Dyad.ne_of_lt (g.eval_strictMono hgt) h.symm)

theorem PAHomeo.eval_lt_iff (g : PAHomeo) (a b : Dyad) : g.eval a < g.eval b ↔ a < b := by
  constructor
  · intro h
    rcases Dyad.lt_trichotomy a b with hlt | heq | hgt
    · exact hlt
    · subst heq; exact False.elim (Dyad.lt_irrefl _ h)
    · exact False.elim (Dyad.lt_asymm (g.eval_strictMono hgt) h)
  · exact g.eval_strictMono

theorem PAHomeo.eval_le_iff (g : PAHomeo) (a b : Dyad) : g.eval a ≤ g.eval b ↔ a ≤ b := by
  constructor
  · intro h
    rcases Dyad.lt_trichotomy a b with hlt | heq | hgt
    · exact Dyad.le_of_lt hlt
    · subst heq; exact Dyad.le_refl _
    · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt h (g.eval_strictMono hgt)))
  · exact g.eval_mono

theorem PAHomeo.eval_nonneg (g : PAHomeo) {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.zero ≤ g.eval x := by rw [← g.eval_zero]; exact g.eval_mono hx

theorem PAHomeo.eval_pos_of_pos (g : PAHomeo) {x : Dyad} (hx : Dyad.zero < x) :
    Dyad.zero < g.eval x := by rw [← g.eval_zero]; exact g.eval_strictMono hx

theorem PAHomeo.eval_id (x : Dyad) : PAHomeo.id.eval x = x := by
  simp [PAHomeo.eval, PAHomeo.id, PAHomeo.a0, sumJumps, evalFrom,
        Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add]

theorem evalFrom_interval_affine
    (ks : List (Dyad × Int)) (curX curY : Dyad) (curS : Int)
    (hs : ChainLt curX ks) (a b : Dyad) (hab : a ≤ b)
    (hno : ∀ p ∈ ks, p.1 ≤ a ∨ b ≤ p.1) :
    evalFrom curX curY curS ks b =
      evalFrom curX curY curS ks a +
        Dyad.mulPow2 (curS + sumJumpsLe ks a) (b - a) := by
  induction ks generalizing curX curY curS with
  | nil =>
    simp only [evalFrom, sumJumpsLe, Int.add_zero]
    rw [Dyad.add_assoc, ← Dyad.mulPow2_add, Dyad.sub_add_sub]
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    rcases Dyad.le_iff_lt_or_eq.mp hab with hlt | heq
    · have hno_rest : ∀ q ∈ rest, q.1 ≤ a ∨ b ≤ q.1 :=
        fun q hq => hno q (List.mem_cons_of_mem _ hq)
      rcases hno (xk, jk) (List.mem_cons_self ..) with hxa | hbx
      · have hxb : xk < b := Dyad.lt_of_le_of_lt hxa hlt
        have hnbx : ¬ (b ≤ xk) := Dyad.not_le.mpr hxb
        rcases Dyad.le_iff_lt_or_eq.mp hxa with hxlt | hxeq
        · have hnax : ¬ (a ≤ xk) := Dyad.not_le.mpr hxlt
          simp only [evalFrom, hnbx, hnax, ite_false, sumJumpsLe, hxa, ite_true]
          have hadd : curS + (jk + sumJumpsLe rest a) = (curS + jk) + sumJumpsLe rest a := by omega
          rw [hadd]
          exact ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hno_rest
        · subst hxeq
          simp only [evalFrom, hnbx, Dyad.le_refl, ite_false, ite_true, sumJumpsLe]
          have hat := evalFrom_at_curX hs.2 (curY := curY + Dyad.mulPow2 curS (xk - curX)) (curS := curS + jk)
          have hadd : curS + (jk + sumJumpsLe rest xk) = (curS + jk) + sumJumpsLe rest xk := by omega
          have hih := ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hno_rest
          rw [hat] at hih; rw [hadd]; exact hih
      · have hax : a < xk := Dyad.lt_of_lt_of_le hlt hbx
        have hax_le : a ≤ xk := Dyad.le_of_lt hax
        have hnxa : ¬ (xk ≤ a) := Dyad.not_le.mpr hax
        have h0rest : sumJumpsLe rest a = 0 := sumJumpsLe_of_lt_all hs.2 hax_le
        simp only [evalFrom, hbx, hax_le, ite_true, sumJumpsLe, hnxa, ite_false, h0rest, Int.add_zero]
        rw [Dyad.add_assoc, ← Dyad.mulPow2_add, Dyad.sub_add_sub]
    · subst heq; rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem PAHomeo.eval_interval_affine (g : PAHomeo) {a b : Dyad} (hab : a ≤ b)
    (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.eval b = g.eval a + Dyad.mulPow2 (g.rSlope a) (b - a) := by
  unfold PAHomeo.eval
  rw [evalFrom_interval_affine g.knots Dyad.zero Dyad.zero g.a0 g.sorted a b hab hno]
  have hslope : g.a0 + sumJumpsLe g.knots a = g.rSlope a := by
    unfold PAHomeo.a0 PAHomeo.rSlope; have := sumJumps_split g.knots a; omega
  rw [hslope]

theorem sumJumpsGt_eq_Ge_of_no_knot {ks : List (Dyad × Int)} {a b : Dyad}
    (hab : a < b) (hno : ∀ p ∈ ks, p.1 ≤ a ∨ b ≤ p.1) :
    sumJumpsGt ks a = sumJumpsGe ks b := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    have hih := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    simp only [sumJumpsGt, sumJumpsGe]
    rcases hno (xk, jk) (List.mem_cons_self ..) with hxa | hbx
    · rw [if_neg (Dyad.not_lt.mpr hxa), if_neg (Dyad.not_le.mpr (Dyad.lt_of_le_of_lt hxa hab)), hih]
    · rw [if_pos (Dyad.lt_of_lt_of_le hab hbx), if_pos hbx, hih]

theorem PAHomeo.rSlope_eq_lSlope_no_knot (g : PAHomeo) {a b : Dyad}
    (hab : a < b) (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.rSlope a = g.lSlope b := by
  unfold PAHomeo.rSlope PAHomeo.lSlope
  rw [sumJumpsGt_eq_Ge_of_no_knot hab hno]

theorem PAHomeo.eval_interval_affine_left (g : PAHomeo) {a b : Dyad} (hab : a < b)
    (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.eval b = g.eval a + Dyad.mulPow2 (g.lSlope b) (b - a) := by
  rw [← g.rSlope_eq_lSlope_no_knot hab hno]
  exact g.eval_interval_affine (Dyad.le_of_lt hab) hno

def nextKnotAfter (x : Dyad) : List (Dyad × Int) → Dyad
  | [] => x + Dyad.one
  | (xk, _) :: rest => if x < xk then xk else nextKnotAfter x rest

theorem lt_nextKnotAfter (x : Dyad) (ks : List (Dyad × Int)) :
    x < nextKnotAfter x ks := by
  induction ks with
  | nil =>
    unfold nextKnotAfter
    have h := Dyad.add_lt_add_left x (by decide : Dyad.zero < Dyad.one)
    rw [Dyad.add_zero] at h; exact h
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    unfold nextKnotAfter
    by_cases h : x < xk
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact ih

theorem nextKnotAfter_no_knot {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (x : Dyad) {p : Dyad × Int} (hp : p ∈ ks) :
    p.1 ≤ x ∨ nextKnotAfter x ks ≤ p.1 := by
  induction ks generalizing lo with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨xk, jk⟩
    unfold nextKnotAfter
    by_cases h : x < xk
    · rw [if_pos h]
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inr (Dyad.le_refl xk)
      · exact Or.inr (Dyad.le_of_lt (ChainLt.mem_gt hs.2 htl))
    · rw [if_neg h]
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inl (Dyad.not_lt.mp h)
      · exact ih hs.2 htl

def prevKnotBefore (x acc : Dyad) : List (Dyad × Int) → Dyad
  | [] => acc
  | (xk, _) :: rest => if xk < x then prevKnotBefore x xk rest else acc

theorem prevKnotBefore_lt (x acc : Dyad) (hacc : acc < x) (ks : List (Dyad × Int)) :
    prevKnotBefore x acc ks < x := by
  induction ks generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    unfold prevKnotBefore
    by_cases h : xk < x
    · rw [if_pos h]; exact ih xk h
    · rw [if_neg h]; exact hacc

theorem prevKnotBefore_ge_acc {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (x acc : Dyad) (hlo : acc ≤ lo) :
    acc ≤ prevKnotBefore x acc ks := by
  induction ks generalizing lo acc with
  | nil => exact Dyad.le_refl acc
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    unfold prevKnotBefore
    by_cases h : xk < x
    · rw [if_pos h]
      exact Dyad.le_trans (Dyad.le_of_lt (Dyad.lt_of_le_of_lt hlo hs.1))
        (ih hs.2 xk (Dyad.le_refl xk))
    · rw [if_neg h]; exact Dyad.le_refl acc

theorem prevKnotBefore_no_knot {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (x acc : Dyad) (hlo : acc ≤ lo) {p : Dyad × Int} (hp : p ∈ ks) :
    p.1 ≤ prevKnotBefore x acc ks ∨ x ≤ p.1 := by
  induction ks generalizing lo acc with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨xk, jk⟩
    unfold prevKnotBefore
    by_cases h : xk < x
    · rw [if_pos h]
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inl (prevKnotBefore_ge_acc hs.2 x xk (Dyad.le_refl xk))
      · exact ih hs.2 xk (Dyad.le_refl xk) htl
    · rw [if_neg h]
      have hxle : x ≤ xk := Dyad.not_lt.mp h
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inr hxle
      · exact Or.inr (Dyad.le_of_lt (Dyad.lt_of_le_of_lt hxle (ChainLt.mem_gt hs.2 htl)))

theorem PAHomeo.eval_right_deriv (g : PAHomeo) (x : Dyad) :
    ∃ δ : Dyad, Dyad.zero < δ ∧ ∀ t, x ≤ t → t ≤ x + δ →
      g.eval t = g.eval x + Dyad.mulPow2 (g.rSlope x) (t - x) := by
  let m := nextKnotAfter x g.knots
  have hxm : x < m := lt_nextKnotAfter x g.knots
  refine ⟨m - x, (Dyad.sub_pos_iff x m).mpr hxm, ?_⟩
  intro t hxt htm
  rw [Dyad.add_sub_cancel] at htm
  apply g.eval_interval_affine hxt
  intro p hp
  rcases nextKnotAfter_no_knot g.sorted x hp with hle | hge
  · exact Or.inl hle
  · exact Or.inr (Dyad.le_trans htm hge)

theorem PAHomeo.eval_left_deriv (g : PAHomeo) {x : Dyad} (hx : Dyad.zero < x) :
    ∃ δ : Dyad, Dyad.zero < δ ∧ δ ≤ x ∧ ∀ t, x - δ ≤ t → t ≤ x →
      g.eval x = g.eval t + Dyad.mulPow2 (g.lSlope x) (x - t) := by
  let a := prevKnotBefore x Dyad.zero g.knots
  have hax : a < x := prevKnotBefore_lt x Dyad.zero hx g.knots
  have h0a : Dyad.zero ≤ a := prevKnotBefore_ge_acc g.sorted x Dyad.zero (Dyad.le_refl Dyad.zero)
  refine ⟨x - a, (Dyad.sub_pos_iff a x).mpr hax, ?_, ?_⟩
  · have h := Dyad.add_le_add_left x (show -a ≤ Dyad.zero by
      have h1 := Dyad.add_le_add_right (-a) h0a
      rw [Dyad.zero_add, Dyad.add_neg_self] at h1; exact h1)
    rw [Dyad.add_zero] at h; exact h
  · intro t htx hle
    have hat : a ≤ t := by
      have heq : x - (x - a) = a := by rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
      rw [heq] at htx; exact htx
    rcases Dyad.le_iff_lt_or_eq.mp hle with hlt | heq
    · apply g.eval_interval_affine_left hlt
      intro p hp
      rcases prevKnotBefore_no_knot g.sorted x Dyad.zero (Dyad.le_refl Dyad.zero) hp with hpa | hxp
      · exact Or.inl (Dyad.le_trans hpa hat)
      · exact Or.inr hxp
    · subst heq; rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem tailAnchorFrom_fst_ge (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int))
    (hs : ChainLt curX ks) : curX ≤ (tailAnchorFrom curX curY curS ks).1 := by
  induction ks generalizing curX curY curS with
  | nil => exact Dyad.le_refl curX
  | cons a r ih =>
    rcases a with ⟨ax, aj⟩
    exact Dyad.le_trans (Dyad.le_of_lt hs.1) (ih ax _ _ hs.2)

theorem tailAnchorFrom_fst_ge_mem (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int))
    (hs : ChainLt curX ks) {p : Dyad × Int} (hp : p ∈ ks) :
    p.1 ≤ (tailAnchorFrom curX curY curS ks).1 := by
  induction ks generalizing curX curY curS with
  | nil => cases hp
  | cons a r ih =>
    rcases a with ⟨ax, aj⟩
    rcases List.mem_cons.mp hp with rfl | hr
    · exact tailAnchorFrom_fst_ge ax _ _ r hs.2
    · exact ih ax _ _ hs.2 hr

theorem PAHomeo.maxKnot_nonneg (g : PAHomeo) : Dyad.zero ≤ g.maxKnot :=
  tailAnchorFrom_fst_ge Dyad.zero Dyad.zero g.a0 g.knots g.sorted

theorem PAHomeo.knot_le_maxKnot (g : PAHomeo) {p : Dyad × Int} (hp : p ∈ g.knots) :
    p.1 ≤ g.maxKnot :=
  tailAnchorFrom_fst_ge_mem Dyad.zero Dyad.zero g.a0 g.knots g.sorted hp

theorem evalFrom_tailAnchor (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int))
    (hs : ChainLt curX ks) (htail : curS + sumJumps ks = 0)
    {x : Dyad} (hx : (tailAnchorFrom curX curY curS ks).1 ≤ x) :
    evalFrom curX curY curS ks x =
      x + ((tailAnchorFrom curX curY curS ks).2 - (tailAnchorFrom curX curY curS ks).1) := by
  induction ks generalizing curX curY curS with
  | nil =>
    simp only [tailAnchorFrom, sumJumps, Int.add_zero] at htail ⊢
    rw [evalFrom, htail, Dyad.mulPow2_zero_exp]
    rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.add_comm curY (x + -curX),
        Dyad.add_assoc x (-curX) curY, Dyad.add_comm (-curX) curY, ← Dyad.add_assoc]
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    simp only [tailAnchorFrom] at hx ⊢
    have hxk_le : xk ≤ x := Dyad.le_trans (tailAnchorFrom_fst_ge xk _ _ rest hs.2) hx
    have hsum' : (curS + jk) + sumJumps rest = 0 := by simp only [sumJumps] at htail; omega
    rcases Dyad.le_iff_lt_or_eq.mp hxk_le with hxlt | hxeq
    · simp only [evalFrom, Dyad.not_le.mpr hxlt, ite_false]
      exact ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hsum' hx
    · subst hxeq
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q r =>
          have hgt : xk < (tailAnchorFrom q.1 (curY + Dyad.mulPow2 curS (xk - curX) +
              Dyad.mulPow2 (curS + jk) (q.1 - xk)) ((curS + jk) + q.2) r).1 :=
            Dyad.lt_of_lt_of_le hs.2.1 (tailAnchorFrom_fst_ge q.1 _ _ r hs.2.2)
          exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hgt hx))
      subst hrest_nil
      simp only [evalFrom, tailAnchorFrom, Dyad.le_refl, ite_true]
      rw [Dyad.add_sub_cancel]

theorem PAHomeo.eval_tail (g : PAHomeo) {x : Dyad} (hx : g.maxKnot ≤ x) :
    g.eval x = x + g.tailShift := by
  unfold PAHomeo.eval PAHomeo.tailShift
  have hsum : g.a0 + sumJumps g.knots = 0 := by unfold PAHomeo.a0; omega
  exact evalFrom_tailAnchor Dyad.zero Dyad.zero g.a0 g.knots g.sorted hsum hx

/-- Strictly sorted coordinate grid. -/
def ChainLtKeys : Dyad → List Dyad → Prop
  | _, [] => True
  | lo, p :: rest => lo < p ∧ ChainLtKeys p rest

theorem ChainLtKeys.mem_gt {lo : Dyad} {zs : List Dyad} (hzs : ChainLtKeys lo zs)
    {q : Dyad} (hq : q ∈ zs) : lo < q := by
  induction zs generalizing lo with
  | nil => cases hq
  | cons r rs ih =>
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hzs.1
    · exact Dyad.lt_trans hzs.1 (ih hzs.2 htl)

theorem eq_on_grid (f₁ f₂ : Dyad → Dyad) (curX : Dyad) (P : List Dyad)
    (hP : ChainLtKeys curX P)
    (hbase : f₁ curX = f₂ curX)
    (hstep : ∀ a b, curX ≤ a → a ≤ b → (∀ p ∈ P, p ≤ a ∨ b ≤ p) →
      f₁ b - f₁ a = f₂ b - f₂ a) :
    ∀ x, curX ≤ x → f₁ x = f₂ x := by
  induction P generalizing curX with
  | nil =>
    intro x hx
    have hd := hstep curX x (Dyad.le_refl curX) hx (fun _ hm => by cases hm)
    have h1 : f₁ x = f₁ curX + (f₁ x - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
    have h2 : f₂ x = f₂ curX + (f₂ x - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
    rw [h1, h2, hd, hbase]
  | cons p rest ih =>
    intro x hx
    have hno_le_p : ∀ y, y ≤ p → ∀ q ∈ (p :: rest), q ≤ curX ∨ y ≤ q := by
      intro y hy q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inr hy
      · exact Or.inr (Dyad.le_trans hy (Dyad.le_of_lt (ChainLtKeys.mem_gt hP.2 htl)))
    have hfp : f₁ p = f₂ p := by
      have hd := hstep curX p (Dyad.le_refl curX) (Dyad.le_of_lt hP.1) (hno_le_p p (Dyad.le_refl p))
      have h1 : f₁ p = f₁ curX + (f₁ p - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
      have h2 : f₂ p = f₂ curX + (f₂ p - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
      rw [h1, h2, hd, hbase]
    by_cases hxp : x ≤ p
    · have hd := hstep curX x (Dyad.le_refl curX) hx (hno_le_p x hxp)
      have h1 : f₁ x = f₁ curX + (f₁ x - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
      have h2 : f₂ x = f₂ curX + (f₂ x - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
      rw [h1, h2, hd, hbase]
    · have hpx : p ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hxp)
      apply ih p hP.2 hfp _ x hpx
      intro a b ha hab hno
      apply hstep a b (Dyad.le_trans (Dyad.le_of_lt hP.1) ha) hab
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inl ha
      · exact hno q htl

def invKnots (g : PAHomeo) (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (g.eval p.1, -p.2))

theorem invKnots_chainLt (g : PAHomeo) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (g.eval lo) (invKnots g ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨g.eval_strictMono hs.1, ih hs.2⟩

theorem invKnots_nonzero (g : PAHomeo) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (invKnots g ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨by have := hnz.1; omega, ih hnz.2⟩

def PAHomeo.inv (g : PAHomeo) : PAHomeo :=
  ⟨invKnots g g.knots,
   by change ChainLt Dyad.zero (invKnots g g.knots); rw [← g.eval_zero]; exact invKnots_chainLt g g.sorted,
   invKnots_nonzero g g.nonzero⟩

theorem sumJumpsGt_invKnots (g : PAHomeo) (ks : List (Dyad × Int)) (x : Dyad) :
    sumJumpsGt (invKnots g ks) (g.eval x) = - sumJumpsGt ks x := by
  induction ks with
  | nil => simp [invKnots, sumJumpsGt]
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    change sumJumpsGt ((g.eval xk, -jk) :: invKnots g rest) (g.eval x) = - sumJumpsGt ((xk, jk) :: rest) x
    simp only [sumJumpsGt, g.eval_lt_iff]
    by_cases h : x < xk <;> simp only [h, ite_true, ite_false] <;> rw [ih] <;> omega

theorem PAHomeo.rSlope_inv_eval (g : PAHomeo) (x : Dyad) :
    g.inv.rSlope (g.eval x) = - g.rSlope x := by
  unfold PAHomeo.rSlope PAHomeo.inv; rw [sumJumpsGt_invKnots]

theorem PAHomeo.a0_inv (g : PAHomeo) : g.inv.a0 = - g.a0 := by
  rw [← g.inv.rSlope_zero, ← g.eval_zero, g.rSlope_inv_eval, g.rSlope_zero]

theorem keys_of_chainLt {lo : Dyad} {ks : List (Dyad × Int)} (hs : ChainLt lo ks) :
    ChainLtKeys lo (ks.map Prod.fst) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨hs.1, ih hs.2⟩

theorem PAHomeo.inv_eval_cancel (g : PAHomeo) (x : Dyad) :
    g.inv.eval (g.eval x) = x := by
  by_cases hx : Dyad.zero ≤ x
  · apply eq_on_grid (fun t => g.inv.eval (g.eval t)) (fun t => t) Dyad.zero
      (g.knots.map Prod.fst) (keys_of_chainLt g.sorted) _ _ x hx
    · dsimp only; rw [g.eval_zero, g.inv.eval_zero]
    · intro a b _ hab hno
      dsimp only
      have hno_g : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1 :=
        fun p hp => hno p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hno_inv : ∀ q ∈ g.inv.knots, q.1 ≤ g.eval a ∨ g.eval b ≤ q.1 := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        rcases hno_g p hp with h1 | h2
        · exact Or.inl (g.eval_mono h1)
        · exact Or.inr (g.eval_mono h2)
      have hg := g.eval_interval_affine hab hno_g
      have hgi := g.inv.eval_interval_affine (g.eval_mono hab) hno_inv
      rw [g.rSlope_inv_eval, hg, Dyad.sub_add_cancel_left, Dyad.mulPow2_mulPow2] at hgi
      have h0 : -g.rSlope a + g.rSlope a = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp, ← hg] at hgi
      rw [hgi, Dyad.sub_add_cancel_left]
  · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx)
    have hgxle : g.eval x ≤ Dyad.zero := by rw [← g.eval_zero]; exact g.eval_mono hxle
    rw [g.inv.eval_nonpos hgxle, g.eval_nonpos hxle, g.a0_inv, Dyad.mulPow2_mulPow2]
    have h0 : -g.a0 + g.a0 = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp]

theorem PAHomeo.inv_inv (g : PAHomeo) : g.inv.inv = g := by
  apply PAHomeo.ext
  have hmap : ∀ ks : List (Dyad × Int), invKnots g.inv (invKnots g ks) = ks := by
    intro ks; induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      change (g.inv.eval (g.eval xk), -(-jk)) :: invKnots g.inv (invKnots g rest) = (xk, jk) :: rest
      rw [g.inv_eval_cancel, Int.neg_neg, ih]
  exact hmap g.knots

theorem PAHomeo.eval_inv_cancel (g : PAHomeo) (y : Dyad) :
    g.eval (g.inv.eval y) = y := by
  have h := g.inv.inv_eval_cancel y; rw [g.inv_inv] at h; exact h

def pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (h.inv.eval p.1, p.2))

theorem pullbackKnots_chainLt (h : PAHomeo) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (h.inv.eval lo) (pullbackKnots h ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨h.inv.eval_strictMono hs.1, ih hs.2⟩

theorem pullbackKnots_nonzero (h : PAHomeo) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (pullbackKnots h ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨hnz.1, ih hnz.2⟩

theorem lookupKnot_pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) (x : Dyad) :
    lookupKnot (pullbackKnots h ks) x = lookupKnot ks (h.eval x) := by
  induction ks with
  | nil => simp [pullbackKnots, lookupKnot]
  | cons p rest ih =>
    rcases p with ⟨yk, kk⟩
    change lookupKnot ((h.inv.eval yk, kk) :: pullbackKnots h rest) x = lookupKnot ((yk, kk) :: rest) (h.eval x)
    simp only [lookupKnot]
    have hiff : x = h.inv.eval yk ↔ h.eval x = yk :=
      ⟨fun heq => by rw [heq, h.eval_inv_cancel], fun heq => by rw [← heq, h.inv_eval_cancel]⟩
    by_cases hc : x = h.inv.eval yk
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun hy => hc (hiff.mpr hy)), ih]

theorem sumJumpsGt_pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) (x : Dyad) :
    sumJumpsGt (pullbackKnots h ks) x = sumJumpsGt ks (h.eval x) := by
  induction ks with
  | nil => simp [pullbackKnots, sumJumpsGt]
  | cons p rest ih =>
    rcases p with ⟨yk, kk⟩
    change sumJumpsGt ((h.inv.eval yk, kk) :: pullbackKnots h rest) x = sumJumpsGt ((yk, kk) :: rest) (h.eval x)
    simp only [sumJumpsGt]
    have hiff : x < h.inv.eval yk ↔ h.eval x < yk := by
      have h1 := h.eval_lt_iff x (h.inv.eval yk); rw [h.eval_inv_cancel] at h1; exact h1.symm
    by_cases hc : x < h.inv.eval yk
    · rw [if_pos hc, if_pos (hiff.mp hc), ih]
    · rw [if_neg hc, if_neg (fun hy => hc (hiff.mpr hy)), ih]

def PAHomeo.comp (g h : PAHomeo) : PAHomeo :=
  ⟨mergeKnots h.knots (pullbackKnots h g.knots),
   mergeKnots_chainLt h.sorted (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted),
   mergeKnots_nonzero h.nonzero (pullbackKnots_nonzero h g.nonzero)⟩

theorem PAHomeo.rSlope_comp (g h : PAHomeo) (x : Dyad) :
    (g.comp h).rSlope x = h.rSlope x + g.rSlope (h.eval x) := by
  unfold PAHomeo.rSlope PAHomeo.comp
  rw [sumJumpsGt_mergeKnots h.sorted
        (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted) x,
      sumJumpsGt_pullbackKnots]
  omega

theorem PAHomeo.a0_comp (g h : PAHomeo) : (g.comp h).a0 = g.a0 + h.a0 := by
  rw [← (g.comp h).rSlope_zero, rSlope_comp, h.eval_zero, h.rSlope_zero, g.rSlope_zero]; omega

def unionKeys : List Dyad → List Dyad → List Dyad
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionKeys xs (y :: ys)
    else if y < x then y :: unionKeys (x :: xs) ys
    else x :: unionKeys xs ys
termination_by xs ys => xs.length + ys.length

theorem unionKeys_chainLt {lo : Dyad} {xs ys : List Dyad}
    (hxs : ChainLtKeys lo xs) (hys : ChainLtKeys lo ys) :
    ChainLtKeys lo (unionKeys xs ys) := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List Dyad),
      xs.length + ys.length = n → ChainLtKeys lo xs → ChainLtKeys lo ys →
      ChainLtKeys lo (unionKeys xs ys) := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hys
      cases xs with
      | nil => simpa [unionKeys] using hys
      | cons x xs' =>
        cases ys with
        | nil => simpa [unionKeys] using hxs
        | cons y ys' =>
          unfold unionKeys
          by_cases hxy : x < y
          · rw [if_pos hxy]
            exact ⟨hxs.1, ih (xs'.length + (y :: ys').length) (by simp at hn ⊢; omega)
              x xs' (y :: ys') rfl hxs.2 ⟨hxy, hys.2⟩⟩
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              exact ⟨hys.1, ih ((x :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y (x :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2⟩
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              exact ⟨hxs.1, ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                x xs' ys' rfl hxs.2 (heq ▸ hys.2)⟩
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hys

theorem mem_unionKeys_left (xs ys : List Dyad) {z : Dyad} (hz : z ∈ xs) :
    z ∈ unionKeys xs ys := by
  have hmain : ∀ n (xs ys : List Dyad), xs.length + ys.length = n → z ∈ xs → z ∈ unionKeys xs ys := by
    intro n; induction n using natStrongInd with
    | step n ih =>
      intro xs ys hn hz
      cases xs with
      | nil => cases hz
      | cons x xs' =>
        cases ys with
        | nil => simpa [unionKeys] using hz
        | cons y ys' =>
          unfold unionKeys
          by_cases hxy : x < y
          · rw [if_pos hxy]
            rcases List.mem_cons.mp hz with rfl | htl
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih (xs'.length + (y :: ys').length) (by simp at hn ⊢; omega)
                xs' (y :: ys') rfl htl)
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              exact List.mem_cons_of_mem _ (ih ((x :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                (x :: xs') ys' rfl hz)
            · rw [if_neg hyx]
              rcases List.mem_cons.mp hz with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                  xs' ys' rfl htl)
  exact hmain (xs.length + ys.length) xs ys rfl hz

theorem mem_unionKeys_right (xs ys : List Dyad) {z : Dyad} (hz : z ∈ ys) :
    z ∈ unionKeys xs ys := by
  have hmain : ∀ n (xs ys : List Dyad), xs.length + ys.length = n → z ∈ ys → z ∈ unionKeys xs ys := by
    intro n; induction n using natStrongInd with
    | step n ih =>
      intro xs ys hn hz
      cases xs with
      | nil => simpa [unionKeys] using hz
      | cons x xs' =>
        cases ys with
        | nil => cases hz
        | cons y ys' =>
          unfold unionKeys
          by_cases hxy : x < y
          · rw [if_pos hxy]
            exact List.mem_cons_of_mem _ (ih (xs'.length + (y :: ys').length) (by simp at hn ⊢; omega)
              xs' (y :: ys') rfl hz)
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              rcases List.mem_cons.mp hz with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih ((x :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                  (x :: xs') ys' rfl htl)
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              rcases List.mem_cons.mp hz with rfl | htl
              · rw [heq]; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                  xs' ys' rfl htl)
  exact hmain (xs.length + ys.length) xs ys rfl hz

theorem PAHomeo.comp_eval (g h : PAHomeo) (x : Dyad) :
    (g.comp h).eval x = g.eval (h.eval x) := by
  by_cases hx : Dyad.zero ≤ x
  · let ks1 := h.knots.map Prod.fst
    let ks2 := (pullbackKnots h g.knots).map Prod.fst
    let P := unionKeys ks1 ks2
    have hP : ChainLtKeys Dyad.zero P :=
      unionKeys_chainLt (keys_of_chainLt h.sorted)
        (keys_of_chainLt (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted))
    apply eq_on_grid (fun t => (g.comp h).eval t) (fun t => g.eval (h.eval t))
      Dyad.zero P hP _ _ x hx
    · dsimp only; rw [(g.comp h).eval_zero, h.eval_zero, g.eval_zero]
    · intro a b _ hab hno
      dsimp only
      have hno_h : ∀ p ∈ h.knots, p.1 ≤ a ∨ b ≤ p.1 := fun p hp =>
        hno p.1 (mem_unionKeys_left ks1 ks2 (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hno_g : ∀ q ∈ g.knots, q.1 ≤ h.eval a ∨ h.eval b ≤ q.1 := by
        intro q hq
        have hmem : h.inv.eval q.1 ∈ ks2 :=
          List.mem_map.mpr ⟨(h.inv.eval q.1, q.2), List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩
        rcases hno (h.inv.eval q.1) (mem_unionKeys_right ks1 ks2 hmem) with h1 | h2
        · have h1' := h.eval_mono h1; rw [h.eval_inv_cancel] at h1'; exact Or.inl h1'
        · have h2' := h.eval_mono h2; rw [h.eval_inv_cancel] at h2'; exact Or.inr h2'
      have hno_gh : ∀ p ∈ (g.comp h).knots, p.1 ≤ a ∨ b ≤ p.1 := by
        intro p hp
        rcases mem_mergeKnots_keys h.sorted
          (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted)
          hp (g.comp h).nonzero with h1 | h2
        · exact hno p.1 (mem_unionKeys_left ks1 ks2 h1)
        · exact hno p.1 (mem_unionKeys_right ks1 ks2 h2)
      have hh := h.eval_interval_affine hab hno_h
      have hg := g.eval_interval_affine (h.eval_mono hab) hno_g
      have hgh := (g.comp h).eval_interval_affine hab hno_gh
      rw [hgh, Dyad.sub_add_cancel_left, hg, Dyad.sub_add_cancel_left,
          hh, Dyad.sub_add_cancel_left, Dyad.mulPow2_mulPow2, rSlope_comp, Int.add_comm]
  · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx)
    have hhxle : h.eval x ≤ Dyad.zero := by rw [← h.eval_zero]; exact h.eval_mono hxle
    rw [(g.comp h).eval_nonpos hxle, g.eval_nonpos hhxle, h.eval_nonpos hxle,
        Dyad.mulPow2_mulPow2, a0_comp]

theorem PAHomeo.ext_eval {g h : PAHomeo}
    (heq : ∀ x, Dyad.zero ≤ x → g.eval x = h.eval x) : g = h := by
  have hrSlope_eq : ∀ x, Dyad.zero ≤ x → g.rSlope x = h.rSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hrg⟩ := g.eval_right_deriv x
    obtain ⟨δh, hδh, hrh⟩ := h.eval_right_deriv x
    let δ := if δg ≤ δh then δg else δh
    have hδpos : Dyad.zero < δ := by by_cases hc : δg ≤ δh <;> simp [δ, hc, hδg, hδh]
    have hδg_le : δ ≤ δg := by
      by_cases hc : δg ≤ δh; simp [δ, hc, Dyad.le_refl]
      simp [δ, hc]; exact Dyad.le_of_lt (Dyad.not_le.mp hc)
    have hδh_le : δ ≤ δh := by
      by_cases hc : δg ≤ δh; simp [δ, hc]; simp [δ, hc, Dyad.le_refl]
    let t := x + δ
    have hxt : x ≤ t := by
      have h1 := Dyad.add_le_add_left x (Dyad.le_of_lt hδpos); rw [Dyad.add_zero] at h1; exact h1
    have h1 := hrg t hxt (Dyad.add_le_add_left x hδg_le)
    have h2 := hrh t hxt (Dyad.add_le_add_left x hδh_le)
    rw [heq t (Dyad.le_trans hx hxt), heq x hx] at h1
    have h3 : Dyad.mulPow2 (g.rSlope x) (t - x) = Dyad.mulPow2 (h.rSlope x) (t - x) :=
      Dyad.add_left_cancel (h1.symm.trans h2)
    have htx : t - x = δ := Dyad.sub_add_cancel_left x δ
    rw [htx] at h3
    exact Dyad.mulPow2_exp_inj hδpos h3
  have hlSlope_eq : ∀ x, Dyad.zero < x → g.lSlope x = h.lSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hδgx, hlg⟩ := g.eval_left_deriv hx
    obtain ⟨δh, hδh, hδhx, hlh⟩ := h.eval_left_deriv hx
    let δ := if δg ≤ δh then δg else δh
    have hδpos : Dyad.zero < δ := by by_cases hc : δg ≤ δh <;> simp [δ, hc, hδg, hδh]
    have hδg_le : δ ≤ δg := by
      by_cases hc : δg ≤ δh; simp [δ, hc, Dyad.le_refl]
      simp [δ, hc]; exact Dyad.le_of_lt (Dyad.not_le.mp hc)
    have hδh_le : δ ≤ δh := by
      by_cases hc : δg ≤ δh; simp [δ, hc]; simp [δ, hc, Dyad.le_refl]
    have hδx : δ ≤ x := Dyad.le_trans hδg_le hδgx
    let t := x - δ
    have ht0 : Dyad.zero ≤ t := (Dyad.sub_nonneg_iff δ x).mpr hδx
    have htx : t ≤ x := by
      have h1 := Dyad.add_le_add_left x (show -δ ≤ Dyad.zero by
        have h2 := Dyad.add_le_add_right (-δ) (Dyad.le_of_lt hδpos)
        rw [Dyad.zero_add, Dyad.add_neg_self] at h2; exact h2)
      rw [Dyad.add_zero] at h1; exact h1
    have hneg_le : ∀ u v : Dyad, u ≤ v → -v ≤ -u := by
      intro u v huv
      have h1 := Dyad.add_le_add_right (-u) (Dyad.add_le_add_left (-v) huv)
      rw [Dyad.add_assoc (-v) u (-u), Dyad.add_neg_self, Dyad.add_zero,
          Dyad.neg_add_self, Dyad.zero_add] at h1; exact h1
    have h1 := hlg t (Dyad.add_le_add_left x (hneg_le δ δg hδg_le)) htx
    have h2 := hlh t (Dyad.add_le_add_left x (hneg_le δ δh hδh_le)) htx
    rw [heq x (Dyad.le_of_lt hx), heq t ht0] at h1
    have h3 : Dyad.mulPow2 (g.lSlope x) (x - t) = Dyad.mulPow2 (h.lSlope x) (x - t) :=
      Dyad.add_left_cancel (h1.symm.trans h2)
    have hxt : x - t = δ := by simp only [t]; rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
    rw [hxt] at h3
    exact Dyad.mulPow2_exp_inj hδpos h3
  apply PAHomeo.ext
  apply knots_ext_lookup g.sorted g.nonzero h.sorted h.nonzero
  intro q
  by_cases hq : Dyad.zero < q
  · have h1 := sumJumpsGe_sub_Gt g.sorted q
    have h2 := sumJumpsGe_sub_Gt h.sorted q
    have hr := hrSlope_eq q (Dyad.le_of_lt hq)
    have hl := hlSlope_eq q hq
    unfold PAHomeo.rSlope at hr; unfold PAHomeo.lSlope at hl; omega
  · have hle : q ≤ Dyad.zero := Dyad.not_lt.mp hq
    rw [lookupKnot_of_le_lo g.sorted hle, lookupKnot_of_le_lo h.sorted hle]

theorem PAHomeo.comp_assoc (f g h : PAHomeo) : (f.comp g).comp h = f.comp (g.comp h) :=
  PAHomeo.ext_eval (fun x _ => by simp [PAHomeo.comp_eval])

theorem PAHomeo.id_comp (g : PAHomeo) : PAHomeo.id.comp g = g :=
  PAHomeo.ext_eval (fun x _ => by rw [PAHomeo.comp_eval, PAHomeo.eval_id])

theorem PAHomeo.comp_id (g : PAHomeo) : g.comp PAHomeo.id = g :=
  PAHomeo.ext_eval (fun x _ => by rw [PAHomeo.comp_eval, PAHomeo.eval_id])

theorem PAHomeo.inv_comp (g : PAHomeo) : g.inv.comp g = PAHomeo.id :=
  PAHomeo.ext_eval (fun x _ => by rw [PAHomeo.comp_eval, g.inv_eval_cancel, PAHomeo.eval_id])

theorem PAHomeo.comp_inv (g : PAHomeo) : g.comp g.inv = PAHomeo.id :=
  PAHomeo.ext_eval (fun x _ => by rw [PAHomeo.comp_eval, g.eval_inv_cancel, PAHomeo.eval_id])

theorem PAHomeo.comp_inv_rev (g h : PAHomeo) : (g.comp h).inv = h.inv.comp g.inv := by
  apply PAHomeo.ext_eval
  intro x _
  have h1 : (g.comp h).eval ((g.comp h).inv.eval x) = x := (g.comp h).eval_inv_cancel x
  have h2 : (g.comp h).eval ((h.inv.comp g.inv).eval x) = x := by
    rw [PAHomeo.comp_eval, PAHomeo.comp_eval, h.eval_inv_cancel, g.eval_inv_cancel]
  exact (g.comp h).eval_injective (h1.trans h2.symm)

theorem PAHomeo.tailShift_id : PAHomeo.id.tailShift = Dyad.zero := by decide

theorem PAHomeo.tailShift_comp (g h : PAHomeo) :
    (g.comp h).tailShift = g.tailShift + h.tailShift := by
  let M1 := if (g.comp h).maxKnot ≤ h.maxKnot then h.maxKnot else (g.comp h).maxKnot
  let M2 := g.maxKnot - h.tailShift
  let M := if M1 ≤ M2 then M2 else M1
  have hM1_gh : (g.comp h).maxKnot ≤ M1 := by
    by_cases c : (g.comp h).maxKnot ≤ h.maxKnot <;> simp [M1, c, Dyad.le_refl]
  have hM1_h : h.maxKnot ≤ M1 := by
    by_cases c : (g.comp h).maxKnot ≤ h.maxKnot
    · simp [M1, c, Dyad.le_refl]
    · simp [M1, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have hM_M1 : M1 ≤ M := by by_cases c : M1 ≤ M2 <;> simp [M, c, Dyad.le_refl]
  have hM_M2 : M2 ≤ M := by
    by_cases c : M1 ≤ M2
    · simp [M, c, Dyad.le_refl]
    · simp [M, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have hgh := (g.comp h).eval_tail (Dyad.le_trans hM1_gh hM_M1)
  have hh := h.eval_tail (Dyad.le_trans hM1_h hM_M1)
  have hM_g : g.maxKnot ≤ h.eval M := by
    rw [hh]
    have h1 := Dyad.add_le_add_right h.tailShift hM_M2
    have h2 : M2 + h.tailShift = g.maxKnot := by
      simp only [M2]; rw [Dyad.add_comm, Dyad.add_sub_cancel]
    rw [h2] at h1; exact h1
  have hg := g.eval_tail hM_g
  have hev := PAHomeo.comp_eval g h M
  rw [hgh, hg, hh, Dyad.add_assoc, Dyad.add_comm h.tailShift g.tailShift] at hev
  exact Dyad.add_left_cancel hev

theorem PAHomeo.tailShift_inv (g : PAHomeo) : g.inv.tailShift = - g.tailShift := by
  have h := PAHomeo.tailShift_comp g g.inv
  rw [g.comp_inv, PAHomeo.tailShift_id] at h
  have h2 : (-g.tailShift) + Dyad.zero = (-g.tailShift) + (g.tailShift + g.inv.tailShift) := by rw [h]
  rw [Dyad.add_zero, ← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add] at h2
  exact h2.symm

theorem PAHomeo.tailShift_of_eventually_add (g : PAHomeo) (M b : Dyad)
    (h : ∀ x, M ≤ x → g.eval x = x + b) : g.tailShift = b := by
  let K := if g.maxKnot ≤ M then M else g.maxKnot
  have h1 : g.maxKnot ≤ K := by by_cases c : g.maxKnot ≤ M <;> simp [K, c, Dyad.le_refl]
  have h2 : M ≤ K := by
    by_cases c : g.maxKnot ≤ M
    · simp [K, c, Dyad.le_refl]
    · simp [K, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have ht := g.eval_tail h1
  have hb := h K h2
  exact Dyad.add_left_cancel (ht.symm.trans hb)

theorem PAHomeo.isIntegerTail_id : PAHomeo.id.IsIntegerTail := rfl

theorem PAHomeo.isIntegerTail_comp {g h : PAHomeo}
    (hg : g.IsIntegerTail) (hh : h.IsIntegerTail) : (g.comp h).IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail at *
  rw [PAHomeo.tailShift_comp]
  have heq : g.tailShift + h.tailShift = Dyad.ofInt (g.tailShift.num + h.tailShift.num) := by
    apply Dyad.ext_val
    have hsp := Dyad.add_spec g.tailShift h.tailShift
    simp [hg, hh, Dyad.ofInt] at hsp ⊢; exact hsp
  rw [heq]; rfl

theorem PAHomeo.isIntegerTail_inv {g : PAHomeo} (hg : g.IsIntegerTail) :
    g.inv.IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail at *
  rw [PAHomeo.tailShift_inv, Dyad.neg_exp]; exact hg

theorem PAHomeo.tailShift_eq_ofInt {g : PAHomeo} (hg : g.IsIntegerTail) :
    g.tailShift = Dyad.ofInt g.tailShift.num :=
  Dyad.ext rfl hg

/-- Standard Brown–Geoghegan Thompson-`F` generator `x_m` on `[0, ∞)`. -/
def genX (m : Nat) : PAHomeo :=
  match m with
  | 0 => ⟨[(Dyad.ofNat 1, -1)], ⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩
  | k + 1 =>
    ⟨[(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)],
     ⟨by change (0 : Int) * pow2 0 < ((k + 1 : Nat) : Int) * pow2 0; simp,
      ⟨by change ((k + 1 : Nat) : Int) * pow2 0 < ((k + 2 : Nat) : Int) * pow2 0; simp, trivial⟩⟩,
     ⟨by decide, ⟨by decide, trivial⟩⟩⟩

def genXInv (m : Nat) : PAHomeo := (genX m).inv

theorem genX_a0 (m : Nat) : (genX m).a0 = if m = 0 then 1 else 0 := by
  cases m <;> simp [genX, PAHomeo.a0, sumJumps]

theorem genX_eval (m : Nat) {x : Dyad} (hx : Dyad.zero ≤ x) :
    (genX m).eval x =
      if x ≤ Dyad.ofNat m then x
      else if x ≤ Dyad.ofNat (m + 1) then
        Dyad.ofNat m + Dyad.mulPow2 1 (x - Dyad.ofNat m)
      else
        x + Dyad.one := by
  cases m with
  | zero =>
    have ha0 : (genX 0).a0 = 1 := rfl
    have hkn : (genX 0).knots = [(Dyad.ofNat 1, -1)] := rfl
    unfold PAHomeo.eval; rw [ha0, hkn]; unfold evalFrom
    have h0 : Dyad.ofNat 0 = Dyad.zero := rfl
    rw [h0]
    by_cases hx0 : x ≤ Dyad.zero
    · have hxeq := Dyad.le_antisymm hx0 hx; subst hxeq
      have h01 : Dyad.zero ≤ Dyad.ofNat 1 := by decide
      rw [if_pos h01, if_pos (Dyad.le_refl Dyad.zero), Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]
    · rw [if_neg hx0]
      by_cases hx1 : x ≤ Dyad.ofNat 1
      · rw [if_pos hx1, if_pos hx1]
      · rw [if_neg hx1, if_neg hx1]
        have h10 : Dyad.ofNat 1 - Dyad.zero = Dyad.ofNat 1 := Dyad.sub_zero _
        have hm1 : Dyad.mulPow2 1 (Dyad.ofNat 1) = Dyad.ofNat 2 := Dyad.mulPow2_one_ofNat 1
        have h0s : (1 : Int) + -1 = 0 := by omega
        rw [h10, Dyad.zero_add, hm1, h0s]; unfold evalFrom; rw [Dyad.mulPow2_zero_exp]
        have h2 : Dyad.ofNat 2 = Dyad.ofNat 1 + Dyad.one := by decide
        rw [h2, Dyad.add_comm (Dyad.ofNat 1) Dyad.one, Dyad.add_assoc, Dyad.add_sub_cancel, Dyad.add_comm]
  | succ k =>
    have ha0 : (genX (k + 1)).a0 = 0 := by simp [genX, PAHomeo.a0, sumJumps]
    have hkn : (genX (k + 1)).knots = [(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)] := rfl
    unfold PAHomeo.eval; rw [ha0, hkn]; unfold evalFrom
    by_cases hxk : x ≤ Dyad.ofNat (k + 1)
    · rw [if_pos hxk, if_pos hxk, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add]
    · rw [if_neg hxk, if_neg hxk]
      have hstep1 : Dyad.zero + Dyad.mulPow2 0 (Dyad.ofNat (k + 1) - Dyad.zero) = Dyad.ofNat (k + 1) := by
        rw [Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add]
      have hs1 : (0 : Int) + 1 = 1 := by omega
      rw [hstep1, hs1]; unfold evalFrom
      by_cases hxk2 : x ≤ Dyad.ofNat (k + 2)
      · rw [if_pos hxk2, if_pos hxk2]
      · rw [if_neg hxk2, if_neg hxk2]
        have hd : Dyad.ofNat (k + 2) - Dyad.ofNat (k + 1) = Dyad.ofNat 1 := by
          rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofNat, Dyad.ofInt]; omega
        have hm2 : Dyad.mulPow2 1 (Dyad.ofNat 1) = Dyad.ofNat 2 := Dyad.mulPow2_one_ofNat 1
        have hadd : Dyad.ofNat (k + 1) + Dyad.ofNat 2 = Dyad.ofNat (k + 3) := Dyad.ofNat_add_ofNat _ _
        have hs2 : (1 : Int) + -1 = 0 := by omega
        rw [hd, hm2, hadd, hs2]; unfold evalFrom; rw [Dyad.mulPow2_zero_exp]
        have h32 : Dyad.ofNat (k + 3) = Dyad.ofNat (k + 2) + Dyad.one :=
          (Dyad.ofNat_add_ofNat (k + 2) 1).symm
        rw [h32, Dyad.add_comm (Dyad.ofNat (k + 2)) Dyad.one, Dyad.add_assoc,
            Dyad.add_sub_cancel, Dyad.add_comm]

theorem genX_tailShift (m : Nat) : (genX m).tailShift = Dyad.one := by
  apply PAHomeo.tailShift_of_eventually_add (genX m) (Dyad.ofNat (m + 2)) Dyad.one
  intro x hx
  have hx0 : Dyad.zero ≤ x := Dyad.le_trans ((Dyad.ofNat_le_iff 0 (m + 2)).mpr (Nat.zero_le _)) hx
  have h1 : ¬ (x ≤ Dyad.ofNat m) :=
    Dyad.not_le.mpr (Dyad.lt_of_lt_of_le ((Dyad.ofNat_lt_iff m (m + 2)).mpr (by omega)) hx)
  have h2 : ¬ (x ≤ Dyad.ofNat (m + 1)) :=
    Dyad.not_le.mpr (Dyad.lt_of_lt_of_le ((Dyad.ofNat_lt_iff (m + 1) (m + 2)).mpr (by omega)) hx)
  rw [genX_eval m hx0, if_neg h1, if_neg h2]

theorem genX_isIntegerTail (m : Nat) : (genX m).IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail; rw [genX_tailShift]; rfl

theorem genXInv_isIntegerTail (m : Nat) : (genXInv m).IsIntegerTail :=
  PAHomeo.isIntegerTail_inv (genX_isIntegerTail m)

/-- Group commutator `[a, b] = a ∘ b ∘ a⁻¹ ∘ b⁻¹` in `PAHomeo`. -/
def PAHomeo.commutator (a b : PAHomeo) : PAHomeo :=
  (a.comp b).comp (a.inv.comp b.inv)

/-- Derived (commutator) subgroup `[F, F]` of Thompson's group `F` (`IsIntegerTail`). -/
inductive InDerivedSubgroup : PAHomeo → Prop where
  | id : InDerivedSubgroup PAHomeo.id
  | comm {a b : PAHomeo} : a.IsIntegerTail → b.IsIntegerTail →
      InDerivedSubgroup (PAHomeo.commutator a b)
  | comp {g h : PAHomeo} : InDerivedSubgroup g → InDerivedSubgroup h → InDerivedSubgroup (g.comp h)
  | inv {g : PAHomeo} : InDerivedSubgroup g → InDerivedSubgroup g.inv

theorem inDerivedSubgroup_isIntegerTail {g : PAHomeo} (hg : InDerivedSubgroup g) :
    g.IsIntegerTail := by
  induction hg with
  | id => exact PAHomeo.isIntegerTail_id
  | comm ha hb =>
    unfold PAHomeo.commutator
    exact PAHomeo.isIntegerTail_comp (PAHomeo.isIntegerTail_comp ha hb)
      (PAHomeo.isIntegerTail_comp (PAHomeo.isIntegerTail_inv ha) (PAHomeo.isIntegerTail_inv hb))
  | comp _ _ iha ihb => exact PAHomeo.isIntegerTail_comp iha ihb
  | inv _ ih => exact PAHomeo.isIntegerTail_inv ih

/-- Normality of `[F, F]` in `F`: `a ∘ c ∘ a⁻¹ = [a, c] ∘ c ∈ [F, F]`. -/
theorem inDerivedSubgroup_conj {a c : PAHomeo} (ha : a.IsIntegerTail) (hc : InDerivedSubgroup c) :
    InDerivedSubgroup (a.comp (c.comp a.inv)) := by
  have heq : a.comp (c.comp a.inv) = (PAHomeo.commutator a c).comp c := by
    unfold PAHomeo.commutator
    rw [PAHomeo.comp_assoc (a.comp c), PAHomeo.comp_assoc a.inv, PAHomeo.inv_comp,
        PAHomeo.comp_id, PAHomeo.comp_assoc]
  rw [heq]
  exact InDerivedSubgroup.comp (InDerivedSubgroup.comm ha (inDerivedSubgroup_isIntegerTail hc)) hc

/-- Concrete commutator `comm01 = [x_0, x_1] ∈ [F, F]`. -/
def comm01 : PAHomeo := PAHomeo.commutator (genX 0) (genX 1)

theorem comm01_in_derived : InDerivedSubgroup comm01 :=
  InDerivedSubgroup.comm (genX_isIntegerTail 0) (genX_isIntegerTail 1)

theorem comm01_isIntegerTail : comm01.IsIntegerTail :=
  inDerivedSubgroup_isIntegerTail comm01_in_derived

/-! ### Log-Slope 1-Cocycle `J`, Breakpoint Count `B`, and Variation `V` -/

def J (g : PAHomeo) (x : Dyad) : Int := g.rSlope x - g.lSlope x

theorem J_eq_lookup (g : PAHomeo) (x : Dyad) : J g x = lookupKnot g.knots x := by
  unfold J PAHomeo.rSlope PAHomeo.lSlope
  have h := sumJumpsGe_sub_Gt g.sorted x; omega

theorem J_of_nonpos (g : PAHomeo) {x : Dyad} (hx : x ≤ Dyad.zero) : J g x = 0 := by
  rw [J_eq_lookup]; exact lookupKnot_of_le_lo g.sorted hx

theorem J_id (x : Dyad) : J PAHomeo.id x = 0 := by rw [J_eq_lookup]; rfl

theorem J_comp (g h : PAHomeo) (x : Dyad) : J (g.comp h) x = J h x + J g (h.eval x) := by
  rw [J_eq_lookup, J_eq_lookup, J_eq_lookup]
  unfold PAHomeo.comp
  rw [lookupKnot_mergeKnots h.sorted
        (by change ChainLt Dyad.zero (pullbackKnots h g.knots)
            rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted) x,
      lookupKnot_pullbackKnots]

theorem J_inv (g : PAHomeo) (x : Dyad) : J g.inv x = - J g (g.inv.eval x) := by
  have h := J_comp g g.inv x; rw [g.comp_inv, J_id] at h; omega

def B (g : PAHomeo) : Nat := g.knots.length
def V (g : PAHomeo) : Nat := sumAbsJumps g.knots

theorem a0_natAbs_le_V (g : PAHomeo) : g.a0.natAbs ≤ V g := by
  unfold PAHomeo.a0 V
  have haux : ∀ ks : List (Dyad × Int), (sumJumps ks).natAbs ≤ sumAbsJumps ks := by
    intro ks; induction ks with
    | nil => simp [sumJumps, sumAbsJumps]
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      simp only [sumJumps, sumAbsJumps]; omega
  have hneg : (-sumJumps g.knots).natAbs = (sumJumps g.knots).natAbs := by omega
  rw [hneg]; exact haux g.knots

/-! ### Bundled Thompson's Group `F` (`ThompsonF := { g : PAHomeo // g.IsIntegerTail }`) -/

/-- Exact Thompson's group `F` realized as piecewise-dyadic-affine homeomorphisms of `[0, ∞)`
    with integer asymptotic tail shift `sh_∞(g) ∈ ℤ`. -/
structure ThompsonF where
  val : PAHomeo
  isIntTail : val.IsIntegerTail

theorem ThompsonF.ext {g h : ThompsonF} (hval : g.val = h.val) : g = h := by
  cases g; cases h; simp at hval; subst hval; rfl

def ThompsonF.id : ThompsonF := ⟨PAHomeo.id, PAHomeo.isIntegerTail_id⟩
def ThompsonF.comp (g h : ThompsonF) : ThompsonF :=
  ⟨g.val.comp h.val, PAHomeo.isIntegerTail_comp g.isIntTail h.isIntTail⟩
def ThompsonF.inv (g : ThompsonF) : ThompsonF :=
  ⟨g.val.inv, PAHomeo.isIntegerTail_inv g.isIntTail⟩

/-- Integer asymptotic shift `sh_∞ : F → ℤ`. -/
def ThompsonF.shInf (g : ThompsonF) : Int := g.val.tailShift.num

/-- Initial log-slope `a_0 : F → ℤ`. -/
def ThompsonF.a0 (g : ThompsonF) : Int := g.val.a0

theorem ThompsonF.tailShift_eq (g : ThompsonF) : g.val.tailShift = Dyad.ofInt g.shInf :=
  Dyad.ext rfl g.isIntTail

theorem ThompsonF.comp_assoc (f g h : ThompsonF) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  ThompsonF.ext (PAHomeo.comp_assoc f.val g.val h.val)

theorem ThompsonF.id_comp (g : ThompsonF) : ThompsonF.id.comp g = g :=
  ThompsonF.ext (PAHomeo.id_comp g.val)

theorem ThompsonF.comp_id (g : ThompsonF) : g.comp ThompsonF.id = g :=
  ThompsonF.ext (PAHomeo.comp_id g.val)

theorem ThompsonF.inv_comp (g : ThompsonF) : g.inv.comp g = ThompsonF.id :=
  ThompsonF.ext (PAHomeo.inv_comp g.val)

theorem ThompsonF.comp_inv (g : ThompsonF) : g.comp g.inv = ThompsonF.id :=
  ThompsonF.ext (PAHomeo.comp_inv g.val)

theorem ThompsonF.comp_inv_rev (g h : ThompsonF) : (g.comp h).inv = h.inv.comp g.inv :=
  ThompsonF.ext (PAHomeo.comp_inv_rev g.val h.val)

theorem ThompsonF.shInf_id : ThompsonF.id.shInf = 0 := by decide

theorem ThompsonF.shInf_comp (g h : ThompsonF) :
    (g.comp h).shInf = g.shInf + h.shInf := by
  have h1 := (g.comp h).tailShift_eq
  have h2 := PAHomeo.tailShift_comp g.val h.val
  rw [g.tailShift_eq, h.tailShift_eq, Dyad.ofInt_add] at h2
  have h3 := h1.symm.trans h2
  exact congrArg Dyad.num h3

theorem ThompsonF.shInf_inv (g : ThompsonF) : g.inv.shInf = - g.shInf := by
  have h := ThompsonF.shInf_comp g g.inv
  rw [ThompsonF.comp_inv, ThompsonF.shInf_id] at h; omega

theorem ThompsonF.a0_comp (g h : ThompsonF) : (g.comp h).a0 = g.a0 + h.a0 :=
  PAHomeo.a0_comp g.val h.val

theorem ThompsonF.a0_inv (g : ThompsonF) : g.inv.a0 = - g.a0 :=
  PAHomeo.a0_inv g.val

def ThompsonF.genX (m : Nat) : ThompsonF :=
  ⟨S8S10.StabilizerProductAndAnnCosetGeometry.genX m, genX_isIntegerTail m⟩

/-! ### Constructive Universal Grid Builder `PAHomeo.ofGrid` -/

/-- Insert a key into a strictly increasing coordinate list (deduplicating equals). -/
def insertKey (x : Dyad) : List Dyad → List Dyad
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: insertKey x ys
    else y :: ys

theorem insertKey_chainLt {lo x : Dyad} {xs : List Dyad}
    (hx : lo < x) (hxs : ChainLtKeys lo xs) : ChainLtKeys lo (insertKey x xs) := by
  induction xs generalizing lo with
  | nil => exact ⟨hx, trivial⟩
  | cons y ys ih =>
    unfold insertKey
    by_cases hxy : x < y
    · rw [if_pos hxy]; exact ⟨hx, hxy, hxs.2⟩
    · rw [if_neg hxy]
      by_cases hyx : y < x
      · rw [if_pos hyx]; exact ⟨hxs.1, ih hyx hxs.2⟩
      · rw [if_neg hyx]; exact hxs

theorem mem_insertKey_self (x : Dyad) (xs : List Dyad) : x ∈ insertKey x xs := by
  induction xs with
  | nil => exact List.mem_cons_self ..
  | cons y ys ih =>
    unfold insertKey
    by_cases hxy : x < y
    · rw [if_pos hxy]; exact List.mem_cons_self ..
    · rw [if_neg hxy]
      by_cases hyx : y < x
      · rw [if_pos hyx]; exact List.mem_cons_of_mem _ ih
      · rw [if_neg hyx]
        have heq : x = y := by
          rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
          · exact False.elim (hxy h1)
          · exact h2
          · exact False.elim (hyx h3)
        rw [heq]; exact List.mem_cons_self ..

theorem mem_insertKey_of_mem (x : Dyad) {xs : List Dyad} {z : Dyad} (hz : z ∈ xs) :
    z ∈ insertKey x xs := by
  induction xs with
  | nil => cases hz
  | cons y ys ih =>
    unfold insertKey
    by_cases hxy : x < y
    · rw [if_pos hxy]; exact List.mem_cons_of_mem _ hz
    · rw [if_neg hxy]
      by_cases hyx : y < x
      · rw [if_pos hyx]
        rcases List.mem_cons.mp hz with rfl | htl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih htl)
      · rw [if_neg hyx]; exact hz

/-- Sort & deduplicate a list of positive dyadic keys into a `ChainLtKeys Dyad.zero` grid. -/
def sortPosKeys : List Dyad → List Dyad
  | [] => []
  | x :: xs => if Dyad.zero < x then insertKey x (sortPosKeys xs) else sortPosKeys xs

theorem sortPosKeys_chainLt (xs : List Dyad) : ChainLtKeys Dyad.zero (sortPosKeys xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold sortPosKeys
    by_cases hx : Dyad.zero < x
    · rw [if_pos hx]; exact insertKey_chainLt hx ih
    · rw [if_neg hx]; exact ih

theorem mem_sortPosKeys_of_pos {xs : List Dyad} {x : Dyad} (hx : x ∈ xs) (hpos : Dyad.zero < x) :
    x ∈ sortPosKeys xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    unfold sortPosKeys
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [if_pos hpos]; exact mem_insertKey_self x _
    · by_cases hy : Dyad.zero < y
      · rw [if_pos hy]; exact mem_insertKey_of_mem y (ih htl)
      · rw [if_neg hy]; exact ih htl

/-- Build canonical nonzero knot list from a strictly sorted grid `P` and piece right-slopes
    `slopeOf : Dyad → Int` starting from `prevSlope`. -/
def knotsFromGrid (prevSlope : Int) (slopeOf : Dyad → Int) : List Dyad → List (Dyad × Int)
  | [] => []
  | p :: rest =>
    let nextS := slopeOf p
    let j := nextS - prevSlope
    if j = 0 then knotsFromGrid nextS slopeOf rest
    else (p, j) :: knotsFromGrid nextS slopeOf rest

/-- Final slope after walking grid `P`. -/
def lastSlopeFromGrid (prevSlope : Int) (slopeOf : Dyad → Int) : List Dyad → Int
  | [] => prevSlope
  | p :: rest => lastSlopeFromGrid (slopeOf p) slopeOf rest

theorem knotsFromGrid_chainLt {lo : Dyad} {P : List Dyad} (hP : ChainLtKeys lo P)
    (prevS : Int) (slopeOf : Dyad → Int) :
    ChainLt lo (knotsFromGrid prevS slopeOf P) := by
  induction P generalizing lo prevS with
  | nil => trivial
  | cons p rest ih =>
    unfold knotsFromGrid
    dsimp only
    by_cases h0 : slopeOf p - prevS = 0
    · rw [if_pos h0]; exact ChainLt.weaken hP.1 (ih hP.2 (slopeOf p))
    · rw [if_neg h0]; exact ⟨hP.1, ih hP.2 (slopeOf p)⟩

theorem knotsFromGrid_nonzero (prevS : Int) (slopeOf : Dyad → Int) (P : List Dyad) :
    AllNonzeroJumps (knotsFromGrid prevS slopeOf P) := by
  induction P generalizing prevS with
  | nil => trivial
  | cons p rest ih =>
    unfold knotsFromGrid; dsimp only
    by_cases h0 : slopeOf p - prevS = 0
    · rw [if_pos h0]; exact ih (slopeOf p)
    · rw [if_neg h0]; exact ⟨h0, ih (slopeOf p)⟩

theorem knotsFromGrid_mem_keys (prevS : Int) (slopeOf : Dyad → Int) (P : List Dyad)
    {q : Dyad × Int} (hq : q ∈ knotsFromGrid prevS slopeOf P) : q.1 ∈ P := by
  induction P generalizing prevS with
  | nil => cases hq
  | cons p rest ih =>
    unfold knotsFromGrid at hq; dsimp only at hq
    by_cases h0 : slopeOf p - prevS = 0
    · rw [if_pos h0] at hq; exact List.mem_cons_of_mem _ (ih (slopeOf p) hq)
    · rw [if_neg h0] at hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (slopeOf p) htl)

theorem sumJumps_knotsFromGrid (prevS : Int) (slopeOf : Dyad → Int) (P : List Dyad) :
    sumJumps (knotsFromGrid prevS slopeOf P) = lastSlopeFromGrid prevS slopeOf P - prevS := by
  induction P generalizing prevS with
  | nil => simp [knotsFromGrid, sumJumps, lastSlopeFromGrid]
  | cons p rest ih =>
    unfold knotsFromGrid lastSlopeFromGrid; dsimp only
    by_cases h0 : slopeOf p - prevS = 0
    · rw [if_pos h0, ih (slopeOf p)]; omega
    · rw [if_neg h0]; simp only [sumJumps, ih (slopeOf p)]; omega

/-- Active slope of `knotsFromGrid` at any `a ≥ lo` (namely `slopeOf` of the largest grid
    point `≤ a`, or `prevS` if `a < head P`). -/
def activeSlopeFromGrid (prevS : Int) (slopeOf : Dyad → Int) : List Dyad → Dyad → Int
  | [], _ => prevS
  | p :: rest, a => if p ≤ a then activeSlopeFromGrid (slopeOf p) slopeOf rest a else prevS

theorem sumJumpsGt_knotsFromGrid {lo : Dyad} {P : List Dyad} (hP : ChainLtKeys lo P)
    (prevS : Int) (slopeOf : Dyad → Int) (a : Dyad) :
    sumJumpsGt (knotsFromGrid prevS slopeOf P) a =
      lastSlopeFromGrid prevS slopeOf P - activeSlopeFromGrid prevS slopeOf P a := by
  induction P generalizing lo prevS with
  | nil => simp [knotsFromGrid, sumJumpsGt, lastSlopeFromGrid, activeSlopeFromGrid]
  | cons p rest ih =>
    unfold knotsFromGrid lastSlopeFromGrid activeSlopeFromGrid; dsimp only
    by_cases hpa : p ≤ a
    · rw [if_pos hpa]
      have hnap : ¬ (a < p) := Dyad.not_lt.mpr hpa
      by_cases h0 : slopeOf p - prevS = 0
      · rw [if_pos h0]; exact ih hP.2 (slopeOf p)
      · rw [if_neg h0]; simp only [sumJumpsGt, hnap, ite_false, Int.zero_add]
        exact ih hP.2 (slopeOf p)
    · rw [if_neg hpa]
      have hap : a < p := Dyad.not_le.mp hpa
      have hsum_all : sumJumpsGt (knotsFromGrid (slopeOf p) slopeOf rest) a =
          sumJumps (knotsFromGrid (slopeOf p) slopeOf rest) :=
        sumJumpsGt_of_le_lo (knotsFromGrid_chainLt hP.2 (slopeOf p) slopeOf) (Dyad.le_of_lt hap)
      by_cases h0 : slopeOf p - prevS = 0
      · rw [if_pos h0, hsum_all, sumJumps_knotsFromGrid]; omega
      · rw [if_neg h0]; simp only [sumJumpsGt, hap, ite_true, hsum_all, sumJumps_knotsFromGrid]; omega

/-- **Universal Constructive `PAHomeo` Builder (`PAHomeo.ofGrid`)**:
    constructs a canonical `PAHomeo` directly from a sorted positive grid `P` and piece
    right-slopes `slopeOf` with final slope `0`. Zero `Classical.choice`! -/
def PAHomeo.ofGrid (P : List Dyad) (hP : ChainLtKeys Dyad.zero P)
    (slopeOf : Dyad → Int) : PAHomeo :=
  ⟨knotsFromGrid (slopeOf Dyad.zero) slopeOf P,
   knotsFromGrid_chainLt hP (slopeOf Dyad.zero) slopeOf,
   knotsFromGrid_nonzero (slopeOf Dyad.zero) slopeOf P⟩

theorem PAHomeo.ofGrid_rSlope (P : List Dyad) (hP : ChainLtKeys Dyad.zero P)
    (slopeOf : Dyad → Int) (hlast : lastSlopeFromGrid (slopeOf Dyad.zero) slopeOf P = 0)
    (a : Dyad) :
    (PAHomeo.ofGrid P hP slopeOf).rSlope a =
      activeSlopeFromGrid (slopeOf Dyad.zero) slopeOf P a := by
  unfold PAHomeo.rSlope PAHomeo.ofGrid
  rw [sumJumpsGt_knotsFromGrid hP (slopeOf Dyad.zero) slopeOf a, hlast]
  omega

/-- Soundness of `PAHomeo.ofGrid`: if `f(0) = 0` and on every grid-free interval `[a, b]`
    (`0 ≤ a ≤ b`), `f(b) = f(a) + 2^{activeSlope a} (b - a)`, then `(ofGrid P hP slopeOf).eval x = f x`
    for ALL `x ≥ 0`! -/
theorem PAHomeo.ofGrid_eval (P : List Dyad) (hP : ChainLtKeys Dyad.zero P)
    (slopeOf : Dyad → Int) (hlast : lastSlopeFromGrid (slopeOf Dyad.zero) slopeOf P = 0)
    (f : Dyad → Dyad) (hf0 : f Dyad.zero = Dyad.zero)
    (hstep : ∀ a b, Dyad.zero ≤ a → a ≤ b → (∀ p ∈ P, p ≤ a ∨ b ≤ p) →
      f b = f a + Dyad.mulPow2 (activeSlopeFromGrid (slopeOf Dyad.zero) slopeOf P a) (b - a)) :
    ∀ x, Dyad.zero ≤ x → (PAHomeo.ofGrid P hP slopeOf).eval x = f x := by
  let g := PAHomeo.ofGrid P hP slopeOf
  apply eq_on_grid g.eval f Dyad.zero P hP
  · rw [g.eval_zero, hf0]
  · intro a b ha hab hno
    have hno_g : ∀ q ∈ g.knots, q.1 ≤ a ∨ b ≤ q.1 := fun q hq =>
      hno q.1 (knotsFromGrid_mem_keys _ _ P hq)
    have hg := g.eval_interval_affine hab hno_g
    have hf := hstep a b ha hab hno
    rw [PAHomeo.ofGrid_rSlope P hP slopeOf hlast a] at hg
    rw [hg, hf, Dyad.sub_add_cancel_left, Dyad.sub_add_cancel_left]

/-- Helper: if `slopeOf` is constant on every grid-free interval starting at a grid point
    (i.e. `activeSlopeFromGrid` equals `slopeOf a` for `a ≥ lo`), we can just use `slopeOf a`! -/
theorem activeSlopeFromGrid_eq_of_const {lo : Dyad} {P : List Dyad} (hP : ChainLtKeys lo P)
    (slopeOf : Dyad → Int) {a : Dyad} (ha : lo ≤ a)
    (hconst : ∀ u v, lo ≤ u → u ≤ v → (∀ p ∈ P, p ≤ u ∨ v ≤ p) → slopeOf v = slopeOf u) :
    activeSlopeFromGrid (slopeOf lo) slopeOf P a = slopeOf a := by
  induction P generalizing lo with
  | nil =>
    exact (hconst lo a (Dyad.le_refl lo) ha (fun _ hm => by cases hm)).symm
  | cons p rest ih =>
    unfold activeSlopeFromGrid
    by_cases hpa : p ≤ a
    · rw [if_pos hpa]
      apply ih hP.2 hpa
      intro u v hu huv hno
      apply hconst u v (Dyad.le_trans (Dyad.le_of_lt hP.1) hu) huv
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inl hu
      · exact hno q htl
    · rw [if_neg hpa]
      have hap : a < p := Dyad.not_le.mp hpa
      symm
      apply hconst lo a (Dyad.le_refl lo) ha
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inr (Dyad.le_of_lt hap)
      · exact Or.inr (Dyad.le_of_lt (Dyad.lt_trans hap (ChainLtKeys.mem_gt hP.2 htl)))

theorem lastSlopeFromGrid_eq_of_zero_after {lo : Dyad} {P : List Dyad} (hP : ChainLtKeys lo P)
    (prevS : Int) (slopeOf : Dyad → Int) {M : Dyad} (hM : M ∈ P)
    (hzero : ∀ p ∈ P, M ≤ p → slopeOf p = 0) :
    lastSlopeFromGrid prevS slopeOf P = 0 := by
  induction P generalizing lo prevS with
  | nil => cases hM
  | cons p rest ih =>
    unfold lastSlopeFromGrid
    rcases List.mem_cons.mp hM with rfl | htl
    · cases rest with
      | nil => exact hzero M (List.mem_cons_self ..) (Dyad.le_refl M)
      | cons q rs =>
        have haux : ∀ (lo' : Dyad) (zs : List Dyad) (ps : Int),
            ChainLtKeys lo' zs → M ≤ lo' → (∀ r ∈ zs, M ≤ r → slopeOf r = 0) → ps = 0 →
            lastSlopeFromGrid ps slopeOf zs = 0 := by
          intro lo' zs ps hzs hMlo hz hps
          induction zs generalizing lo' ps with
          | nil => exact hps
          | cons r rs' ihr =>
            unfold lastSlopeFromGrid
            have hMr : M ≤ r := Dyad.le_trans hMlo (Dyad.le_of_lt hzs.1)
            exact ihr r (slopeOf r) hzs.2 hMr (fun w hw => hz w (List.mem_cons_of_mem _ hw))
              (hz r (List.mem_cons_self ..) hMr)
        exact haux M (q :: rs) (slopeOf M) hP.2 (Dyad.le_refl M)
          (fun w hw => hzero w (List.mem_cons_of_mem _ hw))
          (hzero M (List.mem_cons_self ..) (Dyad.le_refl M))
    · exact ih hP.2 (slopeOf p) htl (fun w hw => hzero w (List.mem_cons_of_mem _ hw))

/-- Strengthened `eq_on_grid` where `hstep` also receives `a = curX ∨ a ∈ P`. -/
theorem eq_on_grid_left (f₁ f₂ : Dyad → Dyad) (curX : Dyad) (P : List Dyad)
    (hP : ChainLtKeys curX P)
    (hbase : f₁ curX = f₂ curX)
    (hstep : ∀ a b, (a = curX ∨ a ∈ P) → a ≤ b → (∀ p ∈ P, p ≤ a ∨ b ≤ p) →
      f₁ b - f₁ a = f₂ b - f₂ a) :
    ∀ x, curX ≤ x → f₁ x = f₂ x := by
  induction P generalizing curX with
  | nil =>
    intro x hx
    have hd := hstep curX x (Or.inl rfl) hx (fun _ hm => by cases hm)
    have h1 : f₁ x = f₁ curX + (f₁ x - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
    have h2 : f₂ x = f₂ curX + (f₂ x - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
    rw [h1, h2, hd, hbase]
  | cons p rest ih =>
    intro x hx
    have hno_le_p : ∀ y, y ≤ p → ∀ q ∈ (p :: rest), q ≤ curX ∨ y ≤ q := by
      intro y hy q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inr hy
      · exact Or.inr (Dyad.le_trans hy (Dyad.le_of_lt (ChainLtKeys.mem_gt hP.2 htl)))
    have hfp : f₁ p = f₂ p := by
      have hd := hstep curX p (Or.inl rfl) (Dyad.le_of_lt hP.1) (hno_le_p p (Dyad.le_refl p))
      have h1 : f₁ p = f₁ curX + (f₁ p - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
      have h2 : f₂ p = f₂ curX + (f₂ p - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
      rw [h1, h2, hd, hbase]
    by_cases hxp : x ≤ p
    · have hd := hstep curX x (Or.inl rfl) hx (hno_le_p x hxp)
      have h1 : f₁ x = f₁ curX + (f₁ x - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
      have h2 : f₂ x = f₂ curX + (f₂ x - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
      rw [h1, h2, hd, hbase]
    · have hpx : p ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hxp)
      apply ih p hP.2 hfp _ x hpx
      intro a b hamem hab hno
      have ha_in : a ∈ p :: rest := by
        rcases hamem with rfl | htl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ htl
      have hpa : p ≤ a := by
        rcases hamem with rfl | htl
        · exact Dyad.le_refl _
        · exact Dyad.le_of_lt (ChainLtKeys.mem_gt hP.2 htl)
      apply hstep a b (Or.inr ha_in) hab
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inl hpa
      · exact hno q htl

theorem activeSlopeFromGrid_at_grid {lo : Dyad} {P : List Dyad} (hP : ChainLtKeys lo P)
    (slopeOf : Dyad → Int) {a : Dyad} (ha : a = lo ∨ a ∈ P) :
    activeSlopeFromGrid (slopeOf lo) slopeOf P a = slopeOf a := by
  induction P generalizing lo with
  | nil =>
    rcases ha with rfl | hm
    · rfl
    · cases hm
  | cons p rest ih =>
    unfold activeSlopeFromGrid
    rcases ha with rfl | hmem
    · have hnp : ¬ (p ≤ a) := Dyad.not_le.mpr hP.1
      rw [if_neg hnp]
    · rcases List.mem_cons.mp hmem with rfl | htl
      · rw [if_pos (Dyad.le_refl _)]
        exact ih hP.2 (Or.inl rfl)
      · have hpa : p ≤ a := Dyad.le_of_lt (ChainLtKeys.mem_gt hP.2 htl)
        rw [if_pos hpa]
        exact ih hP.2 (Or.inr htl)

/-- Exact grid-point soundness for `PAHomeo.ofGrid`: only needs affine slope `slopeOf a`
    on each grid-free interval `[a, b]` starting at a grid point `a ∈ 0 :: P`! -/
theorem PAHomeo.ofGrid_eval_at_grid (P : List Dyad) (hP : ChainLtKeys Dyad.zero P)
    (slopeOf : Dyad → Int) (hlast : lastSlopeFromGrid (slopeOf Dyad.zero) slopeOf P = 0)
    (f : Dyad → Dyad) (hf0 : f Dyad.zero = Dyad.zero)
    (hstep : ∀ a b, (a = Dyad.zero ∨ a ∈ P) → a ≤ b → (∀ p ∈ P, p ≤ a ∨ b ≤ p) →
      f b = f a + Dyad.mulPow2 (slopeOf a) (b - a)) :
    ∀ x, Dyad.zero ≤ x → (PAHomeo.ofGrid P hP slopeOf).eval x = f x := by
  let g := PAHomeo.ofGrid P hP slopeOf
  apply eq_on_grid_left g.eval f Dyad.zero P hP
  · rw [g.eval_zero, hf0]
  · intro a b ha hab hno
    have hno_g : ∀ q ∈ g.knots, q.1 ≤ a ∨ b ≤ q.1 := fun q hq =>
      hno q.1 (knotsFromGrid_mem_keys _ _ P hq)
    have hg := g.eval_interval_affine hab hno_g
    have hf := hstep a b ha hab hno
    rw [PAHomeo.ofGrid_rSlope P hP slopeOf hlast a, activeSlopeFromGrid_at_grid hP slopeOf ha] at hg
    rw [hg, hf, Dyad.sub_add_cancel_left, Dyad.sub_add_cancel_left]

/-! ============================================================================
    PART 3 — Exact Direct-Product Decomposition
             `Stab_F(1) ≅ F_{(0,1]} × F_{[1,∞)} ≅ F × F`
    ============================================================================ -/

theorem Dyad.sub_sub_sub_right (a b c : Dyad) : (b - c) - (a - c) = b - a := by
  rw [Dyad.sub_eq_add_neg (b - c), Dyad.neg_sub, Dyad.sub_eq_add_neg b c,
      Dyad.sub_eq_add_neg c a, Dyad.add_assoc b (-c),
      ← Dyad.add_assoc (-c) c (-a), Dyad.neg_add_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]

theorem staircaseInv_zero : staircaseInv Dyad.zero = Dyad.zero := by
  have h := staircaseInv_staircase (Dyad.le_refl Dyad.zero)
  rw [staircase_zero] at h
  exact h

/-- Base-point stabilizer predicate `g ∈ Stab(1) ↔ g(1) = 1`. -/
def InStab1 (g : PAHomeo) : Prop :=
  g.eval Dyad.one = Dyad.one

/-- Left-restricted subgroup `F_L := F_{(0, 1]} = { g | ∀ x ≥ 1, g(x) = x }`. -/
def InFL (g : PAHomeo) : Prop :=
  ∀ x : Dyad, Dyad.one ≤ x → g.eval x = x

/-- Right-restricted subgroup `F_R := F_{[1, ∞)} = { g | ∀ x ∈ [0, 1], g(x) = x }`. -/
def InFR (g : PAHomeo) : Prop :=
  ∀ x : Dyad, Dyad.zero ≤ x → x ≤ Dyad.one → g.eval x = x

theorem inFL_inStab1 {g : PAHomeo} (hg : InFL g) : InStab1 g :=
  hg Dyad.one (Dyad.le_refl Dyad.one)

theorem inFR_inStab1 {g : PAHomeo} (hg : InFR g) : InStab1 g :=
  hg Dyad.one (by decide) (Dyad.le_refl Dyad.one)

theorem inStab1_id : InStab1 PAHomeo.id := PAHomeo.eval_id Dyad.one

theorem inStab1_comp {g h : PAHomeo} (hg : InStab1 g) (hh : InStab1 h) :
    InStab1 (g.comp h) := by
  unfold InStab1 at *; rw [PAHomeo.comp_eval, hh, hg]

theorem inStab1_inv {g : PAHomeo} (hg : InStab1 g) : InStab1 g.inv := by
  unfold InStab1 at *
  apply g.eval_injective
  rw [g.eval_inv_cancel, hg]

theorem inFL_id : InFL PAHomeo.id := fun x _ => PAHomeo.eval_id x

theorem inFL_comp {g h : PAHomeo} (hg : InFL g) (hh : InFL h) : InFL (g.comp h) := by
  intro x hx; rw [PAHomeo.comp_eval, hh x hx, hg x hx]

theorem inFL_inv {g : PAHomeo} (hg : InFL g) : InFL g.inv := by
  intro x hx; apply g.eval_injective; rw [g.eval_inv_cancel, hg x hx]

theorem inFR_id : InFR PAHomeo.id := fun x _ _ => PAHomeo.eval_id x

theorem inFR_comp {g h : PAHomeo} (hg : InFR g) (hh : InFR h) : InFR (g.comp h) := by
  intro x hx0 hx1; rw [PAHomeo.comp_eval, hh x hx0 hx1, hg x hx0 hx1]

theorem inFR_inv {g : PAHomeo} (hg : InFR g) : InFR g.inv := by
  intro x hx0 hx1; apply g.eval_injective; rw [g.eval_inv_cancel, hg x hx0 hx1]

theorem inFL_tailShift_zero {g : PAHomeo} (hg : InFL g) : g.tailShift = Dyad.zero := by
  apply PAHomeo.tailShift_of_eventually_add g Dyad.one Dyad.zero
  intro x hx; rw [hg x hx, Dyad.add_zero]

theorem inFL_isIntegerTail {g : PAHomeo} (hg : InFL g) : g.IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail; rw [inFL_tailShift_zero hg]; rfl

theorem inFR_a0_zero {g : PAHomeo} (hg : InFR g) : g.a0 = 0 := by
  obtain ⟨δ, hδpos, hrg⟩ := g.eval_right_deriv Dyad.zero
  let t := if δ ≤ Dyad.one then δ else Dyad.one
  have htpos : Dyad.zero < t := by
    by_cases c : δ ≤ Dyad.one <;> simp [t, c, hδpos]; decide
  have ht1 : t ≤ Dyad.one := by
    by_cases c : δ ≤ Dyad.one <;> simp [t, c, Dyad.le_refl]
  have htδ : t ≤ Dyad.zero + δ := by
    rw [Dyad.zero_add]
    by_cases c : δ ≤ Dyad.one
    · simp [t, c, Dyad.le_refl]
    · simp [t, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have h1 := hrg t (Dyad.le_of_lt htpos) htδ
  rw [hg t (Dyad.le_of_lt htpos) ht1, g.eval_zero, Dyad.zero_add, Dyad.sub_zero, g.rSlope_zero] at h1
  have h2 : Dyad.mulPow2 0 t = Dyad.mulPow2 g.a0 t := by rw [Dyad.mulPow2_zero_exp]; exact h1
  exact (Dyad.mulPow2_exp_inj htpos h2).symm

theorem inFL_rSlope_ge_one {g : PAHomeo} (hg : InFL g) {x : Dyad} (hx : Dyad.one ≤ x) :
    g.rSlope x = 0 := by
  obtain ⟨δ, hδpos, hrg⟩ := g.eval_right_deriv x
  let t := x + δ
  have hxt : x ≤ t := by
    have h1 := Dyad.add_le_add_left x (Dyad.le_of_lt hδpos); rw [Dyad.add_zero] at h1; exact h1
  have h1 := hrg t hxt (Dyad.le_refl t)
  rw [hg t (Dyad.le_trans hx hxt), hg x hx, Dyad.sub_add_cancel_left] at h1
  have h2 : Dyad.mulPow2 0 δ = Dyad.mulPow2 (g.rSlope x) δ := by
    rw [Dyad.mulPow2_zero_exp]; exact Dyad.add_left_cancel h1
  exact (Dyad.mulPow2_exp_inj hδpos h2).symm

theorem inFL_lSlope_gt_one {g : PAHomeo} (hg : InFL g) {x : Dyad} (hx : Dyad.one < x) :
    g.lSlope x = 0 := by
  have hxpos : Dyad.zero < x := Dyad.lt_trans (by decide) hx
  obtain ⟨δ, hδpos, _, hlg⟩ := g.eval_left_deriv hxpos
  let d0 := x - Dyad.one
  have hd0pos : Dyad.zero < d0 := (Dyad.sub_pos_iff Dyad.one x).mpr hx
  let d := if δ ≤ d0 then δ else d0
  have hdpos : Dyad.zero < d := by by_cases c : δ ≤ d0 <;> simp [d, c, hδpos, hd0pos]
  have hd_le_δ : d ≤ δ := by
    by_cases c : δ ≤ d0; simp [d, c, Dyad.le_refl]
    simp [d, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have hd_le_d0 : d ≤ d0 := by
    by_cases c : δ ≤ d0; simp [d, c]; simp [d, c, Dyad.le_refl]
  let t := x - d
  have hneg_le : ∀ u v : Dyad, u ≤ v → -v ≤ -u := by
    intro u v huv
    have h1 := Dyad.add_le_add_right (-u) (Dyad.add_le_add_left (-v) huv)
    rw [Dyad.add_assoc (-v) u (-u), Dyad.add_neg_self, Dyad.add_zero,
        Dyad.neg_add_self, Dyad.zero_add] at h1; exact h1
  have hlo : x - δ ≤ t := Dyad.add_le_add_left x (hneg_le d δ hd_le_δ)
  have hhi : t ≤ x := by
    have h1 := Dyad.add_le_add_left x (show -d ≤ Dyad.zero by
      have h2 := Dyad.add_le_add_right (-d) (Dyad.le_of_lt hdpos)
      rw [Dyad.zero_add, Dyad.add_neg_self] at h2; exact h2)
    rw [Dyad.add_zero] at h1; exact h1
  have h1t : Dyad.one ≤ t := by
    have h1 := Dyad.add_le_add_left x (hneg_le d d0 hd_le_d0)
    have hxd0 : x + -d0 = Dyad.one := by
      simp only [d0]; rw [Dyad.neg_sub, Dyad.add_sub_cancel]
    rw [hxd0] at h1; exact h1
  have h1 := hlg t hlo hhi
  rw [hg x (Dyad.le_of_lt hx), hg t h1t] at h1
  have hxt : x - t = d := by simp only [t]; rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
  rw [hxt] at h1
  have htd : t + d = x := by simp only [t]; rw [Dyad.add_comm, Dyad.add_sub_cancel]
  have h2 : Dyad.mulPow2 0 d = Dyad.mulPow2 (g.lSlope x) d := by
    rw [Dyad.mulPow2_zero_exp]; exact Dyad.add_left_cancel (htd.trans h1)
  exact (Dyad.mulPow2_exp_inj hdpos h2).symm

theorem inFL_J_gt_one {g : PAHomeo} (hg : InFL g) {x : Dyad} (hx : Dyad.one < x) : J g x = 0 := by
  unfold J; rw [inFL_rSlope_ge_one hg (Dyad.le_of_lt hx), inFL_lSlope_gt_one hg hx]; rfl

theorem inFL_knots_le_one {g : PAHomeo} (hg : InFL g) {p : Dyad × Int} (hp : p ∈ g.knots) :
    p.1 ≤ Dyad.one := by
  by_cases hle : p.1 ≤ Dyad.one
  · exact hle
  · have hgt : Dyad.one < p.1 := Dyad.not_le.mp hle
    have h0 := inFL_J_gt_one hg hgt
    rw [J_eq_lookup, lookupKnot_mem g.sorted hp] at h0
    exact False.elim (g.nonzero.mem_ne_zero hp h0)

theorem inFR_rSlope_lt_one {g : PAHomeo} (hg : InFR g) {x : Dyad}
    (hx0 : Dyad.zero ≤ x) (hx1 : x < Dyad.one) : g.rSlope x = 0 := by
  obtain ⟨δ, hδpos, hrg⟩ := g.eval_right_deriv x
  let d0 := Dyad.one - x
  have hd0pos : Dyad.zero < d0 := (Dyad.sub_pos_iff x Dyad.one).mpr hx1
  let d := if δ ≤ d0 then δ else d0
  have hdpos : Dyad.zero < d := by by_cases c : δ ≤ d0 <;> simp [d, c, hδpos, hd0pos]
  have hd_le_δ : d ≤ δ := by
    by_cases c : δ ≤ d0; simp [d, c, Dyad.le_refl]
    simp [d, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have hd_le_d0 : d ≤ d0 := by
    by_cases c : δ ≤ d0; simp [d, c]; simp [d, c, Dyad.le_refl]
  let t := x + d
  have hxt : x ≤ t := by
    have h1 := Dyad.add_le_add_left x (Dyad.le_of_lt hdpos); rw [Dyad.add_zero] at h1; exact h1
  have ht1 : t ≤ Dyad.one := by
    have h1 := Dyad.add_le_add_left x hd_le_d0
    rw [show x + d0 = Dyad.one from Dyad.add_sub_cancel x Dyad.one] at h1; exact h1
  have h1 := hrg t hxt (Dyad.add_le_add_left x hd_le_δ)
  rw [hg t (Dyad.le_trans hx0 hxt) ht1, hg x hx0 (Dyad.le_of_lt hx1), Dyad.sub_add_cancel_left] at h1
  have h2 : Dyad.mulPow2 0 d = Dyad.mulPow2 (g.rSlope x) d := by
    rw [Dyad.mulPow2_zero_exp]; exact Dyad.add_left_cancel h1
  exact (Dyad.mulPow2_exp_inj hdpos h2).symm

theorem inFR_lSlope_le_one {g : PAHomeo} (hg : InFR g) {x : Dyad}
    (hx0 : Dyad.zero < x) (hx1 : x ≤ Dyad.one) : g.lSlope x = 0 := by
  obtain ⟨δ, hδpos, hδx, hlg⟩ := g.eval_left_deriv hx0
  let t := x - δ
  have ht0 : Dyad.zero ≤ t := (Dyad.sub_nonneg_iff δ x).mpr hδx
  have htx : t ≤ x := by
    have h1 := Dyad.add_le_add_left x (show -δ ≤ Dyad.zero by
      have h2 := Dyad.add_le_add_right (-δ) (Dyad.le_of_lt hδpos)
      rw [Dyad.zero_add, Dyad.add_neg_self] at h2; exact h2)
    rw [Dyad.add_zero] at h1; exact h1
  have h1 := hlg t (Dyad.le_refl t) htx
  rw [hg x (Dyad.le_of_lt hx0) hx1, hg t ht0 (Dyad.le_trans htx hx1)] at h1
  have hxt : x - t = δ := by simp only [t]; rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
  rw [hxt] at h1
  have htd : t + δ = x := by simp only [t]; rw [Dyad.add_comm, Dyad.add_sub_cancel]
  have h2 : Dyad.mulPow2 0 δ = Dyad.mulPow2 (g.lSlope x) δ := by
    rw [Dyad.mulPow2_zero_exp]; exact Dyad.add_left_cancel (htd.trans h1)
  exact (Dyad.mulPow2_exp_inj hδpos h2).symm

theorem inFR_J_lt_one {g : PAHomeo} (hg : InFR g) {x : Dyad} (hx : x < Dyad.one) : J g x = 0 := by
  by_cases hx0 : Dyad.zero < x
  · unfold J; rw [inFR_rSlope_lt_one hg (Dyad.le_of_lt hx0) hx, inFR_lSlope_le_one hg hx0 (Dyad.le_of_lt hx)]; rfl
  · exact J_of_nonpos g (Dyad.not_lt.mp hx0)

theorem inFR_knots_ge_one {g : PAHomeo} (hg : InFR g) {p : Dyad × Int} (hp : p ∈ g.knots) :
    Dyad.one ≤ p.1 := by
  by_cases hge : Dyad.one ≤ p.1
  · exact hge
  · have hlt : p.1 < Dyad.one := Dyad.not_le.mp hge
    have h0 := inFR_J_lt_one hg hlt
    rw [J_eq_lookup, lookupKnot_mem g.sorted hp] at h0
    exact False.elim (g.nonzero.mem_ne_zero hp h0)

/-- Exact knot characterization of `F_L`: all knots `≤ 1` and `tailShift = 0`. -/
theorem inFL_iff_knots_tailShift (g : PAHomeo) :
    InFL g ↔ (∀ p ∈ g.knots, p.1 ≤ Dyad.one) ∧ g.tailShift = Dyad.zero := by
  constructor
  · intro hg; exact ⟨fun p hp => inFL_knots_le_one hg hp, inFL_tailShift_zero hg⟩
  · rintro ⟨hks, hts⟩ x hx
    have hmax : g.maxKnot ≤ Dyad.one := by
      unfold PAHomeo.maxKnot
      have haux : ∀ (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int)),
          curX ≤ Dyad.one → (∀ p ∈ ks, p.1 ≤ Dyad.one) → (tailAnchorFrom curX curY curS ks).1 ≤ Dyad.one := by
        intro curX curY curS ks hc hk
        induction ks generalizing curX curY curS with
        | nil => exact hc
        | cons p rest ih =>
          rcases p with ⟨xk, jk⟩
          exact ih xk _ _ (hk (xk, jk) (List.mem_cons_self ..)) (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      exact haux Dyad.zero Dyad.zero g.a0 g.knots (by decide) hks
    rw [g.eval_tail (Dyad.le_trans hmax hx), hts, Dyad.add_zero]

/-- Exact knot characterization of `F_R`: `a_0 = 0` and all knots `≥ 1`. -/
theorem inFR_iff_a0_knots (g : PAHomeo) :
    InFR g ↔ g.a0 = 0 ∧ (∀ p ∈ g.knots, Dyad.one ≤ p.1) := by
  constructor
  · intro hg; exact ⟨inFR_a0_zero hg, fun p hp => inFR_knots_ge_one hg hp⟩
  · rintro ⟨ha0, hks⟩ x hx0 hx1
    have hno : ∀ p ∈ g.knots, p.1 ≤ Dyad.zero ∨ x ≤ p.1 := fun p hp =>
      Or.inr (Dyad.le_trans hx1 (hks p hp))
    have h := g.eval_interval_affine hx0 hno
    rw [g.eval_zero, Dyad.zero_add, Dyad.sub_zero, g.rSlope_zero, ha0, Dyad.mulPow2_zero_exp] at h
    exact h

/-- **Elementwise Commutativity**: `F_L` and `F_R` commute elementwise (`g ∘ h = h ∘ g`). -/
theorem fl_fr_comm {g h : PAHomeo} (hg : InFL g) (hh : InFR h) :
    g.comp h = h.comp g := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.comp_eval, PAHomeo.comp_eval]
  by_cases hx1 : x ≤ Dyad.one
  · have hgx0 : Dyad.zero ≤ g.eval x := g.eval_nonneg hx0
    have hgx1 : g.eval x ≤ Dyad.one := by rw [← inFL_inStab1 hg]; exact g.eval_mono hx1
    rw [hh x hx0 hx1, hh (g.eval x) hgx0 hgx1]
  · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
    have h1hx : Dyad.one ≤ h.eval x := by rw [← inFR_inStab1 hh]; exact h.eval_mono h1x
    rw [hg x h1x, hg (h.eval x) h1hx]

/-- **Trivial Intersection**: `F_L ∩ F_R = {id}`. -/
theorem fl_inter_fr_eq_id {g : PAHomeo} (hgL : InFL g) (hgR : InFR g) :
    g = PAHomeo.id := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.eval_id]
  by_cases hx1 : x ≤ Dyad.one
  · exact hgR x hx0 hx1
  · exact hgL x (Dyad.le_of_lt (Dyad.not_le.mp hx1))

/-! ### Explicit Computable Splitting Projections `projL` and `projR` -/

def knotsLt (bound : Dyad) : List (Dyad × Int) → List (Dyad × Int)
  | [] => []
  | (x, j) :: rest => if x < bound then (x, j) :: knotsLt bound rest else []

def knotsGt (bound : Dyad) : List (Dyad × Int) → List (Dyad × Int)
  | [] => []
  | (x, j) :: rest => if bound < x then (x, j) :: knotsGt bound rest else knotsGt bound rest

theorem knotsLt_chainLt (bound : Dyad) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt lo (knotsLt bound ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, j⟩; unfold knotsLt
    by_cases h : x < bound
    · rw [if_pos h]; exact ⟨hs.1, ih hs.2⟩
    · rw [if_neg h]; trivial

theorem knotsLt_nonzero (bound : Dyad) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (knotsLt bound ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, j⟩; unfold knotsLt
    by_cases h : x < bound
    · rw [if_pos h]; exact ⟨hnz.1, ih hnz.2⟩
    · rw [if_neg h]; trivial

theorem knotsLt_append_chainLt {lo bound : Dyad} (hlb : lo < bound)
    {ks : List (Dyad × Int)} (hs : ChainLt lo ks) (j : Int) :
    ChainLt lo (knotsLt bound ks ++ [(bound, j)]) := by
  induction ks generalizing lo with
  | nil => exact ⟨hlb, trivial⟩
  | cons p rest ih =>
    rcases p with ⟨x, k⟩; unfold knotsLt
    by_cases h : x < bound
    · rw [if_pos h]; exact ⟨hs.1, ih h hs.2⟩
    · rw [if_neg h]; exact ⟨hlb, trivial⟩

theorem allNonzeroJumps_append {xs ys : List (Dyad × Int)}
    (hx : AllNonzeroJumps xs) (hy : AllNonzeroJumps ys) :
    AllNonzeroJumps (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons p rest ih => exact ⟨hx.1, ih hx.2⟩

theorem knotsGt_chainLt (bound : Dyad) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt bound (knotsGt bound ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, j⟩; unfold knotsGt
    by_cases h : bound < x
    · rw [if_pos h]
      have haux : ∀ (lo' : Dyad) (zs : List (Dyad × Int)),
          ChainLt lo' zs → bound < lo' → knotsGt bound zs = zs := by
        intro lo' zs hzs hbl
        induction zs generalizing lo' with
        | nil => rfl
        | cons q r ihr =>
          rcases q with ⟨y, k⟩; unfold knotsGt
          have hby : bound < y := Dyad.lt_trans hbl hzs.1
          rw [if_pos hby, ihr y hzs.2 hby]
      rw [haux x rest hs.2 h]
      exact ⟨h, hs.2⟩
    · rw [if_neg h]; exact ih hs.2

theorem knotsGt_nonzero (bound : Dyad) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (knotsGt bound ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, j⟩; unfold knotsGt
    by_cases h : bound < x
    · rw [if_pos h]; exact ⟨hnz.1, ih hnz.2⟩
    · rw [if_neg h]; exact ih hnz.2

theorem knotsLt_mem_lt {bound : Dyad} {ks : List (Dyad × Int)} {p : Dyad × Int}
    (hp : p ∈ knotsLt bound ks) : p.1 < bound := by
  induction ks with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨x, j⟩; unfold knotsLt at hp
    by_cases h : x < bound
    · rw [if_pos h] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h
      · exact ih htl
    · rw [if_neg h] at hp; cases hp

theorem knotsGt_mem_gt {bound : Dyad} {ks : List (Dyad × Int)} {p : Dyad × Int}
    (hp : p ∈ knotsGt bound ks) : bound < p.1 := by
  induction ks with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨x, j⟩; unfold knotsGt at hp
    by_cases h : bound < x
    · rw [if_pos h] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h
      · exact ih htl
    · rw [if_neg h] at hp; exact ih hp

theorem sumJumpsGt_append (xs ys : List (Dyad × Int)) (q : Dyad) :
    sumJumpsGt (xs ++ ys) q = sumJumpsGt xs q + sumJumpsGt ys q := by
  induction xs with
  | nil => simp [sumJumpsGt]
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    simp only [List.cons_append, sumJumpsGt, ih]; omega

theorem sumJumpsGt_knotsLt_plus_Ge {lo bound : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) {q : Dyad} (hq : q < bound) :
    sumJumpsGt (knotsLt bound ks) q + sumJumpsGe ks bound = sumJumpsGt ks q := by
  induction ks generalizing lo with
  | nil => simp [knotsLt, sumJumpsGt, sumJumpsGe]
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    unfold knotsLt
    by_cases hxb : x < bound
    · rw [if_pos hxb]
      have hnbx : ¬ (bound ≤ x) := Dyad.not_le.mpr hxb
      simp only [sumJumpsGt, sumJumpsGe, hnbx, ite_false, Int.zero_add]
      have hih := ih hs.2; omega
    · rw [if_neg hxb]
      have hbx : bound ≤ x := Dyad.not_lt.mp hxb
      have hqx : q < x := Dyad.lt_of_lt_of_le hq hbx
      have hall_ge : sumJumpsGe rest bound = sumJumps rest := by
        have haux : ∀ (lo' : Dyad) (zs : List (Dyad × Int)), ChainLt lo' zs → bound ≤ lo' →
            sumJumpsGe zs bound = sumJumps zs := by
          intro lo' zs hzs hbl
          induction zs generalizing lo' with
          | nil => rfl
          | cons a r ihr =>
            rcases a with ⟨y, k⟩
            have hby : bound ≤ y := Dyad.le_of_lt (Dyad.lt_of_le_of_lt hbl hzs.1)
            simp only [sumJumpsGe, sumJumps, hby, ite_true, ihr y hzs.2 hby]
        exact haux x rest hs.2 hbx
      have hall_gt : sumJumpsGt rest q = sumJumps rest :=
        sumJumpsGt_of_le_lo hs.2 (Dyad.le_of_lt hqx)
      simp only [sumJumpsGt, sumJumpsGe, hbx, hqx, ite_true, hall_ge, hall_gt, Int.zero_add]

theorem sumJumpsGt_knotsGt_of_ge {bound : Dyad} (ks : List (Dyad × Int))
    {q : Dyad} (hq : bound ≤ q) :
    sumJumpsGt (knotsGt bound ks) q = sumJumpsGt ks q := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    unfold knotsGt
    by_cases hbx : bound < x
    · rw [if_pos hbx]; simp only [sumJumpsGt, ih]
    · rw [if_neg hbx]
      have hnqx : ¬ (q < x) := Dyad.not_lt.mpr (Dyad.le_trans (Dyad.not_lt.mp hbx) hq)
      simp only [sumJumpsGt, hnqx, ite_false, Int.zero_add, ih]

theorem sumJumps_knotsGt (bound : Dyad) (ks : List (Dyad × Int)) :
    sumJumps (knotsGt bound ks) = sumJumpsGt ks bound := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    unfold knotsGt
    by_cases hbx : bound < x
    · rw [if_pos hbx]; simp only [sumJumps, sumJumpsGt, hbx, ite_true, ih]
    · rw [if_neg hbx]; simp only [sumJumpsGt, hbx, ite_false, Int.zero_add, ih]

/-- Explicit computable left projection `projL : PAHomeo → F_L` (exact on `Stab(1)`). -/
def projL (q : PAHomeo) : PAHomeo :=
  let leftKs := knotsLt Dyad.one q.knots
  let j1 := - q.lSlope Dyad.one
  if h : j1 = 0 then
    ⟨leftKs, knotsLt_chainLt Dyad.one q.sorted, knotsLt_nonzero Dyad.one q.nonzero⟩
  else
    ⟨leftKs ++ [(Dyad.one, j1)],
     knotsLt_append_chainLt (by decide : Dyad.zero < Dyad.one) q.sorted j1,
     allNonzeroJumps_append (knotsLt_nonzero Dyad.one q.nonzero) ⟨h, trivial⟩⟩

/-- Explicit computable right projection `projR : PAHomeo → F_R` (exact on `Stab(1)`). -/
def projR (q : PAHomeo) : PAHomeo :=
  let rightKs := knotsGt Dyad.one q.knots
  let j1 := q.rSlope Dyad.one
  if h : j1 = 0 then
    ⟨rightKs,
     ChainLt.weaken (by decide : Dyad.zero < Dyad.one) (knotsGt_chainLt Dyad.one q.sorted),
     knotsGt_nonzero Dyad.one q.nonzero⟩
  else
    ⟨(Dyad.one, j1) :: rightKs,
     ⟨by decide, knotsGt_chainLt Dyad.one q.sorted⟩,
     ⟨h, knotsGt_nonzero Dyad.one q.nonzero⟩⟩

theorem projL_rSlope_lt_one (q : PAHomeo) {x : Dyad} (hx : x < Dyad.one) :
    (projL q).rSlope x = q.rSlope x := by
  unfold projL PAHomeo.rSlope
  dsimp only
  have h1 := sumJumpsGt_knotsLt_plus_Ge q.sorted hx
  by_cases h0 : -q.lSlope Dyad.one = 0
  · rw [dif_pos h0]; dsimp only
    have hge0 : sumJumpsGe q.knots Dyad.one = 0 := by unfold PAHomeo.lSlope at h0; omega
    omega
  · rw [dif_neg h0]; dsimp only; rw [sumJumpsGt_append]
    simp only [sumJumpsGt, hx, ite_true, Int.add_zero]
    unfold PAHomeo.lSlope at *
    omega

theorem projL_rSlope_ge_one (q : PAHomeo) {x : Dyad} (hx : Dyad.one ≤ x) :
    (projL q).rSlope x = 0 := by
  unfold projL PAHomeo.rSlope
  dsimp only
  have hlt0 : sumJumpsGt (knotsLt Dyad.one q.knots) x = 0 := by
    have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, p.1 < Dyad.one) → sumJumpsGt ks x = 0 := by
      intro ks hks; induction ks with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨xk, jk⟩
        have hnx : ¬ (x < xk) :=
          Dyad.not_lt.mpr (Dyad.le_trans (Dyad.le_of_lt (hks (xk, jk) (List.mem_cons_self ..))) hx)
        simp only [sumJumpsGt, hnx, ite_false, Int.zero_add]
        exact ih (fun r hr => hks r (List.mem_cons_of_mem _ hr))
    exact haux _ (fun p hp => knotsLt_mem_lt hp)
  have hn1 : ¬ (x < Dyad.one) := Dyad.not_lt.mpr hx
  by_cases h0 : -q.lSlope Dyad.one = 0
  · rw [dif_pos h0, hlt0]; rfl
  · rw [dif_neg h0, sumJumpsGt_append, hlt0]; simp [sumJumpsGt, hn1]

theorem projL_knots_le_one (q : PAHomeo) {p : Dyad × Int} (hp : p ∈ (projL q).knots) :
    p.1 ≤ Dyad.one := by
  unfold projL at hp; dsimp only at hp
  by_cases h0 : -q.lSlope Dyad.one = 0
  · rw [dif_pos h0] at hp; exact Dyad.le_of_lt (knotsLt_mem_lt hp)
  · rw [dif_neg h0] at hp
    rcases List.mem_append.mp hp with hL | hR
    · exact Dyad.le_of_lt (knotsLt_mem_lt hL)
    · simp only [List.mem_singleton] at hR; rw [hR]; exact Dyad.le_refl Dyad.one

theorem projL_eval_le_one (q : PAHomeo) {x : Dyad} (hx0 : Dyad.zero ≤ x) (hx1 : x ≤ Dyad.one) :
    (projL q).eval x = q.eval x := by
  let P := unionKeys ((projL q).knots.map Prod.fst) (q.knots.map Prod.fst)
  have hP : ChainLtKeys Dyad.zero P :=
    unionKeys_chainLt (keys_of_chainLt (projL q).sorted) (keys_of_chainLt q.sorted)
  let f1 (t : Dyad) := if t ≤ Dyad.one then (projL q).eval t else (projL q).eval Dyad.one
  let f2 (t : Dyad) := if t ≤ Dyad.one then q.eval t else q.eval Dyad.one
  have heq := eq_on_grid f1 f2 Dyad.zero (insertKey Dyad.one P)
    (insertKey_chainLt (by decide) hP)
    (by simp [f1, f2, (projL q).eval_zero, q.eval_zero, show Dyad.zero ≤ Dyad.one by decide])
    (fun a b ha0 hab hno => by
      rcases Dyad.le_iff_lt_or_eq.mp hab with hlt | rfl
      · rcases hno Dyad.one (mem_insertKey_self Dyad.one P) with h1a | hb1
        · have hna : ¬ (a ≤ Dyad.one) ∨ a = Dyad.one := by
            rcases Dyad.le_iff_lt_or_eq.mp h1a with hlt1 | heq1
            · exact Or.inl (Dyad.not_le.mpr hlt1)
            · exact Or.inr heq1.symm
          have hnb : ¬ (b ≤ Dyad.one) := Dyad.not_le.mpr (Dyad.lt_of_le_of_lt h1a hlt)
          rcases hna with hn | rfl
          · simp [f1, f2, hn, hnb, Dyad.sub_self]
          · simp [f1, f2, hnb, Dyad.sub_self]
        · have ha1 : a < Dyad.one := Dyad.lt_of_lt_of_le hlt hb1
          have hnoL : ∀ p ∈ (projL q).knots, p.1 ≤ a ∨ b ≤ p.1 := fun p hp =>
            hno p.1 (mem_insertKey_of_mem Dyad.one (mem_unionKeys_left _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
          have hnoQ : ∀ p ∈ q.knots, p.1 ≤ a ∨ b ≤ p.1 := fun p hp =>
            hno p.1 (mem_insertKey_of_mem Dyad.one (mem_unionKeys_right _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
          simp only [f1, f2, Dyad.le_of_lt ha1, hb1, ite_true]
          rw [(projL q).eval_interval_affine hab hnoL, q.eval_interval_affine hab hnoQ,
              Dyad.sub_add_cancel_left, Dyad.sub_add_cancel_left, projL_rSlope_lt_one q ha1]
      · simp [Dyad.sub_self])
    x hx0
  simpa [f1, f2, hx1] using heq

theorem projL_inFL {q : PAHomeo} (hq : InStab1 q) : InFL (projL q) := by
  intro x hx
  have hno : ∀ p ∈ (projL q).knots, p.1 ≤ Dyad.one ∨ x ≤ p.1 := fun p hp =>
    Or.inl (projL_knots_le_one q hp)
  have hev := (projL q).eval_interval_affine hx hno
  rw [projL_eval_le_one q (by decide) (Dyad.le_refl Dyad.one), hq,
      projL_rSlope_ge_one q (Dyad.le_refl Dyad.one), Dyad.mulPow2_zero_exp,
      Dyad.add_sub_cancel] at hev
  exact hev

theorem projR_a0 (q : PAHomeo) : (projR q).a0 = 0 := by
  unfold projR PAHomeo.a0; dsimp only
  by_cases h0 : q.rSlope Dyad.one = 0
  · rw [dif_pos h0, sumJumps_knotsGt]
    unfold PAHomeo.rSlope at h0; omega
  · rw [dif_neg h0]; simp only [sumJumps, sumJumps_knotsGt]
    unfold PAHomeo.rSlope; omega

theorem projR_knots_ge_one (q : PAHomeo) {p : Dyad × Int} (hp : p ∈ (projR q).knots) :
    Dyad.one ≤ p.1 := by
  unfold projR at hp; dsimp only at hp
  by_cases h0 : q.rSlope Dyad.one = 0
  · rw [dif_pos h0] at hp; exact Dyad.le_of_lt (knotsGt_mem_gt hp)
  · rw [dif_neg h0] at hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Dyad.le_refl Dyad.one
    · exact Dyad.le_of_lt (knotsGt_mem_gt htl)

theorem projR_inFR (q : PAHomeo) : InFR (projR q) :=
  (inFR_iff_a0_knots (projR q)).mpr ⟨projR_a0 q, fun _ hp => projR_knots_ge_one q hp⟩

theorem projR_rSlope_ge_one (q : PAHomeo) {x : Dyad} (hx : Dyad.one ≤ x) :
    (projR q).rSlope x = q.rSlope x := by
  change - sumJumpsGt (projR q).knots x = - sumJumpsGt q.knots x
  unfold projR; dsimp only
  have hn1 : ¬ (x < Dyad.one) := Dyad.not_lt.mpr hx
  by_cases h0 : q.rSlope Dyad.one = 0
  · rw [dif_pos h0]; dsimp only; rw [sumJumpsGt_knotsGt_of_ge q.knots hx]
  · rw [dif_neg h0]; dsimp only; simp only [sumJumpsGt, hn1, ite_false, Int.zero_add]
    rw [sumJumpsGt_knotsGt_of_ge q.knots hx]

theorem projR_eval_ge_one {q : PAHomeo} (hq : InStab1 q) {x : Dyad} (hx : Dyad.one ≤ x) :
    (projR q).eval x = q.eval x := by
  let ks := knotsGt Dyad.one q.knots
  have hP : ChainLtKeys Dyad.one (ks.map Prod.fst) := keys_of_chainLt (knotsGt_chainLt Dyad.one q.sorted)
  apply eq_on_grid (projR q).eval q.eval Dyad.one (ks.map Prod.fst) hP
  · rw [inFR_inStab1 (projR_inFR q), hq]
  · intro a b h1a hab hno
    have hnoQ : ∀ p ∈ q.knots, p.1 ≤ a ∨ b ≤ p.1 := by
      intro p hp
      by_cases hp1 : Dyad.one < p.1
      · have hm : p ∈ ks := by
          have haux : ∀ (zs : List (Dyad × Int)), p ∈ zs → Dyad.one < p.1 → p ∈ knotsGt Dyad.one zs := by
            intro zs hzs hgt; induction zs with
            | nil => cases hzs
            | cons r rs ihr =>
              rcases r with ⟨rx, rj⟩; unfold knotsGt
              rcases List.mem_cons.mp hzs with rfl | htl
              · rw [if_pos hgt]; exact List.mem_cons_self ..
              · by_cases hc : Dyad.one < rx
                · rw [if_pos hc]; exact List.mem_cons_of_mem _ (ihr htl)
                · rw [if_neg hc]; exact ihr htl
          exact haux q.knots hp hp1
        exact hno p.1 (List.mem_map.mpr ⟨p, hm, rfl⟩)
      · exact Or.inl (Dyad.le_trans (Dyad.not_lt.mp hp1) h1a)
    have hnoR : ∀ p ∈ (projR q).knots, p.1 ≤ a ∨ b ≤ p.1 := by
      intro p hp
      unfold projR at hp; dsimp only at hp
      by_cases h0 : q.rSlope Dyad.one = 0
      · rw [dif_pos h0] at hp; exact hno p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      · rw [dif_neg h0] at hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact Or.inl h1a
        · exact hno p.1 (List.mem_map.mpr ⟨p, htl, rfl⟩)
    rw [(projR q).eval_interval_affine hab hnoR, q.eval_interval_affine hab hnoQ,
        Dyad.sub_add_cancel_left, Dyad.sub_add_cancel_left, projR_rSlope_ge_one q h1a]
  exact hx

/-- **Existence of Direct-Product Decomposition**: every `q ∈ Stab(1)` factors as `q = projL q ∘ projR q`. -/
theorem stab1_decomp_exists {q : PAHomeo} (hq : InStab1 q) :
    (projL q).comp (projR q) = q := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.comp_eval]
  by_cases hx1 : x ≤ Dyad.one
  · rw [projR_inFR q x hx0 hx1, projL_eval_le_one q hx0 hx1]
  · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
    have h1rx : Dyad.one ≤ (projR q).eval x := by
      rw [← inFR_inStab1 (projR_inFR q)]; exact (projR q).eval_mono h1x
    rw [projL_inFL hq ((projR q).eval x) h1rx, projR_eval_ge_one hq h1x]

/-- **Uniqueness of Direct-Product Decomposition**: `q = g ∘ h` with `g ∈ F_L, h ∈ F_R` forces
    `g = projL q` and `h = projR q`. -/
theorem stab1_decomp_unique {q g h : PAHomeo} (hg : InFL g) (hh : InFR h)
    (heq : g.comp h = q) : g = projL q ∧ h = projR q := by
  have hq : InStab1 q := by rw [← heq]; exact inStab1_comp (inFL_inStab1 hg) (inFR_inStab1 hh)
  constructor
  · apply PAHomeo.ext_eval
    intro x hx0
    by_cases hx1 : x ≤ Dyad.one
    · rw [projL_eval_le_one q hx0 hx1, ← heq, PAHomeo.comp_eval, hh x hx0 hx1]
    · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
      rw [hg x h1x, projL_inFL hq x h1x]
  · apply PAHomeo.ext_eval
    intro x hx0
    by_cases hx1 : x ≤ Dyad.one
    · rw [hh x hx0 hx1, projR_inFR q x hx0 hx1]
    · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
      have h1hx : Dyad.one ≤ h.eval x := by rw [← inFR_inStab1 hh]; exact h.eval_mono h1x
      rw [projR_eval_ge_one hq h1x, ← heq, PAHomeo.comp_eval, hg (h.eval x) h1hx]

theorem projL_comp {p q : PAHomeo} (hp : InStab1 p) (hq : InStab1 q) :
    projL (p.comp q) = (projL p).comp (projL q) := by
  have hprod : ((projL p).comp (projL q)).comp ((projR p).comp (projR q)) = p.comp q := by
    calc
      ((projL p).comp (projL q)).comp ((projR p).comp (projR q))
          = (projL p).comp (((projL q).comp (projR p)).comp (projR q)) := by
            simp only [PAHomeo.comp_assoc]
      _ = (projL p).comp (((projR p).comp (projL q)).comp (projR q)) := by
            rw [fl_fr_comm (projL_inFL hq) (projR_inFR p)]
      _ = ((projL p).comp (projR p)).comp ((projL q).comp (projR q)) := by
            simp only [PAHomeo.comp_assoc]
      _ = p.comp q := by rw [stab1_decomp_exists hp, stab1_decomp_exists hq]
  exact ((stab1_decomp_unique (inFL_comp (projL_inFL hp) (projL_inFL hq))
    (inFR_comp (projR_inFR p) (projR_inFR q)) hprod).1).symm

theorem projR_comp {p q : PAHomeo} (hp : InStab1 p) (hq : InStab1 q) :
    projR (p.comp q) = (projR p).comp (projR q) := by
  have hprod : ((projL p).comp (projL q)).comp ((projR p).comp (projR q)) = p.comp q := by
    calc
      ((projL p).comp (projL q)).comp ((projR p).comp (projR q))
          = (projL p).comp (((projL q).comp (projR p)).comp (projR q)) := by
            simp only [PAHomeo.comp_assoc]
      _ = (projL p).comp (((projR p).comp (projL q)).comp (projR q)) := by
            rw [fl_fr_comm (projL_inFL hq) (projR_inFR p)]
      _ = ((projL p).comp (projR p)).comp ((projL q).comp (projR q)) := by
            simp only [PAHomeo.comp_assoc]
      _ = p.comp q := by rw [stab1_decomp_exists hp, stab1_decomp_exists hq]
  exact ((stab1_decomp_unique (inFL_comp (projL_inFL hp) (projL_inFL hq))
    (inFR_comp (projR_inFR p) (projR_inFR q)) hprod).2).symm

theorem projL_id : projL PAHomeo.id = PAHomeo.id :=
  ((stab1_decomp_unique inFL_id inFR_id (PAHomeo.comp_id PAHomeo.id)).1).symm

theorem projR_id : projR PAHomeo.id = PAHomeo.id :=
  ((stab1_decomp_unique inFL_id inFR_id (PAHomeo.comp_id PAHomeo.id)).2).symm

theorem projL_inv {q : PAHomeo} (hq : InStab1 q) : projL q.inv = (projL q).inv := by
  have hprod : (projL q).inv.comp (projR q).inv = q.inv := by
    rw [← PAHomeo.comp_inv_rev, ← fl_fr_comm (projL_inFL hq) (projR_inFR q), stab1_decomp_exists hq]
  exact ((stab1_decomp_unique (inFL_inv (projL_inFL hq)) (inFR_inv (projR_inFR q)) hprod).1).symm

theorem projR_inv {q : PAHomeo} (hq : InStab1 q) : projR q.inv = (projR q).inv := by
  have hprod : (projL q).inv.comp (projR q).inv = q.inv := by
    rw [← PAHomeo.comp_inv_rev, ← fl_fr_comm (projL_inFL hq) (projR_inFR q), stab1_decomp_exists hq]
  exact ((stab1_decomp_unique (inFL_inv (projL_inFL hq)) (inFR_inv (projR_inFR q)) hprod).2).symm

/-! ### Explicit Group Isomorphism `phiR` (`lift1`) / `phiRInv` (`unlift1`) : `F ≅ F_R` -/

def shiftKnotsUp1 (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (p.1 + Dyad.one, p.2))

def shiftKnotsDown1 (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (p.1 - Dyad.one, p.2))

theorem shiftKnotsUp1_chainLt {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (lo + Dyad.one) (shiftKnotsUp1 ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨Dyad.add_lt_add_right Dyad.one hs.1, ih hs.2⟩

theorem shiftKnotsUp1_nonzero {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (shiftKnotsUp1 ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨hnz.1, ih hnz.2⟩

theorem shiftKnotsDown1_chainLt {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (lo - Dyad.one) (shiftKnotsDown1 ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨Dyad.add_lt_add_right (-Dyad.one) hs.1, ih hs.2⟩

theorem shiftKnotsDown1_nonzero {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (shiftKnotsDown1 ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨hnz.1, ih hnz.2⟩

/-- Explicit shift-conjugation `phiR = lift(1, ·) : PAHomeo → F_R`:
    `phiR(g)(x) = x` on `[0, 1]`, and `g(x - 1) + 1` on `[1, ∞)`. -/
def phiR (g : PAHomeo) : PAHomeo :=
  let sks := shiftKnotsUp1 g.knots
  have hsks : ChainLt Dyad.one sks := by
    have h := shiftKnotsUp1_chainLt g.sorted; rw [Dyad.zero_add] at h; exact h
  if h0 : g.a0 = 0 then
    ⟨sks, ChainLt.weaken (by decide : Dyad.zero < Dyad.one) hsks, shiftKnotsUp1_nonzero g.nonzero⟩
  else
    ⟨(Dyad.one, g.a0) :: sks, ⟨by decide, hsks⟩, ⟨h0, shiftKnotsUp1_nonzero g.nonzero⟩⟩

/-- Explicit inverse shift-conjugation `phiRInv = unlift(1, ·) : F_R → PAHomeo`:
    `phiRInv(h)(t) = h(t + 1) - 1` on `[0, ∞)`. -/
def phiRInv (h : PAHomeo) : PAHomeo :=
  let rks := knotsGt Dyad.one h.knots
  ⟨shiftKnotsDown1 rks,
   by change ChainLt Dyad.zero (shiftKnotsDown1 rks)
      rw [← Dyad.sub_self Dyad.one]
      exact shiftKnotsDown1_chainLt (knotsGt_chainLt Dyad.one h.sorted),
   shiftKnotsDown1_nonzero (knotsGt_nonzero Dyad.one h.nonzero)⟩

theorem sumJumps_shiftKnotsUp1 (ks : List (Dyad × Int)) :
    sumJumps (shiftKnotsUp1 ks) = sumJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change j + sumJumps (shiftKnotsUp1 rest) = j + sumJumps rest
    rw [ih]

theorem sumJumpsGt_shiftKnotsUp1 (ks : List (Dyad × Int)) (x : Dyad) :
    sumJumpsGt (shiftKnotsUp1 ks) x = sumJumpsGt ks (x - Dyad.one) := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    have hiff : x < xk + Dyad.one ↔ x - Dyad.one < xk := by
      constructor
      · intro h
        have h1 := Dyad.add_lt_add_right (-Dyad.one) h
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, Dyad.sub_add_cancel] at h1; exact h1
      · intro h
        have h1 := Dyad.add_lt_add_right Dyad.one h
        rw [Dyad.add_comm (x - Dyad.one), Dyad.add_sub_cancel] at h1; exact h1
    change (if x < xk + Dyad.one then jk else 0) + sumJumpsGt (shiftKnotsUp1 rest) x =
      (if x - Dyad.one < xk then jk else 0) + sumJumpsGt rest (x - Dyad.one)
    by_cases hc : x < xk + Dyad.one
    · rw [if_pos hc, if_pos (hiff.mp hc), ih]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), ih]

theorem sumJumpsGt_shiftKnotsDown1 (ks : List (Dyad × Int)) (t : Dyad) :
    sumJumpsGt (shiftKnotsDown1 ks) t = sumJumpsGt ks (t + Dyad.one) := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    have hiff : t < xk - Dyad.one ↔ t + Dyad.one < xk := by
      constructor
      · intro h
        have h1 := Dyad.add_lt_add_right Dyad.one h
        rw [Dyad.add_comm (xk - Dyad.one), Dyad.add_sub_cancel] at h1; exact h1
      · intro h
        have h1 := Dyad.add_lt_add_right (-Dyad.one) h
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, Dyad.sub_add_cancel] at h1; exact h1
    change (if t < xk - Dyad.one then jk else 0) + sumJumpsGt (shiftKnotsDown1 rest) t =
      (if t + Dyad.one < xk then jk else 0) + sumJumpsGt rest (t + Dyad.one)
    by_cases hc : t < xk - Dyad.one
    · rw [if_pos hc, if_pos (hiff.mp hc), ih]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), ih]

theorem phiR_inFR (g : PAHomeo) : InFR (phiR g) := by
  rw [inFR_iff_a0_knots]
  constructor
  · change - sumJumps (phiR g).knots = 0
    unfold phiR; dsimp only
    by_cases h0 : g.a0 = 0
    · rw [dif_pos h0]; dsimp only; rw [sumJumps_shiftKnotsUp1]; unfold PAHomeo.a0 at h0; omega
    · rw [dif_neg h0]; dsimp only; simp only [sumJumps, sumJumps_shiftKnotsUp1]; unfold PAHomeo.a0; omega
  · intro p hp
    unfold phiR at hp; dsimp only at hp
    have hmem : ∀ q ∈ shiftKnotsUp1 g.knots, Dyad.one ≤ q.1 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
      have hrpos : Dyad.zero < r.1 := ChainLt.mem_gt g.sorted hr
      have h1 := Dyad.add_lt_add_right Dyad.one hrpos
      rw [Dyad.zero_add] at h1; exact Dyad.le_of_lt h1
    by_cases h0 : g.a0 = 0
    · rw [dif_pos h0] at hp; exact hmem p hp
    · rw [dif_neg h0] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Dyad.le_refl Dyad.one
      · exact hmem p htl

theorem phiR_rSlope_ge_one (g : PAHomeo) {x : Dyad} (hx : Dyad.one ≤ x) :
    (phiR g).rSlope x = g.rSlope (x - Dyad.one) := by
  unfold phiR PAHomeo.rSlope; dsimp only
  have hn1 : ¬ (x < Dyad.one) := Dyad.not_lt.mpr hx
  by_cases h0 : g.a0 = 0
  · rw [dif_pos h0, sumJumpsGt_shiftKnotsUp1]
  · rw [dif_neg h0]; simp only [sumJumpsGt, hn1, ite_false, Int.zero_add]
    rw [sumJumpsGt_shiftKnotsUp1]

theorem phiR_eval_ge_one (g : PAHomeo) {x : Dyad} (hx : Dyad.one ≤ x) :
    (phiR g).eval x = g.eval (x - Dyad.one) + Dyad.one := by
  let sks := shiftKnotsUp1 g.knots
  have hsks : ChainLt Dyad.one sks := by
    have h := shiftKnotsUp1_chainLt g.sorted; rw [Dyad.zero_add] at h; exact h
  apply eq_on_grid (phiR g).eval (fun t => g.eval (t - Dyad.one) + Dyad.one)
    Dyad.one (sks.map Prod.fst) (keys_of_chainLt hsks)
  · rw [inFR_inStab1 (phiR_inFR g), Dyad.sub_self, g.eval_zero, Dyad.zero_add]
  · intro a b h1a hab hno
    have hnoP : ∀ p ∈ (phiR g).knots, p.1 ≤ a ∨ b ≤ p.1 := by
      intro p hp
      unfold phiR at hp; dsimp only at hp
      by_cases h0 : g.a0 = 0
      · rw [dif_pos h0] at hp; exact hno p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      · rw [dif_neg h0] at hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact Or.inl h1a
        · exact hno p.1 (List.mem_map.mpr ⟨p, htl, rfl⟩)
    have hnoG : ∀ p ∈ g.knots, p.1 ≤ a - Dyad.one ∨ b - Dyad.one ≤ p.1 := by
      intro p hp
      have hm : p.1 + Dyad.one ∈ sks.map Prod.fst :=
        List.mem_map.mpr ⟨(p.1 + Dyad.one, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
      rcases hno (p.1 + Dyad.one) hm with h1 | h2
      · left
        have h' := Dyad.add_le_add_right (-Dyad.one) h1
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, Dyad.sub_add_cancel] at h'; exact h'
      · right
        have h' := Dyad.add_le_add_right (-Dyad.one) h2
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, Dyad.sub_add_cancel] at h'; exact h'
    have hsub_eq : (b - Dyad.one) - (a - Dyad.one) = b - a := Dyad.sub_sub_sub_right a b Dyad.one
    have hp := (phiR g).eval_interval_affine hab hnoP
    have hle_sub : a - Dyad.one ≤ b - Dyad.one := Dyad.add_le_add_right (-Dyad.one) hab
    have hg := g.eval_interval_affine hle_sub hnoG
    have hsub_plus : ∀ u v : Dyad, (u + Dyad.one) - (v + Dyad.one) = u - v := by
      intro u v
      rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc,
          Dyad.add_comm (-v) (-Dyad.one), ← Dyad.add_assoc Dyad.one,
          Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
    rw [hp, Dyad.sub_add_cancel_left, phiR_rSlope_ge_one g h1a,
        hsub_plus, hg, Dyad.sub_add_cancel_left, hsub_eq]
  exact hx

theorem phiRInv_eval {h : PAHomeo} (hh : InFR h) {t : Dyad} (ht : Dyad.zero ≤ t) :
    (phiRInv h).eval t = h.eval (t + Dyad.one) - Dyad.one := by
  have hks := (phiRInv h).sorted
  apply eq_on_grid (phiRInv h).eval (fun u => h.eval (u + Dyad.one) - Dyad.one)
    Dyad.zero ((phiRInv h).knots.map Prod.fst) (keys_of_chainLt hks)
  · rw [(phiRInv h).eval_zero, Dyad.zero_add, inFR_inStab1 hh, Dyad.sub_self]
  · intro a b ha0 hab hno
    have hnoI : ∀ p ∈ (phiRInv h).knots, p.1 ≤ a ∨ b ≤ p.1 := fun p hp =>
      hno p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hnoH : ∀ p ∈ h.knots, p.1 ≤ a + Dyad.one ∨ b + Dyad.one ≤ p.1 := by
      intro p hp
      by_cases hp1 : Dyad.one < p.1
      · have hmem : p ∈ knotsGt Dyad.one h.knots := by
          have haux : ∀ zs : List (Dyad × Int), p ∈ zs → Dyad.one < p.1 → p ∈ knotsGt Dyad.one zs := by
            intro zs hzs hgt; induction zs with
            | nil => cases hzs
            | cons r rs ihr =>
              rcases r with ⟨rx, rj⟩; unfold knotsGt
              rcases List.mem_cons.mp hzs with rfl | htl
              · rw [if_pos hgt]; exact List.mem_cons_self ..
              · by_cases hc : Dyad.one < rx
                · rw [if_pos hc]; exact List.mem_cons_of_mem _ (ihr htl)
                · rw [if_neg hc]; exact ihr htl
          exact haux h.knots hp hp1
        have hm2 : p.1 - Dyad.one ∈ (phiRInv h).knots.map Prod.fst :=
          List.mem_map.mpr ⟨(p.1 - Dyad.one, p.2), List.mem_map.mpr ⟨p, hmem, rfl⟩, rfl⟩
        rcases hno (p.1 - Dyad.one) hm2 with h1 | h2
        · left
          have h' := Dyad.add_le_add_right Dyad.one h1
          rw [Dyad.add_comm (p.1 - Dyad.one), Dyad.add_sub_cancel] at h'; exact h'
        · right
          have h' := Dyad.add_le_add_right Dyad.one h2
          rw [Dyad.add_comm (p.1 - Dyad.one), Dyad.add_sub_cancel] at h'; exact h'
      · left
        have hle1 : p.1 ≤ Dyad.one := Dyad.not_lt.mp hp1
        have h1a : Dyad.one ≤ a + Dyad.one := by
          have h' := Dyad.add_le_add_right Dyad.one ha0; rw [Dyad.zero_add] at h'; exact h'
        exact Dyad.le_trans hle1 h1a
    have hrsl : (phiRInv h).rSlope a = h.rSlope (a + Dyad.one) := by
      unfold phiRInv PAHomeo.rSlope
      rw [sumJumpsGt_shiftKnotsDown1, sumJumpsGt_knotsGt_of_ge h.knots (by
        have h' := Dyad.add_le_add_right Dyad.one ha0; rw [Dyad.zero_add] at h'; exact h')]
    have hsub_sub : ∀ u v : Dyad, (u - Dyad.one) - (v - Dyad.one) = u - v :=
      fun u v => Dyad.sub_sub_sub_right v u Dyad.one
    have hadd_sub : (b + Dyad.one) - (a + Dyad.one) = b - a := by
      rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc,
          Dyad.add_comm (-a) (-Dyad.one), ← Dyad.add_assoc Dyad.one,
          Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
    have hi := (phiRInv h).eval_interval_affine hab hnoI
    have hh_ev := h.eval_interval_affine (Dyad.add_le_add_right Dyad.one hab) hnoH
    rw [hi, Dyad.sub_add_cancel_left, hrsl, hsub_sub, hh_ev, Dyad.sub_add_cancel_left, hadd_sub]
  exact ht

theorem phiRInv_phiR (g : PAHomeo) : phiRInv (phiR g) = g := by
  apply PAHomeo.ext_eval
  intro t ht
  rw [phiRInv_eval (phiR_inFR g) ht]
  have h1t : Dyad.one ≤ t + Dyad.one := by
    have h := Dyad.add_le_add_right Dyad.one ht; rw [Dyad.zero_add] at h; exact h
  rw [phiR_eval_ge_one g h1t, Dyad.sub_add_cancel, Dyad.sub_add_cancel]

theorem phiR_phiRInv {h : PAHomeo} (hh : InFR h) : phiR (phiRInv h) = h := by
  apply PAHomeo.ext_eval
  intro x hx0
  by_cases hx1 : x ≤ Dyad.one
  · rw [phiR_inFR _ x hx0 hx1, hh x hx0 hx1]
  · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
    have h0sub : Dyad.zero ≤ x - Dyad.one := (Dyad.sub_nonneg_iff Dyad.one x).mpr h1x
    rw [phiR_eval_ge_one _ h1x, phiRInv_eval hh h0sub,
        Dyad.add_comm (x - Dyad.one) Dyad.one, Dyad.add_sub_cancel,
        Dyad.add_comm (h.eval x - Dyad.one) Dyad.one, Dyad.add_sub_cancel]

theorem phiR_comp (g₁ g₂ : PAHomeo) : phiR (g₁.comp g₂) = (phiR g₁).comp (phiR g₂) := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.comp_eval]
  by_cases hx1 : x ≤ Dyad.one
  · rw [phiR_inFR _ x hx0 hx1, phiR_inFR _ x hx0 hx1, phiR_inFR _ x hx0 hx1]
  · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
    have h0sub : Dyad.zero ≤ x - Dyad.one := (Dyad.sub_nonneg_iff Dyad.one x).mpr h1x
    have h1g2 : Dyad.one ≤ g₂.eval (x - Dyad.one) + Dyad.one := by
      have h := Dyad.add_le_add_right Dyad.one (g₂.eval_nonneg h0sub); rw [Dyad.zero_add] at h; exact h
    rw [phiR_eval_ge_one _ h1x, phiR_eval_ge_one _ h1x, phiR_eval_ge_one _ h1g2,
        Dyad.sub_add_cancel, PAHomeo.comp_eval]

theorem phiR_id : phiR PAHomeo.id = PAHomeo.id := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.eval_id]
  by_cases hx1 : x ≤ Dyad.one
  · exact phiR_inFR _ x hx0 hx1
  · rw [phiR_eval_ge_one _ (Dyad.le_of_lt (Dyad.not_le.mp hx1)), PAHomeo.eval_id,
        Dyad.add_comm (x - Dyad.one), Dyad.add_sub_cancel]

theorem phiR_tailShift (g : PAHomeo) : (phiR g).tailShift = g.tailShift := by
  let M := g.maxKnot + Dyad.one
  apply PAHomeo.tailShift_of_eventually_add (phiR g) M g.tailShift
  intro x hx
  have h1M : Dyad.one ≤ M := by
    have h := Dyad.add_le_add_right Dyad.one g.maxKnot_nonneg; rw [Dyad.zero_add] at h; exact h
  have h1x : Dyad.one ≤ x := Dyad.le_trans h1M hx
  have hmax : g.maxKnot ≤ x - Dyad.one := by
    have h := Dyad.add_le_add_right (-Dyad.one) hx
    rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, Dyad.sub_add_cancel] at h; exact h
  rw [phiR_eval_ge_one g h1x, g.eval_tail hmax, Dyad.add_assoc,
      Dyad.add_comm g.tailShift Dyad.one, ← Dyad.add_assoc,
      Dyad.add_comm (x - Dyad.one) Dyad.one, Dyad.add_sub_cancel]

theorem phiR_isIntegerTail_iff (g : PAHomeo) : (phiR g).IsIntegerTail ↔ g.IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail; rw [phiR_tailShift]

theorem phiR_genX (m : Nat) : phiR (genX m) = genX (m + 1) := by
  apply PAHomeo.ext_eval
  intro x hx0
  by_cases hx1 : x ≤ Dyad.one
  · rw [phiR_inFR _ x hx0 hx1, genX_eval (m + 1) hx0]
    have hle : x ≤ Dyad.ofNat (m + 1) :=
      Dyad.le_trans hx1 ((Dyad.ofNat_le_iff 1 (m + 1)).mpr (by omega))
    rw [if_pos hle]
  · have h1x : Dyad.one ≤ x := Dyad.le_of_lt (Dyad.not_le.mp hx1)
    have h0sub : Dyad.zero ≤ x - Dyad.one := (Dyad.sub_nonneg_iff Dyad.one x).mpr h1x
    rw [phiR_eval_ge_one _ h1x, genX_eval m h0sub, genX_eval (m + 1) hx0]
    have hiff : ∀ k : Nat, x - Dyad.one ≤ Dyad.ofNat k ↔ x ≤ Dyad.ofNat (k + 1) := by
      intro k
      have hk : Dyad.ofNat k + Dyad.one = Dyad.ofNat (k + 1) := Dyad.ofNat_add_ofNat k 1
      constructor
      · intro h
        have h1 := Dyad.add_le_add_right Dyad.one h
        rw [Dyad.add_comm (x - Dyad.one), Dyad.add_sub_cancel, hk] at h1; exact h1
      · intro h
        have h1 := Dyad.add_le_add_right (-Dyad.one) h
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, ← hk, Dyad.sub_add_cancel] at h1; exact h1
    by_cases hxm : x ≤ Dyad.ofNat (m + 1)
    · rw [if_pos ((hiff m).mpr hxm), if_pos hxm, Dyad.add_comm (x - Dyad.one), Dyad.add_sub_cancel]
    · rw [if_neg (fun h => hxm ((hiff m).mp h)), if_neg hxm]
      by_cases hxm2 : x ≤ Dyad.ofNat (m + 2)
      · rw [if_pos ((hiff (m + 1)).mpr hxm2), if_pos hxm2]
        have hsub_eq : (x - Dyad.one) - Dyad.ofNat m = x - Dyad.ofNat (m + 1) := by
          have hm1 : Dyad.ofNat (m + 1) = Dyad.ofNat m + Dyad.one := (Dyad.ofNat_add_ofNat m 1).symm
          rw [hm1, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg,
              Dyad.neg_add, Dyad.add_assoc, Dyad.add_comm (-Dyad.one) (-Dyad.ofNat m)]
        have hm1_add : Dyad.ofNat m + Dyad.one = Dyad.ofNat (m + 1) := Dyad.ofNat_add_ofNat m 1
        rw [hsub_eq, Dyad.add_assoc, Dyad.add_comm (Dyad.mulPow2 1 _), ← Dyad.add_assoc, hm1_add]
      · rw [if_neg (fun h => hxm2 ((hiff (m + 1)).mp h)), if_neg hxm2]
        rw [Dyad.add_comm (x - Dyad.one) Dyad.one, Dyad.add_sub_cancel]

/-! ### Explicit Group Isomorphism `phiL` / `phiLInv` : `ThompsonF ≅ F_L`
        (via Brown–Geoghegan Dyadic Staircase Conjugation `φ : [0, ∞) ≃ [0, 1)`) -/

/-- List `[N, N-1, ..., 1]` of positive natural numbers `1 ≤ m ≤ N`. -/
def natRange1 : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: natRange1 n

theorem mem_natRange1_iff (N m : Nat) : m ∈ natRange1 N ↔ 1 ≤ m ∧ m ≤ N := by
  induction N with
  | zero => simp [natRange1]; omega
  | succ N ih =>
    simp only [natRange1, List.mem_cons, ih]; omega

/-- Candidate positive grid for `phiL g = φ ∘ g ∘ φ⁻¹` (extended by `id` on `[1, ∞)`). -/
def phiLGrid (g : ThompsonF) : List Dyad :=
  let b := g.shInf
  let N := g.val.maxKnot.floorNat + 1 + b.natAbs
  let M := ((N : Int) + b).toNat
  sortPosKeys (
    Dyad.one ::
    (g.val.knots.map (fun p => staircase p.1)) ++
    ((natRange1 N).map (fun m => staircase (Dyad.ofNat m))) ++
    ((natRange1 M).map (fun m => staircase (g.val.inv.eval (Dyad.ofNat m))))
  )

/-- Exact right log-slope of `phiL g` at `y ≥ 0`. -/
def phiLSlope (g : ThompsonF) (y : Dyad) : Int :=
  if y < Dyad.one then
    let x := staircaseInv y
    g.val.rSlope x + (x.floorNat : Int) - ((g.val.eval x).floorNat : Int)
  else
    0

/-- Target pointwise function `φ ∘ g ∘ φ⁻¹` on `[0, 1)`, identity on `[1, ∞)`. -/
def phiLFn (g : ThompsonF) (y : Dyad) : Dyad :=
  if y < Dyad.one then staircase (g.val.eval (staircaseInv y)) else y

/-- **Explicit Constructive Group Isomorphism `phiL : ThompsonF → F_L`**
    (`φ ∘ g ∘ φ⁻¹` on `[0, 1)`, identity on `[1, ∞)`). -/
def phiL (g : ThompsonF) : PAHomeo :=
  PAHomeo.ofGrid (phiLGrid g) (sortPosKeys_chainLt _) (phiLSlope g)

theorem phiL_eval (g : ThompsonF) {y : Dyad} (hy : Dyad.zero ≤ y) :
    (phiL g).eval y = phiLFn g y := by
  let b := g.shInf
  let N := g.val.maxKnot.floorNat + 1 + b.natAbs
  let M := ((N : Int) + b).toNat
  have hN_pos : 1 ≤ N := by omega
  have hNb : 0 ≤ (N : Int) + b := by omega
  have hM_eq : (M : Int) = (N : Int) + b := Int.toNat_of_nonneg hNb
  have hmax_lt_N : g.val.maxKnot < Dyad.ofNat N := by
    have h1 := Dyad.lt_ofNat_floorNat_succ g.val.maxKnot_nonneg
    have h2 : Dyad.ofNat (g.val.maxKnot.floorNat + 1) ≤ Dyad.ofNat N :=
      (Dyad.ofNat_le_iff _ _).mpr (by omega)
    exact Dyad.lt_of_lt_of_le h1 h2
  have h1_mem : Dyad.one ∈ phiLGrid g := by
    apply mem_sortPosKeys_of_pos _ (by decide)
    exact List.mem_cons_self ..
  have hlast : lastSlopeFromGrid (phiLSlope g Dyad.zero) (phiLSlope g) (phiLGrid g) = 0 := by
    apply lastSlopeFromGrid_eq_of_zero_after (sortPosKeys_chainLt _) _ _ h1_mem
    intro p _ hp1
    unfold phiLSlope; rw [if_neg (Dyad.not_lt.mpr hp1)]
  have hN_mem : staircase (Dyad.ofNat N) ∈ phiLGrid g := by
    have hpos : Dyad.zero < staircase (Dyad.ofNat N) := by
      rw [← staircase_zero]
      exact staircase_strictMono (Dyad.le_refl Dyad.zero) ((Dyad.ofNat_lt_iff 0 N).mpr (by omega))
    apply mem_sortPosKeys_of_pos _ hpos
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨N, (mem_natRange1_iff N N).mpr ⟨hN_pos, Nat.le_refl N⟩, rfl⟩
  have htail_fn : ∀ t : Dyad, staircase (Dyad.ofNat N) ≤ t → t ≤ Dyad.one →
      phiLFn g t = Dyad.one - Dyad.mulPow2 (-b) (Dyad.one - t) := by
    intro t htN ht1
    rcases Dyad.le_iff_lt_or_eq.mp ht1 with hlt1 | rfl
    · have ht0 : Dyad.zero ≤ t :=
        Dyad.le_trans (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))).1 htN
      unfold phiLFn; rw [if_pos hlt1]
      let xt := staircaseInv t
      have hxt0 : Dyad.zero ≤ xt := staircaseInv_nonneg ht0 hlt1
      have hNxt : Dyad.ofNat N ≤ xt := by
        rcases Dyad.le_iff_lt_or_eq.mp htN with hltN | heqN
        · have h := staircaseInv_strictMono
            (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))).1 hltN hlt1
          rw [staircaseInv_staircase ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))] at h
          exact Dyad.le_of_lt h
        · simp only [xt]
          rw [← heqN, staircaseInv_staircase ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))]
          exact Dyad.le_refl _
      have hmax_le : g.val.maxKnot ≤ xt := Dyad.le_trans (Dyad.le_of_lt hmax_lt_N) hNxt
      rw [g.val.eval_tail hmax_le, g.tailShift_eq]
      have hflN : N ≤ xt.floorNat := by
        have h := Dyad.lt_of_le_of_lt hNxt (Dyad.lt_ofNat_floorNat_succ hxt0)
        have hnat := (Dyad.ofNat_lt_iff N (xt.floorNat + 1)).mp h; omega
      rw [staircase_add_ofInt hxt0 b (by omega), staircase_staircaseInv ht0 hlt1]
    · unfold phiLFn
      rw [if_neg (Dyad.lt_irrefl Dyad.one), Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.sub_zero]
  apply PAHomeo.ofGrid_eval_at_grid (phiLGrid g) (sortPosKeys_chainLt _) (phiLSlope g) hlast (phiLFn g)
  · unfold phiLFn
    rw [if_pos (by decide : Dyad.zero < Dyad.one), staircaseInv_zero, g.val.eval_zero, staircase_zero]
  · intro a c ha_grid hac hno
    have ha0 : Dyad.zero ≤ a := by
      rcases ha_grid with rfl | hmem
      · exact Dyad.le_refl Dyad.zero
      · exact Dyad.le_of_lt (ChainLtKeys.mem_gt (sortPosKeys_chainLt _) hmem)
    rcases Dyad.le_iff_lt_or_eq.mp hac with hlt | rfl
    · rcases hno Dyad.one h1_mem with h1a | hc1
      · have hna : ¬ (a < Dyad.one) := Dyad.not_lt.mpr h1a
        have hnc : ¬ (c < Dyad.one) := Dyad.not_lt.mpr (Dyad.le_trans h1a (Dyad.le_of_lt hlt))
        simp only [phiLFn, phiLSlope, hna, hnc, ite_false]
        rw [Dyad.mulPow2_zero_exp, Dyad.add_sub_cancel]
      · have ha1 : a < Dyad.one := Dyad.lt_of_lt_of_le hlt hc1
        rcases hno (staircase (Dyad.ofNat N)) hN_mem with hNa | hcN
        · -- Tail region: `φ(N) ≤ a < c ≤ 1`
          let xa := staircaseInv a
          have hxa0 : Dyad.zero ≤ xa := staircaseInv_nonneg ha0 ha1
          have hNxa : Dyad.ofNat N ≤ xa := by
            rcases Dyad.le_iff_lt_or_eq.mp hNa with hltN | heqN
            · have h := staircaseInv_strictMono
                (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))).1 hltN ha1
              rw [staircaseInv_staircase ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))] at h
              exact Dyad.le_of_lt h
            · simp only [xa]
              rw [← heqN, staircaseInv_staircase ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))]
              exact Dyad.le_refl _
          have hrsl0 : g.val.rSlope xa = 0 := by
            unfold PAHomeo.rSlope
            have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, p.1 ≤ xa) → sumJumpsGt ks xa = 0 := by
              intro ks hks; induction ks with
              | nil => rfl
              | cons p rest ih =>
                rcases p with ⟨xk, jk⟩
                have hng : ¬ (xa < xk) := Dyad.not_lt.mpr (hks (xk, jk) (List.mem_cons_self ..))
                simp only [sumJumpsGt, hng, ite_false, Int.zero_add]
                exact ih (fun r hr => hks r (List.mem_cons_of_mem _ hr))
            rw [haux g.val.knots (fun p hp =>
              Dyad.le_trans (g.val.knot_le_maxKnot hp) (Dyad.le_trans (Dyad.le_of_lt hmax_lt_N) hNxa))]
            rfl
          have hflN : N ≤ xa.floorNat := by
            have h := Dyad.lt_of_le_of_lt hNxa (Dyad.lt_ofNat_floorNat_succ hxa0)
            have hnat := (Dyad.ofNat_lt_iff N (xa.floorNat + 1)).mp h; omega
          have hgeval : g.val.eval xa = xa + Dyad.ofInt b := by
            rw [g.val.eval_tail (Dyad.le_trans (Dyad.le_of_lt hmax_lt_N) hNxa), g.tailShift_eq]
          have hfl_g : ((g.val.eval xa).floorNat : Int) = (xa.floorNat : Int) + b := by
            rw [hgeval]; exact Dyad.floorNat_add_ofInt hxa0 b (by omega)
          have hslope : phiLSlope g a = -b := by
            unfold phiLSlope; rw [if_pos ha1]; dsimp only
            change g.val.rSlope xa + (xa.floorNat : Int) - ((g.val.eval xa).floorNat : Int) = -b
            rw [hrsl0, hfl_g]; omega
          rw [hslope, htail_fn c (Dyad.le_trans hNa (Dyad.le_of_lt hlt)) hc1,
              htail_fn a hNa (Dyad.le_of_lt ha1)]
          -- `(1 - 2^{-b}(1 - a)) + 2^{-b}(c - a) = 1 - 2^{-b}(1 - c)`
          have hca : (Dyad.one - a) - (Dyad.one - c) = c - a := by
            rw [Dyad.sub_eq_add_neg (Dyad.one - a), Dyad.neg_sub, Dyad.sub_eq_add_neg,
                Dyad.sub_eq_add_neg, Dyad.add_comm Dyad.one (-a), Dyad.add_assoc (-a) Dyad.one,
                ← Dyad.add_assoc Dyad.one c (-Dyad.one), Dyad.add_comm Dyad.one c,
                Dyad.add_assoc c Dyad.one (-Dyad.one), Dyad.add_neg_self, Dyad.add_zero,
                Dyad.add_comm (-a) c, ← Dyad.sub_eq_add_neg]
          have hstep_tail : (Dyad.one - Dyad.mulPow2 (-b) (Dyad.one - a)) + Dyad.mulPow2 (-b) (c - a) =
              Dyad.one - Dyad.mulPow2 (-b) (Dyad.one - c) := by
            have h1 : Dyad.mulPow2 (-b) (c - a) =
                Dyad.mulPow2 (-b) (Dyad.one - a) - Dyad.mulPow2 (-b) (Dyad.one - c) := by
              rw [← hca, Dyad.mulPow2_sub]
            have h2 : ∀ U V : Dyad, (Dyad.one - U) + (U - V) = Dyad.one - V := by
              intro U V
              rw [Dyad.sub_eq_add_neg Dyad.one U, Dyad.sub_eq_add_neg U V,
                  Dyad.add_assoc Dyad.one, ← Dyad.add_assoc (-U) U (-V),
                  Dyad.neg_add_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
            rw [h1, h2]
          exact hstep_tail.symm
        · -- Bounded region: `0 ≤ a < c ≤ φ(N) < 1`
          have hc_lt1 : c < Dyad.one :=
            Dyad.lt_of_le_of_lt hcN (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))).2
          let xa := staircaseInv a
          let xc := staircaseInv c
          have hxa0 : Dyad.zero ≤ xa := staircaseInv_nonneg ha0 ha1
          have hxc0 : Dyad.zero ≤ xc := staircaseInv_nonneg (Dyad.le_trans ha0 (Dyad.le_of_lt hlt)) hc_lt1
          have hxac : xa < xc := staircaseInv_strictMono ha0 hlt hc_lt1
          have hxcN : xc ≤ Dyad.ofNat N := by
            rcases Dyad.le_iff_lt_or_eq.mp hcN with hltN | heqN
            · have h := staircaseInv_strictMono (Dyad.le_trans ha0 (Dyad.le_of_lt hlt)) hltN
                (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))).2
              rw [staircaseInv_staircase ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))] at h
              exact Dyad.le_of_lt h
            · simp only [xc]
              rw [heqN, staircaseInv_staircase ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))]
              exact Dyad.le_refl _
          -- 1. `xa` and `xc` lie in the same unit interval `[n, n + 1]`
          let n := xa.floorNat
          have hxa_lo : Dyad.ofNat n ≤ xa := Dyad.ofNat_floorNat_le hxa0
          have hxa_hi : xa < Dyad.ofNat (n + 1) := Dyad.lt_ofNat_floorNat_succ hxa0
          have hxc_hi : xc ≤ Dyad.ofNat (n + 1) := by
            by_cases hc_le : xc ≤ Dyad.ofNat (n + 1)
            · exact hc_le
            · have hgt : Dyad.ofNat (n + 1) < xc := Dyad.not_le.mp hc_le
              have hn1N : n + 1 ≤ N := by
                have h := Dyad.lt_of_lt_of_le hgt hxcN
                exact Nat.le_of_lt ((Dyad.ofNat_lt_iff (n + 1) N).mp h)
              have hmem : staircase (Dyad.ofNat (n + 1)) ∈ phiLGrid g := by
                have hpos : Dyad.zero < staircase (Dyad.ofNat (n + 1)) := by
                  rw [← staircase_zero]
                  exact staircase_strictMono (Dyad.le_refl Dyad.zero) ((Dyad.ofNat_lt_iff 0 (n + 1)).mpr (by omega))
                apply mem_sortPosKeys_of_pos _ hpos
                apply List.mem_cons_of_mem; apply List.mem_append_left; apply List.mem_append_right
                exact List.mem_map.mpr ⟨n + 1, (mem_natRange1_iff N (n + 1)).mpr ⟨by omega, hn1N⟩, rfl⟩
              have hlt1 : a < staircase (Dyad.ofNat (n + 1)) := by
                rw [← staircase_staircaseInv ha0 ha1]
                exact staircase_strictMono hxa0 hxa_hi
              have hlt2 : staircase (Dyad.ofNat (n + 1)) < c := by
                rw [← staircase_staircaseInv (Dyad.le_trans ha0 (Dyad.le_of_lt hlt)) hc_lt1]
                exact staircase_strictMono ((Dyad.ofNat_le_iff 0 (n + 1)).mpr (Nat.zero_le _)) hgt
              rcases hno _ hmem with hle | hge
              · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hlt1 hle))
              · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hge hlt2))
          have hstep1 : xc - xa = Dyad.mulPow2 ((n + 1 : Nat) : Int) (c - a) := by
            have ha_eq : a = staircase xa := (staircase_staircaseInv ha0 ha1).symm
            have hc_eq : c = staircase xc :=
              (staircase_staircaseInv (Dyad.le_trans ha0 (Dyad.le_of_lt hlt)) hc_lt1).symm
            have hst_a := staircase_on_unit hxa_lo (Dyad.le_of_lt hxa_hi)
            have hst_c := staircase_on_unit (Dyad.le_trans hxa_lo (Dyad.le_of_lt hxac)) hxc_hi
            have hca : c - a = Dyad.mulPow2 (-((n + 1 : Nat) : Int)) (xc - xa) := by
              rw [hc_eq, ha_eq, hst_c, hst_a]
              have hcancel : ∀ U V W : Dyad, (U + V) - (U + W) = V - W := by
                intro U V W
                rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_comm U V, Dyad.add_assoc,
                    ← Dyad.add_assoc U (-U), Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
              rw [hcancel, ← Dyad.mulPow2_sub, Dyad.sub_sub_sub_right]
            rw [hca, Dyad.mulPow2_mulPow2]
            have h0 : ((n + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = 0 := by omega
            rw [h0, Dyad.mulPow2_zero_exp]
          -- 2. No knot of `g` strictly in `(xa, xc)`
          have hnoG : ∀ p ∈ g.val.knots, p.1 ≤ xa ∨ xc ≤ p.1 := by
            intro p hp
            have hp0 : Dyad.zero < p.1 := ChainLt.mem_gt g.val.sorted hp
            have hpos : Dyad.zero < staircase p.1 := by
              rw [← staircase_zero]; exact staircase_strictMono (Dyad.le_refl Dyad.zero) hp0
            have hmem : staircase p.1 ∈ phiLGrid g := by
              apply mem_sortPosKeys_of_pos _ hpos
              apply List.mem_cons_of_mem; apply List.mem_append_left; apply List.mem_append_left
              exact List.mem_map.mpr ⟨p, hp, rfl⟩
            rcases hno (staircase p.1) hmem with hle | hge
            · left
              by_cases h : p.1 ≤ xa
              · exact h
              · have hst := staircase_strictMono hxa0 (Dyad.not_le.mp h)
                rw [staircase_staircaseInv ha0 ha1] at hst
                exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hst hle))
            · right
              by_cases h : xc ≤ p.1
              · exact h
              · have hst := staircase_strictMono (Dyad.le_of_lt hp0) (Dyad.not_le.mp h)
                rw [staircase_staircaseInv (Dyad.le_trans ha0 (Dyad.le_of_lt hlt)) hc_lt1] at hst
                exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hge hst))
          have hstep2 : g.val.eval xc - g.val.eval xa = Dyad.mulPow2 (g.val.rSlope xa) (xc - xa) := by
            rw [g.val.eval_interval_affine (Dyad.le_of_lt hxac) hnoG, Dyad.sub_add_cancel_left]
          -- 3. `g(xa)` and `g(xc)` lie in the same unit interval `[m, m + 1]`
          let m := (g.val.eval xa).floorNat
          have hga0 : Dyad.zero ≤ g.val.eval xa := g.val.eval_nonneg hxa0
          have hga_lo : Dyad.ofNat m ≤ g.val.eval xa := Dyad.ofNat_floorNat_le hga0
          have hga_hi : g.val.eval xa < Dyad.ofNat (m + 1) := Dyad.lt_ofNat_floorNat_succ hga0
          have hgcM : g.val.eval xc ≤ Dyad.ofNat M := by
            have h1 := g.val.eval_mono hxcN
            rw [g.val.eval_tail (Dyad.le_of_lt hmax_lt_N), g.tailShift_eq] at h1
            have heqM : Dyad.ofNat N + Dyad.ofInt b = Dyad.ofNat M := by
              change Dyad.ofInt (N : Int) + Dyad.ofInt b = Dyad.ofInt (M : Int)
              rw [Dyad.ofInt_add, hM_eq]
            rw [heqM] at h1; exact h1
          have hgc_hi : g.val.eval xc ≤ Dyad.ofNat (m + 1) := by
            by_cases hc_le : g.val.eval xc ≤ Dyad.ofNat (m + 1)
            · exact hc_le
            · have hgt : Dyad.ofNat (m + 1) < g.val.eval xc := Dyad.not_le.mp hc_le
              have hm1M : m + 1 ≤ M := by
                have h := Dyad.lt_of_lt_of_le hgt hgcM
                exact Nat.le_of_lt ((Dyad.ofNat_lt_iff (m + 1) M).mp h)
              let u := g.val.inv.eval (Dyad.ofNat (m + 1))
              have hu0 : Dyad.zero < u :=
                g.val.inv.eval_pos_of_pos ((Dyad.ofNat_lt_iff 0 (m + 1)).mpr (by omega))
              have hpos : Dyad.zero < staircase u := by
                rw [← staircase_zero]; exact staircase_strictMono (Dyad.le_refl Dyad.zero) hu0
              have hmem : staircase u ∈ phiLGrid g := by
                apply mem_sortPosKeys_of_pos _ hpos
                apply List.mem_cons_of_mem; apply List.mem_append_right
                exact List.mem_map.mpr ⟨m + 1, (mem_natRange1_iff M (m + 1)).mpr ⟨by omega, hm1M⟩, rfl⟩
              have hxa_u : xa < u := by
                have h := g.val.inv.eval_strictMono hga_hi
                rw [g.val.inv_eval_cancel] at h; exact h
              have hu_xc : u < xc := by
                have h := g.val.inv.eval_strictMono hgt
                rw [g.val.inv_eval_cancel] at h; exact h
              have hlt1 : a < staircase u := by
                rw [← staircase_staircaseInv ha0 ha1]; exact staircase_strictMono hxa0 hxa_u
              have hlt2 : staircase u < c := by
                rw [← staircase_staircaseInv (Dyad.le_trans ha0 (Dyad.le_of_lt hlt)) hc_lt1]
                exact staircase_strictMono (Dyad.le_of_lt hu0) hu_xc
              rcases hno (staircase u) hmem with hle | hge
              · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hlt1 hle))
              · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hge hlt2))
          have hstep3 : staircase (g.val.eval xc) - staircase (g.val.eval xa) =
              Dyad.mulPow2 (-((m + 1 : Nat) : Int)) (g.val.eval xc - g.val.eval xa) := by
            have hst_a := staircase_on_unit hga_lo (Dyad.le_of_lt hga_hi)
            have hst_c := staircase_on_unit (Dyad.le_trans hga_lo (Dyad.le_of_lt (g.val.eval_strictMono hxac))) hgc_hi
            rw [hst_c, hst_a]
            have hcancel : ∀ U V W : Dyad, (U + V) - (U + W) = V - W := by
              intro U V W
              rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_comm U V, Dyad.add_assoc,
                  ← Dyad.add_assoc U (-U), Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
            rw [hcancel, ← Dyad.mulPow2_sub, Dyad.sub_sub_sub_right]
          -- Combine all 3 affine steps!
          simp only [phiLFn, phiLSlope, hc_lt1, ha1, ite_true]
          change staircase (g.val.eval xc) =
            staircase (g.val.eval xa) +
              Dyad.mulPow2 (g.val.rSlope xa + (n : Int) - (m : Int)) (c - a)
          have hcomb : staircase (g.val.eval xc) - staircase (g.val.eval xa) =
              Dyad.mulPow2 (g.val.rSlope xa + (n : Int) - (m : Int)) (c - a) := by
            rw [hstep3, hstep2, hstep1, Dyad.mulPow2_mulPow2, Dyad.mulPow2_mulPow2]
            congr 1; omega
          rw [← hcomb, Dyad.add_sub_cancel]
    · rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]
  exact hy

theorem phiL_inFL (g : ThompsonF) : InFL (phiL g) := by
  intro y hy
  rw [phiL_eval g (Dyad.le_trans (by decide : Dyad.zero ≤ Dyad.one) hy)]
  unfold phiLFn; rw [if_neg (Dyad.not_lt.mpr hy)]

theorem phiL_eval_lt_one (g : ThompsonF) {y : Dyad} (hy0 : Dyad.zero ≤ y) (hy1 : y < Dyad.one) :
    (phiL g).eval y = staircase (g.val.eval (staircaseInv y)) := by
  rw [phiL_eval g hy0]; unfold phiLFn; rw [if_pos hy1]

theorem phiL_comp (g₁ g₂ : ThompsonF) :
    phiL (g₁.comp g₂) = (phiL g₁).comp (phiL g₂) := by
  apply PAHomeo.ext_eval
  intro y hy0
  rw [PAHomeo.comp_eval]
  by_cases hy1 : y < Dyad.one
  · have h20 : Dyad.zero ≤ g₂.val.eval (staircaseInv y) :=
      g₂.val.eval_nonneg (staircaseInv_nonneg hy0 hy1)
    have hst := staircase_nonneg_lt_one h20
    rw [phiL_eval_lt_one (g₁.comp g₂) hy0 hy1,
        phiL_eval_lt_one g₂ hy0 hy1,
        phiL_eval_lt_one g₁ hst.1 hst.2,
        staircaseInv_staircase h20]
    exact congrArg staircase (PAHomeo.comp_eval g₁.val g₂.val (staircaseInv y))
  · have h1y : Dyad.one ≤ y := Dyad.not_lt.mp hy1
    rw [phiL_inFL (g₁.comp g₂) y h1y, phiL_inFL g₂ y h1y, phiL_inFL g₁ y h1y]

theorem phiL_id : phiL ThompsonF.id = PAHomeo.id := by
  apply PAHomeo.ext_eval
  intro y hy0
  rw [PAHomeo.eval_id]
  by_cases hy1 : y < Dyad.one
  · rw [phiL_eval_lt_one ThompsonF.id hy0 hy1]
    change staircase (PAHomeo.id.eval (staircaseInv y)) = y
    rw [PAHomeo.eval_id, staircase_staircaseInv hy0 hy1]
  · exact phiL_inFL ThompsonF.id y (Dyad.not_lt.mp hy1)

/-- Maximum shell index among knots strictly below `1`. -/
def maxKnotShell : List (Dyad × Int) → Nat
  | [] => 0
  | (y, _) :: rest =>
    if y < Dyad.one then max (staircaseShell y) (maxKnotShell rest)
    else maxKnotShell rest

theorem maxKnotShell_ge {ks : List (Dyad × Int)} {p : Dyad × Int}
    (hp : p ∈ ks) (hlt : p.1 < Dyad.one) : staircaseShell p.1 ≤ maxKnotShell ks := by
  induction ks with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨y, j⟩
    unfold maxKnotShell
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [if_pos hlt]; exact Nat.le_max_left _ _
    · by_cases hc : y < Dyad.one
      · rw [if_pos hc]; exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
      · rw [if_neg hc]; exact ih htl

/-- Candidate positive grid for `phiLInv h = φ⁻¹ ∘ h ∘ φ`. -/
def phiLInvGrid (h : PAHomeo) : List Dyad :=
  let s := h.lSlope Dyad.one
  let N := maxKnotShell h.knots + 1 + s.natAbs
  let M := ((N : Int) - s).toNat
  sortPosKeys (
    (h.knots.filterMap (fun p => if p.1 < Dyad.one then some (staircaseInv p.1) else none)) ++
    ((natRange1 N).map Dyad.ofNat) ++
    ((natRange1 M).map (fun m => staircaseInv (h.inv.eval (staircase (Dyad.ofNat m)))))
  )

/-- Exact right log-slope of `phiLInv h` at `x ≥ 0`. -/
def phiLInvSlope (h : PAHomeo) (x : Dyad) : Int :=
  let y := staircase x
  h.rSlope y + ((staircaseInv (h.eval y)).floorNat : Int) - (x.floorNat : Int)

/-- **Explicit Constructive Inverse Isomorphism `phiLInv : F_L → PAHomeo`** (`φ⁻¹ ∘ h ∘ φ`). -/
def phiLInv (h : PAHomeo) : PAHomeo :=
  PAHomeo.ofGrid (phiLInvGrid h) (sortPosKeys_chainLt _) (phiLInvSlope h)

theorem phiLInv_eval {h : PAHomeo} (hh : InFL h) {x : Dyad} (hx : Dyad.zero ≤ x) :
    (phiLInv h).eval x = staircaseInv (h.eval (staircase x)) := by
  let s := h.lSlope Dyad.one
  let N := maxKnotShell h.knots + 1 + s.natAbs
  let M := ((N : Int) - s).toNat
  have hN_pos : 1 ≤ N := by omega
  have hNs : 0 ≤ (N : Int) - s := by omega
  have hM_eq : (M : Int) = (N : Int) - s := Int.toNat_of_nonneg hNs
  have hN_mem : Dyad.ofNat N ∈ phiLInvGrid h := by
    apply mem_sortPosKeys_of_pos _ ((Dyad.ofNat_lt_iff 0 N).mpr (by omega))
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨N, (mem_natRange1_iff N N).mpr ⟨hN_pos, Nat.le_refl N⟩, rfl⟩
  have hknots_lt_N : ∀ p ∈ h.knots, p.1 < Dyad.one → p.1 < staircase (Dyad.ofNat N) := by
    intro p hp hp1
    have hp0 : Dyad.zero < p.1 := ChainLt.mem_gt h.sorted hp
    have hsp := staircaseShell_spec (Dyad.le_of_lt hp0) hp1
    have hsh_le : staircaseShell p.1 + 1 ≤ N := by
      have := maxKnotShell_ge hp hp1; omega
    have hpow_le : Dyad.mulPow2 (-(N : Int)) Dyad.one ≤
        Dyad.mulPow2 (-((staircaseShell p.1 + 1 : Nat) : Int)) Dyad.one := by
      by_cases he : staircaseShell p.1 + 1 = N
      · rw [he]; exact Dyad.le_refl _
      · exact Dyad.le_of_lt (Dyad.mulPow2_exp_strictMono (by decide) (by omega))
    have hst_ge : Dyad.one - Dyad.mulPow2 (-((staircaseShell p.1 + 1 : Nat) : Int)) Dyad.one ≤
        staircase (Dyad.ofNat N) := by
      rw [staircase_ofNat N, ← Dyad.sub_nonneg_iff]
      have haux : ∀ A B : Dyad, (Dyad.one - B) - (Dyad.one - A) = A - B := by
        intro A B
        rw [Dyad.sub_eq_add_neg (Dyad.one - B), Dyad.neg_sub, Dyad.sub_eq_add_neg,
            Dyad.sub_eq_add_neg, Dyad.add_comm Dyad.one (-B), Dyad.add_assoc (-B) Dyad.one,
            ← Dyad.add_assoc Dyad.one A (-Dyad.one), Dyad.add_comm Dyad.one A,
            Dyad.add_assoc A Dyad.one (-Dyad.one), Dyad.add_neg_self, Dyad.add_zero,
            Dyad.add_comm (-B) A, ← Dyad.sub_eq_add_neg]
      rw [haux, Dyad.sub_nonneg_iff]; exact hpow_le
    exact Dyad.lt_of_lt_of_le hsp.2 hst_ge
  have htail_eq : ∀ t : Dyad, Dyad.ofNat N ≤ t →
      staircaseInv (h.eval (staircase t)) = t + Dyad.ofInt (-s) ∧
      h.rSlope (staircase t) = s := by
    intro t htN
    have ht0 : Dyad.zero ≤ t := Dyad.le_trans ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N)) htN
    have hst := staircase_nonneg_lt_one ht0
    have hstN : staircase (Dyad.ofNat N) ≤ staircase t := by
      rcases Dyad.le_iff_lt_or_eq.mp htN with hlt | heq
      · exact Dyad.le_of_lt (staircase_strictMono ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N)) hlt)
      · rw [heq]; exact Dyad.le_refl _
    have hnoH : ∀ p ∈ h.knots, p.1 ≤ staircase t ∨ Dyad.one ≤ p.1 := by
      intro p hp
      by_cases hp1 : p.1 < Dyad.one
      · exact Or.inl (Dyad.le_trans (Dyad.le_of_lt (hknots_lt_N p hp hp1)) hstN)
      · exact Or.inr (Dyad.not_lt.mp hp1)
    have hrsl : h.rSlope (staircase t) = s := h.rSlope_eq_lSlope_no_knot hst.2 hnoH
    have hev := h.eval_interval_affine_left hst.2 hnoH
    rw [inFL_inStab1 hh] at hev
    have hone_sub : Dyad.one - h.eval (staircase t) =
        Dyad.mulPow2 s (Dyad.one - staircase t) := by
      calc
        Dyad.one - h.eval (staircase t)
            = (h.eval (staircase t) + Dyad.mulPow2 s (Dyad.one - staircase t)) -
                h.eval (staircase t) := congrArg (· - h.eval (staircase t)) hev
        _ = Dyad.mulPow2 s (Dyad.one - staircase t) := Dyad.sub_add_cancel_left _ _
    have hflN : N ≤ t.floorNat := by
      have h1 := Dyad.lt_of_le_of_lt htN (Dyad.lt_ofNat_floorNat_succ ht0)
      have hnat := (Dyad.ofNat_lt_iff N (t.floorNat + 1)).mp h1; omega
    have hadd_st := staircase_add_ofInt ht0 (-s) (by omega)
    have hneg_neg : -(-s) = s := Int.neg_neg s
    rw [hneg_neg] at hadd_st
    have hheq : h.eval (staircase t) = staircase (t + Dyad.ofInt (-s)) := by
      rw [hadd_st, ← hone_sub, Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
    have htms0 : Dyad.zero ≤ t + Dyad.ofInt (-s) := by
      have h1 := Dyad.add_le_add_right (Dyad.ofInt (-s)) htN
      have h0 : Dyad.zero ≤ Dyad.ofNat N + Dyad.ofInt (-s) := by
        change Dyad.zero ≤ Dyad.ofInt (N : Int) + Dyad.ofInt (-s)
        rw [Dyad.ofInt_add, Dyad.zero_le_iff]
        change 0 ≤ (N : Int) + -s; omega
      exact Dyad.le_trans h0 h1
    rw [hheq, staircaseInv_staircase htms0]
    exact ⟨rfl, hrsl⟩
  have hlast : lastSlopeFromGrid (phiLInvSlope h Dyad.zero) (phiLInvSlope h) (phiLInvGrid h) = 0 := by
    apply lastSlopeFromGrid_eq_of_zero_after (sortPosKeys_chainLt _) _ _ hN_mem
    intro p _ hpN
    have hp0 : Dyad.zero ≤ p := Dyad.le_trans ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N)) hpN
    have hflN : N ≤ p.floorNat := by
      have h1 := Dyad.lt_of_le_of_lt hpN (Dyad.lt_ofNat_floorNat_succ hp0)
      have hnat := (Dyad.ofNat_lt_iff N (p.floorNat + 1)).mp h1; omega
    have htl := htail_eq p hpN
    unfold phiLInvSlope; dsimp only
    rw [htl.1, htl.2, Dyad.floorNat_add_ofInt hp0 (-s) (by omega)]; omega
  apply PAHomeo.ofGrid_eval_at_grid (phiLInvGrid h) (sortPosKeys_chainLt _) (phiLInvSlope h) hlast
    (fun t => staircaseInv (h.eval (staircase t)))
  · rw [staircase_zero, h.eval_zero, staircaseInv_zero]
  · intro a c ha_grid hac hno
    have ha0 : Dyad.zero ≤ a := by
      rcases ha_grid with rfl | hmem
      · exact Dyad.le_refl Dyad.zero
      · exact Dyad.le_of_lt (ChainLtKeys.mem_gt (sortPosKeys_chainLt _) hmem)
    rcases Dyad.le_iff_lt_or_eq.mp hac with hlt | rfl
    · rcases hno (Dyad.ofNat N) hN_mem with hNa | hcN
      · have htl_a := htail_eq a hNa
        have htl_c := htail_eq c (Dyad.le_trans hNa (Dyad.le_of_lt hlt))
        have hflN : N ≤ a.floorNat := by
          have h1 := Dyad.lt_of_le_of_lt hNa (Dyad.lt_ofNat_floorNat_succ ha0)
          have hnat := (Dyad.ofNat_lt_iff N (a.floorNat + 1)).mp h1; omega
        have hsl0 : phiLInvSlope h a = 0 := by
          unfold phiLInvSlope; dsimp only
          rw [htl_a.1, htl_a.2, Dyad.floorNat_add_ofInt ha0 (-s) (by omega)]; omega
        rw [hsl0, htl_a.1, htl_c.1, Dyad.mulPow2_zero_exp,
            Dyad.add_comm a (Dyad.ofInt (-s)), Dyad.add_assoc, Dyad.add_sub_cancel, Dyad.add_comm]
      · -- Bounded region: `0 ≤ a < c ≤ N`
        have hc0 : Dyad.zero ≤ c := Dyad.le_trans ha0 (Dyad.le_of_lt hlt)
        let ya := staircase a
        let yc := staircase c
        have hya := staircase_nonneg_lt_one ha0
        have hyc := staircase_nonneg_lt_one hc0
        have hyac : ya < yc := staircase_strictMono ha0 hlt
        -- 1. `a` and `c` lie in `[n, n + 1]`
        let n := a.floorNat
        have ha_lo : Dyad.ofNat n ≤ a := Dyad.ofNat_floorNat_le ha0
        have ha_hi : a < Dyad.ofNat (n + 1) := Dyad.lt_ofNat_floorNat_succ ha0
        have hc_hi : c ≤ Dyad.ofNat (n + 1) := by
          by_cases hcle : c ≤ Dyad.ofNat (n + 1)
          · exact hcle
          · have hgt : Dyad.ofNat (n + 1) < c := Dyad.not_le.mp hcle
            have hn1N : n + 1 ≤ N :=
              Nat.le_of_lt ((Dyad.ofNat_lt_iff (n + 1) N).mp (Dyad.lt_of_lt_of_le hgt hcN))
            have hmem : Dyad.ofNat (n + 1) ∈ phiLInvGrid h := by
              apply mem_sortPosKeys_of_pos _ ((Dyad.ofNat_lt_iff 0 (n + 1)).mpr (by omega))
              apply List.mem_append_left; apply List.mem_append_right
              exact List.mem_map.mpr ⟨n + 1, (mem_natRange1_iff N (n + 1)).mpr ⟨by omega, hn1N⟩, rfl⟩
            rcases hno (Dyad.ofNat (n + 1)) hmem with hle | hge
            · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le ha_hi hle))
            · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hge hgt))
        have hstep1 : yc - ya = Dyad.mulPow2 (-((n + 1 : Nat) : Int)) (c - a) := by
          have hst_a := staircase_on_unit ha_lo (Dyad.le_of_lt ha_hi)
          have hst_c := staircase_on_unit (Dyad.le_trans ha_lo (Dyad.le_of_lt hlt)) hc_hi
          change staircase c - staircase a = _
          rw [hst_c, hst_a]
          have hcancel : ∀ U V W : Dyad, (U + V) - (U + W) = V - W := by
            intro U V W
            rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_comm U V, Dyad.add_assoc,
                ← Dyad.add_assoc U (-U), Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
          rw [hcancel, ← Dyad.mulPow2_sub, Dyad.sub_sub_sub_right]
        -- 2. No knot of `h` in `(ya, yc)`
        have hnoH : ∀ p ∈ h.knots, p.1 ≤ ya ∨ yc ≤ p.1 := by
          intro p hp
          by_cases hp1 : p.1 < Dyad.one
          · have hp0 : Dyad.zero < p.1 := ChainLt.mem_gt h.sorted hp
            have hinv_pos : Dyad.zero < staircaseInv p.1 := by
              rw [← staircaseInv_zero]
              exact staircaseInv_strictMono (Dyad.le_refl Dyad.zero) hp0 hp1
            have hmem : staircaseInv p.1 ∈ phiLInvGrid h := by
              apply mem_sortPosKeys_of_pos _ hinv_pos
              apply List.mem_append_left; apply List.mem_append_left
              exact List.mem_filterMap.mpr ⟨p, hp, by simp [hp1]⟩
            rcases hno (staircaseInv p.1) hmem with hle | hge
            · left
              by_cases h1 : p.1 ≤ ya
              · exact h1
              · have hst := staircaseInv_strictMono hya.1 (Dyad.not_le.mp h1) hp1
                rw [staircaseInv_staircase ha0] at hst
                exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hst hle))
            · right
              by_cases h1 : yc ≤ p.1
              · exact h1
              · have hst := staircaseInv_strictMono (Dyad.le_of_lt hp0) (Dyad.not_le.mp h1) hyc.2
                rw [staircaseInv_staircase hc0] at hst
                exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hge hst))
          · exact Or.inr (Dyad.le_trans (Dyad.le_of_lt hyc.2) (Dyad.not_lt.mp hp1))
        have hstep2 : h.eval yc - h.eval ya = Dyad.mulPow2 (h.rSlope ya) (yc - ya) := by
          rw [h.eval_interval_affine (Dyad.le_of_lt hyac) hnoH, Dyad.sub_add_cancel_left]
        -- 3. `f(a)` and `f(c)` lie in `[m, m + 1]`
        have hhya0 : Dyad.zero ≤ h.eval ya := h.eval_nonneg hya.1
        have hhya1 : h.eval ya < Dyad.one := by rw [← inFL_inStab1 hh]; exact h.eval_strictMono hya.2
        have hhyc0 : Dyad.zero ≤ h.eval yc := h.eval_nonneg hyc.1
        have hhyc1 : h.eval yc < Dyad.one := by rw [← inFL_inStab1 hh]; exact h.eval_strictMono hyc.2
        let fa := staircaseInv (h.eval ya)
        let fc := staircaseInv (h.eval yc)
        have hfa0 : Dyad.zero ≤ fa := staircaseInv_nonneg hhya0 hhya1
        have hfac : fa < fc := staircaseInv_strictMono hhya0 (h.eval_strictMono hyac) hhyc1
        let m := fa.floorNat
        have hfa_lo : Dyad.ofNat m ≤ fa := Dyad.ofNat_floorNat_le hfa0
        have hfa_hi : fa < Dyad.ofNat (m + 1) := Dyad.lt_ofNat_floorNat_succ hfa0
        have hfcM : fc ≤ Dyad.ofNat M := by
          have h1 : h.eval yc ≤ h.eval (staircase (Dyad.ofNat N)) := by
            apply h.eval_mono
            rcases Dyad.le_iff_lt_or_eq.mp hcN with hltN | heqN
            · exact Dyad.le_of_lt (staircase_strictMono hc0 hltN)
            · simp only [yc]; rw [heqN]; exact Dyad.le_refl _
          have hN_lt1 : h.eval (staircase (Dyad.ofNat N)) < Dyad.one := by
            rw [← inFL_inStab1 hh]
            exact h.eval_strictMono
              (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N))).2
          have h2 : fc ≤ staircaseInv (h.eval (staircase (Dyad.ofNat N))) := by
            rcases Dyad.le_iff_lt_or_eq.mp h1 with hlt1 | heq1
            · exact Dyad.le_of_lt (staircaseInv_strictMono hhyc0 hlt1 hN_lt1)
            · simp only [fc]; rw [heq1]; exact Dyad.le_refl _
          rw [(htail_eq (Dyad.ofNat N) (Dyad.le_refl _)).1] at h2
          have heqM : Dyad.ofNat N + Dyad.ofInt (-s) = Dyad.ofNat M := by
            change Dyad.ofInt (N : Int) + Dyad.ofInt (-s) = Dyad.ofInt (M : Int)
            rw [Dyad.ofInt_add]; congr 1; omega
          rw [heqM] at h2; exact h2
        have hfc_hi : fc ≤ Dyad.ofNat (m + 1) := by
          by_cases hcle : fc ≤ Dyad.ofNat (m + 1)
          · exact hcle
          · have hgt : Dyad.ofNat (m + 1) < fc := Dyad.not_le.mp hcle
            have hm1M : m + 1 ≤ M :=
              Nat.le_of_lt ((Dyad.ofNat_lt_iff (m + 1) M).mp (Dyad.lt_of_lt_of_le hgt hfcM))
            let zm := staircase (Dyad.ofNat (m + 1))
            have hzm0 : Dyad.zero < zm := by
              rw [← staircase_zero]
              exact staircase_strictMono (Dyad.le_refl Dyad.zero) ((Dyad.ofNat_lt_iff 0 (m + 1)).mpr (by omega))
            have hzm1 : zm < Dyad.one :=
              (staircase_nonneg_lt_one ((Dyad.ofNat_le_iff 0 (m + 1)).mpr (Nat.zero_le _))).2
            have hinv0 : Dyad.zero < h.inv.eval zm := h.inv.eval_pos_of_pos hzm0
            have hinv1 : h.inv.eval zm < Dyad.one := by
              rw [← inFL_inStab1 (inFL_inv hh)]; exact h.inv.eval_strictMono hzm1
            let u := staircaseInv (h.inv.eval zm)
            have hu0 : Dyad.zero < u := by
              rw [← staircaseInv_zero]; exact staircaseInv_strictMono (Dyad.le_refl Dyad.zero) hinv0 hinv1
            have hmem : u ∈ phiLInvGrid h := by
              apply mem_sortPosKeys_of_pos _ hu0
              apply List.mem_append_right
              exact List.mem_map.mpr ⟨m + 1, (mem_natRange1_iff M (m + 1)).mpr ⟨by omega, hm1M⟩, rfl⟩
            have hya_lt : ya < h.inv.eval zm := by
              have h1 : h.eval ya < zm := by
                rw [← staircase_staircaseInv hhya0 hhya1]
                exact staircase_strictMono hfa0 hfa_hi
              have h2 := h.inv.eval_strictMono h1
              rw [h.inv_eval_cancel] at h2; exact h2
            have hlt_yc : h.inv.eval zm < yc := by
              have h1 : zm < h.eval yc := by
                rw [← staircase_staircaseInv hhyc0 hhyc1]
                exact staircase_strictMono ((Dyad.ofNat_le_iff 0 (m + 1)).mpr (Nat.zero_le _)) hgt
              have h2 := h.inv.eval_strictMono h1
              rw [h.inv_eval_cancel] at h2; exact h2
            have ha_u : a < u := by
              rw [← staircaseInv_staircase ha0]
              exact staircaseInv_strictMono hya.1 hya_lt hinv1
            have hu_c : u < c := by
              rw [← staircaseInv_staircase hc0]
              exact staircaseInv_strictMono (Dyad.le_of_lt hinv0) hlt_yc hyc.2
            rcases hno u hmem with hle | hge
            · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le ha_u hle))
            · exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_le_of_lt hge hu_c))
        have hstep3 : fc - fa = Dyad.mulPow2 ((m + 1 : Nat) : Int) (h.eval yc - h.eval ya) := by
          have ha_eq : h.eval ya = staircase fa := (staircase_staircaseInv hhya0 hhya1).symm
          have hc_eq : h.eval yc = staircase fc := (staircase_staircaseInv hhyc0 hhyc1).symm
          have hst_a := staircase_on_unit hfa_lo (Dyad.le_of_lt hfa_hi)
          have hst_c := staircase_on_unit (Dyad.le_trans hfa_lo (Dyad.le_of_lt hfac)) hfc_hi
          have hdiff : h.eval yc - h.eval ya = Dyad.mulPow2 (-((m + 1 : Nat) : Int)) (fc - fa) := by
            rw [hc_eq, ha_eq, hst_c, hst_a]
            have hcancel : ∀ U V W : Dyad, (U + V) - (U + W) = V - W := by
              intro U V W
              rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_comm U V, Dyad.add_assoc,
                  ← Dyad.add_assoc U (-U), Dyad.add_neg_self, Dyad.zero_add, ← Dyad.sub_eq_add_neg]
            rw [hcancel, ← Dyad.mulPow2_sub, Dyad.sub_sub_sub_right]
          rw [hdiff, Dyad.mulPow2_mulPow2]
          have h0 : ((m + 1 : Nat) : Int) + -((m + 1 : Nat) : Int) = 0 := by omega
          rw [h0, Dyad.mulPow2_zero_exp]
        -- Combine all 3 affine steps!
        have hsl : phiLInvSlope h a = h.rSlope ya + (m : Int) - (n : Int) := rfl
        have hcomb : fc - fa = Dyad.mulPow2 (h.rSlope ya + (m : Int) - (n : Int)) (c - a) := by
          rw [hstep3, hstep2, hstep1, Dyad.mulPow2_mulPow2, Dyad.mulPow2_mulPow2]
          have hexp : ((m + 1 : Nat) : Int) + h.rSlope ya + -((n + 1 : Nat) : Int) =
              h.rSlope ya + (m : Int) - (n : Int) := by
            have haux : ∀ r : Int, ∀ a b : Nat,
                ((a + 1 : Nat) : Int) + r + -((b + 1 : Nat) : Int) = r + (a : Int) - (b : Int) := by
              intro r a b; omega
            exact haux (h.rSlope ya) m n
          rw [hexp]
        rw [hsl]
        exact (Dyad.add_sub_cancel fa fc).symm.trans (congrArg (fa + ·) hcomb)
    · rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]
  exact hx

theorem phiLInv_tailShift {h : PAHomeo} (hh : InFL h) :
    (phiLInv h).tailShift = Dyad.ofInt (- h.lSlope Dyad.one) := by
  let s := h.lSlope Dyad.one
  let N := maxKnotShell h.knots + 1 + s.natAbs
  apply PAHomeo.tailShift_of_eventually_add (phiLInv h) (Dyad.ofNat N) (Dyad.ofInt (-s))
  intro x hxN
  have hx0 : Dyad.zero ≤ x := Dyad.le_trans ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N)) hxN
  rw [phiLInv_eval hh hx0]
  have hst := staircase_nonneg_lt_one hx0
  have hstN : staircase (Dyad.ofNat N) ≤ staircase x := by
    rcases Dyad.le_iff_lt_or_eq.mp hxN with hlt | heq
    · exact Dyad.le_of_lt (staircase_strictMono ((Dyad.ofNat_le_iff 0 N).mpr (Nat.zero_le N)) hlt)
    · rw [heq]; exact Dyad.le_refl _
  have hnoH : ∀ p ∈ h.knots, p.1 ≤ staircase x ∨ Dyad.one ≤ p.1 := by
    intro p hp
    by_cases hp1 : p.1 < Dyad.one
    · left
      have hp0 : Dyad.zero < p.1 := ChainLt.mem_gt h.sorted hp
      have hsp := staircaseShell_spec (Dyad.le_of_lt hp0) hp1
      have hsh_le : staircaseShell p.1 + 1 ≤ N := by have := maxKnotShell_ge hp hp1; omega
      have hpow_le : Dyad.mulPow2 (-(N : Int)) Dyad.one ≤
          Dyad.mulPow2 (-((staircaseShell p.1 + 1 : Nat) : Int)) Dyad.one := by
        by_cases he : staircaseShell p.1 + 1 = N
        · rw [he]; exact Dyad.le_refl _
        · exact Dyad.le_of_lt (Dyad.mulPow2_exp_strictMono (by decide) (by omega))
      have hst_ge : Dyad.one - Dyad.mulPow2 (-((staircaseShell p.1 + 1 : Nat) : Int)) Dyad.one ≤
          staircase (Dyad.ofNat N) := by
        rw [staircase_ofNat N, ← Dyad.sub_nonneg_iff]
        have haux : ∀ A B : Dyad, (Dyad.one - B) - (Dyad.one - A) = A - B := by
          intro A B
          rw [Dyad.sub_eq_add_neg (Dyad.one - B), Dyad.neg_sub, Dyad.sub_eq_add_neg,
              Dyad.sub_eq_add_neg, Dyad.add_comm Dyad.one (-B), Dyad.add_assoc (-B) Dyad.one,
              ← Dyad.add_assoc Dyad.one A (-Dyad.one), Dyad.add_comm Dyad.one A,
              Dyad.add_assoc A Dyad.one (-Dyad.one), Dyad.add_neg_self, Dyad.add_zero,
              Dyad.add_comm (-B) A, ← Dyad.sub_eq_add_neg]
        rw [haux, Dyad.sub_nonneg_iff]; exact hpow_le
      exact Dyad.le_trans (Dyad.le_of_lt (Dyad.lt_of_lt_of_le hsp.2 hst_ge)) hstN
    · exact Or.inr (Dyad.not_lt.mp hp1)
  have hev := h.eval_interval_affine_left hst.2 hnoH
  rw [inFL_inStab1 hh] at hev
  have hone_sub : Dyad.one - h.eval (staircase x) = Dyad.mulPow2 s (Dyad.one - staircase x) := by
    calc
      Dyad.one - h.eval (staircase x)
          = (h.eval (staircase x) + Dyad.mulPow2 s (Dyad.one - staircase x)) -
              h.eval (staircase x) := congrArg (· - h.eval (staircase x)) hev
      _ = Dyad.mulPow2 s (Dyad.one - staircase x) := Dyad.sub_add_cancel_left _ _
  have hflN : N ≤ x.floorNat := by
    have h1 := Dyad.lt_of_le_of_lt hxN (Dyad.lt_ofNat_floorNat_succ hx0)
    have hnat := (Dyad.ofNat_lt_iff N (x.floorNat + 1)).mp h1; omega
  have hadd_st := staircase_add_ofInt hx0 (-s) (by omega)
  have hneg_neg : -(-s) = s := Int.neg_neg s
  rw [hneg_neg] at hadd_st
  have hheq : h.eval (staircase x) = staircase (x + Dyad.ofInt (-s)) := by
    rw [hadd_st, ← hone_sub, Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
  have hxms0 : Dyad.zero ≤ x + Dyad.ofInt (-s) := by
    have h1 := Dyad.add_le_add_right (Dyad.ofInt (-s)) hxN
    have h0 : Dyad.zero ≤ Dyad.ofNat N + Dyad.ofInt (-s) := by
      change Dyad.zero ≤ Dyad.ofInt (N : Int) + Dyad.ofInt (-s)
      rw [Dyad.ofInt_add, Dyad.zero_le_iff]
      change 0 ≤ (N : Int) + -s; omega
    exact Dyad.le_trans h0 h1
  rw [hheq, staircaseInv_staircase hxms0]

theorem phiLInv_isIntegerTail {h : PAHomeo} (hh : InFL h) : (phiLInv h).IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail; rw [phiLInv_tailShift hh]; rfl

/-- Bundled inverse isomorphism `phiLInvF : { h // InFL h } → ThompsonF`. -/
def phiLInvF (h : PAHomeo) (hh : InFL h) : ThompsonF :=
  ⟨phiLInv h, phiLInv_isIntegerTail hh⟩

theorem phiLInv_phiL (g : ThompsonF) : phiLInv (phiL g) = g.val := by
  apply PAHomeo.ext_eval
  intro x hx0
  have hst := staircase_nonneg_lt_one hx0
  rw [phiLInv_eval (phiL_inFL g) hx0, phiL_eval_lt_one g hst.1 hst.2,
      staircaseInv_staircase hx0, staircaseInv_staircase (g.val.eval_nonneg hx0)]

theorem phiL_phiLInv {h : PAHomeo} (hh : InFL h) : phiL (phiLInvF h hh) = h := by
  apply PAHomeo.ext_eval
  intro y hy0
  by_cases hy1 : y < Dyad.one
  · rw [phiL_eval_lt_one (phiLInvF h hh) hy0 hy1]
    change staircase ((phiLInv h).eval (staircaseInv y)) = h.eval y
    rw [phiLInv_eval hh (staircaseInv_nonneg hy0 hy1), staircase_staircaseInv hy0 hy1]
    have hh0 : Dyad.zero ≤ h.eval y := h.eval_nonneg hy0
    have hh1 : h.eval y < Dyad.one := by rw [← inFL_inStab1 hh]; exact h.eval_strictMono hy1
    exact staircase_staircaseInv hh0 hh1
  · have h1y : Dyad.one ≤ y := Dyad.not_lt.mp hy1
    rw [phiL_inFL (phiLInvF h hh) y h1y, hh y h1y]

theorem phiL_a0 (g : ThompsonF) : (phiL g).a0 = g.a0 := by
  have h01 : Dyad.zero < Dyad.one := by decide
  obtain ⟨δL, hδL, hrL⟩ := (phiL g).eval_right_deriv Dyad.zero
  obtain ⟨δg, hδg, hrg⟩ := g.val.eval_right_deriv Dyad.zero
  let d1 := if δL ≤ Dyad.mulPow2 (-1) Dyad.one then δL else Dyad.mulPow2 (-1) Dyad.one
  let d2 := Dyad.mulPow2 (-1) (if δg ≤ Dyad.one then δg else Dyad.one)
  let d3 := Dyad.mulPow2 (-1 - g.a0) Dyad.one
  let d12 := if d1 ≤ d2 then d1 else d2
  let d := if d12 ≤ d3 then d12 else d3
  have hhalf_pos : Dyad.zero < Dyad.mulPow2 (-1) Dyad.one := Dyad.mulPow2_pos_of_pos (-1) h01
  have hd1_pos : Dyad.zero < d1 := by by_cases c : δL ≤ Dyad.mulPow2 (-1) Dyad.one <;> simp [d1, c, hδL, hhalf_pos]
  have hd2_pos : Dyad.zero < d2 := by
    apply Dyad.mulPow2_pos_of_pos (-1)
    by_cases c : δg ≤ Dyad.one <;> simp [c, hδg, h01]
  have hd3_pos : Dyad.zero < d3 := Dyad.mulPow2_pos_of_pos _ h01
  have hd12_pos : Dyad.zero < d12 := by by_cases c : d1 ≤ d2 <;> simp [d12, c, hd1_pos, hd2_pos]
  have hd_pos : Dyad.zero < d := by by_cases c : d12 ≤ d3 <;> simp [d, c, hd12_pos, hd3_pos]
  have hd_le_d1 : d ≤ d1 := by
    have h1 : d ≤ d12 := by
      by_cases c : d12 ≤ d3; simp [d, c, Dyad.le_refl]; simp [d, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
    have h2 : d12 ≤ d1 := by
      by_cases c : d1 ≤ d2; simp [d12, c, Dyad.le_refl]; simp [d12, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
    exact Dyad.le_trans h1 h2
  have hd_le_d2 : d ≤ d2 := by
    have h1 : d ≤ d12 := by
      by_cases c : d12 ≤ d3; simp [d, c, Dyad.le_refl]; simp [d, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
    have h2 : d12 ≤ d2 := by by_cases c : d1 ≤ d2; simp [d12, c]; simp [d12, c, Dyad.le_refl]
    exact Dyad.le_trans h1 h2
  have hd_le_d3 : d ≤ d3 := by by_cases c : d12 ≤ d3; simp [d, c]; simp [d, c, Dyad.le_refl]
  have hd_le_δL : d ≤ δL := Dyad.le_trans hd_le_d1 (by
    by_cases c : δL ≤ Dyad.mulPow2 (-1) Dyad.one; simp [d1, c, Dyad.le_refl]
    simp [d1, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c))
  have hd_le_half : d ≤ Dyad.mulPow2 (-1) Dyad.one := Dyad.le_trans hd_le_d1 (by
    by_cases c : δL ≤ Dyad.mulPow2 (-1) Dyad.one; simp [d1, c]; simp [d1, c, Dyad.le_refl])
  have hd_lt1 : d < Dyad.one :=
    Dyad.lt_of_le_of_lt hd_le_half (by
      have h := Dyad.mulPow2_exp_strictMono h01 (by omega : (-1 : Int) < 0)
      rw [Dyad.mulPow2_zero_exp] at h; exact h)
  -- On `[0, 1/2]`, `staircaseInv d = 2 d`
  have hinv_d : staircaseInv d = Dyad.mulPow2 1 d := by
    have hsh := staircaseInv_on_shell (n := 0) (y := d)
      (by simp [Dyad.mulPow2_zero_exp, Dyad.sub_self]; exact Dyad.le_of_lt hd_pos)
      (by have h := Dyad.mulPow2_sub_half 0
          simp only [Dyad.mulPow2_zero_exp, Int.zero_sub] at h
          have heq : Dyad.one - Dyad.mulPow2 (-((0 + 1 : Nat) : Int)) Dyad.one = Dyad.mulPow2 (-1) Dyad.one := h
          rw [heq]; exact hd_le_half)
    change staircaseInv d = Dyad.zero + Dyad.mulPow2 1 (d - (Dyad.one - Dyad.mulPow2 0 Dyad.one)) at hsh
    rw [Dyad.mulPow2_zero_exp, Dyad.sub_self, Dyad.sub_zero, Dyad.zero_add] at hsh
    exact hsh
  have h2d_le_δg : Dyad.mulPow2 1 d ≤ δg := by
    have h1 := Dyad.mulPow2_mono 1 hd_le_d2
    simp only [d2] at h1
    rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : (1 : Int) + -1 = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1
    exact Dyad.le_trans h1 (by
      by_cases c : δg ≤ Dyad.one; simp [c, Dyad.le_refl]; simp [c]; exact Dyad.le_of_lt (Dyad.not_le.mp c))
  have hg2d : g.val.eval (Dyad.mulPow2 1 d) = Dyad.mulPow2 (g.a0 + 1) d := by
    have h1 := hrg (Dyad.mulPow2 1 d) (Dyad.le_of_lt (Dyad.mulPow2_pos_of_pos 1 hd_pos))
      (by rw [Dyad.zero_add]; exact h2d_le_δg)
    rw [g.val.eval_zero, Dyad.zero_add, Dyad.sub_zero, g.val.rSlope_zero, Dyad.mulPow2_mulPow2] at h1
    exact h1
  have hg2d_le1 : Dyad.mulPow2 (g.a0 + 1) d ≤ Dyad.one := by
    have h1 := Dyad.mulPow2_mono (g.a0 + 1) hd_le_d3
    simp only [d3] at h1; rw [Dyad.mulPow2_mulPow2] at h1
    have h0 : (g.a0 + 1) + (-1 - g.a0) = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp] at h1; exact h1
  have hst_g : staircase (Dyad.mulPow2 (g.a0 + 1) d) = Dyad.mulPow2 g.a0 d := by
    have h1 := staircase_on_unit (n := 0) (x := Dyad.mulPow2 (g.a0 + 1) d)
      (Dyad.le_of_lt (Dyad.mulPow2_pos_of_pos _ hd_pos)) hg2d_le1
    change staircase (Dyad.mulPow2 (g.a0 + 1) d) =
      (Dyad.one - Dyad.mulPow2 0 Dyad.one) +
        Dyad.mulPow2 (-1) (Dyad.mulPow2 (g.a0 + 1) d - Dyad.zero) at h1
    rw [Dyad.mulPow2_zero_exp, Dyad.sub_self, Dyad.zero_add, Dyad.sub_zero, Dyad.mulPow2_mulPow2] at h1
    have h0 : -1 + (g.a0 + 1) = g.a0 := by omega
    rw [h0] at h1; exact h1
  have hLHS := hrL d (Dyad.le_of_lt hd_pos) (by rw [Dyad.zero_add]; exact hd_le_δL)
  rw [(phiL g).eval_zero, Dyad.zero_add, Dyad.sub_zero, (phiL g).rSlope_zero] at hLHS
  have hRHS := phiL_eval_lt_one g (Dyad.le_of_lt hd_pos) hd_lt1
  rw [hinv_d, hg2d, hst_g] at hRHS
  exact Dyad.mulPow2_exp_inj hd_pos (hLHS.symm.trans hRHS)

theorem phiL_lSlope_one (g : ThompsonF) : (phiL g).lSlope Dyad.one = - g.shInf := by
  have h := phiLInv_tailShift (phiL_inFL g)
  rw [phiLInv_phiL g, g.tailShift_eq] at h
  have hnum := congrArg Dyad.num h
  change g.shInf = - (phiL g).lSlope Dyad.one at hnum
  omega

/-- Bundled stabilizer subgroup `Stab_F(1) := { q : ThompsonF // InStab1 q.val }`. -/
structure ThompsonStab1 where
  val : PAHomeo
  isIntTail : val.IsIntegerTail
  fixesOne : InStab1 val

theorem ThompsonStab1.ext {a b : ThompsonStab1} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

def ThompsonStab1.id : ThompsonStab1 := ⟨PAHomeo.id, PAHomeo.isIntegerTail_id, inStab1_id⟩

def ThompsonStab1.comp (a b : ThompsonStab1) : ThompsonStab1 :=
  ⟨a.val.comp b.val, PAHomeo.isIntegerTail_comp a.isIntTail b.isIntTail,
   inStab1_comp a.fixesOne b.fixesOne⟩

def ThompsonStab1.inv (a : ThompsonStab1) : ThompsonStab1 :=
  ⟨a.val.inv, PAHomeo.isIntegerTail_inv a.isIntTail, inStab1_inv a.fixesOne⟩

/-- Explicit isomorphism `Stab_F(1) → F × F`: `q ↦ (phiLInv(projL q), phiRInv(projR q))`. -/
def stab1ToProd (q : ThompsonStab1) : ThompsonF × ThompsonF :=
  (⟨phiLInv (projL q.val), phiLInv_isIntegerTail (projL_inFL q.fixesOne)⟩,
   ⟨phiRInv (projR q.val), by
     have hR : (projR q.val).IsIntegerTail := by
       have heq : projR q.val = (projL q.val).inv.comp q.val := by
         calc
           projR q.val = PAHomeo.id.comp (projR q.val) := (PAHomeo.id_comp _).symm
           _ = ((projL q.val).inv.comp (projL q.val)).comp (projR q.val) := by rw [PAHomeo.inv_comp]
           _ = (projL q.val).inv.comp ((projL q.val).comp (projR q.val)) := PAHomeo.comp_assoc _ _ _
           _ = (projL q.val).inv.comp q.val := by rw [stab1_decomp_exists q.fixesOne]
       rw [heq]
       exact PAHomeo.isIntegerTail_comp (PAHomeo.isIntegerTail_inv (inFL_isIntegerTail (projL_inFL q.fixesOne))) q.isIntTail
     rw [← phiR_isIntegerTail_iff, phiR_phiRInv (projR_inFR q.val)]
     exact hR⟩)

/-- Explicit inverse isomorphism `F × F → Stab_F(1)`: `(g, h) ↦ phiL(g) ∘ phiR(h)`. -/
def prodToStab1 (gh : ThompsonF × ThompsonF) : ThompsonStab1 :=
  ⟨(phiL gh.1).comp (phiR gh.2.val),
   PAHomeo.isIntegerTail_comp (inFL_isIntegerTail (phiL_inFL gh.1))
     ((phiR_isIntegerTail_iff gh.2.val).mpr gh.2.isIntTail),
   inStab1_comp (inFL_inStab1 (phiL_inFL gh.1)) (inFR_inStab1 (phiR_inFR gh.2.val))⟩

theorem prodToStab1_stab1ToProd (q : ThompsonStab1) :
    prodToStab1 (stab1ToProd q) = q := by
  apply ThompsonStab1.ext
  change (phiL (phiLInvF (projL q.val) (projL_inFL q.fixesOne))).comp (phiR (phiRInv (projR q.val))) = q.val
  rw [phiL_phiLInv (projL_inFL q.fixesOne), phiR_phiRInv (projR_inFR q.val),
      stab1_decomp_exists q.fixesOne]

theorem stab1ToProd_prodToStab1 (gh : ThompsonF × ThompsonF) :
    stab1ToProd (prodToStab1 gh) = gh := by
  have hun := stab1_decomp_unique (phiL_inFL gh.1) (phiR_inFR gh.2.val) rfl
  apply Prod.ext
  · apply ThompsonF.ext
    change phiLInv (projL ((phiL gh.1).comp (phiR gh.2.val))) = gh.1.val
    rw [← hun.1, phiLInv_phiL]
  · apply ThompsonF.ext
    change phiRInv (projR ((phiL gh.1).comp (phiR gh.2.val))) = gh.2.val
    rw [← hun.2, phiRInv_phiR]

theorem prodToStab1_comp (p q : ThompsonF × ThompsonF) :
    prodToStab1 (p.1.comp q.1, p.2.comp q.2) = (prodToStab1 p).comp (prodToStab1 q) := by
  apply ThompsonStab1.ext
  change (phiL (p.1.comp q.1)).comp (phiR (p.2.val.comp q.2.val)) =
    ((phiL p.1).comp (phiR p.2.val)).comp ((phiL q.1).comp (phiR q.2.val))
  rw [phiL_comp, phiR_comp]
  calc
    ((phiL p.1).comp (phiL q.1)).comp ((phiR p.2.val).comp (phiR q.2.val))
        = (phiL p.1).comp (((phiL q.1).comp (phiR p.2.val)).comp (phiR q.2.val)) := by
          simp only [PAHomeo.comp_assoc]
    _ = (phiL p.1).comp (((phiR p.2.val).comp (phiL q.1)).comp (phiR q.2.val)) := by
          rw [fl_fr_comm (phiL_inFL q.1) (phiR_inFR p.2.val)]
    _ = ((phiL p.1).comp (phiR p.2.val)).comp ((phiL q.1).comp (phiR q.2.val)) := by
          simp only [PAHomeo.comp_assoc]

theorem stab1ToProd_comp (p q : ThompsonStab1) :
    stab1ToProd (p.comp q) =
      ((stab1ToProd p).1.comp (stab1ToProd q).1, (stab1ToProd p).2.comp (stab1ToProd q).2) := by
  have h1 := prodToStab1_comp (stab1ToProd p) (stab1ToProd q)
  rw [prodToStab1_stab1ToProd p, prodToStab1_stab1ToProd q] at h1
  have h2 := congrArg stab1ToProd h1.symm
  rw [stab1ToProd_prodToStab1] at h2
  exact h2

/-- **HEADLINE THEOREM 1 (`theorem_stab1_exact_direct_product`)**:
    Exact algebraic direct-product structure of Thompson's base-point stabilizer:
      `Stab_F(1) ≅ F_{(0, 1]} × F_{[1, ∞)} ≅ F × F`!
    1. `F_L` and `F_R` commute elementwise (`g ∘ h = h ∘ g`);
    2. `F_L ∩ F_R = {id}`;
    3. Every `q ∈ Stab(1)` decomposes UNIQUELY as `q = q_L ∘ q_R` (`q_L ∈ F_L`, `q_R ∈ F_R`);
    4. Explicit group isomorphism `phiL : F ≃ F_L` (Brown–Geoghegan staircase conjugation) and
       explicit group isomorphism `phiR = lift(1, ·) : F ≃ F_R ∩ F` (`phiR(x_m) = x_{m+1}`);
    5. Full group isomorphism `stab1ToProd / prodToStab1 : Stab_F(1) ≃ F × F`! -/
theorem theorem_stab1_exact_direct_product :
    -- (1) Elementwise commutativity
    (∀ g h : PAHomeo, InFL g → InFR h → g.comp h = h.comp g) ∧
    -- (2) Trivial intersection `F_L ∩ F_R = {id}`
    (∀ g : PAHomeo, InFL g → InFR g → g = PAHomeo.id) ∧
    -- (3) Unique decomposition `q = q_L ∘ q_R`
    (∀ q : PAHomeo, InStab1 q →
      InFL (projL q) ∧ InFR (projR q) ∧ (projL q).comp (projR q) = q ∧
      ∀ g h : PAHomeo, InFL g → InFR h → g.comp h = q → g = projL q ∧ h = projR q) ∧
    -- (4a) Explicit group isomorphism `F ≃ F_L`
    ((∀ g : ThompsonF, InFL (phiL g)) ∧
     (∀ g₁ g₂ : ThompsonF, phiL (g₁.comp g₂) = (phiL g₁).comp (phiL g₂)) ∧
     (∀ g : ThompsonF, phiLInv (phiL g) = g.val) ∧
     (∀ h : PAHomeo, (hh : InFL h) → phiL (phiLInvF h hh) = h)) ∧
    -- (4b) Explicit group isomorphism `F ≃ F_R ∩ F` (and `PAHomeo ≃ F_R`)
    ((∀ g : PAHomeo, InFR (phiR g)) ∧
     (∀ g₁ g₂ : PAHomeo, phiR (g₁.comp g₂) = (phiR g₁).comp (phiR g₂)) ∧
     (∀ g : PAHomeo, phiRInv (phiR g) = g) ∧
     (∀ h : PAHomeo, InFR h → phiR (phiRInv h) = h) ∧
     (∀ g : PAHomeo, (phiR g).IsIntegerTail ↔ g.IsIntegerTail) ∧
     (∀ m : Nat, phiR (genX m) = genX (m + 1))) ∧
    -- (5) Full group isomorphism `Stab_F(1) ≃ F × F`
    ((∀ q : ThompsonStab1, prodToStab1 (stab1ToProd q) = q) ∧
     (∀ gh : ThompsonF × ThompsonF, stab1ToProd (prodToStab1 gh) = gh) ∧
     (∀ p q : ThompsonStab1, stab1ToProd (p.comp q) =
       ((stab1ToProd p).1.comp (stab1ToProd q).1, (stab1ToProd p).2.comp (stab1ToProd q).2))) :=
  ⟨fun _ _ hg hh => fl_fr_comm hg hh,
   fun _ hgL hgR => fl_inter_fr_eq_id hgL hgR,
   fun q hq => ⟨projL_inFL hq, projR_inFR q, stab1_decomp_exists hq,
     fun _ _ hg hh heq => stab1_decomp_unique hg hh heq⟩,
   ⟨phiL_inFL, phiL_comp, phiLInv_phiL, fun _ hh => phiL_phiLInv hh⟩,
   ⟨phiR_inFR, phiR_comp, phiRInv_phiR, fun _ hh => phiR_phiRInv hh,
    phiR_isIntegerTail_iff, phiR_genX⟩,
   ⟨prodToStab1_stab1ToProd, stab1ToProd_prodToStab1, stab1ToProd_comp⟩⟩

/-! ============================================================================
    PART 4 — Homology-Zero `ANN` Subgroup `Stab_F^0(1) := Stab_F(1) ∩ ker(sh_∞)`
             & Closed-UTLC `AltS1` Characterization
    ============================================================================ -/

/-- Kernel of asymptotic shift `ker(sh_∞) = { g | tailShift(g) = 0 }`. -/
def InKerShInf (g : PAHomeo) : Prop :=
  g.tailShift = Dyad.zero

/-- Homology-zero base-point stabilizer `Stab_F^0(1) := Stab_F(1) ∩ ker(sh_∞)`. -/
def InStab1Zero (g : PAHomeo) : Prop :=
  InStab1 g ∧ InKerShInf g

theorem inKerShInf_isIntegerTail {g : PAHomeo} (hg : InKerShInf g) : g.IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail; rw [hg]; rfl

theorem inKerShInf_bounded_support {g : PAHomeo} (hg : InKerShInf g)
    {x : Dyad} (hx : g.maxKnot ≤ x) : g.eval x = x := by
  rw [g.eval_tail hx, hg, Dyad.add_zero]

theorem inKerShInf_id : InKerShInf PAHomeo.id := PAHomeo.tailShift_id

theorem inKerShInf_comp {g h : PAHomeo} (hg : InKerShInf g) (hh : InKerShInf h) :
    InKerShInf (g.comp h) := by
  unfold InKerShInf at *; rw [PAHomeo.tailShift_comp, hg, hh, Dyad.add_zero]

theorem inKerShInf_inv {g : PAHomeo} (hg : InKerShInf g) : InKerShInf g.inv := by
  unfold InKerShInf at *; rw [PAHomeo.tailShift_inv, hg]
  exact Dyad.ext (by decide) rfl

theorem inFL_inKerShInf {g : PAHomeo} (hg : InFL g) : InKerShInf g :=
  inFL_tailShift_zero hg

theorem inStab1Zero_isIntegerTail {g : PAHomeo} (hg : InStab1Zero g) : g.IsIntegerTail :=
  inKerShInf_isIntegerTail hg.2

theorem inStab1Zero_id : InStab1Zero PAHomeo.id := ⟨inStab1_id, inKerShInf_id⟩

theorem inStab1Zero_comp {g h : PAHomeo} (hg : InStab1Zero g) (hh : InStab1Zero h) :
    InStab1Zero (g.comp h) :=
  ⟨inStab1_comp hg.1 hh.1, inKerShInf_comp hg.2 hh.2⟩

theorem inStab1Zero_inv {g : PAHomeo} (hg : InStab1Zero g) : InStab1Zero g.inv :=
  ⟨inStab1_inv hg.1, inKerShInf_inv hg.2⟩

/-- Bundled kernel subgroup `ker_F(sh_∞) := { g : PAHomeo // g.tailShift = 0 }`. -/
structure KerShInfF where
  val : PAHomeo
  tailZero : InKerShInf val

theorem KerShInfF.ext {a b : KerShInfF} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

def KerShInfF.id : KerShInfF := ⟨PAHomeo.id, inKerShInf_id⟩
def KerShInfF.comp (a b : KerShInfF) : KerShInfF :=
  ⟨a.val.comp b.val, inKerShInf_comp a.tailZero b.tailZero⟩
def KerShInfF.inv (a : KerShInfF) : KerShInfF :=
  ⟨a.val.inv, inKerShInf_inv a.tailZero⟩

/-- Bundled homology-zero stabilizer `Stab_F^0(1) := Stab_F(1) ∩ ker(sh_∞)`. -/
structure ThompsonStab1Zero where
  val : PAHomeo
  fixesOne : InStab1 val
  tailZero : InKerShInf val

theorem ThompsonStab1Zero.ext {a b : ThompsonStab1Zero} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

def ThompsonStab1Zero.id : ThompsonStab1Zero := ⟨PAHomeo.id, inStab1_id, inKerShInf_id⟩
def ThompsonStab1Zero.comp (a b : ThompsonStab1Zero) : ThompsonStab1Zero :=
  ⟨a.val.comp b.val, inStab1_comp a.fixesOne b.fixesOne, inKerShInf_comp a.tailZero b.tailZero⟩
def ThompsonStab1Zero.inv (a : ThompsonStab1Zero) : ThompsonStab1Zero :=
  ⟨a.val.inv, inStab1_inv a.fixesOne, inKerShInf_inv a.tailZero⟩

/-- Explicit isomorphism `Stab_F^0(1) → F × ker_F(sh_∞)`. -/
def stab1ZeroToProd (q : ThompsonStab1Zero) : ThompsonF × KerShInfF :=
  (⟨phiLInv (projL q.val), phiLInv_isIntegerTail (projL_inFL q.fixesOne)⟩,
   ⟨phiRInv (projR q.val), by
     unfold InKerShInf
     rw [← phiR_tailShift (phiRInv (projR q.val)), phiR_phiRInv (projR_inFR q.val)]
     have hcomp := PAHomeo.tailShift_comp (projL q.val) (projR q.val)
     rw [stab1_decomp_exists q.fixesOne, inFL_tailShift_zero (projL_inFL q.fixesOne),
         Dyad.zero_add, q.tailZero] at hcomp
     exact hcomp.symm⟩)

/-- Explicit inverse isomorphism `F × ker_F(sh_∞) → Stab_F^0(1)`. -/
def prodToStab1Zero (gh : ThompsonF × KerShInfF) : ThompsonStab1Zero :=
  ⟨(phiL gh.1).comp (phiR gh.2.val),
   inStab1_comp (inFL_inStab1 (phiL_inFL gh.1)) (inFR_inStab1 (phiR_inFR gh.2.val)),
   inKerShInf_comp (inFL_inKerShInf (phiL_inFL gh.1)) (by
     unfold InKerShInf; rw [phiR_tailShift]; exact gh.2.tailZero)⟩

theorem prodToStab1Zero_stab1ZeroToProd (q : ThompsonStab1Zero) :
    prodToStab1Zero (stab1ZeroToProd q) = q := by
  apply ThompsonStab1Zero.ext
  change (phiL (phiLInvF (projL q.val) (projL_inFL q.fixesOne))).comp (phiR (phiRInv (projR q.val))) = q.val
  rw [phiL_phiLInv (projL_inFL q.fixesOne), phiR_phiRInv (projR_inFR q.val),
      stab1_decomp_exists q.fixesOne]

theorem stab1ZeroToProd_prodToStab1Zero (gh : ThompsonF × KerShInfF) :
    stab1ZeroToProd (prodToStab1Zero gh) = gh := by
  have hun := stab1_decomp_unique (phiL_inFL gh.1) (phiR_inFR gh.2.val) rfl
  apply Prod.ext
  · apply ThompsonF.ext
    change phiLInv (projL ((phiL gh.1).comp (phiR gh.2.val))) = gh.1.val
    rw [← hun.1, phiLInv_phiL]
  · apply KerShInfF.ext
    change phiRInv (projR ((phiL gh.1).comp (phiR gh.2.val))) = gh.2.val
    rw [← hun.2, phiRInv_phiR]

theorem prodToStab1Zero_comp (p q : ThompsonF × KerShInfF) :
    prodToStab1Zero (p.1.comp q.1, p.2.comp q.2) =
      (prodToStab1Zero p).comp (prodToStab1Zero q) := by
  apply ThompsonStab1Zero.ext
  change (phiL (p.1.comp q.1)).comp (phiR (p.2.val.comp q.2.val)) =
    ((phiL p.1).comp (phiR p.2.val)).comp ((phiL q.1).comp (phiR q.2.val))
  rw [phiL_comp, phiR_comp]
  calc
    ((phiL p.1).comp (phiL q.1)).comp ((phiR p.2.val).comp (phiR q.2.val))
        = (phiL p.1).comp (((phiL q.1).comp (phiR p.2.val)).comp (phiR q.2.val)) := by
          simp only [PAHomeo.comp_assoc]
    _ = (phiL p.1).comp (((phiR p.2.val).comp (phiL q.1)).comp (phiR q.2.val)) := by
          rw [fl_fr_comm (phiL_inFL q.1) (phiR_inFR p.2.val)]
    _ = ((phiL p.1).comp (phiR p.2.val)).comp ((phiL q.1).comp (phiR q.2.val)) := by
          simp only [PAHomeo.comp_assoc]

theorem stab1ZeroToProd_comp (p q : ThompsonStab1Zero) :
    stab1ZeroToProd (p.comp q) =
      ((stab1ZeroToProd p).1.comp (stab1ZeroToProd q).1,
       (stab1ZeroToProd p).2.comp (stab1ZeroToProd q).2) := by
  have h1 := prodToStab1Zero_comp (stab1ZeroToProd p) (stab1ZeroToProd q)
  rw [prodToStab1Zero_stab1ZeroToProd p, prodToStab1Zero_stab1ZeroToProd q] at h1
  have h2 := congrArg stab1ZeroToProd h1.symm
  rw [stab1ZeroToProd_prodToStab1Zero] at h2
  exact h2

/-- **HEADLINE THEOREM 2 (`theorem_sh_inf_factors_through_right_component`)**:
    On `Stab(1)`, the abelianization `(a_0, sh_∞)` decouples DIAGONALLY across `F_L × F_R`:
    for every `q = q_L ∘ q_R` (`q_L ∈ F_L`, `q_R ∈ F_R`):
    1. `sh_∞(q_L) = 0` ALWAYS, and `sh_∞(q) = sh_∞(q_R)`;
    2. `a_0(q_R) = 0` ALWAYS, and `a_0(q) = a_0(q_L)`;
    3. `χ(q) = (a_0(q_L), sh_∞(q_R))`;
    4. `q ∈ ker(sh_∞) ⟺ q_R ∈ ker(sh_∞)`;
    5. Exact group isomorphism `Stab_F^0(1) := Stab_F(1) ∩ ker(sh_∞) ≅ F × ker_F(sh_∞)`! -/
theorem theorem_sh_inf_factors_through_right_component :
    (∀ q qL qR : PAHomeo, InFL qL → InFR qR → qL.comp qR = q →
      qL.tailShift = Dyad.zero ∧
      q.tailShift = qR.tailShift ∧
      qR.a0 = 0 ∧
      q.a0 = qL.a0 ∧
      q.chi = (qL.a0, qR.tailShift) ∧
      (InKerShInf q ↔ InKerShInf qR)) ∧
    ((∀ q : ThompsonStab1Zero, prodToStab1Zero (stab1ZeroToProd q) = q) ∧
     (∀ gh : ThompsonF × KerShInfF, stab1ZeroToProd (prodToStab1Zero gh) = gh) ∧
     (∀ p q : ThompsonStab1Zero, stab1ZeroToProd (p.comp q) =
       ((stab1ZeroToProd p).1.comp (stab1ZeroToProd q).1,
        (stab1ZeroToProd p).2.comp (stab1ZeroToProd q).2))) := by
  refine ⟨?_, ⟨prodToStab1Zero_stab1ZeroToProd, stab1ZeroToProd_prodToStab1Zero, stab1ZeroToProd_comp⟩⟩
  intro q qL qR hL hR heq
  have htsL : qL.tailShift = Dyad.zero := inFL_tailShift_zero hL
  have htsQ : q.tailShift = qR.tailShift := by
    rw [← heq, PAHomeo.tailShift_comp, htsL, Dyad.zero_add]
  have ha0R : qR.a0 = 0 := inFR_a0_zero hR
  have ha0Q : q.a0 = qL.a0 := by
    rw [← heq, PAHomeo.a0_comp, ha0R, Int.add_zero]
  refine ⟨htsL, htsQ, ha0R, ha0Q, ?_, ?_⟩
  · unfold PAHomeo.chi; rw [ha0Q, htsQ]
  · unfold InKerShInf; rw [htsQ]

/-! ### S8S10 Diagrammatic Collision Span Bridge & Closed-UTLC `ANN` Characterization -/

/-- Diagrammatic left-to-right composition `(a · b)(x) = b(a(x))` matching `35H` / `s8s10-cdd101`. -/
def diagComp (a b : PAHomeo) : PAHomeo := b.comp a

theorem diagComp_eval (a b : PAHomeo) (x : Dyad) :
    (diagComp a b).eval x = b.eval (a.eval x) :=
  PAHomeo.comp_eval b a x

theorem diagComp_assoc (a b c : PAHomeo) :
    diagComp (diagComp a b) c = diagComp a (diagComp b c) :=
  (PAHomeo.comp_assoc c b a).symm

/-- S8S10 `dupPos >< dupNeg` collision span triple `(p_A, w, p_B)` in `PAHomeo`. -/
structure CollisionSpan where
  pA : PAHomeo
  w  : PAHomeo
  pB : PAHomeo

/-- Relative quotient `Q_rel(p_A, w, p_B) := (p_A · w) · p_B⁻¹` (diagrammatic order). -/
def relQuot (s : CollisionSpan) : PAHomeo :=
  diagComp (diagComp s.pA s.w) s.pB.inv

/-- Exact `ANN` predicate: `(p_A · w)(1) = p_B(1)`. -/
def ann (s : CollisionSpan) : Prop :=
  (diagComp s.pA s.w).eval Dyad.one = s.pB.eval Dyad.one

theorem ann_iff_relQuot_inStab1 (s : CollisionSpan) :
    ann s ↔ InStab1 (relQuot s) := by
  unfold ann InStab1 relQuot
  simp only [diagComp_eval]
  constructor
  · intro h; rw [h, s.pB.inv_eval_cancel]
  · intro h
    have h1 := congrArg s.pB.eval h
    rw [s.pB.eval_inv_cancel] at h1
    exact h1

/-- S8S10 edge shift-homology coboundary invariant `sh_∞(w) = lvlV - lvlU`. -/
def EdgeHomology (lvlU lvlV : Int) (w : PAHomeo) : Prop :=
  w.tailShift = Dyad.ofInt (lvlV - lvlU)

/-- S8S10 fan shift-homology coboundary invariant `sh_∞(p) = lvlF - origLvl`. -/
def FanHomology (lvlF origLvl : Int) (p : PAHomeo) : Prop :=
  p.tailShift = Dyad.ofInt (lvlF - origLvl)

/-- Exact closed-UTLC same-origin shift-homology conservation (`35H` instantiated in `PAHomeo`):
    `oA = oB → sh_∞(Q_rel) = 0`. -/
theorem closed_utlc_same_origin_kerShInf (La Lb oA oB : Int) (s : CollisionSpan)
    (hA : FanHomology La oA s.pA)
    (hB : FanHomology Lb oB s.pB)
    (hw : EdgeHomology La Lb s.w)
    (hsame : oA = oB) :
    InKerShInf (relQuot s) := by
  unfold InKerShInf relQuot diagComp
  rw [PAHomeo.tailShift_comp, PAHomeo.tailShift_comp, PAHomeo.tailShift_inv, hA, hB, hw]
  have hneg : -Dyad.ofInt (Lb - oB) = Dyad.ofInt (-(Lb - oB)) := rfl
  rw [hneg, Dyad.ofInt_add, Dyad.ofInt_add]
  have h0 : -(Lb - oB) + ((Lb - La) + (La - oA)) = 0 := by omega
  rw [h0]; rfl

/-- **HEADLINE THEOREM 3 (`theorem_utlc_ann_exact_characterization`)**:
    Exact algebraic characterization of EVERY closed-UTLC `ANN` collision span `(p_A, w, p_B)`
    (with same-origin homology `sh_∞(Q_rel) = 0`):
    1. `Q_rel ∈ Stab_F^0(1) := Stab_F(1) ∩ ker(sh_∞)` (and `Q_rel.IsIntegerTail`);
    2. Unique commuting decomposition `Q_rel = q_L ∘ q_R = q_R ∘ q_L` with
       `q_L ∈ F_{(0, 1]}` AND `q_R ∈ F_{[1, ∞)} ∩ ker(sh_∞)`;
    3. Bounded support of right component: `∀ x ≥ maxKnot(q_R), q_R(x) = x`;
    4. Exact `AltS1` localization: `a_0(Q_rel) = a_0(q_L)` while `a_0(q_R) = 0` and
       `sh_∞(q_L) = sh_∞(q_R) = 0`;
    5. **`AltS1` Variation Lower Bound**: `|a_0(Q_rel)| ≤ V(q_L)` — 100% of `|a_0(Q_rel)| = |e_0|`
       lives inside the left component `q_L ∈ F_{(0, 1]}`!
    6. **`AltS1` Non-Lift Obstruction**: whenever `a_0(Q_rel) ≠ 0`, `q_L ≠ id`, `Q_rel ∉ F_R`,
       and `Q_rel ≠ phiR(g) = lift(1, g)` for EVERY `g ∈ PAHomeo`! -/
theorem theorem_utlc_ann_exact_characterization
    (s : CollisionSpan) (hann : ann s) (hsh : InKerShInf (relQuot s)) :
    let Q  := relQuot s
    let qL := projL Q
    let qR := projR Q
    InStab1Zero Q ∧
    Q.IsIntegerTail ∧
    InFL qL ∧ InFR qR ∧ InKerShInf qR ∧
    qL.comp qR = Q ∧ qR.comp qL = Q ∧
    (∀ g h : PAHomeo, InFL g → InFR h → g.comp h = Q → g = qL ∧ h = qR) ∧
    (∀ x : Dyad, qR.maxKnot ≤ x → qR.eval x = x) ∧
    Q.a0 = qL.a0 ∧ qR.a0 = 0 ∧
    qL.tailShift = Dyad.zero ∧ qR.tailShift = Dyad.zero ∧
    Q.a0.natAbs ≤ V qL ∧
    (Q.a0 ≠ 0 → qL ≠ PAHomeo.id ∧ ¬ InFR Q ∧ ∀ g : PAHomeo, Q ≠ phiR g) := by
  intro Q qL qR
  have hQstab : InStab1 Q := (ann_iff_relQuot_inStab1 s).mp hann
  have hL : InFL qL := projL_inFL hQstab
  have hR : InFR qR := projR_inFR Q
  have hcomp : qL.comp qR = Q := stab1_decomp_exists hQstab
  have hfact := theorem_sh_inf_factors_through_right_component.1 Q qL qR hL hR hcomp
  have hkerR : InKerShInf qR := hfact.2.2.2.2.2.mp hsh
  refine ⟨⟨hQstab, hsh⟩, inKerShInf_isIntegerTail hsh, hL, hR, hkerR, hcomp, ?_, ?_, ?_,
          hfact.2.2.2.1, hfact.2.2.1, hfact.1, hkerR, ?_, ?_⟩
  · rw [← fl_fr_comm hL hR, hcomp]
  · exact fun _ _ hg hh heq => stab1_decomp_unique hg hh heq
  · exact fun _ hx => inKerShInf_bounded_support hkerR hx
  · rw [hfact.2.2.2.1]; exact a0_natAbs_le_V qL
  · intro hne
    refine ⟨?_, ?_, ?_⟩
    · intro hid
      have ha0 : qL.a0 = 0 := by rw [hid]; rfl
      rw [hfact.2.2.2.1, ha0] at hne; exact hne rfl
    · intro hQFR
      exact hne (inFR_a0_zero hQFR)
    · intro g hEq
      have hQFR : InFR Q := by rw [hEq]; exact phiR_inFR g
      exact hne (inFR_a0_zero hQFR)

/-! ### Concrete Kernel-Certified Witness in `Stab_F^0(1)` (`AltS1`-Type Non-Trivial Split) -/

/-- Canonical generator `genFL0 = Φ_L(x_0) ∈ F_L`:
    slopes `2` on `[0, 1/4]`, `1` on `[1/4, 1/2]`, `1/2` on `[1/2, 1]`, `1` on `[1, ∞)`. -/
def genFL0 : PAHomeo :=
  ⟨[(Dyad.mkNorm 1 2, -1), (Dyad.mkNorm 1 1, -1), (Dyad.one, 1)],
   ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
   ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩

theorem genFL0_inFL : InFL genFL0 := by
  rw [inFL_iff_knots_tailShift]
  refine ⟨?_, by decide⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp1
  · decide
  · rcases List.mem_cons.mp hp1 with rfl | hp2
    · decide
    · rcases List.mem_cons.mp hp2 with rfl | hp3
      · decide
      · cases hp3

theorem genFL0_a0 : genFL0.a0 = 1 := by decide
theorem genFL0_lSlope_one : genFL0.lSlope Dyad.one = -1 := by decide
theorem genFL0_ne_id : genFL0 ≠ PAHomeo.id := by decide

/-- Kernel-certified exact identification of `genFL0` with Brown–Geoghegan's `Φ_L(x_0)`. -/
theorem genFL0_eq_phiL_x0 : genFL0 = phiL (ThompsonF.genX 0) := by decide

theorem comm01_knots :
    comm01.knots = [(Dyad.ofNat 1, -1), (Dyad.ofNat 3, 2), (Dyad.ofNat 4, -1)] := by
  decide

theorem comm01_inFR : InFR comm01 := by
  rw [inFR_iff_a0_knots]
  refine ⟨by decide, ?_⟩
  intro p hp
  rw [comm01_knots] at hp
  rcases List.mem_cons.mp hp with rfl | hp1
  · decide
  · rcases List.mem_cons.mp hp1 with rfl | hp2
    · decide
    · rcases List.mem_cons.mp hp2 with rfl | hp3
      · decide
      · cases hp3

theorem comm01_inKerShInf : InKerShInf comm01 := by unfold InKerShInf; decide
theorem comm01_inStab1Zero : InStab1Zero comm01 := ⟨inFR_inStab1 comm01_inFR, comm01_inKerShInf⟩
theorem comm01_ne_id : comm01 ≠ PAHomeo.id := by decide

/-- Concrete non-trivial witness `altS1Witness = Φ_L(x_0) ∘ [x_0, x_1] ∈ Stab_F^0(1)` with BOTH
    factors non-trivial (`q_L = genFL0 ≠ id`, `q_R = comm01 ≠ id`), `a_0 = 1`, `sh_∞ = 0`,
    and exact breakpoint cancellation at `x = 1` (`J_{q_L}(1) = +1`, `J_{q_R}(1) = -1`, `J_q(1) = 0`)! -/
def altS1Witness : PAHomeo := genFL0.comp comm01

theorem altS1Witness_properties :
    InStab1Zero altS1Witness ∧
    projL altS1Witness = genFL0 ∧
    projR altS1Witness = comm01 ∧
    altS1Witness.a0 = 1 ∧
    altS1Witness.tailShift = Dyad.zero ∧
    J genFL0 Dyad.one = 1 ∧
    J comm01 Dyad.one = -1 ∧
    J altS1Witness Dyad.one = 0 := by
  have hun := stab1_decomp_unique genFL0_inFL comm01_inFR rfl
  refine ⟨inStab1Zero_comp ⟨inFL_inStab1 genFL0_inFL, inFL_inKerShInf genFL0_inFL⟩ comm01_inStab1Zero,
          hun.1.symm, hun.2.symm, by decide, by decide, ?_, ?_, ?_⟩
  · rw [J_eq_lookup]; decide
  · rw [J_eq_lookup]; decide
  · rw [J_eq_lookup]; decide

/-! ============================================================================
    PART 5 — Exact Coset-Space Geometry `Stab_F(1) \ F ≃ Dyad_{>0}`,
             Non-Normality & Trivial Normal Core, and Breakpoint Decoupling at `1`
    ============================================================================ -/

/-- Positive dyadic rationals `Dyad_{>0} = { y ∈ ℤ[1/2] | y > 0 }`. -/
abbrev DyadPos := { y : Dyad // Dyad.zero < y }

/-- Constructive ≤3-knot transitivity witness `reachDyad(y) ∈ F` satisfying `reachDyad(y)(1) = y`
    and integer tail shift `b = ⌊y⌋ ∈ ℕ` for EVERY positive dyadic `y > 0`! -/
def reachDyadPA (y : Dyad) (hy : Dyad.zero < y) : PAHomeo :=
  let s := y.floorLog2
  let b := y.floorNat
  let X := Dyad.ofNat (b + 2) - y
  have hy0 : Dyad.zero ≤ y := Dyad.le_of_lt hy
  have hX1 : Dyad.one < X := by
    have hlt := Dyad.lt_ofNat_floorNat_succ hy0
    have hpos : Dyad.zero < Dyad.ofNat (b + 1) - y := (Dyad.sub_pos_iff y _).mpr hlt
    have hXsub : X - Dyad.one = Dyad.ofNat (b + 1) - y := by
      have hb2 : Dyad.ofNat (b + 2) = Dyad.ofNat (b + 1) + Dyad.one :=
        (Dyad.ofNat_add_ofNat (b + 1) 1).symm
      change (Dyad.ofNat (b + 2) - y) - Dyad.one = Dyad.ofNat (b + 1) - y
      rw [hb2, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.add_assoc,
          Dyad.add_comm (-y) (-Dyad.one), ← Dyad.add_assoc, Dyad.add_assoc (Dyad.ofNat (b + 1)),
          Dyad.add_neg_self, Dyad.add_zero, ← Dyad.sub_eq_add_neg]
    rw [← Dyad.sub_pos_iff, hXsub]; exact hpos
  let tailKs : List (Dyad × Int) :=
    if 1 - s = 0 then [(X, -1)] else [(Dyad.one, 1 - s), (X, -1)]
  have htail_sorted : ChainLt Dyad.one tailKs ∨ (∃ j, tailKs = [(Dyad.one, j), (X, -1)]) := by
    by_cases hs : 1 - s = 0
    · left; simp only [tailKs, hs, ite_true]; exact ⟨hX1, trivial⟩
    · right; exact ⟨1 - s, by simp [tailKs, hs]⟩
  have htail_nz : AllNonzeroJumps tailKs := by
    by_cases hs : 1 - s = 0
    · simp only [tailKs, hs, ite_true]; exact ⟨by decide, trivial⟩
    · simp only [tailKs, hs, ite_false]; exact ⟨hs, by decide, trivial⟩
  if heq : y = Dyad.mulPow2 s Dyad.one then
    ⟨tailKs,
     by rcases htail_sorted with hlt | ⟨j, hj⟩
        · exact ChainLt.weaken (by decide : Dyad.zero < Dyad.one) hlt
        · rw [hj]; exact ⟨by decide, hX1, trivial⟩,
     htail_nz⟩
  else
    let c := Dyad.mulPow2 (-s) y - Dyad.one
    have hsp := Dyad.floorLog2_spec hy
    have hlt_pow : Dyad.mulPow2 s Dyad.one < y := by
      rcases Dyad.le_iff_lt_or_eq.mp hsp.1 with hlt | hEq
      · exact hlt
      · exact False.elim (heq hEq.symm)
    have hc0 : Dyad.zero < c := by
      have h1 := Dyad.mulPow2_strictMono (-s) hlt_pow
      rw [Dyad.mulPow2_mulPow2] at h1
      have h0 : -s + s = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp] at h1
      exact (Dyad.sub_pos_iff Dyad.one _).mpr h1
    have hc1 : c < Dyad.one := by
      have h1 := Dyad.mulPow2_strictMono (-s) hsp.2
      rw [Dyad.mulPow2_mulPow2] at h1
      have h0 : -s + (s + 1) = 1 := by omega
      rw [h0, Dyad.mulPow2_one_eq_add_self] at h1
      have h2 := Dyad.add_lt_add_right (-Dyad.one) h1
      rw [← Dyad.sub_eq_add_neg, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero] at h2
      exact h2
    ⟨(c, -1) :: tailKs,
     ⟨hc0, by
       rcases htail_sorted with hlt | ⟨j, hj⟩
       · exact ChainLt.weaken hc1 hlt
       · rw [hj]; exact ⟨hc1, hX1, trivial⟩⟩,
     ⟨by decide, htail_nz⟩⟩

theorem reachDyadPA_eval_one_and_tail (y : Dyad) (hy : Dyad.zero < y) :
    (reachDyadPA y hy).eval Dyad.one = y ∧
    (reachDyadPA y hy).tailShift = Dyad.ofNat y.floorNat := by
  let s := y.floorLog2
  let b := y.floorNat
  let X := Dyad.ofNat (b + 2) - y
  have hy0 : Dyad.zero ≤ y := Dyad.le_of_lt hy
  have hX1 : Dyad.one < X := by
    have hlt := Dyad.lt_ofNat_floorNat_succ hy0
    have hpos : Dyad.zero < Dyad.ofNat (b + 1) - y := (Dyad.sub_pos_iff y _).mpr hlt
    have hXsub : X - Dyad.one = Dyad.ofNat (b + 1) - y := by
      have hb2 : Dyad.ofNat (b + 2) = Dyad.ofNat (b + 1) + Dyad.one :=
        (Dyad.ofNat_add_ofNat (b + 1) 1).symm
      change (Dyad.ofNat (b + 2) - y) - Dyad.one = Dyad.ofNat (b + 1) - y
      rw [hb2, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.add_assoc,
          Dyad.add_comm (-y) (-Dyad.one), ← Dyad.add_assoc, Dyad.add_assoc (Dyad.ofNat (b + 1)),
          Dyad.add_neg_self, Dyad.add_zero, ← Dyad.sub_eq_add_neg]
    rw [← Dyad.sub_pos_iff, hXsub]; exact hpos
  let tailKs : List (Dyad × Int) :=
    if 1 - s = 0 then [(X, -1)] else [(Dyad.one, 1 - s), (X, -1)]
  have htail_sum : sumJumps tailKs = -s := by
    by_cases hs : 1 - s = 0
    · simp only [tailKs, hs, ite_true, sumJumps]; omega
    · simp only [tailKs, hs, ite_false, sumJumps]; omega
  have htail_gt1 : sumJumpsGt tailKs Dyad.one = -1 := by
    by_cases hs : 1 - s = 0
    · simp only [tailKs, hs, ite_true, sumJumpsGt, hX1, ite_true, Int.add_zero]
    · simp only [tailKs, hs, ite_false, sumJumpsGt, Dyad.lt_irrefl, ite_false, hX1, ite_true,
                 Int.zero_add, Int.add_zero]
  have htail_gtX : sumJumpsGt tailKs X = 0 := by
    have hn1 : ¬ (X < Dyad.one) := Dyad.not_lt.mpr (Dyad.le_of_lt hX1)
    by_cases hs : 1 - s = 0
    · simp only [tailKs, hs, ite_true, sumJumpsGt, Dyad.lt_irrefl, ite_false, Int.add_zero]
    · simp only [tailKs, hs, ite_false, sumJumpsGt, hn1, Dyad.lt_irrefl, ite_false, Int.add_zero]
  have htail_no1X : ∀ p ∈ tailKs, p.1 ≤ Dyad.one ∨ X ≤ p.1 := by
    intro p hp
    by_cases hs : 1 - s = 0
    · simp only [tailKs, hs, ite_true, List.mem_singleton] at hp
      rw [hp]; exact Or.inr (Dyad.le_refl X)
    · simp only [tailKs, hs, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl (Dyad.le_refl Dyad.one)
      · exact Or.inr (Dyad.le_refl X)
  have htail_leX : ∀ p ∈ tailKs, p.1 ≤ X := by
    intro p hp
    by_cases hs : 1 - s = 0
    · simp only [tailKs, hs, ite_true, List.mem_singleton] at hp
      rw [hp]; exact Dyad.le_refl X
    · simp only [tailKs, hs, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Dyad.le_of_lt hX1
      · exact Dyad.le_refl X
  have h_yX : y + Dyad.mulPow2 1 (X - Dyad.one) = X + Dyad.ofNat b := by
    rw [Dyad.mulPow2_one_eq_add_self]
    have hb2 : Dyad.ofNat (b + 2) = (Dyad.ofNat b + Dyad.one) + Dyad.one := by
      change Dyad.ofNat (b + 1 + 1) = (Dyad.ofNat b + Dyad.ofNat 1) + Dyad.ofNat 1
      rw [Dyad.ofNat_add_ofNat, Dyad.ofNat_add_ofNat]
    have hyX : y + X = (Dyad.ofNat b + Dyad.one) + Dyad.one := by
      change y + (Dyad.ofNat (b + 2) - y) = _
      rw [Dyad.add_sub_cancel, hb2]
    have h1 : y + (X - Dyad.one) = Dyad.ofNat b + Dyad.one := by
      rw [Dyad.sub_eq_add_neg, ← Dyad.add_assoc, hyX, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
    rw [← Dyad.add_assoc, h1, Dyad.sub_eq_add_neg, Dyad.add_assoc (Dyad.ofNat b) Dyad.one,
        Dyad.add_comm X (-Dyad.one), ← Dyad.add_assoc Dyad.one (-Dyad.one),
        Dyad.add_neg_self, Dyad.zero_add, Dyad.add_comm]
  -- Shared suffix proof: once `g.eval 1 = y`, `g.rSlope 1 = 1`, `g.rSlope X = 0`, and no knot in `(1, X)` or `> X`,
  -- we immediately get `g.tailShift = Dyad.ofNat b`!
  have hfinish : ∀ g : PAHomeo, g.eval Dyad.one = y → g.rSlope Dyad.one = 1 →
      (∀ p ∈ g.knots, p.1 ≤ Dyad.one ∨ X ≤ p.1) → (∀ p ∈ g.knots, p.1 ≤ X) →
      g.eval Dyad.one = y ∧ g.tailShift = Dyad.ofNat b := by
    intro g hg1 hr1 hno1X hleX
    refine ⟨hg1, ?_⟩
    apply PAHomeo.tailShift_of_eventually_add g X (Dyad.ofNat b)
    intro x hx
    have hgX : g.eval X = X + Dyad.ofNat b := by
      have h := g.eval_interval_affine (Dyad.le_of_lt hX1) hno1X
      rw [hg1, hr1, h_yX] at h; exact h
    have hrX : g.rSlope X = 0 := by
      unfold PAHomeo.rSlope
      have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, p.1 ≤ X) → sumJumpsGt ks X = 0 := by
        intro ks hks; induction ks with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨xk, jk⟩
          have hng : ¬ (X < xk) := Dyad.not_lt.mpr (hks (xk, jk) (List.mem_cons_self ..))
          simp only [sumJumpsGt, hng, ite_false, Int.zero_add]
          exact ih (fun r hr => hks r (List.mem_cons_of_mem _ hr))
      rw [haux g.knots hleX]; rfl
    have hnoXx : ∀ p ∈ g.knots, p.1 ≤ X ∨ x ≤ p.1 := fun p hp => Or.inl (hleX p hp)
    have hgx := g.eval_interval_affine hx hnoXx
    rw [hgX, hrX, Dyad.mulPow2_zero_exp, Dyad.add_comm X (Dyad.ofNat b),
        Dyad.add_assoc, Dyad.add_sub_cancel, Dyad.add_comm] at hgx
    exact hgx
  let g := reachDyadPA y hy
  by_cases heq : y = Dyad.mulPow2 s Dyad.one
  · have hg_knots : g.knots = tailKs := by
      unfold g reachDyadPA; dsimp only; rw [dif_pos heq]
    have ha0 : g.a0 = s := by unfold PAHomeo.a0; rw [hg_knots, htail_sum]; omega
    have hr1 : g.rSlope Dyad.one = 1 := by unfold PAHomeo.rSlope; rw [hg_knots, htail_gt1]; rfl
    have hno01 : ∀ p ∈ g.knots, p.1 ≤ Dyad.zero ∨ Dyad.one ≤ p.1 := by
      intro p hp
      rw [hg_knots] at hp
      rcases htail_no1X p hp with h1 | h2
      · by_cases hs : 1 - s = 0
        · simp only [tailKs, hs, ite_true, List.mem_singleton] at hp
          rw [hp]; exact Or.inr (Dyad.le_of_lt hX1)
        · simp only [tailKs, hs, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact Or.inr (Dyad.le_refl Dyad.one)
          · exact Or.inr (Dyad.le_of_lt hX1)
      · exact Or.inr (Dyad.le_trans (Dyad.le_of_lt hX1) h2)
    have hg1 : g.eval Dyad.one = y := by
      have h := g.eval_interval_affine (by decide : Dyad.zero ≤ Dyad.one) hno01
      rw [g.eval_zero, Dyad.zero_add, Dyad.sub_zero, g.rSlope_zero, ha0, ← heq] at h
      exact h
    exact hfinish g hg1 hr1 (fun p hp => htail_no1X p (hg_knots ▸ hp))
      (fun p hp => htail_leX p (hg_knots ▸ hp))
  · let c := Dyad.mulPow2 (-s) y - Dyad.one
    have hg_knots : g.knots = (c, -1) :: tailKs := by
      unfold g reachDyadPA; dsimp only; rw [dif_neg heq]
    have hsp := Dyad.floorLog2_spec hy
    have hlt_pow : Dyad.mulPow2 s Dyad.one < y := by
      rcases Dyad.le_iff_lt_or_eq.mp hsp.1 with hlt | hEq
      · exact hlt
      · exact False.elim (heq hEq.symm)
    have hc0 : Dyad.zero < c := by
      have h1 := Dyad.mulPow2_strictMono (-s) hlt_pow
      rw [Dyad.mulPow2_mulPow2] at h1
      have h0 : -s + s = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp] at h1
      exact (Dyad.sub_pos_iff Dyad.one _).mpr h1
    have hc1 : c < Dyad.one := by
      have h1 := Dyad.mulPow2_strictMono (-s) hsp.2
      rw [Dyad.mulPow2_mulPow2] at h1
      have h0 : -s + (s + 1) = 1 := by omega
      rw [h0, Dyad.mulPow2_one_eq_add_self] at h1
      have h2 := Dyad.add_lt_add_right (-Dyad.one) h1
      rw [← Dyad.sub_eq_add_neg, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero] at h2
      exact h2
    have ha0 : g.a0 = s + 1 := by
      unfold PAHomeo.a0; rw [hg_knots]; simp only [sumJumps, htail_sum]; omega
    have hrc : g.rSlope c = s := by
      unfold PAHomeo.rSlope; rw [hg_knots]
      simp only [sumJumpsGt, Dyad.lt_irrefl, ite_false, Int.zero_add]
      have hgtc : sumJumpsGt tailKs c = sumJumps tailKs := by
        by_cases hs : 1 - s = 0
        · simp only [tailKs, hs, ite_true, sumJumpsGt, sumJumps, Dyad.lt_trans hc1 hX1, ite_true]
        · simp only [tailKs, hs, ite_false, sumJumpsGt, sumJumps, hc1, Dyad.lt_trans hc1 hX1, ite_true]
      rw [hgtc, htail_sum]; omega
    have hr1 : g.rSlope Dyad.one = 1 := by
      unfold PAHomeo.rSlope; rw [hg_knots]
      have hnc : ¬ (Dyad.one < c) := Dyad.not_lt.mpr (Dyad.le_of_lt hc1)
      simp only [sumJumpsGt, hnc, ite_false, Int.zero_add, htail_gt1]; rfl
    have hno0c : ∀ p ∈ g.knots, p.1 ≤ Dyad.zero ∨ c ≤ p.1 := by
      intro p hp
      rw [hg_knots] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inr (Dyad.le_refl c)
      · rcases htail_no1X p htl with h1 | h2
        · by_cases hs : 1 - s = 0
          · simp only [tailKs, hs, ite_true, List.mem_singleton] at htl
            rw [htl]; exact Or.inr (Dyad.le_of_lt (Dyad.lt_trans hc1 hX1))
          · simp only [tailKs, hs, ite_false, List.mem_cons, List.not_mem_nil, or_false] at htl
            rcases htl with rfl | rfl
            · exact Or.inr (Dyad.le_of_lt hc1)
            · exact Or.inr (Dyad.le_of_lt (Dyad.lt_trans hc1 hX1))
        · exact Or.inr (Dyad.le_of_lt (Dyad.lt_of_lt_of_le (Dyad.lt_trans hc1 hX1) h2))
    have hnoc1 : ∀ p ∈ g.knots, p.1 ≤ c ∨ Dyad.one ≤ p.1 := by
      intro p hp
      rw [hg_knots] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inl (Dyad.le_refl c)
      · by_cases hs : 1 - s = 0
        · simp only [tailKs, hs, ite_true, List.mem_singleton] at htl
          rw [htl]; exact Or.inr (Dyad.le_of_lt hX1)
        · simp only [tailKs, hs, ite_false, List.mem_cons, List.not_mem_nil, or_false] at htl
          rcases htl with rfl | rfl
          · exact Or.inr (Dyad.le_refl Dyad.one)
          · exact Or.inr (Dyad.le_of_lt hX1)
    have hgc : g.eval c = Dyad.mulPow2 (s + 1) c := by
      have h := g.eval_interval_affine (Dyad.le_of_lt hc0) hno0c
      rw [g.eval_zero, Dyad.zero_add, Dyad.sub_zero, g.rSlope_zero, ha0] at h; exact h
    have hg1 : g.eval Dyad.one = y := by
      have h := g.eval_interval_affine (Dyad.le_of_lt hc1) hnoc1
      rw [hgc, hrc] at h
      have h1 : Dyad.mulPow2 (s + 1) c = Dyad.mulPow2 s (Dyad.mulPow2 1 c) := by
        rw [Dyad.mulPow2_mulPow2]
      rw [h1, ← Dyad.mulPow2_add, Dyad.mulPow2_one_eq_add_self, Dyad.add_assoc,
          Dyad.add_sub_cancel, show c + Dyad.one = Dyad.mulPow2 (-s) y by
            simp only [c]; rw [Dyad.add_comm, Dyad.add_sub_cancel],
          Dyad.mulPow2_mulPow2] at h
      have h0 : s + -s = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp] at h; exact h
    have hno1X : ∀ p ∈ g.knots, p.1 ≤ Dyad.one ∨ X ≤ p.1 := by
      intro p hp
      rw [hg_knots] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Or.inl (Dyad.le_of_lt hc1)
      · exact htail_no1X p htl
    have hleX : ∀ p ∈ g.knots, p.1 ≤ X := by
      intro p hp
      rw [hg_knots] at hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Dyad.le_of_lt (Dyad.lt_trans hc1 hX1)
      · exact htail_leX p htl
    exact hfinish g hg1 hr1 hno1X hleX

/-- Bundled constructive transitivity witness `reachDyad : Dyad_{>0} → ThompsonF`. -/
def reachDyad (y : Dyad) (hy : Dyad.zero < y) : ThompsonF :=
  ⟨reachDyadPA y hy, by
    unfold PAHomeo.IsIntegerTail
    rw [(reachDyadPA_eval_one_and_tail y hy).2]; rfl⟩

theorem reachDyad_eval_one (y : Dyad) (hy : Dyad.zero < y) :
    (reachDyad y hy).val.eval Dyad.one = y :=
  (reachDyadPA_eval_one_and_tail y hy).1

/-- **Transitivity of Thompson's Group `F` on `Dyad_{>0}`**:
    for EVERY positive dyadic rational `y > 0`, there exists `g ∈ F` with `g(1) = y`! -/
theorem thompsonF_transitive_on_dyadPos (y : Dyad) (hy : Dyad.zero < y) :
    ∃ g : ThompsonF, g.val.eval Dyad.one = y :=
  ⟨reachDyad y hy, reachDyad_eval_one y hy⟩

/-! ### Exact Right-Coset Space `Stab_F(1) \ F ≃ Dyad_{>0}` -/

/-- Diagrammatic multiplication on `ThompsonF`: `(a · b)(x) = b(a(x))`. -/
def ThompsonF.diagMul (a b : ThompsonF) : ThompsonF := b.comp a

/-- Right-coset equivalence relation on `ThompsonF`:
    `SameRightCoset g h ↔ (g ·_diag h⁻¹) ∈ Stab_F(1)` (`Stab_F(1) · g = Stab_F(1) · h`). -/
def SameRightCoset (g h : ThompsonF) : Prop :=
  InStab1 (diagComp g.val h.val.inv)

theorem sameRightCoset_iff_eval_one (g h : ThompsonF) :
    SameRightCoset g h ↔ g.val.eval Dyad.one = h.val.eval Dyad.one := by
  unfold SameRightCoset InStab1
  rw [diagComp_eval]
  constructor
  · intro heq
    have h1 := congrArg h.val.eval heq
    rw [h.val.eval_inv_cancel] at h1; exact h1
  · intro heq; rw [heq, h.val.inv_eval_cancel]

theorem sameRightCoset_iff_exists_stab1 (g h : ThompsonF) :
    SameRightCoset g h ↔ ∃ s : ThompsonStab1, g.val = diagComp s.val h.val := by
  constructor
  · intro hrc
    let sVal := diagComp g.val h.val.inv
    have hsInt : sVal.IsIntegerTail :=
      PAHomeo.isIntegerTail_comp (PAHomeo.isIntegerTail_inv h.isIntTail) g.isIntTail
    refine ⟨⟨sVal, hsInt, hrc⟩, ?_⟩
    unfold sVal diagComp
    rw [← PAHomeo.comp_assoc, PAHomeo.comp_inv, PAHomeo.id_comp]
  · rintro ⟨s, hs⟩
    rw [sameRightCoset_iff_eval_one, hs, diagComp_eval, s.fixesOne]

/-- Right-coset quotient space `Stab_F(1) \ F`. -/
abbrev RightCosetSpace := Quot SameRightCoset

/-- Forward map `Stab_F(1) \ F → Dyad_{>0}` sending `Stab_F(1) · g ↦ g(1)`. -/
def cosetToDyadPos : RightCosetSpace → DyadPos :=
  Quot.lift
    (fun g : ThompsonF => ⟨g.val.eval Dyad.one, g.val.eval_pos_of_pos (by decide)⟩)
    (fun g h hrel => Subtype.ext ((sameRightCoset_iff_eval_one g h).mp hrel))

/-- Inverse map `Dyad_{>0} → Stab_F(1) \ F` sending `y ↦ Stab_F(1) · reachDyad(y)`. -/
def dyadPosToCoset (y : DyadPos) : RightCosetSpace :=
  Quot.mk SameRightCoset (reachDyad y.1 y.2)

/-- Right `F`-translation action on right cosets `([g], h) ↦ [g ·_diag h]`. -/
def rightActCoset (c : RightCosetSpace) (h : ThompsonF) : RightCosetSpace :=
  Quot.lift
    (fun g : ThompsonF => Quot.mk SameRightCoset (g.diagMul h))
    (fun g₁ g₂ hrel => Quot.sound (by
      rw [sameRightCoset_iff_eval_one] at hrel ⊢
      change (h.val.comp g₁.val).eval Dyad.one = (h.val.comp g₂.val).eval Dyad.one
      rw [PAHomeo.comp_eval, PAHomeo.comp_eval, hrel]))
    c

theorem cosetToDyadPos_dyadPosToCoset (y : DyadPos) :
    cosetToDyadPos (dyadPosToCoset y) = y :=
  Subtype.ext (reachDyad_eval_one y.1 y.2)

theorem dyadPosToCoset_cosetToDyadPos (c : RightCosetSpace) :
    dyadPosToCoset (cosetToDyadPos c) = c := by
  induction c using Quot.ind with
  | _ g =>
    apply Quot.sound
    rw [sameRightCoset_iff_eval_one]
    exact reachDyad_eval_one (g.val.eval Dyad.one) (g.val.eval_pos_of_pos (by decide))

theorem cosetToDyadPos_equivariant (c : RightCosetSpace) (h : ThompsonF) :
    (cosetToDyadPos (rightActCoset c h)).1 = h.val.eval (cosetToDyadPos c).1 := by
  induction c using Quot.ind with
  | _ g => exact PAHomeo.comp_eval h.val g.val Dyad.one

/-- **HEADLINE THEOREM 4 (`theorem_coset_space_bijection_dyadPos`)**:
    Exact Orbit–Stabilizer Coset Geometry `Stab_F(1) \ F ≃ Dyad_{>0}`:
    1. Right-coset equivalence = base-point orbit equality (`g ∈ Stab_F(1)·h ↔ g(1) = h(1)`);
    2. Explicit mutual-inverse bijection `cosetToDyadPos / dyadPosToCoset : Stab_F(1) \ F ≃ Dyad_{>0}`;
    3. Exact `F`-equivariance under right translation `([g] · h) ↦ h(g(1))`;
    4. Exact geometric interpretation of `ANN`:
       `ANN(p_A, w, p_B) ⟺ Stab_F(1)·(p_A · w) = Stab_F(1)·p_B` in `Stab_F(1) \ F`! -/
theorem theorem_coset_space_bijection_dyadPos :
    (∀ g h : ThompsonF, SameRightCoset g h ↔
      (∃ s : ThompsonStab1, g.val = diagComp s.val h.val) ∧
      g.val.eval Dyad.one = h.val.eval Dyad.one) ∧
    (∀ y : DyadPos, cosetToDyadPos (dyadPosToCoset y) = y) ∧
    (∀ c : RightCosetSpace, dyadPosToCoset (cosetToDyadPos c) = c) ∧
    (∀ c : RightCosetSpace, ∀ h : ThompsonF,
      (cosetToDyadPos (rightActCoset c h)).1 = h.val.eval (cosetToDyadPos c).1) ∧
    (∀ pA w pB : ThompsonF,
      ann ⟨pA.val, w.val, pB.val⟩ ↔
        Quot.mk SameRightCoset (pA.diagMul w) = Quot.mk SameRightCoset pB) := by
  refine ⟨fun g h => ⟨fun hr => ⟨(sameRightCoset_iff_exists_stab1 g h).mp hr,
                                 (sameRightCoset_iff_eval_one g h).mp hr⟩,
                      fun ⟨_, hev⟩ => (sameRightCoset_iff_eval_one g h).mpr hev⟩,
          cosetToDyadPos_dyadPosToCoset,
          dyadPosToCoset_cosetToDyadPos,
          cosetToDyadPos_equivariant, ?_⟩
  intro pA w pB
  constructor
  · intro hann
    apply Quot.sound
    rw [sameRightCoset_iff_eval_one]
    exact hann
  · intro hq
    have hval := congrArg (fun c => (cosetToDyadPos c).1) hq
    exact hval

/-! ### Non-Normality & Trivial Normal Core of `Stab_F(1)` (Reviewer §4) -/

/-- Exact conjugate stabilizer characterization: `g⁻¹ ∘ h ∘ g ∈ Stab(1) ↔ h(g(1)) = g(1)`. -/
theorem conj_inStab1_iff (g h : PAHomeo) :
    InStab1 (g.inv.comp (h.comp g)) ↔ h.eval (g.eval Dyad.one) = g.eval Dyad.one := by
  unfold InStab1
  rw [PAHomeo.comp_eval, PAHomeo.comp_eval]
  constructor
  · intro heq
    have h1 := congrArg g.eval heq
    rw [g.eval_inv_cancel] at h1; exact h1
  · intro heq; rw [heq, g.inv_eval_cancel]

/-- Equivalently, `h ∈ g ∘ Stab(1) ∘ g⁻¹ ↔ h(g(1)) = g(1)`. -/
theorem mem_conj_stab1_iff (g h : PAHomeo) :
    (∃ s : PAHomeo, InStab1 s ∧ h = g.comp (s.comp g.inv)) ↔
      h.eval (g.eval Dyad.one) = g.eval Dyad.one := by
  rw [← conj_inStab1_iff g h]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have heq : g.inv.comp ((g.comp (s.comp g.inv)).comp g) = s := by
      rw [PAHomeo.comp_assoc g (s.comp g.inv) g, PAHomeo.comp_assoc s g.inv g,
          PAHomeo.inv_comp, PAHomeo.comp_id, ← PAHomeo.comp_assoc, PAHomeo.inv_comp,
          PAHomeo.id_comp]
    rw [heq]; exact hs
  · intro hconj
    refine ⟨g.inv.comp (h.comp g), hconj, ?_⟩
    rw [← PAHomeo.comp_assoc g (g.inv.comp (h.comp g)) g.inv,
        ← PAHomeo.comp_assoc g g.inv (h.comp g), PAHomeo.comp_inv, PAHomeo.id_comp,
        PAHomeo.comp_assoc h g g.inv, PAHomeo.comp_inv, PAHomeo.comp_id]

/-- **Trivial Normal Core**: `⋂_{g ∈ F} g Stab_F(1) g⁻¹ = {id}`! -/
theorem stab1_trivial_core (h : PAHomeo)
    (hcore : ∀ g : ThompsonF, InStab1 (g.val.inv.comp (h.comp g.val))) :
    h = PAHomeo.id := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.eval_id]
  rcases Dyad.le_iff_lt_or_eq.mp hx0 with hxpos | rfl
  · let g := reachDyad x hxpos
    have hfix := (conj_inStab1_iff g.val h).mp (hcore g)
    rw [reachDyad_eval_one x hxpos] at hfix
    exact hfix
  · exact h.eval_zero

/-- Concrete non-normality witness 1: `x_1 ∈ Stab_F(1)` but `x_0⁻¹ ∘ x_1 ∘ x_0 ∉ Stab_F(1)`. -/
theorem genX1_inStab1 : InStab1 (genX 1) := by unfold InStab1; decide

theorem genX1_conj_not_inStab1 :
    ¬ InStab1 ((genXInv 0).comp ((genX 1).comp (genX 0))) := by
  unfold InStab1; decide

/-- Concrete non-normality witness 2 (inside `[F, F] ∩ Stab_F^0(1)`!):
    `comm01 ∈ [F, F] ∩ Stab_F^0(1) \ {id}`, yet `x_0⁻¹ ∘ comm01 ∘ x_0 ∈ [F, F] \ Stab_F(1)`! -/
def comm01Conj : PAHomeo := (genXInv 0).comp (comm01.comp (genX 0))

theorem comm01Conj_in_derived : InDerivedSubgroup comm01Conj := by
  have heq : comm01Conj = (genXInv 0).comp (comm01.comp (genXInv 0).inv) := by
    unfold comm01Conj genXInv; rw [PAHomeo.inv_inv]
  rw [heq]
  exact inDerivedSubgroup_conj (genXInv_isIntegerTail 0) comm01_in_derived

theorem comm01Conj_not_inStab1 : ¬ InStab1 comm01Conj := by
  unfold InStab1 comm01Conj; decide

/-- **HEADLINE THEOREM 5 (`theorem_stab1_not_normal_and_trivial_core`)**:
    Exact Non-Normality & Trivial Normal Core of `Stab_F(1)` (formalizing Reviewer §4:
    single-point stabilization `Q_rel ∈ Stab_F(1)` does NOT contradict simplicity of `[F, F]`!):
    1. Trivial normal core: `⋂_{g ∈ F} g Stab_F(1) g⁻¹ = {id}`;
    2. Every normal subgroup `N ◁ F` contained in `Stab_F(1)` is trivial (`N = {id}`);
    3. `Stab_F(1)` is NOT normal in `F` (concrete witness `x_1 ∈ Stab_F(1)`,
       `x_0⁻¹ ∘ x_1 ∘ x_0 ∉ Stab_F(1)`);
    4. NEITHER `Stab_F^0(1)` NOR `Stab_F(1) ∩ [F, F]` is normal in `F`
       (concrete witness `comm01 = [x_0, x_1] ∈ [F, F] ∩ Stab_F^0(1) \ {id}`,
       `x_0⁻¹ ∘ comm01 ∘ x_0 ∈ [F, F] \ Stab_F(1)`)! -/
theorem theorem_stab1_not_normal_and_trivial_core :
    -- (1) Trivial normal core `⋂_{g ∈ F} g Stab_F(1) g⁻¹ = {id}`
    (∀ h : PAHomeo, (∀ g : ThompsonF, ∃ s : PAHomeo, InStab1 s ∧ h = g.val.comp (s.comp g.val.inv)) →
      h = PAHomeo.id) ∧
    -- (2) No non-trivial normal subgroup of `F` is contained in `Stab_F(1)`
    (∀ N : PAHomeo → Prop,
      (∀ g : ThompsonF, ∀ h : PAHomeo, N h → N (g.val.inv.comp (h.comp g.val))) →
      (∀ h : PAHomeo, N h → InStab1 h) →
      ∀ h : PAHomeo, N h → h = PAHomeo.id) ∧
    -- (3) Explicit non-normality of `Stab_F(1)`
    (InStab1 (genX 1) ∧ (genX 1).IsIntegerTail ∧
      ¬ InStab1 ((genXInv 0).comp ((genX 1).comp (genX 0)))) ∧
    -- (4) Explicit non-normality of `Stab_F^0(1)` and `Stab_F(1) ∩ [F, F]`
    (InDerivedSubgroup comm01 ∧ InStab1Zero comm01 ∧ comm01 ≠ PAHomeo.id ∧
      InDerivedSubgroup comm01Conj ∧ ¬ InStab1 comm01Conj) := by
  refine ⟨?_, ?_, ⟨genX1_inStab1, genX_isIntegerTail 1, genX1_conj_not_inStab1⟩,
          ⟨comm01_in_derived, comm01_inStab1Zero, comm01_ne_id, comm01Conj_in_derived,
           comm01Conj_not_inStab1⟩⟩
  · intro h hcore
    apply stab1_trivial_core h
    intro g
    exact (conj_inStab1_iff g.val h).mpr ((mem_conj_stab1_iff g.val h).mp (hcore g))
  · intro N hnorm hsub h hNh
    apply stab1_trivial_core h
    intro g
    exact hsub _ (hnorm g h hNh)

/-! ### Exact Breakpoint Decoupling at `1` (`theorem_breakpoint_decoupling_at_one`) -/

theorem knots_partition_at_bound {lo bound : Dyad} (hlb : lo < bound)
    {ks : List (Dyad × Int)} (hs : ChainLt lo ks) (hnz : AllNonzeroJumps ks) :
    ks = knotsLt bound ks ++
      (if lookupKnot ks bound = 0 then [] else [(bound, lookupKnot ks bound)]) ++
      knotsGt bound ks := by
  induction ks generalizing lo with
  | nil => simp [knotsLt, knotsGt, lookupKnot]
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    rcases Dyad.lt_trichotomy x bound with hlt | heq | hgt
    · have hne : bound ≠ x := (Dyad.ne_of_lt hlt).symm
      have hng : ¬ (bound < x) := fun h => Dyad.lt_asymm hlt h
      unfold knotsLt knotsGt lookupKnot
      rw [if_pos hlt, if_neg hne, if_neg hng]
      simp only [List.cons_append]
      congr 1
      exact ih hlt hs.2 hnz.2
    · subst heq
      have hnl : ¬ (x < x) := Dyad.lt_irrefl x
      have hgt_rest : knotsGt x rest = rest := by
        have haux : ∀ (lo' : Dyad) (zs : List (Dyad × Int)), ChainLt lo' zs → x ≤ lo' →
            knotsGt x zs = zs := by
          intro lo' zs hzs hxl
          induction zs generalizing lo' with
          | nil => rfl
          | cons q r ihr =>
            rcases q with ⟨y, k⟩; unfold knotsGt
            have hxy : x < y := Dyad.lt_of_le_of_lt hxl hzs.1
            rw [if_pos hxy, ihr y hzs.2 (Dyad.le_of_lt hxy)]
        exact haux x rest hs.2 (Dyad.le_refl x)
      unfold knotsLt knotsGt lookupKnot
      rw [if_neg hnl, if_pos rfl, if_neg hnl, hgt_rest, if_neg hnz.1]
      rfl
    · have hnl : ¬ (x < bound) := fun h => Dyad.lt_asymm hgt h
      have hne : bound ≠ x := Dyad.ne_of_lt hgt
      have h0 : lookupKnot rest bound = 0 := lookupKnot_of_le_lo hs.2 (Dyad.le_of_lt hgt)
      have hgt_rest : knotsGt bound rest = rest := by
        have haux : ∀ (lo' : Dyad) (zs : List (Dyad × Int)), ChainLt lo' zs → bound < lo' →
            knotsGt bound zs = zs := by
          intro lo' zs hzs hbl
          induction zs generalizing lo' with
          | nil => rfl
          | cons q r ihr =>
            rcases q with ⟨y, k⟩; unfold knotsGt
            have hby : bound < y := Dyad.lt_trans hbl hzs.1
            rw [if_pos hby, ihr y hzs.2 hby]
        exact haux x rest hs.2 hgt
      unfold knotsLt knotsGt lookupKnot
      rw [if_neg hnl, if_neg hne, h0, if_pos rfl, if_pos hgt, hgt_rest]
      rfl

theorem sumAbsJumps_append (xs ys : List (Dyad × Int)) :
    sumAbsJumps (xs ++ ys) = sumAbsJumps xs + sumAbsJumps ys := by
  induction xs with
  | nil => simp [sumAbsJumps]
  | cons p rest ih => rcases p with ⟨x, j⟩; simp only [List.cons_append, sumAbsJumps, ih]; omega

/-- **HEADLINE THEOREM 6 (`theorem_breakpoint_decoupling_at_one`)**:
    Exact Breakpoint & Log-Slope Cocycle Decoupling at `x = 1` for EVERY `q = q_L ∘ q_R ∈ Stab(1)`
    (`q_L ∈ F_L`, `q_R ∈ F_R`):
    1. Right/left log-derivatives at `1`: `q.rSlope 1 = q_R.rSlope 1` and `q.lSlope 1 = q_L.lSlope 1`;
    2. Breakpoint jump at `1`: `J_q(1) = log₂ q'_{R,+}(1) - log₂ q'_{L,-}(1) = J_{q_L}(1) + J_{q_R}(1)`;
    3. Strict left decoupling: `∀ x < 1, J_q(x) = J_{q_L}(x) ∧ J_{q_R}(x) = 0`;
    4. Strict right decoupling: `∀ x > 1, J_q(x) = J_{q_R}(x) ∧ J_{q_L}(x) = 0`;
    5. Global linear cocycle additivity: `∀ x, J_q(x) = J_{q_L}(x) + J_{q_R}(x)`;
    6. Exact breakpoint-count identity at `1`:
       `B(q) + [q_L.lSlope 1 ≠ 0 ∧ q_R.rSlope 1 ≠ 0] + [q_L.lSlope 1 ≠ 0 ∧ q_R.rSlope 1 = q_L.lSlope 1] = B(q_L) + B(q_R)`;
    7. Exact total log-slope variation identity at `1`:
       `V(q) + |q_L.lSlope 1| + |q_R.rSlope 1| = V(q_L) + V(q_R) + |q_R.rSlope 1 - q_L.lSlope 1|`! -/
theorem theorem_breakpoint_decoupling_at_one
    (q qL qR : PAHomeo) (hL : InFL qL) (hR : InFR qR) (heq : qL.comp qR = q) :
    q.rSlope Dyad.one = qR.rSlope Dyad.one ∧
    q.lSlope Dyad.one = qL.lSlope Dyad.one ∧
    J q Dyad.one = qR.rSlope Dyad.one - qL.lSlope Dyad.one ∧
    J q Dyad.one = J qL Dyad.one + J qR Dyad.one ∧
    (∀ x : Dyad, x < Dyad.one → J q x = J qL x ∧ J qR x = 0) ∧
    (∀ x : Dyad, Dyad.one < x → J q x = J qR x ∧ J qL x = 0) ∧
    (∀ x : Dyad, J q x = J qL x + J qR x) ∧
    B q + (if qL.lSlope Dyad.one ≠ 0 ∧ qR.rSlope Dyad.one ≠ 0 then 1 else 0) +
      (if qL.lSlope Dyad.one ≠ 0 ∧ qR.rSlope Dyad.one = qL.lSlope Dyad.one then 1 else 0) =
      B qL + B qR ∧
    V q + ((qL.lSlope Dyad.one).natAbs + (qR.rSlope Dyad.one).natAbs) =
      V qL + V qR + (qR.rSlope Dyad.one - qL.lSlope Dyad.one).natAbs := by
  have hun := stab1_decomp_unique hL hR heq
  have hr1 : q.rSlope Dyad.one = qR.rSlope Dyad.one := by
    rw [← heq, PAHomeo.rSlope_comp, inFR_inStab1 hR, inFL_rSlope_ge_one hL (Dyad.le_refl Dyad.one),
        Int.add_zero]
  have hJ_add : ∀ x : Dyad, J q x = J qL x + J qR x := by
    intro x
    rw [← heq, J_comp]
    by_cases hx1 : x ≤ Dyad.one
    · by_cases hx0 : Dyad.zero ≤ x
      · rw [hR x hx0 hx1]; omega
      · have hle0 : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx0)
        have hrx0 : qR.eval x ≤ Dyad.zero := by rw [← qR.eval_zero]; exact qR.eval_mono hle0
        rw [J_of_nonpos qL hle0, J_of_nonpos qL hrx0]; omega
    · have h1x : Dyad.one < x := Dyad.not_le.mp hx1
      have h1rx : Dyad.one < qR.eval x := by rw [← inFR_inStab1 hR]; exact qR.eval_strictMono h1x
      rw [inFL_J_gt_one hL h1rx, inFL_J_gt_one hL h1x]; omega
  have hJL1 : J qL Dyad.one = - qL.lSlope Dyad.one := by
    unfold J; rw [inFL_rSlope_ge_one hL (Dyad.le_refl Dyad.one)]; omega
  have hJR1 : J qR Dyad.one = qR.rSlope Dyad.one := by
    unfold J; rw [inFR_lSlope_le_one hR (by decide) (Dyad.le_refl Dyad.one)]; omega
  have hJ1_sum : J q Dyad.one = J qL Dyad.one + J qR Dyad.one := hJ_add Dyad.one
  have hJ1_diff : J q Dyad.one = qR.rSlope Dyad.one - qL.lSlope Dyad.one := by
    rw [hJ1_sum, hJL1, hJR1]; omega
  have hl1 : q.lSlope Dyad.one = qL.lSlope Dyad.one := by
    have hJq : J q Dyad.one = q.rSlope Dyad.one - q.lSlope Dyad.one := rfl
    omega
  have hlt1 : ∀ x : Dyad, x < Dyad.one → J q x = J qL x ∧ J qR x = 0 := by
    intro x hx
    have h0 := inFR_J_lt_one hR hx
    have ha := hJ_add x
    rw [h0, Int.add_zero] at ha
    exact ⟨ha, h0⟩
  have hgt1 : ∀ x : Dyad, Dyad.one < x → J q x = J qR x ∧ J qL x = 0 := by
    intro x hx
    have h0 := inFL_J_gt_one hL hx
    have ha := hJ_add x
    rw [h0, Int.zero_add] at ha
    exact ⟨ha, h0⟩
  -- Exact `B` and `V` decoupling via knot partition at `1`!
  have hpart := knots_partition_at_bound (by decide : Dyad.zero < Dyad.one) q.sorted q.nonzero
  have hlk1 : lookupKnot q.knots Dyad.one = J q Dyad.one := (J_eq_lookup q Dyad.one).symm
  rw [hlk1] at hpart
  have hBL : B qL = (knotsLt Dyad.one q.knots).length + (if qL.lSlope Dyad.one = 0 then 0 else 1) := by
    rw [← hl1, hun.1]; unfold B projL; dsimp only
    by_cases h0 : -q.lSlope Dyad.one = 0
    · rw [dif_pos h0]; dsimp only
      have hq0 : q.lSlope Dyad.one = 0 := by omega
      rw [if_pos hq0]; simp
    · rw [dif_neg h0]; dsimp only
      have hqne : q.lSlope Dyad.one ≠ 0 := by omega
      rw [if_neg hqne]; simp
  have hBR : B qR = (if qR.rSlope Dyad.one = 0 then 0 else 1) + (knotsGt Dyad.one q.knots).length := by
    rw [← hr1, hun.2]; unfold B projR; dsimp only
    by_cases h0 : q.rSlope Dyad.one = 0
    · rw [dif_pos h0]; dsimp only; rw [if_pos h0]; simp
    · rw [dif_neg h0]; dsimp only; rw [if_neg h0]; simp; omega
  have hBQ : B q = (knotsLt Dyad.one q.knots).length +
      (if J q Dyad.one = 0 then 0 else 1) + (knotsGt Dyad.one q.knots).length := by
    unfold B; conv => lhs; rw [hpart]
    by_cases h0 : J q Dyad.one = 0
    · simp [h0]
    · simp [h0]; omega
  have hVL : V qL = sumAbsJumps (knotsLt Dyad.one q.knots) + (qL.lSlope Dyad.one).natAbs := by
    rw [← hl1, hun.1]; unfold V projL; dsimp only
    by_cases h0 : -q.lSlope Dyad.one = 0
    · rw [dif_pos h0]; dsimp only
      have hq0 : q.lSlope Dyad.one = 0 := by omega
      rw [hq0]; simp
    · rw [dif_neg h0]; dsimp only; rw [sumAbsJumps_append]; simp [sumAbsJumps]
  have hVR : V qR = (qR.rSlope Dyad.one).natAbs + sumAbsJumps (knotsGt Dyad.one q.knots) := by
    rw [← hr1, hun.2]; unfold V projR; dsimp only
    by_cases h0 : q.rSlope Dyad.one = 0
    · rw [dif_pos h0]; dsimp only; rw [h0]; simp
    · rw [dif_neg h0]; dsimp only; simp [sumAbsJumps]
  have hVQ : V q = sumAbsJumps (knotsLt Dyad.one q.knots) + (J q Dyad.one).natAbs +
      sumAbsJumps (knotsGt Dyad.one q.knots) := by
    unfold V; conv => lhs; rw [hpart]
    rw [sumAbsJumps_append, sumAbsJumps_append]
    by_cases h0 : J q Dyad.one = 0
    · rw [if_pos h0, h0]; simp [sumAbsJumps]
    · rw [if_neg h0]; simp [sumAbsJumps]
  refine ⟨hr1, hl1, hJ1_diff, hJ1_sum, hlt1, hgt1, hJ_add, ?_, ?_⟩
  · rw [hBQ, hBL, hBR, hJ1_diff]
    have hsub0 : (qR.rSlope Dyad.one - qL.lSlope Dyad.one = 0) ↔ (qR.rSlope Dyad.one = qL.lSlope Dyad.one) := by
      omega
    by_cases c1 : qL.lSlope Dyad.one = 0 <;>
    by_cases c2 : qR.rSlope Dyad.one = 0 <;>
    by_cases c3 : qR.rSlope Dyad.one = qL.lSlope Dyad.one <;>
    simp [c1, c2, c3, hsub0] <;> omega
  · rw [hVQ, hVL, hVR, hJ1_diff]; omega

/-! ============================================================================
    PART 6 — Unified Master Theorem
             (`stabilizer_product_and_ann_coset_geometry_master`)
    ============================================================================ -/

/-- **TRACK 36O UNIFIED MASTER THEOREM (`stabilizer_product_and_ann_coset_geometry_master`)**:
    Machine-checked unification of all 6 pillars of the exact group-theoretic & coset-geometric
    structure of Thompson's base-point stabilizer `Stab_F(1) ≅ F × F` and homology-zero `ANN`
    subgroups in standalone `Init`-only Lean `4.24.0`:
    1. Exact Direct-Product Decomposition `Stab_F(1) ≅ F_{(0,1]} × F_{[1,∞)} ≅ F × F`
       (`theorem_stab1_exact_direct_product`);
    2. Exact Diagonal Abelianization & Right-Factoring of `sh_∞` + `Stab_F^0(1) ≅ F × ker_F(sh_∞)`
       (`theorem_sh_inf_factors_through_right_component`);
    3. Exact Closed-UTLC `ANN` & `AltS1` Variation/Obstruction Law (`|a_0(Q_rel)| ≤ V(q_L)`,
       `a_0 ≠ 0 → q_L ≠ id ∧ Q_rel ∉ F_R`, `theorem_utlc_ann_exact_characterization`);
    4. Exact `F`-Equivariant Coset Bijection `Stab_F(1) \ F ≃ Dyad_{>0}` & `ANN` Coset Criterion
       (`theorem_coset_space_bijection_dyadPos`);
    5. Exact Non-Normality & Trivial Normal Core `⋂_{g ∈ F} g Stab_F(1) g⁻¹ = {id}` (Reviewer §4,
       `theorem_stab1_not_normal_and_trivial_core`);
    6. Exact Breakpoint Decoupling at `1` (`J_q(1) = log₂ q'_{R,+}(1) - log₂ q'_{L,-}(1)`,
       global additivity `J_q = J_{q_L} + J_{q_R}`, exact `B` and `V` formulas,
       `theorem_breakpoint_decoupling_at_one`), plus concrete witness `altS1Witness = Φ_L(x_0) ∘ [x_0, x_1]`. -/
theorem stabilizer_product_and_ann_coset_geometry_master :
    -- (1) Direct Product `Stab_F(1) ≅ F_L × F_R ≅ F × F`
    ((∀ g h : PAHomeo, InFL g → InFR h → g.comp h = h.comp g) ∧
     (∀ g : PAHomeo, InFL g → InFR g → g = PAHomeo.id) ∧
     (∀ q : ThompsonStab1, prodToStab1 (stab1ToProd q) = q) ∧
     (∀ gh : ThompsonF × ThompsonF, stab1ToProd (prodToStab1 gh) = gh) ∧
     (∀ p q : ThompsonStab1, stab1ToProd (p.comp q) =
       ((stab1ToProd p).1.comp (stab1ToProd q).1, (stab1ToProd p).2.comp (stab1ToProd q).2))) ∧
    -- (2) Homology-Zero Factoring `sh_∞(q) = sh_∞(q_R)`, `a_0(q) = a_0(q_L)`, `Stab_F^0(1) ≅ F × ker_F(sh_∞)`
    ((∀ q qL qR : PAHomeo, InFL qL → InFR qR → qL.comp qR = q →
        qL.tailShift = Dyad.zero ∧ q.tailShift = qR.tailShift ∧
        qR.a0 = 0 ∧ q.a0 = qL.a0) ∧
     (∀ q : ThompsonStab1Zero, prodToStab1Zero (stab1ZeroToProd q) = q) ∧
     (∀ gh : ThompsonF × KerShInfF, stab1ZeroToProd (prodToStab1Zero gh) = gh)) ∧
    -- (3) Closed-UTLC `ANN` & `AltS1` Localization Law
    (∀ s : CollisionSpan, ann s → InKerShInf (relQuot s) →
      let Q := relQuot s
      InFL (projL Q) ∧ InFR (projR Q) ∧ InKerShInf (projR Q) ∧
      (projL Q).comp (projR Q) = Q ∧ Q.a0 = (projL Q).a0 ∧ (projR Q).a0 = 0 ∧
      Q.a0.natAbs ≤ V (projL Q) ∧
      (Q.a0 ≠ 0 → projL Q ≠ PAHomeo.id ∧ ¬ InFR Q ∧ ∀ g : PAHomeo, Q ≠ phiR g)) ∧
    -- (4) Exact Coset Bijection `Stab_F(1) \ F ≃ Dyad_{>0}` & `ANN` Coset Equality
    ((∀ y : DyadPos, cosetToDyadPos (dyadPosToCoset y) = y) ∧
     (∀ c : RightCosetSpace, dyadPosToCoset (cosetToDyadPos c) = c) ∧
     (∀ pA w pB : ThompsonF,
       ann ⟨pA.val, w.val, pB.val⟩ ↔
         Quot.mk SameRightCoset (pA.diagMul w) = Quot.mk SameRightCoset pB)) ∧
    -- (5) Non-Normality & Trivial Normal Core (Reviewer §4)
    ((∀ h : PAHomeo,
        (∀ g : ThompsonF, ∃ s : PAHomeo, InStab1 s ∧ h = g.val.comp (s.comp g.val.inv)) →
        h = PAHomeo.id) ∧
     (InDerivedSubgroup comm01 ∧ InStab1Zero comm01 ∧ comm01 ≠ PAHomeo.id ∧
      InDerivedSubgroup comm01Conj ∧ ¬ InStab1 comm01Conj)) ∧
    -- (6) Breakpoint Decoupling at `1` & Concrete `Stab_F^0(1)` Witness
    ((∀ q qL qR : PAHomeo, InFL qL → InFR qR → qL.comp qR = q →
        J q Dyad.one = qR.rSlope Dyad.one - qL.lSlope Dyad.one ∧
        (∀ x : Dyad, x < Dyad.one → J q x = J qL x) ∧
        (∀ x : Dyad, Dyad.one < x → J q x = J qR x) ∧
        (∀ x : Dyad, J q x = J qL x + J qR x)) ∧
     (InStab1Zero altS1Witness ∧ projL altS1Witness = genFL0 ∧
      projR altS1Witness = comm01 ∧ J altS1Witness Dyad.one = 0)) := by
  refine ⟨⟨fun _ _ hg hh => fl_fr_comm hg hh,
           fun _ hgL hgR => fl_inter_fr_eq_id hgL hgR,
           prodToStab1_stab1ToProd, stab1ToProd_prodToStab1, stab1ToProd_comp⟩,
          ⟨fun q qL qR hL hR heq => by
             have h := theorem_sh_inf_factors_through_right_component.1 q qL qR hL hR heq
             exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
           prodToStab1Zero_stab1ZeroToProd, stab1ZeroToProd_prodToStab1Zero⟩,
          fun s hann hsh => by
            have h := theorem_utlc_ann_exact_characterization s hann hsh
            exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
                   h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
                   h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
          ⟨cosetToDyadPos_dyadPosToCoset, dyadPosToCoset_cosetToDyadPos,
           theorem_coset_space_bijection_dyadPos.2.2.2.2⟩,
          ⟨theorem_stab1_not_normal_and_trivial_core.1,
           theorem_stab1_not_normal_and_trivial_core.2.2.2⟩,
          ⟨fun q qL qR hL hR heq => by
             have h := theorem_breakpoint_decoupling_at_one q qL qR hL hR heq
             exact ⟨h.2.2.1, fun x hx => (h.2.2.2.2.1 x hx).1,
                    fun x hx => (h.2.2.2.2.2.1 x hx).1, h.2.2.2.2.2.2.1⟩,
           ⟨altS1Witness_properties.1, altS1Witness_properties.2.1,
            altS1Witness_properties.2.2.1, altS1Witness_properties.2.2.2.2.2.2.2⟩⟩⟩

end S8S10.StabilizerProductAndAnnCosetGeometry
