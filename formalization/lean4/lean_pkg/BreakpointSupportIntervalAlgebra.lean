/-!
# Sprint 37 — Track 37E (`Candidate 101` / `s8s10-cdd101`):
# Pure Thompson-$F$ Geometry for Summit Jewels 1 & 2:
# Exact Breakpoint-Support Interval Algebra, Disjoint-Support Commutativity,
# Local-`id` Stripping (`Q_active_core`), and S8S10 `StCAS_piece` Closure

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external
dependencies, zero custom postulates, standard Lean 4 core foundations only).

## Mathematical Architecture
- **Part 1 — Exact Reduced Dyadic Rationals `Dyad` (`ℤ[1/2]`), `PAHomeo` (`F_{ℝ₊}`),
  Log-Slope 1-Cocycle `J_g`, & Unconditional `R_cm = 0` (`P(g ∘ h) + 1 ≤ P(g) + P(h)`):**
  Canonical dyadics with `min`/`max`, `PAHomeo` with `eval`, `inv`, `comp`, `diagComp`,
  `pow`, `conj`, `lift`, `genX`, `genXInv`, `comm01`, exact 1-cocycle `J`, and
  unconditional breakpoint/piece deficit conservation (`B_comp_exact`, `P_comp_subadd`).
- **Part 2 — Exact Dyadic Support-Interval Algebra (`lo_dy`, `hi_dy`, `SuppBox`):**
  - Exact canonical support endpoints `loDy g`, `hiDy g` and minimal `exactSuppBox g`
    for every `g ∈ F_{ℝ₊}`, with exact soundness AND minimality (`exactSuppBox_minimal`).
  - `O(1)` sound composition laws for `SuppBox` under `Id`, `Cat` (both functional
    `comp` and diagrammatic `diagComp`), `Inv`, `Lift`, `Pow`, and `Conj` (including
    the exact geometric image law `[g(lo_h), g(hi_h)]` for `h ∈ ker(sh_∞)`!).
  - Exact `loDy` / `hiDy` preservation laws (`loDy_inv`, `hiDy_inv`, `loDy_lift`, `hiDy_lift`,
    `loDy_pow`, `hiDy_pow`, `conj_exact_support`).
- **Part 3 — Disjoint-Support Commutativity, General Cut-Point Seam Decoupling,
  Local-`id` Stripping Theorem, & `Q_active_core` Collapse:**
  - **`theorem_disjoint_support_comm`**: if `b₁.Sound g₁`, `b₂.Sound g₂`, `b₁.sh = 0`,
    and `b₁.hi ≤ b₂.lo`, then `g₁ ∘ g₂ = g₂ ∘ g₁` (generalizing `Stab_F(1) = F_L × F_R`
    to arbitrary dyadic cut points `s`!).
  - **`theorem_disjoint_support_cocycle_seam`**: exact cocycle additivity
    `J (g₁ ∘ g₂) x = J g₁ x + J g₂ x`, exact seam formula at `s := b₁.hi`, and exact
    zero-collision/zero-cancellation breakpoint additivity `B(g₁ ∘ g₂) = B(g₁) + B(g₂)`
    when `b₁.hi < b₂.lo`.
  - **`theorem_local_id_stripping`**: if `p ∉ [lo_dy(u₁), hi_dy(u₁))` with `sh_∞(u₁) = 0`
    (or `p < lo_dy(u₁)` for arbitrary `sh_∞(u₁)`), then `(u₁ · u₂)(p) = u₂(p)` AND the
    exact right 1-jet `(eval p, rSlope p)` is preserved in `O(1)` without evaluating `u₁`!
  - **`RopeExpr` Online `SuppBox` & Recursive Active-Core Stripper `stripCore`**:
    proves `theorem_stripCore_sound`, `theorem_active_core_wrapper_cascade_collapse`
    (collapsing arbitrary `t`-deep inert-wrapper cascades `U_t · ... · U_1 · H` to `H`),
    and a kernel-certified sub-slot witness (`subSlotWitness`) invisible to coarse
    integer `BBox = [0, 4)` yet stripped in `O(1)` by exact dyadic `[lo_dy, hi_dy)`.
- **Part 4 — S8S10 Breakpoint-Birth/Death Upper Bound, Active-Domain Immunity,
  & Unconditional `StCAS_piece` / `Q_active_core` Connection:**
  - Exact active-interval breakpoint/piece counts `B_I`, `P_I`, unconditional
    active-domain subadditivity `P_I(g ∘ h) + 1 ≤ P_I(h) + P_{h(I)}(g)`, and
    zero active-breakpoint birth under inert wrappers (`theorem_inert_wrapper_zero_active_birth`).
  - Exact S8S10 per-transition breakpoint-birth/death upper bounds across `Atom`, `Inv`,
    `Lift`, `Cat`, `Pow`, `Conj`, and shared `S8S10DAG` unconditional `StCAS_piece`
    polynomial/quasi-polynomial piece bound (`theorem_stcas_piece_unconditional_bound`).
- **Part 5 — Grand Master Synthesis (`track37e_breakpoint_support_interval_algebra_master`).**
-/

namespace S8S10.BreakpointSupportIntervalAlgebra

/-! ============================================================================
    PART 1 — Exact Reduced Dyadic Rationals `Dyad` (`ℤ[1/2]`) & `PAHomeo` (`F_{ℝ₊}`)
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
  | succ n ih => rw [pow2_succ]; omega

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  simp [pow2, Nat.pow_add]

theorem int_mul_cancel_pos_right {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hab | hc0 <;> omega

theorem int_lt_of_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem int_le_of_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right (by omega) hc
    omega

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
    if he : a.exp = b.exp then isTrue (Dyad.ext hn he)
    else isFalse (fun h => he (by cases h; rfl))
  else isFalse (fun h => hn (by cases h; rfl))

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
        rw [Int.mul_assoc, Int.mul_comm (pow2 (d' + 1)), ← pow2_add, ← hd]; exact h
      have h2 : a.num * pow2 (d' + 1) = b.num :=
        int_mul_cancel_pos_right (pow2_pos a.exp) h1
      have hb_even : b.num % 2 = 0 := by rw [← h2, pow2_succ, ← Int.mul_assoc]; omega
      rcases b.reduced with hb0 | hbodd
      · omega
      · exact False.elim (hbodd hb_even)
  · obtain ⟨d, hd⟩ : ∃ d, a.exp = b.exp + d := ⟨a.exp - b.exp, by omega⟩
    cases d with
    | zero => omega
    | succ d' =>
      have h1 : a.num * pow2 b.exp = (b.num * pow2 (d' + 1)) * pow2 b.exp := by
        rw [Int.mul_assoc, Int.mul_comm (pow2 (d' + 1)), ← pow2_add, ← hd]; exact h
      have h2 : a.num = b.num * pow2 (d' + 1) :=
        int_mul_cancel_pos_right (pow2_pos b.exp) h1
      have ha_even : a.num % 2 = 0 := by rw [h2, pow2_succ, ← Int.mul_assoc]; omega
      rcases a.reduced with ha0 | haodd
      · omega
      · exact False.elim (haodd ha_even)

/-- Normalize `(p, k)` representing `p / 2^k` into canonical `Dyad`. -/
def Dyad.mkNorm (p : Int) : Nat → Dyad
  | 0 => ⟨p, 0, Or.inl rfl⟩
  | k + 1 =>
    if h : p % 2 = 0 then Dyad.mkNorm (p / 2) k
    else ⟨p, k + 1, Or.inr h⟩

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

def Dyad.lt (a b : Dyad) : Prop := a.num * pow2 b.exp < b.num * pow2 a.exp
def Dyad.le (a b : Dyad) : Prop := a.num * pow2 b.exp ≤ b.num * pow2 a.exp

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

def Dyad.min (a b : Dyad) : Dyad := if a ≤ b then a else b
def Dyad.max (a b : Dyad) : Dyad := if a ≤ b then b else a

theorem Dyad.min_le_left (a b : Dyad) : Dyad.min a b ≤ a := by
  unfold Dyad.min; by_cases h : a ≤ b
  · rw [if_pos h]; exact Dyad.le_refl a
  · rw [if_neg h]; exact Dyad.le_of_lt (Dyad.not_le.mp h)

theorem Dyad.min_le_right (a b : Dyad) : Dyad.min a b ≤ b := by
  unfold Dyad.min; by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Dyad.le_refl b

theorem Dyad.le_min {c a b : Dyad} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Dyad.min a b := by
  unfold Dyad.min; by_cases h : a ≤ b <;> simp [h, ha, hb]

theorem Dyad.le_max_left (a b : Dyad) : a ≤ Dyad.max a b := by
  unfold Dyad.max; by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Dyad.le_refl a

theorem Dyad.le_max_right (a b : Dyad) : b ≤ Dyad.max a b := by
  unfold Dyad.max; by_cases h : a ≤ b
  · rw [if_pos h]; exact Dyad.le_refl b
  · rw [if_neg h]; exact Dyad.le_of_lt (Dyad.not_le.mp h)

theorem Dyad.max_le {a b c : Dyad} (ha : a ≤ c) (hb : b ≤ c) : Dyad.max a b ≤ c := by
  unfold Dyad.max; by_cases h : a ≤ b <;> simp [h, ha, hb]

theorem Dyad.max_eq_right_of_le {a b : Dyad} (h : a ≤ b) : Dyad.max a b = b := by
  unfold Dyad.max; rw [if_pos h]

theorem Dyad.min_eq_left_of_le {a b : Dyad} (h : a ≤ b) : Dyad.min a b = a := by
  unfold Dyad.min; rw [if_pos h]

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

theorem Dyad.add_sub_cancel_left (a b : Dyad) : (a + b) - a = b := by
  rw [Dyad.sub_eq_add_neg, Dyad.add_comm a b, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]

theorem Dyad.sub_add_sub (a b c : Dyad) : (b - a) + (c - b) = c - a := by
  rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg]
  rw [Dyad.add_comm b (-a), Dyad.add_assoc, ← Dyad.add_assoc b, Dyad.add_comm b c,
      Dyad.add_assoc c b (-b), Dyad.add_neg_self, Dyad.add_zero, Dyad.add_comm]

theorem Dyad.neg_neg (a : Dyad) : -(-a) = a := by
  apply Dyad.ext; simp [Dyad.neg_num]; rfl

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
          = ((c + b).num * pow2 (c.exp + b.exp)) * pow2 (c + a).exp * pow2 (c.exp + a.exp) := by ac_rfl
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
  exact Int.mul_lt_mul_of_pos_right
    (Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right hlt2 (pow2_pos c.exp))
      (pow2_pos (c + a).exp)) (pow2_pos (c + b).exp)

theorem Dyad.add_le_add_left {a b : Dyad} (c : Dyad) (h : a ≤ b) : c + a ≤ c + b := by
  rcases Dyad.le_iff_lt_or_eq.mp h with hlt | heq
  · exact Dyad.le_of_lt (Dyad.add_lt_add_left c hlt)
  · subst heq; exact Dyad.le_refl _

theorem Dyad.add_lt_add_right {a b : Dyad} (c : Dyad) (h : a < b) : a + c < b + c := by
  rw [Dyad.add_comm a c, Dyad.add_comm b c]; exact Dyad.add_lt_add_left c h

theorem Dyad.add_le_add_right {a b : Dyad} (c : Dyad) (h : a ≤ b) : a + c ≤ b + c := by
  rw [Dyad.add_comm a c, Dyad.add_comm b c]; exact Dyad.add_le_add_left c h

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

/-- Exact dyadic scaling `2^s · x` for any `s : Int` and `x : Dyad`. -/
def Dyad.mulPow2 (s : Int) (x : Dyad) : Dyad :=
  if s ≥ 0 then Dyad.mkNorm (x.num * pow2 s.toNat) x.exp
  else Dyad.mkNorm x.num (x.exp + (-s).toNat)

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
  · have h := Dyad.mulPow2_neg_spec (by omega : s < 0) x
    have hnp : n = p + (-s).toNat := by omega
    calc
      (Dyad.mulPow2 s x).num * pow2 (x.exp + n)
          = ((Dyad.mulPow2 s x).num * pow2 (x.exp + (-s).toNat)) * pow2 p := by
            rw [hnp, pow2_add x.exp (p + (-s).toNat), pow2_add p (-s).toNat, pow2_add x.exp (-s).toNat]
            ac_rfl
      _ = x.num * pow2 p * pow2 (Dyad.mulPow2 s x).exp := by rw [h]; ac_rfl

theorem Dyad.mulPow2_zero_exp (x : Dyad) : Dyad.mulPow2 0 x = x := by
  apply Dyad.ext_val
  simpa using Dyad.mulPow2_nonneg_spec (by omega : (0 : Int) ≤ 0) x

theorem Dyad.mulPow2_zero_val (s : Int) : Dyad.mulPow2 s Dyad.zero = Dyad.zero := by
  apply Dyad.ext_val
  by_cases hs : 0 ≤ s
  · simpa [Dyad.zero, Dyad.ofInt] using Dyad.mulPow2_nonneg_spec hs Dyad.zero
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
            rw [pow2_add x.exp (ns + nt), pow2_add ns nt, pow2_add y.exp ns, pow2_add x.exp nt]
            ac_rfl
      _ = (y.num * pow2 ps * pow2 z1.exp) * pow2 (x.exp + nt) := by rw [hz1]
      _ = (y.num * pow2 (x.exp + nt)) * pow2 ps * pow2 z1.exp := by
            rw [Int.mul_right_comm (y.num * pow2 ps), Int.mul_right_comm y.num]
      _ = (x.num * pow2 pt * pow2 y.exp) * pow2 ps * pow2 z1.exp := by rw [hy]
      _ = x.num * pow2 (ps + pt) * pow2 z1.exp * pow2 y.exp := by
            rw [pow2_add ps pt]; ac_rfl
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
            ac_rfl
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
            rw [Int.mul_right_comm, Int.add_mul, Int.mul_right_comm sx.num, Int.mul_right_comm sy.num]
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
                x.num * pow2 y.exp * pow2 p * (pow2 sx.exp * pow2 sy.exp) := by ac_rfl
            have t2 : y.num * pow2 p * pow2 sy.exp * pow2 x.exp * pow2 sx.exp =
                y.num * pow2 x.exp * pow2 p * (pow2 sx.exp * pow2 sy.exp) := by ac_rfl
            rw [t1, t2]
      _ = (x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 (sx + sy).exp *
            pow2 (sx.exp + sy.exp) := by
            rw [← Int.add_mul, ← Int.add_mul, Int.mul_right_comm _ (pow2 (sx.exp + sy.exp))]
  calc
    sxy.num * pow2 (sx + sy).exp * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp * pow2 (sx.exp + sy.exp)
        = (sxy.num * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp) * pow2 (sx + sy).exp *
            pow2 (sx.exp + sy.exp) := by ac_rfl
    _ = ((x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 sxy.exp * pow2 (x + y).exp) *
          pow2 (sx + sy).exp * pow2 (sx.exp + sy.exp) := by rw [hL]
    _ = ((x.num * pow2 y.exp + y.num * pow2 x.exp) * pow2 p * pow2 (sx + sy).exp *
          pow2 (sx.exp + sy.exp)) * pow2 sxy.exp * pow2 (x + y).exp := by ac_rfl
    _ = ((sx + sy).num * pow2 (x.exp + y.exp + n) * pow2 (sx.exp + sy.exp)) *
          pow2 sxy.exp * pow2 (x + y).exp := by rw [← hR]
    _ = (sx + sy).num * pow2 sxy.exp * pow2 (x.exp + y.exp + n) * pow2 (x + y).exp *
          pow2 (sx.exp + sy.exp) := by ac_rfl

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

theorem Dyad.mulPow2_strictMono (s : Int) {a b : Dyad} (h : a < b) :
    Dyad.mulPow2 s a < Dyad.mulPow2 s b := by
  rw [← Dyad.sub_pos_iff] at h ⊢; rw [← Dyad.mulPow2_sub]
  exact Dyad.mulPow2_pos_of_pos s h

theorem Dyad.mulPow2_mono (s : Int) {a b : Dyad} (h : a ≤ b) :
    Dyad.mulPow2 s a ≤ Dyad.mulPow2 s b := by
  rcases Dyad.le_iff_lt_or_eq.mp h with hlt | heq
  · exact Dyad.le_of_lt (Dyad.mulPow2_strictMono s hlt)
  · subst heq; exact Dyad.le_refl _

theorem Dyad.mulPow2_exp_strictMono {x : Dyad} (hx : Dyad.zero < x) {s t : Int} (hst : s < t) :
    Dyad.mulPow2 s x < Dyad.mulPow2 t x := by
  rw [Dyad.zero_lt_iff] at hx
  obtain ⟨d, hd⟩ : ∃ d : Nat, t = s + ((d + 1 : Nat) : Int) := ⟨(t - s - 1).toNat, by omega⟩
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

theorem Dyad.ofNat_add_ofNat (a b : Nat) :
    Dyad.ofNat a + Dyad.ofNat b = Dyad.ofNat (a + b) := by
  apply Dyad.ext_val
  have h := Dyad.add_spec (Dyad.ofNat a) (Dyad.ofNat b)
  simp [Dyad.ofNat, Dyad.ofInt] at h ⊢; omega

theorem Dyad.ofNat_le_iff (a b : Nat) : Dyad.ofNat a ≤ Dyad.ofNat b ↔ a ≤ b := by
  change ((a : Int) * pow2 0 ≤ (b : Int) * pow2 0) ↔ a ≤ b; simp

theorem Dyad.ofNat_lt_iff (a b : Nat) : Dyad.ofNat a < Dyad.ofNat b ↔ a < b := by
  change ((a : Int) * pow2 0 < (b : Int) * pow2 0) ↔ a < b; simp

/-- Exact natural-number multiple `k · d` on `Dyad` (works for positive, zero, or negative `d`). -/
def Dyad.mulNat : Nat → Dyad → Dyad
  | 0, _ => Dyad.zero
  | k + 1, d => Dyad.mulNat k d + d

theorem Dyad.mulNat_zero (d : Dyad) : Dyad.mulNat 0 d = Dyad.zero := rfl

theorem Dyad.mulNat_succ (k : Nat) (d : Dyad) : Dyad.mulNat (k + 1) d = Dyad.mulNat k d + d := rfl

theorem Dyad.mulNat_zero_val (k : Nat) : Dyad.mulNat k Dyad.zero = Dyad.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Dyad.mulNat_succ, ih, Dyad.add_zero]

theorem Dyad.mulNat_nonneg {d : Dyad} (hd : Dyad.zero ≤ d) (k : Nat) :
    Dyad.zero ≤ Dyad.mulNat k d := by
  induction k with
  | zero => exact Dyad.le_refl Dyad.zero
  | succ k ih =>
    rw [Dyad.mulNat_succ]
    have h1 := Dyad.add_le_add_right d ih
    rw [Dyad.zero_add] at h1
    exact Dyad.le_trans hd h1

theorem Dyad.mulNat_nonpos {d : Dyad} (hd : d ≤ Dyad.zero) (k : Nat) :
    Dyad.mulNat k d ≤ Dyad.zero := by
  induction k with
  | zero => exact Dyad.le_refl Dyad.zero
  | succ k ih =>
    rw [Dyad.mulNat_succ]
    have h1 := Dyad.add_le_add_right d ih
    rw [Dyad.zero_add] at h1
    exact Dyad.le_trans h1 hd

/-! ### Canonical Knot Lists & Exact Merge Algebra -/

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
  | cons _ _ => exact ⟨Dyad.lt_trans hab h.1, h.2⟩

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
      simp [lookupKnot, hne]; exact ih h.2 htl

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
        rw [hq0] at h0; simp [lookupKnot] at h0; exact False.elim (hxnz.1 h0)
      · have h0 := heq p.1; simp [lookupKnot, hpk] at h0
        have hpq : p = q := Prod.ext hpk h0
        subst hpq; congr 1
        apply ih hxs.2 hxnz.2 hys.2 hynz.2
        intro z
        by_cases hz : z = p.1
        · subst hz
          rw [lookupKnot_of_le_lo hxs.2 (Dyad.le_refl _),
              lookupKnot_of_le_lo hys.2 (Dyad.le_refl _)]
        · have hz' := heq z; simp [lookupKnot, hz] at hz'; exact hz'
      · have h0 := heq q.1
        have hp0 : lookupKnot (p :: rest) q.1 = 0 := by
          simp [lookupKnot, Dyad.ne_of_lt hgt]
          exact lookupKnot_of_le_lo hxs.2 (Dyad.le_of_lt hgt)
        rw [hp0] at h0; simp [lookupKnot] at h0; exact False.elim (hynz.1 h0.symm)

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
      have hih := ih hs.2
      have h0 : lookupKnot rest p.1 = 0 := lookupKnot_of_le_lo hs.2 (Dyad.le_refl p.1)
      rw [heq] at hih; omega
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
    simp [sumJumpsGt, sumJumps, hlt]; exact ih hs.2 (Dyad.le_of_lt hlt)

theorem sumJumpsLe_of_lt_all {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) {q : Dyad} (hq : q ≤ lo) :
    sumJumpsLe ks q = 0 := by
  have h1 := sumJumps_split ks q
  have h2 := sumJumpsGt_of_le_lo hs hq
  omega

def mergeKnotsFuel : Nat → List (Dyad × Int) → List (Dyad × Int) → List (Dyad × Int)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (x, j) :: xs, (y, k) :: ys =>
    if x < y then (x, j) :: mergeKnotsFuel f xs ((y, k) :: ys)
    else if y < x then (y, k) :: mergeKnotsFuel f ((x, j) :: xs) ys
    else let s := j + k; if s = 0 then mergeKnotsFuel f xs ys else (x, s) :: mergeKnotsFuel f xs ys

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
      else let s := j + k; if s = 0 then mergeKnots xs ys else (x, s) :: mergeKnots xs ys := by
  have h1 : mergeKnots ((x, j) :: xs) ((y, k) :: ys) =
      mergeKnotsFuel ((xs.length + ys.length + 1) + 1) ((x, j) :: xs) ((y, k) :: ys) := by
    unfold mergeKnots; congr 1; simp only [List.length_cons]; omega
  rw [h1]
  change (if x < y then (x, j) :: mergeKnotsFuel (xs.length + ys.length + 1) xs ((y, k) :: ys)
    else if y < x then (y, k) :: mergeKnotsFuel (xs.length + ys.length + 1) ((x, j) :: xs) ys
    else let s := j + k; if s = 0 then mergeKnotsFuel (xs.length + ys.length + 1) xs ys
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

def countCollisionsPred (S : Dyad → Bool) (xs ys : List (Dyad × Int)) : Nat :=
  match xs with
  | [] => 0
  | (x, _) :: rest =>
    (if S x && decide (lookupKnot ys x ≠ 0) then 1 else 0) + countCollisionsPred S rest ys

def countCancelsPred (S : Dyad → Bool) (xs ys : List (Dyad × Int)) : Nat :=
  match xs with
  | [] => 0
  | (x, j) :: rest =>
    (if S x && decide (lookupKnot ys x = -j) then 1 else 0) + countCancelsPred S rest ys

def countCollisions (xs ys : List (Dyad × Int)) : Nat :=
  countCollisionsPred (fun _ => true) xs ys

def countCancels (xs ys : List (Dyad × Int)) : Nat :=
  countCancelsPred (fun _ => true) xs ys

theorem mergeKnots_chainLt {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) : ChainLt lo (mergeKnots xs ys) := by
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
            exact ⟨hxs.1, ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 ⟨hxy, hys.2⟩⟩
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              exact ⟨hys.1, ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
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
                exact ⟨hxs.1, ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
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
              have h0 : lookupKnot ys' x = 0 := lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hxy)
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
                have h0 : lookupKnot xs' y = 0 := lookupKnot_of_le_lo hxs.2 (Dyad.le_of_lt hyx)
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

theorem length_filter_mergeKnots_exact (S : Dyad → Bool) {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hxnz : AllNonzeroJumps xs)
    (hys : ChainLt lo ys) (hynz : AllNonzeroJumps ys) :
    ((mergeKnots xs ys).filter (fun p => S p.1)).length +
      countCollisionsPred S xs ys + countCancelsPred S xs ys =
      (xs.filter (fun p => S p.1)).length + (ys.filter (fun p => S p.1)).length := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → ChainLt lo xs → AllNonzeroJumps xs →
      ChainLt lo ys → AllNonzeroJumps ys →
      ((mergeKnots xs ys).filter (fun p => S p.1)).length +
        countCollisionsPred S xs ys + countCancelsPred S xs ys =
        (xs.filter (fun p => S p.1)).length + (ys.filter (fun p => S p.1)).length := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hxnz hys hynz
      cases xs with
      | nil => simp [countCollisionsPred, countCancelsPred]
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil =>
          have hcol : ∀ (zs : List (Dyad × Int)), countCollisionsPred S zs [] = 0 := by
            intro zs; induction zs with
            | nil => rfl
            | cons a rest ihr => simp [countCollisionsPred, lookupKnot, ihr]
          have hcan : ∀ (zs : List (Dyad × Int)), AllNonzeroJumps zs → countCancelsPred S zs [] = 0 := by
            intro zs hznz; induction zs with
            | nil => rfl
            | cons a rest ihr =>
              have hne : (0 : Int) ≠ -a.2 := by have := hznz.1; omega
              simp [countCancelsPred, lookupKnot, hne]; exact ihr hznz.2
          simp [hcol, hcan ((x, j) :: xs') hxnz]
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 hxnz.2 ⟨hxy, hys.2⟩ hynz
            have hlk : lookupKnot ((y, k) :: ys') x = 0 := by
              simp [lookupKnot, Dyad.ne_of_lt hxy]
              exact lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hxy)
            have hnc : (0 : Int) ≠ -j := by have := hxnz.1; omega
            have hfl1 : (((x, j) :: mergeKnots xs' ((y, k) :: ys')).filter (fun p => S p.1)).length =
                (if S x then 1 else 0) + ((mergeKnots xs' ((y, k) :: ys')).filter (fun p => S p.1)).length := by
              cases hSx : S x <;> simp [hSx] <;> omega
            have hfl2 : (((x, j) :: xs').filter (fun p => S p.1)).length =
                (if S x then 1 else 0) + (xs'.filter (fun p => S p.1)).length := by
              cases hSx : S x <;> simp [hSx] <;> omega
            have hc1 : countCollisionsPred S ((x, j) :: xs') ((y, k) :: ys') =
                countCollisionsPred S xs' ((y, k) :: ys') := by simp [countCollisionsPred, hlk]
            have hc2 : countCancelsPred S ((x, j) :: xs') ((y, k) :: ys') =
                countCancelsPred S xs' ((y, k) :: ys') := by simp [countCancelsPred, hlk, hnc]
            rw [hfl1, hfl2, hc1, hc2]; omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hxnz hys.2 hynz.2
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCollisionsPred S zs ((y, k) :: ys') = countCollisionsPred S zs ys' := by
                intro zs hzs; induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  simp [countCollisionsPred, lookupKnot, (Dyad.ne_of_lt hzs.1).symm,
                        ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcan_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCancelsPred S zs ((y, k) :: ys') = countCancelsPred S zs ys' := by
                intro zs hzs; induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  simp [countCancelsPred, lookupKnot, (Dyad.ne_of_lt hzs.1).symm,
                        ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hpz : ChainLt y ((x, j) :: xs') := ⟨hyx, hxs.2⟩
              have hfl1 : (((y, k) :: mergeKnots ((x, j) :: xs') ys').filter (fun p => S p.1)).length =
                  (if S y then 1 else 0) + ((mergeKnots ((x, j) :: xs') ys').filter (fun p => S p.1)).length := by
                cases hSy : S y <;> simp [hSy] <;> omega
              have hfl2 : (((y, k) :: ys').filter (fun p => S p.1)).length =
                  (if S y then 1 else 0) + (ys'.filter (fun p => S p.1)).length := by
                cases hSy : S y <;> simp [hSy] <;> omega
              rw [hcol_eq ((x, j) :: xs') hpz, hcan_eq ((x, j) :: xs') hpz, hfl1, hfl2]; omega
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              subst heq
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                x xs' ys' rfl hxs.2 hxnz.2 hys.2 hynz.2
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt x zs →
                  countCollisionsPred S zs ((x, k) :: ys') = countCollisionsPred S zs ys' := by
                intro zs hzs; induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  simp [countCollisionsPred, lookupKnot, (Dyad.ne_of_lt hzs.1).symm,
                        ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcan_eq : ∀ (zs : List (Dyad × Int)), ChainLt x zs →
                  countCancelsPred S zs ((x, k) :: ys') = countCancelsPred S zs ys' := by
                intro zs hzs; induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  simp [countCancelsPred, lookupKnot, (Dyad.ne_of_lt hzs.1).symm,
                        ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hlk : lookupKnot ((x, k) :: ys') x = k := by simp [lookupKnot]
              have hknz : k ≠ 0 := hynz.1
              have hfx : (((x, j) :: xs').filter (fun p => S p.1)).length =
                  (if S x then 1 else 0) + (xs'.filter (fun p => S p.1)).length := by
                cases hSx : S x <;> simp [hSx] <;> omega
              have hfy : (((x, k) :: ys').filter (fun p => S p.1)).length =
                  (if S x then 1 else 0) + (ys'.filter (fun p => S p.1)).length := by
                cases hSx : S x <;> simp [hSx] <;> omega
              have hcol_hd : countCollisionsPred S ((x, j) :: xs') ((x, k) :: ys') =
                  (if S x then 1 else 0) + countCollisionsPred S xs' ys' := by
                simp only [countCollisionsPred, hlk, hcol_eq xs' hxs.2]
                cases hSx : S x <;> simp [hknz]
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]
                have hkeq : k = -j := by omega
                have hcan_hd : countCancelsPred S ((x, j) :: xs') ((x, k) :: ys') =
                    (if S x then 1 else 0) + countCancelsPred S xs' ys' := by
                  simp only [countCancelsPred, hlk, hcan_eq xs' hxs.2]
                  cases hSx : S x <;> simp [hkeq]
                rw [hfx, hfy, hcol_hd, hcan_hd]; omega
              · rw [if_neg hs0]
                have hkne : k ≠ -j := by omega
                have hcan_hd : countCancelsPred S ((x, j) :: xs') ((x, k) :: ys') =
                    countCancelsPred S xs' ys' := by
                  simp only [countCancelsPred, hlk, hcan_eq xs' hxs.2]
                  cases hSx : S x <;> simp [hkne]
                have hfm : (((x, j + k) :: mergeKnots xs' ys').filter (fun p => S p.1)).length =
                    (if S x then 1 else 0) + ((mergeKnots xs' ys').filter (fun p => S p.1)).length := by
                  cases hSx : S x <;> simp [hSx] <;> omega
                rw [hfx, hfy, hfm, hcol_hd, hcan_hd]; omega
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hxnz hys hynz

theorem length_mergeKnots_exact {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hxnz : AllNonzeroJumps xs)
    (hys : ChainLt lo ys) (hynz : AllNonzeroJumps ys) :
    (mergeKnots xs ys).length + countCollisions xs ys + countCancels xs ys =
      xs.length + ys.length := by
  have h := length_filter_mergeKnots_exact (fun _ => true) hxs hxnz hys hynz
  have hf : ∀ l : List (Dyad × Int), l.filter (fun _ => true) = l := by
    intro l; induction l with | nil => rfl | cons a r ih => simp [ih]
  rw [hf, hf, hf] at h; exact h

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

def PAHomeo.IsIntegerTail (g : PAHomeo) : Prop :=
  g.tailShift.exp = 0

def PAHomeo.id : PAHomeo := ⟨[], trivial, trivial⟩

theorem evalFrom_le_curX {curX curY : Dyad} {curS : Int} {ks : List (Dyad × Int)}
    (hs : ChainLt curX ks) {x : Dyad} (hx : x ≤ curX) :
    evalFrom curX curY curS ks x = curY + Dyad.mulPow2 curS (x - curX) := by
  cases ks with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨xk, jk⟩
    simp [evalFrom, Dyad.le_of_lt (Dyad.lt_of_le_of_lt hx hs.1)]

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
    unfold evalFrom; apply Dyad.add_lt_add_left; apply Dyad.mulPow2_strictMono
    exact Dyad.add_lt_add_right (-curX) hab
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩; unfold evalFrom
    by_cases hbx : b ≤ xk
    · have hax : a ≤ xk := Dyad.le_of_lt (Dyad.lt_of_lt_of_le hab hbx)
      rw [if_pos hax, if_pos hbx]
      apply Dyad.add_lt_add_left; apply Dyad.mulPow2_strictMono
      exact Dyad.add_lt_add_right (-curX) hab
    · rw [if_neg hbx]; have hxb : xk < b := Dyad.not_le.mp hbx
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

theorem PAHomeo.eval_lt_iff (g : PAHomeo) (a b : Dyad) :
    g.eval a < g.eval b ↔ a < b := by
  constructor
  · intro h
    rcases Dyad.lt_trichotomy a b with hlt | heq | hgt
    · exact hlt
    · subst heq; exact False.elim (Dyad.lt_irrefl _ h)
    · exact False.elim (Dyad.lt_asymm (g.eval_strictMono hgt) h)
  · exact g.eval_strictMono

theorem PAHomeo.eval_le_iff (g : PAHomeo) (a b : Dyad) :
    g.eval a ≤ g.eval b ↔ a ≤ b := by
  constructor
  · intro h
    rcases Dyad.lt_trichotomy a b with hlt | heq | hgt
    · exact Dyad.le_of_lt hlt
    · subst heq; exact Dyad.le_refl _
    · exact False.elim ((Dyad.not_le.mpr (g.eval_strictMono hgt)) h)
  · exact g.eval_mono

theorem PAHomeo.eval_nonneg (g : PAHomeo) {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.zero ≤ g.eval x := by rw [← g.eval_zero]; exact g.eval_mono hx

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
      · have hnbx : ¬ (b ≤ xk) := Dyad.not_le.mpr (Dyad.lt_of_le_of_lt hxa hlt)
        rcases Dyad.le_iff_lt_or_eq.mp hxa with hxlt | hxeq
        · simp only [evalFrom, hnbx, Dyad.not_le.mpr hxlt, ite_false, sumJumpsLe, hxa, ite_true]
          have hadd : curS + (jk + sumJumpsLe rest a) = (curS + jk) + sumJumpsLe rest a := by omega
          rw [hadd]
          exact ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hno_rest
        · subst hxeq
          simp only [evalFrom, hnbx, Dyad.le_refl xk, ite_false, ite_true, sumJumpsLe]
          have hat := evalFrom_at_curX hs.2 (curY := curY + Dyad.mulPow2 curS (xk - curX))
            (curS := curS + jk)
          have hadd : curS + (jk + sumJumpsLe rest xk) = (curS + jk) + sumJumpsLe rest xk := by omega
          have hih := ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hno_rest
          rw [hat] at hih; rw [hadd]; exact hih
      · have hax : a < xk := Dyad.lt_of_lt_of_le hlt hbx
        have h0rest : sumJumpsLe rest a = 0 := sumJumpsLe_of_lt_all hs.2 (Dyad.le_of_lt hax)
        simp only [evalFrom, hbx, Dyad.le_of_lt hax, ite_true, sumJumpsLe,
                   Dyad.not_le.mpr hax, ite_false, h0rest, Int.add_zero]
        rw [Dyad.add_assoc, ← Dyad.mulPow2_add, Dyad.sub_add_sub]
    · subst heq; rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem PAHomeo.eval_interval_affine (g : PAHomeo) {a b : Dyad} (hab : a ≤ b)
    (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.eval b = g.eval a + Dyad.mulPow2 (g.rSlope a) (b - a) := by
  unfold PAHomeo.eval
  rw [evalFrom_interval_affine g.knots Dyad.zero Dyad.zero g.a0 g.sorted a b hab hno]
  have hslope : g.a0 + sumJumpsLe g.knots a = g.rSlope a := by
    unfold PAHomeo.a0 PAHomeo.rSlope; have hsp := sumJumps_split g.knots a; omega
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
  unfold PAHomeo.rSlope PAHomeo.lSlope; rw [sumJumpsGt_eq_Ge_of_no_knot hab hno]

theorem PAHomeo.eval_interval_affine_left (g : PAHomeo) {a b : Dyad} (hab : a < b)
    (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.eval b = g.eval a + Dyad.mulPow2 (g.lSlope b) (b - a) := by
  rw [← g.rSlope_eq_lSlope_no_knot hab hno]
  exact g.eval_interval_affine (Dyad.le_of_lt hab) hno

def nextKnotAfter (x : Dyad) : List (Dyad × Int) → Dyad
  | [] => x + Dyad.one
  | (xk, _) :: rest => if x < xk then xk else nextKnotAfter x rest

theorem lt_nextKnotAfter (x : Dyad) (ks : List (Dyad × Int)) : x < nextKnotAfter x ks := by
  induction ks with
  | nil =>
    unfold nextKnotAfter
    have h := Dyad.add_lt_add_left x (by decide : Dyad.zero < Dyad.one)
    rw [Dyad.add_zero] at h; exact h
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩; unfold nextKnotAfter
    by_cases h : x < xk
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact ih

theorem nextKnotAfter_no_knot {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (x : Dyad) {p : Dyad × Int} (hp : p ∈ ks) :
    p.1 ≤ x ∨ nextKnotAfter x ks ≤ p.1 := by
  induction ks generalizing lo with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨xk, jk⟩; unfold nextKnotAfter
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
    rcases p with ⟨xk, jk⟩; unfold prevKnotBefore
    by_cases h : xk < x
    · rw [if_pos h]; exact ih xk h
    · rw [if_neg h]; exact hacc

theorem prevKnotBefore_ge_acc {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (x acc : Dyad) (hlo : acc ≤ lo) :
    acc ≤ prevKnotBefore x acc ks := by
  induction ks generalizing lo acc with
  | nil => exact Dyad.le_refl acc
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩; unfold prevKnotBefore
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
    rcases hd with ⟨xk, jk⟩; unfold prevKnotBefore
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
      have heq : x - (x - a) = a := by
        rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
      rw [heq] at htx; exact htx
    rcases Dyad.le_iff_lt_or_eq.mp hle with hlt | heq
    · apply g.eval_interval_affine_left hlt
      intro p hp
      rcases prevKnotBefore_no_knot g.sorted x Dyad.zero (Dyad.le_refl Dyad.zero) hp with hpa | hxp
      · exact Or.inl (Dyad.le_trans hpa hat)
      · exact Or.inr hxp
    · subst heq; rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem tailAnchorFrom_fst_ge (loX loY : Dyad) (loS : Int) (zs : List (Dyad × Int))
    (hzs : ChainLt loX zs) : loX ≤ (tailAnchorFrom loX loY loS zs).1 := by
  induction zs generalizing loX loY loS with
  | nil => exact Dyad.le_refl loX
  | cons a r ihr =>
    rcases a with ⟨ax, aj⟩
    exact Dyad.le_trans (Dyad.le_of_lt hzs.1) (ihr ax _ _ hzs.2)

theorem tailAnchorFrom_fst_mem_le (loX loY : Dyad) (loS : Int) (zs : List (Dyad × Int))
    (hzs : ChainLt loX zs) {p : Dyad × Int} (hp : p ∈ zs) :
    p.1 ≤ (tailAnchorFrom loX loY loS zs).1 := by
  induction zs generalizing loX loY loS with
  | nil => cases hp
  | cons a r ihr =>
    rcases a with ⟨ax, aj⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact tailAnchorFrom_fst_ge ax _ _ r hzs.2
    · exact ihr ax _ _ hzs.2 htl

theorem tailAnchorFrom_fst_mem_of_ne_nil (loX loY : Dyad) (loS : Int)
    (zs : List (Dyad × Int)) (hne : zs ≠ []) :
    ∃ j : Int, ((tailAnchorFrom loX loY loS zs).1, j) ∈ zs := by
  induction zs generalizing loX loY loS with
  | nil => exact False.elim (hne rfl)
  | cons a r ihr =>
    rcases a with ⟨ax, aj⟩
    cases r with
    | nil => exact ⟨aj, List.mem_cons_self ..⟩
    | cons b r' =>
      obtain ⟨j, hj⟩ := ihr ax _ _ (by intro h; cases h)
      exact ⟨j, List.mem_cons_of_mem _ hj⟩

theorem PAHomeo.maxKnot_nonneg (g : PAHomeo) : Dyad.zero ≤ g.maxKnot :=
  tailAnchorFrom_fst_ge Dyad.zero Dyad.zero g.a0 g.knots g.sorted

theorem PAHomeo.knot_le_maxKnot (g : PAHomeo) {p : Dyad × Int} (hp : p ∈ g.knots) :
    p.1 ≤ g.maxKnot :=
  tailAnchorFrom_fst_mem_le Dyad.zero Dyad.zero g.a0 g.knots g.sorted hp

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
          let nextY := curY + Dyad.mulPow2 curS (xk - curX)
          have hgt : xk < (tailAnchorFrom q.1 (nextY + Dyad.mulPow2 (curS + jk) (q.1 - xk)) ((curS + jk) + q.2) r).1 :=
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

def ChainLtKeys : Dyad → List Dyad → Prop
  | _, [] => True
  | lo, p :: rest => lo < p ∧ ChainLtKeys p rest

theorem eq_on_grid (f₁ f₂ : Dyad → Dyad) (curX : Dyad) (P : List Dyad)
    (hP : ChainLtKeys curX P)
    (hbase : f₁ curX = f₂ curX)
    (hstep : ∀ a b, curX ≤ a → a ≤ b → (∀ p ∈ P, p ≤ a ∨ b ≤ p) →
      f₁ b - f₁ a = f₂ b - f₂ a) :
    ∀ x, curX ≤ x → f₁ x = f₂ x := by
  have hchain_mem_gt : ∀ (lo : Dyad) (zs : List Dyad), ChainLtKeys lo zs → ∀ q ∈ zs, lo < q := by
    intro lo zs hzs q hq
    induction zs generalizing lo with
    | nil => cases hq
    | cons r rs ihr =>
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hzs.1
      · exact Dyad.lt_trans hzs.1 (ihr r hzs.2 htl)
  induction P generalizing curX with
  | nil =>
    intro x hx
    have hd := hstep curX x (Dyad.le_refl curX) hx (fun _ hm => by cases hm)
    rw [(Dyad.add_sub_cancel (f₁ curX) (f₁ x)).symm, (Dyad.add_sub_cancel (f₂ curX) (f₂ x)).symm,
        hd, hbase]
  | cons p rest ih =>
    intro x hx
    have hno_le_p : ∀ y, y ≤ p → ∀ q ∈ (p :: rest), q ≤ curX ∨ y ≤ q := by
      intro y hy q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inr hy
      · exact Or.inr (Dyad.le_trans hy (Dyad.le_of_lt (hchain_mem_gt p rest hP.2 q htl)))
    have hfp : f₁ p = f₂ p := by
      have hd := hstep curX p (Dyad.le_refl curX) (Dyad.le_of_lt hP.1) (hno_le_p p (Dyad.le_refl p))
      rw [(Dyad.add_sub_cancel (f₁ curX) (f₁ p)).symm, (Dyad.add_sub_cancel (f₂ curX) (f₂ p)).symm,
          hd, hbase]
    by_cases hxp : x ≤ p
    · have hd := hstep curX x (Dyad.le_refl curX) hx (hno_le_p x hxp)
      rw [(Dyad.add_sub_cancel (f₁ curX) (f₁ x)).symm, (Dyad.add_sub_cancel (f₂ curX) (f₂ x)).symm,
          hd, hbase]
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
  | cons p rest ih => rcases p with ⟨xk, jk⟩; exact ⟨g.eval_strictMono hs.1, ih hs.2⟩

theorem invKnots_nonzero (g : PAHomeo) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (invKnots g ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => rcases p with ⟨xk, jk⟩; exact ⟨by have := hnz.1; omega, ih hnz.2⟩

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
    · intro a b _ hab hno; dsimp only
      have hno_g : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1 :=
        fun p hp => hno p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hno_inv : ∀ q ∈ g.inv.knots, q.1 ≤ g.eval a ∨ g.eval b ≤ q.1 := by
        intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        rcases hno_g p hp with h1 | h2
        · exact Or.inl (g.eval_mono h1)
        · exact Or.inr (g.eval_mono h2)
      have hg := g.eval_interval_affine hab hno_g
      have hgi := g.inv.eval_interval_affine (g.eval_mono hab) hno_inv
      rw [g.rSlope_inv_eval, hg, Dyad.add_sub_cancel_left, Dyad.mulPow2_mulPow2] at hgi
      have h0 : -g.rSlope a + g.rSlope a = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp, ← hg] at hgi
      rw [hgi, Dyad.add_sub_cancel_left]
  · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx)
    have hgxle : g.eval x ≤ Dyad.zero := by rw [← g.eval_zero]; exact g.eval_mono hxle
    rw [g.inv.eval_nonpos hgxle, g.eval_nonpos hxle, g.a0_inv, Dyad.mulPow2_mulPow2]
    have h0 : -g.a0 + g.a0 = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp]

theorem PAHomeo.inv_inv (g : PAHomeo) : g.inv.inv = g := by
  apply PAHomeo.ext
  have hmap : ∀ (ks : List (Dyad × Int)), invKnots g.inv (invKnots g ks) = ks := by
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
  | cons p rest ih => rcases p with ⟨yk, kk⟩; exact ⟨h.inv.eval_strictMono hs.1, ih hs.2⟩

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

/-- Exact functional composition `g ∘ h ∈ PAHomeo` (`(g ∘ h)(x) = g(h(x))`). -/
def PAHomeo.comp (g h : PAHomeo) : PAHomeo :=
  ⟨mergeKnots h.knots (pullbackKnots h g.knots),
   mergeKnots_chainLt h.sorted (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted),
   mergeKnots_nonzero h.nonzero (pullbackKnots_nonzero h g.nonzero)⟩

/-- Exact diagrammatic composition `u₁ · u₂ ∈ PAHomeo` (`(u₁ · u₂)(x) = u₂(u₁(x))`). -/
def PAHomeo.diagComp (u₁ u₂ : PAHomeo) : PAHomeo := u₂.comp u₁

/-- Exact conjugation `g.conj h := g ∘ h ∘ g⁻¹`. -/
def PAHomeo.conj (g h : PAHomeo) : PAHomeo := g.comp (h.comp g.inv)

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
    intro n; induction n using natStrongInd with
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
  have hmain : ∀ n (xs ys : List Dyad), xs.length + ys.length = n → z ∈ xs →
      z ∈ unionKeys xs ys := by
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
            · exact List.mem_cons_of_mem _ (ih (xs'.length + (y :: ys').length)
                (by simp at hn ⊢; omega) xs' (y :: ys') rfl htl)
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              exact List.mem_cons_of_mem _ (ih ((x :: xs').length + ys'.length)
                (by simp at hn ⊢; omega) (x :: xs') ys' rfl hz)
            · rw [if_neg hyx]
              rcases List.mem_cons.mp hz with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih (xs'.length + ys'.length)
                  (by simp at hn ⊢; omega) xs' ys' rfl htl)
  exact hmain (xs.length + ys.length) xs ys rfl hz

theorem mem_unionKeys_right (xs ys : List Dyad) {z : Dyad} (hz : z ∈ ys) :
    z ∈ unionKeys xs ys := by
  have hmain : ∀ n (xs ys : List Dyad), xs.length + ys.length = n → z ∈ ys →
      z ∈ unionKeys xs ys := by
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
            exact List.mem_cons_of_mem _ (ih (xs'.length + (y :: ys').length)
              (by simp at hn ⊢; omega) xs' (y :: ys') rfl hz)
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              rcases List.mem_cons.mp hz with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih ((x :: xs').length + ys'.length)
                  (by simp at hn ⊢; omega) (x :: xs') ys' rfl htl)
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              rcases List.mem_cons.mp hz with rfl | htl
              · rw [heq]; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih (xs'.length + ys'.length)
                  (by simp at hn ⊢; omega) xs' ys' rfl htl)
  exact hmain (xs.length + ys.length) xs ys rfl hz

theorem mem_mergeKnots_keys {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) {p : Dyad × Int}
    (hp : p ∈ mergeKnots xs ys) (hnz : AllNonzeroJumps (mergeKnots xs ys)) :
    p.1 ∈ xs.map Prod.fst ∨ p.1 ∈ ys.map Prod.fst := by
  have hlk := lookupKnot_mem (mergeKnots_chainLt hxs hys) hp
  have hp_ne : p.2 ≠ 0 := hnz.mem_ne_zero hp
  rw [lookupKnot_mergeKnots hxs hys p.1] at hlk
  by_cases hx0 : lookupKnot xs p.1 = 0
  · have hy0 : lookupKnot ys p.1 ≠ 0 := by omega
    exact Or.inr (List.mem_map.mpr ⟨(p.1, lookupKnot ys p.1), mem_of_lookupKnot_ne_zero hy0, rfl⟩)
  · exact Or.inl (List.mem_map.mpr ⟨(p.1, lookupKnot xs p.1), mem_of_lookupKnot_ne_zero hx0, rfl⟩)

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
    · intro a b _ hab hno; dsimp only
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
      rw [hgh, Dyad.add_sub_cancel_left, hg, Dyad.add_sub_cancel_left, hh,
          Dyad.add_sub_cancel_left, Dyad.mulPow2_mulPow2, rSlope_comp, Int.add_comm]
  · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx)
    have hhxle : h.eval x ≤ Dyad.zero := by rw [← h.eval_zero]; exact h.eval_mono hxle
    rw [(g.comp h).eval_nonpos hxle, g.eval_nonpos hhxle, h.eval_nonpos hxle,
        Dyad.mulPow2_mulPow2, a0_comp]

theorem PAHomeo.diagComp_eval (u₁ u₂ : PAHomeo) (x : Dyad) :
    (u₁.diagComp u₂).eval x = u₂.eval (u₁.eval x) :=
  PAHomeo.comp_eval u₂ u₁ x

theorem PAHomeo.conj_eval (g h : PAHomeo) (x : Dyad) :
    (g.conj h).eval x = g.eval (h.eval (g.inv.eval x)) := by
  unfold PAHomeo.conj; rw [PAHomeo.comp_eval, PAHomeo.comp_eval]

theorem PAHomeo.ext_eval {g h : PAHomeo}
    (heq : ∀ x, Dyad.zero ≤ x → g.eval x = h.eval x) : g = h := by
  have hrSlope_eq : ∀ x, Dyad.zero ≤ x → g.rSlope x = h.rSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hrg⟩ := g.eval_right_deriv x
    obtain ⟨δh, hδh, hrh⟩ := h.eval_right_deriv x
    let δ := Dyad.min δg δh
    have hδpos : Dyad.zero < δ := by
      unfold δ Dyad.min; by_cases hc : δg ≤ δh <;> simp [hc, hδg, hδh]
    let t := x + δ
    have hxt : x ≤ t := by
      have h1 := Dyad.add_le_add_left x (Dyad.le_of_lt hδpos); rw [Dyad.add_zero] at h1; exact h1
    have ht0 : Dyad.zero ≤ t := Dyad.le_trans hx hxt
    have h1 := hrg t hxt (Dyad.add_le_add_left x (Dyad.min_le_left δg δh))
    have h2 := hrh t hxt (Dyad.add_le_add_left x (Dyad.min_le_right δg δh))
    rw [heq t ht0, heq x hx] at h1
    have h3 := Dyad.add_left_cancel (h1.symm.trans h2)
    rw [Dyad.add_sub_cancel_left x δ] at h3
    exact Dyad.mulPow2_exp_inj hδpos h3
  have hlSlope_eq : ∀ x, Dyad.zero < x → g.lSlope x = h.lSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hδgx, hlg⟩ := g.eval_left_deriv hx
    obtain ⟨δh, hδh, hδhx, hlh⟩ := h.eval_left_deriv hx
    let δ := Dyad.min δg δh
    have hδpos : Dyad.zero < δ := by
      unfold δ Dyad.min; by_cases hc : δg ≤ δh <;> simp [hc, hδg, hδh]
    have hδx : δ ≤ x := Dyad.le_trans (Dyad.min_le_left δg δh) hδgx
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
    have h1 := hlg t (Dyad.add_le_add_left x (hneg_le δ δg (Dyad.min_le_left δg δh))) htx
    have h2 := hlh t (Dyad.add_le_add_left x (hneg_le δ δh (Dyad.min_le_right δg δh))) htx
    rw [heq x (Dyad.le_of_lt hx), heq t ht0] at h1
    have h3 := Dyad.add_left_cancel (h1.symm.trans h2)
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

theorem PAHomeo.comp_assoc (f g h : PAHomeo) : (f.comp g).comp h = f.comp (g.comp h) := by
  apply PAHomeo.ext_eval; intro x _; simp [PAHomeo.comp_eval]

theorem PAHomeo.id_comp (g : PAHomeo) : PAHomeo.id.comp g = g := by
  apply PAHomeo.ext_eval; intro x _; rw [PAHomeo.comp_eval, PAHomeo.eval_id]

theorem PAHomeo.comp_id (g : PAHomeo) : g.comp PAHomeo.id = g := by
  apply PAHomeo.ext_eval; intro x _; rw [PAHomeo.comp_eval, PAHomeo.eval_id]

theorem PAHomeo.inv_comp (g : PAHomeo) : g.inv.comp g = PAHomeo.id := by
  apply PAHomeo.ext_eval; intro x _; rw [PAHomeo.comp_eval, g.inv_eval_cancel, PAHomeo.eval_id]

theorem PAHomeo.comp_inv (g : PAHomeo) : g.comp g.inv = PAHomeo.id := by
  apply PAHomeo.ext_eval; intro x _; rw [PAHomeo.comp_eval, g.eval_inv_cancel, PAHomeo.eval_id]

theorem PAHomeo.comp_inv_rev (g h : PAHomeo) : (g.comp h).inv = h.inv.comp g.inv := by
  apply PAHomeo.ext_eval; intro x _
  have h1 := (g.comp h).eval_inv_cancel x
  have h2 : (g.comp h).eval ((h.inv.comp g.inv).eval x) = x := by
    rw [PAHomeo.comp_eval, PAHomeo.comp_eval, h.eval_inv_cancel, g.eval_inv_cancel]
  exact (g.comp h).eval_injective (h1.trans h2.symm)

theorem PAHomeo.tailShift_id : PAHomeo.id.tailShift = Dyad.zero := by decide

theorem PAHomeo.tailShift_of_eventually_add (g : PAHomeo) (M sh : Dyad)
    (h : ∀ x, M ≤ x → g.eval x = x + sh) : g.tailShift = sh := by
  let X := Dyad.max M g.maxKnot
  have h1 := h X (Dyad.le_max_left M g.maxKnot)
  have h2 := g.eval_tail (Dyad.le_max_right M g.maxKnot)
  exact Dyad.add_left_cancel (h2.symm.trans h1)

theorem PAHomeo.tailShift_comp (g h : PAHomeo) :
    (g.comp h).tailShift = g.tailShift + h.tailShift := by
  let M := Dyad.max h.maxKnot (g.maxKnot - h.tailShift)
  apply PAHomeo.tailShift_of_eventually_add (g.comp h) M (g.tailShift + h.tailShift)
  intro x hx
  have hxh : h.maxKnot ≤ x := Dyad.le_trans (Dyad.le_max_left _ _) hx
  have hhx : h.eval x = x + h.tailShift := h.eval_tail hxh
  have hxg : g.maxKnot ≤ h.eval x := by
    rw [hhx]
    have h1 := Dyad.add_le_add_right h.tailShift (Dyad.le_trans (Dyad.le_max_right _ _) hx)
    rw [Dyad.add_comm (g.maxKnot - h.tailShift), Dyad.add_sub_cancel] at h1; exact h1
  rw [PAHomeo.comp_eval, g.eval_tail hxg, hhx, Dyad.add_assoc, Dyad.add_comm h.tailShift g.tailShift]

theorem PAHomeo.tailShift_inv (g : PAHomeo) : g.inv.tailShift = - g.tailShift := by
  have h := PAHomeo.tailShift_comp g g.inv
  rw [g.comp_inv, PAHomeo.tailShift_id] at h
  have h2 := congrArg (fun z => (-g.tailShift) + z) h
  dsimp only at h2
  rw [Dyad.add_zero, ← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add] at h2
  exact h2.symm

theorem PAHomeo.tailShift_conj (g h : PAHomeo) : (g.conj h).tailShift = h.tailShift := by
  unfold PAHomeo.conj
  rw [PAHomeo.tailShift_comp, PAHomeo.tailShift_comp, PAHomeo.tailShift_inv]
  rw [Dyad.add_comm h.tailShift (-g.tailShift), ← Dyad.add_assoc, Dyad.add_neg_self, Dyad.zero_add]

def PAHomeo.pow (g : PAHomeo) : Nat → PAHomeo
  | 0 => PAHomeo.id
  | k + 1 => g.comp (g.pow k)

theorem PAHomeo.pow_zero (g : PAHomeo) : g.pow 0 = PAHomeo.id := rfl
theorem PAHomeo.pow_succ (g : PAHomeo) (k : Nat) : g.pow (k + 1) = g.comp (g.pow k) := rfl

theorem PAHomeo.tailShift_pow (g : PAHomeo) (k : Nat) :
    (g.pow k).tailShift = Dyad.mulNat k g.tailShift := by
  induction k with
  | zero => exact PAHomeo.tailShift_id
  | succ k ih =>
    rw [PAHomeo.pow_succ, PAHomeo.tailShift_comp, ih, Dyad.mulNat_succ, Dyad.add_comm]

/-! ### Exact Thompson Shift Homomorphism `PAHomeo.lift m` (`φ^m : F → F`) -/

def shiftKnots (m : Nat) (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (Dyad.ofNat m + p.1, p.2))

theorem shiftKnots_chainLt (m : Nat) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (Dyad.ofNat m + lo) (shiftKnots m ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    exact ⟨Dyad.add_lt_add_left (Dyad.ofNat m) hs.1, ih hs.2⟩

theorem shiftKnots_nonzero (m : Nat) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (shiftKnots m ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨hnz.1, ih hnz.2⟩

theorem sumJumps_shiftKnots (m : Nat) (ks : List (Dyad × Int)) :
    sumJumps (shiftKnots m ks) = sumJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    change jk + sumJumps (shiftKnots m rest) = jk + sumJumps rest; rw [ih]

def PAHomeo.lift (m : Nat) (g : PAHomeo) : PAHomeo :=
  match m with
  | 0 => g
  | k + 1 =>
    if h0 : g.a0 = 0 then
      ⟨shiftKnots (k + 1) g.knots,
       ChainLt.weaken ((Dyad.ofNat_lt_iff 0 (k + 1)).mpr (Nat.zero_lt_succ k))
         (by simpa [Dyad.add_zero] using shiftKnots_chainLt (k + 1) g.sorted),
       shiftKnots_nonzero (k + 1) g.nonzero⟩
    else
      ⟨(Dyad.ofNat (k + 1), g.a0) :: shiftKnots (k + 1) g.knots,
       ⟨(Dyad.ofNat_lt_iff 0 (k + 1)).mpr (Nat.zero_lt_succ k),
        by simpa [Dyad.add_zero] using shiftKnots_chainLt (k + 1) g.sorted⟩,
       ⟨h0, shiftKnots_nonzero (k + 1) g.nonzero⟩⟩

theorem PAHomeo.lift_a0_pos (k : Nat) (g : PAHomeo) : (g.lift (k + 1)).a0 = 0 := by
  unfold PAHomeo.lift; dsimp only
  by_cases h0 : g.a0 = 0
  · rw [dif_pos h0]; unfold PAHomeo.a0 at h0 ⊢; rw [sumJumps_shiftKnots]; omega
  · rw [dif_neg h0]; unfold PAHomeo.a0; simp only [sumJumps, sumJumps_shiftKnots]; omega

theorem evalFrom_shiftKnots (c curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int)) (x : Dyad) :
    evalFrom (c + curX) (c + curY) curS (ks.map (fun p => (c + p.1, p.2))) x =
      c + evalFrom curX curY curS ks (x - c) := by
  induction ks generalizing curX curY curS with
  | nil =>
    simp only [List.map_nil, evalFrom]
    have hsub : x - (c + curX) = (x - c) - curX := by
      rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc]
    rw [hsub, Dyad.add_assoc]
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    simp only [List.map_cons, evalFrom]
    have hle_iff : x ≤ c + xk ↔ x - c ≤ xk := by
      constructor
      · intro h
        have h1 := Dyad.add_le_add_right (-c) h
        rw [Dyad.add_comm c xk, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero] at h1; exact h1
      · intro h
        have h1 := Dyad.add_le_add_left c h; rw [Dyad.add_sub_cancel] at h1; exact h1
    have hsub_x : x - (c + curX) = (x - c) - curX := by
      rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc]
    have hsub_k : (c + xk) - (c + curX) = xk - curX := by
      rw [Dyad.sub_eq_add_neg, Dyad.neg_add, Dyad.add_assoc,
          ← Dyad.add_assoc xk (-c) (-curX), Dyad.add_comm xk (-c),
          ← Dyad.add_assoc c, ← Dyad.add_assoc c, Dyad.add_neg_self, Dyad.zero_add,
          ← Dyad.sub_eq_add_neg]
    by_cases hc : x ≤ c + xk
    · rw [if_pos hc, if_pos (hle_iff.mp hc), hsub_x, Dyad.add_assoc]
    · rw [if_neg hc, if_neg (fun h => hc (hle_iff.mpr h)), hsub_k, Dyad.add_assoc]
      exact ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk)

theorem PAHomeo.lift_eval (m : Nat) (g : PAHomeo) {x : Dyad} (hx : Dyad.zero ≤ x) :
    (g.lift m).eval x =
      if x ≤ Dyad.ofNat m then x else Dyad.ofNat m + g.eval (x - Dyad.ofNat m) := by
  cases m with
  | zero =>
    change g.eval x = if x ≤ Dyad.zero then x else Dyad.zero + g.eval (x - Dyad.zero)
    by_cases hx0 : x ≤ Dyad.zero
    · have hxeq : x = Dyad.zero := Dyad.le_antisymm hx0 hx
      subst hxeq; simp [g.eval_zero, Dyad.le_refl]
    · rw [if_neg hx0, Dyad.sub_zero, Dyad.zero_add]
  | succ k =>
    let c := Dyad.ofNat (k + 1)
    by_cases hxc : x ≤ c
    · rw [if_pos hxc]
      have hno : ∀ p ∈ (g.lift (k + 1)).knots, p.1 ≤ Dyad.zero ∨ x ≤ p.1 := by
        intro p hp; unfold PAHomeo.lift at hp
        by_cases h0 : g.a0 = 0
        · simp only [h0, dite_true] at hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          have hcq : c < c + q.1 := by
            have h1 := Dyad.add_lt_add_left c (g.sorted.mem_gt hq); rw [Dyad.add_zero] at h1; exact h1
          exact Or.inr (Dyad.le_trans hxc (Dyad.le_of_lt hcq))
        · simp only [h0, dite_false] at hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact Or.inr hxc
          · rcases List.mem_map.mp htl with ⟨q, hq, rfl⟩
            have hcq : c < c + q.1 := by
              have h1 := Dyad.add_lt_add_left c (g.sorted.mem_gt hq); rw [Dyad.add_zero] at h1; exact h1
            exact Or.inr (Dyad.le_trans hxc (Dyad.le_of_lt hcq))
      have haff := (g.lift (k + 1)).eval_interval_affine hx hno
      rw [(g.lift (k + 1)).eval_zero, (g.lift (k + 1)).rSlope_zero,
          g.lift_a0_pos k, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add] at haff
      exact haff
    · rw [if_neg hxc]
      unfold PAHomeo.eval; rw [g.lift_a0_pos k]; unfold PAHomeo.lift
      by_cases h0 : g.a0 = 0
      · simp only [h0, dite_true]
        have h1 : evalFrom Dyad.zero Dyad.zero 0 (shiftKnots (k + 1) g.knots) x =
            evalFrom (c + Dyad.zero) (c + Dyad.zero) 0 (shiftKnots (k + 1) g.knots) x := by
          rw [Dyad.add_zero]
          cases hsk : shiftKnots (k + 1) g.knots with
          | nil =>
            simp only [evalFrom, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add,
                       Dyad.add_sub_cancel]
          | cons p rest =>
            rcases p with ⟨xk, jk⟩
            simp only [evalFrom, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add,
                       Dyad.add_sub_cancel]
        rw [h1, shiftKnots, evalFrom_shiftKnots, ← h0]
      · simp only [h0, dite_false]
        have hstep1 : evalFrom Dyad.zero Dyad.zero 0 ((c, g.a0) :: shiftKnots (k + 1) g.knots) x =
            evalFrom c c g.a0 (shiftKnots (k + 1) g.knots) x := by
          change (if x ≤ c then Dyad.zero + Dyad.mulPow2 0 (x - Dyad.zero)
            else evalFrom c (Dyad.zero + Dyad.mulPow2 0 (c - Dyad.zero)) (0 + g.a0)
              (shiftKnots (k + 1) g.knots) x) = _
          rw [if_neg hxc, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add, Int.zero_add]
        rw [hstep1]
        have heq : evalFrom c c g.a0 (shiftKnots (k + 1) g.knots) x =
            evalFrom (c + Dyad.zero) (c + Dyad.zero) g.a0 (shiftKnots (k + 1) g.knots) x := by
          rw [Dyad.add_zero]
        rw [heq, shiftKnots, evalFrom_shiftKnots]

theorem PAHomeo.tailShift_lift (m : Nat) (g : PAHomeo) :
    (g.lift m).tailShift = g.tailShift := by
  let M := Dyad.ofNat m + g.maxKnot
  apply PAHomeo.tailShift_of_eventually_add (g.lift m) M g.tailShift
  intro x hx
  have h0m : Dyad.zero ≤ Dyad.ofNat m := (Dyad.ofNat_le_iff 0 m).mpr (Nat.zero_le m)
  have hmM : Dyad.ofNat m ≤ M := by
    have h1 := Dyad.add_le_add_left (Dyad.ofNat m) g.maxKnot_nonneg
    rw [Dyad.add_zero] at h1; exact h1
  have hx0 : Dyad.zero ≤ x := Dyad.le_trans h0m (Dyad.le_trans hmM hx)
  rw [g.lift_eval m hx0]
  by_cases hxm : x ≤ Dyad.ofNat m
  · rw [if_pos hxm]
    have hxe : x = Dyad.ofNat m := Dyad.le_antisymm hxm (Dyad.le_trans hmM hx)
    have hmg0 : g.maxKnot ≤ Dyad.zero := by
      have h1 : Dyad.ofNat m + g.maxKnot ≤ Dyad.ofNat m + Dyad.zero := by
        calc Dyad.ofNat m + g.maxKnot ≤ x := hx
             _ = Dyad.ofNat m := hxe
             _ = Dyad.ofNat m + Dyad.zero := (Dyad.add_zero _).symm
      have h2 := Dyad.add_le_add_left (-Dyad.ofNat m) h1
      rw [← Dyad.add_assoc, ← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add, Dyad.zero_add] at h2
      exact h2
    have hgt := g.eval_tail hmg0
    rw [g.eval_zero, Dyad.zero_add] at hgt
    rw [← hgt, Dyad.add_zero]
  · rw [if_neg hxm]
    have hsub : g.maxKnot ≤ x - Dyad.ofNat m := by
      have hx' : Dyad.ofNat m + g.maxKnot ≤ x := hx
      have h1 := Dyad.add_le_add_right (-Dyad.ofNat m) hx'
      rw [Dyad.add_comm (Dyad.ofNat m) g.maxKnot, Dyad.add_assoc, Dyad.add_neg_self,
          Dyad.add_zero, ← Dyad.sub_eq_add_neg] at h1; exact h1
    rw [g.eval_tail hsub, ← Dyad.add_assoc, Dyad.add_sub_cancel]

/-! ### Thompson Generators, Log-Slope 1-Cocycle `J_g`, & Unconditional `R_cm = 0` -/

def genX (m : Nat) : PAHomeo :=
  match m with
  | 0 => ⟨[(Dyad.ofNat 1, -1)], ⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩
  | k + 1 =>
    ⟨[(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)],
     ⟨(Dyad.ofNat_lt_iff 0 (k + 1)).mpr (Nat.zero_lt_succ k),
      ⟨(Dyad.ofNat_lt_iff (k + 1) (k + 2)).mpr (by omega), trivial⟩⟩,
     ⟨by decide, ⟨by decide, trivial⟩⟩⟩

def genXInv (m : Nat) : PAHomeo := (genX m).inv

def comm01 : PAHomeo :=
  ((genX 0).comp (genX 1)).comp ((genXInv 0).comp (genXInv 1))

/-- Log-slope breakpoint 1-cocycle `J_g(x) = log₂ g'_+(x) - log₂ g'_-(x)`. -/
def J (g : PAHomeo) (x : Dyad) : Int := g.rSlope x - g.lSlope x

theorem J_eq_lookup (g : PAHomeo) (x : Dyad) : J g x = lookupKnot g.knots x := by
  unfold J PAHomeo.rSlope PAHomeo.lSlope
  have h := sumJumpsGe_sub_Gt g.sorted x; omega

theorem J_id (x : Dyad) : J PAHomeo.id x = 0 := by rw [J_eq_lookup]; rfl

theorem J_comp (g h : PAHomeo) (x : Dyad) :
    J (g.comp h) x = J h x + J g (h.eval x) := by
  rw [J_eq_lookup, J_eq_lookup, J_eq_lookup]; unfold PAHomeo.comp
  rw [lookupKnot_mergeKnots h.sorted
        (by change ChainLt Dyad.zero (pullbackKnots h g.knots)
            rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted) x,
      lookupKnot_pullbackKnots]

theorem J_inv (g : PAHomeo) (x : Dyad) : J g.inv x = - J g (g.inv.eval x) := by
  have h := J_comp g g.inv x; rw [g.comp_inv, J_id] at h; omega

theorem J_of_nonpos (g : PAHomeo) {x : Dyad} (hx : x ≤ Dyad.zero) : J g x = 0 := by
  rw [J_eq_lookup]; exact lookupKnot_of_le_lo g.sorted hx

/-- Global breakpoint count `B(g)` and affine-piece count `P(g) := B(g) + 1`. -/
def B (g : PAHomeo) : Nat := g.knots.length
def P (g : PAHomeo) : Nat := B g + 1

def collisionCount (g h : PAHomeo) : Nat := countCollisions h.knots (pullbackKnots h g.knots)
def cancelCount (g h : PAHomeo) : Nat := countCancels h.knots (pullbackKnots h g.knots)

/-- Exact breakpoint conservation identity (`36B`):
    `B(g ∘ h) + collisionCount(g, h) + cancelCount(g, h) = B(g) + B(h)` for ALL `g, h ∈ F_{ℝ₊}`. -/
theorem B_comp_exact (g h : PAHomeo) :
    B (g.comp h) + collisionCount g h + cancelCount g h = B g + B h := by
  change (mergeKnots h.knots (pullbackKnots h g.knots)).length +
      countCollisions h.knots (pullbackKnots h g.knots) +
      countCancels h.knots (pullbackKnots h g.knots) = g.knots.length + h.knots.length
  have hpb_sorted : StrictlyPosSorted (pullbackKnots h g.knots) := by
    change ChainLt Dyad.zero (pullbackKnots h g.knots)
    rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted
  have hex := length_mergeKnots_exact h.sorted h.nonzero hpb_sorted (pullbackKnots_nonzero h g.nonzero)
  have hlen : (pullbackKnots h g.knots).length = g.knots.length := List.length_map ..
  rw [hlen] at hex; omega

theorem B_comp_le (g h : PAHomeo) : B (g.comp h) ≤ B g + B h := by
  have := B_comp_exact g h; omega

theorem B_inv (g : PAHomeo) : B g.inv = B g := List.length_map ..
theorem B_id : B PAHomeo.id = 0 := rfl

theorem B_lift_le (m : Nat) (g : PAHomeo) : B (g.lift m) ≤ B g + 1 := by
  cases m with
  | zero => simp [PAHomeo.lift, B]
  | succ k =>
    unfold B PAHomeo.lift
    by_cases h0 : g.a0 = 0
    · simp only [h0, dite_true, shiftKnots, List.length_map]; omega
    · simp only [h0, dite_false, shiftKnots, List.length_cons, List.length_map]; omega

theorem B_lift_eq_of_a0_zero (m : Nat) {g : PAHomeo} (h0 : g.a0 = 0) : B (g.lift m) = B g := by
  cases m with
  | zero => rfl
  | succ k => unfold B PAHomeo.lift; simp only [h0, dite_true, shiftKnots, List.length_map]

theorem B_pow_le (g : PAHomeo) (k : Nat) : B (g.pow k) ≤ k * B g := by
  induction k with
  | zero => simp [PAHomeo.pow_zero, B_id]
  | succ k ih =>
    rw [PAHomeo.pow_succ, Nat.succ_mul]
    have h := B_comp_le g (g.pow k); omega

theorem B_conj_le (g h : PAHomeo) : B (g.conj h) ≤ 2 * B g + B h := by
  unfold PAHomeo.conj
  have h1 := B_comp_le g (h.comp g.inv)
  have h2 := B_comp_le h g.inv
  rw [B_inv] at h2; omega

/-- Unconditional `R_cm = 0` (`36B`): `P(g ∘ h) + 1 ≤ P(g) + P(h)` for ALL `g, h ∈ F_{ℝ₊}`. -/
theorem P_comp_subadd (g h : PAHomeo) : P (g.comp h) + 1 ≤ P g + P h := by
  unfold P; have := B_comp_exact g h; omega

theorem P_id : P PAHomeo.id = 1 := rfl
theorem P_pos (g : PAHomeo) : 1 ≤ P g := by unfold P; omega
theorem P_inv (g : PAHomeo) : P g.inv = P g := by unfold P; rw [B_inv]
theorem P_lift_le (m : Nat) (g : PAHomeo) : P (g.lift m) ≤ P g + 1 := by
  unfold P; have := B_lift_le m g; omega
theorem P_pow_le (g : PAHomeo) (k : Nat) : P (g.pow k) ≤ k * B g + 1 := by
  unfold P; have := B_pow_le g k; omega
theorem P_conj_le (g h : PAHomeo) : P (g.conj h) + 2 ≤ 2 * P g + P h := by
  unfold P; have := B_conj_le g h; omega

/-! ============================================================================
    PART 2 — Exact Dyadic Support-Interval Algebra (`lo_dy`, `hi_dy`, `SuppBox`)
    ============================================================================ -/

/-- Exact canonical left support endpoint `lo_dy(g) ∈ Dyad_{≥ 0}`:
    - `0` if `a_0(g) ≠ 0` (since `g(x) = 2^{a_0} x ≠ x` near `0⁺`) or `g = id`,
    - the first breakpoint `x_1 > 0` if `a_0(g) = 0` and `g ≠ id` (since `g(x) = x` on `[0, x_1]`). -/
def PAHomeo.loDy (g : PAHomeo) : Dyad :=
  if g.a0 ≠ 0 then Dyad.zero
  else match g.knots with
    | [] => Dyad.zero
    | (x1, _) :: _ => x1

/-- Exact canonical right support endpoint `hi_dy(g) := maxKnot(g) ∈ Dyad_{≥ 0}`:
    `g(x) = x + tailShift(g)` for all `x ≥ hi_dy(g)`. -/
def PAHomeo.hiDy (g : PAHomeo) : Dyad := g.maxKnot

theorem PAHomeo.loDy_nonneg (g : PAHomeo) : Dyad.zero ≤ g.loDy := by
  unfold PAHomeo.loDy
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos ha]; exact Dyad.le_refl Dyad.zero
  · rw [if_neg ha]
    cases hk : g.knots with
    | nil => exact Dyad.le_refl Dyad.zero
    | cons p rest =>
      have hs := g.sorted; rw [hk] at hs
      exact Dyad.le_of_lt hs.1

theorem PAHomeo.hiDy_nonneg (g : PAHomeo) : Dyad.zero ≤ g.hiDy := g.maxKnot_nonneg

theorem PAHomeo.loDy_le_hiDy (g : PAHomeo) : g.loDy ≤ g.hiDy := by
  unfold PAHomeo.loDy PAHomeo.hiDy
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos ha]; exact g.maxKnot_nonneg
  · rw [if_neg ha]
    cases hk : g.knots with
    | nil => exact g.maxKnot_nonneg
    | cons p rest =>
      have hmem : p ∈ g.knots := by rw [hk]; exact List.mem_cons_self ..
      exact g.knot_le_maxKnot hmem

theorem PAHomeo.loDy_le_knot (g : PAHomeo) {p : Dyad × Int} (hp : p ∈ g.knots) :
    g.loDy ≤ p.1 := by
  unfold PAHomeo.loDy
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos ha]; exact Dyad.le_of_lt (g.sorted.mem_gt hp)
  · rw [if_neg ha]
    cases hk : g.knots with
    | nil => rw [hk] at hp; cases hp
    | cons q rest =>
      have hs := g.sorted; rw [hk] at hs hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact Dyad.le_refl _
      · exact Dyad.le_of_lt (ChainLt.mem_gt hs.2 htl)

theorem PAHomeo.eval_eq_self_of_le_loDy (g : PAHomeo) {x : Dyad}
    (hx0 : Dyad.zero ≤ x) (hxlo : x ≤ g.loDy) : g.eval x = x := by
  unfold PAHomeo.loDy at hxlo
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos ha] at hxlo
    have hxeq : x = Dyad.zero := Dyad.le_antisymm hxlo hx0
    subst hxeq; exact g.eval_zero
  · rw [if_neg ha] at hxlo
    have ha0 : g.a0 = 0 := by omega
    have hno : ∀ p ∈ g.knots, p.1 ≤ Dyad.zero ∨ x ≤ p.1 := by
      intro p hp
      cases hk : g.knots with
      | nil => rw [hk] at hp; cases hp
      | cons q rest =>
        rw [hk] at hxlo hp
        have hs := g.sorted; rw [hk] at hs
        rcases List.mem_cons.mp hp with rfl | htl
        · exact Or.inr hxlo
        · exact Or.inr (Dyad.le_trans hxlo (Dyad.le_of_lt (ChainLt.mem_gt hs.2 htl)))
    have haff := g.eval_interval_affine hx0 hno
    rw [g.eval_zero, g.rSlope_zero, ha0, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add] at haff
    exact haff

theorem PAHomeo.eval_tail_hiDy (g : PAHomeo) {x : Dyad} (hx : g.hiDy ≤ x) :
    g.eval x = x + g.tailShift := g.eval_tail hx

theorem PAHomeo.rSlope_eq_zero_of_lt_loDy (g : PAHomeo) {x : Dyad}
    (hx0 : Dyad.zero ≤ x) (hxlo : x < g.loDy) : g.rSlope x = 0 := by
  unfold PAHomeo.loDy at hxlo
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos ha] at hxlo
    exact False.elim (Dyad.lt_irrefl Dyad.zero (Dyad.lt_of_le_of_lt hx0 hxlo))
  · rw [if_neg ha] at hxlo
    have ha0 : g.a0 = 0 := by omega
    cases hk : g.knots with
    | nil =>
      rw [hk] at hxlo
      exact False.elim (Dyad.lt_irrefl Dyad.zero (Dyad.lt_of_le_of_lt hx0 hxlo))
    | cons q rest =>
      rw [hk] at hxlo
      have hs := g.sorted; rw [hk] at hs
      have hgt : sumJumpsGt g.knots x = sumJumps g.knots := by
        rw [hk]
        have hch : ChainLt x (q :: rest) := ⟨hxlo, hs.2⟩
        exact sumJumpsGt_of_le_lo hch (Dyad.le_refl x)
      unfold PAHomeo.rSlope
      unfold PAHomeo.a0 at ha0
      rw [hgt]; omega

theorem PAHomeo.rSlope_eq_zero_of_ge_hiDy (g : PAHomeo) {x : Dyad}
    (hx : g.hiDy ≤ x) : g.rSlope x = 0 := by
  unfold PAHomeo.rSlope
  have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, p.1 ≤ x) → sumJumpsGt ks x = 0 := by
    intro ks hks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      have hng : ¬ (x < xk) := Dyad.not_lt.mpr (hks (xk, jk) (List.mem_cons_self ..))
      simp only [sumJumpsGt, hng, ite_false, Int.zero_add]
      exact ih (fun r hr => hks r (List.mem_cons_of_mem _ hr))
  have hle : ∀ p ∈ g.knots, p.1 ≤ x := fun p hp => Dyad.le_trans (g.knot_le_maxKnot hp) hx
  rw [haux g.knots hle]; rfl

theorem PAHomeo.lSlope_eq_zero_of_le_loDy (g : PAHomeo) {x : Dyad}
    (hx0 : Dyad.zero < x) (hxlo : x ≤ g.loDy) : g.lSlope x = 0 := by
  unfold PAHomeo.loDy at hxlo
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos ha] at hxlo
    exact False.elim (Dyad.lt_irrefl Dyad.zero (Dyad.lt_of_lt_of_le hx0 hxlo))
  · rw [if_neg ha] at hxlo
    have ha0 : g.a0 = 0 := by omega
    have hno : ∀ p ∈ g.knots, p.1 ≤ Dyad.zero ∨ x ≤ p.1 := by
      intro p hp
      cases hk : g.knots with
      | nil => rw [hk] at hp; cases hp
      | cons q rest =>
        rw [hk] at hxlo hp
        have hs := g.sorted; rw [hk] at hs
        rcases List.mem_cons.mp hp with rfl | htl
        · exact Or.inr hxlo
        · exact Or.inr (Dyad.le_trans hxlo (Dyad.le_of_lt (ChainLt.mem_gt hs.2 htl)))
    rw [← g.rSlope_eq_lSlope_no_knot hx0 hno, g.rSlope_zero, ha0]

theorem PAHomeo.lSlope_eq_zero_of_gt_hiDy (g : PAHomeo) {x : Dyad}
    (hx : g.hiDy < x) : g.lSlope x = 0 := by
  have hno : ∀ p ∈ g.knots, p.1 ≤ g.hiDy ∨ x ≤ p.1 :=
    fun p hp => Or.inl (g.knot_le_maxKnot hp)
  rw [← g.rSlope_eq_lSlope_no_knot hx hno, g.rSlope_eq_zero_of_ge_hiDy (Dyad.le_refl g.hiDy)]

theorem PAHomeo.J_eq_zero_of_lt_loDy (g : PAHomeo) {x : Dyad} (hx : x < g.loDy) : J g x = 0 := by
  rw [J_eq_lookup]
  by_cases h0 : lookupKnot g.knots x = 0
  · exact h0
  · have hmem := mem_of_lookupKnot_ne_zero h0
    have hle := g.loDy_le_knot hmem
    exact False.elim (Dyad.lt_irrefl x (Dyad.lt_of_lt_of_le hx hle))

theorem PAHomeo.J_eq_zero_of_gt_hiDy (g : PAHomeo) {x : Dyad} (hx : g.hiDy < x) : J g x = 0 := by
  rw [J_eq_lookup]
  by_cases h0 : lookupKnot g.knots x = 0
  · exact h0
  · have hmem := mem_of_lookupKnot_ne_zero h0
    have hle := g.knot_le_maxKnot hmem
    exact False.elim (Dyad.lt_irrefl x (Dyad.lt_of_le_of_lt hle hx))

theorem PAHomeo.loDy_inv (g : PAHomeo) : g.inv.loDy = g.loDy := by
  unfold PAHomeo.loDy
  have ha_iff : g.inv.a0 ≠ 0 ↔ g.a0 ≠ 0 := by rw [g.a0_inv]; omega
  by_cases ha : g.a0 ≠ 0
  · rw [if_pos (ha_iff.mpr ha), if_pos ha]
  · rw [if_neg (fun h => ha (ha_iff.mp h)), if_neg ha]
    have ha0 : g.a0 = 0 := by omega
    cases hk : g.knots with
    | nil =>
      change (match invKnots g g.knots with | [] => Dyad.zero | (x1, _) :: _ => x1) = Dyad.zero
      rw [hk]; rfl
    | cons p rest =>
      rcases p with ⟨x1, j1⟩
      change (match invKnots g g.knots with | [] => Dyad.zero | (x1', _) :: _ => x1') = x1
      rw [hk]; simp only [invKnots, List.map_cons]
      have hlo : g.loDy = x1 := by
        unfold PAHomeo.loDy; rw [if_neg ha, hk]
      have hx1pos : Dyad.zero ≤ x1 := by
        have hs := g.sorted; rw [hk] at hs; exact Dyad.le_of_lt hs.1
      exact g.eval_eq_self_of_le_loDy hx1pos (by rw [hlo]; exact Dyad.le_refl x1)

theorem PAHomeo.hiDy_inv (g : PAHomeo) : g.inv.hiDy = g.hiDy + g.tailShift := by
  cases hk : g.knots with
  | nil =>
    have hid : g = PAHomeo.id := PAHomeo.ext hk
    subst hid; decide
  | cons p rest =>
    have hne : g.knots ≠ [] := by rw [hk]; intro h; cases h
    obtain ⟨j, hj⟩ := tailAnchorFrom_fst_mem_of_ne_nil Dyad.zero Dyad.zero g.a0 g.knots hne
    have hinv_mem : (g.eval g.hiDy, -j) ∈ g.inv.knots :=
      List.mem_map.mpr ⟨(g.hiDy, j), hj, rfl⟩
    have hge : g.eval g.hiDy ≤ g.inv.hiDy := g.inv.knot_le_maxKnot hinv_mem
    have hle : g.inv.hiDy ≤ g.eval g.hiDy := by
      have hne_inv : g.inv.knots ≠ [] := by
        intro hnil; rw [hnil] at hinv_mem; cases hinv_mem
      obtain ⟨j', hj'⟩ := tailAnchorFrom_fst_mem_of_ne_nil Dyad.zero Dyad.zero g.inv.a0 g.inv.knots hne_inv
      rcases List.mem_map.mp hj' with ⟨q, hq, hqeq⟩
      have hfst : g.eval q.1 = g.inv.hiDy := congrArg Prod.fst hqeq
      rw [← hfst]
      exact g.eval_mono (g.knot_le_maxKnot hq)
    have heq : g.inv.hiDy = g.eval g.hiDy := Dyad.le_antisymm hle hge
    rw [heq, g.eval_tail_hiDy (Dyad.le_refl g.hiDy)]

/-! ### Sound Dyadic Support-Interval Summaries `SuppBox` (`[lo_dy, hi_dy)` + `sh`) -/

/-- Sound dyadic support-interval + tail-shift summary `[lo, hi)` with tail shift `sh`
    matching `36E`'s exact sub-slot metadata specification:
    - `0 ≤ lo ≤ hi`,
    - `g(x) = x` identically on `[0, lo]`,
    - `g(x) = x + sh` identically on `[hi, ∞)` (hence `g(x) = x` on `[hi, ∞)` when `sh = 0`). -/
structure SuppBox where
  lo : Dyad
  hi : Dyad
  sh : Dyad
  lo_nonneg : Dyad.zero ≤ lo
  lo_le_hi : lo ≤ hi

def SuppBox.Sound (b : SuppBox) (g : PAHomeo) : Prop :=
  g.tailShift = b.sh ∧
  (∀ x : Dyad, Dyad.zero ≤ x → x ≤ b.lo → g.eval x = x) ∧
  (∀ x : Dyad, b.hi ≤ x → g.eval x = x + b.sh)

/-- Exact canonical support box of `g ∈ F_{ℝ₊}`: `[lo_dy(g), hi_dy(g))` with `sh = tailShift(g)`. -/
def PAHomeo.exactSuppBox (g : PAHomeo) : SuppBox :=
  ⟨g.loDy, g.hiDy, g.tailShift, g.loDy_nonneg, g.loDy_le_hiDy⟩

theorem PAHomeo.exactSuppBox_sound (g : PAHomeo) : g.exactSuppBox.Sound g :=
  ⟨rfl, fun _ hx0 hxlo => g.eval_eq_self_of_le_loDy hx0 hxlo,
        fun _ hxhi => g.eval_tail_hiDy hxhi⟩

/-- Helper: if `g(x) = x + c` on `[a, b]` (`a < b`), then `g.rSlope a = 0` and `g.lSlope b = 0`. -/
theorem PAHomeo.rSlope_zero_of_add_const_right (g : PAHomeo) {a b c : Dyad} (hab : a < b)
    (h : ∀ x, a ≤ x → x ≤ b → g.eval x = x + c) : g.rSlope a = 0 := by
  obtain ⟨δ, hδpos, hrg⟩ := g.eval_right_deriv a
  let δ' := Dyad.min δ (b - a)
  have hδ'pos : Dyad.zero < δ' := by
    unfold δ' Dyad.min
    have hba : Dyad.zero < b - a := (Dyad.sub_pos_iff a b).mpr hab
    by_cases hc : δ ≤ b - a <;> simp [hc, hδpos, hba]
  let t := a + δ'
  have hat : a ≤ t := by
    have h1 := Dyad.add_le_add_left a (Dyad.le_of_lt hδ'pos); rw [Dyad.add_zero] at h1; exact h1
  have htb : t ≤ b := by
    have h1 := Dyad.add_le_add_left a (Dyad.min_le_right δ (b - a))
    rw [Dyad.add_sub_cancel] at h1; exact h1
  have htd : t ≤ a + δ := Dyad.add_le_add_left a (Dyad.min_le_left δ (b - a))
  have h1 := hrg t hat htd
  have h2 := h t hat htb
  have h3 := h a (Dyad.le_refl a) (Dyad.le_of_lt hab)
  rw [h2, h3] at h1
  have h4 : (a + c) + Dyad.mulPow2 (g.rSlope a) (t - a) = (a + c) + Dyad.mulPow2 0 (t - a) := by
    rw [← h1, Dyad.mulPow2_zero_exp, Dyad.add_comm a c, Dyad.add_assoc c a (t - a),
        Dyad.add_sub_cancel, Dyad.add_comm]
  have h5 := Dyad.add_left_cancel h4
  rw [Dyad.add_sub_cancel_left a δ'] at h5
  exact Dyad.mulPow2_exp_inj hδ'pos h5

theorem PAHomeo.lSlope_zero_of_add_const_left (g : PAHomeo) {a b c : Dyad}
    (ha0 : Dyad.zero ≤ a) (hab : a < b)
    (h : ∀ x, a ≤ x → x ≤ b → g.eval x = x + c) : g.lSlope b = 0 := by
  have hb0 : Dyad.zero < b := Dyad.lt_of_le_of_lt ha0 hab
  obtain ⟨δ, hδpos, _, hlg⟩ := g.eval_left_deriv hb0
  let δ' := Dyad.min δ (b - a)
  have hδ'pos : Dyad.zero < δ' := by
    unfold δ' Dyad.min
    have hba : Dyad.zero < b - a := (Dyad.sub_pos_iff a b).mpr hab
    by_cases hc : δ ≤ b - a <;> simp [hc, hδpos, hba]
  let t := b - δ'
  have htb : t ≤ b := by
    have h1 := Dyad.add_le_add_left b (show -δ' ≤ Dyad.zero by
      have h2 := Dyad.add_le_add_right (-δ') (Dyad.le_of_lt hδ'pos)
      rw [Dyad.zero_add, Dyad.add_neg_self] at h2; exact h2)
    rw [Dyad.add_zero] at h1; exact h1
  have hat : a ≤ t := by
    have hle : δ' ≤ b - a := Dyad.min_le_right δ (b - a)
    have h1 := Dyad.add_le_add_left a hle
    rw [Dyad.add_sub_cancel] at h1
    have h2 := Dyad.add_le_add_right (-δ') h1
    rw [Dyad.add_assoc a δ' (-δ'), Dyad.add_neg_self, Dyad.add_zero, ← Dyad.sub_eq_add_neg] at h2
    exact h2
  have hdt : b - δ ≤ t := by
    have hle : δ' ≤ δ := Dyad.min_le_left δ (b - a)
    have hneg : -δ ≤ -δ' := by
      have h1 := Dyad.add_le_add_right (-δ') (Dyad.add_le_add_left (-δ) hle)
      rw [Dyad.add_assoc (-δ) δ' (-δ'), Dyad.add_neg_self, Dyad.add_zero,
          Dyad.neg_add_self, Dyad.zero_add] at h1; exact h1
    exact Dyad.add_le_add_left b hneg
  have h1 := hlg t hdt htb
  have h2 := h t hat htb
  have h3 := h b (Dyad.le_of_lt hab) (Dyad.le_refl b)
  rw [h2, h3] at h1
  have h4 : (t + c) + Dyad.mulPow2 (g.lSlope b) (b - t) = (t + c) + Dyad.mulPow2 0 (b - t) := by
    rw [← h1, Dyad.mulPow2_zero_exp, Dyad.add_comm t c, Dyad.add_assoc c t (b - t),
        Dyad.add_sub_cancel, Dyad.add_comm]
  have h5 := Dyad.add_left_cancel h4
  have hbt : b - t = δ' := by
    simp only [t]; rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
  rw [hbt] at h5
  exact Dyad.mulPow2_exp_inj hδ'pos h5

/-- **Exact Minimality Theorem (`exactSuppBox_minimal`)**:
    For EVERY non-identity `g ≠ id`, `g.exactSuppBox` is the UNIQUE tightest sound `SuppBox`:
    every sound `b` satisfies `b.lo ≤ g.loDy`, `g.hiDy ≤ b.hi`, and `b.sh = g.tailShift`! -/
theorem PAHomeo.exactSuppBox_minimal {g : PAHomeo} (hne : g ≠ PAHomeo.id)
    {b : SuppBox} (hb : b.Sound g) :
    b.lo ≤ g.loDy ∧ g.hiDy ≤ b.hi ∧ b.sh = g.tailShift := by
  refine ⟨?_, ?_, hb.1.symm⟩
  · -- Prove `b.lo ≤ g.loDy` by contradiction
    by_cases hle : b.lo ≤ g.loDy
    · exact hle
    · have hgt : g.loDy < b.lo := Dyad.not_le.mp hle
      have hr0 : g.rSlope g.loDy = 0 :=
        g.rSlope_zero_of_add_const_right (c := Dyad.zero) hgt (fun x hx1 hx2 => by
          rw [Dyad.add_zero]
          exact hb.2.1 x (Dyad.le_trans g.loDy_nonneg hx1) hx2)
      unfold PAHomeo.loDy at hgt hr0
      by_cases ha : g.a0 ≠ 0
      · rw [if_pos ha] at hr0; rw [g.rSlope_zero] at hr0; exact False.elim (ha hr0)
      · rw [if_neg ha] at hgt hr0
        cases hk : g.knots with
        | nil => exact False.elim (hne (PAHomeo.ext hk))
        | cons p rest =>
          rcases p with ⟨x1, j1⟩
          rw [hk] at hr0
          have hs := g.sorted; have hnz := g.nonzero
          rw [hk] at hs hnz
          have hl0 : g.lSlope x1 = 0 := by
            have hlo_eq : g.loDy = x1 := by unfold PAHomeo.loDy; rw [if_neg ha, hk]
            exact g.lSlope_eq_zero_of_le_loDy hs.1 (by rw [hlo_eq]; exact Dyad.le_refl x1)
          have hJ : J g x1 = j1 := by
            rw [J_eq_lookup, hk]; simp [lookupKnot]
          unfold J at hJ
          rw [hr0, hl0] at hJ
          exact False.elim (hnz.1 (by omega))
  · -- Prove `g.hiDy ≤ b.hi` by contradiction
    by_cases hle : g.hiDy ≤ b.hi
    · exact hle
    · have hgt : b.hi < g.hiDy := Dyad.not_le.mp hle
      have hne_k : g.knots ≠ [] := by
        intro hnil; exact hne (PAHomeo.ext hnil)
      obtain ⟨j, hj⟩ := tailAnchorFrom_fst_mem_of_ne_nil Dyad.zero Dyad.zero g.a0 g.knots hne_k
      have hj_nz : j ≠ 0 := g.nonzero.mem_ne_zero hj
      have hJ_eq : J g g.hiDy = j := by
        rw [J_eq_lookup]; exact lookupKnot_mem g.sorted hj
      have hr0 : g.rSlope g.hiDy = 0 := g.rSlope_eq_zero_of_ge_hiDy (Dyad.le_refl g.hiDy)
      have hl0 : g.lSlope g.hiDy = 0 :=
        g.lSlope_zero_of_add_const_left (c := b.sh) (Dyad.le_trans b.lo_nonneg b.lo_le_hi) hgt
          (fun x hx1 _ => hb.2.2 x hx1)
      unfold J at hJ_eq; rw [hr0, hl0] at hJ_eq
      exact False.elim (hj_nz (by omega))

/-! ### Exact `O(1)` Composition Laws for `SuppBox` (`Id`, `Inv`, `Cat`, `Lift`, `Pow`, `Conj`) -/

def SuppBox.id : SuppBox :=
  ⟨Dyad.zero, Dyad.zero, Dyad.zero, Dyad.le_refl _, Dyad.le_refl _⟩

theorem SuppBox.id_sound : SuppBox.id.Sound PAHomeo.id := by
  refine ⟨PAHomeo.tailShift_id, fun x _ _ => PAHomeo.eval_id x,
          fun x _ => by rw [PAHomeo.eval_id, SuppBox.id, Dyad.add_zero]⟩

/-- Exact `O(1)` inverse support box: `[lo, max(lo, hi + sh))` with tail shift `-sh`.
    When `b.Sound g`, `lo ≤ hi + sh` holds automatically so `hi' = hi + sh`. -/
def SuppBox.inv (b : SuppBox) : SuppBox :=
  ⟨b.lo, Dyad.max b.lo (b.hi + b.sh), -b.sh, b.lo_nonneg, Dyad.le_max_left _ _⟩

theorem SuppBox.inv_sound {b : SuppBox} {g : PAHomeo} (hb : b.Sound g) :
    (SuppBox.inv b).Sound g.inv := by
  refine ⟨by rw [PAHomeo.tailShift_inv, hb.1]; rfl, ?_, ?_⟩
  · intro x hx0 hxlo
    have hgx : g.eval x = x := hb.2.1 x hx0 hxlo
    have h1 := congrArg g.inv.eval hgx
    rw [g.inv_eval_cancel] at h1; exact h1.symm
  · intro x hxhi
    have hge : b.hi + b.sh ≤ x := Dyad.le_trans (Dyad.le_max_right b.lo (b.hi + b.sh)) hxhi
    have hsub : b.hi ≤ x + (-b.sh) := by
      have h1 := Dyad.add_le_add_right (-b.sh) hge
      rw [Dyad.add_assoc b.hi b.sh (-b.sh), Dyad.add_neg_self, Dyad.add_zero] at h1; exact h1
    have hgx := hb.2.2 (x + (-b.sh)) hsub
    rw [Dyad.add_assoc x (-b.sh) b.sh, Dyad.neg_add_self, Dyad.add_zero] at hgx
    have h1 := congrArg g.inv.eval hgx
    rw [g.inv_eval_cancel] at h1; exact h1.symm

theorem SuppBox.inv_hi_exact {b : SuppBox} {g : PAHomeo} (hb : b.Sound g) :
    (SuppBox.inv b).hi = b.hi + b.sh := by
  unfold SuppBox.inv; dsimp only
  apply Dyad.max_eq_right_of_le
  have h1 : g.eval b.lo ≤ g.eval b.hi := g.eval_mono b.lo_le_hi
  rw [hb.2.1 b.lo b.lo_nonneg (Dyad.le_refl b.lo), hb.2.2 b.hi (Dyad.le_refl b.hi)] at h1
  exact h1

/-- Exact `O(1)` functional composition support box for `g ∘ h`:
    `lo = min(lo_g, lo_h)`, `hi = max(hi_h, hi_g - sh_h)`, `sh = sh_g + sh_h`. -/
def SuppBox.comp (bg bh : SuppBox) : SuppBox :=
  ⟨Dyad.min bg.lo bh.lo,
   Dyad.max bh.hi (bg.hi - bh.sh),
   bg.sh + bh.sh,
   Dyad.le_min bg.lo_nonneg bh.lo_nonneg,
   Dyad.le_trans (Dyad.min_le_right bg.lo bh.lo) (Dyad.le_trans bh.lo_le_hi (Dyad.le_max_left _ _))⟩

theorem SuppBox.comp_sound {bg bh : SuppBox} {g h : PAHomeo}
    (hg : bg.Sound g) (hh : bh.Sound h) :
    (SuppBox.comp bg bh).Sound (g.comp h) := by
  refine ⟨by rw [PAHomeo.tailShift_comp, hg.1, hh.1]; rfl, ?_, ?_⟩
  · intro x hx0 hxlo
    rw [PAHomeo.comp_eval]
    have hhx : h.eval x = x := hh.2.1 x hx0 (Dyad.le_trans hxlo (Dyad.min_le_right _ _))
    rw [hhx]
    exact hg.2.1 x hx0 (Dyad.le_trans hxlo (Dyad.min_le_left _ _))
  · intro x hxhi
    rw [PAHomeo.comp_eval]
    have hxh : bh.hi ≤ x := Dyad.le_trans (Dyad.le_max_left _ _) hxhi
    have hhx : h.eval x = x + bh.sh := hh.2.2 x hxh
    have hxg : bg.hi ≤ h.eval x := by
      rw [hhx]
      have h1 := Dyad.add_le_add_right bh.sh (Dyad.le_trans (Dyad.le_max_right _ _) hxhi)
      rw [Dyad.add_comm (bg.hi - bh.sh) bh.sh, Dyad.add_sub_cancel] at h1; exact h1
    rw [hg.2.2 (h.eval x) hxg, hhx, Dyad.add_assoc, Dyad.add_comm bh.sh bg.sh]; rfl

/-- Exact `O(1)` diagrammatic composition support box for `u₁ · u₂ = u₂ ∘ u₁`. -/
def SuppBox.diagComp (b₁ b₂ : SuppBox) : SuppBox := SuppBox.comp b₂ b₁

theorem SuppBox.diagComp_sound {b₁ b₂ : SuppBox} {u₁ u₂ : PAHomeo}
    (h1 : b₁.Sound u₁) (h2 : b₂.Sound u₂) :
    (SuppBox.diagComp b₁ b₂).Sound (u₁.diagComp u₂) :=
  SuppBox.comp_sound h2 h1

/-- Exact `O(1)` Thompson-shift support box for `g.lift m`: `[m + lo, m + hi)` with same `sh`. -/
def SuppBox.lift (m : Nat) (b : SuppBox) : SuppBox :=
  ⟨Dyad.ofNat m + b.lo, Dyad.ofNat m + b.hi, b.sh,
   by have h0m : Dyad.zero ≤ Dyad.ofNat m := (Dyad.ofNat_le_iff 0 m).mpr (Nat.zero_le m)
      have h1 := Dyad.add_le_add_left (Dyad.ofNat m) b.lo_nonneg
      rw [Dyad.add_zero] at h1; exact Dyad.le_trans h0m h1,
   Dyad.add_le_add_left (Dyad.ofNat m) b.lo_le_hi⟩

theorem SuppBox.lift_sound (m : Nat) {b : SuppBox} {g : PAHomeo} (hb : b.Sound g) :
    (SuppBox.lift m b).Sound (g.lift m) := by
  refine ⟨by rw [PAHomeo.tailShift_lift, hb.1]; rfl, ?_, ?_⟩
  · intro x hx0 hxlo
    dsimp only [SuppBox.lift] at hxlo
    rw [g.lift_eval m hx0]
    by_cases hxm : x ≤ Dyad.ofNat m
    · rw [if_pos hxm]
    · rw [if_neg hxm]
      have hmx : Dyad.ofNat m < x := Dyad.not_le.mp hxm
      have hsub0 : Dyad.zero ≤ x - Dyad.ofNat m := (Dyad.sub_nonneg_iff _ _).mpr (Dyad.le_of_lt hmx)
      have hsublo : x - Dyad.ofNat m ≤ b.lo := by
        have h1 := Dyad.add_le_add_right (-Dyad.ofNat m) hxlo
        rw [Dyad.add_comm (Dyad.ofNat m) b.lo, Dyad.add_assoc, Dyad.add_neg_self,
            Dyad.add_zero, ← Dyad.sub_eq_add_neg] at h1; exact h1
      rw [hb.2.1 (x - Dyad.ofNat m) hsub0 hsublo, Dyad.add_sub_cancel]
  · intro x hxhi
    dsimp only [SuppBox.lift] at hxhi ⊢
    have h0m : Dyad.zero ≤ Dyad.ofNat m := (Dyad.ofNat_le_iff 0 m).mpr (Nat.zero_le m)
    have h0hi : Dyad.zero ≤ b.hi := Dyad.le_trans b.lo_nonneg b.lo_le_hi
    have hmhi : Dyad.ofNat m ≤ Dyad.ofNat m + b.hi := by
      have h1 := Dyad.add_le_add_left (Dyad.ofNat m) h0hi; rw [Dyad.add_zero] at h1; exact h1
    have hx0 : Dyad.zero ≤ x := Dyad.le_trans h0m (Dyad.le_trans hmhi hxhi)
    rw [g.lift_eval m hx0]
    by_cases hxm : x ≤ Dyad.ofNat m
    · rw [if_pos hxm]
      have hxe : x = Dyad.ofNat m := Dyad.le_antisymm hxm (Dyad.le_trans hmhi hxhi)
      have hbhi0 : b.hi ≤ Dyad.zero := by
        have h1 : Dyad.ofNat m + b.hi ≤ Dyad.ofNat m + Dyad.zero := by
          calc Dyad.ofNat m + b.hi ≤ x := hxhi
               _ = Dyad.ofNat m := hxe
               _ = Dyad.ofNat m + Dyad.zero := (Dyad.add_zero _).symm
        have h2 := Dyad.add_le_add_left (-Dyad.ofNat m) h1
        rw [← Dyad.add_assoc, ← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add, Dyad.zero_add] at h2
        exact h2
      have h0g := hb.2.2 Dyad.zero hbhi0
      rw [g.eval_zero, Dyad.zero_add] at h0g
      rw [← h0g, Dyad.add_zero]
    · rw [if_neg hxm]
      have hsubhi : b.hi ≤ x - Dyad.ofNat m := by
        have h1 := Dyad.add_le_add_right (-Dyad.ofNat m) hxhi
        rw [Dyad.add_comm (Dyad.ofNat m) b.hi, Dyad.add_assoc, Dyad.add_neg_self,
            Dyad.add_zero, ← Dyad.sub_eq_add_neg] at h1; exact h1
      rw [hb.2.2 (x - Dyad.ofNat m) hsubhi, ← Dyad.add_assoc, Dyad.add_sub_cancel]

/-- Exact `O(1)` power support box for `g.pow k`:
    - `k = 0`: `SuppBox.id`,
    - `k ≥ 1`, `sh ≥ 0`: `[lo, hi)` with `sh' = k · sh` (support interval does NOT grow!),
    - `k ≥ 1`, `sh < 0`: `[lo, hi - (k - 1) · sh)` with `sh' = k · sh`. -/
def SuppBox.pow (k : Nat) (b : SuppBox) : SuppBox :=
  match k with
  | 0 => SuppBox.id
  | k' + 1 =>
    ⟨b.lo,
     if Dyad.zero ≤ b.sh then b.hi else b.hi - Dyad.mulNat k' b.sh,
     Dyad.mulNat (k' + 1) b.sh,
     b.lo_nonneg,
     by by_cases hs : Dyad.zero ≤ b.sh
        · rw [if_pos hs]; exact b.lo_le_hi
        · rw [if_neg hs]
          have hneg : b.sh ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hs)
          have hmn : Dyad.mulNat k' b.sh ≤ Dyad.zero := Dyad.mulNat_nonpos hneg k'
          have h0 : Dyad.zero ≤ - Dyad.mulNat k' b.sh := by
            have h1 := Dyad.add_le_add_right (-Dyad.mulNat k' b.sh) hmn
            rw [Dyad.add_neg_self, Dyad.zero_add] at h1; exact h1
          have h2 := Dyad.add_le_add_left b.hi h0
          rw [Dyad.add_zero, ← Dyad.sub_eq_add_neg] at h2
          exact Dyad.le_trans b.lo_le_hi h2⟩

theorem SuppBox.pow_of_sh_zero {b : SuppBox} (hsh : b.sh = Dyad.zero) (k : Nat) :
    (SuppBox.pow (k + 1) b).lo = b.lo ∧
    (SuppBox.pow (k + 1) b).hi = b.hi ∧
    (SuppBox.pow (k + 1) b).sh = Dyad.zero := by
  simp [SuppBox.pow, hsh, Dyad.le_refl, Dyad.mulNat_zero_val]

theorem SuppBox.pow_sound (k : Nat) {b : SuppBox} {g : PAHomeo} (hb : b.Sound g) :
    (SuppBox.pow k b).Sound (g.pow k) := by
  cases k with
  | zero => exact SuppBox.id_sound
  | succ k' =>
    refine ⟨by rw [PAHomeo.tailShift_pow, hb.1]; rfl, ?_, ?_⟩
    · intro x hx0 hxlo
      have hind : ∀ n : Nat, (g.pow n).eval x = x := by
        intro n; induction n with
        | zero => exact PAHomeo.eval_id x
        | succ n ih => rw [PAHomeo.pow_succ, PAHomeo.comp_eval, ih, hb.2.1 x hx0 hxlo]
      exact hind (k' + 1)
    · intro x hxhi
      dsimp only [SuppBox.pow] at hxhi ⊢
      by_cases hs : Dyad.zero ≤ b.sh
      · rw [if_pos hs] at hxhi
        have hind : ∀ n : Nat, (g.pow n).eval x = x + Dyad.mulNat n b.sh := by
          intro n; induction n with
          | zero => rw [PAHomeo.pow_zero, PAHomeo.eval_id, Dyad.mulNat_zero, Dyad.add_zero]
          | succ n ih =>
            rw [PAHomeo.pow_succ, PAHomeo.comp_eval, ih]
            have hge : b.hi ≤ x + Dyad.mulNat n b.sh := by
              have h1 := Dyad.add_le_add_left x (Dyad.mulNat_nonneg hs n)
              rw [Dyad.add_zero] at h1; exact Dyad.le_trans hxhi h1
            rw [hb.2.2 _ hge, Dyad.add_assoc, Dyad.mulNat_succ]
        exact hind (k' + 1)
      · rw [if_neg hs] at hxhi
        have hneg : b.sh ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hs)
        have hstep_le : ∀ n : Nat, n ≤ k' → b.hi ≤ x + Dyad.mulNat n b.sh := by
          intro n hn
          have hdiff_aux : ∀ d : Nat, Dyad.mulNat (n + d) b.sh ≤ Dyad.mulNat n b.sh := by
            intro d
            induction d with
            | zero => exact Dyad.le_refl _
            | succ d ihd =>
              rw [Nat.add_succ, Dyad.mulNat_succ]
              have h1 := Dyad.add_le_add_left (Dyad.mulNat (n + d) b.sh) hneg
              rw [Dyad.add_zero] at h1; exact Dyad.le_trans h1 ihd
          have hdiff : Dyad.mulNat k' b.sh ≤ Dyad.mulNat n b.sh := by
            have hk : k' = n + (k' - n) := by omega
            rw [hk]; exact hdiff_aux (k' - n)
          have h1 := Dyad.add_le_add_right (Dyad.mulNat k' b.sh) hxhi
          rw [Dyad.add_comm (b.hi - Dyad.mulNat k' b.sh), Dyad.add_sub_cancel] at h1
          exact Dyad.le_trans h1 (Dyad.add_le_add_left x hdiff)
        have hind : ∀ n : Nat, n ≤ k' + 1 → (g.pow n).eval x = x + Dyad.mulNat n b.sh := by
          intro n; induction n with
          | zero => intro _; rw [PAHomeo.pow_zero, PAHomeo.eval_id, Dyad.mulNat_zero, Dyad.add_zero]
          | succ n ih =>
            intro hn
            rw [PAHomeo.pow_succ, PAHomeo.comp_eval, ih (by omega)]
            rw [hb.2.2 _ (hstep_le n (by omega)), Dyad.add_assoc, Dyad.mulNat_succ]
        exact hind (k' + 1) (Nat.le_refl _)

/-- General `O(1)` conjugation support box for `g.conj h = g ∘ h ∘ g⁻¹`. -/
def SuppBox.conj (bg bh : SuppBox) : SuppBox :=
  SuppBox.comp bg (SuppBox.comp bh (SuppBox.inv bg))

theorem SuppBox.conj_sound {bg bh : SuppBox} {g h : PAHomeo}
    (hg : bg.Sound g) (hh : bh.Sound h) :
    (SuppBox.conj bg bh).Sound (g.conj h) :=
  SuppBox.comp_sound hg (SuppBox.comp_sound hh (SuppBox.inv_sound hg))

/-- **Exact Geometric Conjugation Support Box (`SuppBox.conjExact`)**:
    When `h ∈ ker(sh_∞)` (`bh.sh = 0`), `g ∘ h ∘ g⁻¹` is supported strictly inside
    the exact image interval `[g(bh.lo), g(bh.hi))` with `sh = 0`! -/
def SuppBox.conjExact (g : PAHomeo) (bh : SuppBox) : SuppBox :=
  ⟨g.eval bh.lo, g.eval bh.hi, Dyad.zero, g.eval_nonneg bh.lo_nonneg, g.eval_mono bh.lo_le_hi⟩

theorem SuppBox.conjExact_sound (g : PAHomeo) {bh : SuppBox} {h : PAHomeo}
    (hh : bh.Sound h) (hsh0 : bh.sh = Dyad.zero) :
    (SuppBox.conjExact g bh).Sound (g.conj h) := by
  refine ⟨by rw [PAHomeo.tailShift_conj, hh.1, hsh0]; rfl, ?_, ?_⟩
  · intro x hx0 hxlo
    dsimp only [SuppBox.conjExact] at hxlo
    rw [PAHomeo.conj_eval]
    have hgix0 : Dyad.zero ≤ g.inv.eval x := g.inv.eval_nonneg hx0
    have hgixlo : g.inv.eval x ≤ bh.lo := by
      have h1 := g.inv.eval_mono hxlo; rw [g.inv_eval_cancel] at h1; exact h1
    rw [hh.2.1 (g.inv.eval x) hgix0 hgixlo, g.eval_inv_cancel]
  · intro x hxhi
    dsimp only [SuppBox.conjExact] at hxhi ⊢
    rw [PAHomeo.conj_eval]
    have hgixhi : bh.hi ≤ g.inv.eval x := by
      have h1 := g.inv.eval_mono hxhi; rw [g.inv_eval_cancel] at h1; exact h1
    rw [hh.2.2 (g.inv.eval x) hgixhi, hsh0, Dyad.add_zero, g.eval_inv_cancel, Dyad.add_zero]


/-! ============================================================================
    PART 3 — Disjoint-Support Commutativity, General Cut-Point Seam Decoupling,
             Local-`id` Stripping Theorem, & `Q_active_core` Collapse
    ============================================================================ -/

/-- **HEADLINE THEOREM 1 (`theorem_disjoint_support_comm`)**:
    **Exact Disjoint-Support Commutativity Theorem on `F_{ℝ₊}`**:
    If `supp(g₁) ⊆ [b₁.lo, b₁.hi)` with `sh_∞(g₁) = 0` (`b₁.sh = 0`) and
    `supp(g₂) ⊆ [b₂.lo, ∞)` (for ANY `sh_∞(g₂)`!) with `b₁.hi ≤ b₂.lo`, then
    `g₁ ∘ g₂ = g₂ ∘ g₁` (and equivalently `g₁ · g₂ = g₂ · g₁`).
    Generalizes `36O`'s `F_L × F_R` commutativity to arbitrary dyadic cut points! -/
theorem theorem_disjoint_support_comm {b₁ b₂ : SuppBox} {g₁ g₂ : PAHomeo}
    (h1 : b₁.Sound g₁) (h2 : b₂.Sound g₂) (hsh1 : b₁.sh = Dyad.zero) (hdisj : b₁.hi ≤ b₂.lo) :
    g₁.comp g₂ = g₂.comp g₁ := by
  apply PAHomeo.ext_eval
  intro x hx0
  rw [PAHomeo.comp_eval, PAHomeo.comp_eval]
  by_cases hxh : x ≤ b₁.hi
  · have hxlo2 : x ≤ b₂.lo := Dyad.le_trans hxh hdisj
    have hg2x : g₂.eval x = x := h2.2.1 x hx0 hxlo2
    have hg1x_le : g₁.eval x ≤ b₁.hi := by
      have hm := g₁.eval_mono hxh
      rw [h1.2.2 b₁.hi (Dyad.le_refl b₁.hi), hsh1, Dyad.add_zero] at hm
      exact hm
    have hg1x_nonneg : Dyad.zero ≤ g₁.eval x := g₁.eval_nonneg hx0
    rw [hg2x, h2.2.1 (g₁.eval x) hg1x_nonneg (Dyad.le_trans hg1x_le hdisj)]
  · have hhi_lt : b₁.hi < x := Dyad.not_le.mp hxh
    have hhi_le : b₁.hi ≤ x := Dyad.le_of_lt hhi_lt
    have hg1x : g₁.eval x = x := by rw [h1.2.2 x hhi_le, hsh1, Dyad.add_zero]
    have hg2_hi : g₂.eval b₁.hi = b₁.hi :=
      h2.2.1 b₁.hi (Dyad.le_trans b₁.lo_nonneg b₁.lo_le_hi) hdisj
    have hhi_le_g2 : b₁.hi ≤ g₂.eval x := by
      rw [← hg2_hi]; exact g₂.eval_mono hhi_le
    rw [hg1x, h1.2.2 (g₂.eval x) hhi_le_g2, hsh1, Dyad.add_zero]

/-- Helper: under `b.Sound g`, `J g x = 0` for `x < b.lo` and for `b.hi < x`. -/
theorem SuppBox.J_eq_zero_of_lt_lo {b : SuppBox} {g : PAHomeo} (hb : b.Sound g)
    {x : Dyad} (hx : x < b.lo) : J g x = 0 := by
  by_cases hg : g = PAHomeo.id
  · subst hg; exact J_id x
  · have hmin := (g.exactSuppBox_minimal hg hb).1
    exact g.J_eq_zero_of_lt_loDy (Dyad.lt_of_lt_of_le hx hmin)

theorem SuppBox.J_eq_zero_of_gt_hi {b : SuppBox} {g : PAHomeo} (hb : b.Sound g)
    {x : Dyad} (hx : b.hi < x) : J g x = 0 := by
  by_cases hg : g = PAHomeo.id
  · subst hg; exact J_id x
  · have hmin := (g.exactSuppBox_minimal hg hb).2.1
    exact g.J_eq_zero_of_gt_hiDy (Dyad.lt_of_le_of_lt hmin hx)

/-- **HEADLINE THEOREM 2 (`theorem_disjoint_support_cocycle_seam`)**:
    **General Cut-Point Cocycle Additivity & Seam Formula** (generalizing `36O`'s seam at `x = 1`
    to arbitrary disjoint support intervals `b₁.hi ≤ b₂.lo`):
    1. Global linear cocycle additivity: `∀ x, J (g₁ ∘ g₂) x = J g₁ x + J g₂ x`;
    2. Strict left decoupling: `∀ x < b₁.hi, J (g₁ ∘ g₂) x = J g₁ x ∧ J g₂ x = 0`;
    3. Strict right decoupling: `∀ x > b₂.lo, J (g₁ ∘ g₂) x = J g₂ x ∧ J g₁ x = 0`;
    4. Exact seam formula at `s := b₁.hi`: `J (g₁ ∘ g₂) s = J g₁ s + J g₂ s`;
    5. When strictly separated (`b₁.hi < b₂.lo`): ZERO collisions, ZERO cancellations,
       exact breakpoint additivity `B(g₁ ∘ g₂) = B(g₁) + B(g₂)`, and `P(g₁ ∘ g₂) + 1 = P(g₁) + P(g₂)`! -/
theorem theorem_disjoint_support_cocycle_seam {b₁ b₂ : SuppBox} {g₁ g₂ : PAHomeo}
    (h1 : b₁.Sound g₁) (h2 : b₂.Sound g₂) (hdisj : b₁.hi ≤ b₂.lo) :
    (∀ x : Dyad, J (g₁.comp g₂) x = J g₁ x + J g₂ x) ∧
    (∀ x : Dyad, x < b₁.hi → J (g₁.comp g₂) x = J g₁ x ∧ J g₂ x = 0) ∧
    (∀ x : Dyad, b₂.lo < x → J (g₁.comp g₂) x = J g₂ x ∧ J g₁ x = 0) ∧
    J (g₁.comp g₂) b₁.hi = J g₁ b₁.hi + J g₂ b₁.hi ∧
    (b₁.hi < b₂.lo →
      collisionCount g₁ g₂ = 0 ∧ cancelCount g₁ g₂ = 0 ∧
      B (g₁.comp g₂) = B g₁ + B g₂ ∧ P (g₁.comp g₂) + 1 = P g₁ + P g₂) := by
  have hJ_add : ∀ x : Dyad, J (g₁.comp g₂) x = J g₁ x + J g₂ x := by
    intro x
    rw [J_comp]
    by_cases hx0 : Dyad.zero ≤ x
    · by_cases hxh : x ≤ b₁.hi
      · rw [h2.2.1 x hx0 (Dyad.le_trans hxh hdisj)]; omega
      · have hhi_lt : b₁.hi < x := Dyad.not_le.mp hxh
        have hg2_hi : g₂.eval b₁.hi = b₁.hi :=
          h2.2.1 b₁.hi (Dyad.le_trans b₁.lo_nonneg b₁.lo_le_hi) hdisj
        have hhi_lt_g2 : b₁.hi < g₂.eval x := by rw [← hg2_hi]; exact g₂.eval_strictMono hhi_lt
        rw [SuppBox.J_eq_zero_of_gt_hi h1 hhi_lt_g2, SuppBox.J_eq_zero_of_gt_hi h1 hhi_lt]; omega
    · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx0)
      have hg2le : g₂.eval x ≤ Dyad.zero := by rw [← g₂.eval_zero]; exact g₂.eval_mono hxle
      rw [J_of_nonpos g₁ hg2le, J_of_nonpos g₁ hxle]; omega
  refine ⟨hJ_add, ?_, ?_, hJ_add b₁.hi, ?_⟩
  · intro x hx
    have h0 := SuppBox.J_eq_zero_of_lt_lo h2 (Dyad.lt_of_lt_of_le hx hdisj)
    have ha := hJ_add x; rw [h0, Int.add_zero] at ha; exact ⟨ha, h0⟩
  · intro x hx
    have h0 := SuppBox.J_eq_zero_of_gt_hi h1 (Dyad.lt_of_le_of_lt hdisj hx)
    have ha := hJ_add x; rw [h0, Int.zero_add] at ha; exact ⟨ha, h0⟩
  · intro hstrict
    have hpb_zero : ∀ p ∈ g₂.knots, lookupKnot (pullbackKnots g₂ g₁.knots) p.1 = 0 := by
      intro p hp
      rw [lookupKnot_pullbackKnots, ← J_eq_lookup]
      have hp_ge : b₂.lo ≤ p.1 := by
        by_cases h2id : g₂ = PAHomeo.id
        · subst h2id; cases hp
        · exact Dyad.le_trans (g₂.exactSuppBox_minimal h2id h2).1 (g₂.loDy_le_knot hp)
      have hg2_hi : g₂.eval b₁.hi = b₁.hi :=
        h2.2.1 b₁.hi (Dyad.le_trans b₁.lo_nonneg b₁.lo_le_hi) hdisj
      have hgt : b₁.hi < g₂.eval p.1 := by
        rw [← hg2_hi]; exact g₂.eval_strictMono (Dyad.lt_of_lt_of_le hstrict hp_ge)
      exact SuppBox.J_eq_zero_of_gt_hi h1 hgt
    have hcol : collisionCount g₁ g₂ = 0 := by
      unfold collisionCount countCollisions
      have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, lookupKnot (pullbackKnots g₂ g₁.knots) p.1 = 0) →
          countCollisionsPred (fun _ => true) ks (pullbackKnots g₂ g₁.knots) = 0 := by
        intro ks hks; induction ks with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨x, j⟩
          have h0 := hks (x, j) (List.mem_cons_self ..)
          simp only [countCollisionsPred, h0, ne_eq, not_true_eq_false, decide_false,
                     Bool.and_false, Bool.false_eq_true, ite_false, Nat.zero_add]
          exact ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))
      exact haux g₂.knots hpb_zero
    have hcan : cancelCount g₁ g₂ = 0 := by
      unfold cancelCount countCancels
      have haux : ∀ ks : List (Dyad × Int), AllNonzeroJumps ks →
          (∀ p ∈ ks, lookupKnot (pullbackKnots g₂ g₁.knots) p.1 = 0) →
          countCancelsPred (fun _ => true) ks (pullbackKnots g₂ g₁.knots) = 0 := by
        intro ks hnz hks; induction ks with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨x, j⟩
          have h0 := hks (x, j) (List.mem_cons_self ..)
          have hjne : (0 : Int) ≠ -j := by have := hnz.1; omega
          simp only [countCancelsPred, h0, hjne, decide_false, Bool.and_false,
                     Bool.false_eq_true, ite_false, Nat.zero_add]
          exact ih hnz.2 (fun q hq => hks q (List.mem_cons_of_mem _ hq))
      exact haux g₂.knots g₂.nonzero hpb_zero
    have hex := B_comp_exact g₁ g₂
    unfold P; omega

/-! ### Exact Local-`id` Stripping Theorem & `Q_active_core` Active-Core Collapse -/

/-- Exact `O(1)` decidable half-open inertness test `p ∉ [b.lo, b.hi)` (with `b.sh = 0`)
    or `p < b.lo` (for arbitrary `b.sh`). Matches `36E`'s exact `[lo_dy, hi_dy)` check! -/
def SuppBox.isInertAt (b : SuppBox) (p : Dyad) : Bool :=
  decide (p < b.lo ∨ (b.hi ≤ p ∧ b.sh = Dyad.zero))

theorem SuppBox.isInertAt_true_iff (b : SuppBox) (p : Dyad) :
    b.isInertAt p = true ↔ p < b.lo ∨ (b.hi ≤ p ∧ b.sh = Dyad.zero) := by
  unfold SuppBox.isInertAt; simp

theorem SuppBox.eval_and_rSlope_of_isInertAt {b : SuppBox} {u : PAHomeo} (hb : b.Sound u)
    {p : Dyad} (hp0 : Dyad.zero ≤ p) (hinert : b.isInertAt p = true) :
    u.eval p = p ∧ u.rSlope p = 0 := by
  rcases (b.isInertAt_true_iff p).mp hinert with hlt | ⟨hge, hsh0⟩
  · refine ⟨hb.2.1 p hp0 (Dyad.le_of_lt hlt), ?_⟩
    exact u.rSlope_zero_of_add_const_right (c := Dyad.zero) hlt (fun x hx1 hx2 => by
      rw [Dyad.add_zero]; exact hb.2.1 x (Dyad.le_trans hp0 hx1) hx2)
  · refine ⟨by rw [hb.2.2 p hge, hsh0, Dyad.add_zero], ?_⟩
    have hlt1 : p < p + Dyad.one := by
      have h := Dyad.add_lt_add_left p (by decide : Dyad.zero < Dyad.one)
      rw [Dyad.add_zero] at h; exact h
    exact u.rSlope_zero_of_add_const_right (c := Dyad.zero) hlt1 (fun x hx1 _ => by
      rw [Dyad.add_zero, hb.2.2 x (Dyad.le_trans hge hx1), hsh0, Dyad.add_zero])

/-- **HEADLINE THEOREM 3 (`theorem_local_id_stripping`)**:
    **Exact Local-`id` Stripping & Right 1-Jet Preservation Theorem**:
    If `b₁.Sound u₁`, `0 ≤ p`, and `p < b₁.lo ∨ (b₁.hi ≤ p ∧ b₁.sh = 0)`
    (in particular, `p ∉ [lo_dy(u₁), hi_dy(u₁))` with `sh_∞(u₁) = 0`, or `p < lo_dy(u₁)`), then:
    1. `(u₁ · u₂)(p) = u₂(p)` identically in `O(1)` without evaluating `u₁`;
    2. `(u₁ · u₂).rSlope p = u₂.rSlope p` (exact right 1-jet `(eval p, rSlope p)` preserved!);
    3. Symmetrically, if `b₂.Sound u₂` and `b₂.isInertAt (u₁.eval p) = true`, then
       `(u₁ · u₂)(p) = u₁(p)` and `(u₁ · u₂).rSlope p = u₁.rSlope p`! -/
theorem theorem_local_id_stripping :
    -- (1) Left inert prefix stripping in diagrammatic `u₁ · u₂`
    (∀ (b₁ : SuppBox) (u₁ u₂ : PAHomeo) (p : Dyad),
      b₁.Sound u₁ → Dyad.zero ≤ p → b₁.isInertAt p = true →
      (u₁.diagComp u₂).eval p = u₂.eval p ∧
      (u₁.diagComp u₂).rSlope p = u₂.rSlope p) ∧
    -- (2) Right inert suffix stripping in diagrammatic `u₁ · u₂`
    (∀ (b₂ : SuppBox) (u₁ u₂ : PAHomeo) (p : Dyad),
      b₂.Sound u₂ → Dyad.zero ≤ p → b₂.isInertAt (u₁.eval p) = true →
      (u₁.diagComp u₂).eval p = u₁.eval p ∧
      (u₁.diagComp u₂).rSlope p = u₁.rSlope p) ∧
    -- (3) Exact canonical `[lo_dy(u₁), hi_dy(u₁))` specialization
    (∀ (u₁ u₂ : PAHomeo) (p : Dyad),
      Dyad.zero ≤ p →
      (p < u₁.loDy ∨ (u₁.hiDy ≤ p ∧ u₁.tailShift = Dyad.zero)) →
      (u₁.diagComp u₂).eval p = u₂.eval p ∧
      (u₁.diagComp u₂).rSlope p = u₂.rSlope p) := by
  have hL : ∀ (b₁ : SuppBox) (u₁ u₂ : PAHomeo) (p : Dyad),
      b₁.Sound u₁ → Dyad.zero ≤ p → b₁.isInertAt p = true →
      (u₁.diagComp u₂).eval p = u₂.eval p ∧ (u₁.diagComp u₂).rSlope p = u₂.rSlope p := by
    intro b₁ u₁ u₂ p hb₁ hp0 hin
    have ⟨hev, hsl⟩ := SuppBox.eval_and_rSlope_of_isInertAt hb₁ hp0 hin
    refine ⟨?_, ?_⟩
    · rw [PAHomeo.diagComp_eval, hev]
    · unfold PAHomeo.diagComp; rw [PAHomeo.rSlope_comp, hsl, hev, Int.zero_add]
  refine ⟨hL, ?_, ?_⟩
  · intro b₂ u₁ u₂ p hb₂ hp0 hin
    have ⟨hev, hsl⟩ := SuppBox.eval_and_rSlope_of_isInertAt hb₂ (u₁.eval_nonneg hp0) hin
    refine ⟨?_, ?_⟩
    · rw [PAHomeo.diagComp_eval, hev]
    · unfold PAHomeo.diagComp; rw [PAHomeo.rSlope_comp, hsl, Int.add_zero]
  · intro u₁ u₂ p hp0 hcond
    exact hL u₁.exactSuppBox u₁ u₂ p u₁.exactSuppBox_sound hp0
      ((u₁.exactSuppBox.isInertAt_true_iff p).mpr hcond)

/-! ### Rope Expression AST, Online `SuppBox`, & Recursive `Q_active_core` Stripper -/

/-- Symbolic Thompson-$F$ rope AST supporting all S8S10 operations (`Id`, `Atom`, `Inv`,
    `Lift`, `Pow`, diagrammatic `Cat`, and `Conj`). -/
inductive RopeExpr where
  | id
  | atom (g : PAHomeo)
  | inv (e : RopeExpr)
  | lift (m : Nat) (e : RopeExpr)
  | pow (k : Nat) (e : RopeExpr)
  | cat (e₁ e₂ : RopeExpr)
  | conj (e₁ e₂ : RopeExpr)

/-- Exact Thompson-$F$ semantics of `RopeExpr` (diagrammatic `cat e₁ e₂ ↦ e₁ · e₂ = e₂ ∘ e₁`). -/
def RopeExpr.eval : RopeExpr → PAHomeo
  | .id => PAHomeo.id
  | .atom g => g
  | .inv e => e.eval.inv
  | .lift m e => e.eval.lift m
  | .pow k e => e.eval.pow k
  | .cat e₁ e₂ => e₁.eval.diagComp e₂.eval
  | .conj e₁ e₂ => e₁.eval.conj e₂.eval

/-- `O(1)`-per-node bottom-up dyadic support-interval summary `SuppBox` for `RopeExpr`. -/
def RopeExpr.suppBox : RopeExpr → SuppBox
  | .id => SuppBox.id
  | .atom g => g.exactSuppBox
  | .inv e => SuppBox.inv e.suppBox
  | .lift m e => SuppBox.lift m e.suppBox
  | .pow k e => SuppBox.pow k e.suppBox
  | .cat e₁ e₂ => SuppBox.diagComp e₁.suppBox e₂.suppBox
  | .conj e₁ e₂ => SuppBox.conj e₁.suppBox e₂.suppBox

theorem RopeExpr.suppBox_sound (e : RopeExpr) : e.suppBox.Sound e.eval := by
  induction e with
  | id => exact SuppBox.id_sound
  | atom g => exact g.exactSuppBox_sound
  | inv e ih => exact SuppBox.inv_sound ih
  | lift m e ih => exact SuppBox.lift_sound m ih
  | pow k e ih => exact SuppBox.pow_sound k ih
  | cat e₁ e₂ ih₁ ih₂ => exact SuppBox.diagComp_sound ih₁ ih₂
  | conj e₁ e₂ ih₁ ih₂ => exact SuppBox.conj_sound ih₁ ih₂

/-- Recursive online active-core stripper `stripCore p e`:
    recursively peels any outer left-inert prefix `u₁` in `cat u₁ u₂` using ONLY the
    `O(1)` `SuppBox` test `u₁.suppBox.isInertAt p` without ever evaluating `u₁`! -/
def RopeExpr.stripCore (p : Dyad) : RopeExpr → RopeExpr
  | .cat u₁ u₂ =>
    if u₁.suppBox.isInertAt p then u₂.stripCore p
    else .cat u₁ u₂
  | e => e

/-- Exact soundness of recursive `stripCore`: preserves exact value AND right 1-jet at `p`! -/
theorem theorem_stripCore_sound (e : RopeExpr) {p : Dyad} (hp0 : Dyad.zero ≤ p) :
    (e.stripCore p).eval.eval p = e.eval.eval p ∧
    (e.stripCore p).eval.rSlope p = e.eval.rSlope p := by
  induction e with
  | cat u₁ u₂ _ ih₂ =>
    unfold RopeExpr.stripCore
    by_cases h : u₁.suppBox.isInertAt p = true
    · rw [if_pos h]
      have hstrip := theorem_local_id_stripping.1 u₁.suppBox u₁.eval u₂.eval p
        u₁.suppBox_sound hp0 h
      exact ⟨ih₂.1.trans hstrip.1.symm, ih₂.2.trans hstrip.2.symm⟩
    · rw [if_neg h]; exact ⟨rfl, rfl⟩
  | id => exact ⟨rfl, rfl⟩
  | atom _ => exact ⟨rfl, rfl⟩
  | inv _ _ => exact ⟨rfl, rfl⟩
  | lift _ _ _ => exact ⟨rfl, rfl⟩
  | pow _ _ _ => exact ⟨rfl, rfl⟩
  | conj _ _ _ _ => exact ⟨rfl, rfl⟩

/-- `t`-layer inert-wrapper cascade `U_t · (... · (U_1 · H))` around shared active core `H`. -/
def wrapCascade : List RopeExpr → RopeExpr → RopeExpr
  | [], core => core
  | u :: us, core => .cat u (wrapCascade us core)

/-- **`Q_active_core` Wrapper-Cascade Collapse Theorem (`theorem_active_core_wrapper_cascade_collapse`)**:
    For ANY `t`-deep wrapper cascade `U_t · ... · U_1 · H` where every wrapper `U_i` has
    dyadic support `U_i.suppBox.isInertAt p = true`, `stripCore p` strips ALL `t` wrappers
    to the exact shared core `H.stripCore p`, preserving `(eval p, rSlope p)` identically! -/
theorem theorem_active_core_wrapper_cascade_collapse
    (us : List RopeExpr) (core : RopeExpr) {p : Dyad} (hp0 : Dyad.zero ≤ p)
    (hall : ∀ u ∈ us, u.suppBox.isInertAt p = true) :
    (wrapCascade us core).stripCore p = core.stripCore p ∧
    (wrapCascade us core).eval.eval p = core.eval.eval p ∧
    (wrapCascade us core).eval.rSlope p = core.eval.rSlope p := by
  have hcol : (wrapCascade us core).stripCore p = core.stripCore p := by
    induction us with
    | nil => rfl
    | cons u rest ih =>
      change (if u.suppBox.isInertAt p then (wrapCascade rest core).stripCore p
              else RopeExpr.cat u (wrapCascade rest core)) = core.stripCore p
      rw [if_pos (hall u (List.mem_cons_self ..))]
      exact ih (fun v hv => hall v (List.mem_cons_of_mem _ hv))
  have hs1 := theorem_stripCore_sound (wrapCascade us core) hp0
  have hs2 := theorem_stripCore_sound core hp0
  rw [hcol] at hs1
  exact ⟨hcol, hs1.1.symm.trans hs2.1, hs1.2.symm.trans hs2.2⟩

/-! ### Kernel-Certified `AltS1` Sub-Slot Witness (`[3/4, 9/4) ⊂ [0, 3)`) -/

/-- Concrete sub-slot element `subSlotU ∈ F` supported strictly on `[3/4, 9/4) = [0.75, 2.25)`
    with `sh_∞ = 0`, matching `36E`'s `2.25` sub-slot boundary!
    Invisible to coarse integer `BBox = [0, 3)` at query `p = 5/2 = 2.5 ∈ [2, 3)`,
    yet stripped in `O(1)` by exact dyadic `[lo_dy, hi_dy) = [3/4, 9/4)`! -/
def subSlotU : PAHomeo :=
  ⟨[(Dyad.mkNorm 3 2, 1), (Dyad.mkNorm 5 2, -2), (Dyad.mkNorm 9 2, 1)],
   ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
   ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩

theorem subSlotU_properties :
    subSlotU ≠ PAHomeo.id ∧
    subSlotU.tailShift = Dyad.zero ∧
    subSlotU.loDy = Dyad.mkNorm 3 2 ∧
    subSlotU.hiDy = Dyad.mkNorm 9 2 ∧
    -- Coarse integer bound: `p = 5/2 = 2.5` lies strictly inside `[0, 3)` (coarse integer `BBox` fails!)
    Dyad.mkNorm 5 1 < Dyad.ofNat 3 ∧
    -- Exact dyadic support bound: `hi_dy = 9/4 = 2.25 ≤ 5/2 = p` with `sh = 0` (`O(1)` strip succeeds!)
    subSlotU.exactSuppBox.isInertAt (Dyad.mkNorm 5 1) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ============================================================================
    PART 4 — S8S10 Breakpoint-Birth/Death Upper Bound, Active-Domain Immunity,
             & Unconditional `StCAS_piece` / `Q_active_core` Connection
    ============================================================================ -/

/-- Active query interval `I ⊆ [0, ∞)`: bounded `[lo, hi]` or tail ray `[lo, ∞)`. -/
inductive QueryInterval where
  | bounded (lo hi : Dyad)
  | ray (lo : Dyad)

def QueryInterval.inOpen : QueryInterval → Dyad → Bool
  | .bounded lo hi, x => decide (lo < x ∧ x < hi)
  | .ray lo, x => decide (lo < x)

def QueryInterval.image (g : PAHomeo) : QueryInterval → QueryInterval
  | .bounded lo hi => .bounded (g.eval lo) (g.eval hi)
  | .ray lo => .ray (g.eval lo)

theorem QueryInterval.inOpen_image_iff (I : QueryInterval) (g : PAHomeo) (x : Dyad) :
    (I.image g).inOpen (g.eval x) = I.inOpen x := by
  cases I with
  | bounded lo hi =>
    simp only [QueryInterval.image, QueryInterval.inOpen, g.eval_lt_iff]
  | ray lo =>
    simp only [QueryInterval.image, QueryInterval.inOpen, g.eval_lt_iff]

/-- Active-domain breakpoint count `B_I(g)` and active affine-piece count `P_I(g) := B_I(g) + 1`. -/
def B_pred (S : Dyad → Bool) (g : PAHomeo) : Nat :=
  (g.knots.filter (fun p => S p.1)).length

def B_I (I : QueryInterval) (g : PAHomeo) : Nat := B_pred I.inOpen g
def P_I (I : QueryInterval) (g : PAHomeo) : Nat := B_I I g + 1

theorem filter_pullbackKnots_length (S : Dyad → Bool) (h : PAHomeo) (ks : List (Dyad × Int)) :
    ((pullbackKnots h ks).filter (fun p => S p.1)).length =
      (ks.filter (fun p => S (h.inv.eval p.1))).length := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨yk, kk⟩
    change (((h.inv.eval yk, kk) :: pullbackKnots h rest).filter (fun p => S p.1)).length =
      (((yk, kk) :: rest).filter (fun p => S (h.inv.eval p.1))).length
    simp only [List.filter_cons]
    cases S (h.inv.eval yk) <;> simp [ih]

theorem filter_invKnots_length (S : Dyad → Bool) (g : PAHomeo) (ks : List (Dyad × Int)) :
    ((invKnots g ks).filter (fun p => S p.1)).length =
      (ks.filter (fun p => S (g.eval p.1))).length := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    change (((g.eval xk, -jk) :: invKnots g rest).filter (fun p => S p.1)).length =
      (((xk, jk) :: rest).filter (fun p => S (g.eval p.1))).length
    simp only [List.filter_cons]
    cases S (g.eval xk) <;> simp [ih]

/-- **Exact Active-Domain Breakpoint & Piece Subadditivity**:
    For ALL `g, h : PAHomeo` and ALL active query intervals `I`:
    `B_I(g ∘ h) ≤ B_I(h) + B_{h(I)}(g)` and `P_I(g ∘ h) + 1 ≤ P_I(h) + P_{h(I)}(g)`,
    plus exact active-domain inversion invariance `B_{g(I)}(g⁻¹) = B_I(g)`. -/
theorem theorem_active_interval_subadd (I : QueryInterval) (g h : PAHomeo) :
    B_I I (g.comp h) ≤ B_I I h + B_I (I.image h) g ∧
    P_I I (g.comp h) + 1 ≤ P_I I h + P_I (I.image h) g ∧
    B_I (I.image g) g.inv = B_I I g ∧
    P_I (I.image g) g.inv = P_I I g := by
  have hpb_sorted : StrictlyPosSorted (pullbackKnots h g.knots) := by
    change ChainLt Dyad.zero (pullbackKnots h g.knots)
    rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted
  have hex := length_filter_mergeKnots_exact I.inOpen h.sorted h.nonzero
    hpb_sorted (pullbackKnots_nonzero h g.nonzero)
  have hpb_len : ((pullbackKnots h g.knots).filter (fun p => I.inOpen p.1)).length =
      B_I (I.image h) g := by
    rw [filter_pullbackKnots_length]
    unfold B_I B_pred
    congr 1
    apply List.filter_congr
    intro p _
    have h1 := QueryInterval.inOpen_image_iff I h (h.inv.eval p.1)
    rw [h.eval_inv_cancel] at h1
    exact h1.symm
  have hB : B_I I (g.comp h) ≤ B_I I h + B_I (I.image h) g := by
    unfold B_I B_pred at hpb_len ⊢
    change ((mergeKnots h.knots (pullbackKnots h g.knots)).filter (fun p => I.inOpen p.1)).length ≤ _
    omega
  have hinvB : B_I (I.image g) g.inv = B_I I g := by
    unfold B_I B_pred PAHomeo.inv
    rw [filter_invKnots_length]
    congr 1
    apply List.filter_congr
    intro p _
    exact QueryInterval.inOpen_image_iff I g p.1
  refine ⟨hB, by unfold P_I; omega, hinvB, by unfold P_I; rw [hinvB]⟩

/-- Predicate: support box `b` is inert on the entire non-empty query interval `I`
    (either `I ⊆ [0, b.lo]` or `I ⊆ [b.hi, ∞)` with `b.sh = 0`). -/
def SuppBox.InertOnInterval (b : SuppBox) : QueryInterval → Prop
  | .bounded lo hi =>
    Dyad.zero ≤ lo ∧ lo ≤ hi ∧ (hi ≤ b.lo ∨ (b.hi ≤ lo ∧ b.sh = Dyad.zero))
  | .ray lo =>
    Dyad.zero ≤ lo ∧ b.hi ≤ lo ∧ b.sh = Dyad.zero

/-- **Zero Active-Breakpoint Birth Under Inert Wrappers (`theorem_inert_wrapper_zero_active_birth`)**:
    If `b.Sound u₁` and `b.InertOnInterval I`, then:
    1. `B_I I u₁ = 0` and `P_I I u₁ = 1`;
    2. `I.image u₁ = I`;
    3. For EVERY `u₂ : PAHomeo`, `B_I I (u₁ · u₂) = B_I I u₂` and `P_I I (u₁ · u₂) = P_I I u₂`
       (ZERO active breakpoint birth on `I`!). -/
theorem theorem_inert_wrapper_zero_active_birth {b : SuppBox} {u₁ : PAHomeo} (hb : b.Sound u₁)
    (I : QueryInterval) (hin : b.InertOnInterval I) (u₂ : PAHomeo) :
    B_I I u₁ = 0 ∧ P_I I u₁ = 1 ∧ I.image u₁ = I ∧
    B_I I (u₁.diagComp u₂) = B_I I u₂ ∧ P_I I (u₁.diagComp u₂) = P_I I u₂ := by
  have hno_in : ∀ p ∈ u₁.knots, I.inOpen p.1 = false := by
    intro p hp
    have hne : u₁ ≠ PAHomeo.id := by intro hid; rw [hid] at hp; cases hp
    have hmin := u₁.exactSuppBox_minimal hne hb
    have hlo_p : b.lo ≤ p.1 := Dyad.le_trans hmin.1 (u₁.loDy_le_knot hp)
    have hp_hi : p.1 ≤ b.hi := Dyad.le_trans (u₁.knot_le_maxKnot hp) hmin.2.1
    cases I with
    | bounded lo hi =>
      unfold SuppBox.InertOnInterval at hin
      unfold QueryInterval.inOpen
      rcases hin.2.2 with hhi | ⟨hlo, _⟩
      · have hnp : ¬ (lo < p.1 ∧ p.1 < hi) := fun ⟨_, h2⟩ =>
          Dyad.lt_irrefl p.1 (Dyad.lt_of_lt_of_le h2 (Dyad.le_trans hhi hlo_p))
        simp [hnp]
      · have hnp : ¬ (lo < p.1 ∧ p.1 < hi) := fun ⟨h1, _⟩ =>
          Dyad.lt_irrefl p.1 (Dyad.lt_of_le_of_lt (Dyad.le_trans hp_hi hlo) h1)
        simp [hnp]
    | ray lo =>
      unfold SuppBox.InertOnInterval at hin
      unfold QueryInterval.inOpen
      have hnp : ¬ (lo < p.1) := Dyad.not_lt.mpr (Dyad.le_trans hp_hi hin.2.1)
      simp [hnp]
  have hB1 : B_I I u₁ = 0 := by
    unfold B_I B_pred
    have hfl : u₁.knots.filter (fun p => I.inOpen p.1) = [] := by
      have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, I.inOpen p.1 = false) →
          ks.filter (fun p => I.inOpen p.1) = [] := by
        intro ks hks; induction ks with
        | nil => rfl
        | cons p rest ih =>
          simp [hks p (List.mem_cons_self ..),
                ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))]
      exact haux u₁.knots hno_in
    rw [hfl]; rfl
  have himg : I.image u₁ = I := by
    cases I with
    | bounded lo hi =>
      dsimp only [SuppBox.InertOnInterval] at hin
      dsimp only [QueryInterval.image]
      rcases hin.2.2 with hhi | ⟨hlo, hsh0⟩
      · rw [hb.2.1 lo hin.1 (Dyad.le_trans hin.2.1 hhi),
            hb.2.1 hi (Dyad.le_trans hin.1 hin.2.1) hhi]
      · rw [hb.2.2 lo hlo, hsh0, Dyad.add_zero,
            hb.2.2 hi (Dyad.le_trans hlo hin.2.1), hsh0, Dyad.add_zero]
    | ray lo =>
      dsimp only [SuppBox.InertOnInterval] at hin
      dsimp only [QueryInterval.image]
      rw [hb.2.2 lo hin.2.1, hin.2.2, Dyad.add_zero]
  have heqB : B_I I (u₁.diagComp u₂) = B_I I u₂ := by
    have hle1 : B_I I (u₁.diagComp u₂) ≤ B_I I u₂ := by
      have h := (theorem_active_interval_subadd I u₂ u₁).1
      rw [hB1, himg, Nat.zero_add] at h; exact h
    have hle2 : B_I I u₂ ≤ B_I I (u₁.diagComp u₂) := by
      have heq : u₂ = (u₁.diagComp u₂).comp u₁.inv := by
        unfold PAHomeo.diagComp; rw [PAHomeo.comp_assoc, PAHomeo.comp_inv, PAHomeo.comp_id]
      have h := (theorem_active_interval_subadd I (u₁.diagComp u₂) u₁.inv).1
      rw [← heq] at h
      have hinv_img : I.image u₁.inv = I := by
        have h1 := congrArg (QueryInterval.image u₁.inv) himg
        cases I with
        | bounded lo hi => simp only [QueryInterval.image, u₁.inv_eval_cancel] at h1; exact h1.symm
        | ray lo => simp only [QueryInterval.image, u₁.inv_eval_cancel] at h1; exact h1.symm
      have hB1inv : B_I I u₁.inv = 0 := by
        have h1 := (theorem_active_interval_subadd I u₁ u₁).2.2.1
        rw [himg, hB1] at h1; exact h1
      rw [hB1inv, hinv_img, Nat.zero_add] at h; exact h
    exact Nat.le_antisymm hle1 hle2
  exact ⟨hB1, by unfold P_I; rw [hB1], himg, heqB, by unfold P_I; rw [heqB]⟩

/-! ### Exact S8S10 Breakpoint-Birth/Death Bounds & Shared `S8S10DAG` `StCAS_piece` Closure -/

theorem B_genX_le (m : Nat) : B (genX m) ≤ 2 := by
  cases m with
  | zero => decide
  | succ k => exact Nat.le_refl 2

theorem P_genX_le (m : Nat) : P (genX m) ≤ 3 := by
  unfold P; have := B_genX_le m; omega

/-- **HEADLINE THEOREM 4 (`theorem_s8s10_transition_birth_death_bounds`)**:
    Exact Breakpoint-Birth / Death Upper Bounds across ALL S8S10 Thompson-$F$ transitions
    (`GenX`, `Inv`, `Lift`, `Cat`, `Pow`, `Conj`) with ZERO `R_cm = 0` or UTLC assumptions! -/
theorem theorem_s8s10_transition_birth_death_bounds :
    (∀ m : Nat, B (genX m) ≤ 2 ∧ P (genX m) ≤ 3) ∧
    (∀ g : PAHomeo, B g.inv = B g ∧ P g.inv = P g) ∧
    (∀ m : Nat, ∀ g : PAHomeo, B (g.lift m) ≤ B g + 1 ∧ P (g.lift m) ≤ P g + 1 ∧
      (g.a0 = 0 → B (g.lift m) = B g)) ∧
    (∀ u₁ u₂ : PAHomeo,
      B (u₁.diagComp u₂) + collisionCount u₂ u₁ + cancelCount u₂ u₁ = B u₂ + B u₁ ∧
      B (u₁.diagComp u₂) ≤ B u₁ + B u₂ ∧
      P (u₁.diagComp u₂) + 1 ≤ P u₁ + P u₂) ∧
    (∀ g : PAHomeo, ∀ k : Nat, B (g.pow k) ≤ k * B g ∧ P (g.pow k) ≤ k * B g + 1) ∧
    (∀ g h : PAHomeo, B (g.conj h) ≤ 2 * B g + B h ∧ P (g.conj h) + 2 ≤ 2 * P g + P h) := by
  refine ⟨fun m => ⟨B_genX_le m, P_genX_le m⟩,
          fun g => ⟨B_inv g, P_inv g⟩,
          fun m g => ⟨B_lift_le m g, P_lift_le m g, fun h0 => B_lift_eq_of_a0_zero m h0⟩,
          fun u₁ u₂ => ⟨B_comp_exact u₂ u₁, by unfold PAHomeo.diagComp; have := B_comp_le u₂ u₁; omega,
                        by unfold PAHomeo.diagComp; have := P_comp_subadd u₂ u₁; omega⟩,
          fun g k => ⟨B_pow_le g k, P_pow_le g k⟩,
          fun g h => ⟨B_conj_le g h, P_conj_le g h⟩⟩

/-- Shared S8S10 Thompson-$F$ SLP DAG node (arbitrary sharing `u = w` allowed, ZERO `R_cm` field!). -/
inductive S8S10Node where
  | atom (g : PAHomeo)
  | inv (u : Nat)
  | lift (m : Nat) (u : Nat)
  | cat (u w : Nat)

abbrev S8S10DAG := List S8S10Node

def ValidS8S10DAG (D : S8S10DAG) : Prop :=
  ∀ i : Nat, ∀ nd : S8S10Node, D[i]? = some nd →
    match nd with
    | .atom _ => True
    | .inv u => u < i
    | .lift _ u => u < i
    | .cat u w => u < i ∧ w < i

def AtomPieceBound (D : S8S10DAG) (B₀ : Nat) : Prop :=
  ∀ i : Nat, ∀ g : PAHomeo, D[i]? = some (.atom g) → P g ≤ B₀

/-- Fuel-structural DAG evaluation `evalNodeFuel D fuel v` (exact for `fuel > v`). -/
def evalNodeFuel (D : S8S10DAG) : Nat → Nat → PAHomeo
  | 0, _ => PAHomeo.id
  | f + 1, v =>
    match D[v]? with
    | some (.atom g) => g
    | some (.inv u) => (evalNodeFuel D f u).inv
    | some (.lift m u) => (evalNodeFuel D f u).lift m
    | some (.cat u w) => (evalNodeFuel D f u).diagComp (evalNodeFuel D f w)
    | none => PAHomeo.id

def evalNode (D : S8S10DAG) (v : Nat) : PAHomeo :=
  evalNodeFuel D (v + 1) v

/-- Fuel-structural `O(1)`-per-node `SuppBox` propagation on `S8S10DAG`. -/
def suppBoxNodeFuel (D : S8S10DAG) : Nat → Nat → SuppBox
  | 0, _ => SuppBox.id
  | f + 1, v =>
    match D[v]? with
    | some (.atom g) => g.exactSuppBox
    | some (.inv u) => SuppBox.inv (suppBoxNodeFuel D f u)
    | some (.lift m u) => SuppBox.lift m (suppBoxNodeFuel D f u)
    | some (.cat u w) => SuppBox.diagComp (suppBoxNodeFuel D f u) (suppBoxNodeFuel D f w)
    | none => SuppBox.id

def suppBoxNode (D : S8S10DAG) (v : Nat) : SuppBox :=
  suppBoxNodeFuel D (v + 1) v

theorem evalNodeFuel_eq_of_gt {D : S8S10DAG} (hV : ValidS8S10DAG D) :
    ∀ (f₁ f₂ v : Nat), v < f₁ → v < f₂ → evalNodeFuel D f₁ v = evalNodeFuel D f₂ v := by
  intro f₁
  induction f₁ with
  | zero => intro _ v hv _; omega
  | succ f₁ ih =>
    intro f₂ v hv1 hv2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      unfold evalNodeFuel
      cases hget : D[v]? with
      | none => rfl
      | some nd =>
        have hvnd := hV v nd hget
        cases nd with
        | atom g => rfl
        | inv u =>
          dsimp only at hvnd ⊢
          rw [ih f₂ u (by omega) (by omega)]
        | lift m u =>
          dsimp only at hvnd ⊢
          rw [ih f₂ u (by omega) (by omega)]
        | cat u w =>
          dsimp only at hvnd ⊢
          rw [ih f₂ u (by omega) (by omega), ih f₂ w (by omega) (by omega)]

theorem suppBoxNodeFuel_sound {D : S8S10DAG} (hV : ValidS8S10DAG D) :
    ∀ (f v : Nat), v < f → (suppBoxNodeFuel D f v).Sound (evalNodeFuel D f v) := by
  intro f
  induction f with
  | zero => intro v hv; omega
  | succ f ih =>
    intro v hv
    unfold suppBoxNodeFuel evalNodeFuel
    cases hget : D[v]? with
    | none => exact SuppBox.id_sound
    | some nd =>
      have hvnd := hV v nd hget
      cases nd with
      | atom g => exact g.exactSuppBox_sound
      | inv u => exact SuppBox.inv_sound (ih u (by omega))
      | lift m u => exact SuppBox.lift_sound m (ih u (by omega))
      | cat u w => exact SuppBox.diagComp_sound (ih u (by omega)) (ih w (by omega))

theorem suppBoxNode_sound {D : S8S10DAG} (hV : ValidS8S10DAG D) (v : Nat) :
    (suppBoxNode D v).Sound (evalNode D v) :=
  suppBoxNodeFuel_sound hV (v + 1) v (Nat.lt_succ_self v)

/-- Intrinsic semantic `StCAS_piece` (Strahler piece rank) on `S8S10DAG`:
    only genuinely piece-amplifying compositions (`P(u · w) > max(P(u), P(w))`)
    can increment Strahler rank when both children share equal rank! -/
def stcasPieceFuel (D : S8S10DAG) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, v =>
    match D[v]? with
    | some (.atom _) => 0
    | some (.inv u) => stcasPieceFuel D f u
    | some (.lift _ u) => stcasPieceFuel D f u
    | some (.cat u w) =>
      let su := stcasPieceFuel D f u
      let sw := stcasPieceFuel D f w
      let pu := P (evalNode D u)
      let pw := P (evalNode D w)
      let pcat := P ((evalNode D u).diagComp (evalNode D w))
      if pcat ≤ Nat.max pu pw then Nat.max su sw
      else if su = sw then su + 1 else Nat.max su sw
    | none => 0

def StCAS_piece (D : S8S10DAG) (v : Nat) : Nat :=
  stcasPieceFuel D (v + 1) v

theorem stcasPieceFuel_eq_of_gt {D : S8S10DAG} (hV : ValidS8S10DAG D) :
    ∀ (f₁ f₂ v : Nat), v < f₁ → v < f₂ → stcasPieceFuel D f₁ v = stcasPieceFuel D f₂ v := by
  intro f₁
  induction f₁ with
  | zero => intro _ v hv _; omega
  | succ f₁ ih =>
    intro f₂ v hv1 hv2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      unfold stcasPieceFuel
      cases hget : D[v]? with
      | none => rfl
      | some nd =>
        have hvnd := hV v nd hget
        cases nd with
        | atom _ => rfl
        | inv u => exact ih f₂ u (by omega) (by omega)
        | lift _ u => exact ih f₂ u (by omega) (by omega)
        | cat u w =>
          dsimp only at hvnd ⊢
          rw [ih f₂ u (by omega) (by omega), ih f₂ w (by omega) (by omega)]

theorem pow_pos_of_pos {M : Nat} (hM : 1 ≤ M) (k : Nat) : 1 ≤ M ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    calc 1 = 1 * 1 := rfl
         _ ≤ M ^ k * M := Nat.mul_le_mul ih hM

theorem pow_mono_exp {M : Nat} (hM : 1 ≤ M) {a b : Nat} (hab : a ≤ b) : M ^ a ≤ M ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [Nat.pow_add]
  have hd : 1 ≤ M ^ d := pow_pos_of_pos hM d
  calc M ^ a = M ^ a * 1 := (Nat.mul_one _).symm
       _ ≤ M ^ a * M ^ d := Nat.mul_le_mul_left _ hd

/-- **HEADLINE THEOREM 5 (`theorem_stcas_piece_unconditional_bound`)**:
    **Hypothesis-Free `StCAS_piece` Closure on Shared `S8S10DAG`s**:
    Using ONLY unconditional `R_cm = 0` (`P(u · w) + 1 ≤ P(u) + P(w)`), for EVERY valid
    shared `S8S10DAG` `D` with atom piece bound `B₀ ≥ 1` and EVERY node `v < D.length`:
    `P(evalNode D v) ≤ B₀ · (v + 1) · (D.length + 1)^(StCAS_piece D v) ≤ B₀ · (D.length + 1)^(StCAS_piece D v + 1)`!
    AND every node carries a sound `O(1)`-maintained `SuppBox` (`suppBoxNode_sound`)! -/
theorem theorem_stcas_piece_unconditional_bound
    (D : S8S10DAG) (hV : ValidS8S10DAG D) (B₀ : Nat) (hB0 : 1 ≤ B₀) (hAt : AtomPieceBound D B₀) :
    ∀ v : Nat, v < D.length →
      P (evalNode D v) ≤ B₀ * (v + 1) * (D.length + 1) ^ (StCAS_piece D v) ∧
      P (evalNode D v) ≤ B₀ * (D.length + 1) ^ (StCAS_piece D v + 1) := by
  let M := D.length + 1
  have hmain : ∀ v : Nat, v < D.length →
      P (evalNode D v) ≤ B₀ * (v + 1) * M ^ (StCAS_piece D v) := by
    intro v
    induction v using natStrongInd with
    | step v ih =>
      intro hvlen
      have hM2 : 2 ≤ M := by simp only [M]; omega
      have hM1 : 1 ≤ M := by omega
      cases hget : D[v]? with
      | none =>
        have hEv : evalNode D v = PAHomeo.id := by unfold evalNode evalNodeFuel; rw [hget]
        rw [hEv, P_id]
        have h1 : 1 ≤ B₀ * (v + 1) := by
          calc 1 = 1 * 1 := rfl
               _ ≤ B₀ * (v + 1) := Nat.mul_le_mul hB0 (by omega)
        calc 1 = 1 * 1 := rfl
             _ ≤ (B₀ * (v + 1)) * M ^ (StCAS_piece D v) :=
                 Nat.mul_le_mul h1 (pow_pos_of_pos hM1 _)
      | some nd =>
        have hvnd := hV v nd hget
        cases nd with
        | atom g =>
          have hEv : evalNode D v = g := by unfold evalNode evalNodeFuel; rw [hget]
          have hSt : StCAS_piece D v = 0 := by unfold StCAS_piece stcasPieceFuel; rw [hget]
          rw [hEv, hSt, Nat.pow_zero, Nat.mul_one]
          have hg := hAt v g hget
          calc P g ≤ B₀ := hg
               _ = B₀ * 1 := (Nat.mul_one B₀).symm
               _ ≤ B₀ * (v + 1) := Nat.mul_le_mul_left B₀ (by omega)
        | inv u =>
          dsimp only at hvnd
          have hEv : evalNode D v = (evalNode D u).inv := by
            conv => lhs; unfold evalNode evalNodeFuel; rw [hget]
            dsimp only; congr 1
            exact evalNodeFuel_eq_of_gt hV v (u + 1) u hvnd (Nat.lt_succ_self u)
          have hSt : StCAS_piece D v = StCAS_piece D u := by
            conv => lhs; unfold StCAS_piece stcasPieceFuel; rw [hget]
            exact stcasPieceFuel_eq_of_gt hV v (u + 1) u hvnd (Nat.lt_succ_self u)
          rw [hEv, P_inv, hSt]
          have ihu := ih u hvnd (by omega)
          exact Nat.le_trans ihu
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ (by omega)))
        | lift m u =>
          dsimp only at hvnd
          have hEv : evalNode D v = (evalNode D u).lift m := by
            conv => lhs; unfold evalNode evalNodeFuel; rw [hget]
            dsimp only; congr 1
            exact evalNodeFuel_eq_of_gt hV v (u + 1) u hvnd (Nat.lt_succ_self u)
          have hSt : StCAS_piece D v = StCAS_piece D u := by
            conv => lhs; unfold StCAS_piece stcasPieceFuel; rw [hget]
            exact stcasPieceFuel_eq_of_gt hV v (u + 1) u hvnd (Nat.lt_succ_self u)
          rw [hEv, hSt]
          have ihu := ih u hvnd (by omega)
          have hlift := P_lift_le m (evalNode D u)
          have h1 : 1 ≤ B₀ * M ^ (StCAS_piece D u) :=
            Nat.mul_le_mul hB0 (pow_pos_of_pos hM1 _)
          have hstep : B₀ * (u + 1) * M ^ (StCAS_piece D u) + B₀ * M ^ (StCAS_piece D u) =
              B₀ * (u + 2) * M ^ (StCAS_piece D u) := by
            rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
            congr 1
            calc (u + 1) * M ^ (StCAS_piece D u) + M ^ (StCAS_piece D u)
                = (u + 1) * M ^ (StCAS_piece D u) + 1 * M ^ (StCAS_piece D u) := by rw [Nat.one_mul]
              _ = ((u + 1) + 1) * M ^ (StCAS_piece D u) := (Nat.add_mul (u + 1) 1 _).symm
              _ = (u + 2) * M ^ (StCAS_piece D u) := by congr 1
          have hle2 : B₀ * (u + 2) * M ^ (StCAS_piece D u) ≤ B₀ * (v + 1) * M ^ (StCAS_piece D u) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ (by omega))
          omega
        | cat u w =>
          dsimp only at hvnd
          have hEv : evalNode D v = (evalNode D u).diagComp (evalNode D w) := by
            conv => lhs; unfold evalNode evalNodeFuel; rw [hget]
            dsimp only; congr 1
            · exact evalNodeFuel_eq_of_gt hV v (u + 1) u hvnd.1 (Nat.lt_succ_self u)
            · exact evalNodeFuel_eq_of_gt hV v (w + 1) w hvnd.2 (Nat.lt_succ_self w)
          have hSt_eq : StCAS_piece D v =
              (if P ((evalNode D u).diagComp (evalNode D w)) ≤ Nat.max (P (evalNode D u)) (P (evalNode D w))
               then Nat.max (StCAS_piece D u) (StCAS_piece D w)
               else if StCAS_piece D u = StCAS_piece D w then StCAS_piece D u + 1
               else Nat.max (StCAS_piece D u) (StCAS_piece D w)) := by
            conv => lhs; unfold StCAS_piece stcasPieceFuel; rw [hget]
            dsimp only
            rw [stcasPieceFuel_eq_of_gt hV v (u + 1) u hvnd.1 (Nat.lt_succ_self u),
                stcasPieceFuel_eq_of_gt hV v (w + 1) w hvnd.2 (Nat.lt_succ_self w)]
            rfl
          have ihu := ih u hvnd.1 (by omega)
          have ihw := ih w hvnd.2 (by omega)
          rw [hEv, hSt_eq]
          by_cases hnonamp : P ((evalNode D u).diagComp (evalNode D w)) ≤
              Nat.max (P (evalNode D u)) (P (evalNode D w))
          · rw [if_pos hnonamp]
            have h1 : P (evalNode D u) ≤ B₀ * (v + 1) * M ^ (Nat.max (StCAS_piece D u) (StCAS_piece D w)) :=
              Nat.le_trans ihu (Nat.mul_le_mul (Nat.mul_le_mul_left B₀ (by omega))
                (pow_mono_exp hM1 (Nat.le_max_left _ _)))
            have h2 : P (evalNode D w) ≤ B₀ * (v + 1) * M ^ (Nat.max (StCAS_piece D u) (StCAS_piece D w)) :=
              Nat.le_trans ihw (Nat.mul_le_mul (Nat.mul_le_mul_left B₀ (by omega))
                (pow_mono_exp hM1 (Nat.le_max_right _ _)))
            have hmax : Nat.max (P (evalNode D u)) (P (evalNode D w)) ≤
                B₀ * (v + 1) * M ^ (Nat.max (StCAS_piece D u) (StCAS_piece D w)) :=
              Nat.max_le.mpr ⟨h1, h2⟩
            exact Nat.le_trans hnonamp hmax
          · rw [if_neg hnonamp]
            have hsub : P ((evalNode D u).diagComp (evalNode D w)) ≤ P (evalNode D u) + P (evalNode D w) := by
              unfold PAHomeo.diagComp; have := P_comp_subadd (evalNode D w) (evalNode D u); omega
            by_cases heq : StCAS_piece D u = StCAS_piece D w
            · rw [if_pos heq]
              rw [← heq] at ihw
              have hsum : P (evalNode D u) + P (evalNode D w) ≤
                  B₀ * (u + w + 2) * M ^ (StCAS_piece D u) := by
                have hadd : B₀ * (u + 1) * M ^ (StCAS_piece D u) + B₀ * (w + 1) * M ^ (StCAS_piece D u) =
                    B₀ * (u + w + 2) * M ^ (StCAS_piece D u) := by
                  rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
                omega
              have hmul_le : u + w + 2 ≤ (v + 1) * M := by
                have h2v : u + w + 2 ≤ (v + 1) * 2 := by omega
                exact Nat.le_trans h2v (Nat.mul_le_mul_left (v + 1) hM2)
              have hpow : B₀ * (u + w + 2) * M ^ (StCAS_piece D u) ≤
                  B₀ * (v + 1) * M ^ (StCAS_piece D u + 1) := by
                calc B₀ * (u + w + 2) * M ^ (StCAS_piece D u)
                    ≤ B₀ * ((v + 1) * M) * M ^ (StCAS_piece D u) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ hmul_le)
                  _ = B₀ * (v + 1) * (M ^ (StCAS_piece D u) * M) := by
                      rw [← Nat.mul_assoc B₀ (v + 1) M, Nat.mul_assoc (B₀ * (v + 1)) M,
                          Nat.mul_comm M (M ^ (StCAS_piece D u))]
                  _ = B₀ * (v + 1) * M ^ (StCAS_piece D u + 1) := by rw [Nat.pow_succ]
              exact Nat.le_trans hsub (Nat.le_trans hsum hpow)
            · rw [if_neg heq]
              by_cases hlt : StCAS_piece D u < StCAS_piece D w
              · have hmax_eq : Nat.max (StCAS_piece D u) (StCAS_piece D w) = StCAS_piece D w :=
                  Nat.max_eq_right (Nat.le_of_lt hlt)
                rw [hmax_eq]
                obtain ⟨r, hr⟩ : ∃ r, StCAS_piece D w = r + 1 := ⟨StCAS_piece D w - 1, by omega⟩
                have hu_pow : (u + 1) * M ^ (StCAS_piece D u) ≤ M ^ (StCAS_piece D w) := by
                  have h1 : M ^ (StCAS_piece D u) ≤ M ^ r := pow_mono_exp hM1 (by omega)
                  have h2 : u + 1 ≤ M := by simp only [M]; omega
                  calc (u + 1) * M ^ (StCAS_piece D u)
                      ≤ M * M ^ r := Nat.mul_le_mul h2 h1
                    _ = M ^ r * M := Nat.mul_comm _ _
                    _ = M ^ (StCAS_piece D w) := by rw [hr, Nat.pow_succ]
                have hu_le : B₀ * (u + 1) * M ^ (StCAS_piece D u) ≤ B₀ * M ^ (StCAS_piece D w) := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B₀ hu_pow
                have hstep : B₀ * M ^ (StCAS_piece D w) + B₀ * (w + 1) * M ^ (StCAS_piece D w) =
                    B₀ * (w + 2) * M ^ (StCAS_piece D w) := by
                  rw [Nat.mul_assoc B₀ (w + 1), Nat.mul_assoc B₀ (w + 2), ← Nat.mul_add]
                  congr 1
                  calc M ^ (StCAS_piece D w) + (w + 1) * M ^ (StCAS_piece D w)
                      = 1 * M ^ (StCAS_piece D w) + (w + 1) * M ^ (StCAS_piece D w) := by rw [Nat.one_mul]
                    _ = (1 + (w + 1)) * M ^ (StCAS_piece D w) := (Nat.add_mul 1 (w + 1) _).symm
                    _ = (w + 2) * M ^ (StCAS_piece D w) := by congr 1; omega
                have hle2 : B₀ * (w + 2) * M ^ (StCAS_piece D w) ≤
                    B₀ * (v + 1) * M ^ (StCAS_piece D w) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ (by omega))
                omega
              · have hgt : StCAS_piece D w < StCAS_piece D u := by omega
                have hmax_eq : Nat.max (StCAS_piece D u) (StCAS_piece D w) = StCAS_piece D u :=
                  Nat.max_eq_left (Nat.le_of_lt hgt)
                rw [hmax_eq]
                obtain ⟨r, hr⟩ : ∃ r, StCAS_piece D u = r + 1 := ⟨StCAS_piece D u - 1, by omega⟩
                have hw_pow : (w + 1) * M ^ (StCAS_piece D w) ≤ M ^ (StCAS_piece D u) := by
                  have h1 : M ^ (StCAS_piece D w) ≤ M ^ r := pow_mono_exp hM1 (by omega)
                  have h2 : w + 1 ≤ M := by simp only [M]; omega
                  calc (w + 1) * M ^ (StCAS_piece D w)
                      ≤ M * M ^ r := Nat.mul_le_mul h2 h1
                    _ = M ^ r * M := Nat.mul_comm _ _
                    _ = M ^ (StCAS_piece D u) := by rw [hr, Nat.pow_succ]
                have hw_le : B₀ * (w + 1) * M ^ (StCAS_piece D w) ≤ B₀ * M ^ (StCAS_piece D u) := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B₀ hw_pow
                have hstep : B₀ * (u + 1) * M ^ (StCAS_piece D u) + B₀ * M ^ (StCAS_piece D u) =
                    B₀ * (u + 2) * M ^ (StCAS_piece D u) := by
                  rw [Nat.mul_assoc B₀ (u + 1), Nat.mul_assoc B₀ (u + 2), ← Nat.mul_add]
                  congr 1
                  calc (u + 1) * M ^ (StCAS_piece D u) + M ^ (StCAS_piece D u)
                      = (u + 1) * M ^ (StCAS_piece D u) + 1 * M ^ (StCAS_piece D u) := by rw [Nat.one_mul]
                    _ = ((u + 1) + 1) * M ^ (StCAS_piece D u) := (Nat.add_mul (u + 1) 1 _).symm
                    _ = (u + 2) * M ^ (StCAS_piece D u) := by congr 1
                have hle2 : B₀ * (u + 2) * M ^ (StCAS_piece D u) ≤
                    B₀ * (v + 1) * M ^ (StCAS_piece D u) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ (by omega))
                omega
  intro v hv
  have h1 := hmain v hv
  refine ⟨h1, ?_⟩
  have hvM : v + 1 ≤ M := by simp only [M]; omega
  calc P (evalNode D v)
      ≤ B₀ * (v + 1) * M ^ (StCAS_piece D v) := h1
    _ ≤ B₀ * M * M ^ (StCAS_piece D v) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ hvM)
    _ = B₀ * (M ^ (StCAS_piece D v) * M) := by
        rw [Nat.mul_assoc B₀ M, Nat.mul_comm M (M ^ (StCAS_piece D v))]
    _ = B₀ * M ^ (StCAS_piece D v + 1) := by rw [Nat.pow_succ]

/-! ============================================================================
    PART 5 — Grand Master Synthesis (`track37e_breakpoint_support_interval_algebra_master`)
    ============================================================================ -/

/-- **TRACK 37E GRAND MASTER SYNTHESIS (`track37e_breakpoint_support_interval_algebra_master`)**:
    Unified machine-checked certification of all 6 pillars of the Exact Breakpoint-Support
    Interval Algebra on Thompson's group `F_{ℝ₊}` (`PAHomeo`):
    1. **Exact Dyadic Support-Interval Algebra & Minimality**:
       `g.exactSuppBox` is sound AND minimal for every `g ≠ id`, with exact `O(1)` sound
       composition laws under `Id`, `Inv`, `Cat`, `Lift`, `Pow`, `Conj`, and exact
       geometric conjugation image `[g(lo_h), g(hi_h)]` for `h ∈ ker(sh_∞)`;
    2. **Disjoint-Support Commutativity & General Cut-Point Seam Decoupling**:
       `b₁.hi ≤ b₂.lo ∧ b₁.sh = 0 → g₁ ∘ g₂ = g₂ ∘ g₁ ∧ ∀ x, J(g₁ ∘ g₂)(x) = J g₁(x) + J g₂(x)`
       (plus zero-collision/zero-cancellation `B(g₁ ∘ g₂) = B(g₁) + B(g₂)` when `b₁.hi < b₂.lo`);
    3. **Exact Local-`id` Stripping & Right 1-Jet Preservation (`[lo_dy, hi_dy)`)**:
       `p < lo_dy(u₁) ∨ (hi_dy(u₁) ≤ p ∧ sh_∞(u₁) = 0)` implies `(u₁ · u₂)(p) = u₂(p)` AND
       `(u₁ · u₂).rSlope p = u₂.rSlope p` in `O(1)` without evaluating `u₁`;
    4. **Online `RopeExpr.stripCore` Soundness, `Q_active_core` Wrapper-Cascade Collapse, &
       Kernel-Certified Sub-Slot Witness (`subSlotU` on `[3/4, 9/4) ⊂ [0, 3)`)**;
    5. **Exact Active-Domain Subadditivity & Zero Active-Breakpoint Birth Under Inert Wrappers**;
    6. **Exact S8S10 Breakpoint-Birth/Death Upper Bounds & Hypothesis-Free `StCAS_piece` Closure**
       (`P(evalNode D v) ≤ B₀ · (|D| + 1)^(StCAS_piece D v + 1)` with sound `suppBoxNode`)! -/
theorem track37e_breakpoint_support_interval_algebra_master :
    -- (1) Exact support box soundness, minimality, and exact geometric conjugation
    ((∀ g : PAHomeo, g.exactSuppBox.Sound g) ∧
     (∀ g : PAHomeo, g ≠ PAHomeo.id → ∀ b : SuppBox, b.Sound g →
        b.lo ≤ g.loDy ∧ g.hiDy ≤ b.hi ∧ b.sh = g.tailShift) ∧
     (∀ g h : PAHomeo, ∀ bh : SuppBox, bh.Sound h → bh.sh = Dyad.zero →
        (SuppBox.conjExact g bh).Sound (g.conj h))) ∧
    -- (2) Disjoint-support commutativity & general cut-point cocycle seam
    (∀ b₁ b₂ : SuppBox, ∀ g₁ g₂ : PAHomeo,
      b₁.Sound g₁ → b₂.Sound g₂ → b₁.sh = Dyad.zero → b₁.hi ≤ b₂.lo →
      g₁.comp g₂ = g₂.comp g₁ ∧
      (∀ x : Dyad, J (g₁.comp g₂) x = J g₁ x + J g₂ x) ∧
      (b₁.hi < b₂.lo → B (g₁.comp g₂) = B g₁ + B g₂)) ∧
    -- (3) Exact local-`id` stripping & right 1-jet preservation on `[lo_dy, hi_dy)`
    (∀ u₁ u₂ : PAHomeo, ∀ p : Dyad, Dyad.zero ≤ p →
      (p < u₁.loDy ∨ (u₁.hiDy ≤ p ∧ u₁.tailShift = Dyad.zero)) →
      (u₁.diagComp u₂).eval p = u₂.eval p ∧
      (u₁.diagComp u₂).rSlope p = u₂.rSlope p) ∧
    -- (4) Recursive `stripCore` soundness, `Q_active_core` cascade collapse, & sub-slot witness
    ((∀ e : RopeExpr, ∀ p : Dyad, Dyad.zero ≤ p →
        (e.stripCore p).eval.eval p = e.eval.eval p ∧
        (e.stripCore p).eval.rSlope p = e.eval.rSlope p) ∧
     (∀ us : List RopeExpr, ∀ core : RopeExpr, ∀ p : Dyad, Dyad.zero ≤ p →
        (∀ u ∈ us, u.suppBox.isInertAt p = true) →
        (wrapCascade us core).stripCore p = core.stripCore p) ∧
     (subSlotU ≠ PAHomeo.id ∧ subSlotU.tailShift = Dyad.zero ∧
      subSlotU.hiDy = Dyad.mkNorm 9 2 ∧ Dyad.mkNorm 5 1 < Dyad.ofNat 3 ∧
      subSlotU.exactSuppBox.isInertAt (Dyad.mkNorm 5 1) = true)) ∧
    -- (5) Active-domain subadditivity & zero active-breakpoint birth under inert wrappers
    ((∀ I : QueryInterval, ∀ g h : PAHomeo,
        P_I I (g.comp h) + 1 ≤ P_I I h + P_I (I.image h) g) ∧
     (∀ b : SuppBox, ∀ u₁ u₂ : PAHomeo, ∀ I : QueryInterval,
        b.Sound u₁ → b.InertOnInterval I →
        B_I I (u₁.diagComp u₂) = B_I I u₂ ∧ P_I I (u₁.diagComp u₂) = P_I I u₂)) ∧
    -- (6) Hypothesis-free `StCAS_piece` DAG bound + sound `O(1)` `suppBoxNode`
    (∀ D : S8S10DAG, ValidS8S10DAG D → ∀ B₀ : Nat, 1 ≤ B₀ → AtomPieceBound D B₀ →
      ∀ v : Nat, v < D.length →
        (suppBoxNode D v).Sound (evalNode D v) ∧
        P (evalNode D v) ≤ B₀ * (D.length + 1) ^ (StCAS_piece D v + 1)) := by
  refine ⟨⟨PAHomeo.exactSuppBox_sound,
           fun _ hne _ hb => PAHomeo.exactSuppBox_minimal hne hb,
           fun g _ _ hh hsh => SuppBox.conjExact_sound g hh hsh⟩,
          fun _ _ _ _ h1 h2 hsh hdisj =>
            ⟨theorem_disjoint_support_comm h1 h2 hsh hdisj,
             (theorem_disjoint_support_cocycle_seam h1 h2 hdisj).1,
             fun hlt => ((theorem_disjoint_support_cocycle_seam h1 h2 hdisj).2.2.2.2 hlt).2.2.1⟩,
          theorem_local_id_stripping.2.2,
          ⟨fun e _ hp0 => theorem_stripCore_sound e hp0,
           fun us core _ hp0 hall => (theorem_active_core_wrapper_cascade_collapse us core hp0 hall).1,
           ⟨subSlotU_properties.1, subSlotU_properties.2.1, subSlotU_properties.2.2.2.1,
            subSlotU_properties.2.2.2.2.1, subSlotU_properties.2.2.2.2.2⟩⟩,
          ⟨fun I g h => (theorem_active_interval_subadd I g h).2.1,
           fun _ _ u₂ I hb hin =>
             ⟨(theorem_inert_wrapper_zero_active_birth hb I hin u₂).2.2.2.1,
              (theorem_inert_wrapper_zero_active_birth hb I hin u₂).2.2.2.2⟩⟩,
          fun D hV B₀ hB0 hAt v hv =>
            ⟨suppBoxNode_sound hV v,
             (theorem_stcas_piece_unconditional_bound D hV B₀ hB0 hAt v hv).2⟩⟩

end S8S10.BreakpointSupportIntervalAlgebra

