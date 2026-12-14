/-!
# Sprint 35 — Track 35B (`Candidate 101` / `s8s10-cdd101`):
# Division I (Algebraic & Categorical Foundations):
# Log-Slope Breakpoint 1-Cocycle Algebra `J_g ∈ Z¹(F, Div(ℤ[1/2]₊))`

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`,
zero custom axioms, zero `native_decide`; standard Lean 4 axioms only).

Bridges the algebraic gulf between coarse abelianization `χ : F → ℤ²`
(which kills all of `[F, F]`) and full untamed elements `g ∈ F` via the exact
group-cohomology 1-cocycle of log-slope breakpoint jumps
`J_g(x) = log₂ g'_+(x) - log₂ g'_-(x)` on piecewise-dyadic-affine homeomorphisms
of `ℝ₊ = [0, ∞)`:

- **Part 1:** Exact reduced dyadic rationals `Dyad` (`ℤ[1/2]`), strict total order,
  abelian group arithmetic, exact dyadic scaling `2^s · x`, and midpoint density.
- **Part 2:** Canonical strictly sorted positive nonzero knot lists, exact divisor
  merge `mergeKnots` with exact breakpoint deficit & variation subadditivity,
  and finitely supported integer divisors `FinDivisor`.
- **Part 3:** Piecewise-dyadic-affine homeomorphism group `PAHomeo` (`F_{ℝ₊}`),
  explicit affine pieces & continuity, exact right/left log-derivatives, exact
  composition `comp`, exact inverse `inv`, canonical extensionality, abelianization
  `χ`, and Thompson generators `x_m, x_m⁻¹`, `bshift`, & defining relation
  `x_m ∘ x_n ∘ x_m⁻¹ = x_{n+1}` (`m < n`).
- **Part 4:** Log-slope jump 1-cocycle `J_g`, pullback `F`-module action `h^* D`,
  exact 1-cocycle identity `J (g ∘ h) x = J h x + J g (h x)`, inverse cocycle
  identity `J (g⁻¹) x = - J g (g⁻¹ x)`, endpoint-abelianization conservation law
  `∑ J_g = -a₀(g)`, and cohomology non-triviality `[J] ≠ 0 ∈ H¹(F, Div)`.
- **Part 5:** Faithfulness on `[F, F]` (and full injectivity on `F`), breakpoint
  count `B(g)` & total log-slope variation `V(g)`, exact collision/cancellation
  breakpoint identity, and unconditional subadditivity & inversion invariance.
- **Part 6:** Topological closed support, computable overlap pairing `⟨J_g, J_h⟩_ov`,
  zero-overlap exact additivity, disjoint-support commutativity & exact additivity,
  concrete commutator witness `c = [x₀, x₁] ∈ [F, F]` (`χ(c) = (0,0)`, `B(c) = 3`,
  `V(c) = 4`), concrete disjoint commutator pair `[x₀, x₁]` & `[x₅, x₆]`, and
  unified master theorem.
-/

namespace S8S10.BreakpointCocycleAlgebra

/-! ============================================================================
    PART 1 — Exact Reduced Dyadic Rationals `Dyad` (`ℤ[1/2]`)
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

theorem pow2_ne_zero (n : Nat) : pow2 n ≠ 0 := by
  have h := pow2_pos n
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

/-- Canonical reduced dyadic rational representing `num / 2^exp ∈ ℤ[1/2]`.
    Uniqueness invariant: either `exp = 0` or `num` is odd (`num % 2 ≠ 0`). -/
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

/-- Fundamental cross-multiplication extensionality for canonical `Dyad`:
    two reduced dyadics with equal rational value are definitionally identical. -/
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
  | zero =>
    simp [Dyad.mkNorm]
  | succ k ih =>
    unfold Dyad.mkNorm
    split
    · next h =>
      have hih := ih (p / 2)
      have hp : p = (p / 2) * 2 := by omega
      rw [pow2_succ, ← Int.mul_assoc, hih, Int.mul_right_comm, ← hp]
    · simp

theorem Dyad.mkNorm_eq_of_val {p q : Int} {k m : Nat}
    (h : p * pow2 m = q * pow2 k) : Dyad.mkNorm p k = Dyad.mkNorm q m := by
  apply Dyad.ext_val
  have hp := Dyad.mkNorm_spec p k
  have hq := Dyad.mkNorm_spec q m
  apply int_mul_cancel_pos_right (pow2_pos k)
  apply int_mul_cancel_pos_right (pow2_pos m)
  calc
    (Dyad.mkNorm p k).num * pow2 (Dyad.mkNorm q m).exp * pow2 k * pow2 m
        = ((Dyad.mkNorm p k).num * pow2 k) * pow2 (Dyad.mkNorm q m).exp * pow2 m := by
          rw [Int.mul_right_comm (Dyad.mkNorm p k).num]
    _ = (p * pow2 (Dyad.mkNorm p k).exp) * pow2 (Dyad.mkNorm q m).exp * pow2 m := by rw [hp]
    _ = (p * pow2 m) * pow2 (Dyad.mkNorm p k).exp * pow2 (Dyad.mkNorm q m).exp := by ac_rfl
    _ = (q * pow2 k) * pow2 (Dyad.mkNorm p k).exp * pow2 (Dyad.mkNorm q m).exp := by rw [h]
    _ = (q * pow2 (Dyad.mkNorm q m).exp) * pow2 (Dyad.mkNorm p k).exp * pow2 k := by ac_rfl
    _ = ((Dyad.mkNorm q m).num * pow2 m) * pow2 (Dyad.mkNorm p k).exp * pow2 k := by rw [← hq]
    _ = (Dyad.mkNorm q m).num * pow2 (Dyad.mkNorm p k).exp * pow2 k * pow2 m := by
          rw [Int.mul_right_comm (Dyad.mkNorm q m).num, Int.mul_right_comm _ (pow2 m)]

def Dyad.ofInt (z : Int) : Dyad := ⟨z, 0, Or.inl rfl⟩
def Dyad.ofNat (n : Nat) : Dyad := Dyad.ofInt (n : Int)
def Dyad.zero : Dyad := Dyad.ofInt 0
def Dyad.one : Dyad := Dyad.ofInt 1

/-- Strict order on `Dyad`: `a < b ↔ a.num * 2^b.exp < b.num * 2^a.exp`. -/
def Dyad.lt (a b : Dyad) : Prop :=
  a.num * pow2 b.exp < b.num * pow2 a.exp

/-- Non-strict order on `Dyad`: `a ≤ b ↔ a.num * 2^b.exp ≤ b.num * 2^a.exp`. -/
def Dyad.le (a b : Dyad) : Prop :=
  a.num * pow2 b.exp ≤ b.num * pow2 a.exp

instance : LT Dyad := ⟨Dyad.lt⟩
instance : LE Dyad := ⟨Dyad.le⟩

instance (a b : Dyad) : Decidable (Dyad.lt a b) :=
  inferInstanceAs (Decidable (a.num * pow2 b.exp < b.num * pow2 a.exp))

instance (a b : Dyad) : Decidable (Dyad.le a b) :=
  inferInstanceAs (Decidable (a.num * pow2 b.exp ≤ b.num * pow2 a.exp))

instance (a b : Dyad) : Decidable (a < b) :=
  inferInstanceAs (Decidable (Dyad.lt a b))

instance (a b : Dyad) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (Dyad.le a b))

theorem Dyad.le_refl (a : Dyad) : a ≤ a := Int.le_refl _

theorem Dyad.lt_irrefl (a : Dyad) : ¬ (a < a) := Int.lt_irrefl _

theorem Dyad.le_of_lt {a b : Dyad} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem Dyad.le_antisymm {a b : Dyad} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Dyad.ext_val (Int.le_antisymm h1 h2)

theorem Dyad.lt_asymm {a b : Dyad} (h : a < b) : ¬ (b < a) := by
  intro h2
  exact Int.lt_irrefl _ (Int.lt_trans h h2)

theorem Dyad.ne_of_lt {a b : Dyad} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact Dyad.lt_irrefl a h

theorem Dyad.lt_trans {a b c : Dyad} (h1 : a < b) (h2 : b < c) : a < c := by
  apply int_lt_of_mul_pos_right (pow2_pos b.exp)
  have m1 : a.num * pow2 b.exp * pow2 c.exp < b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_lt_mul_of_pos_right h1 (pow2_pos c.exp)
  have m2 : b.num * pow2 c.exp * pow2 a.exp < c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_lt_mul_of_pos_right h2 (pow2_pos a.exp)
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  have heq : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp :=
    Int.mul_right_comm b.num _ _
  rw [heq] at m1
  exact Int.lt_trans m1 m2

theorem Dyad.le_trans {a b c : Dyad} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply int_le_of_mul_pos_right (pow2_pos b.exp)
  have m1 : a.num * pow2 b.exp * pow2 c.exp ≤ b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos c.exp))
  have m2 : b.num * pow2 c.exp * pow2 a.exp ≤ c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos a.exp))
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  have heq : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp :=
    Int.mul_right_comm b.num _ _
  rw [heq] at m1
  exact Int.le_trans m1 m2

theorem Dyad.lt_of_lt_of_le {a b c : Dyad} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply int_lt_of_mul_pos_right (pow2_pos b.exp)
  have m1 : a.num * pow2 b.exp * pow2 c.exp < b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_lt_mul_of_pos_right h1 (pow2_pos c.exp)
  have m2 : b.num * pow2 c.exp * pow2 a.exp ≤ c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos a.exp))
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  have heq : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp :=
    Int.mul_right_comm b.num _ _
  rw [heq] at m1
  exact Int.lt_of_lt_of_le m1 m2

theorem Dyad.lt_of_le_of_lt {a b c : Dyad} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply int_lt_of_mul_pos_right (pow2_pos b.exp)
  have m1 : a.num * pow2 b.exp * pow2 c.exp ≤ b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos c.exp))
  have m2 : b.num * pow2 c.exp * pow2 a.exp < c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_lt_mul_of_pos_right h2 (pow2_pos a.exp)
  rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
  have heq : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp :=
    Int.mul_right_comm b.num _ _
  rw [heq] at m1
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
  change (0 : Int) * pow2 a.exp ≤ a.num * pow2 0 ↔ 0 ≤ a.num
  simp

theorem Dyad.zero_lt_iff (a : Dyad) : Dyad.zero < a ↔ 0 < a.num := by
  change (0 : Int) * pow2 a.exp < a.num * pow2 0 ↔ 0 < a.num
  simp

/-- Exact dyadic addition. -/
def Dyad.add (a b : Dyad) : Dyad :=
  Dyad.mkNorm (a.num * pow2 b.exp + b.num * pow2 a.exp) (a.exp + b.exp)

/-- Exact dyadic negation. -/
def Dyad.neg (a : Dyad) : Dyad :=
  ⟨-a.num, a.exp, by
    rcases a.reduced with h0 | hodd
    · exact Or.inl h0
    · exact Or.inr (by omega)⟩

/-- Exact dyadic subtraction. -/
def Dyad.sub (a b : Dyad) : Dyad :=
  Dyad.add a (Dyad.neg b)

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
        = ((a + b).num * pow2 (a.exp + b.exp)) * pow2 (b + a).exp :=
          Int.mul_right_comm _ _ _
    _ = (a.num * pow2 b.exp + b.num * pow2 a.exp) * pow2 (a + b).exp * pow2 (b + a).exp := by
          rw [ha]
    _ = (b.num * pow2 a.exp + a.num * pow2 b.exp) * pow2 (b + a).exp * pow2 (a + b).exp := by
          rw [Int.add_comm (a.num * pow2 b.exp), Int.mul_right_comm]
    _ = ((b + a).num * pow2 (a.exp + b.exp)) * pow2 (a + b).exp := by rw [← hb]
    _ = (b + a).num * pow2 (a + b).exp * pow2 (a.exp + b.exp) :=
          Int.mul_right_comm _ _ _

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
  have h0 : a.num * pow2 a.exp + (-a.num) * pow2 a.exp = 0 := by
    rw [Int.neg_mul]; omega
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

theorem Dyad.sub_add_sub (a b c : Dyad) : (b - a) + (c - b) = c - a := by
  rw [Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg]
  rw [Dyad.add_comm b (-a), Dyad.add_assoc, ← Dyad.add_assoc b, Dyad.add_comm b c,
      Dyad.add_assoc c b (-b), Dyad.add_neg_self, Dyad.add_zero, Dyad.add_comm]

theorem Dyad.neg_neg (a : Dyad) : -(-a) = a := by
  apply Dyad.ext
  · simp [Dyad.neg_num]
  · rfl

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
    rw [Dyad.add_zero, Dyad.add_sub_cancel] at h1
    exact h1
  · intro h
    have h1 := Dyad.add_lt_add_right (-a) h
    rw [Dyad.add_neg_self, ← Dyad.sub_eq_add_neg] at h1
    exact h1

theorem Dyad.sub_nonneg_iff (a b : Dyad) : Dyad.zero ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := Dyad.add_le_add_left a h
    rw [Dyad.add_zero, Dyad.add_sub_cancel] at h1
    exact h1
  · intro h
    have h1 := Dyad.add_le_add_right (-a) h
    rw [Dyad.add_neg_self, ← Dyad.sub_eq_add_neg] at h1
    exact h1

/-- Exact dyadic scaling `2^s · x` for any `s : Int` and `x : Dyad`. -/
def Dyad.mulPow2 (s : Int) (x : Dyad) : Dyad :=
  if s ≥ 0 then
    Dyad.mkNorm (x.num * pow2 s.toNat) x.exp
  else
    Dyad.mkNorm x.num (x.exp + (-s).toNat)

theorem Dyad.mulPow2_nonneg_spec {s : Int} (hs : 0 ≤ s) (x : Dyad) :
    (Dyad.mulPow2 s x).num * pow2 x.exp =
      x.num * pow2 s.toNat * pow2 (Dyad.mulPow2 s x).exp := by
  unfold Dyad.mulPow2
  rw [if_pos hs]
  exact Dyad.mkNorm_spec _ _

theorem Dyad.mulPow2_neg_spec {s : Int} (hs : s < 0) (x : Dyad) :
    (Dyad.mulPow2 s x).num * pow2 (x.exp + (-s).toNat) =
      x.num * pow2 (Dyad.mulPow2 s x).exp := by
  unfold Dyad.mulPow2
  have hns : ¬ (s ≥ 0) := by omega
  rw [if_neg hns]
  exact Dyad.mkNorm_spec _ _

/-- Unified scaling specification for any `s : Int` written using non-negative
    exponents `p, n : Nat` with `s = (p : Int) - (n : Int)`. -/
theorem Dyad.mulPow2_spec_diff (s : Int) (p n : Nat) (hspn : s = (p : Int) - (n : Int)) (x : Dyad) :
    (Dyad.mulPow2 s x).num * pow2 (x.exp + n) =
      x.num * pow2 p * pow2 (Dyad.mulPow2 s x).exp := by
  by_cases hs : 0 ≤ s
  · have h := Dyad.mulPow2_nonneg_spec hs x
    have hpn : p = s.toNat + n := by omega
    rw [pow2_add x.exp n, ← Int.mul_assoc, h, hpn, pow2_add s.toNat n]
    ac_rfl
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
            rw [pow2_add x.exp (ns + nt), pow2_add ns nt, pow2_add y.exp ns, pow2_add x.exp nt]
            ac_rfl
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
  have h1 : 0 < x.num * pow2 p := Int.mul_pos hx (pow2_pos p)
  exact Int.mul_pos h1 (pow2_pos (Dyad.mulPow2 s x).exp)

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

/-- Strict monotonicity of `s ↦ 2^s · x` for positive `x > 0`. -/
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
    rw [ht, pow2_succ]
    have hp := pow2_pos d
    omega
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

/-- Exact dyadic midpoint `(a + b) / 2`, witnessing order-density of `ℤ[1/2]`. -/
def Dyad.midpoint (a b : Dyad) : Dyad :=
  Dyad.mulPow2 (-1) (a + b)

theorem Dyad.midpoint_double (a b : Dyad) :
    Dyad.midpoint a b + Dyad.midpoint a b = a + b := by
  have h2 : Dyad.mulPow2 1 (Dyad.midpoint a b) = a + b := by
    unfold Dyad.midpoint
    rw [Dyad.mulPow2_mulPow2]
    exact Dyad.mulPow2_zero_exp (a + b)
  have hd : ∀ z : Dyad, z + z = Dyad.mulPow2 1 z := by
    intro z
    apply Dyad.ext_val
    have hadd := Dyad.add_spec z z
    have hm := Dyad.mulPow2_nonneg_spec (by omega : (0 : Int) ≤ 1) z
    apply int_mul_cancel_pos_right (pow2_pos (z.exp + z.exp))
    calc
      (z + z).num * pow2 (Dyad.mulPow2 1 z).exp * pow2 (z.exp + z.exp)
          = ((z + z).num * pow2 (z.exp + z.exp)) * pow2 (Dyad.mulPow2 1 z).exp :=
            Int.mul_right_comm _ _ _
      _ = (z.num * pow2 z.exp + z.num * pow2 z.exp) * pow2 (z + z).exp *
            pow2 (Dyad.mulPow2 1 z).exp := by rw [hadd]
      _ = (z.num * pow2 (1 : Int).toNat * pow2 (Dyad.mulPow2 1 z).exp) * pow2 z.exp *
            pow2 (z + z).exp := by
            have h1 : z.num * pow2 z.exp + z.num * pow2 z.exp =
                z.num * pow2 (1 : Int).toNat * pow2 z.exp := by
              have hp1 : pow2 (1 : Int).toNat = 2 := by decide
              rw [hp1]
              have h2z : z.num * 2 = z.num + z.num := by omega
              rw [h2z, Int.add_mul]
            rw [h1]; ac_rfl
      _ = ((Dyad.mulPow2 1 z).num * pow2 z.exp) * pow2 z.exp * pow2 (z + z).exp := by rw [← hm]
      _ = (Dyad.mulPow2 1 z).num * pow2 (z + z).exp * pow2 (z.exp + z.exp) := by
            rw [pow2_add, Int.mul_assoc (Dyad.mulPow2 1 z).num, Int.mul_right_comm]
  rw [hd, h2]

theorem Dyad.lt_midpoint {a b : Dyad} (h : a < b) : a < Dyad.midpoint a b := by
  by_cases hlt : a < Dyad.midpoint a b
  · exact hlt
  · have hle : Dyad.midpoint a b ≤ a := Dyad.not_lt.mp hlt
    have h1 : Dyad.midpoint a b + Dyad.midpoint a b ≤ a + a :=
      Dyad.le_trans (Dyad.add_le_add_right _ hle) (Dyad.add_le_add_left _ hle)
    rw [Dyad.midpoint_double] at h1
    have h2 : a + a < a + b := Dyad.add_lt_add_left a h
    exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le h2 h1))

theorem Dyad.midpoint_lt {a b : Dyad} (h : a < b) : Dyad.midpoint a b < b := by
  by_cases hlt : Dyad.midpoint a b < b
  · exact hlt
  · have hle : b ≤ Dyad.midpoint a b := Dyad.not_lt.mp hlt
    have h1 : b + b ≤ Dyad.midpoint a b + Dyad.midpoint a b :=
      Dyad.le_trans (Dyad.add_le_add_right _ hle) (Dyad.add_le_add_left _ hle)
    rw [Dyad.midpoint_double] at h1
    have h2 : a + b < b + b := Dyad.add_lt_add_right b h
    exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le h2 h1))

/-! ============================================================================
    PART 2 — Canonical Knot Lists, `mergeKnots`, and Finite Divisors `FinDivisor`
    ============================================================================ -/

/-- Strictly increasing lower-bounded knot list: every key is strictly greater
    than `lo`, and successive keys strictly increase. -/
def ChainLt : Dyad → List (Dyad × Int) → Prop
  | _, [] => True
  | lo, (x, _) :: rest => lo < x ∧ ChainLt x rest

/-- Canonical positive strictly sorted knot list (`0 < x₁ < x₂ < ... < xₙ`). -/
abbrev StrictlyPosSorted (ks : List (Dyad × Int)) : Prop :=
  ChainLt Dyad.zero ks

/-- Every knot carries a non-zero integer log-slope jump. -/
def AllNonzeroJumps : List (Dyad × Int) → Prop
  | [] => True
  | (_, j) :: rest => j ≠ 0 ∧ AllNonzeroJumps rest

theorem ChainLt.weaken {a b : Dyad} {ks : List (Dyad × Int)}
    (hab : a < b) (h : ChainLt b ks) : ChainLt a ks := by
  cases ks with
  | nil => trivial
  | cons p rest =>
    exact ⟨Dyad.lt_trans hab h.1, h.2⟩

theorem ChainLt.weaken_le {a b : Dyad} {ks : List (Dyad × Int)}
    (hab : a ≤ b) (h : ChainLt b ks) : ChainLt a ks := by
  cases ks with
  | nil => trivial
  | cons p rest =>
    exact ⟨Dyad.lt_of_le_of_lt hab h.1, h.2⟩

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

/-- Pointwise jump lookup in a knot list. -/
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
    · subst hq
      simp
    · simp [hq] at h ⊢
      exact Or.inr (ih h)

theorem lookupKnot_ne_zero_iff {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (hnz : AllNonzeroJumps ks) (q : Dyad) :
    lookupKnot ks q ≠ 0 ↔ ∃ j, (q, j) ∈ ks := by
  constructor
  · intro h
    exact ⟨lookupKnot ks q, mem_of_lookupKnot_ne_zero h⟩
  · rintro ⟨j, hm⟩
    rw [lookupKnot_mem hs hm]
    exact hnz.mem_ne_zero hm

/-- Two strictly sorted nonzero knot lists with identical lookups are identical. -/
theorem knots_ext_lookup {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hxnz : AllNonzeroJumps xs)
    (hys : ChainLt lo ys) (hynz : AllNonzeroJumps ys)
    (heq : ∀ q, lookupKnot xs q = lookupKnot ys q) : xs = ys := by
  induction xs generalizing lo ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons p rest =>
      have h0 := heq p.1
      simp [lookupKnot] at h0
      exact False.elim (hynz.1 h0.symm)
  | cons p rest ih =>
    cases ys with
    | nil =>
      have h0 := heq p.1
      simp [lookupKnot] at h0
      exact False.elim (hxnz.1 h0)
    | cons q rest' =>
      rcases Dyad.lt_trichotomy p.1 q.1 with hlt | hpk | hgt
      · have h0 := heq p.1
        have hq0 : lookupKnot (q :: rest') p.1 = 0 := by
          have hne : p.1 ≠ q.1 := Dyad.ne_of_lt hlt
          simp [lookupKnot, hne]
          exact lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hlt)
        rw [hq0] at h0
        simp [lookupKnot] at h0
        exact False.elim (hxnz.1 h0)
      · have h0 := heq p.1
        simp [lookupKnot, hpk] at h0
        have hpq : p = q := Prod.ext hpk h0
        subst hpq
        congr 1
        apply ih hxs.2 hxnz.2 hys.2 hynz.2
        intro z
        by_cases hz : z = p.1
        · subst hz
          rw [lookupKnot_of_le_lo hxs.2 (Dyad.le_refl _),
              lookupKnot_of_le_lo hys.2 (Dyad.le_refl _)]
        · have hz' := heq z
          simp [lookupKnot, hz] at hz'
          exact hz'
      · have h0 := heq q.1
        have hp0 : lookupKnot (p :: rest) q.1 = 0 := by
          have hne : q.1 ≠ p.1 := Dyad.ne_of_lt hgt
          simp [lookupKnot, hne]
          exact lookupKnot_of_le_lo hxs.2 (Dyad.le_of_lt hgt)
        rw [hp0] at h0
        simp [lookupKnot] at h0
        exact False.elim (hynz.1 h0.symm)

/-- Total signed sum of jumps in a knot list. -/
def sumJumps : List (Dyad × Int) → Int
  | [] => 0
  | (_, j) :: rest => j + sumJumps rest

/-- Sum of jumps strictly to the right of `q` (`x > q`). -/
def sumJumpsGt : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => (if q < x then j else 0) + sumJumpsGt rest q

/-- Sum of jumps at or to the right of `q` (`x ≥ q`). -/
def sumJumpsGe : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => (if q ≤ x then j else 0) + sumJumpsGe rest q

/-- Sum of jumps at or to the left of `q` (`x ≤ q`). -/
def sumJumpsLe : List (Dyad × Int) → Dyad → Int
  | [], _ => 0
  | (x, j) :: rest, q => (if x ≤ q then j else 0) + sumJumpsLe rest q

/-- Total `ℓ¹` variation (sum of `|j|`) of a knot list. -/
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
    · have hng : ¬ (q < p.1) := Dyad.not_lt.mpr h
      rw [if_pos h, if_neg hng]
      omega
    · have hgt : q < p.1 := Dyad.not_le.mp h
      rw [if_neg h, if_pos hgt]
      omega

theorem sumJumpsGe_sub_Gt {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) (q : Dyad) :
    sumJumpsGe ks q - sumJumpsGt ks q = lookupKnot ks q := by
  induction ks generalizing lo with
  | nil => simp [sumJumpsGe, sumJumpsGt, lookupKnot]
  | cons p rest ih =>
    simp only [sumJumpsGe, sumJumpsGt, lookupKnot]
    rcases Dyad.lt_trichotomy q p.1 with hlt | heq | hgt
    · have hle : q ≤ p.1 := Dyad.le_of_lt hlt
      have hne : q ≠ p.1 := Dyad.ne_of_lt hlt
      rw [if_pos hle, if_pos hlt, if_neg hne]
      have hih := ih hs.2
      omega
    · rw [heq]
      have hle : p.1 ≤ p.1 := Dyad.le_refl p.1
      have hng : ¬ (p.1 < p.1) := Dyad.lt_irrefl p.1
      rw [if_pos hle, if_neg hng, if_pos rfl]
      have hih := ih hs.2
      have h0 : lookupKnot rest p.1 = 0 := lookupKnot_of_le_lo hs.2 (Dyad.le_refl p.1)
      rw [heq] at hih
      omega
    · have hnl : ¬ (q ≤ p.1) := Dyad.not_le.mpr hgt
      have hng : ¬ (q < p.1) := fun h => Dyad.lt_asymm hgt h
      have hne : q ≠ p.1 := (Dyad.ne_of_lt hgt).symm
      rw [if_neg hnl, if_neg hng, if_neg hne]
      have hih := ih hs.2
      omega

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
  have h1 := sumJumps_split ks q
  have h2 := sumJumpsGt_of_le_lo hs hq
  omega

/-- Fuel-driven structurally recursive merge of two strictly sorted nonzero knot lists:
    adds jumps at equal coordinates and cancels zero sums. Pure `Nat`-structural
    recursion guarantees full kernel reduction (`rfl`/`decide`) on concrete `PAHomeo`s. -/
def mergeKnotsFuel : Nat → List (Dyad × Int) → List (Dyad × Int) → List (Dyad × Int)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (x, j) :: xs, (y, k) :: ys =>
    if x < y then
      (x, j) :: mergeKnotsFuel f xs ((y, k) :: ys)
    else if y < x then
      (y, k) :: mergeKnotsFuel f ((x, j) :: xs) ys
    else
      let s := j + k
      if s = 0 then
        mergeKnotsFuel f xs ys
      else
        (x, s) :: mergeKnotsFuel f xs ys

/-- Exact canonical merge of two strictly sorted nonzero knot lists. -/
def mergeKnots (xs ys : List (Dyad × Int)) : List (Dyad × Int) :=
  mergeKnotsFuel (xs.length + ys.length) xs ys

theorem mergeKnotsFuel_eq_of_ge {f₁ f₂ : Nat} {xs ys : List (Dyad × Int)}
    (h1 : xs.length + ys.length ≤ f₁) (h2 : xs.length + ys.length ≤ f₂) :
    mergeKnotsFuel f₁ xs ys = mergeKnotsFuel f₂ xs ys := by
  induction f₁ generalizing f₂ xs ys with
  | zero =>
    have hxs : xs = [] := by cases xs <;> simp at h1 ⊢
    have hys : ys = [] := by cases ys <;> simp at h1 ⊢
    subst hxs; subst hys
    cases f₂ <;> rfl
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
          · rw [if_pos hxy, if_pos hxy]
            congr 1
            exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
          · rw [if_neg hxy, if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx, if_pos hyx]
              congr 1
              exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
            · rw [if_neg hyx, if_neg hyx]
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0, if_pos hs0]
                exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)
              · rw [if_neg hs0, if_neg hs0]
                congr 1
                exact ih (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)

@[simp] theorem mergeKnots_nil_left (ys : List (Dyad × Int)) :
    mergeKnots [] ys = ys := by
  cases ys <;> rfl

@[simp] theorem mergeKnots_nil_right (xs : List (Dyad × Int)) :
    mergeKnots xs [] = xs := by
  cases xs <;> rfl

theorem mergeKnots_cons_cons (x : Dyad) (j : Int) (xs : List (Dyad × Int))
    (y : Dyad) (k : Int) (ys : List (Dyad × Int)) :
    mergeKnots ((x, j) :: xs) ((y, k) :: ys) =
      if x < y then
        (x, j) :: mergeKnots xs ((y, k) :: ys)
      else if y < x then
        (y, k) :: mergeKnots ((x, j) :: xs) ys
      else
        let s := j + k
        if s = 0 then
          mergeKnots xs ys
        else
          (x, s) :: mergeKnots xs ys := by
  have h1 : mergeKnots ((x, j) :: xs) ((y, k) :: ys) =
      mergeKnotsFuel ((xs.length + ys.length + 1) + 1) ((x, j) :: xs) ((y, k) :: ys) := by
    unfold mergeKnots
    congr 1
    simp only [List.length_cons]
    omega
  rw [h1]
  change (if x < y then (x, j) :: mergeKnotsFuel (xs.length + ys.length + 1) xs ((y, k) :: ys)
    else if y < x then (y, k) :: mergeKnotsFuel (xs.length + ys.length + 1) ((x, j) :: xs) ys
    else
      let s := j + k
      if s = 0 then mergeKnotsFuel (xs.length + ys.length + 1) xs ys
      else (x, s) :: mergeKnotsFuel (xs.length + ys.length + 1) xs ys) = _
  by_cases hxy : x < y
  · rw [if_pos hxy, if_pos hxy]
    rfl
  · rw [if_neg hxy, if_neg hxy]
    by_cases hyx : y < x
    · rw [if_pos hyx, if_pos hyx]
      congr 1
      exact mergeKnotsFuel_eq_of_ge (by simp only [List.length_cons]; omega) (Nat.le_refl _)
    · rw [if_neg hyx, if_neg hyx]
      by_cases hs0 : j + k = 0
      · rw [if_pos hs0, if_pos hs0]
        exact mergeKnotsFuel_eq_of_ge (by omega) (Nat.le_refl _)
      · rw [if_neg hs0, if_neg hs0]
        congr 1
        exact mergeKnotsFuel_eq_of_ge (by omega) (Nat.le_refl _)

/-- Count of overlapping coordinates where both sorted lists have a knot. -/
def countCollisions (xs ys : List (Dyad × Int)) : Nat :=
  match xs with
  | [] => 0
  | (x, _) :: rest => (if lookupKnot ys x ≠ 0 then 1 else 0) + countCollisions rest ys

/-- Count of overlapping coordinates whose jumps exactly cancel (`j + k = 0`). -/
def countCancels (xs ys : List (Dyad × Int)) : Nat :=
  match xs with
  | [] => 0
  | (x, j) :: rest => (if lookupKnot ys x = -j then 1 else 0) + countCancels rest ys

/-- Strong induction on `Nat` (pure `Init`, zero extra axioms). -/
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
                have hsub := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                  x xs' ys' rfl hxs.2 (heq ▸ hys.2)
                exact ChainLt.weaken hxs.1 hsub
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
              have hxyne : x ≠ y := Dyad.ne_of_lt hxy
              have h0 : lookupKnot ys' x = 0 := lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hxy)
              simp [hxyne, h0]
            · simp [hzx]
              exact hih
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2
              unfold lookupKnot
              by_cases hzy : z = y
              · rw [hzy]
                have hyxne : y ≠ x := Dyad.ne_of_lt hyx
                have h0 : lookupKnot xs' y = 0 := lookupKnot_of_le_lo hxs.2 (Dyad.le_of_lt hyx)
                simp [hyxne, h0]
              · simp [hzy]
                exact hih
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
                · rw [hzx] at hih
                  rw [hzx]
                  have h0x : lookupKnot xs' x = 0 := lookupKnot_of_le_lo hxs.2 (Dyad.le_refl x)
                  have h0y : lookupKnot ys' x = 0 := lookupKnot_of_le_lo (heq ▸ hys.2) (Dyad.le_refl x)
                  rw [← heq]
                  simp [lookupKnot, hih, h0x, h0y, hs0]
                · have hzy : z ≠ y := by rw [← heq]; exact hzx
                  simp [lookupKnot, hzx, hzy, hih]
              · rw [if_neg hs0]
                by_cases hzx : z = x
                · rw [hzx, ← heq]
                  simp [lookupKnot]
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
            simp only [sumJumpsGt] at hih ⊢
            omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2
              simp only [sumJumpsGt] at hih ⊢
              omega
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
                simp only [sumJumpsGt, ← heq]
                by_cases hzx : z < x <;> simp [hzx] <;> omega
              · rw [if_neg hs0]
                simp only [sumJumpsGt, ← heq]
                by_cases hzx : z < x <;> simp [hzx] <;> omega
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hys

theorem sumJumps_mergeKnots {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys) :
    sumJumps (mergeKnots xs ys) = sumJumps xs + sumJumps ys := by
  have hm := mergeKnots_chainLt hxs hys
  rw [← sumJumpsGt_of_le_lo hm (Dyad.le_refl lo),
      ← sumJumpsGt_of_le_lo hxs (Dyad.le_refl lo),
      ← sumJumpsGt_of_le_lo hys (Dyad.le_refl lo)]
  exact sumJumpsGt_mergeKnots hxs hys lo

/-- Exact conservation identity for breakpoint count under `mergeKnots`:
    `|merge(xs, ys)| + collisions(xs, ys) + cancellations(xs, ys) = |xs| + |ys|`. -/
theorem length_mergeKnots_exact {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hxnz : AllNonzeroJumps xs)
    (hys : ChainLt lo ys) (hynz : AllNonzeroJumps ys) :
    (mergeKnots xs ys).length + countCollisions xs ys + countCancels xs ys =
      xs.length + ys.length := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → ChainLt lo xs → AllNonzeroJumps xs →
      ChainLt lo ys → AllNonzeroJumps ys →
      (mergeKnots xs ys).length + countCollisions xs ys + countCancels xs ys =
        xs.length + ys.length := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hxnz hys hynz
      cases xs with
      | nil => simp [countCollisions, countCancels]
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil =>
          have hcol : ∀ (zs : List (Dyad × Int)), countCollisions zs [] = 0 := by
            intro zs; induction zs with
            | nil => rfl
            | cons a rest ihr => simp [countCollisions, lookupKnot, ihr]
          have hcan : ∀ (zs : List (Dyad × Int)), AllNonzeroJumps zs → countCancels zs [] = 0 := by
            intro zs hznz; induction zs with
            | nil => rfl
            | cons a rest ihr =>
              have hne : (0 : Int) ≠ -a.2 := by have := hznz.1; omega
              simp [countCancels, lookupKnot, hne]
              exact ihr hznz.2
          simp [hcol, hcan ((x, j) :: xs') hxnz]
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 hxnz.2 ⟨hxy, hys.2⟩ hynz
            have hlk : lookupKnot ((y, k) :: ys') x = 0 := by
              have hne : x ≠ y := Dyad.ne_of_lt hxy
              simp [lookupKnot, hne]
              exact lookupKnot_of_le_lo hys.2 (Dyad.le_of_lt hxy)
            have hnc : (0 : Int) ≠ -j := by have := hxnz.1; omega
            simp [countCollisions, countCancels, hlk, hnc]
            simp only [List.length_cons] at hih
            omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hxnz hys.2 hynz.2
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCollisions zs ((y, k) :: ys') = countCollisions zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCollisions, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcan_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCancels zs ((y, k) :: ys') = countCancels zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCancels, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hpz : ChainLt y ((x, j) :: xs') := ⟨hyx, hxs.2⟩
              rw [hcol_eq ((x, j) :: xs') hpz, hcan_eq ((x, j) :: xs') hpz]
              simp only [List.length_cons] at hih ⊢
              omega
            · rw [if_neg hyx]
              have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                x xs' ys' rfl hxs.2 hxnz.2 (heq ▸ hys.2) hynz.2
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCollisions zs ((y, k) :: ys') = countCollisions zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCollisions, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcan_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCancels zs ((y, k) :: ys') = countCancels zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCancels, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hxs_gt : ChainLt y xs' := heq ▸ hxs.2
              have hlk : lookupKnot ((y, k) :: ys') x = k := by simp [lookupKnot, heq]
              have hknz : k ≠ 0 := hynz.1
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]
                have hkeq : k = -j := by omega
                simp only [countCollisions, countCancels, hlk, hcol_eq xs' hxs_gt, hcan_eq xs' hxs_gt]
                rw [if_pos hknz, if_pos hkeq]
                simp only [List.length_cons]
                omega
              · rw [if_neg hs0]
                have hkne : k ≠ -j := by omega
                simp only [countCollisions, countCancels, hlk, hcol_eq xs' hxs_gt, hcan_eq xs' hxs_gt]
                rw [if_pos hknz, if_neg hkne]
                simp only [List.length_cons]
                omega
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hxnz hys hynz

theorem length_mergeKnots_le (xs ys : List (Dyad × Int)) :
    (mergeKnots xs ys).length ≤ xs.length + ys.length := by
  have hmain : ∀ n (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → (mergeKnots xs ys).length ≤ xs.length + ys.length := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro xs ys hn
      cases xs with
      | nil => simp
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => simp
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega) xs' ((y, k) :: ys') rfl
            simp only [List.length_cons] at hih ⊢; omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega) ((x, j) :: xs') ys' rfl
              simp only [List.length_cons] at hih ⊢; omega
            · rw [if_neg hyx]
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega) xs' ys' rfl
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]; simp only [List.length_cons]; omega
              · rw [if_neg hs0]; simp only [List.length_cons]; omega
  exact hmain (xs.length + ys.length) xs ys rfl

theorem int_natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

theorem sumAbsJumps_mergeKnots_le (xs ys : List (Dyad × Int)) :
    sumAbsJumps (mergeKnots xs ys) ≤ sumAbsJumps xs + sumAbsJumps ys := by
  have hmain : ∀ n (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n →
      sumAbsJumps (mergeKnots xs ys) ≤ sumAbsJumps xs + sumAbsJumps ys := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro xs ys hn
      cases xs with
      | nil => simp [sumAbsJumps]
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => simp [sumAbsJumps]
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega) xs' ((y, k) :: ys') rfl
            simp only [sumAbsJumps] at hih ⊢; omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega) ((x, j) :: xs') ys' rfl
              simp only [sumAbsJumps] at hih ⊢; omega
            · rw [if_neg hyx]
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega) xs' ys' rfl
              have htri := int_natAbs_add_le j k
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]; simp only [sumAbsJumps]; omega
              · rw [if_neg hs0]; simp only [sumAbsJumps]; omega
  exact hmain (xs.length + ys.length) xs ys rfl

theorem sumAbsJumps_mergeKnots_disjoint {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hys : ChainLt lo ys)
    (hdisj : countCollisions xs ys = 0) :
    sumAbsJumps (mergeKnots xs ys) = sumAbsJumps xs + sumAbsJumps ys := by
  have hmain : ∀ n (lo : Dyad) (xs ys : List (Dyad × Int)),
      xs.length + ys.length = n → ChainLt lo xs → ChainLt lo ys →
      countCollisions xs ys = 0 →
      sumAbsJumps (mergeKnots xs ys) = sumAbsJumps xs + sumAbsJumps ys := by
    intro n
    induction n using natStrongInd with
    | step n ih =>
      intro lo xs ys hn hxs hys hdisj
      cases xs with
      | nil => simp [sumAbsJumps]
      | cons p xs' =>
        rcases p with ⟨x, j⟩
        cases ys with
        | nil => simp [sumAbsJumps]
        | cons q ys' =>
          rcases q with ⟨y, k⟩
          rw [mergeKnots_cons_cons]
          by_cases hxy : x < y
          · rw [if_pos hxy]
            have hcol' : countCollisions xs' ((y, k) :: ys') = 0 := by
              simp [countCollisions] at hdisj; omega
            have hih := ih (xs'.length + ((y, k) :: ys').length) (by simp at hn ⊢; omega)
              x xs' ((y, k) :: ys') rfl hxs.2 ⟨hxy, hys.2⟩ hcol'
            simp only [sumAbsJumps] at hih ⊢; omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCollisions zs ((y, k) :: ys') = countCollisions zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCollisions, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcol' : countCollisions ((x, j) :: xs') ys' = 0 := by
                rw [← hcol_eq ((x, j) :: xs') ⟨hyx, hxs.2⟩]; exact hdisj
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hys.2 hcol'
              simp only [sumAbsJumps] at hih ⊢; omega
            · have heq : x = y := by
                rcases Dyad.lt_trichotomy x y with h1 | h2 | h3
                · exact False.elim (hxy h1)
                · exact h2
                · exact False.elim (hyx h3)
              have hlk : lookupKnot ((y, k) :: ys') x = k := by simp [lookupKnot, heq]
              simp [countCollisions, hlk] at hdisj
              have hk0 : k = 0 := by
                by_cases hne : k = 0
                · exact hne
                · simp [hne] at hdisj
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCollisions zs ((y, k) :: ys') = countCollisions zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCollisions, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcol' : countCollisions xs' ys' = 0 := by
                rw [← hcol_eq xs' (heq ▸ hxs.2)]
                exact hdisj.2
              have hih := ih (xs'.length + ys'.length) (by simp at hn ⊢; omega)
                x xs' ys' rfl hxs.2 (heq ▸ hys.2) hcol'
              rw [if_neg hyx]
              by_cases hs0 : j + k = 0
              · rw [if_pos hs0]
                have hj0 : j = 0 := by omega
                simp [sumAbsJumps, hj0, hk0, hih]
              · rw [if_neg hs0]
                simp [sumAbsJumps, hk0, hih]
                omega
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hys hdisj

/-- Integer divisor function type `Divisor := Dyad → Int`. -/
abbrev Divisor := Dyad → Int

/-- Finitely supported integer divisor on `ℤ[1/2]_{>0}`: canonical strictly
    increasing list of `(x, m)` with `x > 0` and `m ≠ 0`. -/
structure FinDivisor where
  entries : List (Dyad × Int)
  sorted : StrictlyPosSorted entries
  nonzero : AllNonzeroJumps entries

theorem FinDivisor.ext {D₁ D₂ : FinDivisor} (h : D₁.entries = D₂.entries) : D₁ = D₂ := by
  cases D₁; cases D₂; simp at h; subst h; rfl

def FinDivisor.toFn (D : FinDivisor) : Divisor :=
  lookupKnot D.entries

def FinDivisor.support (D : FinDivisor) : List Dyad :=
  D.entries.map Prod.fst

def FinDivisor.mass (D : FinDivisor) : Int :=
  sumJumps D.entries

def FinDivisor.card (D : FinDivisor) : Nat :=
  D.entries.length

def FinDivisor.l1Norm (D : FinDivisor) : Nat :=
  sumAbsJumps D.entries

def FinDivisor.zero : FinDivisor :=
  ⟨[], trivial, trivial⟩

def FinDivisor.add (D₁ D₂ : FinDivisor) : FinDivisor :=
  ⟨mergeKnots D₁.entries D₂.entries,
   mergeKnots_chainLt D₁.sorted D₂.sorted,
   mergeKnots_nonzero D₁.nonzero D₂.nonzero⟩

def negKnots : List (Dyad × Int) → List (Dyad × Int)
  | [] => []
  | (x, j) :: rest => (x, -j) :: negKnots rest

theorem negKnots_chainLt {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt lo (negKnots ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨hs.1, ih hs.2⟩

theorem negKnots_nonzero {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (negKnots ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨by have := hnz.1; omega, ih hnz.2⟩

theorem lookupKnot_negKnots (ks : List (Dyad × Int)) (q : Dyad) :
    lookupKnot (negKnots ks) q = - lookupKnot ks q := by
  induction ks with
  | nil => simp [negKnots, lookupKnot]
  | cons p rest ih =>
    unfold negKnots lookupKnot
    by_cases h : q = p.1
    · simp [h]
    · simp [h, ih]

def FinDivisor.neg (D : FinDivisor) : FinDivisor :=
  ⟨negKnots D.entries, negKnots_chainLt D.sorted, negKnots_nonzero D.nonzero⟩

instance : Add FinDivisor := ⟨FinDivisor.add⟩
instance : Neg FinDivisor := ⟨FinDivisor.neg⟩

theorem FinDivisor.ext_toFn {D₁ D₂ : FinDivisor}
    (h : ∀ x, D₁.toFn x = D₂.toFn x) : D₁ = D₂ :=
  FinDivisor.ext (knots_ext_lookup D₁.sorted D₁.nonzero D₂.sorted D₂.nonzero h)

theorem FinDivisor.toFn_zero (x : Dyad) : FinDivisor.zero.toFn x = 0 := rfl

theorem FinDivisor.toFn_add (D₁ D₂ : FinDivisor) (x : Dyad) :
    (D₁ + D₂).toFn x = D₁.toFn x + D₂.toFn x :=
  lookupKnot_mergeKnots D₁.sorted D₂.sorted x

theorem FinDivisor.toFn_neg (D : FinDivisor) (x : Dyad) :
    (-D).toFn x = - D.toFn x :=
  lookupKnot_negKnots D.entries x

theorem FinDivisor.mem_support_iff (D : FinDivisor) (x : Dyad) :
    x ∈ D.support ↔ D.toFn x ≠ 0 := by
  unfold FinDivisor.support FinDivisor.toFn
  rw [lookupKnot_ne_zero_iff D.sorted D.nonzero x]
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨⟨y, j⟩, hm, hy⟩
    simp at hy
    subst hy
    exact ⟨j, hm⟩
  · rintro ⟨j, hm⟩
    exact List.mem_map.mpr ⟨(x, j), hm, rfl⟩

theorem FinDivisor.add_comm (D₁ D₂ : FinDivisor) : D₁ + D₂ = D₂ + D₁ := by
  apply FinDivisor.ext_toFn
  intro x
  rw [FinDivisor.toFn_add, FinDivisor.toFn_add, Int.add_comm]

theorem FinDivisor.add_assoc (D₁ D₂ D₃ : FinDivisor) : (D₁ + D₂) + D₃ = D₁ + (D₂ + D₃) := by
  apply FinDivisor.ext_toFn
  intro x
  simp [FinDivisor.toFn_add, Int.add_assoc]

theorem FinDivisor.add_zero (D : FinDivisor) : D + FinDivisor.zero = D := by
  apply FinDivisor.ext_toFn
  intro x
  simp [FinDivisor.toFn_add, FinDivisor.toFn_zero]

theorem FinDivisor.add_neg_self (D : FinDivisor) : D + (-D) = FinDivisor.zero := by
  apply FinDivisor.ext_toFn
  intro x
  rw [FinDivisor.toFn_add, FinDivisor.toFn_neg, FinDivisor.toFn_zero]
  omega

theorem FinDivisor.mass_add (D₁ D₂ : FinDivisor) :
    (D₁ + D₂).mass = D₁.mass + D₂.mass :=
  sumJumps_mergeKnots D₁.sorted D₂.sorted

/-! ============================================================================
    PART 3 — Piecewise-Dyadic-Affine Homeomorphism Group `PAHomeo` (`F_{ℝ₊}`)
    ============================================================================ -/

/-- Canonical piecewise-dyadic-affine orientation-preserving bijection on `[0, ∞)`
    with `g(0) = 0`, slopes in `2^ℤ`, finitely many positive dyadic breakpoints,
    and asymptotic slope `2^0 = 1` at `+∞` (`g(x) = x + b` for `x ≫ 0`).

    Represented canonically by its strictly increasing list of true breakpoints
    `(xᵢ, jᵢ)` with `0 < x₁ < ... < xₙ` and non-zero log-slope jumps `jᵢ ≠ 0`. -/
structure PAHomeo where
  knots : List (Dyad × Int)
  sorted : StrictlyPosSorted knots
  nonzero : AllNonzeroJumps knots

theorem PAHomeo.ext {g h : PAHomeo} (heq : g.knots = h.knots) : g = h := by
  cases g; cases h; simp at heq; subst heq; rfl

instance : DecidableEq PAHomeo := fun g h =>
  if hk : g.knots = h.knots then
    isTrue (PAHomeo.ext hk)
  else
    isFalse (fun heq => hk (by cases heq; rfl))

/-- Initial log-slope `a₀(g) = log₂ g'_+(0)` at `0⁺`. -/
def PAHomeo.a0 (g : PAHomeo) : Int :=
  - sumJumps g.knots

/-- Right log-derivative `log₂ g'_+(x)` at any `x ∈ ℤ[1/2]`. -/
def PAHomeo.rSlope (g : PAHomeo) (x : Dyad) : Int :=
  - sumJumpsGt g.knots x

/-- Left log-derivative `log₂ g'_-(x)` at any `x > 0`. -/
def PAHomeo.lSlope (g : PAHomeo) (x : Dyad) : Int :=
  - sumJumpsGe g.knots x

theorem PAHomeo.rSlope_zero (g : PAHomeo) : g.rSlope Dyad.zero = g.a0 := by
  unfold PAHomeo.rSlope PAHomeo.a0
  rw [sumJumpsGt_of_le_lo g.sorted (Dyad.le_refl Dyad.zero)]

/-- Piecewise-affine evaluation walking ordered knots `(xₖ, jₖ)` from `(curX, curY)`
    with current log-slope `curS`, preserving continuity at every breakpoint. -/
def evalFrom (curX curY : Dyad) (curS : Int) : List (Dyad × Int) → Dyad → Dyad
  | [], x => curY + Dyad.mulPow2 curS (x - curX)
  | (xk, jk) :: rest, x =>
    if x ≤ xk then
      curY + Dyad.mulPow2 curS (x - curX)
    else
      let nextY := curY + Dyad.mulPow2 curS (xk - curX)
      evalFrom xk nextY (curS + jk) rest x

/-- Exact evaluation `g(x)` of a `PAHomeo` on `ℤ[1/2]` (matching `[0, ∞)` with
    linear extension `2^{a₀} x` on `(-∞, 0]`). -/
def PAHomeo.eval (g : PAHomeo) (x : Dyad) : Dyad :=
  evalFrom Dyad.zero Dyad.zero g.a0 g.knots x

/-- Explicit affine piece `[xLo, xHi] → [yLo, yHi]` with slope `2^{slopeExp}`. -/
structure AffinePiece where
  xLo : Dyad
  xHi : Dyad
  yLo : Dyad
  slopeExp : Int
  deriving DecidableEq

/-- Evaluate an affine piece at `x`. -/
def AffinePiece.eval (p : AffinePiece) (x : Dyad) : Dyad :=
  p.yLo + Dyad.mulPow2 p.slopeExp (x - p.xLo)

/-- Right-endpoint image `yHi = p.eval p.xHi` of an affine piece. -/
def AffinePiece.yHi (p : AffinePiece) : Dyad :=
  p.eval p.xHi

/-- Extract the ordered list of bounded affine pieces of a `PAHomeo` from its knots. -/
def piecesFrom (curX curY : Dyad) (curS : Int) : List (Dyad × Int) → List AffinePiece
  | [] => []
  | (xk, jk) :: rest =>
    let p : AffinePiece := ⟨curX, xk, curY, curS⟩
    p :: piecesFrom xk p.yHi (curS + jk) rest

/-- Ordered bounded affine pieces of `g` covering `[0, xₙ]`. -/
def PAHomeo.pieces (g : PAHomeo) : List AffinePiece :=
  piecesFrom Dyad.zero Dyad.zero g.a0 g.knots

/-- Consecutive continuity predicate on an ordered list of affine pieces:
    every adjacent pair `(p₁, p₂)` meets continuously (`p₁.xHi = p₂.xLo ∧ p₁.yHi = p₂.yLo`)
    and every piece has positive width `p.xLo < p.xHi`. -/
def PiecesContinuous : List AffinePiece → Prop
  | [] => True
  | [p] => p.xLo < p.xHi
  | p₁ :: p₂ :: rest =>
    p₁.xLo < p₁.xHi ∧ p₁.xHi = p₂.xLo ∧ p₁.yHi = p₂.yLo ∧ PiecesContinuous (p₂ :: rest)

theorem piecesFrom_continuous (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int))
    (hs : ChainLt curX ks) : PiecesContinuous (piecesFrom curX curY curS ks) := by
  induction ks generalizing curX curY curS with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨xk, jk⟩
    cases tl with
    | nil =>
      exact hs.1
    | cons hd2 tl2 =>
      rcases hd2 with ⟨xk2, jk2⟩
      exact ⟨hs.1, rfl, rfl, ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2⟩

/-- Exact continuity theorem for the ordered affine pieces of any `g : PAHomeo`. -/
theorem PAHomeo.pieces_continuous (g : PAHomeo) : PiecesContinuous g.pieces :=
  piecesFrom_continuous Dyad.zero Dyad.zero g.a0 g.knots g.sorted

/-- Terminal `(xₙ, yₙ)` state after walking all bounded pieces. -/
def tailAnchorFrom (curX curY : Dyad) (curS : Int) : List (Dyad × Int) → Dyad × Dyad
  | [] => (curX, curY)
  | (xk, jk) :: rest =>
    let nextY := curY + Dyad.mulPow2 curS (xk - curX)
    tailAnchorFrom xk nextY (curS + jk) rest

/-- Terminal knot position `maxKnot g` (`0` if `g` has no knots). -/
def PAHomeo.maxKnot (g : PAHomeo) : Dyad :=
  (tailAnchorFrom Dyad.zero Dyad.zero g.a0 g.knots).1

/-- Asymptotic tail shift `b` at `+∞` (`g(x) = x + b` for `x ≥ maxKnot g`). -/
def PAHomeo.tailShift (g : PAHomeo) : Dyad :=
  let anc := tailAnchorFrom Dyad.zero Dyad.zero g.a0 g.knots
  anc.2 - anc.1

/-- Abelianization homomorphism `χ(g) = (a₀(g), tailShift(g)) ∈ ℤ × ℤ[1/2]`. -/
def PAHomeo.chi (g : PAHomeo) : Int × Dyad :=
  (g.a0, g.tailShift)

/-- Subgroup predicate for Thompson's group `F` inside `F_{ℝ₊}`: integer tail shift `b ∈ ℤ`. -/
def PAHomeo.IsIntegerTail (g : PAHomeo) : Prop :=
  g.tailShift.exp = 0

/-- Integer abelianization `χ_ℤ : F → ℤ²` sending `g` to `(a₀(g), b(g))`. -/
def PAHomeo.chiInt (g : PAHomeo) : Int × Int :=
  (g.a0, g.tailShift.num)

/-- Identity element `id ∈ F_{ℝ₊}` (`knots = []`). -/
def PAHomeo.id : PAHomeo :=
  ⟨[], trivial, trivial⟩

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
    (hs : ChainLt curX ks) :
    evalFrom curX curY curS ks curX = curY := by
  rw [evalFrom_le_curX hs (Dyad.le_refl curX), Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem piecesFrom_eval_sound (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int))
    (hs : ChainLt curX ks) {p : AffinePiece} (hp : p ∈ piecesFrom curX curY curS ks)
    {x : Dyad} (hlo : p.xLo ≤ x) (hhi : x ≤ p.xHi) :
    evalFrom curX curY curS ks x = p.eval x := by
  induction ks generalizing curX curY curS with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨xk, jk⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [evalFrom, hhi, ite_true, AffinePiece.eval]
    · have hgt : xk ≤ p.xLo := by
        have haux : ∀ (loX loY : Dyad) (loS : Int) (zs : List (Dyad × Int)),
            ChainLt loX zs → ∀ q ∈ piecesFrom loX loY loS zs, loX ≤ q.xLo := by
          intro loX loY loS zs hzs q hq
          induction zs generalizing loX loY loS with
          | nil => cases hq
          | cons a rest ihr =>
            rcases a with ⟨ax, aj⟩
            rcases List.mem_cons.mp hq with rfl | hqr
            · exact Dyad.le_refl loX
            · exact Dyad.le_trans (Dyad.le_of_lt hzs.1) (ihr ax _ _ hzs.2 hqr)
        exact haux xk _ _ tl hs.2 p htl
      have hxk_le_x : xk ≤ x := Dyad.le_trans hgt hlo
      rcases Dyad.le_iff_lt_or_eq.mp hxk_le_x with hlt | heq
      · have hnot : ¬ (x ≤ xk) := Dyad.not_le.mpr hlt
        simp only [evalFrom, hnot, ite_false]
        exact ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 htl
      · subst heq
        have hle_self : xk ≤ xk := Dyad.le_refl xk
        simp only [evalFrom, hle_self, ite_true]
        have hih := ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 htl
        have hat : evalFrom xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) tl xk =
            curY + Dyad.mulPow2 curS (xk - curX) := evalFrom_at_curX hs.2
        rw [hat] at hih
        exact hih

/-- Exact evaluation agreement between `g.eval` and each ordered bounded `AffinePiece` of `g`. -/
theorem PAHomeo.pieces_eval_sound (g : PAHomeo) {p : AffinePiece} (hp : p ∈ g.pieces)
    {x : Dyad} (hlo : p.xLo ≤ x) (hhi : x ≤ p.xHi) :
    g.eval x = p.eval x :=
  piecesFrom_eval_sound Dyad.zero Dyad.zero g.a0 g.knots g.sorted hp hlo hhi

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
    apply Dyad.add_lt_add_left
    apply Dyad.mulPow2_strictMono
    exact Dyad.add_lt_add_right (-curX) hab
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    unfold evalFrom
    by_cases hbx : b ≤ xk
    · have hax : a ≤ xk := Dyad.le_of_lt (Dyad.lt_of_lt_of_le hab hbx)
      rw [if_pos hax, if_pos hbx]
      apply Dyad.add_lt_add_left
      apply Dyad.mulPow2_strictMono
      exact Dyad.add_lt_add_right (-curX) hab
    · rw [if_neg hbx]
      have hxb : xk < b := Dyad.not_le.mp hbx
      by_cases hax : a ≤ xk
      · rw [if_pos hax]
        let nextY := curY + Dyad.mulPow2 curS (xk - curX)
        have h1 : curY + Dyad.mulPow2 curS (a - curX) ≤ nextY := by
          apply Dyad.add_le_add_left
          apply Dyad.mulPow2_mono
          exact Dyad.add_le_add_right (-curX) hax
        have h2 : nextY < evalFrom xk nextY (curS + jk) rest b := by
          have hat : evalFrom xk nextY (curS + jk) rest xk = nextY := evalFrom_at_curX hs.2
          have hlt := ih hs.2 hxb (curY := nextY) (curS := curS + jk)
          rw [hat] at hlt
          exact hlt
        exact Dyad.lt_of_le_of_lt h1 h2
      · rw [if_neg hax]
        exact ih hs.2 hab

theorem PAHomeo.eval_strictMono (g : PAHomeo) {a b : Dyad} (hab : a < b) :
    g.eval a < g.eval b :=
  evalFrom_strictMono g.sorted hab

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

theorem PAHomeo.eval_nonneg (g : PAHomeo) {x : Dyad} (hx : Dyad.zero ≤ x) :
    Dyad.zero ≤ g.eval x := by
  rw [← g.eval_zero]
  exact g.eval_mono hx

theorem PAHomeo.eval_pos_of_pos (g : PAHomeo) {x : Dyad} (hx : Dyad.zero < x) :
    Dyad.zero < g.eval x := by
  rw [← g.eval_zero]
  exact g.eval_strictMono hx

theorem PAHomeo.eval_id (x : Dyad) : PAHomeo.id.eval x = x := by
  simp [PAHomeo.eval, PAHomeo.id, PAHomeo.a0, sumJumps, evalFrom,
        Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add]

/-- Local affine increment lemma: on any interval `[a, b]` containing no knot
    strictly in `(a, b)`, `evalFrom` increments by exact slope `2^{curS + sumJumpsLe ks a}`. -/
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
          have hle_self : xk ≤ xk := Dyad.le_refl xk
          simp only [evalFrom, hnbx, hle_self, ite_false, ite_true, sumJumpsLe]
          have hat : evalFrom xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) rest xk =
              curY + Dyad.mulPow2 curS (xk - curX) := evalFrom_at_curX hs.2
          have hadd : curS + (jk + sumJumpsLe rest xk) = (curS + jk) + sumJumpsLe rest xk := by omega
          have hih := ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hno_rest
          rw [hat] at hih
          rw [hadd]
          exact hih
      · have hax : a < xk := Dyad.lt_of_lt_of_le hlt hbx
        have hax_le : a ≤ xk := Dyad.le_of_lt hax
        have hnxa : ¬ (xk ≤ a) := Dyad.not_le.mpr hax
        have h0rest : sumJumpsLe rest a = 0 := sumJumpsLe_of_lt_all hs.2 hax_le
        simp only [evalFrom, hbx, hax_le, ite_true, sumJumpsLe, hnxa, ite_false, h0rest, Int.add_zero]
        rw [Dyad.add_assoc, ← Dyad.mulPow2_add, Dyad.sub_add_sub]
    · subst heq
      rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

/-- Exact piecewise-affine increment law for `PAHomeo.eval`: on any `[a, b]`
    with no knot of `g` in `(a, b)`, `g(b) = g(a) + 2^{rSlope g a} (b - a)`. -/
theorem PAHomeo.eval_interval_affine (g : PAHomeo) {a b : Dyad} (hab : a ≤ b)
    (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.eval b = g.eval a + Dyad.mulPow2 (g.rSlope a) (b - a) := by
  unfold PAHomeo.eval
  rw [evalFrom_interval_affine g.knots Dyad.zero Dyad.zero g.a0 g.sorted a b hab hno]
  have hslope : g.a0 + sumJumpsLe g.knots a = g.rSlope a := by
    unfold PAHomeo.a0 PAHomeo.rSlope
    have hsp := sumJumps_split g.knots a
    omega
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
    · have h1 : ¬ (a < xk) := Dyad.not_lt.mpr hxa
      have h2 : ¬ (b ≤ xk) := Dyad.not_le.mpr (Dyad.lt_of_le_of_lt hxa hab)
      rw [if_neg h1, if_neg h2, hih]
    · have h1 : a < xk := Dyad.lt_of_lt_of_le hab hbx
      rw [if_pos h1, if_pos hbx, hih]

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

/-- Find the smallest knot strictly greater than `x`, or `x + 1` if none exists. -/
def nextKnotAfter (x : Dyad) : List (Dyad × Int) → Dyad
  | [] => x + Dyad.one
  | (xk, _) :: rest => if x < xk then xk else nextKnotAfter x rest

theorem lt_nextKnotAfter (x : Dyad) (ks : List (Dyad × Int)) :
    x < nextKnotAfter x ks := by
  induction ks with
  | nil =>
    unfold nextKnotAfter
    have h01 : Dyad.zero < Dyad.one := by decide
    have h := Dyad.add_lt_add_left x h01
    rw [Dyad.add_zero] at h
    exact h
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

/-- Find the largest knot strictly less than `x`, starting from accumulator `acc < x`. -/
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

/-- Analytic right log-derivative soundness: `rSlope g x = log₂ g'_+(x)` on a
    positive right neighborhood `[x, x + δ]`. -/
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

/-- Analytic left log-derivative soundness: `lSlope g x = log₂ g'_-(x)` on a
    positive left neighborhood `[x - δ, x]` for any `x > 0`. -/
theorem PAHomeo.eval_left_deriv (g : PAHomeo) {x : Dyad} (hx : Dyad.zero < x) :
    ∃ δ : Dyad, Dyad.zero < δ ∧ δ ≤ x ∧ ∀ t, x - δ ≤ t → t ≤ x →
      g.eval x = g.eval t + Dyad.mulPow2 (g.lSlope x) (x - t) := by
  let a := prevKnotBefore x Dyad.zero g.knots
  have hax : a < x := prevKnotBefore_lt x Dyad.zero hx g.knots
  have h0a : Dyad.zero ≤ a := prevKnotBefore_ge_acc g.sorted x Dyad.zero (Dyad.le_refl Dyad.zero)
  refine ⟨x - a, (Dyad.sub_pos_iff a x).mpr hax, ?_, ?_⟩
  · have h := Dyad.add_le_add_left x (show -a ≤ Dyad.zero by
      have h1 := Dyad.add_le_add_right (-a) h0a
      rw [Dyad.zero_add, Dyad.add_neg_self] at h1
      exact h1)
    rw [Dyad.add_zero] at h
    exact h
  · intro t htx hle
    have hat : a ≤ t := by
      have heq : x - (x - a) = a := by
        rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
      rw [heq] at htx
      exact htx
    rcases Dyad.le_iff_lt_or_eq.mp hle with hlt | heq
    · apply g.eval_interval_affine_left hlt
      intro p hp
      rcases prevKnotBefore_no_knot g.sorted x Dyad.zero (Dyad.le_refl Dyad.zero) hp with hpa | hxp
      · exact Or.inl (Dyad.le_trans hpa hat)
      · exact Or.inr hxp
    · subst heq
      rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

/-- Initial slope `2^{a₀(g)}` at `0⁺`: for all `x ∈ [0, nextKnotAfter 0 g.knots]`,
    `g(x) = 2^{a₀(g)} · x`. -/
theorem PAHomeo.eval_near_zero (g : PAHomeo) {x : Dyad} (hx0 : Dyad.zero ≤ x)
    (hx1 : x ≤ nextKnotAfter Dyad.zero g.knots) :
    g.eval x = Dyad.mulPow2 g.a0 x := by
  have h := g.eval_interval_affine hx0 (fun p hp => by
    rcases nextKnotAfter_no_knot g.sorted Dyad.zero hp with hle | hge
    · exact Or.inl hle
    · exact Or.inr (Dyad.le_trans hx1 hge))
  rw [g.eval_zero, Dyad.zero_add, Dyad.sub_zero, g.rSlope_zero] at h
  exact h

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
    have hmax_ge : ∀ (loX loY : Dyad) (loS : Int) (zs : List (Dyad × Int)),
        ChainLt loX zs → loX ≤ (tailAnchorFrom loX loY loS zs).1 := by
      intro loX loY loS zs hzs
      induction zs generalizing loX loY loS with
      | nil => exact Dyad.le_refl loX
      | cons a r ihr =>
        rcases a with ⟨ax, aj⟩
        exact Dyad.le_trans (Dyad.le_of_lt hzs.1) (ihr ax _ _ hzs.2)
    have hxk_le : xk ≤ x := Dyad.le_trans (hmax_ge xk _ _ rest hs.2) hx
    have hsum' : (curS + jk) + sumJumps rest = 0 := by
      simp only [sumJumps] at htail; omega
    rcases Dyad.le_iff_lt_or_eq.mp hxk_le with hxlt | hxeq
    · have hnot : ¬ (x ≤ xk) := Dyad.not_le.mpr hxlt
      simp only [evalFrom, hnot, ite_false]
      exact ih xk (curY + Dyad.mulPow2 curS (xk - curX)) (curS + jk) hs.2 hsum' hx
    · subst hxeq
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q r =>
          have hgt : xk < (tailAnchorFrom q.1 (curY + Dyad.mulPow2 curS (xk - curX) +
              Dyad.mulPow2 (curS + jk) (q.1 - xk)) ((curS + jk) + q.2) r).1 :=
            Dyad.lt_of_lt_of_le hs.2.1 (hmax_ge q.1 _ _ r hs.2.2)
          exact False.elim (Dyad.lt_irrefl _ (Dyad.lt_of_lt_of_le hgt hx))
      subst hrest_nil
      simp only [evalFrom, tailAnchorFrom, Dyad.le_refl, ite_true]
      rw [Dyad.add_sub_cancel]

/-- Asymptotic tail law at `+∞`: for all `x ≥ g.maxKnot`, `g(x) = x + g.tailShift`
    (exact asymptotic slope `2^0 = 1` with dyadic shift `b = g.tailShift`). -/
theorem PAHomeo.eval_tail (g : PAHomeo) {x : Dyad} (hx : g.maxKnot ≤ x) :
    g.eval x = x + g.tailShift := by
  unfold PAHomeo.eval PAHomeo.tailShift
  have hsum : g.a0 + sumJumps g.knots = 0 := by unfold PAHomeo.a0; omega
  exact evalFrom_tailAnchor Dyad.zero Dyad.zero g.a0 g.knots g.sorted hsum hx

/-- Strictly sorted positive coordinate list (grid of candidate breakpoints). -/
def ChainLtKeys : Dyad → List Dyad → Prop
  | _, [] => True
  | lo, p :: rest => lo < p ∧ ChainLtKeys p rest

/-- Reusable piecewise grid induction: if `f₁(curX) = f₂(curX)` and `f₁, f₂`
    have identical increments on every knot-free subinterval `[a, b]`, then
    `f₁(x) = f₂(x)` for all `x ≥ curX`. -/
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
    have h1 : f₁ x = f₁ curX + (f₁ x - f₁ curX) := (Dyad.add_sub_cancel _ _).symm
    have h2 : f₂ x = f₂ curX + (f₂ x - f₂ curX) := (Dyad.add_sub_cancel _ _).symm
    rw [h1, h2, hd, hbase]
  | cons p rest ih =>
    intro x hx
    have hno_le_p : ∀ y, y ≤ p → ∀ q ∈ (p :: rest), q ≤ curX ∨ y ≤ q := by
      intro y hy q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inr hy
      · exact Or.inr (Dyad.le_trans hy (Dyad.le_of_lt (hchain_mem_gt p rest hP.2 q htl)))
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

/-- Exact inverse `g⁻¹ ∈ F_{ℝ₊}`: images of breakpoints with negated jumps. -/
def invKnots (g : PAHomeo) (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (g.eval p.1, -p.2))

theorem invKnots_chainLt (g : PAHomeo) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (g.eval lo) (invKnots g ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    exact ⟨g.eval_strictMono hs.1, ih hs.2⟩

theorem invKnots_nonzero (g : PAHomeo) {ks : List (Dyad × Int)}
    (hnz : AllNonzeroJumps ks) : AllNonzeroJumps (invKnots g ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    exact ⟨by have := hnz.1; omega, ih hnz.2⟩

/-- Exact inverse homeomorphism `g⁻¹ ∈ PAHomeo`. -/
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
    by_cases h : x < xk
    · simp only [h, ite_true]; rw [ih]; omega
    · simp only [h, ite_false]; rw [ih]; omega

theorem PAHomeo.rSlope_inv_eval (g : PAHomeo) (x : Dyad) :
    g.inv.rSlope (g.eval x) = - g.rSlope x := by
  unfold PAHomeo.rSlope PAHomeo.inv
  rw [sumJumpsGt_invKnots]

theorem PAHomeo.a0_inv (g : PAHomeo) : g.inv.a0 = - g.a0 := by
  rw [← g.inv.rSlope_zero, ← g.eval_zero, g.rSlope_inv_eval, g.rSlope_zero]

theorem keys_of_chainLt {lo : Dyad} {ks : List (Dyad × Int)} (hs : ChainLt lo ks) :
    ChainLtKeys lo (ks.map Prod.fst) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih => exact ⟨hs.1, ih hs.2⟩

/-- Exact left-inverse evaluation cancellation `g⁻¹(g(x)) = x` for all `x ∈ ℤ[1/2]`. -/
theorem PAHomeo.inv_eval_cancel (g : PAHomeo) (x : Dyad) :
    g.inv.eval (g.eval x) = x := by
  by_cases hx : Dyad.zero ≤ x
  · apply eq_on_grid (fun t => g.inv.eval (g.eval t)) (fun t => t) Dyad.zero
      (g.knots.map Prod.fst) (keys_of_chainLt g.sorted) _ _ x hx
    · dsimp only
      rw [g.eval_zero, g.inv.eval_zero]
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
      rw [g.rSlope_inv_eval, hg] at hgi
      have hsub1 : g.eval a + Dyad.mulPow2 (g.rSlope a) (b - a) - g.eval a =
          Dyad.mulPow2 (g.rSlope a) (b - a) := by
        rw [Dyad.sub_eq_add_neg, Dyad.add_comm (g.eval a), Dyad.add_assoc,
            Dyad.add_neg_self, Dyad.add_zero]
      rw [hsub1, Dyad.mulPow2_mulPow2] at hgi
      have h0 : -g.rSlope a + g.rSlope a = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp, ← hg] at hgi
      rw [hgi, Dyad.sub_eq_add_neg, Dyad.add_comm (g.inv.eval (g.eval a)),
          Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
  · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx)
    have hgxle : g.eval x ≤ Dyad.zero := by
      rw [← g.eval_zero]; exact g.eval_mono hxle
    rw [g.inv.eval_nonpos hgxle, g.eval_nonpos hxle, g.a0_inv, Dyad.mulPow2_mulPow2]
    have h0 : -g.a0 + g.a0 = 0 := by omega
    rw [h0, Dyad.mulPow2_zero_exp]

/-- Exact involution law `(g⁻¹)⁻¹ = g`. -/
theorem PAHomeo.inv_inv (g : PAHomeo) : g.inv.inv = g := by
  apply PAHomeo.ext
  have hmap : ∀ (ks : List (Dyad × Int)),
      invKnots g.inv (invKnots g ks) = ks := by
    intro ks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      change (g.inv.eval (g.eval xk), -(-jk)) :: invKnots g.inv (invKnots g rest) = (xk, jk) :: rest
      rw [g.inv_eval_cancel, Int.neg_neg, ih]
  exact hmap g.knots

/-- Exact right-inverse evaluation cancellation `g(g⁻¹(y)) = y` for all `y ∈ ℤ[1/2]`. -/
theorem PAHomeo.eval_inv_cancel (g : PAHomeo) (y : Dyad) :
    g.eval (g.inv.eval y) = y := by
  have h := g.inv.inv_eval_cancel y
  rw [g.inv_inv] at h
  exact h

/-- Pullback of a knot list along `h : PAHomeo`: maps `(y, k)` to `(h⁻¹(y), k)`. -/
def pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) : List (Dyad × Int) :=
  ks.map (fun p => (h.inv.eval p.1, p.2))

theorem pullbackKnots_chainLt (h : PAHomeo) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) : ChainLt (h.inv.eval lo) (pullbackKnots h ks) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨yk, kk⟩
    exact ⟨h.inv.eval_strictMono hs.1, ih hs.2⟩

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
    have hiff : x = h.inv.eval yk ↔ h.eval x = yk := by
      constructor
      · intro heq; rw [heq, h.eval_inv_cancel]
      · intro heq; rw [← heq, h.inv_eval_cancel]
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
      have h1 := h.eval_lt_iff x (h.inv.eval yk)
      rw [h.eval_inv_cancel] at h1
      exact h1.symm
    by_cases hc : x < h.inv.eval yk
    · rw [if_pos hc, if_pos (hiff.mp hc), ih]
    · rw [if_neg hc, if_neg (fun hy => hc (hiff.mpr hy)), ih]

/-- Exact composition `g ∘ h ∈ PAHomeo` (`(g ∘ h)(x) = g(h(x))`). -/
def PAHomeo.comp (g h : PAHomeo) : PAHomeo :=
  ⟨mergeKnots h.knots (pullbackKnots h g.knots),
   mergeKnots_chainLt h.sorted (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted),
   mergeKnots_nonzero h.nonzero (pullbackKnots_nonzero h g.nonzero)⟩

/-- Exact chain rule for right log-derivatives: `rSlope (g ∘ h) x = rSlope h x + rSlope g (h x)`. -/
theorem PAHomeo.rSlope_comp (g h : PAHomeo) (x : Dyad) :
    (g.comp h).rSlope x = h.rSlope x + g.rSlope (h.eval x) := by
  unfold PAHomeo.rSlope PAHomeo.comp
  rw [sumJumpsGt_mergeKnots h.sorted
        (by rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted) x,
      sumJumpsGt_pullbackKnots]
  omega

theorem PAHomeo.a0_comp (g h : PAHomeo) : (g.comp h).a0 = g.a0 + h.a0 := by
  rw [← (g.comp h).rSlope_zero, rSlope_comp, h.eval_zero, h.rSlope_zero, g.rSlope_zero]
  omega

/-- Sorted union of two strictly increasing coordinate lists (preserving every key). -/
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
  have hmain : ∀ n (xs ys : List Dyad), xs.length + ys.length = n → z ∈ xs →
      z ∈ unionKeys xs ys := by
    intro n
    induction n using natStrongInd with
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
  have hmain : ∀ n (xs ys : List Dyad), xs.length + ys.length = n → z ∈ ys →
      z ∈ unionKeys xs ys := by
    intro n
    induction n using natStrongInd with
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
    have hmy := mem_of_lookupKnot_ne_zero hy0
    exact Or.inr (List.mem_map.mpr ⟨(p.1, lookupKnot ys p.1), hmy, rfl⟩)
  · have hmx := mem_of_lookupKnot_ne_zero hx0
    exact Or.inl (List.mem_map.mpr ⟨(p.1, lookupKnot xs p.1), hmx, rfl⟩)

/-- Exact composition evaluation soundness: `(g ∘ h)(x) = g(h(x))` for ALL `x ∈ ℤ[1/2]`. -/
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
    · dsimp only
      rw [(g.comp h).eval_zero, h.eval_zero, g.eval_zero]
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
      have hsub_add : ∀ u v : Dyad, (u + v) - u = v := by
        intro u v
        rw [Dyad.sub_eq_add_neg, Dyad.add_comm u v, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
      rw [hgh, hsub_add, hg, hsub_add, hh, hsub_add, Dyad.mulPow2_mulPow2, rSlope_comp, Int.add_comm]
  · have hxle : x ≤ Dyad.zero := Dyad.le_of_lt (Dyad.not_le.mp hx)
    have hhxle : h.eval x ≤ Dyad.zero := by
      rw [← h.eval_zero]; exact h.eval_mono hxle
    rw [(g.comp h).eval_nonpos hxle, g.eval_nonpos hhxle, h.eval_nonpos hxle,
        Dyad.mulPow2_mulPow2, a0_comp]

/-- Canonical functional extensionality on `ℤ[1/2]₊`: two `PAHomeo`s agreeing on
    all `x ≥ 0` are identical (identical knots, slopes, and pieces). -/
theorem PAHomeo.ext_eval {g h : PAHomeo}
    (heq : ∀ x, Dyad.zero ≤ x → g.eval x = h.eval x) : g = h := by
  have hrSlope_eq : ∀ x, Dyad.zero ≤ x → g.rSlope x = h.rSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hrg⟩ := g.eval_right_deriv x
    obtain ⟨δh, hδh, hrh⟩ := h.eval_right_deriv x
    let δ := if δg ≤ δh then δg else δh
    have hδpos : Dyad.zero < δ := by
      by_cases hc : δg ≤ δh <;> simp [δ, hc, hδg, hδh]
    have hδg_le : δ ≤ δg := by
      by_cases hc : δg ≤ δh
      · simp [δ, hc, Dyad.le_refl]
      · simp [δ, hc]; exact Dyad.le_of_lt (Dyad.not_le.mp hc)
    have hδh_le : δ ≤ δh := by
      by_cases hc : δg ≤ δh
      · simp [δ, hc]
      · simp [δ, hc, Dyad.le_refl]
    let t := x + δ
    have hxt : x ≤ t := by
      have h1 := Dyad.add_le_add_left x (Dyad.le_of_lt hδpos)
      rw [Dyad.add_zero] at h1; exact h1
    have ht0 : Dyad.zero ≤ t := Dyad.le_trans hx hxt
    have h1 := hrg t hxt (Dyad.add_le_add_left x hδg_le)
    have h2 := hrh t hxt (Dyad.add_le_add_left x hδh_le)
    rw [heq t ht0, heq x hx] at h1
    have h3 : Dyad.mulPow2 (g.rSlope x) (t - x) = Dyad.mulPow2 (h.rSlope x) (t - x) :=
      Dyad.add_left_cancel (h1.symm.trans h2)
    have htx : t - x = δ := by
      simp only [t]
      rw [Dyad.sub_eq_add_neg, Dyad.add_comm x δ, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
    rw [htx] at h3
    exact Dyad.mulPow2_exp_inj hδpos h3
  have hlSlope_eq : ∀ x, Dyad.zero < x → g.lSlope x = h.lSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hδgx, hlg⟩ := g.eval_left_deriv hx
    obtain ⟨δh, hδh, hδhx, hlh⟩ := h.eval_left_deriv hx
    let δ := if δg ≤ δh then δg else δh
    have hδpos : Dyad.zero < δ := by
      by_cases hc : δg ≤ δh <;> simp [δ, hc, hδg, hδh]
    have hδg_le : δ ≤ δg := by
      by_cases hc : δg ≤ δh
      · simp [δ, hc, Dyad.le_refl]
      · simp [δ, hc]; exact Dyad.le_of_lt (Dyad.not_le.mp hc)
    have hδh_le : δ ≤ δh := by
      by_cases hc : δg ≤ δh
      · simp [δ, hc]
      · simp [δ, hc, Dyad.le_refl]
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
          Dyad.neg_add_self, Dyad.zero_add] at h1
      exact h1
    have h1 := hlg t (Dyad.add_le_add_left x (hneg_le δ δg hδg_le)) htx
    have h2 := hlh t (Dyad.add_le_add_left x (hneg_le δ δh hδh_le)) htx
    rw [heq x (Dyad.le_of_lt hx), heq t ht0] at h1
    have h3 : Dyad.mulPow2 (g.lSlope x) (x - t) = Dyad.mulPow2 (h.lSlope x) (x - t) :=
      Dyad.add_left_cancel (h1.symm.trans h2)
    have hxt : x - t = δ := by
      simp only [t]
      rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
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
    unfold PAHomeo.rSlope at hr
    unfold PAHomeo.lSlope at hl
    omega
  · have hle : q ≤ Dyad.zero := Dyad.not_lt.mp hq
    rw [lookupKnot_of_le_lo g.sorted hle, lookupKnot_of_le_lo h.sorted hle]

/-! ### Group Axioms & Abelianization Homomorphism for `PAHomeo` -/

theorem PAHomeo.comp_assoc (f g h : PAHomeo) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply PAHomeo.ext_eval
  intro x _
  simp [PAHomeo.comp_eval]

theorem PAHomeo.id_comp (g : PAHomeo) : PAHomeo.id.comp g = g := by
  apply PAHomeo.ext_eval
  intro x _
  rw [PAHomeo.comp_eval, PAHomeo.eval_id]

theorem PAHomeo.comp_id (g : PAHomeo) : g.comp PAHomeo.id = g := by
  apply PAHomeo.ext_eval
  intro x _
  rw [PAHomeo.comp_eval, PAHomeo.eval_id]

theorem PAHomeo.inv_comp (g : PAHomeo) : g.inv.comp g = PAHomeo.id := by
  apply PAHomeo.ext_eval
  intro x _
  rw [PAHomeo.comp_eval, g.inv_eval_cancel, PAHomeo.eval_id]

theorem PAHomeo.comp_inv (g : PAHomeo) : g.comp g.inv = PAHomeo.id := by
  apply PAHomeo.ext_eval
  intro x _
  rw [PAHomeo.comp_eval, g.eval_inv_cancel, PAHomeo.eval_id]

theorem PAHomeo.comp_inv_rev (g h : PAHomeo) :
    (g.comp h).inv = h.inv.comp g.inv := by
  apply PAHomeo.ext_eval
  intro x _
  have h1 : (g.comp h).eval ((g.comp h).inv.eval x) = x := (g.comp h).eval_inv_cancel x
  have h2 : (g.comp h).eval ((h.inv.comp g.inv).eval x) = x := by
    rw [PAHomeo.comp_eval, PAHomeo.comp_eval, h.eval_inv_cancel, g.eval_inv_cancel]
  exact (g.comp h).eval_injective (h1.trans h2.symm)

theorem PAHomeo.tailShift_id : PAHomeo.id.tailShift = Dyad.zero := by
  decide

theorem PAHomeo.tailShift_comp (g h : PAHomeo) :
    (g.comp h).tailShift = g.tailShift + h.tailShift := by
  -- Pick `M` exceeding all three `maxKnot` thresholds (plus `g.maxKnot - h.tailShift`).
  let M1 := if (g.comp h).maxKnot ≤ h.maxKnot then h.maxKnot else (g.comp h).maxKnot
  let M2 := g.maxKnot - h.tailShift
  let M := if M1 ≤ M2 then M2 else M1
  have hM1_ge_gh : (g.comp h).maxKnot ≤ M1 := by
    by_cases c : (g.comp h).maxKnot ≤ h.maxKnot
    · simp [M1, c]
    · simp [M1, c, Dyad.le_refl]
  have hM1_ge_h : h.maxKnot ≤ M1 := by
    by_cases c : (g.comp h).maxKnot ≤ h.maxKnot
    · simp [M1, c, Dyad.le_refl]
    · simp [M1, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have hM_ge_M1 : M1 ≤ M := by
    by_cases c : M1 ≤ M2
    · simp [M, c]
    · simp [M, c, Dyad.le_refl]
  have hM_ge_M2 : M2 ≤ M := by
    by_cases c : M1 ≤ M2
    · simp [M, c, Dyad.le_refl]
    · simp [M, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have hgh := (g.comp h).eval_tail (Dyad.le_trans hM1_ge_gh hM_ge_M1)
  have hh := h.eval_tail (Dyad.le_trans hM1_ge_h hM_ge_M1)
  have hM_g : g.maxKnot ≤ h.eval M := by
    rw [hh]
    have h1 := Dyad.add_le_add_right h.tailShift hM_ge_M2
    have h2 : M2 + h.tailShift = g.maxKnot := by
      simp only [M2]
      rw [Dyad.add_comm, Dyad.add_sub_cancel]
    rw [h2] at h1
    exact h1
  have hg := g.eval_tail hM_g
  have hev := PAHomeo.comp_eval g h M
  rw [hgh, hg, hh] at hev
  rw [Dyad.add_assoc, Dyad.add_comm h.tailShift g.tailShift] at hev
  exact Dyad.add_left_cancel hev

theorem PAHomeo.tailShift_inv (g : PAHomeo) : g.inv.tailShift = - g.tailShift := by
  have h := PAHomeo.tailShift_comp g g.inv
  rw [g.comp_inv, PAHomeo.tailShift_id] at h
  have h2 : (-g.tailShift) + Dyad.zero = (-g.tailShift) + (g.tailShift + g.inv.tailShift) := by
    rw [h]
  rw [Dyad.add_zero, ← Dyad.add_assoc, Dyad.neg_add_self, Dyad.zero_add] at h2
  exact h2.symm

theorem PAHomeo.chi_id : PAHomeo.id.chi = (0, Dyad.zero) := by
  unfold PAHomeo.chi
  rw [PAHomeo.tailShift_id]
  simp [PAHomeo.id, PAHomeo.a0, sumJumps]

theorem PAHomeo.chi_comp (g h : PAHomeo) :
    (g.comp h).chi = (g.chi.1 + h.chi.1, g.chi.2 + h.chi.2) := by
  simp [PAHomeo.chi, PAHomeo.a0_comp, PAHomeo.tailShift_comp]

theorem PAHomeo.chi_inv (g : PAHomeo) :
    g.inv.chi = (-g.chi.1, -g.chi.2) := by
  simp [PAHomeo.chi, PAHomeo.a0_inv, PAHomeo.tailShift_inv]

/-- Group commutator `[a, b] = a ∘ b ∘ a⁻¹ ∘ b⁻¹` in `PAHomeo`. -/
def PAHomeo.commutator (a b : PAHomeo) : PAHomeo :=
  (a.comp b).comp (a.inv.comp b.inv)

/-- Coarse abelianization `χ : F → ℤ × ℤ[1/2]` vanishes identically on ALL commutators. -/
theorem PAHomeo.chi_commutator (a b : PAHomeo) :
    (PAHomeo.commutator a b).chi = (0, Dyad.zero) := by
  unfold PAHomeo.commutator
  rw [chi_comp, chi_comp, chi_comp, chi_inv, chi_inv]
  apply Prod.ext
  · simp; omega
  · simp only
    rw [Dyad.add_assoc, ← Dyad.add_assoc b.chi.2, Dyad.add_comm b.chi.2 (-a.chi.2),
        Dyad.add_assoc (-a.chi.2) b.chi.2 (-b.chi.2), Dyad.add_neg_self, Dyad.add_zero,
        Dyad.add_neg_self]

theorem PAHomeo.isIntegerTail_id : PAHomeo.id.IsIntegerTail := rfl

theorem PAHomeo.isIntegerTail_comp {g h : PAHomeo}
    (hg : g.IsIntegerTail) (hh : h.IsIntegerTail) : (g.comp h).IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail at *
  rw [PAHomeo.tailShift_comp]
  have heq : g.tailShift + h.tailShift = Dyad.ofInt (g.tailShift.num + h.tailShift.num) := by
    apply Dyad.ext_val
    have hsp := Dyad.add_spec g.tailShift h.tailShift
    simp [hg, hh, Dyad.ofInt] at hsp ⊢
    exact hsp
  rw [heq]; rfl

theorem PAHomeo.isIntegerTail_inv {g : PAHomeo} (hg : g.IsIntegerTail) :
    g.inv.IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail at *
  rw [PAHomeo.tailShift_inv, Dyad.neg_exp]
  exact hg

/-- Natural-number power `g^k` in `PAHomeo`. -/
def PAHomeo.pow (g : PAHomeo) : Nat → PAHomeo
  | 0 => PAHomeo.id
  | k + 1 => g.comp (g.pow k)

theorem PAHomeo.pow_zero (g : PAHomeo) : g.pow 0 = PAHomeo.id := rfl
theorem PAHomeo.pow_succ (g : PAHomeo) (k : Nat) : g.pow (k + 1) = g.comp (g.pow k) := rfl

/-! ### Thompson Group `F` Generators `x_m`, `x_m⁻¹`, `bshift`, & Defining Relation -/

/-- Standard Brown–Geoghegan Thompson-`F` generator `x_m` on `[0, ∞)`:
    - `x_0`: slope `2` on `[0, 1]`, `x + 1` on `[1, ∞)` (`knots = [(1, -1)]`);
    - `x_m` (`m ≥ 1`): `id` on `[0, m]`, `2x - m` on `[m, m+1]`, `x + 1` on `[m+1, ∞)`
      (`knots = [(m, +1), (m+1, -1)]`). -/
def genX (m : Nat) : PAHomeo :=
  match m with
  | 0 =>
    ⟨[(Dyad.ofNat 1, -1)],
     ⟨by decide, trivial⟩,
     ⟨by decide, trivial⟩⟩
  | k + 1 =>
    ⟨[(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)],
     ⟨by
        change (0 : Int) * pow2 0 < ((k + 1 : Nat) : Int) * pow2 0
        simp,
      ⟨by
        change ((k + 1 : Nat) : Int) * pow2 0 < ((k + 2 : Nat) : Int) * pow2 0
        simp,
       trivial⟩⟩,
     ⟨by decide, ⟨by decide, trivial⟩⟩⟩

/-- Inverse Thompson generator `x_m⁻¹`. -/
def genXInv (m : Nat) : PAHomeo :=
  (genX m).inv

/-- Pure-`F⁺` generator `bshift(m, k, tb)` matching `s8s10-cdd101`:
    `x_m^{-k}` if `tb = true`, `x_m^{+k}` if `tb = false`. -/
def bshift (m k : Nat) (tb : Bool) : PAHomeo :=
  if tb then (genXInv m).pow k else (genX m).pow k

theorem PAHomeo.pow_inv (g : PAHomeo) (k : Nat) : (g.pow k).inv = g.inv.pow k := by
  induction k with
  | zero =>
    apply PAHomeo.ext; rfl
  | succ k ih =>
    have hcomm : ∀ n : Nat, g.inv.comp (g.inv.pow n) = (g.inv.pow n).comp g.inv := by
      intro n
      induction n with
      | zero => rw [PAHomeo.pow_zero, PAHomeo.comp_id, PAHomeo.id_comp]
      | succ n ihn =>
        rw [PAHomeo.pow_succ, PAHomeo.comp_assoc, ← ihn]
    rw [PAHomeo.pow_succ, PAHomeo.comp_inv_rev, ih, PAHomeo.pow_succ, hcomm]

theorem bshift_zero (m : Nat) (tb : Bool) : bshift m 0 tb = PAHomeo.id := by
  cases tb <;> rfl

theorem bshift_one_false (m : Nat) : bshift m 1 false = genX m := by
  unfold bshift
  simp only [Bool.false_eq_true, ↓reduceIte, PAHomeo.pow, PAHomeo.comp_id]

theorem bshift_one_true (m : Nat) : bshift m 1 true = genXInv m := by
  unfold bshift
  simp only [↓reduceIte, PAHomeo.pow, PAHomeo.comp_id]

theorem bshift_inv (m k : Nat) (tb : Bool) : (bshift m k tb).inv = bshift m k (!tb) := by
  cases tb with
  | false =>
    simp only [bshift, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact PAHomeo.pow_inv (genX m) k
  | true =>
    simp only [bshift, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [PAHomeo.pow_inv, genXInv, PAHomeo.inv_inv]

theorem PAHomeo.isIntegerTail_pow {g : PAHomeo} (hg : g.IsIntegerTail) (k : Nat) :
    (g.pow k).IsIntegerTail := by
  induction k with
  | zero => exact PAHomeo.isIntegerTail_id
  | succ k ih => exact PAHomeo.isIntegerTail_comp hg ih

theorem genX_a0 (m : Nat) : (genX m).a0 = if m = 0 then 1 else 0 := by
  cases m <;> simp [genX, PAHomeo.a0, sumJumps]

theorem Dyad.ofNat_sub_ofNat (a b : Nat) :
    Dyad.ofNat a - Dyad.ofNat b = Dyad.ofInt ((a : Int) - (b : Int)) := by
  apply Dyad.ext_val
  have h := Dyad.add_spec (Dyad.ofNat a) (-Dyad.ofNat b)
  change (Dyad.ofNat a + (-Dyad.ofNat b)).num * pow2 0 =
    ((a : Int) - (b : Int)) * pow2 (Dyad.ofNat a + (-Dyad.ofNat b)).exp
  simp only [Dyad.ofNat, Dyad.ofInt, Dyad.neg_num, Dyad.neg_exp, Nat.add_zero, pow2_zero,
             Int.mul_one] at h ⊢
  rw [h]
  have hab : (a : Int) + -(b : Int) = (a : Int) - (b : Int) := by omega
  rw [hab]

theorem Dyad.ofNat_add_ofNat (a b : Nat) :
    Dyad.ofNat a + Dyad.ofNat b = Dyad.ofNat (a + b) := by
  apply Dyad.ext_val
  have h := Dyad.add_spec (Dyad.ofNat a) (Dyad.ofNat b)
  simp [Dyad.ofNat, Dyad.ofInt] at h ⊢
  omega

theorem Dyad.mulPow2_one_ofNat (n : Nat) :
    Dyad.mulPow2 1 (Dyad.ofNat n) = Dyad.ofNat (2 * n) := by
  apply Dyad.ext_val
  have h := Dyad.mulPow2_nonneg_spec (by omega : (0 : Int) ≤ 1) (Dyad.ofNat n)
  have hp1 : pow2 (1 : Int).toNat = 2 := by decide
  change (Dyad.mulPow2 1 (Dyad.ofNat n)).num * pow2 0 =
    ((2 * n : Nat) : Int) * pow2 (Dyad.mulPow2 1 (Dyad.ofNat n)).exp
  simp only [Dyad.ofNat, Dyad.ofInt, pow2_zero, Int.mul_one, hp1] at h ⊢
  rw [h]
  have h2n : (n : Int) * 2 = ((2 * n : Nat) : Int) := by omega
  rw [h2n]

theorem Dyad.ofNat_le_iff (a b : Nat) : Dyad.ofNat a ≤ Dyad.ofNat b ↔ a ≤ b := by
  change ((a : Int) * pow2 0 ≤ (b : Int) * pow2 0) ↔ a ≤ b
  simp

theorem Dyad.ofNat_lt_iff (a b : Nat) : Dyad.ofNat a < Dyad.ofNat b ↔ a < b := by
  change ((a : Int) * pow2 0 < (b : Int) * pow2 0) ↔ a < b
  simp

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
    unfold PAHomeo.eval
    rw [ha0, hkn]
    unfold evalFrom
    have h0 : Dyad.ofNat 0 = Dyad.zero := rfl
    have h1 : Dyad.ofNat 1 = Dyad.one := rfl
    rw [h0]
    by_cases hx0 : x ≤ Dyad.zero
    · have hxeq : x = Dyad.zero := Dyad.le_antisymm hx0 hx
      subst hxeq
      have h01 : Dyad.zero ≤ Dyad.one := by decide
      rw [h1, if_pos h01, if_pos (Dyad.le_refl Dyad.zero),
          Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]
    · rw [if_neg hx0]
      by_cases hx1 : x ≤ Dyad.ofNat 1
      · rw [if_pos hx1, if_pos hx1]
      · rw [if_neg hx1, if_neg hx1]
        have h10 : Dyad.ofNat 1 - Dyad.zero = Dyad.ofNat 1 := Dyad.sub_zero _
        have hm1 : Dyad.mulPow2 1 (Dyad.ofNat 1) = Dyad.ofNat 2 := Dyad.mulPow2_one_ofNat 1
        have h0s : (1 : Int) + -1 = 0 := by omega
        rw [h10, Dyad.zero_add, hm1, h0s]
        unfold evalFrom
        rw [Dyad.mulPow2_zero_exp]
        have h21 : Dyad.ofNat 2 + (x - Dyad.ofNat 1) = x + Dyad.one := by
          have h2 : Dyad.ofNat 2 = Dyad.ofNat 1 + Dyad.one := by decide
          rw [h2, Dyad.add_comm (Dyad.ofNat 1) Dyad.one, Dyad.add_assoc, Dyad.add_sub_cancel,
              Dyad.add_comm]
        exact h21
  | succ k =>
    have ha0 : (genX (k + 1)).a0 = 0 := by
      simp [genX, PAHomeo.a0, sumJumps]
    have hkn : (genX (k + 1)).knots = [(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)] := rfl
    unfold PAHomeo.eval
    rw [ha0, hkn]
    unfold evalFrom
    by_cases hxk : x ≤ Dyad.ofNat (k + 1)
    · rw [if_pos hxk, if_pos hxk, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add]
    · rw [if_neg hxk, if_neg hxk]
      have hstep1 : Dyad.zero + Dyad.mulPow2 0 (Dyad.ofNat (k + 1) - Dyad.zero) = Dyad.ofNat (k + 1) := by
        rw [Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add]
      have hs1 : (0 : Int) + 1 = 1 := by omega
      rw [hstep1, hs1]
      unfold evalFrom
      by_cases hxk2 : x ≤ Dyad.ofNat (k + 2)
      · rw [if_pos hxk2, if_pos hxk2]
      · rw [if_neg hxk2, if_neg hxk2]
        have hd : Dyad.ofNat (k + 2) - Dyad.ofNat (k + 1) = Dyad.ofNat 1 := by
          rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofNat, Dyad.ofInt]; omega
        have hm2 : Dyad.mulPow2 1 (Dyad.ofNat 1) = Dyad.ofNat 2 := Dyad.mulPow2_one_ofNat 1
        have hadd : Dyad.ofNat (k + 1) + Dyad.ofNat 2 = Dyad.ofNat (k + 3) := by
          rw [Dyad.ofNat_add_ofNat]
        have hs2 : (1 : Int) + -1 = 0 := by omega
        rw [hd, hm2, hadd, hs2]
        unfold evalFrom
        rw [Dyad.mulPow2_zero_exp]
        have h32 : Dyad.ofNat (k + 3) = Dyad.ofNat (k + 2) + Dyad.one := by
          change Dyad.ofNat (k + 3) = Dyad.ofNat (k + 2) + Dyad.ofNat 1
          rw [Dyad.ofNat_add_ofNat]
        rw [h32, Dyad.add_comm (Dyad.ofNat (k + 2)) Dyad.one, Dyad.add_assoc,
            Dyad.add_sub_cancel, Dyad.add_comm]

theorem genX_tailShift (m : Nat) : (genX m).tailShift = Dyad.one := by
  let M := if (genX m).maxKnot ≤ Dyad.ofNat (m + 2) then Dyad.ofNat (m + 2) else (genX m).maxKnot
  have hM1 : (genX m).maxKnot ≤ M := by
    by_cases c : (genX m).maxKnot ≤ Dyad.ofNat (m + 2)
    · simp [M, c]
    · simp [M, c, Dyad.le_refl]
  have hM2 : Dyad.ofNat (m + 2) ≤ M := by
    by_cases c : (genX m).maxKnot ≤ Dyad.ofNat (m + 2)
    · simp [M, c, Dyad.le_refl]
    · simp [M, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
  have h0M : Dyad.zero ≤ M := Dyad.le_trans (by
    change (0 : Int) * pow2 0 ≤ ((m + 2 : Nat) : Int) * pow2 0; simp; omega) hM2
  have hgt1 : ¬ (M ≤ Dyad.ofNat m) := by
    apply Dyad.not_le.mpr
    exact Dyad.lt_of_lt_of_le ((Dyad.ofNat_lt_iff m (m + 2)).mpr (by omega)) hM2
  have hgt2 : ¬ (M ≤ Dyad.ofNat (m + 1)) := by
    apply Dyad.not_le.mpr
    exact Dyad.lt_of_lt_of_le ((Dyad.ofNat_lt_iff (m + 1) (m + 2)).mpr (by omega)) hM2
  have ht := (genX m).eval_tail hM1
  have hg := genX_eval m h0M
  rw [if_neg hgt1, if_neg hgt2] at hg
  exact Dyad.add_left_cancel (ht.symm.trans hg)

theorem genX_isIntegerTail (m : Nat) : (genX m).IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail
  rw [genX_tailShift]; rfl

theorem genXInv_isIntegerTail (m : Nat) : (genXInv m).IsIntegerTail :=
  PAHomeo.isIntegerTail_inv (genX_isIntegerTail m)

theorem bshift_isIntegerTail (m k : Nat) (tb : Bool) : (bshift m k tb).IsIntegerTail := by
  cases tb with
  | false => exact PAHomeo.isIntegerTail_pow (genX_isIntegerTail m) k
  | true => exact PAHomeo.isIntegerTail_pow (genXInv_isIntegerTail m) k

theorem genX_chi (m : Nat) : (genX m).chi = (if m = 0 then 1 else 0, Dyad.one) := by
  simp [PAHomeo.chi, genX_a0, genX_tailShift]

theorem genXInv_eval (m : Nat) {y : Dyad} (hy : Dyad.zero ≤ y) :
    (genXInv m).eval y =
      if y ≤ Dyad.ofNat m then y
      else if y ≤ Dyad.ofNat (m + 2) then
        Dyad.ofNat m + Dyad.mulPow2 (-1) (y - Dyad.ofNat m)
      else
        y - Dyad.one := by
  unfold genXInv
  apply (genX m).eval_injective
  rw [(genX m).eval_inv_cancel]
  by_cases hym : y ≤ Dyad.ofNat m
  · rw [if_pos hym, genX_eval m hy, if_pos hym]
  · rw [if_neg hym]
    have hmy : Dyad.ofNat m < y := Dyad.not_le.mp hym
    by_cases hym2 : y ≤ Dyad.ofNat (m + 2)
    · rw [if_pos hym2]
      let x := Dyad.ofNat m + Dyad.mulPow2 (-1) (y - Dyad.ofNat m)
      have hpos : Dyad.zero < Dyad.mulPow2 (-1) (y - Dyad.ofNat m) :=
        Dyad.mulPow2_pos_of_pos (-1) ((Dyad.sub_pos_iff _ _).mpr hmy)
      have hmx : Dyad.ofNat m < x := by
        have h := Dyad.add_lt_add_left (Dyad.ofNat m) hpos
        rw [Dyad.add_zero] at h; exact h
      have h0m : Dyad.zero ≤ Dyad.ofNat m := (Dyad.ofNat_le_iff 0 m).mpr (Nat.zero_le m)
      have h0x : Dyad.zero ≤ x := Dyad.le_of_lt (Dyad.lt_of_le_of_lt h0m hmx)
      have hxm1 : x ≤ Dyad.ofNat (m + 1) := by
        have hd : y - Dyad.ofNat m ≤ Dyad.ofNat 2 := by
          have h1 := Dyad.add_le_add_right (-Dyad.ofNat m) hym2
          have h2 : Dyad.ofNat (m + 2) - Dyad.ofNat m = Dyad.ofNat 2 := by
            rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofNat, Dyad.ofInt]; omega
          rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, h2] at h1
          exact h1
        have hhalf : Dyad.mulPow2 (-1) (y - Dyad.ofNat m) ≤ Dyad.ofNat 1 := by
          have h1 := Dyad.mulPow2_mono (-1) hd
          have h2 : Dyad.mulPow2 (-1) (Dyad.ofNat 2) = Dyad.ofNat 1 := by decide
          rw [h2] at h1; exact h1
        have h3 := Dyad.add_le_add_left (Dyad.ofNat m) hhalf
        rw [Dyad.ofNat_add_ofNat] at h3
        exact h3
      rw [genX_eval m h0x, if_neg (Dyad.not_le.mpr hmx), if_pos hxm1]
      have hsub : x - Dyad.ofNat m = Dyad.mulPow2 (-1) (y - Dyad.ofNat m) := by
        simp only [x]
        rw [Dyad.sub_eq_add_neg, Dyad.add_comm (Dyad.ofNat m), Dyad.add_assoc,
            Dyad.add_neg_self, Dyad.add_zero]
      rw [hsub, Dyad.mulPow2_mulPow2]
      have h0 : (1 : Int) + -1 = 0 := by omega
      rw [h0, Dyad.mulPow2_zero_exp, Dyad.add_sub_cancel]
    · rw [if_neg hym2]
      have hm2y : Dyad.ofNat (m + 2) < y := Dyad.not_le.mp hym2
      have hm1_lt : Dyad.ofNat (m + 1) < y - Dyad.one := by
        have h1 := Dyad.add_lt_add_right (-Dyad.one) hm2y
        have h2 : Dyad.ofNat (m + 2) - Dyad.one = Dyad.ofNat (m + 1) := by
          change Dyad.ofNat (m + 2) - Dyad.ofNat 1 = Dyad.ofNat (m + 1)
          rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofNat, Dyad.ofInt]; omega
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, h2] at h1
        exact h1
      have h0m1 : Dyad.zero ≤ Dyad.ofNat (m + 1) := (Dyad.ofNat_le_iff 0 (m + 1)).mpr (Nat.zero_le _)
      have h0ym1 : Dyad.zero ≤ y - Dyad.one := Dyad.le_of_lt (Dyad.lt_of_le_of_lt h0m1 hm1_lt)
      have hm_lt : Dyad.ofNat m < y - Dyad.one :=
        Dyad.lt_trans ((Dyad.ofNat_lt_iff m (m + 1)).mpr (by omega)) hm1_lt
      rw [genX_eval m h0ym1, if_neg (Dyad.not_le.mpr hm_lt), if_neg (Dyad.not_le.mpr hm1_lt)]
      rw [Dyad.add_comm, Dyad.add_sub_cancel]

/-- **Thompson's Defining Relation** in `F_{ℝ₊}`:
    for ALL `m < n`, `x_m ∘ x_n ∘ x_m⁻¹ = x_{n + 1}`! -/
theorem thompson_relation (m n : Nat) (hmn : m < n) :
    (genX m).comp ((genX n).comp (genXInv m)) = genX (n + 1) := by
  apply PAHomeo.ext_eval
  intro x hx
  rw [PAHomeo.comp_eval, PAHomeo.comp_eval]
  have hy0 : Dyad.zero ≤ (genXInv m).eval x := (genXInv m).eval_nonneg hx
  have hz0 : Dyad.zero ≤ (genX n).eval ((genXInv m).eval x) := (genX n).eval_nonneg hy0
  rw [genX_eval (n + 1) hx]
  by_cases hx_m2 : x ≤ Dyad.ofNat (m + 2)
  · have hx_n1 : x ≤ Dyad.ofNat (n + 1) :=
      Dyad.le_trans hx_m2 ((Dyad.ofNat_le_iff (m + 2) (n + 1)).mpr (by omega))
    rw [if_pos hx_n1]
    have hinv_le_m1 : (genXInv m).eval x ≤ Dyad.ofNat (m + 1) := by
      have h1 := (genXInv m).eval_mono hx_m2
      have h2 : (genXInv m).eval (Dyad.ofNat (m + 2)) = Dyad.ofNat (m + 1) := by
        unfold genXInv
        apply (genX m).eval_injective
        rw [(genX m).eval_inv_cancel]
        have h0 : Dyad.zero ≤ Dyad.ofNat (m + 1) := (Dyad.ofNat_le_iff 0 (m + 1)).mpr (Nat.zero_le _)
        rw [genX_eval m h0,
            if_neg (Dyad.not_le.mpr ((Dyad.ofNat_lt_iff m (m + 1)).mpr (by omega))),
            if_pos (Dyad.le_refl _)]
        have hd : Dyad.ofNat (m + 1) - Dyad.ofNat m = Dyad.ofNat 1 := by
          rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofNat, Dyad.ofInt]; omega
        rw [hd, Dyad.mulPow2_one_ofNat 1, Dyad.ofNat_add_ofNat]
      rw [h2] at h1; exact h1
    have hinv_le_n : (genXInv m).eval x ≤ Dyad.ofNat n :=
      Dyad.le_trans hinv_le_m1 ((Dyad.ofNat_le_iff (m + 1) n).mpr (by omega))
    rw [genX_eval n hy0, if_pos hinv_le_n]
    exact (genX m).eval_inv_cancel x
  · have hm2_lt : Dyad.ofNat (m + 2) < x := Dyad.not_le.mp hx_m2
    have hm_lt : Dyad.ofNat m < x :=
      Dyad.lt_trans ((Dyad.ofNat_lt_iff m (m + 2)).mpr (by omega)) hm2_lt
    have hinv_eq : (genXInv m).eval x = x - Dyad.one := by
      rw [genXInv_eval m hx, if_neg (Dyad.not_le.mpr hm_lt), if_neg hx_m2]
    have hm1_lt_y : Dyad.ofNat (m + 1) < x - Dyad.one := by
      have h1 := Dyad.add_lt_add_right (-Dyad.one) hm2_lt
      have h2 : Dyad.ofNat (m + 2) - Dyad.one = Dyad.ofNat (m + 1) := by
        change Dyad.ofNat (m + 2) - Dyad.ofNat 1 = Dyad.ofNat (m + 1)
        rw [Dyad.ofNat_sub_ofNat]; apply Dyad.ext <;> simp [Dyad.ofNat, Dyad.ofInt]; omega
      rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, h2] at h1
      exact h1
    have hsub1 : ∀ k : Nat, x - Dyad.one ≤ Dyad.ofNat k ↔ x ≤ Dyad.ofNat (k + 1) := by
      intro k
      have hk1 : Dyad.ofNat k + Dyad.one = Dyad.ofNat (k + 1) := Dyad.ofNat_add_ofNat k 1
      constructor
      · intro h
        have h1 := Dyad.add_le_add_right Dyad.one h
        rw [Dyad.add_comm (x - Dyad.one), Dyad.add_sub_cancel, hk1] at h1
        exact h1
      · intro h
        have h1 := Dyad.add_le_add_right (-Dyad.one) h
        have h2 : Dyad.ofNat (k + 1) - Dyad.one = Dyad.ofNat k := by
          rw [← hk1, Dyad.sub_eq_add_neg, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
        rw [← Dyad.sub_eq_add_neg, ← Dyad.sub_eq_add_neg, h2] at h1
        exact h1
    have hxm_tail : ∀ z : Dyad, Dyad.ofNat (m + 1) < z → (genX m).eval z = z + Dyad.one := by
      intro z hz
      have h0z : Dyad.zero ≤ z :=
        Dyad.le_of_lt (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 0 (m + 1)).mpr (Nat.zero_le _)) hz)
      have hmz : Dyad.ofNat m < z :=
        Dyad.lt_trans ((Dyad.ofNat_lt_iff m (m + 1)).mpr (by omega)) hz
      rw [genX_eval m h0z, if_neg (Dyad.not_le.mpr hmz), if_neg (Dyad.not_le.mpr hz)]
    rw [hinv_eq] at hy0 hz0 ⊢
    rw [genX_eval n hy0]
    by_cases hx_n1 : x ≤ Dyad.ofNat (n + 1)
    · rw [if_pos hx_n1, if_pos ((hsub1 n).mpr hx_n1)]
      rw [hxm_tail (x - Dyad.one) hm1_lt_y, Dyad.add_comm, Dyad.add_sub_cancel]
    · rw [if_neg hx_n1, if_neg (fun h => hx_n1 ((hsub1 n).mp h))]
      by_cases hx_n2 : x ≤ Dyad.ofNat (n + 2)
      · rw [if_pos hx_n2, if_pos ((hsub1 (n + 1)).mpr hx_n2)]
        have hlt_n : Dyad.ofNat n < x - Dyad.one := Dyad.not_le.mp (fun h => hx_n1 ((hsub1 n).mp h))
        have hpos : Dyad.zero < Dyad.mulPow2 1 ((x - Dyad.one) - Dyad.ofNat n) :=
          Dyad.mulPow2_pos_of_pos 1 ((Dyad.sub_pos_iff _ _).mpr hlt_n)
        have hgt_m1 : Dyad.ofNat (m + 1) < Dyad.ofNat n + Dyad.mulPow2 1 ((x - Dyad.one) - Dyad.ofNat n) := by
          have h1 : Dyad.ofNat (m + 1) ≤ Dyad.ofNat n := (Dyad.ofNat_le_iff (m + 1) n).mpr (by omega)
          have h2 : Dyad.ofNat n < Dyad.ofNat n + Dyad.mulPow2 1 ((x - Dyad.one) - Dyad.ofNat n) := by
            have h3 := Dyad.add_lt_add_left (Dyad.ofNat n) hpos
            rw [Dyad.add_zero] at h3; exact h3
          exact Dyad.lt_of_le_of_lt h1 h2
        rw [hxm_tail _ hgt_m1]
        have hsub_eq : (x - Dyad.one) - Dyad.ofNat n = x - Dyad.ofNat (n + 1) := by
          have hn1 : Dyad.ofNat (n + 1) = Dyad.ofNat n + Dyad.one := (Dyad.ofNat_add_ofNat n 1).symm
          rw [hn1, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg, Dyad.sub_eq_add_neg,
              Dyad.neg_add, Dyad.add_assoc, Dyad.add_comm (-Dyad.one) (-Dyad.ofNat n)]
        have hn1_add : Dyad.ofNat n + Dyad.one = Dyad.ofNat (n + 1) := Dyad.ofNat_add_ofNat n 1
        rw [hsub_eq, Dyad.add_assoc, Dyad.add_comm (Dyad.mulPow2 1 _), ← Dyad.add_assoc, hn1_add]
      · rw [if_neg hx_n2, if_neg (fun h => hx_n2 ((hsub1 (n + 1)).mp h))]
        have heq_x : (x - Dyad.one) + Dyad.one = x := by
          rw [Dyad.add_comm, Dyad.add_sub_cancel]
        rw [heq_x]
        have hm1_lt_x : Dyad.ofNat (m + 1) < x :=
          Dyad.lt_trans ((Dyad.ofNat_lt_iff (m + 1) (m + 2)).mpr (by omega)) hm2_lt
        exact hxm_tail x hm1_lt_x

/-! ============================================================================
    PART 4 — Log-Slope Breakpoint 1-Cocycle `J_g ∈ Z¹(F, Div(ℤ[1/2]₊))`
    ============================================================================ -/

/-- Log-slope breakpoint jump cocycle `J_g(x) = log₂ g'_+(x) - log₂ g'_-(x)`. -/
def J (g : PAHomeo) : Divisor :=
  fun x => g.rSlope x - g.lSlope x

/-- Exact coincidence between the analytic log-derivative jump `J_g(x)` and
    canonical breakpoint lookup. -/
theorem J_eq_lookup (g : PAHomeo) (x : Dyad) :
    J g x = lookupKnot g.knots x := by
  unfold J PAHomeo.rSlope PAHomeo.lSlope
  have h := sumJumpsGe_sub_Gt g.sorted x
  omega

/-- Bundled finitely supported divisor `JDiv g ∈ Div(ℤ[1/2]₊)`. -/
def JDiv (g : PAHomeo) : FinDivisor :=
  ⟨g.knots, g.sorted, g.nonzero⟩

theorem JDiv_toFn (g : PAHomeo) (x : Dyad) :
    (JDiv g).toFn x = J g x :=
  (J_eq_lookup g x).symm

theorem JDiv_mem_support_iff (g : PAHomeo) (x : Dyad) :
    x ∈ (JDiv g).support ↔ J g x ≠ 0 := by
  rw [(JDiv g).mem_support_iff, JDiv_toFn]

theorem J_of_nonpos (g : PAHomeo) {x : Dyad} (hx : x ≤ Dyad.zero) : J g x = 0 := by
  rw [J_eq_lookup]
  exact lookupKnot_of_le_lo g.sorted hx

theorem J_id (x : Dyad) : J PAHomeo.id x = 0 := by
  rw [J_eq_lookup]; rfl

theorem JDiv_id : JDiv PAHomeo.id = FinDivisor.zero := rfl

/-- Right `F`-module pullback action `(h^* D)(x) = D(h(x))` on `FinDivisor`. -/
def FinDivisor.pullback (h : PAHomeo) (D : FinDivisor) : FinDivisor :=
  ⟨pullbackKnots h D.entries,
   by change ChainLt Dyad.zero (pullbackKnots h D.entries)
      rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h D.sorted,
   pullbackKnots_nonzero h D.nonzero⟩

theorem FinDivisor.pullback_toFn (h : PAHomeo) (D : FinDivisor) (x : Dyad) :
    (D.pullback h).toFn x = D.toFn (h.eval x) :=
  lookupKnot_pullbackKnots h D.entries x

theorem FinDivisor.pullback_id (D : FinDivisor) :
    D.pullback PAHomeo.id = D := by
  apply FinDivisor.ext_toFn
  intro x
  rw [FinDivisor.pullback_toFn, PAHomeo.eval_id]

/-- Exact right group-action law `(g ∘ h)^* D = h^* (g^* D)`. -/
theorem FinDivisor.pullback_comp (g h : PAHomeo) (D : FinDivisor) :
    D.pullback (g.comp h) = (D.pullback g).pullback h := by
  apply FinDivisor.ext_toFn
  intro x
  rw [FinDivisor.pullback_toFn, FinDivisor.pullback_toFn, FinDivisor.pullback_toFn,
      PAHomeo.comp_eval]

theorem FinDivisor.pullback_add (h : PAHomeo) (D₁ D₂ : FinDivisor) :
    (D₁ + D₂).pullback h = D₁.pullback h + D₂.pullback h := by
  apply FinDivisor.ext_toFn
  intro x
  simp [FinDivisor.pullback_toFn, FinDivisor.toFn_add]

theorem FinDivisor.pullback_neg (h : PAHomeo) (D : FinDivisor) :
    (-D).pullback h = -(D.pullback h) := by
  apply FinDivisor.ext_toFn
  intro x
  simp [FinDivisor.pullback_toFn, FinDivisor.toFn_neg]

theorem sumJumps_pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) :
    sumJumps (pullbackKnots h ks) = sumJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨yk, kk⟩
    change kk + sumJumps (pullbackKnots h rest) = kk + sumJumps rest
    rw [ih]

theorem sumAbsJumps_pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) :
    sumAbsJumps (pullbackKnots h ks) = sumAbsJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨yk, kk⟩
    change kk.natAbs + sumAbsJumps (pullbackKnots h rest) = kk.natAbs + sumAbsJumps rest
    rw [ih]

theorem FinDivisor.pullback_mass (h : PAHomeo) (D : FinDivisor) :
    (D.pullback h).mass = D.mass :=
  sumJumps_pullbackKnots h D.entries

theorem FinDivisor.pullback_card (h : PAHomeo) (D : FinDivisor) :
    (D.pullback h).card = D.card :=
  List.length_map ..

theorem FinDivisor.pullback_l1Norm (h : PAHomeo) (D : FinDivisor) :
    (D.pullback h).l1Norm = D.l1Norm :=
  sumAbsJumps_pullbackKnots h D.entries

/-- **Exact 1-Cocycle Identity**:
    `J (g ∘ h) x = J h x + J g (h x)` for ALL `g, h ∈ F_{ℝ₊}` and ALL `x ∈ ℤ[1/2]`. -/
theorem J_comp (g h : PAHomeo) (x : Dyad) :
    J (g.comp h) x = J h x + J g (h.eval x) := by
  rw [J_eq_lookup, J_eq_lookup, J_eq_lookup]
  unfold PAHomeo.comp
  rw [lookupKnot_mergeKnots h.sorted
        (by change ChainLt Dyad.zero (pullbackKnots h g.knots)
            rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted) x,
      lookupKnot_pullbackKnots]

/-- Bundled divisor-level 1-cocycle equation: `JDiv (g ∘ h) = JDiv h + h^* (JDiv g)`. -/
theorem JDiv_comp (g h : PAHomeo) :
    JDiv (g.comp h) = JDiv h + (JDiv g).pullback h := by
  apply FinDivisor.ext_toFn
  intro x
  rw [JDiv_toFn, FinDivisor.toFn_add, FinDivisor.pullback_toFn, JDiv_toFn, JDiv_toFn]
  exact J_comp g h x

/-- **Inverse Cocycle Identity**:
    `J (g⁻¹) x = - J g (g⁻¹ x)` for ALL `g ∈ F_{ℝ₊}` and ALL `x ∈ ℤ[1/2]`. -/
theorem J_inv (g : PAHomeo) (x : Dyad) :
    J g.inv x = - J g (g.inv.eval x) := by
  have h := J_comp g g.inv x
  rw [g.comp_inv, J_id] at h
  omega

/-- Bundled divisor-level inverse cocycle equation: `JDiv (g⁻¹) = -(g⁻¹)^* (JDiv g)`. -/
theorem JDiv_inv (g : PAHomeo) :
    JDiv g.inv = - ((JDiv g).pullback g.inv) := by
  apply FinDivisor.ext_toFn
  intro x
  rw [JDiv_toFn, FinDivisor.toFn_neg, FinDivisor.pullback_toFn, JDiv_toFn]
  exact J_inv g x

/-- **Endpoint-Abelianization Conservation Law**:
    the total mass of `J_g` over its support equals `a_∞(g) - a₀(g) = -a₀(g)`. -/
theorem J_mass_conservation (g : PAHomeo) :
    (JDiv g).mass = - g.a0 := by
  change sumJumps g.knots = - (- sumJumps g.knots)
  omega

theorem a0_eq_neg_J_mass (g : PAHomeo) :
    g.a0 = - (JDiv g).mass := by
  rw [J_mass_conservation]; omega

/-- Explicit sum over the finite support list equals `-a₀(g)`. -/
theorem J_sum_over_support (g : PAHomeo) :
    (JDiv g).support.foldr (fun x acc => J g x + acc) 0 = - g.a0 := by
  rw [← J_mass_conservation]
  unfold JDiv FinDivisor.support FinDivisor.mass
  have haux : ∀ (lo : Dyad) (ks : List (Dyad × Int)), ChainLt lo ks →
      (ks.map Prod.fst).foldr (fun x acc => lookupKnot ks x + acc) 0 = sumJumps ks := by
    intro lo ks hs
    induction ks generalizing lo with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      simp only [List.map_cons, List.foldr_cons, sumJumps]
      have hhead : lookupKnot ((xk, jk) :: rest) xk = jk := by simp [lookupKnot]
      have htail : ∀ (zs : List Dyad), (∀ z ∈ zs, xk < z) →
          zs.foldr (fun x acc => lookupKnot ((xk, jk) :: rest) x + acc) 0 =
          zs.foldr (fun x acc => lookupKnot rest x + acc) 0 := by
        intro zs hzs
        induction zs with
        | nil => rfl
        | cons z zs' ihr =>
          have hne : z ≠ xk := (Dyad.ne_of_lt (hzs z (List.mem_cons_self ..))).symm
          have hlk : lookupKnot ((xk, jk) :: rest) z = lookupKnot rest z := by
            simp [lookupKnot, hne]
          simp only [List.foldr_cons]
          rw [hlk, ihr (fun w hw => hzs w (List.mem_cons_of_mem _ hw))]
      rw [hhead, htail (rest.map Prod.fst) (fun z hz => by
        rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
        exact ChainLt.mem_gt hs.2 hq), ih xk hs.2]
  have hfn : ∀ (zs : List Dyad),
      zs.foldr (fun x acc => J g x + acc) 0 =
      zs.foldr (fun x acc => lookupKnot g.knots x + acc) 0 := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs' ihr => simp only [List.foldr_cons, J_eq_lookup]
  rw [hfn]
  exact haux Dyad.zero g.knots g.sorted

/-- **Cohomology Non-Triviality (`[J] ≠ 0 ∈ H¹(F, Div(ℤ[1/2]₊))`)**:
    `J` is NOT a 1-coboundary `g ↦ g^* D - D` for any finitely supported divisor `D`
    (every coboundary has total mass `0`, while `mass(J_{x₀}) = -1 ≠ 0`). -/
theorem J_not_coboundary :
    ¬ ∃ D : FinDivisor, ∀ g : PAHomeo, JDiv g = D.pullback g + (-D) := by
  rintro ⟨D, hD⟩
  have h0 := hD (genX 0)
  have hmass : (JDiv (genX 0)).mass = (D.pullback (genX 0) + (-D)).mass := by rw [h0]
  rw [J_mass_conservation, genX_a0] at hmass
  have hneg_mass : (-D).mass = - D.mass := by
    have haux : ∀ ks : List (Dyad × Int), sumJumps (negKnots ks) = - sumJumps ks := by
      intro ks; induction ks with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨xk, jk⟩
        simp only [negKnots, sumJumps, ih]; omega
    exact haux D.entries
  rw [FinDivisor.mass_add, FinDivisor.pullback_mass, hneg_mass] at hmass
  simp at hmass
  omega

/-! ============================================================================
    PART 5 — Faithfulness on `[F, F]` (and all of `F`) & Subadditive Norms `B, V`
    ============================================================================ -/

/-- **Faithfulness Theorem (with explicit `a₀ = 0`)**:
    if `a₀(g) = 0` and `J_g ≡ 0`, then `g = id`. -/
theorem faithfulness_a0_J (g : PAHomeo) (_ha : g.a0 = 0)
    (hJ : ∀ x, J g x = 0) : g = PAHomeo.id := by
  apply PAHomeo.ext
  apply knots_ext_lookup g.sorted g.nonzero PAHomeo.id.sorted PAHomeo.id.nonzero
  intro q
  rw [← J_eq_lookup, hJ q]
  rfl

/-- **Strong Faithfulness Theorem**:
    `J_g ≡ 0` alone implies `a₀(g) = 0` (by Conservation Law) and `g = id`! -/
theorem faithfulness_J (g : PAHomeo) (hJ : ∀ x, J g x = 0) :
    g = PAHomeo.id := by
  have ha : g.a0 = 0 := by
    rw [← Int.neg_neg g.a0, ← J_sum_over_support]
    have h0 : ∀ zs : List Dyad, zs.foldr (fun x acc => J g x + acc) 0 = 0 := by
      intro zs; induction zs with
      | nil => rfl
      | cons z zs' ih => simp [hJ z, ih]
    rw [h0]; rfl
  exact faithfulness_a0_J g ha hJ

/-- **Full Injectivity of the 1-Cocycle on `F_{ℝ₊}`**:
    `J_g = J_h → g = h` (100% faithful without contradicting simplicity of `[F, F]`,
    because `J` is a twisted 1-cocycle with non-trivial pullback action `h^* J_g`). -/
theorem J_injective {g h : PAHomeo} (heq : ∀ x, J g x = J h x) : g = h := by
  have hgh : g.comp h.inv = PAHomeo.id := by
    apply faithfulness_J
    intro x
    rw [J_comp, J_inv, heq (h.inv.eval x)]
    omega
  calc
    g = g.comp PAHomeo.id := (PAHomeo.comp_id g).symm
    _ = g.comp (h.inv.comp h) := by rw [PAHomeo.inv_comp]
    _ = (g.comp h.inv).comp h := (PAHomeo.comp_assoc g h.inv h).symm
    _ = PAHomeo.id.comp h := by rw [hgh]
    _ = h := PAHomeo.id_comp h

theorem JDiv_injective {g h : PAHomeo} (heq : JDiv g = JDiv h) : g = h := by
  apply J_injective
  intro x
  rw [← JDiv_toFn, ← JDiv_toFn, heq]

/-- Inductive membership in the derived (commutator) subgroup `[F, F]`. -/
inductive InDerivedSubgroup : PAHomeo → Prop where
  | id : InDerivedSubgroup PAHomeo.id
  | comm (a b : PAHomeo) : InDerivedSubgroup (PAHomeo.commutator a b)
  | comp {g h : PAHomeo} : InDerivedSubgroup g → InDerivedSubgroup h → InDerivedSubgroup (g.comp h)
  | inv {g : PAHomeo} : InDerivedSubgroup g → InDerivedSubgroup g.inv

theorem inDerivedSubgroup_chi_zero {g : PAHomeo} (hg : InDerivedSubgroup g) :
    g.chi = (0, Dyad.zero) := by
  induction hg with
  | id => exact PAHomeo.chi_id
  | comm a b => exact PAHomeo.chi_commutator a b
  | comp _ _ ihg ihh =>
    rw [PAHomeo.chi_comp, ihg, ihh]
    simp [Dyad.add_zero]
  | inv _ ihg =>
    rw [PAHomeo.chi_inv, ihg]
    have hz : -Dyad.zero = Dyad.zero := Dyad.ext (by decide) rfl
    simp [hz]

/-- **Faithfulness on `[F, F]`**: every element of `[F, F]` is killed by `χ`,
    yet `J` separates ALL distinct elements of `[F, F]` (and detects non-identity). -/
theorem faithfulness_on_derived_subgroup {g h : PAHomeo}
    (hg : InDerivedSubgroup g) (hh : InDerivedSubgroup h) :
    g.chi = (0, Dyad.zero) ∧ h.chi = (0, Dyad.zero) ∧
      ((∀ x, J g x = J h x) ↔ g = h) := by
  refine ⟨inDerivedSubgroup_chi_zero hg, inDerivedSubgroup_chi_zero hh, ?_⟩
  constructor
  · exact J_injective
  · intro heq; subst heq; intro _; rfl

/-- Breakpoint count norm `B(g) = |supp(J_g)|`. -/
def B (g : PAHomeo) : Nat :=
  g.knots.length

/-- Total log-slope variation norm `V(g) = ∑_{x ∈ supp(J_g)} |J_g(x)|`. -/
def V (g : PAHomeo) : Nat :=
  sumAbsJumps g.knots

theorem B_eq_supp_card (g : PAHomeo) : B g = (JDiv g).support.length := by
  unfold B JDiv FinDivisor.support
  simp

theorem V_eq_l1Norm (g : PAHomeo) : V g = (JDiv g).l1Norm := rfl

theorem V_eq_sum_abs_over_support (g : PAHomeo) :
    (JDiv g).support.foldr (fun x acc => (J g x).natAbs + acc) 0 = V g := by
  unfold JDiv FinDivisor.support V
  have haux : ∀ (lo : Dyad) (ks : List (Dyad × Int)), ChainLt lo ks →
      (ks.map Prod.fst).foldr (fun x acc => (lookupKnot ks x).natAbs + acc) 0 = sumAbsJumps ks := by
    intro lo ks hs
    induction ks generalizing lo with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      simp only [List.map_cons, List.foldr_cons, sumAbsJumps]
      have hhead : lookupKnot ((xk, jk) :: rest) xk = jk := by simp [lookupKnot]
      have htail : ∀ (zs : List Dyad), (∀ z ∈ zs, xk < z) →
          zs.foldr (fun x acc => (lookupKnot ((xk, jk) :: rest) x).natAbs + acc) 0 =
          zs.foldr (fun x acc => (lookupKnot rest x).natAbs + acc) 0 := by
        intro zs hzs
        induction zs with
        | nil => rfl
        | cons z zs' ihr =>
          have hne : z ≠ xk := (Dyad.ne_of_lt (hzs z (List.mem_cons_self ..))).symm
          have hlk : lookupKnot ((xk, jk) :: rest) z = lookupKnot rest z := by
            simp [lookupKnot, hne]
          simp only [List.foldr_cons]
          rw [hlk, ihr (fun w hw => hzs w (List.mem_cons_of_mem _ hw))]
      rw [hhead, htail (rest.map Prod.fst) (fun z hz => by
        rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
        exact ChainLt.mem_gt hs.2 hq), ih xk hs.2]
  have hfn : ∀ (zs : List Dyad),
      zs.foldr (fun x acc => (J g x).natAbs + acc) 0 =
      zs.foldr (fun x acc => (lookupKnot g.knots x).natAbs + acc) 0 := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs' ihr => simp only [List.foldr_cons, J_eq_lookup]
  rw [hfn]
  exact haux Dyad.zero g.knots g.sorted

@[simp] theorem B_id : B PAHomeo.id = 0 := rfl
@[simp] theorem V_id : V PAHomeo.id = 0 := rfl

theorem B_le_V (g : PAHomeo) : B g ≤ V g := by
  unfold B V
  have haux : ∀ ks : List (Dyad × Int), AllNonzeroJumps ks → ks.length ≤ sumAbsJumps ks := by
    intro ks hnz
    induction ks with
    | nil => simp [sumAbsJumps]
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      have hpos : 1 ≤ jk.natAbs := by have := hnz.1; omega
      have hih := ih hnz.2
      simp only [List.length_cons, sumAbsJumps]
      omega
  exact haux g.knots g.nonzero

theorem B_eq_zero_iff (g : PAHomeo) : B g = 0 ↔ g = PAHomeo.id := by
  constructor
  · intro h
    apply PAHomeo.ext
    cases hk : g.knots with
    | nil => rfl
    | cons _ _ => unfold B at h; rw [hk] at h; simp at h
  · intro h; subst h; rfl

theorem V_eq_zero_iff (g : PAHomeo) : V g = 0 ↔ g = PAHomeo.id := by
  constructor
  · intro h
    have hB : B g = 0 := by have := B_le_V g; omega
    exact (B_eq_zero_iff g).mp hB
  · intro h; subst h; rfl

theorem a0_natAbs_le_V (g : PAHomeo) : g.a0.natAbs ≤ V g := by
  unfold PAHomeo.a0 V
  have haux : ∀ ks : List (Dyad × Int), (sumJumps ks).natAbs ≤ sumAbsJumps ks := by
    intro ks
    induction ks with
    | nil => simp [sumJumps, sumAbsJumps]
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      simp only [sumJumps, sumAbsJumps]
      have htri := int_natAbs_add_le jk (sumJumps rest)
      omega
  have hneg : (-sumJumps g.knots).natAbs = (sumJumps g.knots).natAbs := by omega
  rw [hneg]
  exact haux g.knots

/-- Number of breakpoints `x ∈ supp(J_h)` whose image `h(x)` collides with a breakpoint of `g`. -/
def collisionCount (g h : PAHomeo) : Nat :=
  countCollisions h.knots (pullbackKnots h g.knots)

/-- Number of breakpoints `x ∈ supp(J_h)` whose jump exactly cancels `J_g(h(x))`. -/
def cancelCount (g h : PAHomeo) : Nat :=
  countCancels h.knots (pullbackKnots h g.knots)

/-- **Exact Breakpoint Deficit Conservation Identity** for ALL `g, h ∈ F_{ℝ₊}`:
    `B(g ∘ h) + collisionCount(g, h) + cancelCount(g, h) = B(g) + B(h)`. -/
theorem B_comp_exact (g h : PAHomeo) :
    B (g.comp h) + collisionCount g h + cancelCount g h = B g + B h := by
  change (mergeKnots h.knots (pullbackKnots h g.knots)).length +
      countCollisions h.knots (pullbackKnots h g.knots) +
      countCancels h.knots (pullbackKnots h g.knots) = g.knots.length + h.knots.length
  have hpb_sorted : StrictlyPosSorted (pullbackKnots h g.knots) := by
    change ChainLt Dyad.zero (pullbackKnots h g.knots)
    rw [← h.inv.eval_zero]
    exact pullbackKnots_chainLt h g.sorted
  have hpb_nz : AllNonzeroJumps (pullbackKnots h g.knots) :=
    pullbackKnots_nonzero h g.nonzero
  have hex := length_mergeKnots_exact h.sorted h.nonzero hpb_sorted hpb_nz
  have hlen : (pullbackKnots h g.knots).length = g.knots.length := List.length_map ..
  rw [hlen] at hex
  omega

/-- **Unconditional Subadditivity of Breakpoint Count**:
    `B(g ∘ h) ≤ B(g) + B(h)` for ALL `g, h ∈ F_{ℝ₊}`. -/
theorem B_comp_le (g h : PAHomeo) : B (g.comp h) ≤ B g + B h := by
  have hex := B_comp_exact g h
  omega

/-- **Unconditional Subadditivity of Total Log-Slope Variation**:
    `V(g ∘ h) ≤ V(g) + V(h)` for ALL `g, h ∈ F_{ℝ₊}`. -/
theorem V_comp_le (g h : PAHomeo) : V (g.comp h) ≤ V g + V h := by
  change sumAbsJumps (mergeKnots h.knots (pullbackKnots h g.knots)) ≤
    sumAbsJumps g.knots + sumAbsJumps h.knots
  have hle := sumAbsJumps_mergeKnots_le h.knots (pullbackKnots h g.knots)
  rw [sumAbsJumps_pullbackKnots] at hle
  omega

/-- **Exact Inversion Invariance of Breakpoint Count**: `B(g⁻¹) = B(g)`. -/
theorem B_inv (g : PAHomeo) : B g.inv = B g := by
  unfold B PAHomeo.inv invKnots
  exact List.length_map ..

/-- **Exact Inversion Invariance of Total Log-Slope Variation**: `V(g⁻¹) = V(g)`. -/
theorem V_inv (g : PAHomeo) : V g.inv = V g := by
  unfold V PAHomeo.inv invKnots
  have haux : ∀ ks : List (Dyad × Int),
      sumAbsJumps (ks.map (fun p => (g.eval p.1, -p.2))) = sumAbsJumps ks := by
    intro ks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      simp only [List.map_cons, sumAbsJumps, ih]
      have hna : (-jk).natAbs = jk.natAbs := by omega
      rw [hna]
  exact haux g.knots

theorem B_pow_le (g : PAHomeo) (k : Nat) : B (g.pow k) ≤ k * B g := by
  induction k with
  | zero => simp [PAHomeo.pow]
  | succ k ih =>
    rw [PAHomeo.pow_succ]
    have h := B_comp_le g (g.pow k)
    have hm : (k + 1) * B g = B g + k * B g := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem V_pow_le (g : PAHomeo) (k : Nat) : V (g.pow k) ≤ k * V g := by
  induction k with
  | zero => simp [PAHomeo.pow]
  | succ k ih =>
    rw [PAHomeo.pow_succ]
    have h := V_comp_le g (g.pow k)
    have hm : (k + 1) * V g = V g + k * V g := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem B_conjugate_le (g h : PAHomeo) :
    B (h.comp (g.comp h.inv)) ≤ B g + 2 * B h := by
  have h1 := B_comp_le h (g.comp h.inv)
  have h2 := B_comp_le g h.inv
  rw [B_inv] at h2
  omega

theorem V_conjugate_le (g h : PAHomeo) :
    V (h.comp (g.comp h.inv)) ≤ V g + 2 * V h := by
  have h1 := V_comp_le h (g.comp h.inv)
  have h2 := V_comp_le g h.inv
  rw [V_inv] at h2
  omega

theorem B_commutator_le (a b : PAHomeo) :
    B (PAHomeo.commutator a b) ≤ 2 * B a + 2 * B b := by
  unfold PAHomeo.commutator
  have h1 := B_comp_le (a.comp b) (a.inv.comp b.inv)
  have h2 := B_comp_le a b
  have h3 := B_comp_le a.inv b.inv
  rw [B_inv, B_inv] at h3
  omega

theorem V_commutator_le (a b : PAHomeo) :
    V (PAHomeo.commutator a b) ≤ 2 * V a + 2 * V b := by
  unfold PAHomeo.commutator
  have h1 := V_comp_le (a.comp b) (a.inv.comp b.inv)
  have h2 := V_comp_le a b
  have h3 := V_comp_le a.inv b.inv
  rw [V_inv, V_inv] at h3
  omega

/-! ============================================================================
    PART 6 — Topological Support, Overlap Pairing `⟨J_g, J_h⟩_ov`,
             Disjoint-Support Additivity & Concrete Commutator Witness `[x₀, x₁]`
    ============================================================================ -/

/-- Decidable local-identity predicate at `x ≥ 0`: `g` fixes `x` with unit right
    slope and (if `x > 0`) unit left slope. Equivalent to fixing an entire
    neighborhood of `x` in `[0, ∞)` (proved in `locallyFixed_iff_nbhd`). -/
def LocallyFixed (g : PAHomeo) (x : Dyad) : Prop :=
  g.eval x = x ∧ g.rSlope x = 0 ∧ (Dyad.zero < x → g.lSlope x = 0)

instance (g : PAHomeo) (x : Dyad) : Decidable (LocallyFixed g x) :=
  inferInstanceAs (Decidable (g.eval x = x ∧ g.rSlope x = 0 ∧ (Dyad.zero < x → g.lSlope x = 0)))

/-- Exact topological characterization: `LocallyFixed g x` holds if and only if
    `g` is the identity on a positive neighborhood `[0, ∞) ∩ [x - δ, x + δ]`. -/
theorem locallyFixed_iff_nbhd (g : PAHomeo) {x : Dyad} (hx : Dyad.zero ≤ x) :
    LocallyFixed g x ↔
      ∃ δ : Dyad, Dyad.zero < δ ∧ ∀ t, Dyad.zero ≤ t → x - δ ≤ t → t ≤ x + δ → g.eval t = t := by
  have hneg_le : ∀ u v : Dyad, u ≤ v → -v ≤ -u := by
    intro u v huv
    have h1 := Dyad.add_le_add_right (-u) (Dyad.add_le_add_left (-v) huv)
    rw [Dyad.add_assoc (-v) u (-u), Dyad.add_neg_self, Dyad.add_zero,
        Dyad.neg_add_self, Dyad.zero_add] at h1
    exact h1
  constructor
  · rintro ⟨hfx, hrx, hlx⟩
    obtain ⟨δr, hδr, hrg⟩ := g.eval_right_deriv x
    rcases Dyad.le_iff_lt_or_eq.mp hx with hxpos | hx0
    · obtain ⟨δl, hδl, hδlx, hlg⟩ := g.eval_left_deriv hxpos
      let δ := if δr ≤ δl then δr else δl
      have hδpos : Dyad.zero < δ := by
        by_cases c : δr ≤ δl <;> simp [δ, c, hδr, hδl]
      have hδ_le_r : δ ≤ δr := by
        by_cases c : δr ≤ δl
        · simp [δ, c, Dyad.le_refl]
        · simp [δ, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
      have hδ_le_l : δ ≤ δl := by
        by_cases c : δr ≤ δl
        · simp [δ, c]
        · simp [δ, c, Dyad.le_refl]
      refine ⟨δ, hδpos, ?_⟩
      intro t _ hlo hhi
      by_cases htx : t ≤ x
      · have hlo' : x - δl ≤ t :=
          Dyad.le_trans (Dyad.add_le_add_left x (hneg_le δ δl hδ_le_l)) hlo
        have h1 := hlg t hlo' htx
        rw [hfx, hlx hxpos, Dyad.mulPow2_zero_exp] at h1
        have h2 : g.eval t + (x - t) = t + (x - t) := by
          rw [← h1, Dyad.add_sub_cancel]
        have h3 := Dyad.add_left_cancel (a := g.eval t) (b := t) (c := x - t) (by
          rw [Dyad.add_comm (x - t) (g.eval t), Dyad.add_comm (x - t) t]; exact h2)
        exact h3
      · have hxt : x ≤ t := Dyad.le_of_lt (Dyad.not_le.mp htx)
        have hhi' : t ≤ x + δr := Dyad.le_trans hhi (Dyad.add_le_add_left x hδ_le_r)
        have h1 := hrg t hxt hhi'
        rw [hfx, hrx, Dyad.mulPow2_zero_exp, Dyad.add_sub_cancel] at h1
        exact h1
    · subst hx0
      refine ⟨δr, hδr, ?_⟩
      intro t ht0 _ hhi
      have h1 := hrg t ht0 hhi
      rw [hfx, hrx, Dyad.mulPow2_zero_exp, Dyad.add_sub_cancel] at h1
      exact h1
  · rintro ⟨δ, hδ, hnbhd⟩
    have hδ0 : Dyad.zero ≤ δ := Dyad.le_of_lt hδ
    have hnegδ : -δ ≤ Dyad.zero := by
      have h1 := Dyad.add_le_add_right (-δ) hδ0
      rw [Dyad.zero_add, Dyad.add_neg_self] at h1; exact h1
    have hfx : g.eval x = x := by
      apply hnbhd x hx
      · have h1 := Dyad.add_le_add_left x hnegδ
        rw [Dyad.add_zero] at h1; exact h1
      · have h1 := Dyad.add_le_add_left x hδ0
        rw [Dyad.add_zero] at h1; exact h1
    have hrx : g.rSlope x = 0 := by
      obtain ⟨δr, hδr, hrg⟩ := g.eval_right_deriv x
      let d := if δ ≤ δr then δ else δr
      have hdpos : Dyad.zero < d := by
        by_cases c : δ ≤ δr <;> simp [d, c, hδ, hδr]
      have hd_le_δ : d ≤ δ := by
        by_cases c : δ ≤ δr
        · simp [d, c, Dyad.le_refl]
        · simp [d, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
      have hd_le_r : d ≤ δr := by
        by_cases c : δ ≤ δr
        · simp [d, c]
        · simp [d, c, Dyad.le_refl]
      let t := x + d
      have hxt : x ≤ t := by
        have h1 := Dyad.add_le_add_left x (Dyad.le_of_lt hdpos)
        rw [Dyad.add_zero] at h1; exact h1
      have hgt : g.eval t = t := by
        apply hnbhd t (Dyad.le_trans hx hxt)
        · exact Dyad.le_trans (by
            have h1 := Dyad.add_le_add_left x hnegδ
            rw [Dyad.add_zero] at h1; exact h1) hxt
        · exact Dyad.add_le_add_left x hd_le_δ
      have h1 := hrg t hxt (Dyad.add_le_add_left x hd_le_r)
      rw [hgt, hfx] at h1
      have htx : t - x = d := by
        simp only [t]
        rw [Dyad.sub_eq_add_neg, Dyad.add_comm x d, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero]
      rw [htx] at h1
      have h2 : Dyad.mulPow2 0 d = Dyad.mulPow2 (g.rSlope x) d := by
        rw [Dyad.mulPow2_zero_exp]
        exact Dyad.add_left_cancel h1
      exact (Dyad.mulPow2_exp_inj hdpos h2).symm
    have hlx : Dyad.zero < x → g.lSlope x = 0 := by
      intro hxpos
      obtain ⟨δl, hδl, hδlx, hlg⟩ := g.eval_left_deriv hxpos
      let d := if δ ≤ δl then δ else δl
      have hdpos : Dyad.zero < d := by
        by_cases c : δ ≤ δl <;> simp [d, c, hδ, hδl]
      have hd_le_δ : d ≤ δ := by
        by_cases c : δ ≤ δl
        · simp [d, c, Dyad.le_refl]
        · simp [d, c]; exact Dyad.le_of_lt (Dyad.not_le.mp c)
      have hd_le_l : d ≤ δl := by
        by_cases c : δ ≤ δl
        · simp [d, c]
        · simp [d, c, Dyad.le_refl]
      have hdx : d ≤ x := Dyad.le_trans hd_le_l hδlx
      let t := x - d
      have ht0 : Dyad.zero ≤ t := (Dyad.sub_nonneg_iff d x).mpr hdx
      have htx : t ≤ x := by
        have h1 := Dyad.add_le_add_left x (show -d ≤ Dyad.zero by
          have h2 := Dyad.add_le_add_right (-d) (Dyad.le_of_lt hdpos)
          rw [Dyad.zero_add, Dyad.add_neg_self] at h2; exact h2)
        rw [Dyad.add_zero] at h1; exact h1
      have hgt : g.eval t = t := by
        apply hnbhd t ht0 (Dyad.add_le_add_left x (hneg_le d δ hd_le_δ))
        exact Dyad.le_trans htx (by
          have h1 := Dyad.add_le_add_left x hδ0
          rw [Dyad.add_zero] at h1; exact h1)
      have h1 := hlg t (Dyad.add_le_add_left x (hneg_le d δl hd_le_l)) htx
      rw [hfx, hgt] at h1
      have hxt : x - t = d := by
        simp only [t]
        rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
      rw [hxt] at h1
      have htd : t + d = x := by
        simp only [t]
        rw [Dyad.add_comm, Dyad.add_sub_cancel]
      have h2 : Dyad.mulPow2 0 d = Dyad.mulPow2 (g.lSlope x) d := by
        rw [Dyad.mulPow2_zero_exp]
        exact Dyad.add_left_cancel (htd.trans h1)
      exact (Dyad.mulPow2_exp_inj hdpos h2).symm
    exact ⟨hfx, hrx, hlx⟩

/-- Topological closed support `supp(g) = closure { x ≥ 0 : g(x) ≠ x }` in `ℤ[1/2]₊`. -/
def inSupport (g : PAHomeo) (x : Dyad) : Prop :=
  Dyad.zero ≤ x ∧ ¬ LocallyFixed g x

/-- Disjoint-support predicate: `supp(g) ∩ supp(h) = ∅`. -/
def DisjointSupport (g h : PAHomeo) : Prop :=
  ∀ x, ¬ (inSupport g x ∧ inSupport h x)

theorem moved_mem_support (g : PAHomeo) {x : Dyad} (hx : Dyad.zero ≤ x)
    (hm : g.eval x ≠ x) : inSupport g x :=
  ⟨hx, fun hloc => hm hloc.1⟩

theorem knot_mem_support (g : PAHomeo) {x : Dyad} (hJ : J g x ≠ 0) :
    inSupport g x := by
  have hxpos : Dyad.zero < x := by
    by_cases hc : Dyad.zero < x
    · exact hc
    · have hle : x ≤ Dyad.zero := Dyad.not_lt.mp hc
      exact False.elim (hJ (J_of_nonpos g hle))
  refine ⟨Dyad.le_of_lt hxpos, ?_⟩
  intro hloc
  have h0 : J g x = 0 := by
    unfold J
    rw [hloc.2.1, hloc.2.2 hxpos]
    omega
  exact hJ h0

/-- **Single-Mover Probe Theorem**: if `supp(g) ∩ supp(h) = ∅`, then for ANY
    probe `p ≥ 0`, at most ONE of `g, h` moves `p`! -/
theorem disjointSupport_at_most_one_moves {g h : PAHomeo} (hd : DisjointSupport g h)
    (p : Dyad) (hp : Dyad.zero ≤ p) :
    g.eval p = p ∨ h.eval p = p := by
  by_cases hg : g.eval p = p
  · exact Or.inl hg
  · by_cases hh : h.eval p = p
    · exact Or.inr hh
    · exact False.elim (hd p ⟨moved_mem_support g hp hg, moved_mem_support h hp hh⟩)

/-- **Disjoint-Support Commutativity**: if `supp(g) ∩ supp(h) = ∅`, then `g ∘ h = h ∘ g`. -/
theorem disjointSupport_comm {g h : PAHomeo} (hd : DisjointSupport g h) :
    g.comp h = h.comp g := by
  apply PAHomeo.ext_eval
  intro x hx
  rw [PAHomeo.comp_eval, PAHomeo.comp_eval]
  by_cases hh : h.eval x = x
  · by_cases hg : g.eval x = x
    · rw [hh, hg, hh]
    · have hgx0 : Dyad.zero ≤ g.eval x := g.eval_nonneg hx
      have hgg : g.eval (g.eval x) ≠ g.eval x := fun heq => hg (g.eval_injective heq)
      have hhg : h.eval (g.eval x) = g.eval x := by
        rcases disjointSupport_at_most_one_moves hd (g.eval x) hgx0 with h1 | h2
        · exact False.elim (hgg h1)
        · exact h2
      rw [hh, hhg]
  · have hg : g.eval x = x := by
      rcases disjointSupport_at_most_one_moves hd x hx with h1 | h2
      · exact h1
      · exact False.elim (hh h2)
    have hhx0 : Dyad.zero ≤ h.eval x := h.eval_nonneg hx
    have hhh : h.eval (h.eval x) ≠ h.eval x := fun heq => hh (h.eval_injective heq)
    have hgh : g.eval (h.eval x) = h.eval x := by
      rcases disjointSupport_at_most_one_moves hd (h.eval x) hhx0 with h1 | h2
      · exact h1
      · exact False.elim (hhh h2)
    rw [hg, hgh]

/-- Computable transport-mismatch count between `J_g` and `J_h`:
    counts breakpoints of `g` moved by `h` PLUS breakpoints of `h` whose image
    under `h` falls inside `supp(g)` (i.e., crosses a non-identity piece of `g`). -/
def transportOverlap (g h : PAHomeo) : Nat :=
  (g.knots.filter (fun p => decide (h.eval p.1 ≠ p.1))).length +
  (h.knots.filter (fun p => decide (¬ LocallyFixed g (h.eval p.1)))).length

/-- **Computable Overlap Pairing** `⟨J_g, J_h⟩_ov ∈ ℕ`:
    sum of breakpoint collisions and breakpoint-support transport crossings. -/
def overlapPairing (g h : PAHomeo) : Nat :=
  collisionCount g h + transportOverlap g h

theorem filter_length_eq_zero_iff {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length = 0 ↔ ∀ a ∈ l, P a = false := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hPx : P x
    · simp only [List.filter_cons, hPx, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h a ha
        rcases List.mem_cons.mp ha with rfl | htl
        · exact hPx
        · exact h a htl
      · intro h a ha
        exact h a (List.mem_cons_of_mem _ ha)
    · simp only [List.filter_cons, hPx, ↓reduceIte, List.length_cons]
      constructor
      · intro h; omega
      · intro h
        have hc := h x (List.mem_cons_self ..)
        rw [hPx] at hc
        cases hc

theorem countCancels_le_countCollisions {xs ys : List (Dyad × Int)}
    (hxnz : AllNonzeroJumps xs) :
    countCancels xs ys ≤ countCollisions xs ys := by
  induction xs with
  | nil => simp [countCancels, countCollisions]
  | cons p rest ih =>
    rcases p with ⟨xk, jk⟩
    have hih := ih hxnz.2
    simp only [countCancels, countCollisions]
    by_cases hc : lookupKnot ys xk = -jk
    · have hne : lookupKnot ys xk ≠ 0 := by have := hxnz.1; omega
      rw [if_pos hc, if_pos hne]; omega
    · rw [if_neg hc]; by_cases hne : lookupKnot ys xk ≠ 0 <;> simp [hne] <;> omega

theorem overlap_zero_pullback_eq {g h : PAHomeo} (hov : overlapPairing g h = 0) :
    pullbackKnots h g.knots = g.knots := by
  have hf1 : (g.knots.filter (fun p => decide (h.eval p.1 ≠ p.1))).length = 0 := by
    unfold overlapPairing transportOverlap at hov; omega
  have hfix : ∀ p ∈ g.knots, h.eval p.1 = p.1 := by
    intro p hp
    have hd := (filter_length_eq_zero_iff g.knots _).mp hf1 p hp
    by_cases heq : h.eval p.1 = p.1
    · exact heq
    · simp [heq] at hd
  have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, h.eval p.1 = p.1) →
      pullbackKnots h ks = ks := by
    intro ks hks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨yk, kk⟩
      have hy : h.eval yk = yk := hks (yk, kk) (List.mem_cons_self ..)
      have hinv : h.inv.eval yk = yk := by
        apply h.eval_injective
        rw [h.eval_inv_cancel, hy]
      change (h.inv.eval yk, kk) :: pullbackKnots h rest = (yk, kk) :: rest
      rw [hinv, ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))]
  exact haux g.knots hfix

/-- **Zero-Overlap Exact Cocycle Additivity**:
    `⟨J_g, J_h⟩_ov = 0 → J_{g ∘ h} = J_g + J_h` (and `JDiv(g ∘ h) = JDiv(g) + JDiv(h)`). -/
theorem overlap_zero_JDiv_add {g h : PAHomeo} (hov : overlapPairing g h = 0) :
    JDiv (g.comp h) = JDiv g + JDiv h := by
  have hpb := overlap_zero_pullback_eq hov
  apply FinDivisor.ext
  change mergeKnots h.knots (pullbackKnots h g.knots) = mergeKnots g.knots h.knots
  rw [hpb]
  apply knots_ext_lookup
    (mergeKnots_chainLt h.sorted g.sorted)
    (mergeKnots_nonzero h.nonzero g.nonzero)
    (mergeKnots_chainLt g.sorted h.sorted)
    (mergeKnots_nonzero g.nonzero h.nonzero)
  intro q
  rw [lookupKnot_mergeKnots h.sorted g.sorted q,
      lookupKnot_mergeKnots g.sorted h.sorted q, Int.add_comm]

theorem overlap_zero_J_add {g h : PAHomeo} (hov : overlapPairing g h = 0) (x : Dyad) :
    J (g.comp h) x = J g x + J h x := by
  have h := overlap_zero_JDiv_add hov
  rw [← JDiv_toFn, h, FinDivisor.toFn_add, JDiv_toFn, JDiv_toFn]

/-- **Zero-Overlap Exact Breakpoint Additivity**:
    `⟨J_g, J_h⟩_ov = 0 → B(g ∘ h) = B(g) + B(h)`. -/
theorem overlap_zero_B_add {g h : PAHomeo} (hov : overlapPairing g h = 0) :
    B (g.comp h) = B g + B h := by
  have hcol : collisionCount g h = 0 := by unfold overlapPairing at hov; omega
  have hcan : cancelCount g h = 0 := by
    have hle := countCancels_le_countCollisions (ys := pullbackKnots h g.knots) h.nonzero
    unfold collisionCount at hcol
    unfold cancelCount
    omega
  have hex := B_comp_exact g h
  omega

/-- **Zero-Overlap Exact Variation Additivity**:
    `⟨J_g, J_h⟩_ov = 0 → V(g ∘ h) = V(g) + V(h)`. -/
theorem overlap_zero_V_add {g h : PAHomeo} (hov : overlapPairing g h = 0) :
    V (g.comp h) = V g + V h := by
  have hcol : collisionCount g h = 0 := by unfold overlapPairing at hov; omega
  have hpb_sorted : StrictlyPosSorted (pullbackKnots h g.knots) := by
    change ChainLt Dyad.zero (pullbackKnots h g.knots)
    rw [← h.inv.eval_zero]
    exact pullbackKnots_chainLt h g.sorted
  change sumAbsJumps (mergeKnots h.knots (pullbackKnots h g.knots)) =
    sumAbsJumps g.knots + sumAbsJumps h.knots
  rw [sumAbsJumps_mergeKnots_disjoint h.sorted hpb_sorted hcol, sumAbsJumps_pullbackKnots]
  omega

/-- **Disjoint Support Forces Zero Overlap**: `supp(g) ∩ supp(h) = ∅ → ⟨J_g, J_h⟩_ov = 0`. -/
theorem disjointSupport_overlap_zero {g h : PAHomeo} (hd : DisjointSupport g h) :
    overlapPairing g h = 0 := by
  have hg_fix : ∀ p ∈ g.knots, h.eval p.1 = p.1 := by
    intro p hp
    have hJ : J g p.1 ≠ 0 := by
      rw [J_eq_lookup, lookupKnot_mem g.sorted hp]
      exact g.nonzero.mem_ne_zero hp
    have hsup : inSupport g p.1 := knot_mem_support g hJ
    have hnsup : ¬ inSupport h p.1 := fun hh => hd p.1 ⟨hsup, hh⟩
    by_cases heq : h.eval p.1 = p.1
    · exact heq
    · exact False.elim (hnsup (moved_mem_support h hsup.1 heq))
  have hh_loc : ∀ p ∈ h.knots, LocallyFixed g (h.eval p.1) := by
    intro p hp
    have hJ : J h p.1 ≠ 0 := by
      rw [J_eq_lookup, lookupKnot_mem h.sorted hp]
      exact h.nonzero.mem_ne_zero hp
    have hsup : inSupport h p.1 := knot_mem_support h hJ
    have hhx0 : Dyad.zero ≤ h.eval p.1 := h.eval_nonneg hsup.1
    have hsup_img : inSupport h (h.eval p.1) := by
      by_cases hfix : h.eval p.1 = p.1
      · rw [hfix]; exact hsup
      · have hmv : h.eval (h.eval p.1) ≠ h.eval p.1 := fun heq => hfix (h.eval_injective heq)
        exact moved_mem_support h hhx0 hmv
    have hnsup : ¬ inSupport g (h.eval p.1) := fun hg => hd (h.eval p.1) ⟨hg, hsup_img⟩
    by_cases hloc : LocallyFixed g (h.eval p.1)
    · exact hloc
    · exact False.elim (hnsup ⟨hhx0, hloc⟩)
  have hcol : collisionCount g h = 0 := by
    unfold collisionCount
    have haux : ∀ ks : List (Dyad × Int), (∀ p ∈ ks, LocallyFixed g (h.eval p.1)) →
        countCollisions ks (pullbackKnots h g.knots) = 0 := by
      intro ks hks
      induction ks with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨xk, jk⟩
        have hloc := hks (xk, jk) (List.mem_cons_self ..)
        have hlk0 : lookupKnot (pullbackKnots h g.knots) xk = 0 := by
          rw [lookupKnot_pullbackKnots, ← J_eq_lookup]
          by_cases hpos : Dyad.zero < h.eval xk
          · unfold J; rw [hloc.2.1, hloc.2.2 hpos]; omega
          · exact J_of_nonpos g (Dyad.not_lt.mp hpos)
        simp only [countCollisions, hlk0, ne_eq, not_true_eq_false, ite_false, Nat.zero_add]
        exact ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))
    exact haux h.knots hh_loc
  have hf1 : (g.knots.filter (fun p => decide (h.eval p.1 ≠ p.1))).length = 0 := by
    rw [filter_length_eq_zero_iff]
    intro p hp
    simp [hg_fix p hp]
  have hf2 : (h.knots.filter (fun p => decide (¬ LocallyFixed g (h.eval p.1)))).length = 0 := by
    rw [filter_length_eq_zero_iff]
    intro p hp
    simp [hh_loc p hp]
  unfold overlapPairing transportOverlap
  omega

/-- **Disjoint-Support Exact Cocycle Additivity**: `J (g ∘ h) = J g + J h`. -/
theorem disjointSupport_J_add {g h : PAHomeo} (hd : DisjointSupport g h) (x : Dyad) :
    J (g.comp h) x = J g x + J h x :=
  overlap_zero_J_add (disjointSupport_overlap_zero hd) x

theorem disjointSupport_JDiv_add {g h : PAHomeo} (hd : DisjointSupport g h) :
    JDiv (g.comp h) = JDiv g + JDiv h :=
  overlap_zero_JDiv_add (disjointSupport_overlap_zero hd)

/-- **Disjoint-Support Exact Breakpoint Additivity**: `B(g ∘ h) = B(g) + B(h)`. -/
theorem disjointSupport_B_add {g h : PAHomeo} (hd : DisjointSupport g h) :
    B (g.comp h) = B g + B h :=
  overlap_zero_B_add (disjointSupport_overlap_zero hd)

/-- **Disjoint-Support Exact Variation Additivity**: `V(g ∘ h) = V(g) + V(h)`. -/
theorem disjointSupport_V_add {g h : PAHomeo} (hd : DisjointSupport g h) :
    V (g.comp h) = V g + V h :=
  overlap_zero_V_add (disjointSupport_overlap_zero hd)

/-- **Unified Disjoint-Support Commutativity & Exact Additivity Theorem**:
    when `supp(g) ∩ supp(h) = ∅`:
    (1) `g ∘ h = h ∘ g`,
    (2) `J_{g ∘ h} = J_g + J_h`,
    (3) `B(g ∘ h) = B(g) + B(h)`,
    (4) `V(g ∘ h) = V(g) + V(h)`,
    (5) for ANY probe `p ≥ 0`, at most ONE of `g, h` moves `p`! -/
theorem disjointSupport_master {g h : PAHomeo} (hd : DisjointSupport g h) :
    g.comp h = h.comp g ∧
    (∀ x, J (g.comp h) x = J g x + J h x) ∧
    B (g.comp h) = B g + B h ∧
    V (g.comp h) = V g + V h ∧
    (∀ p, Dyad.zero ≤ p → g.eval p = p ∨ h.eval p = p) :=
  ⟨disjointSupport_comm hd,
   disjointSupport_J_add hd,
   disjointSupport_B_add hd,
   disjointSupport_V_add hd,
   disjointSupport_at_most_one_moves hd⟩

/-- Concrete interval-separation criterion certifying `DisjointSupport g h`:
    if `g` has all knots `≤ M₁` with `tailShift = 0`, and `h` has all knots `≥ M₂`
    with `a₀ = 0`, and `M₁ < M₂`, then `supp(g) ∩ supp(h) = ∅`. -/
theorem separated_implies_disjointSupport (g h : PAHomeo) (M₁ M₂ : Dyad)
    (hsep : M₁ < M₂)
    (hg_le : ∀ p ∈ g.knots, p.1 ≤ M₁) (hg_tail : g.tailShift = Dyad.zero)
    (hh_ge : ∀ p ∈ h.knots, M₂ ≤ p.1) (hh_a0 : h.a0 = 0) :
    DisjointSupport g h := by
  have sumJumpsGt_zero_of_all_le : ∀ (ks : List (Dyad × Int)) (x : Dyad),
      (∀ p ∈ ks, p.1 ≤ x) → sumJumpsGt ks x = 0 := by
    intro ks x hks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      have hle : xk ≤ x := hks (xk, jk) (List.mem_cons_self ..)
      have hng : ¬ (x < xk) := Dyad.not_lt.mpr hle
      simp only [sumJumpsGt, hng, ite_false, Int.zero_add]
      exact ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))
  have sumJumpsGe_zero_of_all_lt : ∀ (ks : List (Dyad × Int)) (x : Dyad),
      (∀ p ∈ ks, p.1 < x) → sumJumpsGe ks x = 0 := by
    intro ks x hks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      have hlt : xk < x := hks (xk, jk) (List.mem_cons_self ..)
      have hnl : ¬ (x ≤ xk) := Dyad.not_le.mpr hlt
      simp only [sumJumpsGe, hnl, ite_false, Int.zero_add]
      exact ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))
  have sumJumpsGt_all_of_all_gt : ∀ (ks : List (Dyad × Int)) (x : Dyad),
      (∀ p ∈ ks, x < p.1) → sumJumpsGt ks x = sumJumps ks := by
    intro ks x hks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      have hlt : x < xk := hks (xk, jk) (List.mem_cons_self ..)
      simp only [sumJumpsGt, sumJumps, hlt, ite_true]
      rw [ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))]
  have sumJumpsGe_all_of_all_ge : ∀ (ks : List (Dyad × Int)) (x : Dyad),
      (∀ p ∈ ks, x ≤ p.1) → sumJumpsGe ks x = sumJumps ks := by
    intro ks x hks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      have hle : x ≤ xk := hks (xk, jk) (List.mem_cons_self ..)
      simp only [sumJumpsGe, sumJumps, hle, ite_true]
      rw [ih (fun q hq => hks q (List.mem_cons_of_mem _ hq))]
  intro x ⟨hg_sup, hh_sup⟩
  by_cases hxm2 : x < M₂
  · -- `h` is locally fixed at `x < M₂`.
    have hno_h : ∀ p ∈ h.knots, p.1 ≤ Dyad.zero ∨ x ≤ p.1 := fun p hp =>
      Or.inr (Dyad.le_of_lt (Dyad.lt_of_lt_of_le hxm2 (hh_ge p hp)))
    have hfx : h.eval x = x := by
      have h1 := h.eval_interval_affine hh_sup.1 hno_h
      rw [h.eval_zero, Dyad.zero_add, Dyad.sub_zero, h.rSlope_zero, hh_a0,
          Dyad.mulPow2_zero_exp] at h1
      exact h1
    have hsum0 : sumJumps h.knots = 0 := by unfold PAHomeo.a0 at hh_a0; omega
    have hrx : h.rSlope x = 0 := by
      unfold PAHomeo.rSlope
      rw [sumJumpsGt_all_of_all_gt h.knots x
            (fun p hp => Dyad.lt_of_lt_of_le hxm2 (hh_ge p hp)), hsum0]
      rfl
    have hlx : Dyad.zero < x → h.lSlope x = 0 := by
      intro _
      unfold PAHomeo.lSlope
      rw [sumJumpsGe_all_of_all_ge h.knots x
            (fun p hp => Dyad.le_of_lt (Dyad.lt_of_lt_of_le hxm2 (hh_ge p hp))), hsum0]
      rfl
    exact hh_sup.2 ⟨hfx, hrx, hlx⟩
  · -- `M₂ ≤ x`, so `M₁ < x`, hence `g` is locally fixed at `x`.
    have hm2x : M₂ ≤ x := Dyad.not_lt.mp hxm2
    have hm1x : M₁ < x := Dyad.lt_of_lt_of_le hsep hm2x
    have hg_max_le_x : g.maxKnot ≤ x := by
      unfold PAHomeo.maxKnot
      have haux : ∀ (curX curY : Dyad) (curS : Int) (ks : List (Dyad × Int)),
          curX ≤ x → (∀ p ∈ ks, p.1 ≤ x) → (tailAnchorFrom curX curY curS ks).1 ≤ x := by
        intro curX curY curS ks hcur hks
        induction ks generalizing curX curY curS with
        | nil => exact hcur
        | cons p rest ih =>
          rcases p with ⟨xk, jk⟩
          exact ih xk _ _ (hks (xk, jk) (List.mem_cons_self ..))
            (fun q hq => hks q (List.mem_cons_of_mem _ hq))
      exact haux Dyad.zero Dyad.zero g.a0 g.knots hg_sup.1
        (fun p hp => Dyad.le_of_lt (Dyad.lt_of_le_of_lt (hg_le p hp) hm1x))
    have hfx : g.eval x = x := by
      rw [g.eval_tail hg_max_le_x, hg_tail, Dyad.add_zero]
    have hrx : g.rSlope x = 0 := by
      unfold PAHomeo.rSlope
      rw [sumJumpsGt_zero_of_all_le g.knots x
            (fun p hp => Dyad.le_of_lt (Dyad.lt_of_le_of_lt (hg_le p hp) hm1x))]
      rfl
    have hlx : Dyad.zero < x → g.lSlope x = 0 := by
      intro _
      unfold PAHomeo.lSlope
      rw [sumJumpsGe_zero_of_all_lt g.knots x
            (fun p hp => Dyad.lt_of_le_of_lt (hg_le p hp) hm1x)]
      rfl
    exact hg_sup.2 ⟨hfx, hrx, hlx⟩

/-! ### Concrete Commutator Witness `c = [x₀, x₁] ∈ [F, F]` & Disjoint Pair -/

/-- Explicit commutator `c = [x₀, x₁] = x₀ ∘ x₁ ∘ x₀⁻¹ ∘ x₁⁻¹ ∈ [F, F]`. -/
def comm01 : PAHomeo :=
  PAHomeo.commutator (genX 0) (genX 1)

/-- Shifted disjoint commutator `c' = [x₅, x₆] ∈ [F, F]` supported on `[6, 9]`. -/
def comm56 : PAHomeo :=
  PAHomeo.commutator (genX 5) (genX 6)

theorem comm01_in_derived : InDerivedSubgroup comm01 :=
  InDerivedSubgroup.comm (genX 0) (genX 1)

theorem comm56_in_derived : InDerivedSubgroup comm56 :=
  InDerivedSubgroup.comm (genX 5) (genX 6)

/-- Algebraic reduction `[x₀, x₁] = x₂ ∘ x₁⁻¹` via Thompson's defining relation. -/
theorem comm01_eq_x2_x1inv : comm01 = (genX 2).comp (genXInv 1) := by
  unfold comm01 PAHomeo.commutator genXInv
  rw [PAHomeo.comp_assoc (genX 0) (genX 1),
      ← PAHomeo.comp_assoc (genX 1) (genX 0).inv,
      ← PAHomeo.comp_assoc (genX 0) ((genX 1).comp (genX 0).inv)]
  have hrel := thompson_relation 0 1 (by omega)
  unfold genXInv at hrel
  rw [hrel]

theorem comm01_chi_zero : comm01.chi = (0, Dyad.zero) :=
  PAHomeo.chi_commutator (genX 0) (genX 1)

theorem comm01_isIntegerTail : comm01.IsIntegerTail := rfl

theorem comm01_chiInt_zero : comm01.chiInt = (0, 0) := by decide

/-- Kernel-certified exact canonical breakpoints of `[x₀, x₁]`: `[(1, -1), (3, +2), (4, -1)]`. -/
theorem comm01_knots :
    comm01.knots = [(Dyad.ofNat 1, -1), (Dyad.ofNat 3, 2), (Dyad.ofNat 4, -1)] := by
  decide

theorem comm01_J_1 : J comm01 (Dyad.ofNat 1) = -1 := by
  rw [J_eq_lookup]; decide

theorem comm01_J_3 : J comm01 (Dyad.ofNat 3) = 2 := by
  rw [J_eq_lookup]; decide

theorem comm01_J_4 : J comm01 (Dyad.ofNat 4) = -1 := by
  rw [J_eq_lookup]; decide

theorem comm01_J_nonzero : ∃ x, J comm01 x ≠ 0 :=
  ⟨Dyad.ofNat 3, by rw [comm01_J_3]; decide⟩

theorem comm01_ne_id : comm01 ≠ PAHomeo.id := by decide

/-- Kernel-certified exact breakpoint count `B([x₀, x₁]) = 3`. -/
theorem comm01_B : B comm01 = 3 := by decide

/-- Kernel-certified exact total log-slope variation `V([x₀, x₁]) = 4`. -/
theorem comm01_V : V comm01 = 4 := by decide

theorem comm56_knots :
    comm56.knots = [(Dyad.ofNat 6, -1), (Dyad.ofNat 8, 2), (Dyad.ofNat 9, -1)] := by
  decide

theorem comm56_chi_zero : comm56.chi = (0, Dyad.zero) :=
  PAHomeo.chi_commutator (genX 5) (genX 6)

theorem comm56_B : B comm56 = 3 := by decide
theorem comm56_V : V comm56 = 4 := by decide

theorem comm01_comm56_disjoint : DisjointSupport comm01 comm56 := by
  apply separated_implies_disjointSupport comm01 comm56 (Dyad.ofNat 4) (Dyad.ofNat 6)
  · decide
  · intro p hp
    rw [comm01_knots] at hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · decide
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · decide
      · rcases List.mem_cons.mp hp2 with rfl | hp3
        · decide
        · cases hp3
  · exact congrArg Prod.snd comm01_chi_zero
  · intro p hp
    rw [comm56_knots] at hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · decide
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · decide
      · rcases List.mem_cons.mp hp2 with rfl | hp3
        · decide
        · cases hp3
  · exact congrArg Prod.fst comm56_chi_zero

theorem comm01_comm56_comm : comm01.comp comm56 = comm56.comp comm01 :=
  disjointSupport_comm comm01_comm56_disjoint

theorem comm01_comm56_overlap_zero : overlapPairing comm01 comm56 = 0 :=
  disjointSupport_overlap_zero comm01_comm56_disjoint

theorem comm01_comm56_B : B (comm01.comp comm56) = 6 := by
  rw [disjointSupport_B_add comm01_comm56_disjoint, comm01_B, comm56_B]

theorem comm01_comm56_V : V (comm01.comp comm56) = 8 := by
  rw [disjointSupport_V_add comm01_comm56_disjoint, comm01_V, comm56_V]

/-! ### Unified Master Theorem -/

/-- **Track 35B Master Theorem (`BreakpointCocycleAlgebra`)**:
    unifies all 6 pillars of the Log-Slope Breakpoint 1-Cocycle Algebra
    `J_g ∈ Z¹(F, Div(ℤ[1/2]₊))` in one machine-checked theorem:
    1. Exact 1-cocycle & inverse cocycle laws for all `g, h ∈ F_{ℝ₊}`;
    2. Endpoint-abelianization conservation law `mass(J_g) = -a₀(g)` and
       non-triviality `[J] ≠ 0 ∈ H¹(F, Div)`;
    3. Full faithfulness / injectivity of `J` (hence 100% faithful on `[F, F]`);
    4. Exact breakpoint collision/cancellation conservation & unconditional
       subadditivity + inversion invariance for `B` and `V`;
    5. Disjoint-support commutativity, zero-overlap additivity, & single-mover probe law;
    6. Concrete commutator witness `c = [x₀, x₁] ∈ [F, F]` with `χ(c) = (0, 0)`,
       `J_c ≠ 0`, `B(c) = 3`, `V(c) = 4`, and disjoint pair `[x₀, x₁], [x₅, x₆]`. -/
theorem breakpoint_1cocycle_algebra_master :
    (∀ g h : PAHomeo, ∀ x : Dyad, J (g.comp h) x = J h x + J g (h.eval x)) ∧
    (∀ g : PAHomeo, ∀ x : Dyad, J g.inv x = - J g (g.inv.eval x)) ∧
    (∀ g : PAHomeo, (JDiv g).mass = - g.a0) ∧
    (¬ ∃ D : FinDivisor, ∀ g : PAHomeo, JDiv g = D.pullback g + (-D)) ∧
    (∀ g h : PAHomeo, (∀ x, J g x = J h x) → g = h) ∧
    (∀ g h : PAHomeo, B (g.comp h) ≤ B g + B h ∧ V (g.comp h) ≤ V g + V h ∧
      B g.inv = B g ∧ V g.inv = V g) ∧
    (∀ g h : PAHomeo, DisjointSupport g h →
      g.comp h = h.comp g ∧ (∀ x, J (g.comp h) x = J g x + J h x) ∧
      B (g.comp h) = B g + B h ∧ V (g.comp h) = V g + V h ∧
      (∀ p, Dyad.zero ≤ p → g.eval p = p ∨ h.eval p = p)) ∧
    (InDerivedSubgroup comm01 ∧ comm01.chi = (0, Dyad.zero) ∧
      (∃ x, J comm01 x ≠ 0) ∧ B comm01 = 3 ∧ V comm01 = 4 ∧
      DisjointSupport comm01 comm56 ∧ comm01.comp comm56 = comm56.comp comm01 ∧
      B (comm01.comp comm56) = 6 ∧ V (comm01.comp comm56) = 8) :=
  ⟨J_comp,
   J_inv,
   J_mass_conservation,
   J_not_coboundary,
   fun _ _ h => J_injective h,
   fun g h => ⟨B_comp_le g h, V_comp_le g h, B_inv g, V_inv g⟩,
   fun _ _ hd => disjointSupport_master hd,
   ⟨comm01_in_derived, comm01_chi_zero, comm01_J_nonzero, comm01_B, comm01_V,
    comm01_comm56_disjoint, comm01_comm56_comm, comm01_comm56_B, comm01_comm56_V⟩⟩

end S8S10.BreakpointCocycleAlgebra

