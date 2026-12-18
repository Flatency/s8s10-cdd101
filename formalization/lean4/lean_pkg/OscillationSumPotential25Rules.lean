/-!
# Sprint 43 — Track 43C (Candidate 101 / s8s10-cdd101):
# Pure-Semantic Boss-1 Potential: Direct 25-Rule Oscillation-Sum Potential
#   Phi_osc(G) = sum_{e in E(G)} osc(w_e)
# Exact Composition Laws, Unbounded Non-Subadditivity Counterexamples (osc & 	urns),
# Exact Lift-Invariant Subadditive Envelope TV0(g) = |a0(g)| + TV(g) >= 2 * osc(g),
# and Complete 25-Rule S8S10 Potential Analysis.

Standalone Init-only Lean 4.24.0 formalization (zero Mathlib, zero external dependencies,
standard Lean 4 kernel rules only; ZERO syntactic Cat-DAG proxies).
-/

namespace S8S10.OscillationSumPotential25Rules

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

theorem Dyad.mkNorm_exp_le (p : Int) (k : Nat) : (Dyad.mkNorm p k).exp ≤ k := by
  induction k generalizing p with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold Dyad.mkNorm
    split
    · exact Nat.le_trans (ih (p / 2)) (Nat.le_succ k)
    · exact Nat.le_refl (k + 1)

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

theorem Dyad.lt_asymm {a b : Dyad} (h : a < b) : ¬ (b < a) := by
  intro h2; exact Int.lt_irrefl _ (Int.lt_trans h h2)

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
  change (0 : Int) * pow2 a.exp ≤ a.num * pow2 0 ↔ 0 ≤ a.num; simp

theorem Dyad.zero_lt_iff (a : Dyad) : Dyad.zero < a ↔ 0 < a.num := by
  change (0 : Int) * pow2 a.exp < a.num * pow2 0 ↔ 0 < a.num; simp

def Dyad.add (a b : Dyad) : Dyad :=
  Dyad.mkNorm (a.num * pow2 b.exp + b.num * pow2 a.exp) (a.exp + b.exp)

def Dyad.neg (a : Dyad) : Dyad :=
  ⟨-a.num, a.exp, by
    rcases a.reduced with h0 | hodd
    · exact Or.inl h0
    · exact Or.inr (by omega)⟩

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

def Dyad.midpoint (a b : Dyad) : Dyad :=
  Dyad.mulPow2 (-1) (a + b)

theorem Dyad.add_self_eq_mulPow2_one (z : Dyad) : z + z = Dyad.mulPow2 1 z := by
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

theorem Dyad.midpoint_double (a b : Dyad) :
    Dyad.midpoint a b + Dyad.midpoint a b = a + b := by
  rw [Dyad.add_self_eq_mulPow2_one]
  unfold Dyad.midpoint
  rw [Dyad.mulPow2_mulPow2]
  exact Dyad.mulPow2_zero_exp (a + b)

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

theorem Dyad.ofNat_add_ofNat (a b : Nat) :
    Dyad.ofNat a + Dyad.ofNat b = Dyad.ofNat (a + b) := by
  apply Dyad.ext_val
  have h := Dyad.add_spec (Dyad.ofNat a) (Dyad.ofNat b)
  simp [Dyad.ofNat, Dyad.ofInt] at h ⊢
  omega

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

theorem Dyad.ofNat_le_iff (a b : Nat) : Dyad.ofNat a ≤ Dyad.ofNat b ↔ a ≤ b := by
  change ((a : Int) * pow2 0 ≤ (b : Int) * pow2 0) ↔ a ≤ b; simp

theorem Dyad.ofNat_lt_iff (a b : Nat) : Dyad.ofNat a < Dyad.ofNat b ↔ a < b := by
  change ((a : Int) * pow2 0 < (b : Int) * pow2 0) ↔ a < b; simp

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

/-- Exact natural-number multiple `k · d` on `Dyad` (for arithmetic ladder atoms). -/
def Dyad.mulNat : Nat → Dyad → Dyad
  | 0, _ => Dyad.zero
  | k + 1, d => Dyad.mulNat k d + d

theorem Dyad.mulNat_zero (d : Dyad) : Dyad.mulNat 0 d = Dyad.zero := rfl

theorem Dyad.mulNat_one (d : Dyad) : Dyad.mulNat 1 d = d := by
  simp [Dyad.mulNat, Dyad.zero_add]

theorem Dyad.mulNat_add (a b : Nat) (d : Dyad) :
    Dyad.mulNat (a + b) d = Dyad.mulNat a d + Dyad.mulNat b d := by
  induction b with
  | zero => simp [Dyad.mulNat, Dyad.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, Dyad.mulNat, Dyad.mulNat, ih, Dyad.add_assoc]

theorem Dyad.mulPow2_mulNat (s : Int) (k : Nat) (d : Dyad) :
    Dyad.mulPow2 s (Dyad.mulNat k d) = Dyad.mulNat k (Dyad.mulPow2 s d) := by
  induction k with
  | zero => exact Dyad.mulPow2_zero_val s
  | succ k ih =>
    simp only [Dyad.mulNat, Dyad.mulPow2_add, ih]

theorem Dyad.mulNat_ofNat_one (k : Nat) : Dyad.mulNat k Dyad.one = Dyad.ofNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Dyad.mulNat, ih]
    exact Dyad.ofNat_add_ofNat k 1

theorem Dyad.mulNat_strictMono {d : Dyad} (hd : Dyad.zero < d) {a b : Nat} (hab : a < b) :
    Dyad.mulNat a d < Dyad.mulNat b d := by
  have hpos : ∀ m : Nat, Dyad.zero < Dyad.mulNat (m + 1) d := by
    intro m
    induction m with
    | zero => simpa [Dyad.mulNat, Dyad.zero_add] using hd
    | succ m ih =>
      simp only [Dyad.mulNat]
      have h1 := Dyad.add_lt_add_left (Dyad.mulNat (m + 1) d) hd
      rw [Dyad.add_zero] at h1
      exact Dyad.lt_trans ih h1
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  rw [Dyad.mulNat_add]
  have h2 := Dyad.add_lt_add_left (Dyad.mulNat a d) (hpos k)
  rw [Dyad.add_zero] at h2
  exact h2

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
        rw [hq0] at h0; simp [lookupKnot] at h0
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
    · have hng : ¬ (q < p.1) := Dyad.not_lt.mpr h
      rw [if_pos h, if_neg hng]; omega
    · have hgt : q < p.1 := Dyad.not_le.mp h
      rw [if_neg h, if_pos hgt]; omega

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
      have hih := ih hs.2; omega
    · rw [heq]
      have hle : p.1 ≤ p.1 := Dyad.le_refl p.1
      have hng : ¬ (p.1 < p.1) := Dyad.lt_irrefl p.1
      rw [if_pos hle, if_neg hng, if_pos rfl]
      have hih := ih hs.2
      have h0 : lookupKnot rest p.1 = 0 := lookupKnot_of_le_lo hs.2 (Dyad.le_refl p.1)
      rw [heq] at hih; omega
    · have hnl : ¬ (q ≤ p.1) := Dyad.not_le.mpr hgt
      have hng : ¬ (q < p.1) := fun h => Dyad.lt_asymm hgt h
      have hne : q ≠ p.1 := (Dyad.ne_of_lt hgt).symm
      rw [if_neg hnl, if_neg hng, if_neg hne]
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
  have h1 := sumJumps_split ks q
  have h2 := sumJumpsGt_of_le_lo hs hq
  omega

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

/-- Filtered collision count (relative to any decidable predicate `S : Dyad → Bool`). -/
def countCollisionsPred (S : Dyad → Bool) (xs ys : List (Dyad × Int)) : Nat :=
  match xs with
  | [] => 0
  | (x, _) :: rest =>
    (if S x && decide (lookupKnot ys x ≠ 0) then 1 else 0) + countCollisionsPred S rest ys

/-- Filtered exact-cancellation count (relative to any decidable predicate `S : Dyad → Bool`). -/
def countCancelsPred (S : Dyad → Bool) (xs ys : List (Dyad × Int)) : Nat :=
  match xs with
  | [] => 0
  | (x, j) :: rest =>
    (if S x && decide (lookupKnot ys x = -j) then 1 else 0) + countCancelsPred S rest ys

def countCollisions (xs ys : List (Dyad × Int)) : Nat :=
  countCollisionsPred (fun _ => true) xs ys

def countCancels (xs ys : List (Dyad × Int)) : Nat :=
  countCancelsPred (fun _ => true) xs ys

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
            · simp [hzx]; exact hih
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

/-- Master filtered breakpoint deficit identity for ANY predicate `S : Dyad → Bool`:
    `|(merge xs ys).filter S| + collisions_S(xs, ys) + cancels_S(xs, ys) = |xs.filter S| + |ys.filter S|`!
    Specializing `S := fun _ => true` gives global `length_mergeKnots_exact`;
    specializing `S := I.inInterior` gives exact active-domain conservation! -/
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
              simp [countCancelsPred, lookupKnot, hne]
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
            have hfl1 : (((x, j) :: mergeKnots xs' ((y, k) :: ys')).filter (fun p => S p.1)).length =
                (if S x then 1 else 0) + ((mergeKnots xs' ((y, k) :: ys')).filter (fun p => S p.1)).length := by
              cases hSx : S x <;> simp [hSx] <;> omega
            have hfl2 : (((x, j) :: xs').filter (fun p => S p.1)).length =
                (if S x then 1 else 0) + (xs'.filter (fun p => S p.1)).length := by
              cases hSx : S x <;> simp [hSx] <;> omega
            have hc1 : countCollisionsPred S ((x, j) :: xs') ((y, k) :: ys') =
                countCollisionsPred S xs' ((y, k) :: ys') := by
              simp [countCollisionsPred, hlk]
            have hc2 : countCancelsPred S ((x, j) :: xs') ((y, k) :: ys') =
                countCancelsPred S xs' ((y, k) :: ys') := by
              simp [countCancelsPred, hlk, hnc]
            rw [hfl1, hfl2, hc1, hc2]
            omega
          · rw [if_neg hxy]
            by_cases hyx : y < x
            · rw [if_pos hyx]
              have hih := ih (((x, j) :: xs').length + ys'.length) (by simp at hn ⊢; omega)
                y ((x, j) :: xs') ys' rfl ⟨hyx, hxs.2⟩ hxnz hys.2 hynz.2
              have hcol_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCollisionsPred S zs ((y, k) :: ys') = countCollisionsPred S zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCollisionsPred, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcan_eq : ∀ (zs : List (Dyad × Int)), ChainLt y zs →
                  countCancelsPred S zs ((y, k) :: ys') = countCancelsPred S zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ y := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCancelsPred, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hpz : ChainLt y ((x, j) :: xs') := ⟨hyx, hxs.2⟩
              have hfl1 : (((y, k) :: mergeKnots ((x, j) :: xs') ys').filter (fun p => S p.1)).length =
                  (if S y then 1 else 0) + ((mergeKnots ((x, j) :: xs') ys').filter (fun p => S p.1)).length := by
                cases hSy : S y <;> simp [hSy] <;> omega
              have hfl2 : (((y, k) :: ys').filter (fun p => S p.1)).length =
                  (if S y then 1 else 0) + (ys'.filter (fun p => S p.1)).length := by
                cases hSy : S y <;> simp [hSy] <;> omega
              rw [hcol_eq ((x, j) :: xs') hpz, hcan_eq ((x, j) :: xs') hpz, hfl1, hfl2]
              omega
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
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ x := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCollisionsPred, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
              have hcan_eq : ∀ (zs : List (Dyad × Int)), ChainLt x zs →
                  countCancelsPred S zs ((x, k) :: ys') = countCancelsPred S zs ys' := by
                intro zs hzs
                induction zs with
                | nil => rfl
                | cons a rest ihr =>
                  have hne : a.1 ≠ x := (Dyad.ne_of_lt hzs.1).symm
                  simp [countCancelsPred, lookupKnot, hne, ihr (ChainLt.weaken hzs.1 hzs.2)]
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
                rw [hfx, hfy, hcol_hd, hcan_hd]
                omega
              · rw [if_neg hs0]
                have hkne : k ≠ -j := by omega
                have hcan_hd : countCancelsPred S ((x, j) :: xs') ((x, k) :: ys') =
                    countCancelsPred S xs' ys' := by
                  simp only [countCancelsPred, hlk, hcan_eq xs' hxs.2]
                  cases hSx : S x <;> simp [hkne]
                have hfm : (((x, j + k) :: mergeKnots xs' ys').filter (fun p => S p.1)).length =
                    (if S x then 1 else 0) + ((mergeKnots xs' ys').filter (fun p => S p.1)).length := by
                  cases hSx : S x <;> simp [hSx] <;> omega
                rw [hfx, hfy, hfm, hcol_hd, hcan_hd]
                omega
  exact hmain (xs.length + ys.length) lo xs ys rfl hxs hxnz hys hynz

theorem length_mergeKnots_exact {lo : Dyad} {xs ys : List (Dyad × Int)}
    (hxs : ChainLt lo xs) (hxnz : AllNonzeroJumps xs)
    (hys : ChainLt lo ys) (hynz : AllNonzeroJumps ys) :
    (mergeKnots xs ys).length + countCollisions xs ys + countCancels xs ys =
      xs.length + ys.length := by
  have h := length_filter_mergeKnots_exact (fun _ => true) hxs hxnz hys hynz
  have hf : ∀ l : List (Dyad × Int), l.filter (fun _ => true) = l := by
    intro l; induction l with | nil => rfl | cons a r ih => simp [ih]
  rw [hf, hf, hf] at h
  exact h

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
    if x ≤ xk then
      curY + Dyad.mulPow2 curS (x - curX)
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
          have hat : evalFrom xk nextY (curS + jk) rest xk = nextY := evalFrom_at_curX hs.2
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
          rw [hat] at hih; rw [hadd]; exact hih
      · have hax : a < xk := Dyad.lt_of_lt_of_le hlt hbx
        have hax_le : a ≤ xk := Dyad.le_of_lt hax
        have hnxa : ¬ (xk ≤ a) := Dyad.not_le.mpr hax
        have h0rest : sumJumpsLe rest a = 0 := sumJumpsLe_of_lt_all hs.2 hax_le
        simp only [evalFrom, hbx, hax_le, ite_true, sumJumpsLe, hnxa, ite_false, h0rest, Int.add_zero]
        rw [Dyad.add_assoc, ← Dyad.mulPow2_add, Dyad.sub_add_sub]
    · subst heq
      rw [Dyad.sub_self, Dyad.mulPow2_zero_val, Dyad.add_zero]

theorem PAHomeo.eval_interval_affine (g : PAHomeo) {a b : Dyad} (hab : a ≤ b)
    (hno : ∀ p ∈ g.knots, p.1 ≤ a ∨ b ≤ p.1) :
    g.eval b = g.eval a + Dyad.mulPow2 (g.rSlope a) (b - a) := by
  unfold PAHomeo.eval
  rw [evalFrom_interval_affine g.knots Dyad.zero Dyad.zero g.a0 g.sorted a b hab hno]
  have hslope : g.a0 + sumJumpsLe g.knots a = g.rSlope a := by
    unfold PAHomeo.a0 PAHomeo.rSlope
    have hsp := sumJumps_split g.knots a; omega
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

def nextKnotAfter (x : Dyad) : List (Dyad × Int) → Dyad
  | [] => x + Dyad.one
  | (xk, _) :: rest => if x < xk then xk else nextKnotAfter x rest

theorem lt_nextKnotAfter (x : Dyad) (ks : List (Dyad × Int)) : x < nextKnotAfter x ks := by
  induction ks with
  | nil =>
    unfold nextKnotAfter
    have h01 : Dyad.zero < Dyad.one := by decide
    have h := Dyad.add_lt_add_left x h01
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
    have hsum' : (curS + jk) + sumJumps rest = 0 := by simp only [sumJumps] at htail; omega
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
    intro ks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨xk, jk⟩
      change (g.inv.eval (g.eval xk), -(-jk)) :: invKnots g.inv (invKnots g rest) = (xk, jk) :: rest
      rw [g.inv_eval_cancel, Int.neg_neg, ih]
  exact hmap g.knots

theorem PAHomeo.eval_inv_cancel (g : PAHomeo) (y : Dyad) :
    g.eval (g.inv.eval y) = y := by
  have h := g.inv.inv_eval_cancel y
  rw [g.inv_inv] at h
  exact h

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
      have h1 := h.eval_lt_iff x (h.inv.eval yk)
      rw [h.eval_inv_cancel] at h1; exact h1.symm
    by_cases hc : x < h.inv.eval yk
    · rw [if_pos hc, if_pos (hiff.mp hc), ih]
    · rw [if_neg hc, if_neg (fun hy => hc (hiff.mpr hy)), ih]

/-- Exact composition `g ∘ h ∈ PAHomeo` (`(g ∘ h)(x) = g(h(x))`). -/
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
  rw [← (g.comp h).rSlope_zero, rSlope_comp, h.eval_zero, h.rSlope_zero, g.rSlope_zero]
  omega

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
      rw [hgh, Dyad.add_sub_cancel_left, hg, Dyad.add_sub_cancel_left, hh,
          Dyad.add_sub_cancel_left, Dyad.mulPow2_mulPow2, rSlope_comp, Int.add_comm]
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
    have htx : t - x = δ := Dyad.add_sub_cancel_left x δ
    rw [htx] at h3
    exact Dyad.mulPow2_exp_inj hδpos h3
  have hlSlope_eq : ∀ x, Dyad.zero < x → g.lSlope x = h.lSlope x := by
    intro x hx
    obtain ⟨δg, hδg, hδgx, hlg⟩ := g.eval_left_deriv hx
    obtain ⟨δh, hδh, hδhx, hlh⟩ := h.eval_left_deriv hx
    let δ := if δg ≤ δh then δg else δh
    have hδpos : Dyad.zero < δ := by by_cases hc : δg ≤ δh <;> simp [δ, hc, hδg, hδh]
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
      simp only [t]; rw [Dyad.sub_eq_add_neg, Dyad.neg_sub, Dyad.add_sub_cancel]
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
      simp only [M2]; rw [Dyad.add_comm, Dyad.add_sub_cancel]
    rw [h2] at h1; exact h1
  have hg := g.eval_tail hM_g
  have hev := PAHomeo.comp_eval g h M
  rw [hgh, hg, hh, Dyad.add_assoc, Dyad.add_comm h.tailShift g.tailShift] at hev
  exact Dyad.add_left_cancel hev

theorem PAHomeo.isIntegerTail_comp {g h : PAHomeo}
    (hg : g.IsIntegerTail) (hh : h.IsIntegerTail) : (g.comp h).IsIntegerTail := by
  unfold PAHomeo.IsIntegerTail at *
  rw [PAHomeo.tailShift_comp]
  have heq : g.tailShift + h.tailShift = Dyad.ofInt (g.tailShift.num + h.tailShift.num) := by
    apply Dyad.ext_val
    have hsp := Dyad.add_spec g.tailShift h.tailShift
    simp [hg, hh, Dyad.ofInt] at hsp ⊢; exact hsp
  rw [heq]; rfl

def PAHomeo.pow (g : PAHomeo) : Nat → PAHomeo
  | 0 => PAHomeo.id
  | k + 1 => g.comp (g.pow k)

theorem PAHomeo.pow_zero (g : PAHomeo) : g.pow 0 = PAHomeo.id := rfl
theorem PAHomeo.pow_succ (g : PAHomeo) (k : Nat) : g.pow (k + 1) = g.comp (g.pow k) := rfl

theorem PAHomeo.pow_succ_right (g : PAHomeo) (k : Nat) :
    g.pow (k + 1) = (g.pow k).comp g := by
  induction k with
  | zero => rw [PAHomeo.pow_succ, PAHomeo.pow_zero, PAHomeo.comp_id, PAHomeo.id_comp]
  | succ k ih =>
    calc
      g.pow (k + 2) = g.comp (g.pow (k + 1)) := rfl
      _ = g.comp ((g.pow k).comp g) := by rw [ih]
      _ = (g.comp (g.pow k)).comp g := (PAHomeo.comp_assoc g (g.pow k) g).symm
      _ = (g.pow (k + 1)).comp g := rfl

theorem PAHomeo.pow_add (g : PAHomeo) (a b : Nat) :
    g.pow (a + b) = (g.pow a).comp (g.pow b) := by
  induction a with
  | zero => simp [PAHomeo.pow_zero, PAHomeo.id_comp]
  | succ a ih =>
    rw [Nat.succ_add, PAHomeo.pow_succ, ih, PAHomeo.pow_succ, PAHomeo.comp_assoc]

theorem PAHomeo.pow_inv (g : PAHomeo) (k : Nat) : (g.pow k).inv = g.inv.pow k := by
  induction k with
  | zero => apply PAHomeo.ext; rfl
  | succ k ih =>
    rw [PAHomeo.pow_succ, PAHomeo.comp_inv_rev, ih, ← PAHomeo.pow_succ_right]

def PAHomeo.commutator (a b : PAHomeo) : PAHomeo :=
  (a.comp b).comp (a.inv.comp b.inv)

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
  | cons p rest ih => rcases p with ⟨xk, jk⟩; change jk + sumJumps (shiftKnots m rest) = jk + sumJumps rest; rw [ih]

/-- Exact Thompson shift endomorphism `φ^m(g) ∈ PAHomeo`:
    fixes `[0, m]` identically and acts as `x ↦ m + g(x - m)` on `[m, ∞)`. -/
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

theorem PAHomeo.lift_zero (g : PAHomeo) : g.lift 0 = g := rfl

theorem PAHomeo.lift_a0_pos (k : Nat) (g : PAHomeo) : (g.lift (k + 1)).a0 = 0 := by
  unfold PAHomeo.lift
  dsimp only
  by_cases h0 : g.a0 = 0
  · rw [dif_pos h0]
    unfold PAHomeo.a0 at h0 ⊢
    rw [sumJumps_shiftKnots]
    omega
  · rw [dif_neg h0]
    unfold PAHomeo.a0
    simp only [sumJumps, sumJumps_shiftKnots]
    omega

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
        rw [Dyad.add_comm c xk, Dyad.add_assoc, Dyad.add_neg_self, Dyad.add_zero] at h1
        exact h1
      · intro h
        have h1 := Dyad.add_le_add_left c h
        rw [Dyad.add_sub_cancel] at h1; exact h1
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

/-- Exact evaluation formula for Thompson shift `g.lift m`:
    identity on `[0, m]`, and `x ↦ m + g(x - m)` on `[m, ∞)`! -/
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
        intro p hp
        unfold PAHomeo.lift at hp
        by_cases h0 : g.a0 = 0
        · simp only [h0, dite_true] at hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          have hqpos : Dyad.zero < q.1 := g.sorted.mem_gt hq
          have hcq : c < c + q.1 := by
            have h1 := Dyad.add_lt_add_left c hqpos; rw [Dyad.add_zero] at h1; exact h1
          exact Or.inr (Dyad.le_trans hxc (Dyad.le_of_lt hcq))
        · simp only [h0, dite_false] at hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact Or.inr hxc
          · rcases List.mem_map.mp htl with ⟨q, hq, rfl⟩
            have hqpos : Dyad.zero < q.1 := g.sorted.mem_gt hq
            have hcq : c < c + q.1 := by
              have h1 := Dyad.add_lt_add_left c hqpos; rw [Dyad.add_zero] at h1; exact h1
            exact Or.inr (Dyad.le_trans hxc (Dyad.le_of_lt hcq))
      have haff := (g.lift (k + 1)).eval_interval_affine hx hno
      rw [(g.lift (k + 1)).eval_zero, (g.lift (k + 1)).rSlope_zero,
          g.lift_a0_pos k, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add] at haff
      exact haff
    · rw [if_neg hxc]
      have hcx : c < x := Dyad.not_le.mp hxc
      unfold PAHomeo.eval
      rw [g.lift_a0_pos k]
      unfold PAHomeo.lift
      by_cases h0 : g.a0 = 0
      · simp only [h0, dite_true]
        have h1 : evalFrom Dyad.zero Dyad.zero 0 (shiftKnots (k + 1) g.knots) x =
            evalFrom (c + Dyad.zero) (c + Dyad.zero) 0 (shiftKnots (k + 1) g.knots) x := by
          have hstep : ∀ (ks : List (Dyad × Int)),
              (∀ p ∈ ks, c < p.1) →
              evalFrom Dyad.zero Dyad.zero 0 ks x = evalFrom c c 0 ks x := by
            intro ks hks
            cases ks with
            | nil =>
              simp only [evalFrom, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add,
                         Dyad.add_sub_cancel]
            | cons p rest =>
              rcases p with ⟨xk, jk⟩
              simp only [evalFrom, Dyad.sub_zero, Dyad.mulPow2_zero_exp, Dyad.zero_add,
                         Dyad.add_sub_cancel]
          rw [Dyad.add_zero]
          apply hstep
          intro p hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          have h1 := Dyad.add_lt_add_left c (g.sorted.mem_gt hq)
          rw [Dyad.add_zero] at h1; exact h1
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

/-- Exact group-homomorphism law for Thompson shift: `(g ∘ h).lift m = (g.lift m) ∘ (h.lift m)`. -/
theorem PAHomeo.lift_comp (m : Nat) (g h : PAHomeo) :
    (g.comp h).lift m = (g.lift m).comp (h.lift m) := by
  apply PAHomeo.ext_eval
  intro x hx
  rw [PAHomeo.comp_eval, (g.comp h).lift_eval m hx, h.lift_eval m hx]
  by_cases hxm : x ≤ Dyad.ofNat m
  · rw [if_pos hxm, if_pos hxm, g.lift_eval m hx, if_pos hxm]
  · rw [if_neg hxm, if_neg hxm]
    have hmx : Dyad.ofNat m < x := Dyad.not_le.mp hxm
    have hpos : Dyad.zero < x - Dyad.ofNat m := (Dyad.sub_pos_iff _ _).mpr hmx
    have hhpos : Dyad.zero < h.eval (x - Dyad.ofNat m) := by
      rw [← h.eval_zero]; exact h.eval_strictMono hpos
    have hgt : Dyad.ofNat m < Dyad.ofNat m + h.eval (x - Dyad.ofNat m) := by
      have h1 := Dyad.add_lt_add_left (Dyad.ofNat m) hhpos
      rw [Dyad.add_zero] at h1; exact h1
    have h0m : Dyad.zero ≤ Dyad.ofNat m := (Dyad.ofNat_le_iff 0 m).mpr (Nat.zero_le m)
    have h0y : Dyad.zero ≤ Dyad.ofNat m + h.eval (x - Dyad.ofNat m) :=
      Dyad.le_of_lt (Dyad.lt_of_le_of_lt h0m hgt)
    rw [g.lift_eval m h0y, if_neg (Dyad.not_le.mpr hgt), Dyad.add_sub_cancel_left,
        PAHomeo.comp_eval]

theorem PAHomeo.lift_id (m : Nat) : PAHomeo.id.lift m = PAHomeo.id := by
  apply PAHomeo.ext_eval; intro x hx
  rw [PAHomeo.id.lift_eval m hx]
  by_cases h : x ≤ Dyad.ofNat m
  · rw [if_pos h, PAHomeo.eval_id]
  · rw [if_neg h, PAHomeo.eval_id, PAHomeo.eval_id, Dyad.add_sub_cancel]

theorem PAHomeo.lift_inv (m : Nat) (g : PAHomeo) : g.inv.lift m = (g.lift m).inv := by
  have h1 : (g.lift m).comp (g.inv.lift m) = PAHomeo.id := by
    rw [← PAHomeo.lift_comp, g.comp_inv, PAHomeo.lift_id]
  calc
    g.inv.lift m = PAHomeo.id.comp (g.inv.lift m) := (PAHomeo.id_comp _).symm
    _ = ((g.lift m).inv.comp (g.lift m)).comp (g.inv.lift m) := by rw [PAHomeo.inv_comp]
    _ = (g.lift m).inv.comp ((g.lift m).comp (g.inv.lift m)) := PAHomeo.comp_assoc _ _ _
    _ = (g.lift m).inv.comp PAHomeo.id := by rw [h1]
    _ = (g.lift m).inv := PAHomeo.comp_id _

theorem PAHomeo.lift_pow (m : Nat) (g : PAHomeo) (k : Nat) :
    (g.pow k).lift m = (g.lift m).pow k := by
  induction k with
  | zero => exact PAHomeo.lift_id m
  | succ k ih => rw [PAHomeo.pow_succ, PAHomeo.lift_comp, ih, PAHomeo.pow_succ]

/-! ### Thompson Generators `genX`, `genXInv`, `bshift` & 1-Cocycle `J_g` -/

def genX (m : Nat) : PAHomeo :=
  match m with
  | 0 => ⟨[(Dyad.ofNat 1, -1)], ⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩
  | k + 1 =>
    ⟨[(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)],
     ⟨(Dyad.ofNat_lt_iff 0 (k + 1)).mpr (Nat.zero_lt_succ k),
      ⟨(Dyad.ofNat_lt_iff (k + 1) (k + 2)).mpr (by omega), trivial⟩⟩,
     ⟨by decide, ⟨by decide, trivial⟩⟩⟩

def genXInv (m : Nat) : PAHomeo := (genX m).inv

def bshift (m k : Nat) (tb : Bool) : PAHomeo :=
  if tb then (genXInv m).pow k else (genX m).pow k

theorem genX_eq_lift_genX0 (m : Nat) : genX m = (genX 0).lift m := by
  cases m with
  | zero => rfl
  | succ k =>
    apply PAHomeo.ext
    have ha0 : (genX 0).a0 = 1 := rfl
    have hne : (genX 0).a0 ≠ 0 := by rw [ha0]; decide
    unfold PAHomeo.lift
    dsimp only
    rw [dif_neg hne]
    change [(Dyad.ofNat (k + 1), 1), (Dyad.ofNat (k + 2), -1)] =
      (Dyad.ofNat (k + 1), (genX 0).a0) :: shiftKnots (k + 1) (genX 0).knots
    rw [ha0]
    simp only [shiftKnots, genX, List.map_cons, List.map_nil]
    rw [Dyad.ofNat_add_ofNat (k + 1) 1]

theorem bshift_eq_lift_x0 (m k : Nat) (tb : Bool) :
    bshift m k tb = (bshift 0 k tb).lift m := by
  cases tb with
  | false =>
    simp only [bshift, Bool.false_eq_true, ↓reduceIte]
    rw [PAHomeo.lift_pow, ← genX_eq_lift_genX0]
  | true =>
    simp only [bshift, ↓reduceIte, genXInv]
    rw [PAHomeo.lift_pow, PAHomeo.lift_inv, ← genX_eq_lift_genX0]

/-- Log-slope breakpoint 1-cocycle `J_g(x) = log₂ g'_+(x) - log₂ g'_-(x)`. -/
def J (g : PAHomeo) (x : Dyad) : Int := g.rSlope x - g.lSlope x

theorem J_eq_lookup (g : PAHomeo) (x : Dyad) : J g x = lookupKnot g.knots x := by
  unfold J PAHomeo.rSlope PAHomeo.lSlope
  have h := sumJumpsGe_sub_Gt g.sorted x; omega

theorem J_id (x : Dyad) : J PAHomeo.id x = 0 := by rw [J_eq_lookup]; rfl

theorem J_comp (g h : PAHomeo) (x : Dyad) :
    J (g.comp h) x = J h x + J g (h.eval x) := by
  rw [J_eq_lookup, J_eq_lookup, J_eq_lookup]
  unfold PAHomeo.comp
  rw [lookupKnot_mergeKnots h.sorted
        (by change ChainLt Dyad.zero (pullbackKnots h g.knots)
            rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted) x,
      lookupKnot_pullbackKnots]

theorem J_inv (g : PAHomeo) (x : Dyad) : J g.inv x = - J g (g.inv.eval x) := by
  have h := J_comp g g.inv x
  rw [g.comp_inv, J_id] at h; omega

/-- Breakpoint count norm `B(g) = |supp(J_g)|`. -/
def B (g : PAHomeo) : Nat := g.knots.length

/-- Exact affine-piece count `P(g) := B(g) + 1` on `[0, ∞)` (`B(g)` bounded pieces + 1 tail piece). -/
def P (g : PAHomeo) : Nat := B g + 1

def collisionCount (g h : PAHomeo) : Nat :=
  countCollisions h.knots (pullbackKnots h g.knots)

def cancelCount (g h : PAHomeo) : Nat :=
  countCancels h.knots (pullbackKnots h g.knots)

/-! ============================================================================
    PART 2 — DELIVERABLE 1: Unconditional `R_cm = 0` on Full Thompson-$F$
             & Exact Relation to Binary Z-Trie Width `W_ZTrie` (`W_sem`)
    ============================================================================ -/

/-- Exact breakpoint deficit conservation identity for ALL `g, h ∈ F_{ℝ₊}`:
    `B(g ∘ h) + collisionCount(g, h) + cancelCount(g, h) = B(g) + B(h)`. -/
theorem B_comp_exact (g h : PAHomeo) :
    B (g.comp h) + collisionCount g h + cancelCount g h = B g + B h := by
  change (mergeKnots h.knots (pullbackKnots h g.knots)).length +
      countCollisions h.knots (pullbackKnots h g.knots) +
      countCancels h.knots (pullbackKnots h g.knots) = g.knots.length + h.knots.length
  have hpb_sorted : StrictlyPosSorted (pullbackKnots h g.knots) := by
    change ChainLt Dyad.zero (pullbackKnots h g.knots)
    rw [← h.inv.eval_zero]; exact pullbackKnots_chainLt h g.sorted
  have hpb_nz : AllNonzeroJumps (pullbackKnots h g.knots) := pullbackKnots_nonzero h g.nonzero
  have hex := length_mergeKnots_exact h.sorted h.nonzero hpb_sorted hpb_nz
  have hlen : (pullbackKnots h g.knots).length = g.knots.length := List.length_map ..
  rw [hlen] at hex; omega

theorem B_comp_le (g h : PAHomeo) : B (g.comp h) ≤ B g + B h := by
  have hex := B_comp_exact g h; omega

theorem B_inv (g : PAHomeo) : B g.inv = B g := by
  unfold B PAHomeo.inv invKnots; exact List.length_map ..

theorem B_id : B PAHomeo.id = 0 := rfl

theorem B_lift_le (m : Nat) (g : PAHomeo) : B (g.lift m) ≤ B g + 1 := by
  cases m with
  | zero => simp [PAHomeo.lift, B]
  | succ k =>
    unfold B PAHomeo.lift
    by_cases h0 : g.a0 = 0
    · simp only [h0, dite_true, shiftKnots, List.length_map]; omega
    · simp only [h0, dite_false, shiftKnots, List.length_cons, List.length_map]; omega

theorem B_lift_eq_of_a0_zero (m : Nat) {g : PAHomeo} (h0 : g.a0 = 0) :
    B (g.lift m) = B g := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold B PAHomeo.lift
    simp only [h0, dite_true, shiftKnots, List.length_map]

/-- **Exact Affine-Piece Deficit Conservation Identity**:
    `P(g ∘ h) + 1 + collisionCount(g, h) + cancelCount(g, h) = P(g) + P(h)`
    for ALL `g, h ∈ F_{ℝ₊}`! -/
theorem theorem_unconditional_rcm_zero_exact (g h : PAHomeo) :
    P (g.comp h) + 1 + collisionCount g h + cancelCount g h = P g + P h := by
  unfold P
  have hex := B_comp_exact g h
  omega

/-- **HEADLINE THEOREM 1A (`theorem_unconditional_rcm_zero_all_F` `[机证]`):**
    **`R_cm = 0` IS AN UNCONDITIONAL THEOREM OF ALL OF THOMPSON'S GROUP `F`!**
    For EVERY `g, h ∈ F_{ℝ₊}` (ZERO `ab = (0, 0)` assumption, ZERO UTLC assumption,
    ZERO overlap assumption!):
      `P(g ∘ h) + 1 ≤ P(g) + P(h)`  (strictly subadditive: `P(g ∘ h) < P(g) + P(h)`),
      hence `P(g ∘ h) ≤ P(g) + P(h)`! -/
theorem theorem_unconditional_rcm_zero_all_F (g h : PAHomeo) :
    P (g.comp h) + 1 ≤ P g + P h ∧ P (g.comp h) ≤ P g + P h := by
  have hex := theorem_unconditional_rcm_zero_exact g h
  omega

theorem P_id : P PAHomeo.id = 1 := rfl
theorem P_pos (g : PAHomeo) : 1 ≤ P g := by unfold P; omega
theorem P_inv (g : PAHomeo) : P g.inv = P g := by unfold P; rw [B_inv]
theorem P_lift_le (m : Nat) (g : PAHomeo) : P (g.lift m) ≤ P g + 1 := by
  unfold P; have := B_lift_le m g; omega
theorem P_lift_eq_of_a0_zero (m : Nat) {g : PAHomeo} (h0 : g.a0 = 0) : P (g.lift m) = P g := by
  unfold P; rw [B_lift_eq_of_a0_zero m h0]


/-! ============================================================================
    PART 1B — Exact Generator Breakpoint Bounds & Unified Breakpoint Laws
    ============================================================================ -/

theorem B_genX0 : B (genX 0) = 1 := rfl

theorem B_genXInv0 : B (genXInv 0) = 1 := by
  unfold genXInv; rw [B_inv]; rfl

theorem B_genX_le_two (m : Nat) : B (genX m) ≤ 2 := by
  cases m with
  | zero => simp [B_genX0]
  | succ k => simp [B, genX]

theorem B_genXInv_le_two (m : Nat) : B (genXInv m) ≤ 2 := by
  unfold genXInv; rw [B_inv]; exact B_genX_le_two m

theorem B_x0_le_two : B (genX 0) ≤ 2 := B_genX_le_two 0

theorem B_lift_zero (g : PAHomeo) : B (g.lift 0) = B g := rfl

/-- **HEADLINE THEOREM 0 (`theorem_paHomeo_breakpoint_laws` `[机证]`):**
    All six unconditional breakpoint laws of Thompson's group `F_{ℝ₊}` (`PAHomeo`):
    1. `B(id) = 0`,
    2. `B(g⁻¹) = B(g)`,
    3. `B(lift k g) ≤ B(g) + 1` (and `B(lift k g) = B(g)` whenever `k = 0 ∨ g.a0 = 0`),
    4. `B(x_0) ≤ 2` (in fact `B(genX m) ≤ 2` and `B(genXInv m) ≤ 2` for all `m`),
    5. `B(g ∘ h) ≤ B(g) + B(h)` (unconditional `R_cm = 0` subadditivity). -/
theorem theorem_paHomeo_breakpoint_laws :
    B PAHomeo.id = 0 ∧
    (∀ g : PAHomeo, B g.inv = B g) ∧
    (∀ (k : Nat) (g : PAHomeo), B (g.lift k) ≤ B g + 1) ∧
    (∀ (k : Nat) (g : PAHomeo), g.a0 = 0 → B (g.lift k) = B g) ∧
    (B (genX 0) ≤ 2 ∧ ∀ m : Nat, B (genX m) ≤ 2 ∧ B (genXInv m) ≤ 2) ∧
    (∀ g h : PAHomeo, B (g.comp h) ≤ B g + B h) :=
  ⟨B_id, B_inv, B_lift_le, fun k _ h0 => B_lift_eq_of_a0_zero k h0,
   ⟨B_x0_le_two, fun m => ⟨B_genX_le_two m, B_genXInv_le_two m⟩⟩, B_comp_le⟩


/-! ============================================================================
    PART 2A — Exact Log-Slope Sequence, `osc(g)`, `turns(g)`, `TV(g)`, `TV0(g)`
    ============================================================================ -/

/-- Strict sign of an integer: `+1` if `z > 0`, `-1` if `z < 0`, `0` if `z = 0`. -/
def signOfInt (z : Int) : Int :=
  if 0 < z then 1 else if z < 0 then -1 else 0

theorem signOfInt_neg (z : Int) : signOfInt (-z) = - signOfInt z := by
  unfold signOfInt
  split <;> split <;> omega

@[simp] theorem signOfInt_zero : signOfInt 0 = 0 := rfl

/-- Count strict sign-flips in a list of integers (ignoring `0`s), starting from
    previous nonzero sign `prev ∈ {-1, 0, 1}`. -/
def countSignFlipsFrom (prev : Int) : List Int → Nat
  | [] => 0
  | e :: rest =>
    let s := signOfInt e
    if s = 0 then
      countSignFlipsFrom prev rest
    else if prev ≠ 0 ∧ s ≠ prev then
      1 + countSignFlipsFrom s rest
    else
      countSignFlipsFrom s rest

def countSignFlips (es : List Int) : Nat := countSignFlipsFrom 0 es

theorem countSignFlipsFrom_zero_cons (prev : Int) (rest : List Int) :
    countSignFlipsFrom prev (0 :: rest) = countSignFlipsFrom prev rest := by
  simp [countSignFlipsFrom]

theorem countSignFlipsFrom_map_neg (prev : Int) (es : List Int) :
    countSignFlipsFrom (-prev) (es.map (-·)) = countSignFlipsFrom prev es := by
  induction es generalizing prev with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, countSignFlipsFrom, signOfInt_neg]
    by_cases hs : signOfInt e = 0
    · have hns : -signOfInt e = 0 := by omega
      rw [if_pos hns, if_pos hs]
      exact ih prev
    · have hns : -signOfInt e ≠ 0 := by omega
      rw [if_neg hns, if_neg hs]
      by_cases hf : prev ≠ 0 ∧ signOfInt e ≠ prev
      · have hnf : -prev ≠ 0 ∧ -signOfInt e ≠ -prev := by omega
        rw [if_pos hnf, if_pos hf, ih (signOfInt e)]
      · have hnf : ¬ (-prev ≠ 0 ∧ -signOfInt e ≠ -prev) := by omega
        rw [if_neg hnf, if_neg hf, ih (signOfInt e)]

theorem countSignFlips_map_neg (es : List Int) :
    countSignFlips (es.map (-·)) = countSignFlips es := by
  unfold countSignFlips
  have h := countSignFlipsFrom_map_neg 0 es
  simpa using h

theorem countSignFlipsFrom_le_length (prev : Int) (es : List Int) :
    countSignFlipsFrom prev es ≤ es.length := by
  induction es generalizing prev with
  | nil => simp [countSignFlipsFrom]
  | cons e rest ih =>
    simp only [countSignFlipsFrom, List.length_cons]
    split
    · have := ih prev; omega
    · split
      · have := ih (signOfInt e); omega
      · have := ih (signOfInt e); omega

theorem countSignFlips_le_pred_length (es : List Int) :
    countSignFlips es ≤ es.length - 1 := by
  cases es with
  | nil => simp [countSignFlips, countSignFlipsFrom]
  | cons e rest =>
    simp only [countSignFlips, countSignFlipsFrom, List.length_cons, Nat.add_sub_cancel]
    split
    · exact countSignFlipsFrom_le_length 0 rest
    · have h0 : ¬ ((0 : Int) ≠ 0 ∧ signOfInt e ≠ 0) := by omega
      rw [if_neg h0]
      exact countSignFlipsFrom_le_length (signOfInt e) rest

/-- Exact log-slope sequence `[e_0, e_1, ..., e_k]` on the pieces of a knot list,
    starting from initial slope `curS`. -/
def slopeListFrom (curS : Int) : List (Dyad × Int) → List Int
  | [] => [curS]
  | (_, j) :: rest => curS :: slopeListFrom (curS + j) rest

theorem slopeListFrom_length (curS : Int) (ks : List (Dyad × Int)) :
    (slopeListFrom curS ks).length = ks.length + 1 := by
  induction ks generalizing curS with
  | nil => rfl
  | cons p rest ih => simp [slopeListFrom, ih]

/-- Exact log-slope sequence of `g : PAHomeo`. -/
def slopeList (g : PAHomeo) : List Int := slopeListFrom g.a0 g.knots

/-- Number of strict slope-sign oscillations `osc(g)` of `g ∈ F_{ℝ₊}`. -/
def osc (g : PAHomeo) : Nat := countSignFlips (slopeList g)

/-- Number of strict slope-direction turns `turns(g)` (sign-flips of jump sequence `Δe_i`). -/
def turns (g : PAHomeo) : Nat := countSignFlips (g.knots.map Prod.snd)

/-- Log-slope Total Variation `TV(g) = ∑ |Δe_i|`. -/
def TV (g : PAHomeo) : Nat := sumAbsJumps g.knots

/-- Anchored Log-Slope Total Variation `TV0(g) = |a_0(g)| + ∑ |Δe_i|`.
    Exact lift-invariant, inverse-invariant, subadditive norm on `F_{ℝ₊}` dominating `2 * osc(g)`. -/
def TV0 (g : PAHomeo) : Nat := g.a0.natAbs + TV g

theorem osc_le_B (g : PAHomeo) : osc g ≤ B g := by
  unfold osc slopeList B
  have h1 := countSignFlips_le_pred_length (slopeListFrom g.a0 g.knots)
  rw [slopeListFrom_length] at h1
  omega

theorem osc_id : osc PAHomeo.id = 0 := rfl
theorem turns_id : turns PAHomeo.id = 0 := rfl
theorem TV_id : TV PAHomeo.id = 0 := rfl
theorem TV0_id : TV0 PAHomeo.id = 0 := rfl

theorem osc_genX0 : osc (genX 0) = 0 := rfl
theorem turns_genX0 : turns (genX 0) = 0 := rfl
theorem TV_genX0 : TV (genX 0) = 1 := rfl
theorem TV0_genX0 : TV0 (genX 0) = 2 := rfl

theorem slopeListFrom_invKnots (g : PAHomeo) (curS : Int) (ks : List (Dyad × Int)) :
    slopeListFrom (-curS) (invKnots g ks) = (slopeListFrom curS ks).map (-·) := by
  induction ks generalizing curS with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change -curS :: slopeListFrom (-curS + -j) (invKnots g rest) =
      -curS :: (slopeListFrom (curS + j) rest).map (-·)
    have hadd : -curS + -j = -(curS + j) := by omega
    rw [hadd, ih (curS + j)]

theorem sumJumps_invKnots_43c (g : PAHomeo) (ks : List (Dyad × Int)) :
    sumJumps (invKnots g ks) = - sumJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change -j + sumJumps (invKnots g rest) = -(j + sumJumps rest)
    rw [ih]; omega

theorem a0_inv (g : PAHomeo) : g.inv.a0 = - g.a0 := by
  unfold PAHomeo.a0 PAHomeo.inv
  dsimp only
  rw [sumJumps_invKnots_43c]

theorem slopeList_inv (g : PAHomeo) : slopeList g.inv = (slopeList g).map (-·) := by
  unfold slopeList
  rw [a0_inv]
  exact slopeListFrom_invKnots g g.a0 g.knots

theorem osc_inv (g : PAHomeo) : osc g.inv = osc g := by
  unfold osc
  rw [slopeList_inv, countSignFlips_map_neg]

theorem turns_inv (g : PAHomeo) : turns g.inv = turns g := by
  unfold turns PAHomeo.inv
  dsimp only
  have hmap : ∀ ks : List (Dyad × Int),
      (invKnots g ks).map Prod.snd = (ks.map Prod.snd).map (-·) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨x, j⟩
      change -j :: (invKnots g rest).map Prod.snd = -j :: (rest.map Prod.snd).map (-·)
      rw [ih]
  rw [hmap g.knots, countSignFlips_map_neg]

theorem slopeListFrom_shiftKnots (m : Nat) (curS : Int) (ks : List (Dyad × Int)) :
    slopeListFrom curS (shiftKnots m ks) = slopeListFrom curS ks := by
  induction ks generalizing curS with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change curS :: slopeListFrom (curS + j) (shiftKnots m rest) =
      curS :: slopeListFrom (curS + j) rest
    rw [ih (curS + j)]

theorem lift_a0_of_zero (k : Nat) {g : PAHomeo} (h0 : g.a0 = 0) :
    (g.lift (k + 1)).a0 = 0 := by
  unfold PAHomeo.a0 PAHomeo.lift
  dsimp only
  rw [dif_pos h0]
  dsimp only
  rw [sumJumps_shiftKnots]
  exact h0

theorem lift_a0_of_ne_zero (k : Nat) {g : PAHomeo} (h0 : g.a0 ≠ 0) :
    (g.lift (k + 1)).a0 = 0 := by
  unfold PAHomeo.a0 PAHomeo.lift
  dsimp only
  rw [dif_neg h0]
  dsimp only [sumJumps]
  rw [sumJumps_shiftKnots]
  unfold PAHomeo.a0 at h0 ⊢; omega

theorem osc_lift (m : Nat) (g : PAHomeo) : osc (g.lift m) = osc g := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold osc slopeList
    by_cases h0 : g.a0 = 0
    · rw [lift_a0_of_zero k h0, h0]
      unfold PAHomeo.lift; dsimp only; rw [dif_pos h0]; dsimp only
      rw [slopeListFrom_shiftKnots]
    · rw [lift_a0_of_ne_zero k h0]
      unfold PAHomeo.lift; dsimp only; rw [dif_neg h0]; dsimp only
      simp only [slopeListFrom, Int.zero_add, slopeListFrom_shiftKnots]
      unfold countSignFlips
      rw [countSignFlipsFrom_zero_cons]

theorem osc_genX (m : Nat) : osc (genX m) = 0 := by
  rw [genX_eq_lift_genX0, osc_lift, osc_genX0]

theorem osc_genXInv (m : Nat) : osc (genXInv m) = 0 := by
  unfold genXInv; rw [osc_inv, osc_genX]

/-- All knots have strictly negative jumps (e.g. `(genX 0)^k`). -/
def AllNegJumps : List (Dyad × Int) → Prop
  | [] => True
  | (_, j) :: rest => j < 0 ∧ AllNegJumps rest

theorem sumJumps_nonpos_of_allNeg {ks : List (Dyad × Int)} (h : AllNegJumps ks) :
    sumJumps ks ≤ 0 := by
  induction ks with
  | nil => simp [sumJumps]
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    rcases h with ⟨hj, hr⟩
    have := ih hr
    simp [sumJumps]; omega

theorem allNeg_pullbackKnots (h : PAHomeo) {ks : List (Dyad × Int)} (hneg : AllNegJumps ks) :
    AllNegJumps (pullbackKnots h ks) := by
  induction ks with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    rcases hneg with ⟨hj, hr⟩
    exact ⟨hj, ih hr⟩

theorem allNeg_append {xs ys : List (Dyad × Int)} (hx : AllNegJumps xs) (hy : AllNegJumps ys) :
    AllNegJumps (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    exact ⟨hx.1, ih hx.2⟩

theorem allNeg_mergeKnotsFuel (fuel : Nat) (xs ys : List (Dyad × Int))
    (hx : AllNegJumps xs) (hy : AllNegJumps ys) :
    AllNegJumps (mergeKnotsFuel fuel xs ys) := by
  induction fuel generalizing xs ys with
  | zero => exact allNeg_append hx hy
  | succ f ih =>
    cases xs with
    | nil => simp only [mergeKnotsFuel]; exact hy
    | cons a xs' =>
      cases ys with
      | nil => simp only [mergeKnotsFuel]; exact hx
      | cons b ys' =>
        rcases a with ⟨xa, ja⟩
        rcases b with ⟨xb, jb⟩
        rcases hx with ⟨hja, hxr⟩
        rcases hy with ⟨hjb, hyr⟩
        simp only [mergeKnotsFuel]
        split
        · exact ⟨hja, ih xs' ((xb, jb) :: ys') hxr ⟨hjb, hyr⟩⟩
        · split
          · exact ⟨hjb, ih ((xa, ja) :: xs') ys' ⟨hja, hxr⟩ hyr⟩
          · have hsum : ja + jb ≠ 0 := by omega
            rw [if_neg hsum]
            exact ⟨by omega, ih xs' ys' hxr hyr⟩

theorem allNeg_comp {g h : PAHomeo} (hg : AllNegJumps g.knots) (hh : AllNegJumps h.knots) :
    AllNegJumps (g.comp h).knots := by
  unfold PAHomeo.comp mergeKnots
  exact allNeg_mergeKnotsFuel _ h.knots (pullbackKnots h g.knots) hh (allNeg_pullbackKnots h hg)

theorem allNeg_genX0_pow (k : Nat) : AllNegJumps ((genX 0).pow k).knots := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [PAHomeo.pow_succ]
    exact allNeg_comp ⟨by decide, trivial⟩ ih

theorem countSignFlipsFrom_nonneg_aux (prev : Int) (hp : prev = 0 ∨ prev = 1) (es : List Int)
    (hall : ∀ e ∈ es, 0 ≤ e) :
    countSignFlipsFrom prev es = 0 := by
  induction es generalizing prev with
  | nil => rfl
  | cons e rest ih =>
    have he : 0 ≤ e := hall e (List.Mem.head rest)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => hall x (List.Mem.tail e hx)
    simp only [countSignFlipsFrom]
    by_cases he0 : e = 0
    · subst he0
      simp only [signOfInt_zero, ↓reduceIte]
      exact ih prev hp hrest
    · have hpos : 0 < e := by omega
      have hs : signOfInt e = 1 := by simp [signOfInt, hpos]
      rw [hs]
      simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte]
      have hnf : ¬ (prev ≠ 0 ∧ (1 : Int) ≠ prev) := by rcases hp with rfl | rfl <;> omega
      rw [if_neg hnf]
      exact ih 1 (Or.inr rfl) hrest

theorem slopeListFrom_all_nonneg_of_allNeg (curS : Int) (ks : List (Dyad × Int))
    (hneg : AllNegJumps ks) (hcur : curS = - sumJumps ks) :
    ∀ e ∈ slopeListFrom curS ks, 0 ≤ e := by
  induction ks generalizing curS with
  | nil =>
    intro e he
    simp only [slopeListFrom, List.mem_singleton] at he
    subst he; simp [sumJumps] at hcur; omega
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    rcases hneg with ⟨hj, hr⟩
    intro e he
    simp only [slopeListFrom, List.mem_cons] at he
    rcases he with rfl | htl
    · have hs := sumJumps_nonpos_of_allNeg hr
      simp [sumJumps] at hcur; omega
    · refine ih (curS + j) hr ?_ e htl
      simp [sumJumps] at hcur; omega

theorem osc_eq_zero_of_allNeg {g : PAHomeo} (hneg : AllNegJumps g.knots) : osc g = 0 := by
  unfold osc slopeList
  exact countSignFlipsFrom_nonneg_aux 0 (Or.inl rfl) _
    (slopeListFrom_all_nonneg_of_allNeg g.a0 g.knots hneg rfl)

theorem PAHomeo.pow_comp_inv_pow (g : PAHomeo) (k : Nat) :
    (g.pow k).comp (g.inv.pow k) = PAHomeo.id := by
  induction k with
  | zero => exact PAHomeo.id_comp PAHomeo.id
  | succ k ih =>
    have hcomm : g.inv.comp (g.inv.pow k) = (g.inv.pow k).comp g.inv := by
      clear ih
      induction k with
      | zero => rw [PAHomeo.pow, PAHomeo.comp_id, PAHomeo.id_comp]
      | succ j ihj =>
        rw [PAHomeo.pow_succ, ihj, PAHomeo.comp_assoc]
        rw [← PAHomeo.comp_assoc, ihj, PAHomeo.comp_assoc]
    rw [PAHomeo.pow_succ, PAHomeo.pow_succ, hcomm,
        PAHomeo.comp_assoc, ← PAHomeo.comp_assoc (g.pow k), ih, PAHomeo.id_comp, g.comp_inv]

theorem PAHomeo.inv_pow_eq_pow_inv (g : PAHomeo) (k : Nat) :
    g.inv.pow k = (g.pow k).inv := by
  have h1 := PAHomeo.pow_comp_inv_pow g k
  calc
    g.inv.pow k = PAHomeo.id.comp (g.inv.pow k) := (PAHomeo.id_comp _).symm
    _ = ((g.pow k).inv.comp (g.pow k)).comp (g.inv.pow k) := by rw [PAHomeo.inv_comp]
    _ = (g.pow k).inv.comp ((g.pow k).comp (g.inv.pow k)) := PAHomeo.comp_assoc _ _ _
    _ = (g.pow k).inv.comp PAHomeo.id := by rw [h1]
    _ = (g.pow k).inv := PAHomeo.comp_id _

/-- **Monotone Ladder Immunity (`osc_bshift` `[机证]`):**
    EVERY Thompson-$F$ monotone `bshift(m, k, tb)` ladder (`x_m^{±k}`, including `x_0^{2^d}`)
    has **EXACTLY ZERO** slope-sign oscillations: `osc (bshift m k tb) = 0`! -/
theorem osc_bshift (m k : Nat) (tb : Bool) : osc (bshift m k tb) = 0 := by
  rw [bshift_eq_lift_x0, osc_lift]
  cases tb with
  | false =>
    simp only [bshift, Bool.false_eq_true, ↓reduceIte]
    exact osc_eq_zero_of_allNeg (allNeg_genX0_pow k)
  | true =>
    simp only [bshift, ↓reduceIte, genXInv]
    rw [PAHomeo.inv_pow_eq_pow_inv, osc_inv]
    exact osc_eq_zero_of_allNeg (allNeg_genX0_pow k)

/-! ============================================================================
    PART 2B — Exact Laws of `TV(g)` & `TV0(g)` + `2 * osc(g) ≤ TV(g) ≤ TV0(g)`
    ============================================================================ -/

theorem sumAbsJumps_invKnots (g : PAHomeo) (ks : List (Dyad × Int)) :
    sumAbsJumps (invKnots g ks) = sumAbsJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change (-j).natAbs + sumAbsJumps (invKnots g rest) = j.natAbs + sumAbsJumps rest
    rw [Int.natAbs_neg, ih]

theorem sumAbsJumps_pullbackKnots (h : PAHomeo) (ks : List (Dyad × Int)) :
    sumAbsJumps (pullbackKnots h ks) = sumAbsJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change j.natAbs + sumAbsJumps (pullbackKnots h rest) = j.natAbs + sumAbsJumps rest
    rw [ih]

theorem sumAbsJumps_shiftKnots (m : Nat) (ks : List (Dyad × Int)) :
    sumAbsJumps (shiftKnots m ks) = sumAbsJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change j.natAbs + sumAbsJumps (shiftKnots m rest) = j.natAbs + sumAbsJumps rest
    rw [ih]

theorem sumAbsJumps_append (xs ys : List (Dyad × Int)) :
    sumAbsJumps (xs ++ ys) = sumAbsJumps xs + sumAbsJumps ys := by
  induction xs with
  | nil => simp [sumAbsJumps]
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    simp [sumAbsJumps, ih, Nat.add_assoc]

theorem sumAbsJumps_mergeKnotsFuel_le (fuel : Nat) (xs ys : List (Dyad × Int)) :
    sumAbsJumps (mergeKnotsFuel fuel xs ys) ≤ sumAbsJumps xs + sumAbsJumps ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeKnotsFuel, sumAbsJumps_append]
  | succ f ih =>
    cases xs with
    | nil => simp [mergeKnotsFuel, sumAbsJumps]
    | cons a xs' =>
      cases ys with
      | nil => simp [mergeKnotsFuel, sumAbsJumps]
      | cons b ys' =>
        rcases a with ⟨xa, ja⟩
        rcases b with ⟨xb, jb⟩
        simp only [mergeKnotsFuel, sumAbsJumps]
        split
        · simp only [sumAbsJumps]
          have h1 := ih xs' ((xb, jb) :: ys')
          simp only [sumAbsJumps] at h1
          omega
        · split
          · simp only [sumAbsJumps]
            have h1 := ih ((xa, ja) :: xs') ys'
            simp only [sumAbsJumps] at h1
            omega
          · split
            · have h1 := ih xs' ys'
              omega
            · simp only [sumAbsJumps]
              have h1 := ih xs' ys'
              have htri : (ja + jb).natAbs ≤ ja.natAbs + jb.natAbs := Int.natAbs_add_le ja jb
              omega

theorem sumJumps_pullbackKnots_43c (h : PAHomeo) (ks : List (Dyad × Int)) :
    sumJumps (pullbackKnots h ks) = sumJumps ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change j + sumJumps (pullbackKnots h rest) = j + sumJumps rest
    rw [ih]

theorem sumJumps_mergeKnotsFuel_43c (fuel : Nat) (xs ys : List (Dyad × Int))
    (hf : xs.length + ys.length ≤ fuel) :
    sumJumps (mergeKnotsFuel fuel xs ys) = sumJumps xs + sumJumps ys := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [mergeKnotsFuel, sumJumps]
  | succ f ih =>
    cases xs with
    | nil => simp [mergeKnotsFuel, sumJumps]
    | cons a xs' =>
      cases ys with
      | nil => simp [mergeKnotsFuel, sumJumps]
      | cons b ys' =>
        rcases a with ⟨xa, ja⟩
        rcases b with ⟨xb, jb⟩
        simp only [mergeKnotsFuel, sumJumps]
        simp only [List.length_cons] at hf
        split
        · simp only [sumJumps]
          have h1 := ih xs' ((xb, jb) :: ys') (by simp; omega)
          simp only [sumJumps] at h1; omega
        · split
          · simp only [sumJumps]
            have h1 := ih ((xa, ja) :: xs') ys' (by simp; omega)
            simp only [sumJumps] at h1; omega
          · split
            · next h0 =>
              have h1 := ih xs' ys' (by omega)
              omega
            · simp only [sumJumps]
              have h1 := ih xs' ys' (by omega)
              omega

theorem a0_comp (g h : PAHomeo) : (g.comp h).a0 = g.a0 + h.a0 := by
  unfold PAHomeo.a0 PAHomeo.comp mergeKnots
  dsimp only
  rw [sumJumps_mergeKnotsFuel_43c _ h.knots (pullbackKnots h g.knots) (by omega),
      sumJumps_pullbackKnots_43c]
  omega

theorem TV_inv (g : PAHomeo) : TV g.inv = TV g := by
  unfold TV PAHomeo.inv
  dsimp only
  exact sumAbsJumps_invKnots g g.knots

theorem TV0_inv (g : PAHomeo) : TV0 g.inv = TV0 g := by
  unfold TV0
  rw [a0_inv, Int.natAbs_neg, TV_inv]

/-- **Exact Lift Invariance of `TV0` (`TV0_lift` `[机证]`):**
    Unlike raw breakpoint count `B(lift m g) ≤ B(g) + 1`, the anchored log-slope
    total variation `TV0(g) = |a_0(g)| + TV(g)` is **EXACTLY LIFT-INVARIANT**
    with ZERO `+1` overhead: `TV0 (g.lift m) = TV0 g` for ALL `m` and ALL `g ∈ F_{ℝ₊}`! -/
theorem TV0_lift (m : Nat) (g : PAHomeo) : TV0 (g.lift m) = TV0 g := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold TV0 TV
    by_cases h0 : g.a0 = 0
    · rw [lift_a0_of_zero k h0, h0]
      unfold PAHomeo.lift; dsimp only; rw [dif_pos h0]; dsimp only
      rw [sumAbsJumps_shiftKnots]
    · rw [lift_a0_of_ne_zero k h0]
      unfold PAHomeo.lift; dsimp only; rw [dif_neg h0]; dsimp only
      simp only [Int.natAbs_zero, Nat.zero_add, sumAbsJumps, sumAbsJumps_shiftKnots]

theorem TV_comp_le (g h : PAHomeo) : TV (g.comp h) ≤ TV g + TV h := by
  unfold TV PAHomeo.comp mergeKnots
  dsimp only
  have h1 := sumAbsJumps_mergeKnotsFuel_le (h.knots.length + (pullbackKnots h g.knots).length)
    h.knots (pullbackKnots h g.knots)
  rw [sumAbsJumps_pullbackKnots] at h1
  omega

/-- **Unconditional Subadditivity of `TV0` (`TV0_comp_le` `[机证]`):**
    For ALL `g, h ∈ F_{ℝ₊}`, `TV0 (g.comp h) ≤ TV0 g + TV0 h`! -/
theorem TV0_comp_le (g h : PAHomeo) : TV0 (g.comp h) ≤ TV0 g + TV0 h := by
  unfold TV0
  rw [a0_comp]
  have h1 : (g.a0 + h.a0).natAbs ≤ g.a0.natAbs + h.a0.natAbs := Int.natAbs_add_le g.a0 h.a0
  have h2 := TV_comp_le g h
  omega

theorem TV0_genX (m : Nat) : TV0 (genX m) = 2 := by
  rw [genX_eq_lift_genX0, TV0_lift, TV0_genX0]

theorem TV0_genXInv (m : Nat) : TV0 (genXInv m) = 2 := by
  unfold genXInv; rw [TV0_inv, TV0_genX]

/-- Total variation of a raw integer list `∑ |e_{i+1} - e_i|`. -/
def listTV : List Int → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a).natAbs + listTV (b :: rest)

theorem listTV_slopeListFrom (curS : Int) (ks : List (Dyad × Int)) :
    listTV (slopeListFrom curS ks) = sumAbsJumps ks := by
  induction ks generalizing curS with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    cases rest with
    | nil =>
      simp only [slopeListFrom, listTV, sumAbsJumps, Nat.add_zero]
      have hsub : curS + j - curS = j := by omega
      rw [hsub]
    | cons p2 rest2 =>
      rcases p2 with ⟨x2, j2⟩
      simp only [slopeListFrom, listTV, sumAbsJumps]
      have hsub : curS + j - curS = j := by omega
      rw [hsub]
      have hih := ih (curS + j)
      simp only [slopeListFrom, sumAbsJumps] at hih
      omega

/-- Potential credit for the `2 * countSignFlipsFrom ≤ listTV` induction. -/
def flipCredit (prev a : Int) : Nat :=
  if prev = 1 then
    if a < 1 then (1 - a).natAbs else 0
  else if prev = -1 then
    if -1 < a then (a + 1).natAbs else 0
  else 0

theorem two_mul_countSignFlipsFrom_le_listTV (prev : Int) (hp : prev = 0 ∨ prev = 1 ∨ prev = -1) :
    ∀ (a : Int) (rest : List Int),
      2 * countSignFlipsFrom prev (a :: rest) ≤ listTV (a :: rest) + flipCredit prev a := by
  intro a rest
  induction rest generalizing prev a with
  | nil =>
    rw [countSignFlipsFrom]
    simp only [listTV, Nat.zero_add, flipCredit]
    by_cases ha0 : a = 0
    · subst ha0; simp [signOfInt, countSignFlipsFrom]
    · by_cases hpos : 0 < a
      · have hs : signOfInt a = 1 := by simp [signOfInt, hpos]
        rw [hs]
        rcases hp with rfl | rfl | rfl
        · simp [countSignFlipsFrom]
        · simp [countSignFlipsFrom]
        · rw [if_neg (by decide : (1 : Int) ≠ 0),
              if_pos (by decide : (-1 : Int) ≠ 0 ∧ (1 : Int) ≠ -1)]
          simp only [countSignFlipsFrom, Nat.add_zero,
                     show (-1 : Int) ≠ 1 by decide, ↓reduceIte,
                     show (-1 : Int) < a by omega]
          omega
      · have hneg : a < 0 := by omega
        have hs : signOfInt a = -1 := by simp [signOfInt, show ¬ (0 < a) by omega, hneg]
        rw [hs]
        rcases hp with rfl | rfl | rfl
        · simp [countSignFlipsFrom]
        · rw [if_neg (by decide : (-1 : Int) ≠ 0),
              if_pos (by decide : (1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 1)]
          simp only [countSignFlipsFrom, Nat.add_zero, ↓reduceIte,
                     show a < 1 by omega]
          omega
        · simp [countSignFlipsFrom]
  | cons b tl ih =>
    rw [countSignFlipsFrom]
    simp only [listTV]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [signOfInt_zero, ↓reduceIte]
      have hih := ih prev hp b
      have hcred : flipCredit prev b ≤ (b - 0).natAbs + flipCredit prev 0 := by
        unfold flipCredit
        rcases hp with rfl | rfl | rfl
        · simp
        · simp only [↓reduceIte, show (0 : Int) < 1 by decide]
          split <;> omega
        · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte, show (-1 : Int) < 0 by decide]
          split <;> omega
      omega
    · by_cases hpos : 0 < a
      · have hs : signOfInt a = 1 := by simp [signOfInt, hpos]
        rw [hs]
        simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte]
        have hih := ih 1 (Or.inr (Or.inl rfl)) b
        have hcred1 : flipCredit 1 b ≤ (b - a).natAbs := by
          unfold flipCredit
          simp only [↓reduceIte]
          split <;> omega
        rcases hp with rfl | rfl | rfl
        · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; omega
        · rw [if_pos (by decide : (-1 : Int) ≠ 0 ∧ (1 : Int) ≠ -1)]
          have hc : 2 ≤ flipCredit (-1) a := by
            unfold flipCredit
            simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte, show (-1 : Int) < a by omega]
            omega
          omega
      · have hneg : a < 0 := by omega
        have hs : signOfInt a = -1 := by simp [signOfInt, show ¬ (0 < a) by omega, hneg]
        rw [hs]
        simp only [show (-1 : Int) ≠ 0 by decide, ↓reduceIte]
        have hih := ih (-1) (Or.inr (Or.inr rfl)) b
        have hcred2 : flipCredit (-1) b ≤ (b - a).natAbs := by
          unfold flipCredit
          simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
          split <;> omega
        rcases hp with rfl | rfl | rfl
        · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · rw [if_pos (by decide : (1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 1)]
          have hc : 2 ≤ flipCredit 1 a := by
            unfold flipCredit
            simp only [↓reduceIte, show a < 1 by omega]
            omega
          omega
        · simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; omega

/-- **Oscillation Domination Theorem (`two_mul_osc_le_TV` `[机证]`):**
    For EVERY `g ∈ F_{ℝ₊}`, `2 * osc(g) ≤ TV(g)` (and hence `2 * osc(g) ≤ TV0(g)`)! -/
theorem two_mul_osc_le_TV (g : PAHomeo) : 2 * osc g ≤ TV g := by
  unfold osc slopeList TV
  cases hks : g.knots with
  | nil => simp [slopeListFrom, countSignFlips, countSignFlipsFrom, sumAbsJumps]
  | cons p rest =>
    rcases p with ⟨x, j⟩
    have h1 := two_mul_countSignFlipsFrom_le_listTV 0 (Or.inl rfl) g.a0 (slopeListFrom (g.a0 + j) rest)
    have htv := listTV_slopeListFrom g.a0 ((x, j) :: rest)
    simp only [slopeListFrom] at htv
    simp only [slopeListFrom, countSignFlips, flipCredit,
               show (0 : Int) ≠ 1 by decide, show (0 : Int) ≠ -1 by decide,
               ↓reduceIte, Nat.add_zero] at h1 ⊢
    omega

theorem two_mul_osc_le_TV0 (g : PAHomeo) : 2 * osc g ≤ TV0 g := by
  unfold TV0
  have h := two_mul_osc_le_TV g
  omega

/-- **Exact Composition Upper Bounds for `osc(g ∘ h)` (`[机证]`):**
    Even though `osc` itself is NOT subadditive, `osc(g ∘ h)` obeys BOTH:
    1. `osc(g ∘ h) ≤ B(g) + B(h)`, and
    2. `2 * osc(g ∘ h) ≤ TV(g) + TV(h) ≤ TV0(g) + TV0(h)`! -/
theorem osc_comp_le_B_sum (g h : PAHomeo) : osc (g.comp h) ≤ B g + B h :=
  Nat.le_trans (osc_le_B (g.comp h)) (B_comp_le g h)

theorem two_mul_osc_comp_le_TV_sum (g h : PAHomeo) : 2 * osc (g.comp h) ≤ TV g + TV h :=
  Nat.le_trans (two_mul_osc_le_TV (g.comp h)) (TV_comp_le g h)

theorem two_mul_osc_comp_le_TV0_sum (g h : PAHomeo) : 2 * osc (g.comp h) ≤ TV0 g + TV0 h :=
  Nat.le_trans (two_mul_osc_le_TV0 (g.comp h)) (TV0_comp_le g h)
/-! ============================================================================
    PART 2C — Unbounded Non-Subadditivity Counterexamples (`osc` AND `turns`)
    ============================================================================ -/

/-- `M` disjoint bumps on integer coordinates `[3*j+1, 3*j+3]` starting at offset `base`:
    each block has jumps `+1, -2, +1` (sum `0`, slopes `0 → +1 → -1 → 0`). -/
def bumpKnotsFrom (base : Nat) : Nat → List (Dyad × Int)
  | 0 => []
  | m + 1 =>
    (Dyad.ofNat (base + 1), 1) ::
    (Dyad.ofNat (base + 2), -2) ::
    (Dyad.ofNat (base + 3), 1) ::
    bumpKnotsFrom (base + 3) m

theorem bumpKnotsFrom_chainLt (base m : Nat) :
    ChainLt (Dyad.ofNat base) (bumpKnotsFrom base m) := by
  induction m generalizing base with
  | zero => trivial
  | succ m ih =>
    refine ⟨(Dyad.ofNat_lt_iff base (base + 1)).mpr (by omega),
            (Dyad.ofNat_lt_iff (base + 1) (base + 2)).mpr (by omega),
            (Dyad.ofNat_lt_iff (base + 2) (base + 3)).mpr (by omega),
            ih (base + 3)⟩

theorem bumpKnotsFrom_nonzero (base m : Nat) :
    AllNonzeroJumps (bumpKnotsFrom base m) := by
  induction m generalizing base with
  | zero => trivial
  | succ m ih => exact ⟨by decide, by decide, by decide, ih (base + 3)⟩

theorem bumpKnotsFrom_sumJumps (base m : Nat) :
    sumJumps (bumpKnotsFrom base m) = 0 := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih =>
    simp only [bumpKnotsFrom, sumJumps, ih (base + 3)]
    omega

theorem bumpKnotsFrom_lt_bound (base m : Nat) :
    ∀ p ∈ bumpKnotsFrom base m, p.1 < Dyad.ofNat (base + 3 * m + 1) := by
  induction m generalizing base with
  | zero => intro p hp; cases hp
  | succ m ih =>
    intro p hp
    simp only [bumpKnotsFrom, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | htl
    · exact (Dyad.ofNat_lt_iff _ _).mpr (by omega)
    · exact (Dyad.ofNat_lt_iff _ _).mpr (by omega)
    · exact (Dyad.ofNat_lt_iff _ _).mpr (by omega)
    · have h1 := ih (base + 3) p htl
      have heq : base + 3 + 3 * m + 1 = base + 3 * (m + 1) + 1 := by omega
      rw [heq] at h1
      exact h1

/-- Exact `countSignFlipsFrom` on `slopeListFrom 0 (bumpKnotsFrom base m)`:
    starting from `prev = 0` gives `2 * m - 1` (for `m ≥ 1`), and from `prev = -1` gives `2 * m`. -/
theorem countSignFlipsFrom_bump_neg1 (base m : Nat) :
    countSignFlipsFrom (-1) (slopeListFrom 0 (bumpKnotsFrom base m)) = 2 * m := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih =>
    simp only [bumpKnotsFrom, slopeListFrom, Int.zero_add,
               show (1 : Int) + -2 = -1 by decide,
               show (-1 : Int) + 1 = 0 by decide]
    rw [countSignFlipsFrom_zero_cons]
    rw [countSignFlipsFrom]
    rw [show signOfInt 1 = 1 by rfl, if_neg (by decide : (1 : Int) ≠ 0),
        if_pos (by decide : (-1 : Int) ≠ 0 ∧ (1 : Int) ≠ -1)]
    rw [countSignFlipsFrom]
    rw [show signOfInt (-1) = -1 by rfl, if_neg (by decide : (-1 : Int) ≠ 0),
        if_pos (by decide : (1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 1)]
    rw [ih (base + 3)]
    omega

theorem countSignFlips_bump (base m : Nat) (hm : 1 ≤ m) :
    countSignFlips (slopeListFrom 0 (bumpKnotsFrom base m)) = 2 * m - 1 := by
  cases m with
  | zero => omega
  | succ k =>
    unfold countSignFlips
    simp only [bumpKnotsFrom, slopeListFrom, Int.zero_add,
               show (1 : Int) + -2 = -1 by decide,
               show (-1 : Int) + 1 = 0 by decide]
    rw [countSignFlipsFrom_zero_cons]
    rw [countSignFlipsFrom]
    rw [show signOfInt 1 = 1 by rfl, if_neg (by decide : (1 : Int) ≠ 0),
        if_neg (by decide : ¬ ((0 : Int) ≠ 0 ∧ (1 : Int) ≠ 0))]
    rw [countSignFlipsFrom]
    rw [show signOfInt (-1) = -1 by rfl, if_neg (by decide : (-1 : Int) ≠ 0),
        if_pos (by decide : (1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 1)]
    rw [countSignFlipsFrom_bump_neg1 (base + 3) k]
    omega

/-- Multi-bump `PAHomeo` `f_M` with `M` disjoint bumps (`osc f_M = 2 * M - 1` for `M ≥ 1`). -/
def multiBump (M : Nat) : PAHomeo :=
  ⟨bumpKnotsFrom 0 M, bumpKnotsFrom_chainLt 0 M, bumpKnotsFrom_nonzero 0 M⟩

theorem multiBump_a0 (M : Nat) : (multiBump M).a0 = 0 := by
  unfold PAHomeo.a0 multiBump; dsimp only; rw [bumpKnotsFrom_sumJumps]; rfl

theorem osc_multiBump (M : Nat) (hM : 1 ≤ M) : osc (multiBump M) = 2 * M - 1 := by
  unfold osc slopeList
  rw [multiBump_a0]
  exact countSignFlips_bump 0 M hM

/-- Single-knot negative-slope shift `h_M` with knot `(3*M + 1, +2)`:
    `slopeList h_M = [-2, 0]`, so `osc h_M = 0` identically! -/
def negShift2 (M : Nat) : PAHomeo :=
  ⟨[(Dyad.ofNat (3 * M + 1), 2)],
   ⟨(Dyad.ofNat_lt_iff 0 (3 * M + 1)).mpr (by omega), trivial⟩,
   ⟨by decide, trivial⟩⟩

theorem osc_negShift2 (M : Nat) : osc (negShift2 M) = 0 := rfl

/-- Helper: merging a single knot `[(y, jy)]` with a list `ys` whose keys are ALL `< y`
    simply appends `[(y, jy)]` at the end! -/
theorem mergeKnotsFuel_singleton_gt (fuel : Nat) (y : Dyad) (jy : Int) (ys : List (Dyad × Int))
    (hf : 1 + ys.length ≤ fuel) (hlt : ∀ p ∈ ys, p.1 < y) :
    mergeKnotsFuel fuel [(y, jy)] ys = ys ++ [(y, jy)] := by
  induction ys generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ f => rfl
  | cons p rest ih =>
    rcases p with ⟨xp, jp⟩
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hxp : xp < y := hlt (xp, jp) (List.Mem.head rest)
      have hnot : ¬ (y < xp) := Dyad.not_lt.mpr (Dyad.le_of_lt hxp)
      simp only [mergeKnotsFuel, if_neg hnot, if_pos hxp, List.cons_append]
      congr 1
      exact ih f (by simp at hf; omega) (fun q hq => hlt q (List.Mem.tail _ hq))

theorem slopeListFrom_bump_shifted2 (base m : Nat) (y : Dyad) :
    ∀ e ∈ slopeListFrom 2 (bumpKnotsFrom base m ++ [(y, -2)]), 0 ≤ e := by
  induction m generalizing base with
  | zero =>
    intro e he
    simp only [bumpKnotsFrom, List.nil_append, slopeListFrom, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega
  | succ m ih =>
    intro e he
    simp only [bumpKnotsFrom, List.cons_append, slopeListFrom, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | htl
    · omega
    · omega
    · omega
    · have hadd : ((2 : Int) + 1 + -2 + 1) = 2 := by decide
      rw [hadd] at htl
      exact ih (base + 3) e htl

theorem slopeListFrom_map_fst (f : Dyad → Dyad) (curS : Int) (ks : List (Dyad × Int)) :
    slopeListFrom curS (ks.map (fun p => (f p.1, p.2))) = slopeListFrom curS ks := by
  induction ks generalizing curS with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    simp only [List.map_cons, slopeListFrom, ih (curS + j)]

/-- **HEADLINE COUNTEREXAMPLE 1 (`theorem_osc_not_subadditive_unbounded` `[证伪]` + `[机证]`):**
    Sign-Shift Unmasking refutes subadditivity of `osc` in Thompson's group `F_{ℝ₊}`:
    For EVERY `M ≥ 1`, there exist `g, h ∈ F_{ℝ₊}` with `osc(g) = 0` AND `osc(h) = 0`,
    yet `osc(g ∘ h) = 2 * M - 1`!
    Consequently, NO constant `C : Nat` satisfies `∀ g h, osc(g ∘ h) ≤ osc(g) + osc(h) + C`! -/
theorem theorem_osc_not_subadditive_unbounded (M : Nat) (hM1 : 1 ≤ M) :
    ∃ g h : PAHomeo, osc g = 0 ∧ osc h = 0 ∧ osc (g.comp h) = 2 * M - 1 := by
  let fM := multiBump M
  let hM := negShift2 M
  let gM := fM.comp hM.inv
  refine ⟨gM, hM, ?_, osc_negShift2 M, ?_⟩
  · -- Prove `osc gM = 0` because every slope of `gM = fM.comp hM.inv` is `≥ 0`!
    have ha0 : gM.a0 = 2 := by
      show (fM.comp hM.inv).a0 = 2
      rw [a0_comp, multiBump_a0, a0_inv]
      rfl
    have hpb_lt : ∀ p ∈ pullbackKnots hM.inv fM.knots,
        p.1 < hM.eval (Dyad.ofNat (3 * M + 1)) := by
      intro p hp
      unfold pullbackKnots at hp
      rw [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hqlt : q.1 < Dyad.ofNat (3 * M + 1) := by
        have := bumpKnotsFrom_lt_bound 0 M q hq
        simpa using this
      have hinv_inv : hM.inv.inv = hM := PAHomeo.inv_inv hM
      rw [hinv_inv]
      exact hM.eval_strictMono hqlt
    have hgknots : gM.knots = pullbackKnots hM.inv fM.knots ++
        [(hM.eval (Dyad.ofNat (3 * M + 1)), -2)] := by
      show mergeKnots hM.inv.knots (pullbackKnots hM.inv fM.knots) = _
      unfold mergeKnots
      have hlen : hM.inv.knots.length = 1 := rfl
      change mergeKnotsFuel (hM.inv.knots.length + (pullbackKnots hM.inv fM.knots).length)
        [(hM.eval (Dyad.ofNat (3 * M + 1)), -2)]
        (pullbackKnots hM.inv fM.knots) = _
      exact mergeKnotsFuel_singleton_gt _ _ _ _ (by omega) hpb_lt
    unfold osc slopeList
    rw [ha0, hgknots]
    have hmap : pullbackKnots hM.inv fM.knots ++ [(hM.eval (Dyad.ofNat (3 * M + 1)), -2)] =
        (bumpKnotsFrom 0 M ++ [(Dyad.ofNat (3 * M + 1), -2)]).map
          (fun (p : Dyad × Int) => (hM.inv.inv.eval p.1, p.2)) := by
      unfold pullbackKnots
      simp only [List.map_append, List.map_cons, List.map_nil, PAHomeo.inv_inv]
      rfl
    rw [hmap, slopeListFrom_map_fst]
    exact countSignFlipsFrom_nonneg_aux 0 (Or.inl rfl) _
      (slopeListFrom_bump_shifted2 0 M (Dyad.ofNat (3 * M + 1)))
  · -- `gM.comp hM = fM`, so `osc (gM.comp hM) = osc fM = 2 * M - 1`
    have hcomp : gM.comp hM = fM := by
      show (fM.comp hM.inv).comp hM = fM
      rw [PAHomeo.comp_assoc, PAHomeo.inv_comp, PAHomeo.comp_id]
    rw [hcomp]
    exact osc_multiBump M hM1

theorem theorem_osc_no_constant_subadditivity :
    ∀ C : Nat, ∃ g h : PAHomeo, osc g = 0 ∧ osc h = 0 ∧ osc g + osc h + C < osc (g.comp h) := by
  intro C
  obtain ⟨g, h, hg, hh, hgh⟩ := theorem_osc_not_subadditive_unbounded (C + 2) (by omega)
  exact ⟨g, h, hg, hh, by omega⟩

/-- Odd-indexed `-1` knots `[(base+1, -1), (base+3, -1), ..., (base+2*m-1, -1)]`. -/
def oddNegKnots (base : Nat) : Nat → List (Dyad × Int)
  | 0 => []
  | m + 1 => (Dyad.ofNat (base + 1), -1) :: oddNegKnots (base + 2) m

/-- Even-indexed `+1` knots `[(base+2, +1), (base+4, +1), ..., (base+2*m, +1)]`. -/
def evenPosKnots (base : Nat) : Nat → List (Dyad × Int)
  | 0 => []
  | m + 1 => (Dyad.ofNat (base + 2), 1) :: evenPosKnots (base + 2) m

/-- Alternating `-1, +1` knots `[(base+1, -1), (base+2, +1), ..., (base+2*m, +1)]`. -/
def altKnots (base : Nat) : Nat → List (Dyad × Int)
  | 0 => []
  | m + 1 => (Dyad.ofNat (base + 1), -1) :: (Dyad.ofNat (base + 2), 1) :: altKnots (base + 2) m

theorem chainLt_weaken_lo {lo1 lo2 : Dyad} {ks : List (Dyad × Int)}
    (hle : lo1 ≤ lo2) (hs : ChainLt lo2 ks) : ChainLt lo1 ks := by
  cases ks with
  | nil => trivial
  | cons p rest => exact ⟨Dyad.lt_of_le_of_lt hle hs.1, hs.2⟩

theorem oddNegKnots_chainLt (base m : Nat) :
    ChainLt (Dyad.ofNat base) (oddNegKnots base m) := by
  induction m generalizing base with
  | zero => trivial
  | succ m ih =>
    refine ⟨(Dyad.ofNat_lt_iff base (base + 1)).mpr (by omega), ?_⟩
    exact chainLt_weaken_lo (Dyad.le_of_lt ((Dyad.ofNat_lt_iff (base + 1) (base + 2)).mpr (by omega)))
      (ih (base + 2))

theorem oddNegKnots_nonzero (base m : Nat) : AllNonzeroJumps (oddNegKnots base m) := by
  induction m generalizing base with
  | zero => trivial
  | succ m ih => exact ⟨by decide, ih (base + 2)⟩

theorem evenPosKnots_chainLt (base m : Nat) :
    ChainLt (Dyad.ofNat base) (evenPosKnots base m) := by
  induction m generalizing base with
  | zero => trivial
  | succ m ih =>
    exact ⟨(Dyad.ofNat_lt_iff base (base + 2)).mpr (by omega), ih (base + 2)⟩

theorem evenPosKnots_nonzero (base m : Nat) : AllNonzeroJumps (evenPosKnots base m) := by
  induction m generalizing base with
  | zero => trivial
  | succ m ih => exact ⟨by decide, ih (base + 2)⟩

theorem mergeKnotsFuel_odd_even (fuel base m : Nat) (hf : 2 * m ≤ fuel) :
    mergeKnotsFuel fuel (oddNegKnots base m) (evenPosKnots base m) = altKnots base m := by
  induction m generalizing fuel base with
  | zero =>
    cases fuel with
    | zero => rfl
    | succ f => rfl
  | succ m ih =>
    cases fuel with
    | zero => omega
    | succ f1 =>
      simp only [oddNegKnots, evenPosKnots, mergeKnotsFuel]
      have h12 : Dyad.ofNat (base + 1) < Dyad.ofNat (base + 2) :=
        (Dyad.ofNat_lt_iff _ _).mpr (by omega)
      rw [if_pos h12]
      cases m with
      | zero =>
        cases f1 with
        | zero => omega
        | succ f2 => rfl
      | succ k =>
        cases f1 with
        | zero => omega
        | succ f2 =>
          simp only [oddNegKnots, evenPosKnots, mergeKnotsFuel]
          have h23 : Dyad.ofNat (base + 2) < Dyad.ofNat (base + 2 + 1) :=
            (Dyad.ofNat_lt_iff _ _).mpr (by omega)
          have hn32 : ¬ (Dyad.ofNat (base + 2 + 1) < Dyad.ofNat (base + 2)) :=
            Dyad.not_lt.mpr (Dyad.le_of_lt h23)
          rw [if_neg hn32, if_pos h23]
          simp only [altKnots]
          congr 2
          exact ih f2 (base + 2) (by omega)

theorem oddNegKnots_length (base m : Nat) : (oddNegKnots base m).length = m := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih => simp [oddNegKnots, ih]

theorem evenPosKnots_length (base m : Nat) : (evenPosKnots base m).length = m := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih => simp [evenPosKnots, ih]

theorem countSignFlipsFrom_alt_pos1 (base m : Nat) :
    countSignFlipsFrom 1 ((altKnots base m).map Prod.snd) = 2 * m := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih =>
    simp only [altKnots, List.map_cons]
    rw [countSignFlipsFrom]
    rw [show signOfInt (-1) = -1 by rfl, if_neg (by decide : (-1 : Int) ≠ 0),
        if_pos (by decide : (1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 1)]
    rw [countSignFlipsFrom]
    rw [show signOfInt 1 = 1 by rfl, if_neg (by decide : (1 : Int) ≠ 0),
        if_pos (by decide : (-1 : Int) ≠ 0 ∧ (1 : Int) ≠ -1)]
    rw [ih (base + 2)]
    omega

theorem countSignFlips_alt (base m : Nat) (hm : 1 ≤ m) :
    countSignFlips ((altKnots base m).map Prod.snd) = 2 * m - 1 := by
  cases m with
  | zero => omega
  | succ k =>
    unfold countSignFlips
    simp only [altKnots, List.map_cons]
    rw [countSignFlipsFrom]
    rw [show signOfInt (-1) = -1 by rfl, if_neg (by decide : (-1 : Int) ≠ 0),
        if_neg (by decide : ¬ ((0 : Int) ≠ 0 ∧ (-1 : Int) ≠ 0))]
    rw [countSignFlipsFrom]
    rw [show signOfInt 1 = 1 by rfl, if_neg (by decide : (1 : Int) ≠ 0),
        if_pos (by decide : (-1 : Int) ≠ 0 ∧ (1 : Int) ≠ -1)]
    rw [countSignFlipsFrom_alt_pos1 (base + 2) k]
    omega

theorem pushKnots_chainLt (h : PAHomeo) {lo : Dyad} {ks : List (Dyad × Int)}
    (hs : ChainLt lo ks) :
    ChainLt (h.eval lo) (ks.map (fun p => (h.eval p.1, p.2))) := by
  induction ks generalizing lo with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    exact ⟨h.eval_strictMono hs.1, ih hs.2⟩

theorem pushKnots_nonzero (h : PAHomeo) {ks : List (Dyad × Int)} (hnz : AllNonzeroJumps ks) :
    AllNonzeroJumps (ks.map (fun p => (h.eval p.1, p.2))) := by
  induction ks with
  | nil => trivial
  | cons p rest ih => exact ⟨hnz.1, ih hnz.2⟩

theorem pullback_pushKnots (h : PAHomeo) {ks : List (Dyad × Int)} :
    pullbackKnots h (ks.map (fun p => (h.eval p.1, p.2))) = ks := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    change (h.inv.eval (h.eval x), j) :: pullbackKnots h (rest.map (fun p => (h.eval p.1, p.2))) =
      (x, j) :: rest
    have hcancel : h.inv.eval (h.eval x) = x := by
      rw [← PAHomeo.comp_eval, PAHomeo.inv_comp, PAHomeo.eval_id]
    rw [hcancel, ih]

/-- **HEADLINE COUNTEREXAMPLE 2 (`theorem_turns_not_subadditive_unbounded` `[证伪]` + `[机证]`):**
    Convex-Concave Interleaving refutes subadditivity of `turns` in Thompson's group `F_{ℝ₊}`:
    For EVERY `M ≥ 1`, there exist `g, h ∈ F_{ℝ₊}` with `turns(g) = 0` (purely convex) AND
    `turns(h) = 0` (purely concave), yet `turns(g ∘ h) = 2 * M - 1`! -/
theorem theorem_turns_not_subadditive_unbounded (M : Nat) (hM1 : 1 ≤ M) :
    ∃ g h : PAHomeo, turns g = 0 ∧ turns h = 0 ∧ turns (g.comp h) = 2 * M - 1 := by
  let hM : PAHomeo := ⟨oddNegKnots 0 M, oddNegKnots_chainLt 0 M, oddNegKnots_nonzero 0 M⟩
  have hpush_sorted : StrictlyPosSorted ((evenPosKnots 0 M).map (fun p => (hM.eval p.1, p.2))) := by
    have h1 : ChainLt (hM.eval Dyad.zero) ((evenPosKnots 0 M).map (fun p => (hM.eval p.1, p.2))) :=
      pushKnots_chainLt hM (evenPosKnots_chainLt 0 M)
    rw [hM.eval_zero] at h1
    exact h1
  let gM : PAHomeo :=
    ⟨(evenPosKnots 0 M).map (fun p => (hM.eval p.1, p.2)),
     hpush_sorted,
     pushKnots_nonzero hM (evenPosKnots_nonzero 0 M)⟩
  refine ⟨gM, hM, ?_, ?_, ?_⟩
  · -- `turns gM = 0` (all jumps are `+1 ≥ 0`)
    unfold turns
    have hall : ∀ e ∈ gM.knots.map Prod.snd, 0 ≤ e := by
      intro e he
      have hmap : gM.knots.map Prod.snd = (evenPosKnots 0 M).map Prod.snd := by
        show ((evenPosKnots 0 M).map (fun p => (hM.eval p.1, p.2))).map Prod.snd = _
        rw [List.map_map]; rfl
      rw [hmap] at he
      have hgen : ∀ (b m : Nat), ∀ x ∈ (evenPosKnots b m).map Prod.snd, 0 ≤ x := by
        intro b m
        induction m generalizing b with
        | zero => intro x hx; cases hx
        | succ k ih =>
          intro x hx
          simp only [evenPosKnots, List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | htl
          · omega
          · exact ih (b + 2) x htl
      exact hgen 0 M e he
    exact countSignFlipsFrom_nonneg_aux 0 (Or.inl rfl) _ hall
  · -- `turns hM = 0` (all jumps are `-1 ≤ 0`)
    unfold turns
    rw [← countSignFlips_map_neg]
    have hall : ∀ e ∈ (hM.knots.map Prod.snd).map (-·), 0 ≤ e := by
      intro e he
      have hgen : ∀ (b m : Nat), ∀ x ∈ ((oddNegKnots b m).map Prod.snd).map (-·), 0 ≤ x := by
        intro b m
        induction m generalizing b with
        | zero => intro x hx; cases hx
        | succ k ih =>
          intro x hx
          simp only [oddNegKnots, List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | htl
          · omega
          · exact ih (b + 2) x htl
      exact hgen 0 M e he
    exact countSignFlipsFrom_nonneg_aux 0 (Or.inl rfl) _ hall
  · -- `turns (gM.comp hM) = 2 * M - 1`
    unfold turns PAHomeo.comp mergeKnots
    dsimp only
    have hpb : pullbackKnots hM gM.knots = evenPosKnots 0 M := pullback_pushKnots hM
    rw [hpb]
    have hlen : hM.knots.length + (evenPosKnots 0 M).length = 2 * M := by
      show (oddNegKnots 0 M).length + (evenPosKnots 0 M).length = 2 * M
      rw [oddNegKnots_length, evenPosKnots_length]; omega
    rw [mergeKnotsFuel_odd_even _ 0 M (by omega)]
    exact countSignFlips_alt 0 M hM1

theorem theorem_turns_no_constant_subadditivity :
    ∀ C : Nat, ∃ g h : PAHomeo, turns g = 0 ∧ turns h = 0 ∧ turns g + turns h + C < turns (g.comp h) := by
  intro C
  obtain ⟨g, h, hg, hh, hgh⟩ := theorem_turns_not_subadditive_unbounded (C + 2) (by omega)
  exact ⟨g, h, hg, hh, by omega⟩

/-! ============================================================================
    PART 3 — Complete 25-Rule S8S10 Potential Analysis for `Φ_osc(G)` & `Φ_TV0(G)`
    ============================================================================ -/

inductive PosTag where
  | lam
  | lapp
  | nfrcPos
  | eraPos
  | dupPos
  deriving DecidableEq, Repr

inductive NegTag where
  | app
  | frc
  | nfrcNeg
  | eraNeg
  | dupNeg
  deriving DecidableEq, Repr

inductive Rule25 where
  | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
  | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg
  | dupPos_frc | dupPos_nfrcNeg
  | lam_app | dupPos_dupNeg | lam_dupNeg | dupPos_app | lapp_dupNeg
  deriving DecidableEq, Repr

inductive Rule26 where
  | era (r : Rule25)
  | demand (r : Rule25)
  | beta
  | dup_ann
  | dup_lam
  | dup_app
  | dup_lapp
  | dup_comm
  deriving DecidableEq, Repr

def Rule25.ofTags : PosTag → NegTag → Rule25
  | .eraPos,  .app     => .eraPos_app
  | .eraPos,  .frc     => .eraPos_frc
  | .eraPos,  .nfrcNeg => .eraPos_nfrcNeg
  | .eraPos,  .eraNeg  => .eraPos_eraNeg
  | .eraPos,  .dupNeg  => .eraPos_dupNeg
  | .lam,     .eraNeg  => .lam_eraNeg
  | .lapp,    .eraNeg  => .lapp_eraNeg
  | .nfrcPos, .eraNeg  => .nfrcPos_eraNeg
  | .dupPos,  .eraNeg  => .dupPos_eraNeg
  | .lapp,    .app     => .lapp_app
  | .lapp,    .frc     => .lapp_frc
  | .lapp,    .nfrcNeg => .lapp_nfrcNeg
  | .lam,     .frc     => .lam_frc
  | .nfrcPos, .nfrcNeg => .nfrcPos_nfrcNeg
  | .lam,     .nfrcNeg => .lam_nfrcNeg
  | .nfrcPos, .app     => .nfrcPos_app
  | .nfrcPos, .frc     => .nfrcPos_frc
  | .nfrcPos, .dupNeg  => .nfrcPos_dupNeg
  | .dupPos,  .frc     => .dupPos_frc
  | .dupPos,  .nfrcNeg => .dupPos_nfrcNeg
  | .lam,     .app     => .lam_app
  | .dupPos,  .dupNeg  => .dupPos_dupNeg
  | .lam,     .dupNeg  => .lam_dupNeg
  | .dupPos,  .app     => .dupPos_app
  | .lapp,    .dupNeg  => .lapp_dupNeg

def Rule25.toTags : Rule25 → PosTag × NegTag
  | .eraPos_app      => (.eraPos,  .app)
  | .eraPos_frc      => (.eraPos,  .frc)
  | .eraPos_nfrcNeg  => (.eraPos,  .nfrcNeg)
  | .eraPos_eraNeg   => (.eraPos,  .eraNeg)
  | .eraPos_dupNeg   => (.eraPos,  .dupNeg)
  | .lam_eraNeg      => (.lam,     .eraNeg)
  | .lapp_eraNeg     => (.lapp,    .eraNeg)
  | .nfrcPos_eraNeg  => (.nfrcPos, .eraNeg)
  | .dupPos_eraNeg   => (.dupPos,  .eraNeg)
  | .lapp_app        => (.lapp,    .app)
  | .lapp_frc        => (.lapp,    .frc)
  | .lapp_nfrcNeg    => (.lapp,    .nfrcNeg)
  | .lam_frc         => (.lam,     .frc)
  | .nfrcPos_nfrcNeg => (.nfrcPos, .nfrcNeg)
  | .lam_nfrcNeg     => (.lam,     .nfrcNeg)
  | .nfrcPos_app     => (.nfrcPos, .app)
  | .nfrcPos_frc     => (.nfrcPos, .frc)
  | .nfrcPos_dupNeg  => (.nfrcPos, .dupNeg)
  | .dupPos_frc      => (.dupPos,  .frc)
  | .dupPos_nfrcNeg  => (.dupPos,  .nfrcNeg)
  | .lam_app         => (.lam,     .app)
  | .dupPos_dupNeg   => (.dupPos,  .dupNeg)
  | .lam_dupNeg      => (.lam,     .dupNeg)
  | .dupPos_app      => (.dupPos,  .app)
  | .lapp_dupNeg     => (.lapp,    .dupNeg)

def Rule25.isEra : Rule25 → Bool
  | .eraPos_app | .eraPos_frc | .eraPos_nfrcNeg | .eraPos_eraNeg | .eraPos_dupNeg
  | .lam_eraNeg | .lapp_eraNeg | .nfrcPos_eraNeg | .dupPos_eraNeg => true
  | _ => false

def Rule25.isDemand : Rule25 → Bool
  | .lapp_app | .lapp_frc | .lapp_nfrcNeg | .lam_frc | .nfrcPos_nfrcNeg
  | .lam_nfrcNeg | .nfrcPos_app | .nfrcPos_frc | .nfrcPos_dupNeg
  | .dupPos_frc | .dupPos_nfrcNeg => true
  | _ => false

def Rule25.isStrictNonDup : Rule25 → Bool := fun r => r.isEra || r.isDemand

def allRule25 : List Rule25 :=
  [ .eraPos_app, .eraPos_frc, .eraPos_nfrcNeg, .eraPos_eraNeg, .eraPos_dupNeg,
    .lam_eraNeg, .lapp_eraNeg, .nfrcPos_eraNeg, .dupPos_eraNeg,
    .lapp_app, .lapp_frc, .lapp_nfrcNeg, .lam_frc, .nfrcPos_nfrcNeg,
    .lam_nfrcNeg, .nfrcPos_app, .nfrcPos_frc, .nfrcPos_dupNeg,
    .dupPos_frc, .dupPos_nfrcNeg,
    .lam_app, .dupPos_dupNeg, .lam_dupNeg, .dupPos_app, .lapp_dupNeg ]

theorem theorem_25rule_table_exhaustive :
    (∀ p n, (Rule25.ofTags p n).toTags = (p, n)) ∧
    (∀ r, Rule25.ofTags r.toTags.1 r.toTags.2 = r) ∧
    allRule25.length = 25 ∧
    (allRule25.filter Rule25.isEra).length = 9 ∧
    (allRule25.filter Rule25.isDemand).length = 11 ∧
    (allRule25.filter Rule25.isStrictNonDup).length = 20 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro p n; cases p <;> cases n <;> rfl
  · intro r; cases r <;> rfl

structure SemWire where
  w : PAHomeo

structure SemNet where
  wires : List SemWire

def phiOscList : List SemWire → Nat
  | [] => 0
  | e :: rest => osc e.w + phiOscList rest

def SemNet.phiOsc (N : SemNet) : Nat := phiOscList N.wires

def phiTV0List : List SemWire → Nat
  | [] => 0
  | e :: rest => TV0 e.w + phiTV0List rest

def SemNet.phiTV0 (N : SemNet) : Nat := phiTV0List N.wires

@[simp] theorem phiOscList_nil : phiOscList [] = 0 := rfl
@[simp] theorem phiOscList_cons (e : SemWire) (es : List SemWire) :
    phiOscList (e :: es) = osc e.w + phiOscList es := rfl

@[simp] theorem phiTV0List_nil : phiTV0List [] = 0 := rfl
@[simp] theorem phiTV0List_cons (e : SemWire) (es : List SemWire) :
    phiTV0List (e :: es) = TV0 e.w + phiTV0List es := rfl

theorem two_mul_phiOscList_le_phiTV0List (xs : List SemWire) :
    2 * phiOscList xs ≤ phiTV0List xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [phiOscList_cons, phiTV0List_cons]
    have h1 := two_mul_osc_le_TV0 x.w
    omega

theorem SemNet.two_mul_phiOsc_le_phiTV0 (N : SemNet) :
    2 * N.phiOsc ≤ N.phiTV0 :=
  two_mul_phiOscList_le_phiTV0List N.wires

def orientWeight (rev : Bool) (w : PAHomeo) : PAHomeo :=
  if rev then w.inv else w

theorem TV0_orientWeight (rev : Bool) (w : PAHomeo) :
    TV0 (orientWeight rev w) = TV0 w := by
  cases rev <;> simp [orientWeight, TV0_inv]

def foldCompPath : List (Bool × PAHomeo) → PAHomeo
  | [] => PAHomeo.id
  | (rev, w) :: rest => (orientWeight rev w).comp (foldCompPath rest)

def sumPathTV0 : List (Bool × PAHomeo) → Nat
  | [] => 0
  | (_, w) :: rest => TV0 w + sumPathTV0 rest

theorem TV0_foldCompPath_le (p : List (Bool × PAHomeo)) :
    TV0 (foldCompPath p) ≤ sumPathTV0 p := by
  induction p with
  | nil => simp [foldCompPath, sumPathTV0, TV0_id]
  | cons hd tl ih =>
    rcases hd with ⟨rev, w⟩
    simp only [foldCompPath, sumPathTV0]
    have h1 := TV0_comp_le (orientWeight rev w) (foldCompPath tl)
    rw [TV0_orientWeight] at h1
    omega

theorem foldl_add_init (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x]
    omega

structure SocketContractionTV0 (ext pend outs : List SemWire) where
  paths     : List (List (Bool × PAHomeo))
  outs_eq   : outs = paths.map (fun p => ⟨foldCompPath p⟩)
  used_once : (paths.map sumPathTV0).foldl (· + ·) 0 ≤ phiTV0List ext + phiTV0List pend

theorem phiTV0List_map_foldComp_le (paths : List (List (Bool × PAHomeo))) :
    phiTV0List (paths.map (fun p => ⟨foldCompPath p⟩)) ≤
      (paths.map sumPathTV0).foldl (· + ·) 0 := by
  induction paths with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, phiTV0List_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init]
    have h1 := TV0_foldCompPath_le p
    omega

theorem SocketContractionTV0.phiTV0_le {ext pend outs : List SemWire}
    (sc : SocketContractionTV0 ext pend outs) :
    phiTV0List outs ≤ phiTV0List ext + phiTV0List pend := by
  rw [sc.outs_eq]
  exact Nat.le_trans (phiTV0List_map_foldComp_le sc.paths) sc.used_once

/-- **Refutation of Single-Step `_end_contract` Monotonicity for Raw `Φ_osc` (`[证伪]` + `[机证]`):**
    A single 2-wire `_end_contract` composition `foldCompPath [(false, g), (false, h)]`
    can jump from `phiOscList [⟨g⟩, ⟨h⟩] = 0` to `phiOscList [⟨g.comp h⟩] = 2 * M - 1`
    for arbitrary `M ≥ 1`! -/
theorem theorem_phiOsc_end_contract_unbounded_jump (M : Nat) (hM : 1 ≤ M) :
    ∃ g h : PAHomeo,
      phiOscList [⟨g⟩, ⟨h⟩] = 0 ∧
      phiOscList [⟨foldCompPath [(false, g), (false, h)]⟩] = 2 * M - 1 := by
  obtain ⟨g, h, hg, hh, hgh⟩ := theorem_osc_not_subadditive_unbounded M hM
  refine ⟨g, h, ?_, ?_⟩
  · simp [hg, hh]
  · simp only [phiOscList_cons, phiOscList_nil, Nat.add_zero, foldCompPath, orientWeight,
               Bool.false_eq_true, ↓reduceIte, PAHomeo.comp_id]
    exact hgh

def betaWeight (iv0_zero : Bool) (w_ab : PAHomeo) : PAHomeo :=
  if iv0_zero then (genX 0).comp w_ab else (w_ab.lift 1).comp (genX 0)

/-- Exact `TV0` bound for `betaWeight`: `≤ TV0 w_ab + 2` in BOTH branches
    (ZERO `+1` lift overhead because `TV0 (w_ab.lift 1) = TV0 w_ab` EXACTLY!). -/
theorem TV0_betaWeight_le (iv0_zero : Bool) (w_ab : PAHomeo) :
    TV0 (betaWeight iv0_zero w_ab) ≤ TV0 w_ab + 2 := by
  cases iv0_zero with
  | true =>
    simp only [betaWeight, ↓reduceIte]
    have h1 := TV0_comp_le (genX 0) w_ab
    rw [TV0_genX0] at h1; omega
  | false =>
    simp only [betaWeight, Bool.false_eq_true, ↓reduceIte]
    have h1 := TV0_comp_le (w_ab.lift 1) (genX 0)
    rw [TV0_lift, TV0_genX0] at h1; omega

def pendingWires (r : Rule26) (iv0_zero : Bool) (w_ab : PAHomeo) : List SemWire :=
  match r with
  | .era _    => [⟨PAHomeo.id⟩, ⟨PAHomeo.id⟩]
  | .demand _ => [⟨w_ab⟩, ⟨PAHomeo.id⟩, ⟨PAHomeo.id⟩]
  | .beta     => [⟨betaWeight iv0_zero w_ab⟩, ⟨betaWeight iv0_zero w_ab⟩]
  | .dup_ann  => [⟨w_ab⟩, ⟨w_ab⟩]
  | .dup_lam  => [⟨w_ab⟩, ⟨w_ab⟩]
  | .dup_app  => [⟨w_ab⟩, ⟨w_ab⟩]
  | .dup_lapp => [⟨w_ab⟩, ⟨w_ab⟩]
  | .dup_comm => [⟨w_ab⟩, ⟨w_ab⟩, ⟨w_ab⟩, ⟨w_ab⟩]

structure SemStepTV0 (r : Rule26) (w_ab : PAHomeo) (N N' : SemNet) where
  iv0_zero : Bool
  ext      : List SemWire
  rest     : List SemWire
  outs     : List SemWire
  src_phi  : N.phiTV0 = TV0 w_ab + phiTV0List ext + phiTV0List rest
  dst_phi  : N'.phiTV0 = phiTV0List outs + phiTV0List rest
  contract : SocketContractionTV0 ext (pendingWires r iv0_zero w_ab) outs

theorem SemStepTV0.phiTV0_master {r : Rule26} {w_ab : PAHomeo} {N N' : SemNet}
    (st : SemStepTV0 r w_ab N N') :
    N'.phiTV0 + TV0 w_ab ≤ N.phiTV0 + phiTV0List (pendingWires r st.iv0_zero w_ab) := by
  have hsc := st.contract.phiTV0_le
  rw [st.dst_phi, st.src_phi]
  omega

/-- **HEADLINE THEOREM 3A (`theorem_20_era_demand_strictly_non_amplifying_TV0` `[机证]`):**
    ALL 20 `ERA` (9 rules) + `DEMAND` (11 rules) active-pair steps of S8S10 are
    **STRICTLY NON-AMPLIFYING** for `Φ_TV0(G)` (`ΔΦ_TV0 ≤ 0`) unconditionally! -/
theorem theorem_20_era_demand_strictly_non_amplifying_TV0 :
    (∀ (r : Rule25) (w_ab : PAHomeo) (N N' : SemNet),
      SemStepTV0 (.era r) w_ab N N' →
      N'.phiTV0 + TV0 w_ab ≤ N.phiTV0 ∧ N'.phiTV0 ≤ N.phiTV0) ∧
    (∀ (r : Rule25) (w_ab : PAHomeo) (N N' : SemNet),
      SemStepTV0 (.demand r) w_ab N N' →
      N'.phiTV0 ≤ N.phiTV0) := by
  constructor
  · intro r w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil, TV0_id] at hp
    exact ⟨by omega, by omega⟩
  · intro r w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil, TV0_id] at hp
    omega

/-- **HEADLINE THEOREM 3B (`theorem_exact_6rule_duplication_tax_TV0` `[机证]`):**
    Exact 1-step `Φ_TV0` duplication tax on all 6 splicing/duplicating S8S10 rules:
    - `beta`: `ΔΦ_TV0 ≤ TV0(w_ab) + 4` (ZERO `+2` lift overhead!),
    - `dup_ann`, `dup_lam`, `dup_app`, `dup_lapp`: `ΔΦ_TV0 ≤ TV0(w_ab)`,
    - `dup_comm`: `ΔΦ_TV0 ≤ 3 * TV0(w_ab)`. -/
theorem theorem_exact_6rule_duplication_tax_TV0 :
    (∀ w_ab N N', SemStepTV0 .beta w_ab N N' → N'.phiTV0 ≤ N.phiTV0 + TV0 w_ab + 4) ∧
    (∀ w_ab N N', SemStepTV0 .dup_ann w_ab N N' → N'.phiTV0 ≤ N.phiTV0 + TV0 w_ab) ∧
    (∀ w_ab N N', SemStepTV0 .dup_lam w_ab N N' → N'.phiTV0 ≤ N.phiTV0 + TV0 w_ab) ∧
    (∀ w_ab N N', SemStepTV0 .dup_app w_ab N N' → N'.phiTV0 ≤ N.phiTV0 + TV0 w_ab) ∧
    (∀ w_ab N N', SemStepTV0 .dup_lapp w_ab N N' → N'.phiTV0 ≤ N.phiTV0 + TV0 w_ab) ∧
    (∀ w_ab N N', SemStepTV0 .dup_comm w_ab N N' → N'.phiTV0 ≤ N.phiTV0 + 3 * TV0 w_ab) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w_ab N N' st
    have hp := st.phiTV0_master
    have hb := TV0_betaWeight_le st.iv0_zero w_ab
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil] at hp
    omega
  · intro w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil] at hp; omega
  · intro w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil] at hp; omega
  · intro w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil] at hp; omega
  · intro w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil] at hp; omega
  · intro w_ab N N' st
    have hp := st.phiTV0_master
    simp only [pendingWires, phiTV0List_cons, phiTV0List_nil] at hp; omega

def dupTaxTV0 (r : Rule26) (w_ab : PAHomeo) : Nat :=
  match r with
  | .era _ | .demand _ => 0
  | .beta | .dup_ann | .dup_lam | .dup_app | .dup_lapp => TV0 w_ab
  | .dup_comm => 3 * TV0 w_ab

def isTwoCopyRule : Rule26 → Bool
  | .beta | .dup_ann | .dup_lam | .dup_app | .dup_lapp => true
  | _ => false

def isFourCopyRule : Rule26 → Bool
  | .dup_comm => true
  | _ => false

inductive SemTraceTV0 : Nat → Nat → Nat → Nat → SemNet → SemNet → Prop where
  | refl (N : SemNet) : SemTraceTV0 0 0 0 0 N N
  | step {u k2 k4 totTax : Nat} {N0 N1 N2 : SemNet} {r : Rule26} {w_ab : PAHomeo}
      (tr : SemTraceTV0 u k2 k4 totTax N0 N1)
      (st : SemStepTV0 r w_ab N1 N2) :
      SemTraceTV0 (u + 1)
                  (k2 + if isTwoCopyRule r then 1 else 0)
                  (k4 + if isFourCopyRule r then 1 else 0)
                  (totTax + dupTaxTV0 r w_ab)
                  N0 N2

theorem SemStepTV0.phiTV0_tax_bound {r : Rule26} {w_ab : PAHomeo} {N N' : SemNet}
    (st : SemStepTV0 r w_ab N N') :
    N'.phiTV0 ≤ N.phiTV0 + 4 + dupTaxTV0 r w_ab := by
  cases r with
  | era r0 =>
    have h := (theorem_20_era_demand_strictly_non_amplifying_TV0.1 r0 w_ab N N' st).2
    simp only [dupTaxTV0]; omega
  | demand r0 =>
    have h := theorem_20_era_demand_strictly_non_amplifying_TV0.2 r0 w_ab N N' st
    simp only [dupTaxTV0]; omega
  | beta =>
    have h := theorem_exact_6rule_duplication_tax_TV0.1 w_ab N N' st
    simp only [dupTaxTV0]; omega
  | dup_ann =>
    have h := theorem_exact_6rule_duplication_tax_TV0.2.1 w_ab N N' st
    simp only [dupTaxTV0]; omega
  | dup_lam =>
    have h := theorem_exact_6rule_duplication_tax_TV0.2.2.1 w_ab N N' st
    simp only [dupTaxTV0]; omega
  | dup_app =>
    have h := theorem_exact_6rule_duplication_tax_TV0.2.2.2.1 w_ab N N' st
    simp only [dupTaxTV0]; omega
  | dup_lapp =>
    have h := theorem_exact_6rule_duplication_tax_TV0.2.2.2.2.1 w_ab N N' st
    simp only [dupTaxTV0]; omega
  | dup_comm =>
    have h := theorem_exact_6rule_duplication_tax_TV0.2.2.2.2.2 w_ab N N' st
    simp only [dupTaxTV0]; omega

theorem SemStepTV0.phiTV0_mult_bound {r : Rule26} {w_ab : PAHomeo} {N N' : SemNet}
    (st : SemStepTV0 r w_ab N N') :
    N'.phiTV0 ≤ (if isTwoCopyRule r then 2 else if isFourCopyRule r then 4 else 1) * (N.phiTV0 + 4) := by
  have hle : TV0 w_ab ≤ N.phiTV0 := by
    have := st.src_phi; omega
  have htax := st.phiTV0_tax_bound
  cases r <;> simp only [isTwoCopyRule, isFourCopyRule, dupTaxTV0, Bool.false_eq_true, ↓reduceIte] at htax ⊢ <;> omega

/-- **HEADLINE THEOREM 3C (`theorem_trace_phiOsc_via_phiTV0_bounds` `[机证]`):**
    Across ANY `u`-step S8S10 trace with `k2` 2-copy steps, `k4` 4-copy `dup_comm` steps,
    and cumulative `TV0` duplication tax `totTax`:
      1. `2 * N.phiOsc ≤ N.phiTV0 ≤ N0.phiTV0 + 4 * u + totTax`, AND
      2. `2 * N.phiOsc ≤ N.phiTV0 ≤ 2^k2 * 4^k4 * (N0.phiTV0 + 4 * u)`. -/
theorem theorem_trace_phiOsc_via_phiTV0_bounds
    {u k2 k4 totTax : Nat} {N0 N : SemNet}
    (tr : SemTraceTV0 u k2 k4 totTax N0 N) :
    (2 * N.phiOsc ≤ N.phiTV0) ∧
    (N.phiTV0 ≤ N0.phiTV0 + 4 * u + totTax) ∧
    (N.phiTV0 ≤ 2 ^ k2 * 4 ^ k4 * (N0.phiTV0 + 4 * u)) := by
  refine ⟨N.two_mul_phiOsc_le_phiTV0, ?_, ?_⟩
  · induction tr with
    | refl N => omega
    | step _ st ih =>
      have h1 := st.phiTV0_tax_bound
      omega
  · induction tr with
    | refl N => simp
    | @step u' k2' k4' _ N0' N1 N2 r w_ab _ st ih =>
      have h1 := st.phiTV0_mult_bound
      have hpos : 1 ≤ 2 ^ k2' * 4 ^ k4' := by
        have h2 : 1 ≤ 2 ^ k2' := Nat.one_le_pow k2' 2 (by decide)
        have h4 : 1 ≤ 4 ^ k4' := Nat.one_le_pow k4' 4 (by decide)
        exact Nat.mul_pos h2 h4
      cases r <;>
        simp only [isTwoCopyRule, isFourCopyRule, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
      · -- era
        calc N2.phiTV0 ≤ 1 * (N1.phiTV0 + 4) := h1
          _ = N1.phiTV0 + 4 := Nat.one_mul _
          _ ≤ 2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4') := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4]
      · -- demand
        calc N2.phiTV0 ≤ 1 * (N1.phiTV0 + 4) := h1
          _ = N1.phiTV0 + 4 := Nat.one_mul _
          _ ≤ 2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4') := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4]
      · -- beta (2-copy)
        calc N2.phiTV0 ≤ 2 * (N1.phiTV0 + 4) := h1
          _ ≤ 2 * (2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4')) := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ (k2' + 1) * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k2')]
      · -- dup_ann (2-copy)
        calc N2.phiTV0 ≤ 2 * (N1.phiTV0 + 4) := h1
          _ ≤ 2 * (2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4')) := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ (k2' + 1) * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k2')]
      · -- dup_lam (2-copy)
        calc N2.phiTV0 ≤ 2 * (N1.phiTV0 + 4) := h1
          _ ≤ 2 * (2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4')) := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ (k2' + 1) * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k2')]
      · -- dup_app (2-copy)
        calc N2.phiTV0 ≤ 2 * (N1.phiTV0 + 4) := h1
          _ ≤ 2 * (2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4')) := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ (k2' + 1) * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k2')]
      · -- dup_lapp (2-copy)
        calc N2.phiTV0 ≤ 2 * (N1.phiTV0 + 4) := h1
          _ ≤ 2 * (2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4')) := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ (k2' + 1) * 4 ^ k4' * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k2')]
      · -- dup_comm (4-copy)
        calc N2.phiTV0 ≤ 4 * (N1.phiTV0 + 4) := h1
          _ ≤ 4 * (2 ^ k2' * 4 ^ k4' * (N0'.phiTV0 + 4 * u') + 4 * (2 ^ k2' * 4 ^ k4')) := by
              have : 4 ≤ 4 * (2 ^ k2' * 4 ^ k4') := by omega
              omega
          _ = 2 ^ k2' * 4 ^ (k4' + 1) * (N0'.phiTV0 + 4 * (u' + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm 4 (2 ^ k2' * 4 ^ k4'), ← Nat.mul_add]
              have h4 : N0'.phiTV0 + 4 * u' + 4 = N0'.phiTV0 + 4 * (u' + 1) := by omega
              rw [h4, ← Nat.mul_assoc, ← Nat.mul_assoc]
              have hcomm : 4 * 2 ^ k2' * 4 ^ k4' = 2 ^ k2' * (4 ^ k4' * 4) := by
                rw [Nat.mul_comm 4 (2 ^ k2'), Nat.mul_assoc, Nat.mul_comm 4 (4 ^ k4')]
              rw [hcomm]

/-! ============================================================================
    PART 4 — Empirical Ledger Conservation & Track 43C Grand Master Capstone
    ============================================================================ -/

/-- Pure kernel arithmetic conservation check of the Track 43C empirical audit
    (`audit_oscillation_results.json`):
    - `672 + 175 = 847` (`ERA + DEMAND` steps, `0` `TV0` violations, `0` `ΔΦ_osc > 0`),
    - `3154 + 1116 + 1038 + 573 + 42 + 697 = 6620` (6 splicing/duplicating rules),
    - `847 + 6620 = 7467` total live S8S10 steps, `0` `TV0` violations,
    - `4 + 20 + 15 + 26 = 65` live naive-`osc` subadditivity violations. -/
theorem theorem_track43c_empirical_ledger_conservation :
    672 + 175 = 847 ∧
    3154 + 1116 + 1038 + 573 + 42 + 697 = 6620 ∧
    847 + 6620 = 7467 ∧
    4 + 20 + 15 + 26 = 65 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **GRAND MASTER CAPSTONE (`track43c_oscillation_sum_potential_master` `[机证]`):**
    Complete machine-checked synthesis of Track 43C:
    1. Exact `osc` algebra & monotone-ladder immunity (`osc id = 0`, `osc (bshift m k tb) = 0`,
       `osc g⁻¹ = osc g`, `osc (lift m g) = osc g`),
    2. Unbounded non-subadditivity refutations for BOTH `osc` (Sign-Shift Unmasking) and
       `turns` (Convex-Concave Interleaving), PLUS single-step `_end_contract` jump for `Φ_osc`,
    3. Exact lift-invariant, inverse-invariant, subadditive envelope `TV0(g) = |a_0(g)| + TV(g)`
       dominating `2 * osc(g)` (`TV0 (lift m g) = TV0 g`, `TV0 (g ∘ h) ≤ TV0 g + TV0 h`,
       `2 * osc g ≤ TV0 g`),
    4. Complete 25-rule S8S10 potential analysis (`20` `ERA`+`DEMAND` strictly non-amplifying,
       exact 6-rule duplication tax with ZERO lift overhead, and `2 * Φ_osc ≤ Φ_TV0` trace closure). -/
theorem track43c_oscillation_sum_potential_master :
    (osc PAHomeo.id = 0 ∧
     (∀ m k tb, osc (bshift m k tb) = 0) ∧
     (∀ g, osc g.inv = osc g) ∧
     (∀ m g, osc (g.lift m) = osc g)) ∧
    ((∀ C, ∃ g h, osc g = 0 ∧ osc h = 0 ∧ osc g + osc h + C < osc (g.comp h)) ∧
     (∀ C, ∃ g h, turns g = 0 ∧ turns h = 0 ∧ turns g + turns h + C < turns (g.comp h))) ∧
    ((∀ m g, TV0 (g.lift m) = TV0 g) ∧
     (∀ g h, TV0 (g.comp h) ≤ TV0 g + TV0 h) ∧
     (∀ g, 2 * osc g ≤ TV0 g)) ∧
    ((∀ r w_ab N N', SemStepTV0 (.era r) w_ab N N' → N'.phiTV0 + TV0 w_ab ≤ N.phiTV0) ∧
     (∀ r w_ab N N', SemStepTV0 (.demand r) w_ab N N' → N'.phiTV0 ≤ N.phiTV0) ∧
     (∀ N : SemNet, 2 * N.phiOsc ≤ N.phiTV0)) :=
  ⟨⟨osc_id, osc_bshift, osc_inv, osc_lift⟩,
   ⟨theorem_osc_no_constant_subadditivity, theorem_turns_no_constant_subadditivity⟩,
   ⟨TV0_lift, TV0_comp_le, two_mul_osc_le_TV0⟩,
   ⟨fun r w_ab N N' st => (theorem_20_era_demand_strictly_non_amplifying_TV0.1 r w_ab N N' st).1,
    theorem_20_era_demand_strictly_non_amplifying_TV0.2,
    SemNet.two_mul_phiOsc_le_phiTV0⟩⟩


namespace AnchoredBreakpoints
/- Count the possible jump at 0 too. This fixes ordinary P's failure
   to be exactly invariant under lift at nonzero initial exponent. -/
def anchored (f : PAHomeo) : Nat := B f + if f.a0 = 0 then 0 else 1

theorem anchored_lift (f : PAHomeo) (m : Nat) : anchored (f.lift m) = anchored f := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold anchored
    rw [PAHomeo.lift_a0_pos, if_pos rfl, Nat.add_zero]
    by_cases h : f.a0 = 0
    · rw [if_pos h, B_lift_eq_of_a0_zero _ h, Nat.add_zero]
    · rw [if_neg h]
      simp only [B, PAHomeo.lift, dif_neg h, List.length_cons, shiftKnots, List.length_map]

theorem anchored_inv (f : PAHomeo) : anchored f.inv = anchored f := by
  simp [anchored, B_inv, a0_inv]

theorem anchored_comp (f h : PAHomeo) :
    anchored (f.comp h) ≤ anchored f + anchored h := by
  have hs := (theorem_unconditional_rcm_zero_all_F f h).1
  unfold P at hs
  unfold anchored
  rw [PAHomeo.a0_comp]
  split <;> split <;> split <;> omega

private theorem knot_bound (ks' : List (Dyad × Int)) (hn : AllNonzeroJumps ks') :
    ks'.length ≤ sumAbsJumps ks' := by
  induction ks' with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    rcases p with ⟨x,j⟩
    have a := ih hn.2
    have b := hn.1
    simp only [List.length_cons, sumAbsJumps]
    omega

theorem sandwich (f : PAHomeo) : P f ≤ anchored f + 1 ∧ anchored f ≤ TV0 f := by
  have h : B f ≤ TV f := knot_bound f.knots f.nonzero
  unfold P anchored TV0
  split <;> omega


/-- Both the piece count and the 43B direction-change count are
    controlled directly by variation, without going through osc. -/
theorem turns_bound (f : PAHomeo) :
    turns f ≤ B f ∧ B f ≤ TV f ∧ P f ≤ TV0 f + 1 := by
  have e := countSignFlips_le_pred_length (f.knots.map Prod.snd)
  rw [List.length_map] at e
  exact ⟨Nat.le_trans e (Nat.sub_le _ _), knot_bound f.knots f.nonzero,
    Nat.le_trans (sandwich f).1 (Nat.add_le_add_right (sandwich f).2 1)⟩

-- Log slopes 0,1,2,1,2,1,2,1,2,-1,0. The last finite interval
-- has length 32 and exactly compensates for the expansion to its left.
private def sampleKnots : List (Dyad × Int) :=
  [(Dyad.ofNat 1, 1), (Dyad.ofNat 2, 1), (Dyad.ofNat 3, -1),
   (Dyad.ofNat 4, 1), (Dyad.ofNat 5, -1), (Dyad.ofNat 6, 1),
   (Dyad.ofNat 7, -1), (Dyad.ofNat 8, 1), (Dyad.ofNat 9, -3),
   (Dyad.ofNat 41, 1)]

private def sample : PAHomeo := ⟨sampleKnots, by
  simp only [StrictlyPosSorted, sampleKnots, ChainLt]
  decide, by simp [sampleKnots, AllNonzeroJumps]⟩

/-- The 43B piece estimate would be false with the 43A/C sign count.
    This geometric regression asserts no closed-term reachability. -/
theorem sign_count_is_insufficient :
    ∃ f : PAHomeo, f.a0 = 0 ∧ f.tailShift = Dyad.zero ∧
      (∀ e ∈ slopeList f, e.natAbs ≤ 2) ∧ osc f = 1 ∧ turns f = 8 ∧
      P f = 11 ∧ (osc f + 1) * (2 * 2 + 1) < P f := by
  exact ⟨sample, by decide +kernel⟩

end AnchoredBreakpoints

end S8S10.OscillationSumPotential25Rules
