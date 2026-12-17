/-!
# Track 36M: Tropical Subadditive Strahler Width Algebra

Standalone `Init`-only Lean `4.24.0` formalization (`Candidate 101` / `s8s10-cdd101`,
Division IV — Deep Pure Mathematics) unifying:
- Sprint 35O (`TropicalPiecewiseAffineDuality.lean`: 1D tropical polynomials, Newton-polygon
  corner duality, and `|V(f ∘ g)| ≤ |V(f)| + |V(g)|`),
- Sprint 35B (`BreakpointCocycleAlgebra.lean`: exact 1-cocycle `J_{f ∘ g}(u) = J_f(g(u)) + J_g(u)`
  and exact collision/cancellation breakpoint deficit conservation),
- Sprint 35C (`LadderQuotientCocycle.lean`: affine-invariant geometric ladder atoms `LadTropAtom`
  and exponential collapse of `(x_0 x_2)^{2^m}` from `2^m + 1` raw corners to `O(1)` atoms),
- Sprint 35G (`StaticRzzZeroAndRcaBound.lean`: shared-DAG Strahler rank `StCAS`, quartic
  `DetPolyRAM` at `StCAS ≤ 1`, and `DetQuasiPolyRAM` at `StCAS = O(log u)`).

## Architecture
- **Part 1:** Exact normalized rational field `Q`, exact dyadic powers `Q.pow2`, and constructive
  binary logarithms `log2Nat`, `ceilLog2`.
- **Part 2:** 1D Tropical Polynomials (`TropPoly`), Newton-Polygon Corner-Locus Duality
  (`IsNewtonPoly`, `corners`, `tropDeg`, `tropMult`, exact directional derivatives, and
  `hingesToPoly`), and 1D Tropical Rational Bijections (`TropBij`) with canonical logarithmic
  tropical rational decomposition `logTropRat = (τ_+, τ_-)`, exact constructive inverse `invBij`,
  exact translation-lift `liftBij`, exact composition `compBij`, and exact power `powBij`.
- **Part 3:** **HEADLINE 1 (`theorem_tropical_rcm_zero_unconditional`)**: Exact `35B` Breakpoint
  Deficit Conservation (`B_trop(f ∘ g) + collisionCount + cancelCount = B_trop(f) + B_trop(g)`)
  and **Unconditional Tropical Subadditivity (`R_cm_trop = 0`)**:
  `B_trop(f ∘ g) ≤ B_trop(f) + B_trop(g)`, `V_trop(f ∘ g) ≤ V_trop(f) + V_trop(g)`, and
  `P_trop(f ∘ g) < P_trop(f) + P_trop(g)` for ALL `f, g : TropBij` with ZERO UTLC assumptions!
  Plus Pure-`F+` / Thompson-`F` generators `genB i`, Thompson's defining relation, and `x0x2Bij`.
- **Part 4:** **HEADLINE 2 (`theorem_tropical_strahler_poly_width`, `theorem_tropical_strahler_log_quasipoly`)**:
  Arbitrary shared DAGs `TropSLPDAG` (`leaf`, `comp`, `inv`, `lift`, `pow`), unconditional
  `rcmViolationCount = 0`, Tropical Amplifying Strahler Rank `StCAS_trop` (plus `StCAS_var`,
  `StCAS_joint`, and drift-tolerant `StCAS_trop_comm`), proving `P_trop(v) ≤ B · (|D| + 1)^(s + 1)`
  (and sharp `B · (|D| + 1)^s`), `DetPolyRAM`, and `StCAS_trop = O(log |D|) ⇒ DetQuasiPolyRAM` —
  deriving local additivity strictly from `theorem_tropical_rcm_zero_unconditional`! Plus concrete
  `TropBij` DAG separations (colliding-corner `P_trop` vs `V_trop`, and unbounded-spine `StCAS = 1`
  vs shared-squaring `StCAS = d`).
- **Part 5:** **HEADLINE 3 (`theorem_x0x2_pow2_exact_raw_vs_ladder`, `theorem_ladder_tropical_strahler_detpolyram`)**:
  Geometric ladder atoms `LadTropAtom`, exact affine pullback closure, constructive piece-splitting
  composition bound (`|V_lad(f ∘ g)| ≤ |V_lad(f)| + |V_lad(g)| + ladOverlap`), exact exponential
  separation of `(x_0 x_2)^{2^m}` (`2^m + 1` raw Newton corners, `StCAS_trop = m` vs `2` ladder
  atoms, `StCAS_ladTrop = 0`), and `StCAS_ladTrop ≤ s ⇒ DetPolyRAM` (`s ≤ 1` quartic!) and
  `O(log u) ⇒ DetQuasiPolyRAM`.
- **Part 6:** Grand Unified Master Theorem (`theorem_tropical_subadditive_strahler_master`).
-/

namespace S8S10.TropicalSubadditiveStrahlerAlgebra

-- =============================================================================
-- PART 1: Exact Normalized Rationals `Q`, Dyadic Powers `pow2`, & `log2Nat`/`ceilLog2`
-- =============================================================================

private theorem nat_dvd_of_gcd_one_mul {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : b ∣ a * c) :
    b ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hg, Nat.one_mul]
  have h2 : b ∣ b * c := Nat.dvd_mul_right b c
  have h3 : b ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd hd h2
  rwa [h1] at h3

private theorem nat_gcd_div_eq_one {a d : Nat} (hd : 0 < d) :
    Nat.gcd (a / Nat.gcd a d) (d / Nat.gcd a d) = 1 := by
  have hg_pos : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_right a hd
  have hga : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
  have hgd : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
  have hmul : Nat.gcd a d * Nat.gcd (a / Nat.gcd a d) (d / Nat.gcd a d) = Nat.gcd a d * 1 := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgd, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg_pos hmul

private def intDivExact (n : Int) (g : Nat) : Int :=
  if 0 ≤ n then ((n.natAbs / g : Nat) : Int) else -((n.natAbs / g : Nat) : Int)

private theorem intDivExact_natAbs (n : Int) (g : Nat) :
    (intDivExact n g).natAbs = n.natAbs / g := by
  unfold intDivExact
  split
  · exact Int.natAbs_natCast _
  · rw [Int.natAbs_neg, Int.natAbs_natCast]

private theorem intDivExact_mul (n : Int) (g : Nat) (h : g ∣ n.natAbs) :
    intDivExact n g * (g : Int) = n := by
  unfold intDivExact
  have hdiv : (n.natAbs / g) * g = n.natAbs := Nat.div_mul_cancel h
  have h1 : ((n.natAbs / g : Nat) : Int) * (g : Int) = (n.natAbs : Int) := by
    rw [← Int.natCast_mul, hdiv]
  split
  · rw [h1]; omega
  · rw [Int.neg_mul, h1]; omega

/-- Exact canonical rational numbers `num / den` in lowest terms (`den > 0`, `gcd |num| den = 1`). -/
structure Q where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  coprime : Nat.gcd num.natAbs den = 1

namespace Q

theorem ext {a b : Q} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b
  simp only at hn hd
  subst hn; subst hd
  rfl

instance : DecidableEq Q := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (Q.ext h.1 h.2)
  else
    isFalse (fun heq => h ⟨congrArg Q.num heq, congrArg Q.den heq⟩)

/-- Canonical constructor reducing `n / d` to lowest terms. -/
def mkNorm (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  let g := Nat.gcd n.natAbs d
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hd'_pos : 0 < d / g := by
    have hmul : (d / g) * g = d := Nat.div_mul_cancel hgd
    cases hq : d / g with
    | zero => rw [hq, Nat.zero_mul] at hmul; omega
    | succ k => exact Nat.succ_pos k
  have hcop : Nat.gcd (intDivExact n g).natAbs (d / g) = 1 := by
    rw [intDivExact_natAbs]
    exact nat_gcd_div_eq_one hd
  ⟨intDivExact n g, d / g, hd'_pos, hcop⟩

theorem mkNorm_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (mkNorm n d hd).num * (d : Int) = n * ((mkNorm n d hd).den : Int) := by
  simp only [mkNorm]
  have hgn : Nat.gcd n.natAbs d ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hgd : Nat.gcd n.natAbs d ∣ d := Nat.gcd_dvd_right n.natAbs d
  have h1 : intDivExact n (Nat.gcd n.natAbs d) * (Nat.gcd n.natAbs d : Int) = n :=
    intDivExact_mul n (Nat.gcd n.natAbs d) hgn
  have h2 : ((d / Nat.gcd n.natAbs d : Nat) : Int) * (Nat.gcd n.natAbs d : Int) = (d : Int) := by
    rw [← Int.natCast_mul, Nat.div_mul_cancel hgd]
  calc
    intDivExact n (Nat.gcd n.natAbs d) * (d : Int)
      = intDivExact n (Nat.gcd n.natAbs d) *
          (((d / Nat.gcd n.natAbs d : Nat) : Int) * (Nat.gcd n.natAbs d : Int)) := by rw [h2]
    _ = (intDivExact n (Nat.gcd n.natAbs d) * (Nat.gcd n.natAbs d : Int)) *
          ((d / Nat.gcd n.natAbs d : Nat) : Int) := by
          rw [← Int.mul_assoc, Int.mul_right_comm]
    _ = n * ((d / Nat.gcd n.natAbs d : Nat) : Int) := by rw [h1]

/-- Cross-multiplication criterion for equality in `Q`. -/
theorem eq_iff (a b : Q) : a = b ↔ a.num * (b.den : Int) = b.num * (a.den : Int) := by
  constructor
  · intro h; subst h; rfl
  · intro h
    have habs : a.num.natAbs * b.den = b.num.natAbs * a.den := by
      have h1 := congrArg Int.natAbs h
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using h1
    have hdvd1 : a.den ∣ b.den := by
      have hmul : a.den ∣ a.num.natAbs * b.den := by
        rw [habs]; exact Nat.dvd_mul_left a.den b.num.natAbs
      exact nat_dvd_of_gcd_one_mul a.coprime hmul
    have hdvd2 : b.den ∣ a.den := by
      have hmul : b.den ∣ b.num.natAbs * a.den := by
        rw [← habs]; exact Nat.dvd_mul_left b.den a.num.natAbs
      exact nat_dvd_of_gcd_one_mul b.coprime hmul
    have hden : a.den = b.den := Nat.dvd_antisymm hdvd1 hdvd2
    have hnum : a.num = b.num := by
      rw [hden] at h
      have hpos : (b.den : Int) ≠ 0 := by
        have := b.den_pos; omega
      exact Int.eq_of_mul_eq_mul_right hpos h
    exact Q.ext hnum hden

def ofInt (k : Int) : Q :=
  ⟨k, 1, Nat.zero_lt_one, Nat.gcd_one_right k.natAbs⟩

def zero : Q := ofInt 0
def one  : Q := ofInt 1

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance : Inhabited Q := ⟨zero⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos, by rw [Int.natAbs_neg]; exact a.coprime⟩

def add (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : Q) : Q :=
  if h : a.num = 0 then zero
  else
    let sign : Int := if 0 < a.num then 1 else -1
    have hpos : 0 < a.num.natAbs := Int.natAbs_pos.mpr h
    mkNorm (sign * (a.den : Int)) a.num.natAbs hpos

def div (a b : Q) : Q := mul a (inv b)

instance : Neg Q := ⟨neg⟩
instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

theorem add_cross (a b : Q) :
    (a + b).num * ((a.den : Int) * (b.den : Int)) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) := by
  have hc := mkNorm_cross (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)
  simpa only [Int.natCast_mul] using hc

theorem mul_cross (a b : Q) :
    (a * b).num * ((a.den : Int) * (b.den : Int)) =
    (a.num * b.num) * ((a * b).den : Int) := by
  have hc := mkNorm_cross (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  simpa only [Int.natCast_mul] using hc

theorem zero_num : (0 : Q).num = 0 := rfl
theorem zero_den : (0 : Q).den = 1 := rfl
theorem one_num  : (1 : Q).num = 1 := rfl
theorem one_den  : (1 : Q).den = 1 := rfl
theorem ofInt_num (k : Int) : (ofInt k).num = k := rfl
theorem ofInt_den (k : Int) : (ofInt k).den = 1 := rfl
theorem neg_num (a : Q) : (-a).num = -a.num := rfl
theorem neg_den (a : Q) : (-a).den = a.den := rfl

private theorem int_mul_cancel_pos {x y : Int} {d : Nat} (hd : 0 < d)
    (h : x * (d : Int) = y * (d : Int)) : x = y :=
  Int.eq_of_mul_eq_mul_right (by omega) h

theorem add_comm (a b : Q) : a + b = b + a := by
  rw [eq_iff]
  have h1 := add_cross a b
  have h2 := add_cross b a
  apply int_mul_cancel_pos (Nat.mul_pos a.den_pos b.den_pos)
  rw [Int.natCast_mul]
  calc
    (a + b).num * ((b + a).den : Int) * ((a.den : Int) * (b.den : Int))
      = ((a + b).num * ((a.den : Int) * (b.den : Int))) * ((b + a).den : Int) := by ac_rfl
    _ = ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int)) *
        ((b + a).den : Int) := by rw [h1]
    _ = ((b.num * (a.den : Int) + a.num * (b.den : Int)) * ((b + a).den : Int)) *
        ((a + b).den : Int) := by
          rw [Int.add_comm (a.num * (b.den : Int))]; ac_rfl
    _ = ((b + a).num * ((b.den : Int) * (a.den : Int))) * ((a + b).den : Int) := by rw [← h2]
    _ = (b + a).num * ((a + b).den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  rw [eq_iff]
  have h1 := add_cross a b
  have h2 := add_cross b c
  have h3 := add_cross (a + b) c
  have h4 := add_cross a (b + c)
  have hpos : 0 < a.den * b.den * c.den * (a + b).den * (b + c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      (a + b).den_pos) (b + c).den_pos
  apply int_mul_cancel_pos hpos
  simp only [Int.natCast_mul]
  have hL : (a + b + c).num * ((a + (b + c)).den : Int) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((b + c).den : Int)) =
      (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
       c.num * (a.den : Int) * (b.den : Int)) *
      (((a + b).den : Int) * ((b + c).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by
    calc
      (a + b + c).num * ((a + (b + c)).den : Int) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((b + c).den : Int))
        = ((a + b + c).num * (((a + b).den : Int) * (c.den : Int))) *
          ((a.den : Int) * (b.den : Int) * ((b + c).den : Int) * ((a + (b + c)).den : Int)) := by ac_rfl
      _ = (((a + b).num * (c.den : Int) + c.num * ((a + b).den : Int)) * ((a + b + c).den : Int)) *
          ((a.den : Int) * (b.den : Int) * ((b + c).den : Int) * ((a + (b + c)).den : Int)) := by rw [h3]
      _ = ((a + b).num * ((a.den : Int) * (b.den : Int)) * (c.den : Int) +
           c.num * (a.den : Int) * (b.den : Int) * ((a + b).den : Int)) *
          (((b + c).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
      _ = ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) * (c.den : Int) +
           c.num * (a.den : Int) * (b.den : Int) * ((a + b).den : Int)) *
          (((b + c).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by rw [h1]
      _ = (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
           c.num * (a.den : Int) * (b.den : Int)) *
          (((a + b).den : Int) * ((b + c).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
  have hR : (a + (b + c)).num * ((a + b + c).den : Int) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((b + c).den : Int)) =
      (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
       c.num * (a.den : Int) * (b.den : Int)) *
      (((a + b).den : Int) * ((b + c).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by
    calc
      (a + (b + c)).num * ((a + b + c).den : Int) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((b + c).den : Int))
        = ((a + (b + c)).num * ((a.den : Int) * ((b + c).den : Int))) *
          ((b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((a + b + c).den : Int)) := by ac_rfl
      _ = ((a.num * ((b + c).den : Int) + (b + c).num * (a.den : Int)) * ((a + (b + c)).den : Int)) *
          ((b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((a + b + c).den : Int)) := by rw [h4]
      _ = (a.num * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) +
           (b + c).num * ((b.den : Int) * (c.den : Int)) * (a.den : Int)) *
          (((a + b).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
      _ = (a.num * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) +
           (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((b + c).den : Int) * (a.den : Int)) *
          (((a + b).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by rw [h2]
      _ = (a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) +
           c.num * (a.den : Int) * (b.den : Int)) *
          (((a + b).den : Int) * ((b + c).den : Int) * ((a + b + c).den : Int) * ((a + (b + c)).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
  rw [hL, hR]

theorem zero_add (a : Q) : 0 + a = a := by
  rw [eq_iff]
  have hc := add_cross 0 a
  simp only [zero_num, zero_den, Int.natCast_one, Int.zero_mul, Int.zero_add,
    Int.mul_one, Int.one_mul] at hc
  exact hc

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  rw [eq_iff]
  have hc := add_cross a (-a)
  have h0 : a.num * ((-a).den : Int) + (-a).num * (a.den : Int) = 0 := by
    simp only [neg_num, neg_den, Int.neg_mul]; omega
  rw [h0, Int.zero_mul] at hc
  have hne : (a.den : Int) * ((-a).den : Int) ≠ 0 := by
    have h1 := a.den_pos; have h2 := (-a).den_pos
    exact Int.mul_ne_zero (by omega) (by omega)
  have hnum0 : (a + (-a)).num = 0 := by
    cases Int.mul_eq_zero.mp hc with
    | inl h => exact h
    | inr h => exact absurd h hne
  simp [zero_num, zero_den, hnum0]

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a
theorem neg_neg (a : Q) : -(-a) = a := Q.ext (by simp [neg_num]) rfl
theorem neg_zero : -(0 : Q) = 0 := Q.ext rfl rfl

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  rw [eq_iff]
  have h1 := add_cross a b
  have h2 := add_cross (-a) (-b)
  apply int_mul_cancel_pos (Nat.mul_pos a.den_pos b.den_pos)
  rw [Int.natCast_mul]
  simp only [neg_num, neg_den] at h2 ⊢
  calc
    (-(a + b).num) * ((-a + -b).den : Int) * ((a.den : Int) * (b.den : Int))
      = -((a + b).num * ((a.den : Int) * (b.den : Int))) * ((-a + -b).den : Int) := by
          simp only [Int.neg_mul]; ac_rfl
    _ = -((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int)) *
        ((-a + -b).den : Int) := by rw [h1]
    _ = ((-a.num * (b.den : Int) + -b.num * (a.den : Int)) * ((-a + -b).den : Int)) *
        ((a + b).den : Int) := by
          simp only [Int.neg_mul, Int.neg_add, Int.add_mul]; ac_rfl
    _ = ((-a + -b).num * ((a.den : Int) * (b.den : Int))) * ((a + b).den : Int) := by rw [← h2]
    _ = (-a + -b).num * ((a + b).den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem mul_comm (a b : Q) : a * b = b * a := by
  rw [eq_iff]
  have h1 := mul_cross a b
  have h2 := mul_cross b a
  apply int_mul_cancel_pos (Nat.mul_pos a.den_pos b.den_pos)
  rw [Int.natCast_mul]
  calc
    (a * b).num * ((b * a).den : Int) * ((a.den : Int) * (b.den : Int))
      = ((a * b).num * ((a.den : Int) * (b.den : Int))) * ((b * a).den : Int) := by ac_rfl
    _ = (a.num * b.num * ((a * b).den : Int)) * ((b * a).den : Int) := by rw [h1]
    _ = (b.num * a.num * ((b * a).den : Int)) * ((a * b).den : Int) := by ac_rfl
    _ = ((b * a).num * ((b.den : Int) * (a.den : Int))) * ((a * b).den : Int) := by rw [← h2]
    _ = (b * a).num * ((a * b).den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  rw [eq_iff]
  have h1 := mul_cross a b
  have h2 := mul_cross b c
  have h3 := mul_cross (a * b) c
  have h4 := mul_cross a (b * c)
  have hpos : 0 < a.den * b.den * c.den * (a * b).den * (b * c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      (a * b).den_pos) (b * c).den_pos
  apply int_mul_cancel_pos hpos
  simp only [Int.natCast_mul]
  have hL : (a * b * c).num * ((a * (b * c)).den : Int) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((b * c).den : Int)) =
      (a.num * b.num * c.num) *
      (((a * b).den : Int) * ((b * c).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by
    calc
      (a * b * c).num * ((a * (b * c)).den : Int) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((b * c).den : Int))
        = ((a * b * c).num * (((a * b).den : Int) * (c.den : Int))) *
          ((a.den : Int) * (b.den : Int) * ((b * c).den : Int) * ((a * (b * c)).den : Int)) := by ac_rfl
      _ = ((a * b).num * c.num * ((a * b * c).den : Int)) *
          ((a.den : Int) * (b.den : Int) * ((b * c).den : Int) * ((a * (b * c)).den : Int)) := by rw [h3]
      _ = ((a * b).num * ((a.den : Int) * (b.den : Int))) *
          (c.num * ((b * c).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by ac_rfl
      _ = (a.num * b.num * ((a * b).den : Int)) *
          (c.num * ((b * c).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by rw [h1]
      _ = (a.num * b.num * c.num) *
          (((a * b).den : Int) * ((b * c).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by ac_rfl
  have hR : (a * (b * c)).num * ((a * b * c).den : Int) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((b * c).den : Int)) =
      (a.num * b.num * c.num) *
      (((a * b).den : Int) * ((b * c).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by
    calc
      (a * (b * c)).num * ((a * b * c).den : Int) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((b * c).den : Int))
        = ((a * (b * c)).num * ((a.den : Int) * ((b * c).den : Int))) *
          ((b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((a * b * c).den : Int)) := by ac_rfl
      _ = (a.num * (b * c).num * ((a * (b * c)).den : Int)) *
          ((b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((a * b * c).den : Int)) := by rw [h4]
      _ = ((b * c).num * ((b.den : Int) * (c.den : Int))) *
          (a.num * ((a * b).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by ac_rfl
      _ = (b.num * c.num * ((b * c).den : Int)) *
          (a.num * ((a * b).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by rw [h2]
      _ = (a.num * b.num * c.num) *
          (((a * b).den : Int) * ((b * c).den : Int) * ((a * b * c).den : Int) * ((a * (b * c)).den : Int)) := by ac_rfl
  rw [hL, hR]

theorem one_mul (a : Q) : 1 * a = a := by
  rw [eq_iff]
  have hc := mul_cross 1 a
  simp only [one_num, one_den, Int.natCast_one, Int.one_mul] at hc
  exact hc

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  rw [eq_iff]
  have hc := mul_cross 0 a
  simp only [zero_num, zero_den, Int.natCast_one, Int.zero_mul, Int.one_mul, Int.mul_one] at hc ⊢
  have hne : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  cases Int.mul_eq_zero.mp hc with
  | inl h => exact h
  | inr h => exact absurd h hne

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  rw [eq_iff]
  have hbc := add_cross b c
  have hab := mul_cross a b
  have hac := mul_cross a c
  have hlhs := mul_cross a (b + c)
  have hrhs := add_cross (a * b) (a * c)
  have hpos : 0 < a.den * b.den * c.den * (b + c).den * (a * b).den * (a * c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos)
      c.den_pos) (b + c).den_pos) (a * b).den_pos) (a * c).den_pos
  apply int_mul_cancel_pos hpos
  simp only [Int.natCast_mul]
  have hL : (a * (b + c)).num * ((a * b + a * c).den : Int) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
       ((a * b).den : Int) * ((a * c).den : Int)) =
      (a.num * b.num * (c.den : Int) + a.num * c.num * (b.den : Int)) *
      (((b + c).den : Int) * ((a * b).den : Int) * ((a * c).den : Int) *
       ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by
    calc
      (a * (b + c)).num * ((a * b + a * c).den : Int) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
           ((a * b).den : Int) * ((a * c).den : Int))
        = ((a * (b + c)).num * ((a.den : Int) * ((b + c).den : Int))) *
          ((b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((a * c).den : Int) *
           ((a * b + a * c).den : Int)) := by ac_rfl
      _ = (a.num * (b + c).num * ((a * (b + c)).den : Int)) *
          ((b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((a * c).den : Int) *
           ((a * b + a * c).den : Int)) := by rw [hlhs]
      _ = ((b + c).num * ((b.den : Int) * (c.den : Int))) *
          (a.num * ((a * b).den : Int) * ((a * c).den : Int) *
           ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by ac_rfl
      _ = ((b.num * (c.den : Int) + c.num * (b.den : Int)) * ((b + c).den : Int)) *
          (a.num * ((a * b).den : Int) * ((a * c).den : Int) *
           ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by rw [hbc]
      _ = (a.num * b.num * (c.den : Int) + a.num * c.num * (b.den : Int)) *
          (((b + c).den : Int) * ((a * b).den : Int) * ((a * c).den : Int) *
           ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
  have hR : (a * b + a * c).num * ((a * (b + c)).den : Int) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
       ((a * b).den : Int) * ((a * c).den : Int)) =
      (a.num * b.num * (c.den : Int) + a.num * c.num * (b.den : Int)) *
      (((b + c).den : Int) * ((a * b).den : Int) * ((a * c).den : Int) *
       ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by
    calc
      (a * b + a * c).num * ((a * (b + c)).den : Int) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
           ((a * b).den : Int) * ((a * c).den : Int))
        = ((a * b + a * c).num * (((a * b).den : Int) * ((a * c).den : Int))) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
           ((a * (b + c)).den : Int)) := by ac_rfl
      _ = (((a * b).num * ((a * c).den : Int) + (a * c).num * ((a * b).den : Int)) *
           ((a * b + a * c).den : Int)) *
          ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
           ((a * (b + c)).den : Int)) := by rw [hrhs]
      _ = ((a * b).num * ((a.den : Int) * (b.den : Int)) * ((c.den : Int) * ((a * c).den : Int)) +
           (a * c).num * ((a.den : Int) * (c.den : Int)) * ((b.den : Int) * ((a * b).den : Int))) *
          (((b + c).den : Int) * ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
      _ = (a.num * b.num * ((a * b).den : Int) * ((c.den : Int) * ((a * c).den : Int)) +
           a.num * c.num * ((a * c).den : Int) * ((b.den : Int) * ((a * b).den : Int))) *
          (((b + c).den : Int) * ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by
            rw [hab, hac]
      _ = (a.num * b.num * (c.den : Int) + a.num * c.num * (b.den : Int)) *
          (((b + c).den : Int) * ((a * b).den : Int) * ((a * c).den : Int) *
           ((a * (b + c)).den : Int) * ((a * b + a * c).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
  rw [hL, hR]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  calc
    (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  rw [eq_iff]
  have hc := add_cross (ofInt a) (ofInt b)
  simp only [ofInt_num, ofInt_den, Int.natCast_one, Int.mul_one] at hc ⊢
  exact hc.symm

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  rw [eq_iff]
  have hc := mul_cross (ofInt a) (ofInt b)
  simp only [ofInt_num, ofInt_den, Int.natCast_one, Int.mul_one] at hc ⊢
  exact hc.symm

theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) := Q.ext rfl rfl
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

theorem num_eq_zero_iff (a : Q) : a.num = 0 ↔ a = 0 := by
  rw [eq_iff]; simp [zero_num, zero_den]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  have hnum : a.num ≠ 0 := fun h => ha ((num_eq_zero_iff a).mp h)
  rw [eq_iff]
  simp only [one_num, one_den, Int.natCast_one, Int.mul_one, Int.one_mul]
  have hmul := mul_cross a (inv a)
  have hinv_def : inv a = mkNorm ((if 0 < a.num then 1 else -1) * (a.den : Int))
      a.num.natAbs (Int.natAbs_pos.mpr hnum) := by
    unfold inv; rw [dif_neg hnum]
  have hinv_c : (inv a).num * (a.num.natAbs : Int) =
      ((if 0 < a.num then 1 else -1) * (a.den : Int)) * ((inv a).den : Int) := by
    rw [hinv_def]; exact mkNorm_cross _ _ _
  have hsign : a.num * (if 0 < a.num then (1 : Int) else -1) = (a.num.natAbs : Int) := by
    split <;> omega
  have hpos : 0 < a.den * (inv a).den * a.num.natAbs :=
    Nat.mul_pos (Nat.mul_pos a.den_pos (inv a).den_pos) (Int.natAbs_pos.mpr hnum)
  apply int_mul_cancel_pos hpos
  simp only [Int.natCast_mul]
  calc
    (a * inv a).num * ((a.den : Int) * ((inv a).den : Int) * (a.num.natAbs : Int))
      = ((a * inv a).num * ((a.den : Int) * ((inv a).den : Int))) * (a.num.natAbs : Int) := by ac_rfl
    _ = (a.num * (inv a).num * ((a * inv a).den : Int)) * (a.num.natAbs : Int) := by rw [hmul]
    _ = a.num * ((inv a).num * (a.num.natAbs : Int)) * ((a * inv a).den : Int) := by ac_rfl
    _ = a.num * (((if 0 < a.num then 1 else -1) * (a.den : Int)) * ((inv a).den : Int)) *
        ((a * inv a).den : Int) := by rw [hinv_c]
    _ = (a.num * (if 0 < a.num then 1 else -1)) *
        ((a.den : Int) * ((inv a).den : Int) * ((a * inv a).den : Int)) := by ac_rfl
    _ = (a.num.natAbs : Int) *
        ((a.den : Int) * ((inv a).den : Int) * ((a * inv a).den : Int)) := by rw [hsign]
    _ = ((a * inv a).den : Int) *
        ((a.den : Int) * ((inv a).den : Int) * (a.num.natAbs : Int)) := by ac_rfl

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * inv b) * b = a
  rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * inv b = a
  rw [mul_assoc, mul_inv_cancel hb, mul_one]

/-- Exact linear order on `Q`. -/
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

instance : DecidableRel (· ≤ · : Q → Q → Prop) := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance : DecidableRel (· < · : Q → Q → Prop) := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _
theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rw [eq_iff]; exact Int.le_antisymm h1 h2
theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := Int.le_total _ _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1
      _ = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 (by have := b.den_pos; omega)

theorem lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  show a.num * (b.den : Int) < b.num * (a.den : Int) ↔
       a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ ¬ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem not_le {a b : Q} : ¬ a ≤ b ↔ b < a := by
  show ¬ a.num * (b.den : Int) ≤ b.num * (a.den : Int) ↔ b.num * (a.den : Int) < a.num * (b.den : Int)
  omega

theorem not_lt {a b : Q} : ¬ a < b ↔ b ≤ a := by
  show ¬ a.num * (b.den : Int) < b.num * (a.den : Int) ↔ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1
theorem lt_irrefl (a : Q) : ¬ a < a := by
  show ¬ a.num * (a.den : Int) < a.num * (a.den : Int); omega

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem ne_of_lt {a b : Q} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl a h

theorem lt_trichotomy (a b : Q) : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a < b
  · exact Or.inl h1
  · by_cases h2 : b < a
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  show (a + c).num * ((b + c).den : Int) ≤ (b + c).num * ((a + c).den : Int)
  have hac := add_cross a c
  have hbc := add_cross b c
  have hpos : (0 : Int) < ((a.den * b.den * c.den : Nat) : Int) := by
    have := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos; omega
  apply Int.le_of_mul_le_mul_right _ hpos
  simp only [Int.natCast_mul]
  have hL : (a + c).num * ((b + c).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int) * (c.den : Int) + c.num * (a.den : Int) * (b.den : Int)) *
      (((a + c).den : Int) * ((b + c).den : Int)) := by
    calc
      (a + c).num * ((b + c).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int))
        = ((a + c).num * ((a.den : Int) * (c.den : Int))) * ((b.den : Int) * ((b + c).den : Int)) := by ac_rfl
      _ = ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((a + c).den : Int)) *
          ((b.den : Int) * ((b + c).den : Int)) := by rw [hac]
      _ = (a.num * (b.den : Int) * (c.den : Int) + c.num * (a.den : Int) * (b.den : Int)) *
          (((a + c).den : Int) * ((b + c).den : Int)) := by simp only [Int.add_mul]; ac_rfl
  have hR : (b + c).num * ((a + c).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int) * (c.den : Int) + c.num * (a.den : Int) * (b.den : Int)) *
      (((a + c).den : Int) * ((b + c).den : Int)) := by
    calc
      (b + c).num * ((a + c).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int))
        = ((b + c).num * ((b.den : Int) * (c.den : Int))) * ((a.den : Int) * ((a + c).den : Int)) := by ac_rfl
      _ = ((b.num * (c.den : Int) + c.num * (b.den : Int)) * ((b + c).den : Int)) *
          ((a.den : Int) * ((a + c).den : Int)) := by rw [hbc]
      _ = (b.num * (a.den : Int) * (c.den : Int) + c.num * (a.den : Int) * (b.den : Int)) *
          (((a + c).den : Int) * ((b + c).den : Int)) := by simp only [Int.add_mul]; ac_rfl
  rw [hL, hR]
  have hc_nn : (0 : Int) ≤ (c.den : Int) := by have := c.den_pos; omega
  have hden_nn : (0 : Int) ≤ ((a + c).den : Int) * ((b + c).den : Int) := by
    have := Nat.mul_pos (a + c).den_pos (b + c).den_pos
    rw [← Int.natCast_mul]; omega
  have hstep : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h hc_nn
  exact Int.mul_le_mul_of_nonneg_right (Int.add_le_add_right hstep _) hden_nn

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have h2 := add_le_add_right hle (-c)
  simpa [add_assoc, add_neg_cancel, add_zero] using h2

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rwa [add_neg_cancel] at h1

theorem sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨sub_nonneg.mp h1, fun hab => h2 ?_⟩
    have h3 := add_le_add_right hab (-b)
    rwa [add_neg_cancel] at h3
  · intro ⟨h1, h2⟩
    refine ⟨sub_nonneg.mpr h1, fun hle => h2 ?_⟩
    have h3 := add_le_add_right hle b
    rwa [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h3

theorem pos_iff_num {a : Q} : 0 < a ↔ 0 < a.num := by
  show (0 : Q).num * (a.den : Int) < a.num * ((0 : Q).den : Int) ↔ 0 < a.num
  simp [zero_num, zero_den]

theorem nonneg_iff_num {a : Q} : 0 ≤ a ↔ 0 ≤ a.num := by
  show (0 : Q).num * (a.den : Int) ≤ a.num * ((0 : Q).den : Int) ↔ 0 ≤ a.num
  simp [zero_num, zero_den]

theorem ofInt_le_iff (a b : Int) : ofInt a ≤ ofInt b ↔ a ≤ b := by
  show a * (1 : Int) ≤ b * (1 : Int) ↔ a ≤ b; omega

theorem ofInt_lt_iff (a b : Int) : ofInt a < ofInt b ↔ a < b := by
  show a * (1 : Int) < b * (1 : Int) ↔ a < b; omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  show (c * a).num * ((c * b).den : Int) ≤ (c * b).num * ((c * a).den : Int)
  have hca := mul_cross c a
  have hcb := mul_cross c b
  have hpos : (0 : Int) < ((c.den * a.den * b.den : Nat) : Int) := by
    have := Nat.mul_pos (Nat.mul_pos c.den_pos a.den_pos) b.den_pos; omega
  apply Int.le_of_mul_le_mul_right _ hpos
  simp only [Int.natCast_mul]
  have hL : (c * a).num * ((c * b).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
      (c.num * (a.num * (b.den : Int))) * (((c * a).den : Int) * ((c * b).den : Int)) := by
    calc
      (c * a).num * ((c * b).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int))
        = ((c * a).num * ((c.den : Int) * (a.den : Int))) * ((b.den : Int) * ((c * b).den : Int)) := by ac_rfl
      _ = (c.num * a.num * ((c * a).den : Int)) * ((b.den : Int) * ((c * b).den : Int)) := by rw [hca]
      _ = (c.num * (a.num * (b.den : Int))) * (((c * a).den : Int) * ((c * b).den : Int)) := by ac_rfl
  have hR : (c * b).num * ((c * a).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
      (c.num * (b.num * (a.den : Int))) * (((c * a).den : Int) * ((c * b).den : Int)) := by
    calc
      (c * b).num * ((c * a).den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int))
        = ((c * b).num * ((c.den : Int) * (b.den : Int))) * ((a.den : Int) * ((c * a).den : Int)) := by ac_rfl
      _ = (c.num * b.num * ((c * b).den : Int)) * ((a.den : Int) * ((c * a).den : Int)) := by rw [hcb]
      _ = (c.num * (b.num * (a.den : Int))) * (((c * a).den : Int) * ((c * b).den : Int)) := by ac_rfl
  rw [hL, hR]
  have hc_nn : 0 ≤ c.num := nonneg_iff_num.mp hc
  have hden_nn : (0 : Int) ≤ ((c * a).den : Int) * ((c * b).den : Int) := by
    have := Nat.mul_pos (c * a).den_pos (c * b).den_pos; rw [← Int.natCast_mul]; omega
  exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hab hc_nn) hden_nn

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_le_mul_of_nonneg_left (le_of_lt hab) (le_of_lt hc), fun hle => ?_⟩
  have hcne : c ≠ 0 := (ne_of_lt hc).symm
  have hcinv_pos : 0 < inv c := by
    by_cases h : 0 < inv c
    · exact h
    · have hle0 : inv c ≤ 0 := not_lt.mp h
      have hmul := mul_le_mul_of_nonneg_left hle0 (le_of_lt hc)
      rw [mul_inv_cancel hcne, mul_zero] at hmul
      have h01 : (0 : Q) < 1 := pos_iff_num.mpr (by decide)
      exact absurd (lt_of_lt_of_le h01 hmul) (lt_irrefl 0)
  have hba := mul_le_mul_of_nonneg_left hle (le_of_lt hcinv_pos)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hcne, one_mul, one_mul] at hba
  exact (lt_iff_le_not_le.mp hab).2 hba

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := mul_lt_mul_of_pos_left hb ha
  rwa [mul_zero] at h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

theorem mul_left_cancel {a b c : Q} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (fun x => inv c * x) h
  simpa only [← mul_assoc, inv_mul_cancel hc, one_mul] using h1

/-- Exact `max` and `min` on `Q`. -/
def qmax (a b : Q) : Q := if a ≤ b then b else a
def qmin (a b : Q) : Q := if a ≤ b then a else b

theorem le_qmax_left (a b : Q) : a ≤ qmax a b := by
  unfold qmax; split
  · assumption
  · exact le_refl a

theorem le_qmax_right (a b : Q) : b ≤ qmax a b := by
  unfold qmax; split
  · exact le_refl b
  · exact le_of_lt (not_le.mp ‹_›)

theorem qmax_le {a b c : Q} (ha : a ≤ c) (hb : b ≤ c) : qmax a b ≤ c := by
  unfold qmax; split <;> assumption

theorem qmax_eq_left {a b : Q} (h : b ≤ a) : qmax a b = a := by
  unfold qmax; split
  · exact le_antisymm h ‹_›
  · rfl

theorem qmax_eq_right {a b : Q} (h : a ≤ b) : qmax a b = b := by
  unfold qmax; rw [if_pos h]

theorem qmin_le_left (a b : Q) : qmin a b ≤ a := by
  unfold qmin; split
  · exact le_refl a
  · exact le_of_lt (not_le.mp ‹_›)

theorem qmin_le_right (a b : Q) : qmin a b ≤ b := by
  unfold qmin; split
  · assumption
  · exact le_refl b

theorem lt_qmin {a b c : Q} (ha : c < a) (hb : c < b) : c < qmin a b := by
  unfold qmin; split <;> assumption

/-- Exact dyadic power `2^e` in `Q` for any `e : Int`. -/
def pow2 (e : Int) : Q :=
  if 0 ≤ e then
    ofInt ((2 ^ e.toNat : Nat) : Int)
  else
    mkNorm 1 (2 ^ (-e).toNat) (Nat.pow_pos (by omega))

private theorem nat_pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by omega)

theorem pow2_zero : pow2 0 = 1 := rfl
theorem pow2_one : pow2 1 = ofInt 2 := rfl

theorem pow2_of_nonneg {e : Int} (h : 0 ≤ e) : pow2 e = ofInt ((2 ^ e.toNat : Nat) : Int) := by
  unfold pow2; rw [if_pos h]

theorem pow2_of_neg {e : Int} (h : e < 0) :
    pow2 e = mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat) := by
  unfold pow2; rw [if_neg (by omega)]

theorem pow2_pos (e : Int) : 0 < pow2 e := by
  by_cases h : 0 ≤ e
  · rw [pow2_of_nonneg h, pos_iff_num, ofInt_num]
    have := nat_pow2_pos e.toNat; omega
  · rw [pow2_of_neg (by omega), pos_iff_num]
    have hc := mkNorm_cross 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat)
    have hd : (0 : Int) < ((2 ^ (-e).toNat : Nat) : Int) := by
      have := nat_pow2_pos (-e).toNat; omega
    have hq : 0 < ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat)).den : Int) := by
      have := (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat)).den_pos; omega
    have hmul_pos : 0 < (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat)).num *
        ((2 ^ (-e).toNat : Nat) : Int) := by
      rw [hc, Int.one_mul]; exact hq
    by_cases hpos : 0 < (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat)).num
    · exact hpos
    · have hnonpos : (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos (-e).toNat)).num *
          ((2 ^ (-e).toNat : Nat) : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega

theorem pow2_ne_zero (e : Int) : pow2 e ≠ 0 := (ne_of_lt (pow2_pos e)).symm

private theorem pow2_nat_mul (a b : Nat) :
    ofInt ((2 ^ a : Nat) : Int) * ofInt ((2 ^ b : Nat) : Int) = ofInt ((2 ^ (a + b) : Nat) : Int) := by
  rw [← ofInt_mul, ← Int.natCast_mul, ← Nat.pow_add]

private theorem pow2_neg_mul_nonneg {e : Int} (h : 0 ≤ e) : pow2 (-e) * pow2 e = 1 := by
  by_cases h0 : e = 0
  · subst h0; rw [show -(0 : Int) = 0 from rfl, pow2_zero, one_mul]
  · have hneg : -e < 0 := by omega
    rw [pow2_of_neg hneg, pow2_of_nonneg h, eq_iff]
    simp only [one_num, one_den, Int.natCast_one, Int.mul_one, Int.one_mul]
    have hne_eq : (-(-e)).toNat = e.toNat := by omega
    have hc := mkNorm_cross 1 (2 ^ (-(-e)).toNat) (nat_pow2_pos _)
    have hm := mul_cross (mkNorm 1 (2 ^ (-(-e)).toNat) (nat_pow2_pos _)) (ofInt ((2 ^ e.toNat : Nat) : Int))
    simp only [ofInt_num, ofInt_den, Int.natCast_one, Int.mul_one] at hm
    rw [hne_eq] at hc hm ⊢
    have hden_pos := (mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat)).den_pos
    apply int_mul_cancel_pos hden_pos
    calc
      (mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat) * ofInt ((2 ^ e.toNat : Nat) : Int)).num *
          ((mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat)).den : Int)
        = (mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat)).num * ((2 ^ e.toNat : Nat) : Int) *
          ((mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat) * ofInt ((2 ^ e.toNat : Nat) : Int)).den : Int) := hm
      _ = (1 * ((mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat)).den : Int)) *
          ((mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat) * ofInt ((2 ^ e.toNat : Nat) : Int)).den : Int) := by rw [hc]
      _ = ((mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat) * ofInt ((2 ^ e.toNat : Nat) : Int)).den : Int) *
          ((mkNorm 1 (2 ^ e.toNat) (nat_pow2_pos e.toNat)).den : Int) := by rw [Int.one_mul, Int.mul_comm]

theorem pow2_neg_mul (e : Int) : pow2 (-e) * pow2 e = 1 := by
  by_cases h : 0 ≤ e
  · exact pow2_neg_mul_nonneg h
  · have h1 := pow2_neg_mul_nonneg (e := -e) (by omega)
    have h2 : -(-e) = e := by omega
    rw [h2] at h1
    rwa [mul_comm] at h1

theorem pow2_mul_neg (e : Int) : pow2 e * pow2 (-e) = 1 := by
  rw [mul_comm]; exact pow2_neg_mul e

theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b := by
  let M : Nat := a.natAbs + b.natAbs
  have haM : 0 ≤ a + (M : Int) := by omega
  have hbM : 0 ≤ b + (M : Int) := by omega
  have hM2 : 0 ≤ a + b + ((M + M : Nat) : Int) := by omega
  have hshift : ∀ (x : Int) (k : Nat), 0 ≤ x + (k : Int) →
      pow2 x * ofInt ((2 ^ k : Nat) : Int) = ofInt ((2 ^ (x + (k : Int)).toNat : Nat) : Int) := by
    intro x k hxk
    by_cases hx : 0 ≤ x
    · rw [pow2_of_nonneg hx, pow2_nat_mul]
      have hexp : x.toNat + k = (x + (k : Int)).toNat := by omega
      rw [hexp]
    · have hsplit : (-x).toNat + (x + (k : Int)).toNat = k := by omega
      have h1 : ofInt ((2 ^ k : Nat) : Int) =
          pow2 (-x) * ofInt ((2 ^ (x + (k : Int)).toNat : Nat) : Int) := by
        rw [pow2_of_nonneg (by omega : 0 ≤ -x), pow2_nat_mul, hsplit]
      rw [h1, ← mul_assoc, pow2_mul_neg, one_mul]
  have hL : pow2 (a + b) * ofInt ((2 ^ (M + M) : Nat) : Int) =
      ofInt ((2 ^ (a + b + ((M + M : Nat) : Int)).toNat : Nat) : Int) := hshift (a + b) (M + M) hM2
  have hR : (pow2 a * pow2 b) * ofInt ((2 ^ (M + M) : Nat) : Int) =
      ofInt ((2 ^ (a + b + ((M + M : Nat) : Int)).toNat : Nat) : Int) := by
    rw [← pow2_nat_mul M M]
    have hexp : (a + (M : Int)).toNat + (b + (M : Int)).toNat =
        (a + b + ((M + M : Nat) : Int)).toNat := by omega
    calc
      (pow2 a * pow2 b) * (ofInt ((2 ^ M : Nat) : Int) * ofInt ((2 ^ M : Nat) : Int))
        = (pow2 a * ofInt ((2 ^ M : Nat) : Int)) * (pow2 b * ofInt ((2 ^ M : Nat) : Int)) := by
            rw [mul_assoc (pow2 a), ← mul_assoc (pow2 b),
                mul_comm (pow2 b) (ofInt ((2 ^ M : Nat) : Int)),
                mul_assoc (ofInt ((2 ^ M : Nat) : Int)), ← mul_assoc (pow2 a),
                mul_comm (ofInt ((2 ^ M : Nat) : Int)) (pow2 b)]
      _ = ofInt ((2 ^ (a + (M : Int)).toNat : Nat) : Int) *
          ofInt ((2 ^ (b + (M : Int)).toNat : Nat) : Int) := by rw [hshift a M haM, hshift b M hbM]
      _ = ofInt ((2 ^ ((a + (M : Int)).toNat + (b + (M : Int)).toNat) : Nat) : Int) := pow2_nat_mul _ _
      _ = ofInt ((2 ^ (a + b + ((M + M : Nat) : Int)).toNat : Nat) : Int) := by rw [hexp]
  have hne : ofInt ((2 ^ (M + M) : Nat) : Int) ≠ 0 := by
    intro h0
    have := (num_eq_zero_iff _).mpr h0
    simp only [ofInt_num] at this
    have := nat_pow2_pos (M + M); omega
  apply mul_left_cancel hne
  rw [mul_comm _ (pow2 (a + b)), mul_comm _ (pow2 a * pow2 b), hL, hR]

theorem pow2_strictMono {a b : Int} (h : a < b) : pow2 a < pow2 b := by
  have hd : 0 < b - a := by omega
  have h1lt : (1 : Q) < pow2 (b - a) := by
    rw [pow2_of_nonneg (by omega)]
    show ofInt 1 < ofInt ((2 ^ (b - a).toNat : Nat) : Int)
    rw [ofInt_lt_iff]
    have hge1 : 1 ≤ (b - a).toNat := by omega
    have hpow : 2 ^ 1 ≤ 2 ^ (b - a).toNat := Nat.pow_le_pow_right (by omega) hge1
    omega
  have hmul := mul_lt_mul_of_pos_left h1lt (pow2_pos a)
  rw [mul_one, ← pow2_add] at hmul
  have hab : a + (b - a) = b := by omega
  rwa [hab] at hmul

theorem pow2_inj {a b : Int} (h : pow2 a = pow2 b) : a = b := by
  by_cases h1 : a < b
  · exact absurd h (ne_of_lt (pow2_strictMono h1))
  · by_cases h2 : b < a
    · exact absurd h.symm (ne_of_lt (pow2_strictMono h2))
    · omega

end Q

/-! ### Constructive Binary Logarithms (`log2Nat`, `ceilLog2`) & Power Bounds -/

/-- Constructive floor base-2 logarithm: `log2Nat 0 = 0`, `log2Nat 1 = 0`,
    `log2Nat (n + 2) = 1 + log2Nat ((n + 2) / 2)`. -/
def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

/-- Constructive ceiling base-2 logarithm: `ceilLog2 0 = 0`, `ceilLog2 1 = 0`,
    `ceilLog2 k = log2Nat (k - 1) + 1` for `k ≥ 2`. -/
def ceilLog2 (k : Nat) : Nat :=
  if k ≤ 1 then 0 else log2Nat (k - 1) + 1

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one  : log2Nat 1 = 0 := by simp [log2Nat]
theorem log2Nat_ge2 (n : Nat) : log2Nat (n + 2) = 1 + log2Nat ((n + 2) / 2) := by simp [log2Nat]

theorem pow2_pos_nat (k : Nat) : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
theorem pow2_mono_nat {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := Nat.pow_le_pow_left h k

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    match n with
    | 0 => omega
    | 1 => simp [log2Nat]
    | m + 2 =>
      rw [log2Nat_ge2, Nat.add_comm 1, Nat.pow_succ]
      have hsub := ih ((m + 2) / 2) (by omega) (by omega)
      omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [log2Nat]
    | 1 => simp [log2Nat]
    | m + 2 =>
      rw [log2Nat_ge2]
      have hsub := ih ((m + 2) / 2) (by omega)
      have heq : 1 + log2Nat ((m + 2) / 2) + 1 = (log2Nat ((m + 2) / 2) + 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      omega

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    match a, b with
    | 0, _ => simp [log2Nat]
    | 1, _ => simp [log2Nat]
    | m + 2, 0 => omega
    | m + 2, 1 => omega
    | m + 2, k + 2 =>
      rw [log2Nat_ge2, log2Nat_ge2]
      have hsub := @ih ((m + 2) / 2) (by omega) ((k + 2) / 2) (by omega)
      omega

theorem log2Nat_pow2_sub_one : ∀ m : Nat, 1 ≤ m → log2Nat (2 ^ m - 1) = m - 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp [log2Nat]
    | succ j =>
      have hge2 : 2 ≤ 2 ^ (j + 2) - 1 := by
        have h4 : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hsub : 2 ^ (j + 2) - 1 = (2 ^ (j + 2) - 3) + 2 := by omega
      rw [hsub, log2Nat_ge2]
      have hdiv : ((2 ^ (j + 2) - 3) + 2) / 2 = 2 ^ (j + 1) - 1 := by
        have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) * 2 := Nat.pow_succ 2 (j + 1)
        have hp1 : 1 ≤ 2 ^ (j + 1) := pow2_pos_nat (j + 1)
        omega
      rw [hdiv, ih (by omega)]
      omega

theorem le_pow2_ceilLog2 {k : Nat} (hk : 1 ≤ k) : k ≤ 2 ^ ceilLog2 k := by
  unfold ceilLog2
  split
  · have : k = 1 := by omega
    subst this; simp
  · have hlt := lt_pow2_log2Nat_succ (k - 1)
    omega

theorem ceilLog2_pos {k : Nat} (hk : 2 ≤ k) : 1 ≤ ceilLog2 k := by
  unfold ceilLog2
  rw [if_neg (by omega)]
  omega

theorem ceilLog2_pow2 (m : Nat) : ceilLog2 (2 ^ m) = m := by
  cases m with
  | zero => simp [ceilLog2]
  | succ k =>
    unfold ceilLog2
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using h1
    rw [if_neg (by omega), log2Nat_pow2_sub_one (k + 1) (by omega)]
    omega


-- =============================================================================
-- PART 2: 1D Tropical Polynomials, Newton-Polygon Corner Duality, & `TropBij`
-- =============================================================================

/-- Strictly ascending predicate on `List Q`. -/
def QListStrictAsc : List Q → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ QListStrictAsc (b :: rest)

theorem qListStrictAsc_all_lt {a : Q} {rest : List Q} (h : QListStrictAsc (a :: rest)) :
    ∀ x ∈ rest, a < x := by
  induction rest generalizing a with
  | nil => intro _ hx; cases hx
  | cons b rest' ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hx' => exact Q.lt_trans h.1 (ih h.2 x hx')

theorem qListStrictAsc_tail {a : Q} {rest : List Q} (h : QListStrictAsc (a :: rest)) :
    QListStrictAsc rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2

theorem qListStrictAsc_filter {l : List Q} (h : QListStrictAsc l) (p : Q → Bool) :
    QListStrictAsc (l.filter p) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    have hrest := qListStrictAsc_tail h
    have hrec := ih hrest
    simp only [List.filter_cons]
    split
    · cases hf : rest.filter p with
      | nil => trivial
      | cons b bs =>
        have hmem : b ∈ rest := (List.mem_filter.mp (hf ▸ List.Mem.head _)).1
        exact ⟨qListStrictAsc_all_lt h b hmem, hf ▸ hrec⟩
    · exact hrec

theorem qListStrictAsc_map_mono {g : Q → Q}
    (hmono : ∀ x y, x < y → g x < g y) {l : List Q} (h : QListStrictAsc l) :
    QListStrictAsc (l.map g) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' => exact ⟨hmono a b h.1, ih h.2⟩

/-- Look up jump value at `u` in a sorted `(breakpoint, jump)` list. -/
def jumpAtList : List (Q × Int) → Q → Int
  | [], _ => 0
  | (b, j) :: rest, u => if u = b then j else jumpAtList rest u

theorem jumpAtList_zero_of_all_lt {bs : List (Q × Int)} {u : Q}
    (hlt : ∀ p ∈ bs, u < p.1) : jumpAtList bs u = 0 := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hne : u ≠ b := Q.ne_of_lt (hlt (b, j) (List.Mem.head _))
    simp only [jumpAtList, hne, ite_false]
    exact ih (fun q hq => hlt q (List.Mem.tail _ hq))

theorem jumpAtList_zero_of_not_mem {bs : List (Q × Int)} {u : Q}
    (hnm : u ∉ bs.map Prod.fst) : jumpAtList bs u = 0 := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    simp only [jumpAtList, hnm.1, ite_false]
    exact ih hnm.2

/-! ### 2.1 1D Tropical Polynomials, Tropical Rational Functions & Newton-Polygon Duality -/

/-- A 1D tropical monomial `k · u + c` (`k ∈ Int`, `c ∈ Q`). -/
structure TropTerm where
  slope : Int
  const : Q
  deriving DecidableEq

/-- Evaluate a single tropical monomial at `u ∈ Q`. -/
def evalTerm (t : TropTerm) (u : Q) : Q :=
  Q.ofInt t.slope * u + t.const

/-- Nonempty 1D Tropical Polynomial `τ(u) = max_i (k_i · u + c_i)`. -/
structure TropPoly where
  head : TropTerm
  tail : List TropTerm
  deriving DecidableEq

def TropPoly.toList (p : TropPoly) : List TropTerm := p.head :: p.tail

def evalPolyList : TropTerm → List TropTerm → Q → Q
  | t, [], u => evalTerm t u
  | t, t' :: rest, u => Q.qmax (evalTerm t u) (evalPolyList t' rest u)

/-- Exact max-plus evaluation `τ(u) = max_i (k_i · u + c_i)`. -/
def evalPoly (p : TropPoly) (u : Q) : Q :=
  evalPolyList p.head p.tail u

/-- 1D Tropical Rational Function `f(u) = τ_+(u) - τ_-(u)`. -/
structure TropRat where
  num : TropPoly
  den : TropPoly
  deriving DecidableEq

/-- Exact evaluation of a 1D tropical rational function. -/
def evalRat (r : TropRat) (u : Q) : Q :=
  evalPoly r.num u - evalPoly r.den u

/-- Outer edge normal (corner coordinate) between consecutive Newton vertices `(k_1, c_1)` and
    `(k_2, c_2)`: `u = (c_1 - c_2) / (k_2 - k_1)`. -/
def edgeCorner (t1 t2 : TropTerm) : Q :=
  (t1.const - t2.const) / Q.ofInt (t2.slope - t1.slope)

/-- Exact corner locus `corners(p)` of a Newton-polygon tropical polynomial: list of outer edge
    normals between consecutive vertices. -/
def newtonCornersAux : TropTerm → List TropTerm → List Q
  | _, [] => []
  | t1, t2 :: rest => edgeCorner t1 t2 :: newtonCornersAux t2 rest

def TropPoly.corners (p : TropPoly) : List Q :=
  newtonCornersAux p.head p.tail

/-- Last vertex of a nonempty `TropPoly`. -/
def lastTerm : TropTerm → List TropTerm → TropTerm
  | t, [] => t
  | _, t' :: rest => lastTerm t' rest

/-- Exact tropical degree (Newton-polygon lattice length) `deg(τ) = k_max - k_min`. -/
def tropDeg (p : TropPoly) : Nat :=
  ((lastTerm p.head p.tail).slope - p.head.slope).toNat

/-- Strictly ascending slopes predicate on a vertex list. -/
def SlopesStrictAsc : TropTerm → List TropTerm → Prop
  | _, [] => True
  | t1, t2 :: rest => t1.slope < t2.slope ∧ SlopesStrictAsc t2 rest

/-- Canonical Upper-Hull / Newton-Polygon predicate: strictly ascending integer slopes AND
    strictly ascending outer edge normals (`u_1 < u_2 < ... < u_m`). -/
def IsNewtonPoly (p : TropPoly) : Prop :=
  SlopesStrictAsc p.head p.tail ∧ QListStrictAsc p.corners

/-- Exact right-hand active slope `k_+(p, u)` along a Newton polygon. -/
def rightSlopeAux : TropTerm → List TropTerm → Q → Int
  | t1, [], _ => t1.slope
  | t1, t2 :: rest, u =>
    if u < edgeCorner t1 t2 then t1.slope else rightSlopeAux t2 rest u

def rightSlope (p : TropPoly) (u : Q) : Int :=
  rightSlopeAux p.head p.tail u

/-- Exact left-hand active slope `k_-(p, u)` along a Newton polygon. -/
def leftSlopeAux : TropTerm → List TropTerm → Q → Int
  | t1, [], _ => t1.slope
  | t1, t2 :: rest, u =>
    if u ≤ edgeCorner t1 t2 then t1.slope else leftSlopeAux t2 rest u

def leftSlope (p : TropPoly) (u : Q) : Int :=
  leftSlopeAux p.head p.tail u

/-- Exact tropical multiplicity `μ_p(u) = k_+(p, u) - k_-(p, u) ∈ Nat`. -/
def tropMult (p : TropPoly) (u : Q) : Nat :=
  (rightSlope p u - leftSlope p u).toNat

/-- Signed tropical multiplicity of a tropical rational function `r = (τ_+, τ_-)`:
    `μ_{τ_+}(u) - μ_{τ_-}(u) ∈ Int`. -/
def signedTropMult (r : TropRat) (u : Q) : Int :=
  (tropMult r.num u : Int) - (tropMult r.den u : Int)

private theorem edgeCorner_spec {t1 t2 : TropTerm} (hsl : t1.slope < t2.slope) :
    evalTerm t1 (edgeCorner t1 t2) = evalTerm t2 (edgeCorner t1 t2) ∧
    (∀ u : Q, u ≤ edgeCorner t1 t2 → evalTerm t2 u ≤ evalTerm t1 u) ∧
    (∀ u : Q, edgeCorner t1 t2 ≤ u → evalTerm t1 u ≤ evalTerm t2 u) := by
  have hd_pos : (0 : Q) < Q.ofInt (t2.slope - t1.slope) :=
    Q.pos_iff_num.mpr (by simp [Q.ofInt_num]; omega)
  have hd_ne : Q.ofInt (t2.slope - t1.slope) ≠ 0 := (Q.ne_of_lt hd_pos).symm
  have hdiff : ∀ u : Q, evalTerm t2 u - evalTerm t1 u =
      Q.ofInt (t2.slope - t1.slope) * (u - edgeCorner t1 t2) := by
    intro u
    unfold evalTerm edgeCorner
    rw [Q.mul_sub, Q.mul_comm (Q.ofInt (t2.slope - t1.slope)) ((t1.const - t2.const) / Q.ofInt (t2.slope - t1.slope)),
        Q.div_mul_cancel hd_ne, Q.ofInt_sub, Q.sub_mul]
    simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    calc
      Q.ofInt t2.slope * u + t2.const + (-(Q.ofInt t1.slope * u) + -t1.const)
        = (Q.ofInt t2.slope * u + -(Q.ofInt t1.slope * u)) + (t2.const + -t1.const) := by
            rw [Q.add_assoc (Q.ofInt t2.slope * u),
                ← Q.add_assoc t2.const, Q.add_comm t2.const (-(Q.ofInt t1.slope * u)),
                Q.add_assoc (-(Q.ofInt t1.slope * u)), ← Q.add_assoc (Q.ofInt t2.slope * u)]
      _ = (Q.ofInt t2.slope * u + -(Q.ofInt t1.slope * u)) + (-t1.const + t2.const) := by
            rw [Q.add_comm t2.const (-t1.const)]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hdiff (edgeCorner t1 t2)
    rw [Q.sub_self, Q.mul_zero] at h0
    have h1 := congrArg (fun x => x + evalTerm t1 (edgeCorner t1 t2)) h0
    simp only [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.zero_add] at h1
    exact h1.symm
  · intro u hu
    have hle : u - edgeCorner t1 t2 ≤ 0 := by
      have := Q.add_le_add_right hu (-edgeCorner t1 t2)
      rwa [Q.add_neg_cancel] at this
    have hmul := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt hd_pos)
    rw [Q.mul_zero, ← hdiff u] at hmul
    have h2 := Q.add_le_add_right hmul (evalTerm t1 u)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.zero_add] at h2
  · intro u hu
    have hge : 0 ≤ u - edgeCorner t1 t2 := Q.sub_nonneg.mpr hu
    have hmul := Q.mul_le_mul_of_nonneg_left hge (Q.le_of_lt hd_pos)
    rw [Q.mul_zero, ← hdiff u] at hmul
    exact Q.sub_nonneg.mp hmul

/-- Exact piecewise evaluation of a Newton-polygon tropical polynomial along its corners:
    if `u ≤ u_1`, `evalPoly = evalTerm head u`; otherwise it matches the active piece! -/
private theorem evalPolyList_le_first {t1 : TropTerm} {rest : List TropTerm}
    (hsl : SlopesStrictAsc t1 rest) (hasc : QListStrictAsc (newtonCornersAux t1 rest))
    {u : Q} (hu : ∀ c ∈ newtonCornersAux t1 rest, u ≤ c) :
    evalPolyList t1 rest u = evalTerm t1 u := by
  induction rest generalizing t1 with
  | nil => rfl
  | cons t2 rest' ih =>
    have hc1 : u ≤ edgeCorner t1 t2 := hu _ (List.Mem.head _)
    have hdom12 : evalTerm t2 u ≤ evalTerm t1 u := (edgeCorner_spec hsl.1).2.1 u hc1
    have hrec : evalPolyList t2 rest' u = evalTerm t2 u :=
      ih hsl.2 (qListStrictAsc_tail hasc) (fun c hc => hu c (List.Mem.tail _ hc))
    simp only [evalPolyList, hrec]
    exact Q.qmax_eq_left hdom12

/-- Exact Newton-polygon piecewise evaluation helper: on `u ≥ u_1`, the first term `t1` is
    dominated by the remaining polynomial! -/
private theorem evalPolyList_ge_first {t1 t2 : TropTerm} {rest : List TropTerm}
    (hsl : t1.slope < t2.slope) {u : Q} (hu : edgeCorner t1 t2 ≤ u) :
    evalPolyList t1 (t2 :: rest) u = evalPolyList t2 rest u := by
  simp only [evalPolyList]
  have h12 : evalTerm t1 u ≤ evalTerm t2 u := (edgeCorner_spec hsl).2.2 u hu
  have h2r : evalTerm t2 u ≤ evalPolyList t2 rest u := by
    cases rest with
    | nil => exact Q.le_refl _
    | cons _ _ => exact Q.le_qmax_left _ _
  exact Q.qmax_eq_right (Q.le_trans h12 h2r)

/-- **Exact Newton-Polygon / Corner-Locus Bijection (`newton_polygon_corner_duality`)**:
    For every Newton-polygon tropical polynomial `p` (`IsNewtonPoly p`) and every `u ∈ Q`,
    `u ∈ corners p ↔ 0 < tropMult p u`. -/
theorem newton_polygon_corner_duality {p : TropPoly} (hp : IsNewtonPoly p) (u : Q) :
    u ∈ p.corners ↔ 0 < tropMult p u := by
  unfold TropPoly.corners tropMult rightSlope leftSlope
  rcases p with ⟨t0, rest⟩
  rcases hp with ⟨hsl, hasc⟩
  induction rest generalizing t0 with
  | nil =>
    simp [newtonCornersAux, rightSlopeAux, leftSlopeAux]
  | cons t1 rest' ih =>
    have hrest_asc : QListStrictAsc (newtonCornersAux t1 rest') := qListStrictAsc_tail hasc
    simp only [newtonCornersAux, rightSlopeAux, leftSlopeAux, List.mem_cons]
    rcases Q.lt_trichotomy u (edgeCorner t0 t1) with hlt | heq | hgt
    · have hle : u ≤ edgeCorner t0 t1 := Q.le_of_lt hlt
      have hne : u ≠ edgeCorner t0 t1 := Q.ne_of_lt hlt
      have hnm : u ∉ newtonCornersAux t1 rest' := fun hm =>
        Q.lt_irrefl u (Q.lt_trans hlt (qListStrictAsc_all_lt hasc u hm))
      have hsub0 : t0.slope - t0.slope = 0 := by omega
      simp only [hlt, hle, hne, hnm, ite_true, false_or, hsub0]
      decide
    · subst heq
      have hnlt : ¬ (edgeCorner t0 t1 < edgeCorner t0 t1) := Q.lt_irrefl _
      have hle : edgeCorner t0 t1 ≤ edgeCorner t0 t1 := Q.le_refl _
      have hright_eq : rightSlopeAux t1 rest' (edgeCorner t0 t1) = t1.slope := by
        cases rest' with
        | nil => rfl
        | cons t2 rs =>
          simp only [rightSlopeAux]
          have hlt2 : edgeCorner t0 t1 < edgeCorner t1 t2 := hasc.1
          rw [if_pos hlt2]
      simp only [hnlt, hle, hright_eq, ite_true, ite_false, true_or, true_iff]
      have hlt_sl : t0.slope < t1.slope := hsl.1
      omega
    · have hnlt : ¬ (u < edgeCorner t0 t1) := fun h => Q.lt_irrefl u (Q.lt_trans h hgt)
      have hnle : ¬ (u ≤ edgeCorner t0 t1) := Q.not_le.mpr hgt
      have hne : u ≠ edgeCorner t0 t1 := (Q.ne_of_lt hgt).symm
      simp only [hnlt, hnle, hne, ite_false, false_or]
      exact ih t1 hsl.2 hrest_asc

/-- Exact telescoping multiplicity sum = tropical degree (`sum_tropMult_eq_tropDeg`). -/
theorem sum_tropMult_eq_tropDeg {p : TropPoly} (hp : IsNewtonPoly p) :
    (p.corners.map (tropMult p)).sum = tropDeg p := by
  unfold TropPoly.corners tropDeg
  rcases p with ⟨t0, rest⟩
  rcases hp with ⟨hsl, hasc⟩
  have hlast_ge : ∀ (b : TropTerm) (rs : List TropTerm), SlopesStrictAsc b rs →
      b.slope ≤ (lastTerm b rs).slope := by
    intro b rs
    induction rs generalizing b with
    | nil => intro _; exact Int.le_refl _
    | cons c cs ih2 => intro h; exact Int.le_trans (Int.le_of_lt h.1) (ih2 c h.2)
  have hmult_at : ∀ (a : TropTerm) (rs : List TropTerm),
      SlopesStrictAsc a rs → QListStrictAsc (newtonCornersAux a rs) →
      ((newtonCornersAux a rs).map (fun u => (rightSlopeAux a rs u - leftSlopeAux a rs u).toNat)).sum =
      ((lastTerm a rs).slope - a.slope).toNat := by
    intro a rs
    induction rs generalizing a with
    | nil =>
      intro _ _
      simp [newtonCornersAux, lastTerm]
    | cons b rs' ih =>
      intro hsl' hasc'
      have hrest_asc : QListStrictAsc (newtonCornersAux b rs') := qListStrictAsc_tail hasc'
      simp only [newtonCornersAux, List.map_cons, List.sum_cons, lastTerm]
      have hhead : (rightSlopeAux a (b :: rs') (edgeCorner a b) -
                    leftSlopeAux a (b :: rs') (edgeCorner a b)).toNat = (b.slope - a.slope).toNat := by
        simp only [rightSlopeAux, leftSlopeAux, Q.lt_irrefl, Q.le_refl, ite_true, ite_false]
        have hr : rightSlopeAux b rs' (edgeCorner a b) = b.slope := by
          cases rs' with
          | nil => rfl
          | cons c cs => simp only [rightSlopeAux, hasc'.1, ite_true]
        rw [hr]
      have htail_eq : (newtonCornersAux b rs').map
          (fun u => (rightSlopeAux a (b :: rs') u - leftSlopeAux a (b :: rs') u).toNat) =
          (newtonCornersAux b rs').map
          (fun u => (rightSlopeAux b rs' u - leftSlopeAux b rs' u).toNat) := by
        apply List.map_congr_left
        intro u hu
        have hgt : edgeCorner a b < u := qListStrictAsc_all_lt hasc' u hu
        have hnlt : ¬ (u < edgeCorner a b) := fun h => Q.lt_irrefl u (Q.lt_trans h hgt)
        have hnle : ¬ (u ≤ edgeCorner a b) := Q.not_le.mpr hgt
        simp only [rightSlopeAux, leftSlopeAux, hnlt, hnle, ite_false]
      rw [hhead, htail_eq, ih b hsl'.2 hrest_asc]
      have hba : a.slope < b.slope := hsl'.1
      have hlb : b.slope ≤ (lastTerm b rs').slope := hlast_ge b rs' hsl'.2
      omega
  exact hmult_at t0 rest hsl hasc

/-! ### 2.2 Hinge-to-Newton-Polygon Builder (`hingesToPoly`) -/

/-- Build a Newton-polygon tropical polynomial from initial slope `s`, intercept `c`, and strictly
    ascending positive slope-jumps `[(b_1, j_1), ..., (b_m, j_m)]` (`j_r > 0`). -/
def hingesToPolyTail (s : Int) (c : Q) : List (Q × Int) → List TropTerm
  | [] => []
  | (b, j) :: rest =>
    let s' := s + j
    let c' := c - Q.ofInt j * b
    ⟨s', c'⟩ :: hingesToPolyTail s' c' rest

def hingesToPoly (s0 : Int) (bs : List (Q × Int)) : TropPoly :=
  ⟨⟨s0, 0⟩, hingesToPolyTail s0 0 bs⟩

private theorem hingesToPolyTail_corners (s : Int) (c : Q) (bs : List (Q × Int))
    (hpos : ∀ p ∈ bs, 0 < p.2) :
    newtonCornersAux ⟨s, c⟩ (hingesToPolyTail s c bs) = bs.map Prod.fst := by
  induction bs generalizing s c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hj : 0 < j := hpos (b, j) (List.Mem.head _)
    simp only [hingesToPolyTail, newtonCornersAux, List.map_cons]
    congr 1
    · unfold edgeCorner
      dsimp only
      have hsd : s + j - s = j := by omega
      have hcd : c - (c - Q.ofInt j * b) = Q.ofInt j * b := by
        simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hjne : Q.ofInt j ≠ 0 := (Q.ne_of_lt (Q.pos_iff_num.mpr (by simp [Q.ofInt_num]; omega))).symm
      rw [hsd, hcd, Q.mul_comm (Q.ofInt j) b, Q.mul_div_cancel hjne]
    · exact ih (s + j) (c - Q.ofInt j * b) (fun q hq => hpos q (List.Mem.tail _ hq))

private theorem hingesToPolyTail_slopesAsc (s : Int) (c : Q) (bs : List (Q × Int))
    (hpos : ∀ p ∈ bs, 0 < p.2) :
    SlopesStrictAsc ⟨s, c⟩ (hingesToPolyTail s c bs) := by
  induction bs generalizing s c with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hj : 0 < j := hpos (b, j) (List.Mem.head _)
    exact ⟨by dsimp only; omega, ih (s + j) (c - Q.ofInt j * b) (fun q hq => hpos q (List.Mem.tail _ hq))⟩

theorem hingesToPoly_isNewtonPoly (s0 : Int) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) (hpos : ∀ p ∈ bs, 0 < p.2) :
    IsNewtonPoly (hingesToPoly s0 bs) := by
  refine ⟨hingesToPolyTail_slopesAsc s0 0 bs hpos, ?_⟩
  unfold TropPoly.corners hingesToPoly
  rw [hingesToPolyTail_corners s0 0 bs hpos]
  exact hasc

theorem corners_hingesToPoly (s0 : Int) (bs : List (Q × Int)) (hpos : ∀ p ∈ bs, 0 < p.2) :
    (hingesToPoly s0 bs).corners = bs.map Prod.fst :=
  hingesToPolyTail_corners s0 0 bs hpos

theorem tropDeg_hingesToPoly (s0 : Int) (bs : List (Q × Int)) (hpos : ∀ p ∈ bs, 0 < p.2) :
    tropDeg (hingesToPoly s0 bs) = (bs.map (fun p => p.2.natAbs)).sum := by
  unfold tropDeg hingesToPoly
  dsimp only
  suffices h : ∀ (s : Int) (c : Q) (l : List (Q × Int)), (∀ p ∈ l, 0 < p.2) →
      (lastTerm ⟨s, c⟩ (hingesToPolyTail s c l)).slope = s + (l.map Prod.snd).sum by
    rw [h s0 0 bs hpos]
    have hsum_nonneg : ∀ (l : List (Q × Int)), (∀ p ∈ l, 0 < p.2) →
        ((l.map Prod.snd).sum : Int) = ((l.map (fun p => p.2.natAbs)).sum : Nat) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        have hp := hl p (List.Mem.head _)
        have hr := ih (fun q hq => hl q (List.Mem.tail _ hq))
        simp only [List.map_cons, List.sum_cons, Int.natCast_add]
        omega
    have hs := hsum_nonneg bs hpos
    omega
  intro s c l
  induction l generalizing s c with
  | nil => intro _; simp [hingesToPolyTail, lastTerm]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    intro hl
    simp only [hingesToPolyTail, lastTerm, List.map_cons, List.sum_cons]
    rw [ih (s + j) (c - Q.ofInt j * b) (fun q hq => hl q (List.Mem.tail _ hq))]
    omega

theorem tropMult_hingesToPoly (s0 : Int) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) (hpos : ∀ p ∈ bs, 0 < p.2) (u : Q) :
    (tropMult (hingesToPoly s0 bs) u : Int) = jumpAtList bs u := by
  unfold tropMult hingesToPoly rightSlope leftSlope
  dsimp only
  suffices h : ∀ (s : Int) (c : Q) (l : List (Q × Int)),
      QListStrictAsc (l.map Prod.fst) → (∀ p ∈ l, 0 < p.2) →
      ((rightSlopeAux ⟨s, c⟩ (hingesToPolyTail s c l) u -
        leftSlopeAux ⟨s, c⟩ (hingesToPolyTail s c l) u).toNat : Int) = jumpAtList l u by
    exact h s0 0 bs hasc hpos
  intro s c l
  induction l generalizing s c with
  | nil => intro _ _; simp [hingesToPolyTail, rightSlopeAux, leftSlopeAux, jumpAtList]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    intro hasc' hpos'
    have hj : 0 < j := hpos' (b, j) (List.Mem.head _)
    have hrest_asc : QListStrictAsc (rest.map Prod.fst) := qListStrictAsc_tail hasc'
    have hrest_pos : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos' q (List.Mem.tail _ hq)
    have hcorner : edgeCorner ⟨s, c⟩ ⟨s + j, c - Q.ofInt j * b⟩ = b := by
      unfold edgeCorner; dsimp only
      have hsd : s + j - s = j := by omega
      have hcd : c - (c - Q.ofInt j * b) = Q.ofInt j * b := by
        simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hjne : Q.ofInt j ≠ 0 := (Q.ne_of_lt (Q.pos_iff_num.mpr (by simp [Q.ofInt_num]; omega))).symm
      rw [hsd, hcd, Q.mul_comm (Q.ofInt j) b, Q.mul_div_cancel hjne]
    simp only [hingesToPolyTail, rightSlopeAux, leftSlopeAux, hcorner, jumpAtList]
    rcases Q.lt_trichotomy u b with hlt | heq | hgt
    · have hle : u ≤ b := Q.le_of_lt hlt
      have hne : u ≠ b := Q.ne_of_lt hlt
      have hrest0 : jumpAtList rest u = 0 := jumpAtList_zero_of_all_lt (fun q hq =>
        Q.lt_trans hlt (qListStrictAsc_all_lt hasc' q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      simp only [hlt, hle, hne, hrest0, ite_true, ite_false]
      omega
    · subst heq
      have hright : rightSlopeAux ⟨s + j, c - Q.ofInt j * u⟩
          (hingesToPolyTail (s + j) (c - Q.ofInt j * u) rest) u = s + j := by
        cases rest with
        | nil => rfl
        | cons q qs =>
          rcases q with ⟨b2, j2⟩
          have hj2 : 0 < j2 := hrest_pos (b2, j2) (List.Mem.head _)
          have hc2 : edgeCorner ⟨s + j, c - Q.ofInt j * u⟩
              ⟨s + j + j2, c - Q.ofInt j * u - Q.ofInt j2 * b2⟩ = b2 := by
            unfold edgeCorner; dsimp only
            have hsd : s + j + j2 - (s + j) = j2 := by omega
            have hcd : (c - Q.ofInt j * u) - ((c - Q.ofInt j * u) - Q.ofInt j2 * b2) = Q.ofInt j2 * b2 := by
              rw [Q.sub_eq_add_neg (c - Q.ofInt j * u), Q.sub_eq_add_neg (c - Q.ofInt j * u),
                  Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
            have hj2ne : Q.ofInt j2 ≠ 0 := (Q.ne_of_lt (Q.pos_iff_num.mpr (by simp [Q.ofInt_num]; omega))).symm
            rw [hsd, hcd, Q.mul_comm (Q.ofInt j2) b2, Q.mul_div_cancel hj2ne]
          simp only [hingesToPolyTail, rightSlopeAux, hc2]
          have hlt2 : u < b2 := hasc'.1
          rw [if_pos hlt2]
      simp only [Q.lt_irrefl, Q.le_refl, hright, ite_true, ite_false]
      omega
    · have hnlt : ¬ (u < b) := fun h => Q.lt_irrefl u (Q.lt_trans h hgt)
      have hnle : ¬ (u ≤ b) := Q.not_le.mpr hgt
      have hne : u ≠ b := (Q.ne_of_lt hgt).symm
      simp only [hnlt, hnle, hne, ite_false]
      exact ih (s + j) (c - Q.ofInt j * b) hrest_asc hrest_pos

/-! ### 2.3 1D Tropical Rational Bijections (`TropBij`) & Canonical Decomposition -/

/-- A 1D piecewise-linear Tropical Rational Bijection `f : Q → Q` with dyadic slopes `2^{e_r}`
    and finitely many strictly ascending breakpoints `(b_r, Δe_r)` (`Δe_r ≠ 0`). -/
structure TropBij where
  e0     : Int
  c0     : Q
  breaks : List (Q × Int)
  deriving DecidableEq

/-- Well-formedness: strictly ascending breakpoints with non-zero integer log-slope jumps. -/
def TropBij.WF (f : TropBij) : Prop :=
  QListStrictAsc (f.breaks.map Prod.fst) ∧ ∀ p ∈ f.breaks, p.2 ≠ 0

/-- Sum of log-slope jumps strictly left of `u`. -/
def expSumLt : List (Q × Int) → Q → Int
  | [], _ => 0
  | (b, j) :: rest, u => (if b < u then j else 0) + expSumLt rest u

/-- Sum of log-slope jumps at or left of `u`. -/
def expSumLe : List (Q × Int) → Q → Int
  | [], _ => 0
  | (b, j) :: rest, u => (if b ≤ u then j else 0) + expSumLe rest u

/-- Exact left log-slope `log_2(f'_-(u))`. -/
def TropBij.leftExp (f : TropBij) (u : Q) : Int := f.e0 + expSumLt f.breaks u

/-- Exact right log-slope `log_2(f'_+(u))`. -/
def TropBij.rightExp (f : TropBij) (u : Q) : Int := f.e0 + expSumLe f.breaks u

/-- Exact Breakpoint 1-Cocycle `J_f(u) = log_2(f'_+(u)) - log_2(f'_-(u)) ∈ Int` (`35B`). -/
def TropBij.jumpAt (f : TropBij) (u : Q) : Int := jumpAtList f.breaks u

/-- Corner locus `corners(f)` of a 1D tropical rational bijection `f`. -/
def TropBij.corners (f : TropBij) : List Q := f.breaks.map Prod.fst

/-- Positive-jump Newton polygon `τ_+` of `f`. -/
def TropBij.decompPos (f : TropBij) : TropPoly :=
  hingesToPoly f.e0 (f.breaks.filter (fun p => decide (0 < p.2)))

/-- Negative-jump Newton polygon `τ_-` of `f`. -/
def TropBij.decompNeg (f : TropBij) : TropPoly :=
  hingesToPoly 0 ((f.breaks.filter (fun p => decide (p.2 < 0))).map (fun p => (p.1, -p.2)))

/-- Canonical 1D Tropical Rational Function `logTropRat f = (τ_+, τ_-)` representing `log_2 f'`. -/
def TropBij.logTropRat (f : TropBij) : TropRat := ⟨f.decompPos, f.decompNeg⟩

/-- Exact tropical corner count `B_trop(f) := |corners(τ_+)| + |corners(τ_-)|` (`= |corners(f)|`). -/
def TropBij.B_trop (f : TropBij) : Nat :=
  f.logTropRat.num.corners.length + f.logTropRat.den.corners.length

/-- Exact tropical degree / variation `V_trop(f) := deg(τ_+) + deg(τ_-) = ∑_u |J_f(u)|`. -/
def TropBij.V_trop (f : TropBij) : Nat :=
  tropDeg f.logTropRat.num + tropDeg f.logTropRat.den

/-- Exact affine piece count `P_trop(f) := B_trop(f) + 1` (matching `W_sem`). -/
def TropBij.P_trop (f : TropBij) : Nat := f.B_trop + 1

private theorem filter_pos_asc (bs : List (Q × Int)) (h : QListStrictAsc (bs.map Prod.fst)) :
    QListStrictAsc ((bs.filter (fun p => decide (0 < p.2))).map Prod.fst) := by
  induction bs with
  | nil => trivial
  | cons p rest ih =>
    have hrest := qListStrictAsc_tail h
    have hrec := ih hrest
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons]
      cases hf : (rest.filter (fun q => decide (0 < q.2))).map Prod.fst with
      | nil => trivial
      | cons b bs' =>
        have hmem : b ∈ rest.map Prod.fst := by
          have hm := List.mem_map.mp (hf ▸ List.Mem.head _)
          rcases hm with ⟨q, hq, rfl⟩
          exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩
        exact ⟨qListStrictAsc_all_lt h b hmem, hf ▸ hrec⟩
    · exact hrec

private theorem filter_neg_asc (bs : List (Q × Int)) (h : QListStrictAsc (bs.map Prod.fst)) :
    QListStrictAsc (((bs.filter (fun p => decide (p.2 < 0))).map (fun p => (p.1, -p.2))).map Prod.fst) := by
  rw [List.map_map]
  have hcomp : (Prod.fst ∘ fun p : Q × Int => (p.1, -p.2)) = Prod.fst := rfl
  rw [hcomp]
  induction bs with
  | nil => trivial
  | cons p rest ih =>
    have hrest := qListStrictAsc_tail h
    have hrec := ih hrest
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons]
      cases hf : (rest.filter (fun q => decide (q.2 < 0))).map Prod.fst with
      | nil => trivial
      | cons b bs' =>
        have hmem : b ∈ rest.map Prod.fst := by
          have hm := List.mem_map.mp (hf ▸ List.Mem.head _)
          rcases hm with ⟨q, hq, rfl⟩
          exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩
        exact ⟨qListStrictAsc_all_lt h b hmem, hf ▸ hrec⟩
    · exact hrec

private theorem jumpAtList_pos_sub_neg (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) (u : Q) :
    jumpAtList (bs.filter (fun p => decide (0 < p.2))) u -
    jumpAtList ((bs.filter (fun p => decide (p.2 < 0))).map (fun p => (p.1, -p.2))) u =
    jumpAtList bs u := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest := qListStrictAsc_tail hasc
    have hih := ih hrest
    simp only [List.filter_cons, jumpAtList]
    by_cases hpos : 0 < j
    · have hnneg : ¬ (j < 0) := by omega
      rw [decide_eq_true hpos, decide_eq_false hnneg, if_pos rfl, if_neg Bool.false_ne_true]
      simp only [jumpAtList]
      by_cases hub : u = b
      · subst hub
        have hnm : u ∉ ((rest.filter (fun q => decide (q.2 < 0))).map (fun q => (q.1, -q.2))).map Prod.fst := by
          intro hm
          rw [List.map_map] at hm
          rcases List.mem_map.mp hm with ⟨q, hq, hqu⟩
          have hqr : q.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩
          have hlt : u < q.1 := qListStrictAsc_all_lt hasc q.1 hqr
          have hqeq : q.1 = u := hqu
          rw [hqeq] at hlt; exact Q.lt_irrefl u hlt
        rw [if_pos rfl, if_pos rfl, jumpAtList_zero_of_not_mem hnm]; omega
      · rw [if_neg hub, if_neg hub]; exact hih
    · by_cases hneg : j < 0
      · rw [decide_eq_false hpos, decide_eq_true hneg, if_neg Bool.false_ne_true, if_pos rfl]
        simp only [List.map_cons, jumpAtList]
        by_cases hub : u = b
        · subst hub
          have hnm : u ∉ (rest.filter (fun q => decide (0 < q.2))).map Prod.fst := by
            intro hm
            rcases List.mem_map.mp hm with ⟨q, hq, hqu⟩
            have hqr : q.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩
            have hlt : u < q.1 := qListStrictAsc_all_lt hasc q.1 hqr
            rw [hqu] at hlt; exact Q.lt_irrefl u hlt
          rw [if_pos rfl, if_pos rfl, jumpAtList_zero_of_not_mem hnm]; omega
        · rw [if_neg hub, if_neg hub]; exact hih
      · have hj0 : j = 0 := by omega
        rw [decide_eq_false hpos, decide_eq_false hneg, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        by_cases hub : u = b
        · subst hub
          have hnm1 : u ∉ (rest.filter (fun q => decide (0 < q.2))).map Prod.fst := by
            intro hm
            rcases List.mem_map.mp hm with ⟨q, hq, hqu⟩
            have hlt : u < q.1 := qListStrictAsc_all_lt hasc q.1
              (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
            rw [hqu] at hlt; exact Q.lt_irrefl u hlt
          have hnm2 : u ∉ ((rest.filter (fun q => decide (q.2 < 0))).map (fun q => (q.1, -q.2))).map Prod.fst := by
            intro hm
            rw [List.map_map] at hm
            rcases List.mem_map.mp hm with ⟨q, hq, hqu⟩
            have hlt : u < q.1 := qListStrictAsc_all_lt hasc q.1
              (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
            have hqeq : q.1 = u := hqu
            rw [hqeq] at hlt; exact Q.lt_irrefl u hlt
          rw [if_pos rfl, jumpAtList_zero_of_not_mem hnm1, jumpAtList_zero_of_not_mem hnm2, hj0]
          rfl
        · rw [if_neg hub]; exact hih

private theorem length_filter_pos_add_neg (bs : List (Q × Int)) (hne : ∀ p ∈ bs, p.2 ≠ 0) :
    (bs.filter (fun p => decide (0 < p.2))).length +
    (bs.filter (fun p => decide (p.2 < 0))).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    have hp := hne p (List.Mem.head _)
    have hih := ih (fun q hq => hne q (List.Mem.tail _ hq))
    simp only [List.filter_cons, List.length_cons]
    by_cases hpos : 0 < p.2
    · have hnn : ¬ (p.2 < 0) := by omega
      rw [decide_eq_true hpos, decide_eq_false hnn, if_pos rfl, if_neg Bool.false_ne_true]
      simp only [List.length_cons]; omega
    · have hneg : p.2 < 0 := by omega
      rw [decide_eq_false hpos, decide_eq_true hneg, if_neg Bool.false_ne_true, if_pos rfl]
      simp only [List.length_cons]; omega

private theorem sum_natAbs_filter_pos_add_neg (bs : List (Q × Int)) (hne : ∀ p ∈ bs, p.2 ≠ 0) :
    ((bs.filter (fun p => decide (0 < p.2))).map (fun p => p.2.natAbs)).sum +
    (((bs.filter (fun p => decide (p.2 < 0))).map (fun p => (p.1, -p.2))).map (fun p => p.2.natAbs)).sum =
    (bs.map (fun p => p.2.natAbs)).sum := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    have hp := hne p (List.Mem.head _)
    have hih := ih (fun q hq => hne q (List.Mem.tail _ hq))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hpos : 0 < p.2
    · have hnn : ¬ (p.2 < 0) := by omega
      rw [decide_eq_true hpos, decide_eq_false hnn, if_pos rfl, if_neg Bool.false_ne_true]
      simp only [List.map_cons, List.sum_cons]; omega
    · have hneg : p.2 < 0 := by omega
      rw [decide_eq_false hpos, decide_eq_true hneg, if_neg Bool.false_ne_true, if_pos rfl]
      simp only [List.map_cons, List.sum_cons, Int.natAbs_neg]; omega

/-- **Exact Tropical Duality for `TropBij` (`TropBij.logTropRat_duality`)**:
    For EVERY well-formed 1D tropical rational bijection `f : TropBij`:
    1. Both `τ_+` and `τ_-` of `logTropRat f` are canonical Newton polygons (`IsNewtonPoly`),
    2. Their corner loci are disjoint (`corners τ_+ ∩ corners τ_- = ∅`),
    3. `signedTropMult (logTropRat f) u = J_f(u) = f.rightExp u - f.leftExp u` for ALL `u ∈ Q`,
    4. `B_trop(f) = |corners(τ_+)| + |corners(τ_-)| = |corners(f)| = f.breaks.length`,
    5. `V_trop(f) = deg(τ_+) + deg(τ_-) = ∑_u |J_f(u)|`. -/
theorem TropBij.logTropRat_duality {f : TropBij} (hwf : f.WF) :
    IsNewtonPoly f.logTropRat.num ∧
    IsNewtonPoly f.logTropRat.den ∧
    (∀ u : Q, ¬ (u ∈ f.logTropRat.num.corners ∧ u ∈ f.logTropRat.den.corners)) ∧
    (∀ u : Q, signedTropMult f.logTropRat u = f.jumpAt u) ∧
    f.B_trop = f.breaks.length ∧
    f.V_trop = (f.breaks.map (fun p => p.2.natAbs)).sum := by
  have hpos_p : ∀ p ∈ f.breaks.filter (fun p => decide (0 < p.2)), 0 < p.2 := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have hpos_n : ∀ p ∈ (f.breaks.filter (fun p => decide (p.2 < 0))).map (fun p => (p.1, -p.2)), 0 < p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hqn : q.2 < 0 := of_decide_eq_true (List.mem_filter.mp hq).2
    show 0 < -q.2; omega
  have hnp_pos : IsNewtonPoly f.decompPos :=
    hingesToPoly_isNewtonPoly f.e0 _ (filter_pos_asc f.breaks hwf.1) hpos_p
  have hnp_neg : IsNewtonPoly f.decompNeg :=
    hingesToPoly_isNewtonPoly 0 _ (filter_neg_asc f.breaks hwf.1) hpos_n
  have hcor_pos : f.decompPos.corners = (f.breaks.filter (fun p => decide (0 < p.2))).map Prod.fst :=
    corners_hingesToPoly f.e0 _ hpos_p
  have hcor_neg : f.decompNeg.corners = (f.breaks.filter (fun p => decide (p.2 < 0))).map Prod.fst := by
    unfold TropBij.decompNeg
    rw [corners_hingesToPoly 0 _ hpos_n, List.map_map]
    rfl
  have hdisj : ∀ u : Q, ¬ (u ∈ f.decompPos.corners ∧ u ∈ f.decompNeg.corners) := by
    intro u ⟨h1, h2⟩
    rw [hcor_pos] at h1
    rw [hcor_neg] at h2
    rcases List.mem_map.mp h1 with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨p2, hp2, heq⟩
    have hm1 := List.mem_filter.mp hp1
    have hm2 := List.mem_filter.mp hp2
    have hgt1 : 0 < p1.2 := of_decide_eq_true hm1.2
    have hlt2 : p2.2 < 0 := of_decide_eq_true hm2.2
    -- Two entries in strictly ascending `f.breaks` with equal `.1` must be identical!
    have huniq : ∀ (l : List (Q × Int)), QListStrictAsc (l.map Prod.fst) →
        ∀ a b, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
      intro l
      induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons x xs ih =>
        intro hasc a b ha hb hab
        cases ha with
        | head =>
          cases hb with
          | head => rfl
          | tail _ hb' =>
            have hlt := qListStrictAsc_all_lt hasc b.1 (List.mem_map.mpr ⟨b, hb', rfl⟩)
            exact absurd hab (Q.ne_of_lt hlt)
        | tail _ ha' =>
          cases hb with
          | head =>
            have hlt := qListStrictAsc_all_lt hasc a.1 (List.mem_map.mpr ⟨a, ha', rfl⟩)
            exact absurd hab.symm (Q.ne_of_lt hlt)
          | tail _ hb' => exact ih (qListStrictAsc_tail hasc) a b ha' hb' hab
    have hp12 : p1 = p2 := huniq f.breaks hwf.1 p1 p2 hm1.1 hm2.1 heq.symm
    rw [hp12] at hgt1; omega
  have hmult : ∀ u : Q, signedTropMult f.logTropRat u = f.jumpAt u := by
    intro u
    unfold signedTropMult TropBij.logTropRat TropBij.decompPos TropBij.decompNeg TropBij.jumpAt
    dsimp only
    rw [tropMult_hingesToPoly f.e0 _ (filter_pos_asc f.breaks hwf.1) hpos_p u,
        tropMult_hingesToPoly 0 _ (filter_neg_asc f.breaks hwf.1) hpos_n u]
    exact jumpAtList_pos_sub_neg f.breaks hwf.1 u
  have hB : f.B_trop = f.breaks.length := by
    unfold TropBij.B_trop TropBij.logTropRat
    dsimp only
    rw [hcor_pos, hcor_neg, List.length_map, List.length_map]
    exact length_filter_pos_add_neg f.breaks hwf.2
  have hV : f.V_trop = (f.breaks.map (fun p => p.2.natAbs)).sum := by
    unfold TropBij.V_trop TropBij.logTropRat TropBij.decompPos TropBij.decompNeg
    dsimp only
    rw [tropDeg_hingesToPoly f.e0 _ hpos_p, tropDeg_hingesToPoly 0 _ hpos_n]
    exact sum_natAbs_filter_pos_add_neg f.breaks hwf.2
  exact ⟨hnp_pos, hnp_neg, hdisj, hmult, hB, hV⟩

/-- Exact identity `rightExp - leftExp = jumpAt`. -/
theorem TropBij.rightExp_sub_leftExp {f : TropBij} (hwf : f.WF) (u : Q) :
    f.rightExp u - f.leftExp u = f.jumpAt u := by
  unfold TropBij.rightExp TropBij.leftExp TropBij.jumpAt
  suffices h : ∀ (bs : List (Q × Int)), QListStrictAsc (bs.map Prod.fst) →
      expSumLe bs u - expSumLt bs u = jumpAtList bs u by
    have := h f.breaks hwf.1; omega
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro hasc
    rcases p with ⟨b, j⟩
    have hih := ih (qListStrictAsc_tail hasc)
    simp only [expSumLe, expSumLt, jumpAtList]
    rcases Q.lt_trichotomy b u with hlt | heq | hgt
    · have hle : b ≤ u := Q.le_of_lt hlt
      have hne : u ≠ b := (Q.ne_of_lt hlt).symm
      simp only [hlt, hle, hne, ite_true, ite_false]; omega
    · subst heq
      have hrest0 : expSumLe rest b = 0 ∧ expSumLt rest b = 0 := by
        have hall : ∀ q ∈ rest, b < q.1 := fun q hq =>
          qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        clear ih hih hasc
        induction rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons q qs ihq =>
          have hqb : b < q.1 := hall q (List.Mem.head _)
          have h1 : ¬ (q.1 ≤ b) := Q.not_le.mpr hqb
          have h2 : ¬ (q.1 < b) := fun hlt' => Q.lt_irrefl b (Q.lt_trans hqb hlt')
          have hr := ihq (fun x hx => hall x (List.Mem.tail _ hx))
          simp [expSumLe, expSumLt, h1, h2, hr.1, hr.2]
      simp only [Q.le_refl, Q.lt_irrefl, ite_true, ite_false, hrest0.1, hrest0.2]; omega
    · have hnle : ¬ (b ≤ u) := Q.not_le.mpr hgt
      have hnlt : ¬ (b < u) := fun hlt' => Q.lt_irrefl u (Q.lt_trans hgt hlt')
      have hne : u ≠ b := Q.ne_of_lt hgt
      simp only [hnle, hnlt, hne, ite_false]; omega

/-- `B_trop(f) ≤ V_trop(f)` unconditionally (each corner has `|J_f(u)| ≥ 1`). -/
theorem TropBij.B_trop_le_V_trop {f : TropBij} (hwf : f.WF) : f.B_trop ≤ f.V_trop := by
  have hd := f.logTropRat_duality hwf
  rw [hd.2.2.2.2.1, hd.2.2.2.2.2]
  have haux : ∀ (l : List (Q × Int)), (∀ p ∈ l, p.2 ≠ 0) →
      l.length ≤ (l.map (fun p => p.2.natAbs)).sum := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_le 0
    | cons p rest ih =>
      intro hl
      have hp : 1 ≤ p.2.natAbs := Int.natAbs_pos.mpr (hl p (List.Mem.head _))
      have hr := ih (fun q hq => hl q (List.Mem.tail _ hq))
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  exact haux f.breaks hwf.2

/-! ### 2.4 Piecewise-Affine Evaluation, Strict Monotonicity, Inverse, Lift, Composition, & Power -/

def evalBijAux (e : Int) (c : Q) : List (Q × Int) → Q → Q
  | [], u => Q.pow2 e * u + c
  | (b, j) :: rest, u =>
    if u ≤ b then Q.pow2 e * u + c
    else
      let y_b := Q.pow2 e * b + c
      let e' := e + j
      let c' := y_b - Q.pow2 e' * b
      evalBijAux e' c' rest u

/-- Exact evaluation of a 1D tropical rational bijection `f : TropBij` at `u ∈ Q`. -/
def evalBij (f : TropBij) (u : Q) : Q :=
  evalBijAux f.e0 f.c0 f.breaks u

private theorem evalBijAux_le_all (e : Int) (c : Q) (bs : List (Q × Int)) {u : Q}
    (hle : ∀ p ∈ bs, u ≤ p.1) : evalBijAux e c bs u = Q.pow2 e * u + c := by
  cases bs with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨b, j⟩
    simp only [evalBijAux, hle (b, j) (List.Mem.head _), ite_true]

theorem evalBijAux_strictMono (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) {u1 u2 : Q} (hlt : u1 < u2) :
    evalBijAux e c bs u1 < evalBijAux e c bs u2 := by
  induction bs generalizing e c u1 u2 with
  | nil => exact Q.add_lt_add_right (Q.mul_lt_mul_of_pos_left hlt (Q.pow2_pos e)) c
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest := qListStrictAsc_tail hasc
    simp only [evalBijAux]
    by_cases h1 : u1 ≤ b
    · by_cases h2 : u2 ≤ b
      · simp only [h1, h2, ite_true]
        exact Q.add_lt_add_right (Q.mul_lt_mul_of_pos_left hlt (Q.pow2_pos e)) c
      · simp only [h1, h2, ite_true, ite_false]
        have hbu2 : b < u2 := Q.not_le.mp h2
        have hle_b : Q.pow2 e * u1 + c ≤ Q.pow2 e * b + c :=
          Q.add_le_add_right (Q.mul_le_mul_of_nonneg_left h1 (Q.le_of_lt (Q.pow2_pos e))) c
        have hstart : evalBijAux (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) rest b =
            Q.pow2 e * b + c := by
          rw [evalBijAux_le_all]
          · rw [Q.sub_eq_add_neg, Q.add_comm (Q.pow2 e * b + c), ← Q.add_assoc,
                Q.add_neg_cancel, Q.zero_add]
          · intro q hq
            exact Q.le_of_lt (qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
        have hgt_b := ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) hrest hbu2
        rw [hstart] at hgt_b
        exact Q.lt_of_le_of_lt hle_b hgt_b
    · have h2 : ¬ (u2 ≤ b) := fun hu2 => h1 (Q.le_trans (Q.le_of_lt hlt) hu2)
      simp only [h1, h2, ite_false]
      exact ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) hrest hlt

theorem evalBij_strictMono {f : TropBij} (hwf : f.WF) {u1 u2 : Q} (hlt : u1 < u2) :
    evalBij f u1 < evalBij f u2 :=
  evalBijAux_strictMono f.e0 f.c0 f.breaks hwf.1 hlt

theorem evalBij_mono {f : TropBij} (hwf : f.WF) {u1 u2 : Q} (hle : u1 ≤ u2) :
    evalBij f u1 ≤ evalBij f u2 := by
  rcases Q.lt_trichotomy u1 u2 with hlt | rfl | hgt
  · exact Q.le_of_lt (evalBij_strictMono hwf hlt)
  · exact Q.le_refl _
  · exact absurd (Q.lt_of_le_of_lt hle hgt) (Q.lt_irrefl _)

theorem evalBij_inj {f : TropBij} (hwf : f.WF) {u1 u2 : Q}
    (heq : evalBij f u1 = evalBij f u2) : u1 = u2 := by
  rcases Q.lt_trichotomy u1 u2 with hlt | h | hgt
  · exact absurd heq (Q.ne_of_lt (evalBij_strictMono hwf hlt))
  · exact h
  · exact absurd heq.symm (Q.ne_of_lt (evalBij_strictMono hwf hgt))

/-- Identity tropical rational bijection `id(u) = u`. -/
def idBij : TropBij := ⟨0, 0, []⟩

theorem idBij_wf : idBij.WF := ⟨trivial, fun _ h => by cases h⟩
theorem evalBij_id (u : Q) : evalBij idBij u = u := by
  simp [evalBij, evalBijAux, idBij, Q.pow2_zero, Q.one_mul, Q.add_zero]
theorem idBij_B_trop : idBij.B_trop = 0 := rfl
theorem idBij_V_trop : idBij.V_trop = 0 := rfl
theorem idBij_P_trop : idBij.P_trop = 1 := rfl

/-- Constructive inverse `invBij f = f⁻¹` of any 1D tropical rational bijection. -/
def invBreaksAux (e : Int) (c : Q) : List (Q × Int) → List (Q × Int)
  | [] => []
  | (b, j) :: rest =>
    let y_b := Q.pow2 e * b + c
    let e' := e + j
    let c' := y_b - Q.pow2 e' * b
    (y_b, -j) :: invBreaksAux e' c' rest

def invBij (f : TropBij) : TropBij :=
  ⟨-f.e0, -(Q.pow2 (-f.e0) * f.c0), invBreaksAux f.e0 f.c0 f.breaks⟩

private theorem invBreaksAux_eq_map (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) :
    invBreaksAux e c bs = bs.map (fun p => (evalBijAux e c bs p.1, -p.2)) := by
  induction bs generalizing e c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest := qListStrictAsc_tail hasc
    simp only [invBreaksAux, List.map_cons]
    congr 1
    · simp [evalBijAux, Q.le_refl]
    · rw [ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) hrest]
      apply List.map_congr_left
      intro q hq
      have hgt : b < q.1 := qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp [evalBijAux, Q.not_le.mpr hgt]

theorem invBij_wf {f : TropBij} (hwf : f.WF) : (invBij f).WF := by
  have heq : (invBij f).breaks = f.breaks.map (fun p => (evalBij f p.1, -p.2)) :=
    invBreaksAux_eq_map f.e0 f.c0 f.breaks hwf.1
  constructor
  · rw [heq, List.map_map]
    have hcomp : (Prod.fst ∘ fun p : Q × Int => (evalBij f p.1, -p.2)) = evalBij f ∘ Prod.fst := rfl
    rw [hcomp, ← List.map_map]
    exact qListStrictAsc_map_mono (fun _ _ h => evalBij_strictMono hwf h) hwf.1
  · intro p hp
    rw [heq] at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hne := hwf.2 q hq
    show -q.2 ≠ 0; omega

private theorem inv_step_intercept (e j : Int) (c b : Q) :
    let y_b := Q.pow2 e * b + c
    let e' := e + j
    let c' := y_b - Q.pow2 e' * b
    (Q.pow2 (-e) * y_b + -(Q.pow2 (-e) * c)) - Q.pow2 (-e + -j) * y_b =
    -(Q.pow2 (-e') * c') := by
  dsimp only
  have hxb : Q.pow2 (-e) * (Q.pow2 e * b + c) + -(Q.pow2 (-e) * c) = b := by
    rw [Q.left_distrib, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul,
        Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  have hneg_exp : -e + -j = -(e + j) := by omega
  rw [hxb, hneg_exp, Q.mul_sub, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul,
      Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]

private theorem evalBijAux_inv_left (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) (u : Q) :
    evalBijAux (-e) (-(Q.pow2 (-e) * c)) (invBreaksAux e c bs) (evalBijAux e c bs u) = u := by
  induction bs generalizing e c with
  | nil =>
    simp only [invBreaksAux, evalBijAux]
    rw [Q.left_distrib, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul,
        Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest := qListStrictAsc_tail hasc
    simp only [invBreaksAux, evalBijAux]
    by_cases hub : u ≤ b
    · simp only [hub, ite_true]
      have hy : Q.pow2 e * u + c ≤ Q.pow2 e * b + c :=
        Q.add_le_add_right (Q.mul_le_mul_of_nonneg_left hub (Q.le_of_lt (Q.pow2_pos e))) c
      rw [if_pos hy, Q.left_distrib, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul,
          Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    · simp only [hub, ite_false]
      have hbu : b < u := Q.not_le.mp hub
      have hstart : evalBijAux (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) rest b =
          Q.pow2 e * b + c := by
        rw [evalBijAux_le_all]
        · rw [Q.sub_eq_add_neg, Q.add_comm (Q.pow2 e * b + c), ← Q.add_assoc,
              Q.add_neg_cancel, Q.zero_add]
        · intro q hq
          exact Q.le_of_lt (qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
      have hy_gt : Q.pow2 e * b + c <
          evalBijAux (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) rest u := by
        have hm := evalBijAux_strictMono (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) rest hrest hbu
        rwa [hstart] at hm
      rw [if_neg (Q.not_le.mpr hy_gt)]
      have hneg_exp : -e + -j = -(e + j) := by omega
      have hstep := inv_step_intercept e j c b
      dsimp only at hstep
      rw [hstep, hneg_exp]
      exact ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) hrest

theorem evalBij_inv_left {f : TropBij} (hwf : f.WF) (u : Q) :
    evalBij (invBij f) (evalBij f u) = u :=
  evalBijAux_inv_left f.e0 f.c0 f.breaks hwf.1 u

theorem invBij_invBij {f : TropBij} (hwf : f.WF) : invBij (invBij f) = f := by
  have he : -(-f.e0) = f.e0 := by omega
  have hc : -(Q.pow2 (-(-f.e0)) * -(Q.pow2 (-f.e0) * f.c0)) = f.c0 := by
    rw [he, Q.mul_neg, Q.neg_neg, ← Q.mul_assoc, Q.pow2_mul_neg, Q.one_mul]
  have hb : invBreaksAux (-f.e0) (-(Q.pow2 (-f.e0) * f.c0)) (invBreaksAux f.e0 f.c0 f.breaks) =
      f.breaks := by
    have h1 := invBreaksAux_eq_map (-f.e0) (-(Q.pow2 (-f.e0) * f.c0))
      (invBreaksAux f.e0 f.c0 f.breaks) (invBij_wf hwf).1
    have h2 := invBreaksAux_eq_map f.e0 f.c0 f.breaks hwf.1
    have hcomp : ((fun p : Q × Int =>
        (evalBijAux (-f.e0) (-(Q.pow2 (-f.e0) * f.c0)) (invBreaksAux f.e0 f.c0 f.breaks) p.1, -p.2)) ∘
        fun p : Q × Int => (evalBijAux f.e0 f.c0 f.breaks p.1, -p.2)) = id := by
      funext ⟨x, j⟩
      change (evalBij (invBij f) (evalBij f x), -(-j)) = (x, j)
      rw [evalBij_inv_left hwf x]
      have hj : -(-j) = j := by omega
      rw [hj]
    calc
      invBreaksAux (-f.e0) (-(Q.pow2 (-f.e0) * f.c0)) (invBreaksAux f.e0 f.c0 f.breaks)
        = (invBreaksAux f.e0 f.c0 f.breaks).map
            (fun p => (evalBijAux (-f.e0) (-(Q.pow2 (-f.e0) * f.c0)) (invBreaksAux f.e0 f.c0 f.breaks) p.1, -p.2)) := h1
      _ = (f.breaks.map (fun p => (evalBijAux f.e0 f.c0 f.breaks p.1, -p.2))).map
            (fun p => (evalBijAux (-f.e0) (-(Q.pow2 (-f.e0) * f.c0)) (invBreaksAux f.e0 f.c0 f.breaks) p.1, -p.2)) := by
              rw [h2]
      _ = f.breaks.map
            ((fun p => (evalBijAux (-f.e0) (-(Q.pow2 (-f.e0) * f.c0)) (invBreaksAux f.e0 f.c0 f.breaks) p.1, -p.2)) ∘
             fun p => (evalBijAux f.e0 f.c0 f.breaks p.1, -p.2)) := List.map_map
      _ = f.breaks := by rw [hcomp, List.map_id]
  cases f
  simp only [invBij] at he hc hb ⊢
  rw [hc, he, hb]

theorem evalBij_inv_right {f : TropBij} (hwf : f.WF) (y : Q) :
    evalBij f (evalBij (invBij f) y) = y := by
  have h := evalBij_inv_left (invBij_wf hwf) y
  rwa [invBij_invBij hwf] at h

/-- Exact Breakpoint 1-Cocycle law for inversion: `J_{f⁻¹}(y) = -J_f(f⁻¹(y))`. -/
theorem breakpoint_cocycle_inv {f : TropBij} (hwf : f.WF) (y : Q) :
    (invBij f).jumpAt y = -(f.jumpAt (evalBij (invBij f) y)) := by
  unfold TropBij.jumpAt
  have heq : (invBij f).breaks = f.breaks.map (fun p => (evalBij f p.1, -p.2)) :=
    invBreaksAux_eq_map f.e0 f.c0 f.breaks hwf.1
  rw [heq]
  have hlook : ∀ (l : List (Q × Int)),
      jumpAtList (l.map (fun p => (evalBij f p.1, -p.2))) y =
      -(jumpAtList l (evalBij (invBij f) y)) := by
    intro l
    induction l with
    | nil => simp [jumpAtList]
    | cons p rest ih =>
      rcases p with ⟨b, j⟩
      simp only [List.map_cons, jumpAtList]
      by_cases h : y = evalBij f b
      · have hinv : evalBij (invBij f) y = b := by rw [h]; exact evalBij_inv_left hwf b
        rw [if_pos h, if_pos hinv]
      · have hinv : evalBij (invBij f) y ≠ b := fun he =>
          h (by rw [← he, evalBij_inv_right hwf y])
        rw [if_neg h, if_neg hinv, ih]
  exact hlook f.breaks

/-- Exact invariance of `B_trop`, `V_trop`, and `P_trop` under inversion `f ↦ f⁻¹`. -/
theorem invBij_preserves_invariants {f : TropBij} (hwf : f.WF) :
    (invBij f).B_trop = f.B_trop ∧
    (invBij f).V_trop = f.V_trop ∧
    (invBij f).P_trop = f.P_trop := by
  have hd1 := (invBij f).logTropRat_duality (invBij_wf hwf)
  have hd2 := f.logTropRat_duality hwf
  have heq : (invBij f).breaks = f.breaks.map (fun p => (evalBij f p.1, -p.2)) :=
    invBreaksAux_eq_map f.e0 f.c0 f.breaks hwf.1
  have hB : (invBij f).B_trop = f.B_trop := by
    rw [hd1.2.2.2.2.1, hd2.2.2.2.2.1, heq, List.length_map]
  have hV : (invBij f).V_trop = f.V_trop := by
    rw [hd1.2.2.2.2.2, hd2.2.2.2.2.2, heq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _; exact Int.natAbs_neg p.2
  exact ⟨hB, hV, by unfold TropBij.P_trop; omega⟩

/-- Exact Pure-`F+` / Thompson-`F` translation-lift operator `liftBij k f`:
    `(liftBij k f)(u) = f(u - k) + k`. -/
def liftBij (k : Nat) (f : TropBij) : TropBij :=
  ⟨f.e0, f.c0 + Q.ofInt (k : Int) - Q.pow2 f.e0 * Q.ofInt (k : Int),
   f.breaks.map (fun p => (p.1 + Q.ofInt (k : Int), p.2))⟩

theorem liftBij_wf {f : TropBij} (k : Nat) (hwf : f.WF) : (liftBij k f).WF := by
  constructor
  · unfold liftBij; dsimp only
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun p : Q × Int => (p.1 + Q.ofInt (k : Int), p.2)) =
        (fun x => x + Q.ofInt (k : Int)) ∘ Prod.fst := rfl
    rw [hcomp, ← List.map_map]
    exact qListStrictAsc_map_mono (fun _ _ h => Q.add_lt_add_right h _) hwf.1
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hwf.2 q hq

private theorem evalBijAux_lift (k : Q) (e : Int) (c : Q) (bs : List (Q × Int)) (u : Q) :
    evalBijAux e (c + k - Q.pow2 e * k) (bs.map (fun p => (p.1 + k, p.2))) u =
    evalBijAux e c bs (u - k) + k := by
  induction bs generalizing e c with
  | nil =>
    simp only [List.map_nil, evalBijAux]
    rw [Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    calc
      Q.pow2 e * u + (c + k + -(Q.pow2 e * k))
        = (Q.pow2 e * u + -(Q.pow2 e * k)) + (c + k) := by
            rw [Q.add_comm (c + k), ← Q.add_assoc]
      _ = (Q.pow2 e * u + -(Q.pow2 e * k) + c) + k := (Q.add_assoc _ _ _).symm
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    simp only [List.map_cons, evalBijAux]
    have hiff : u ≤ b + k ↔ u - k ≤ b := by
      constructor
      · intro h
        have h1 := Q.add_le_add_right h (-k)
        rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
      · intro h
        have h1 := Q.add_le_add_right h k
        rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
    by_cases hub : u ≤ b + k
    · rw [if_pos hub, if_pos (hiff.mp hub), Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      calc
        Q.pow2 e * u + (c + k + -(Q.pow2 e * k))
          = (Q.pow2 e * u + -(Q.pow2 e * k)) + (c + k) := by
              rw [Q.add_comm (c + k), ← Q.add_assoc]
        _ = (Q.pow2 e * u + -(Q.pow2 e * k) + c) + k := (Q.add_assoc _ _ _).symm
    · rw [if_neg hub, if_neg (fun h => hub (hiff.mpr h))]
      have hstep : Q.pow2 e * (b + k) + (c + k - Q.pow2 e * k) - Q.pow2 (e + j) * (b + k) =
          (Q.pow2 e * b + c - Q.pow2 (e + j) * b) + k - Q.pow2 (e + j) * k := by
        rw [Q.left_distrib, Q.left_distrib]
        simp only [Q.sub_eq_add_neg, Q.neg_add]
        have hcancel : Q.pow2 e * b + Q.pow2 e * k + (c + k + -(Q.pow2 e * k)) =
            Q.pow2 e * b + c + k := by
          calc
            Q.pow2 e * b + Q.pow2 e * k + (c + k + -(Q.pow2 e * k))
              = Q.pow2 e * b + (Q.pow2 e * k + (-(Q.pow2 e * k) + (c + k))) := by
                  rw [Q.add_assoc (Q.pow2 e * b), Q.add_comm (c + k)]
            _ = Q.pow2 e * b + ((Q.pow2 e * k + -(Q.pow2 e * k)) + (c + k)) := by
                  rw [← Q.add_assoc (Q.pow2 e * k)]
            _ = Q.pow2 e * b + c + k := by
                  rw [Q.add_neg_cancel, Q.zero_add, Q.add_assoc]
        rw [hcancel]
        calc
          Q.pow2 e * b + c + k + (-(Q.pow2 (e + j) * b) + -(Q.pow2 (e + j) * k))
            = (Q.pow2 e * b + c + (k + -(Q.pow2 (e + j) * b))) + -(Q.pow2 (e + j) * k) := by
                rw [← Q.add_assoc (Q.pow2 e * b + c + k), Q.add_assoc (Q.pow2 e * b + c)]
          _ = (Q.pow2 e * b + c + (-(Q.pow2 (e + j) * b) + k)) + -(Q.pow2 (e + j) * k) := by
                rw [Q.add_comm k (-(Q.pow2 (e + j) * b))]
          _ = Q.pow2 e * b + c + -(Q.pow2 (e + j) * b) + k + -(Q.pow2 (e + j) * k) := by
                rw [← Q.add_assoc (Q.pow2 e * b + c)]
      rw [hstep]
      exact ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b)

/-- Exact evaluation of `liftBij k f`: `(liftBij k f)(u) = f(u - k) + k`. -/
theorem evalBij_liftBij (k : Nat) (f : TropBij) (u : Q) :
    evalBij (liftBij k f) u = evalBij f (u - Q.ofInt (k : Int)) + Q.ofInt (k : Int) :=
  evalBijAux_lift (Q.ofInt (k : Int)) f.e0 f.c0 f.breaks u

/-- Exact jump cocycle of `liftBij k f`: `J_{lift k f}(u) = J_f(u - k)`. -/
theorem jumpAt_liftBij (k : Nat) (f : TropBij) (u : Q) :
    (liftBij k f).jumpAt u = f.jumpAt (u - Q.ofInt (k : Int)) := by
  unfold TropBij.jumpAt liftBij; dsimp only
  induction f.breaks with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    simp only [List.map_cons, jumpAtList]
    have hiff : u = b + Q.ofInt (k : Int) ↔ u - Q.ofInt (k : Int) = b := by
      constructor
      · intro h; rw [h, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      · intro h; rw [← h, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    by_cases h : u = b + Q.ofInt (k : Int)
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), ih]

/-- Exact invariance of `B_trop`, `V_trop`, and `P_trop` under `liftBij k`. -/
theorem liftBij_preserves_invariants {f : TropBij} (k : Nat) (hwf : f.WF) :
    (liftBij k f).B_trop = f.B_trop ∧
    (liftBij k f).V_trop = f.V_trop ∧
    (liftBij k f).P_trop = f.P_trop := by
  have hd1 := (liftBij k f).logTropRat_duality (liftBij_wf k hwf)
  have hd2 := f.logTropRat_duality hwf
  have hB : (liftBij k f).B_trop = f.B_trop := by
    rw [hd1.2.2.2.2.1, hd2.2.2.2.2.1]; simp [liftBij]
  have hV : (liftBij k f).V_trop = f.V_trop := by
    rw [hd1.2.2.2.2.2, hd2.2.2.2.2.2]; simp [liftBij, List.map_map]; rfl
  exact ⟨hB, hV, by unfold TropBij.P_trop; omega⟩

/-! ### 2.5 Exact Sorted Merge, Collision Counting, & Composition `compBij` -/

private theorem evalBijAux_left_ray (e : Int) (c : Q) (bs : List (Q × Int))
    {b : Q} (hle : ∀ p ∈ bs, b ≤ p.1) {u : Q} (hu : u ≤ b) :
    evalBijAux e c bs u = Q.pow2 e * u + c :=
  evalBijAux_le_all e c bs (fun p hp => Q.le_trans hu (hle p hp))

private theorem expSumLe_zero_of_all_gt {bs : List (Q × Int)} {a : Q}
    (hgt : ∀ p ∈ bs, a < p.1) : expSumLe bs a = 0 := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    have hx : ¬ (x ≤ a) := Q.not_le.mpr (hgt (x, j) (List.Mem.head _))
    simp only [expSumLe, hx, ite_false, Int.zero_add]
    exact ih (fun q hq => hgt q (List.Mem.tail _ hq))

private theorem q_affine_diff (s u a c : Q) :
    s * u + c = (s * a + c) + s * (u - a) := by
  rw [Q.mul_sub, Q.sub_eq_add_neg]
  calc
    s * u + c
      = (s * u + 0) + c := by rw [Q.add_zero]
    _ = (s * u + (s * a + -(s * a))) + c := by rw [Q.add_neg_cancel]
    _ = ((s * a + s * u) + -(s * a)) + c := by
          rw [← Q.add_assoc (s * u), Q.add_comm (s * u) (s * a)]
    _ = (s * a + (s * u + -(s * a))) + c := by rw [Q.add_assoc (s * a)]
    _ = s * a + ((s * u + -(s * a)) + c) := Q.add_assoc _ _ _
    _ = s * a + (c + (s * u + -(s * a))) := by rw [Q.add_comm (s * u + -(s * a)) c]
    _ = (s * a + c) + (s * u + -(s * a)) := (Q.add_assoc _ _ _).symm

private theorem evalBijAux_affine_of_no_breaks_in (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) {a b : Q} (hab : a ≤ b)
    (hno : ∀ p ∈ bs, ¬ (a < p.1 ∧ p.1 < b)) :
    ∀ u : Q, a ≤ u → u ≤ b →
      evalBijAux e c bs u = evalBijAux e c bs a + Q.pow2 (e + expSumLe bs a) * (u - a) := by
  induction bs generalizing e c with
  | nil =>
    intro u _ _
    simp only [evalBijAux, expSumLe, Int.add_zero]
    exact q_affine_diff (Q.pow2 e) u a c
  | cons p rest ih =>
    rcases p with ⟨x, j⟩
    have hrest_asc := qListStrictAsc_tail hasc
    have hno_rest : ∀ q ∈ rest, ¬ (a < q.1 ∧ q.1 < b) := fun q hq => hno q (List.Mem.tail _ hq)
    intro u hau hub
    by_cases hbx : b ≤ x
    · have hax : a ≤ x := Q.le_trans hab hbx
      have hux : u ≤ x := Q.le_trans hub hbx
      by_cases haeq : a = b
      · have hua : u = a := Q.le_antisymm (haeq ▸ hub) hau
        subst hua; rw [Q.sub_self, Q.mul_zero, Q.add_zero]
      · have hab_lt : a < b := Q.lt_iff_le_not_le.mpr ⟨hab, fun hba => haeq (Q.le_antisymm hab hba)⟩
        have hax_lt : a < x := Q.lt_of_lt_of_le hab_lt hbx
        have hexp0 : expSumLe ((x, j) :: rest) a = 0 := by
          apply expSumLe_zero_of_all_gt
          intro q hq
          cases hq with
          | head => exact hax_lt
          | tail _ hq' => exact Q.lt_trans hax_lt (qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
        simp only [evalBijAux, hax, hux, ite_true, hexp0, Int.add_zero]
        exact q_affine_diff (Q.pow2 e) u a c
    · have hxb : x < b := Q.not_le.mp hbx
      have hxa : x ≤ a := Q.not_lt.mp (fun hax => hno (x, j) (List.Mem.head _) ⟨hax, hxb⟩)
      have hexp_step : e + expSumLe ((x, j) :: rest) a = (e + j) + expSumLe rest a := by
        simp only [expSumLe, hxa, ite_true]; omega
      rw [hexp_step]
      by_cases hxa_eq : x = a
      · subst hxa_eq
        have hstart : evalBijAux (e + j) (Q.pow2 e * x + c - Q.pow2 (e + j) * x) rest x =
            Q.pow2 e * x + c := by
          rw [evalBijAux_le_all]
          · rw [Q.sub_eq_add_neg, Q.add_comm (Q.pow2 e * x + c), ← Q.add_assoc,
                Q.add_neg_cancel, Q.zero_add]
          · intro q hq
            exact Q.le_of_lt (qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
        by_cases hux : u ≤ x
        · have hua : u = x := Q.le_antisymm hux hau
          subst hua; rw [Q.sub_self, Q.mul_zero, Q.add_zero]
        · simp only [evalBijAux, hux, Q.le_refl, ite_true, ite_false]
          have hih := ih (e + j) (Q.pow2 e * x + c - Q.pow2 (e + j) * x) hrest_asc hno_rest u hau hub
          rwa [hstart] at hih
      · have hxa_lt : x < a := Q.lt_iff_le_not_le.mpr ⟨hxa, fun h => hxa_eq (Q.le_antisymm hxa h)⟩
        have hna : ¬ (a ≤ x) := Q.not_le.mpr hxa_lt
        have hnu : ¬ (u ≤ x) := Q.not_le.mpr (Q.lt_of_lt_of_le hxa_lt hau)
        simp only [evalBijAux, hna, hnu, ite_false]
        exact ih (e + j) (Q.pow2 e * x + c - Q.pow2 (e + j) * x) hrest_asc hno_rest u hau hub

private theorem evalBijAux_right_ray (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) {a : Q}
    (hle : ∀ p ∈ bs, p.1 ≤ a) {u : Q} (hu : a ≤ u) :
    evalBijAux e c bs u = evalBijAux e c bs a + Q.pow2 (e + expSumLe bs a) * (u - a) := by
  apply evalBijAux_affine_of_no_breaks_in e c bs hasc hu _ u hu (Q.le_refl u)
  intro p hp ⟨hgt, _⟩
  exact Q.lt_irrefl a (Q.lt_of_lt_of_le hgt (hle p hp))

/-- Merge two strictly ascending `List Q` without duplicates. -/
def mergeSortedUnique : List Q → List Q → List Q
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSortedUnique xs (y :: ys)
    else if x = y then x :: mergeSortedUnique xs ys
    else y :: mergeSortedUnique (x :: xs) ys

/-- Exact collision count `|xs ∩ ys|` during sorted merge (`35B` Breakpoint Deficit). -/
def mergeCollisionCount : List Q → List Q → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x < y then mergeCollisionCount xs (y :: ys)
    else if x = y then 1 + mergeCollisionCount xs ys
    else mergeCollisionCount (x :: xs) ys

theorem length_mergeSortedUnique_add_collision (xs ys : List Q) :
    (mergeSortedUnique xs ys).length + mergeCollisionCount xs ys = xs.length + ys.length := by
  match xs, ys with
  | [], ys => simp [mergeSortedUnique, mergeCollisionCount]
  | x :: xs, [] => simp [mergeSortedUnique, mergeCollisionCount]
  | x :: xs, y :: ys =>
    simp only [mergeSortedUnique, mergeCollisionCount]
    split
    · have ih := length_mergeSortedUnique_add_collision xs (y :: ys)
      simp only [List.length_cons] at ih ⊢; omega
    · split
      · have ih := length_mergeSortedUnique_add_collision xs ys
        simp only [List.length_cons] at ih ⊢; omega
      · have ih := length_mergeSortedUnique_add_collision (x :: xs) ys
        simp only [List.length_cons] at ih ⊢; omega

theorem mem_mergeSortedUnique {xs ys : List Q} {z : Q} :
    z ∈ mergeSortedUnique xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  match xs, ys with
  | [], ys => simp [mergeSortedUnique]
  | x :: xs, [] => simp [mergeSortedUnique]
  | x :: xs, y :: ys =>
    simp only [mergeSortedUnique]
    by_cases hlt : x < y
    · simp only [hlt, ite_true, List.mem_cons]
      rw [mem_mergeSortedUnique (xs := xs) (ys := y :: ys)]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · simp only [hlt, ite_false]
      by_cases heq : x = y
      · subst heq
        simp only [ite_true, List.mem_cons]
        rw [mem_mergeSortedUnique (xs := xs) (ys := ys)]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · simp only [heq, ite_false, List.mem_cons]
        rw [mem_mergeSortedUnique (xs := x :: xs) (ys := ys)]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | (h | h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
termination_by xs.length + ys.length

private theorem qListStrictAsc_cons_of_all_lt {x : Q} {l : List Q}
    (hl : QListStrictAsc l) (hall : ∀ z ∈ l, x < z) : QListStrictAsc (x :: l) := by
  cases l with
  | nil => trivial
  | cons y ys => exact ⟨hall y (List.Mem.head _), hl⟩

theorem mergeSortedUnique_strictAsc {xs ys : List Q}
    (hx : QListStrictAsc xs) (hy : QListStrictAsc ys) :
    QListStrictAsc (mergeSortedUnique xs ys) := by
  match xs, ys with
  | [], ys => simpa only [mergeSortedUnique] using hy
  | x :: xs, [] => simpa only [mergeSortedUnique] using hx
  | x :: xs, y :: ys =>
    have hxs := qListStrictAsc_tail hx
    have hys := qListStrictAsc_tail hy
    simp only [mergeSortedUnique]
    by_cases hlt : x < y
    · simp only [hlt, ite_true]
      apply qListStrictAsc_cons_of_all_lt (mergeSortedUnique_strictAsc hxs hy)
      intro z hz
      rcases mem_mergeSortedUnique.mp hz with hz1 | hz2
      · exact qListStrictAsc_all_lt hx z hz1
      · cases hz2 with
        | head => exact hlt
        | tail _ hz2' => exact Q.lt_trans hlt (qListStrictAsc_all_lt hy z hz2')
    · simp only [hlt, ite_false]
      by_cases heq : x = y
      · subst heq
        simp only [ite_true]
        apply qListStrictAsc_cons_of_all_lt (mergeSortedUnique_strictAsc hxs hys)
        intro z hz
        rcases mem_mergeSortedUnique.mp hz with hz1 | hz2
        · exact qListStrictAsc_all_lt hx z hz1
        · exact qListStrictAsc_all_lt hy z hz2
      · have hgt : y < x := by
          rcases Q.lt_trichotomy x y with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact absurd h2 heq
          · exact h3
        simp only [heq, ite_false]
        apply qListStrictAsc_cons_of_all_lt (mergeSortedUnique_strictAsc hx hys)
        intro z hz
        rcases mem_mergeSortedUnique.mp hz with hz1 | hz2
        · cases hz1 with
          | head => exact hgt
          | tail _ hz1' => exact Q.lt_trans hgt (qListStrictAsc_all_lt hx z hz1')
        · exact qListStrictAsc_all_lt hy z hz2

/-- Candidate corner locus `V(g) ∪ g⁻¹(V(f))` of `f ∘ g`. -/
def compCandPts (f g : TropBij) : List Q :=
  mergeSortedUnique g.corners (f.corners.map (evalBij (invBij g)))

/-- Exact canonical composition `compBij f g = f ∘ g` on `TropBij`. -/
def compBij (f g : TropBij) : TropBij :=
  let P := compCandPts f g
  let raw := P.map (fun p => (p, f.jumpAt (evalBij g p) + g.jumpAt p))
  let breaks := raw.filter (fun q => decide (q.2 ≠ 0))
  ⟨f.e0 + g.e0, Q.pow2 f.e0 * g.c0 + f.c0, breaks⟩

/-- Exact collision count `|V(g) ∩ g⁻¹(V(f))|` of `f ∘ g`. -/
def collisionCount (f g : TropBij) : Nat :=
  mergeCollisionCount g.corners (f.corners.map (evalBij (invBij g)))

/-- Exact cancellation count `|{u ∈ V(g) ∩ g⁻¹(V(f)) | J_f(g(u)) + J_g(u) = 0}|` of `f ∘ g`. -/
def cancelCount (f g : TropBij) : Nat :=
  let P := compCandPts f g
  let raw := P.map (fun p => (p, f.jumpAt (evalBij g p) + g.jumpAt p))
  (raw.filter (fun q => decide (q.2 = 0))).length

/-- Exact variation cancellation deficit `∑_p (|J_f(g(p))| + |J_g(p)| - |J_f(g(p)) + J_g(p)|)`. -/
def varCancelDeficit (f g : TropBij) : Nat :=
  ((compCandPts f g).map (fun p =>
    (f.jumpAt (evalBij g p)).natAbs + (g.jumpAt p).natAbs -
    (f.jumpAt (evalBij g p) + g.jumpAt p).natAbs)).sum

private theorem qListStrictAsc_filter_map {P : List Q} (hP : QListStrictAsc P) (val : Q → Int) :
    QListStrictAsc (((P.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))).map Prod.fst) := by
  induction P with
  | nil => trivial
  | cons a rest ih =>
    have hrest := qListStrictAsc_tail hP
    have hrec := ih hrest
    simp only [List.map_cons, List.filter_cons]
    split
    · simp only [List.map_cons]
      cases hf : ((rest.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))).map Prod.fst with
      | nil => trivial
      | cons b bs =>
        have hmem : b ∈ rest := by
          rcases List.mem_map.mp (hf ▸ List.Mem.head _) with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp (List.mem_filter.mp hq).1 with ⟨x, hx, rfl⟩
          exact hx
        exact ⟨qListStrictAsc_all_lt hP b hmem, hf ▸ hrec⟩
    · exact hrec

theorem compCandPts_strictAsc {f g : TropBij} (hf : f.WF) (hg : g.WF) :
    QListStrictAsc (compCandPts f g) :=
  mergeSortedUnique_strictAsc hg.1
    (qListStrictAsc_map_mono (fun _ _ h => evalBij_strictMono (invBij_wf hg) h) hf.1)

theorem compBij_wf {f g : TropBij} (hf : f.WF) (hg : g.WF) : (compBij f g).WF := by
  refine ⟨qListStrictAsc_filter_map (compCandPts_strictAsc hf hg) _, fun q hq => ?_⟩
  have := (List.mem_filter.mp hq).2
  simpa using this

private theorem jumpAtList_filter_map (P : List Q) (hP : QListStrictAsc P) (val : Q → Int) (u : Q) :
    jumpAtList ((P.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))) u =
    if u ∈ P then val u else 0 := by
  induction P with
  | nil => simp [jumpAtList]
  | cons a rest ih =>
    have hih := ih (qListStrictAsc_tail hP)
    simp only [List.map_cons, List.filter_cons, List.mem_cons]
    dsimp only
    by_cases hval : val a ≠ 0
    · rw [decide_eq_true hval, if_pos rfl]
      simp only [jumpAtList]
      by_cases hua : u = a
      · subst hua; simp
      · simp only [hua, ite_false, false_or]; exact hih
    · have hv0 : val a = 0 := by omega
      rw [decide_eq_false hval, if_neg Bool.false_ne_true]
      by_cases hua : u = a
      · subst hua
        have hnm : u ∉ rest := fun hm => Q.lt_irrefl u (qListStrictAsc_all_lt hP u hm)
        rw [hih, if_neg hnm, if_pos (Or.inl rfl), hv0]
      · simp only [hua, false_or]; exact hih

/-- **Exact Breakpoint 1-Cocycle Law under Composition (`35B`)**:
    `J_{f ∘ g}(u) = J_f(g(u)) + J_g(u)` for ALL well-formed `f, g : TropBij` and `u ∈ Q`. -/
theorem breakpoint_cocycle_comp {f g : TropBij} (hf : f.WF) (hg : g.WF) (u : Q) :
    (compBij f g).jumpAt u = f.jumpAt (evalBij g u) + g.jumpAt u := by
  change jumpAtList (compBij f g).breaks u = f.jumpAt (evalBij g u) + g.jumpAt u
  unfold compBij; dsimp only
  rw [jumpAtList_filter_map (compCandPts f g) (compCandPts_strictAsc hf hg)]
  by_cases hmem : u ∈ compCandPts f g
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    have hnot_g : u ∉ g.corners := fun h => hmem (mem_mergeSortedUnique.mpr (Or.inl h))
    have hnot_f : evalBij g u ∉ f.corners := fun h => by
      have hm : u ∈ f.corners.map (evalBij (invBij g)) :=
        List.mem_map.mpr ⟨evalBij g u, h, evalBij_inv_left hg u⟩
      exact hmem (mem_mergeSortedUnique.mpr (Or.inr hm))
    unfold TropBij.jumpAt
    rw [jumpAtList_zero_of_not_mem hnot_f, jumpAtList_zero_of_not_mem hnot_g]; rfl

private theorem expSumLe_eq_sum_jumpAt (P : List Q) (hP : QListStrictAsc P)
    (bs : List (Q × Int)) (hbs : QListStrictAsc (bs.map Prod.fst))
    (hsub : ∀ p ∈ bs, p.1 ∈ P) (u : Q) :
    expSumLe bs u = (P.map (fun x => if x ≤ u then jumpAtList bs x else 0)).sum := by
  induction P generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons p rest => exact absurd (hsub p (List.Mem.head _)) (by simp)
  | cons a rest ih =>
    have hrest_asc := qListStrictAsc_tail hP
    simp only [List.map_cons, List.sum_cons]
    cases bs with
    | nil =>
      have h0 : jumpAtList [] a = 0 := rfl
      have hrec := ih hrest_asc [] trivial (fun _ hx => by cases hx)
      simp only [expSumLe, h0, ite_self, Int.zero_add] at hrec ⊢; exact hrec
    | cons p bs' =>
      rcases p with ⟨b, j⟩
      have hbs' := qListStrictAsc_tail hbs
      have hbP : b ∈ a :: rest := hsub (b, j) (List.Mem.head _)
      cases hbP with
      | head =>
        have hsub' : ∀ q ∈ bs', q.1 ∈ rest := by
          intro q hq
          cases hsub q (List.Mem.tail _ hq) with
          | head =>
            exact absurd (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)) (Q.lt_irrefl _)
          | tail _ hm => exact hm
        have hrec := ih hrest_asc bs' hbs' hsub'
        have hja : jumpAtList ((a, j) :: bs') a = j := by simp [jumpAtList]
        have hrest_eq : rest.map (fun x => if x ≤ u then jumpAtList ((a, j) :: bs') x else 0) =
            rest.map (fun x => if x ≤ u then jumpAtList bs' x else 0) := by
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ a := (Q.ne_of_lt (qListStrictAsc_all_lt hP x hx)).symm
          simp [jumpAtList, hne]
        rw [hja, hrest_eq, ← hrec]; rfl
      | tail _ hb_rest =>
        have hab : a < b := qListStrictAsc_all_lt hP b hb_rest
        have hsub' : ∀ q ∈ (b, j) :: bs', q.1 ∈ rest := by
          intro q hq
          cases hq with
          | head => exact hb_rest
          | tail _ hq' =>
            cases hsub q (List.Mem.tail _ hq') with
            | head =>
              exact absurd (Q.lt_trans hab (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))) (Q.lt_irrefl _)
            | tail _ hm => exact hm
        have hja : jumpAtList ((b, j) :: bs') a = 0 := by
          apply jumpAtList_zero_of_all_lt
          intro q hq
          cases hq with
          | head => exact hab
          | tail _ hq' => exact Q.lt_trans hab (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
        rw [hja, ite_self, Int.zero_add]
        exact ih hrest_asc ((b, j) :: bs') hbs hsub'

private theorem expSumLe_map_mono (f g : TropBij) (hf : f.WF) (hg : g.WF) (u : Q) :
    expSumLe f.breaks (evalBij g u) =
    ((compCandPts f g).map (fun x => if x ≤ u then f.jumpAt (evalBij g x) else 0)).sum := by
  let P := compCandPts f g
  have hP : QListStrictAsc P := compCandPts_strictAsc hf hg
  have hPg : QListStrictAsc (P.map (evalBij g)) :=
    qListStrictAsc_map_mono (fun _ _ h => evalBij_strictMono hg h) hP
  have hsub : ∀ p ∈ f.breaks, p.1 ∈ P.map (evalBij g) := fun p hp =>
    List.mem_map.mpr ⟨evalBij (invBij g) p.1,
      mem_mergeSortedUnique.mpr (Or.inr (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)),
      evalBij_inv_right hg p.1⟩
  rw [expSumLe_eq_sum_jumpAt (P.map (evalBij g)) hPg f.breaks hf.1 hsub (evalBij g u), List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change (if evalBij g x ≤ evalBij g u then f.jumpAt (evalBij g x) else 0) =
         (if x ≤ u then f.jumpAt (evalBij g x) else 0)
  by_cases hxu : x ≤ u
  · rw [if_pos hxu, if_pos (evalBij_mono hg hxu)]
  · rw [if_neg hxu, if_neg (Q.not_le.mpr (evalBij_strictMono hg (Q.not_le.mp hxu)))]

private theorem list_sum_map_add {α : Type} (l : List α) (f1 f2 : α → Int) :
    (l.map (fun x => f1 x + f2 x)).sum = (l.map f1).sum + (l.map f2).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem rightExp_compBij {f g : TropBij} (hf : f.WF) (hg : g.WF) (u : Q) :
    (compBij f g).rightExp u = f.rightExp (evalBij g u) + g.rightExp u := by
  unfold TropBij.rightExp
  have hP := compCandPts_strictAsc hf hg
  have hsub_c : ∀ p ∈ (compBij f g).breaks, p.1 ∈ compCandPts f g := by
    intro p hp
    rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨x, hx, rfl⟩
    exact hx
  have hsub_g : ∀ p ∈ g.breaks, p.1 ∈ compCandPts f g := fun p hp =>
    mem_mergeSortedUnique.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rw [expSumLe_eq_sum_jumpAt (compCandPts f g) hP (compBij f g).breaks (compBij_wf hf hg).1 hsub_c u,
      expSumLe_eq_sum_jumpAt (compCandPts f g) hP g.breaks hg.1 hsub_g u,
      expSumLe_map_mono f g hf hg u]
  have hmap_eq : (compCandPts f g).map (fun x => if x ≤ u then (compBij f g).jumpAt x else 0) =
      (compCandPts f g).map (fun x =>
        (if x ≤ u then f.jumpAt (evalBij g x) else 0) + (if x ≤ u then g.jumpAt x else 0)) := by
    apply List.map_congr_left
    intro x _
    by_cases hxu : x ≤ u
    · simp only [hxu, ite_true]; exact breakpoint_cocycle_comp hf hg x
    · simp [hxu]
  change (f.e0 + g.e0) + ((compCandPts f g).map (fun x => if x ≤ u then (compBij f g).jumpAt x else 0)).sum =
         (f.e0 + ((compCandPts f g).map (fun x => if x ≤ u then f.jumpAt (evalBij g x) else 0)).sum) +
         (g.e0 + ((compCandPts f g).map (fun x => if x ≤ u then g.jumpAt x else 0)).sum)
  rw [hmap_eq, list_sum_map_add]; omega

/-- **Exact Pointwise Composition Soundness**: `evalBij (compBij f g) u = evalBij f (evalBij g u)`. -/
theorem evalBij_compBij {f g : TropBij} (hf : f.WF) (hg : g.WF) (u : Q) :
    evalBij (compBij f g) u = evalBij f (evalBij g u) := by
  let P := compCandPts f g
  have hP : QListStrictAsc P := compCandPts_strictAsc hf hg
  have hsub_c : ∀ p ∈ (compBij f g).breaks, p.1 ∈ P := by
    intro p hp; rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨x, hx, rfl⟩; exact hx
  have hsub_g : ∀ p ∈ g.breaks, p.1 ∈ P := fun p hp =>
    mem_mergeSortedUnique.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hsub_f : ∀ p ∈ f.breaks, evalBij (invBij g) p.1 ∈ P := fun p hp =>
    mem_mergeSortedUnique.mpr (Or.inr (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))
  have hleft_step : ∀ {x : Q}, (∀ q ∈ P, x ≤ q) →
      evalBij (compBij f g) x = evalBij f (evalBij g x) := by
    intro x hx
    have hg_eq := evalBijAux_left_ray g.e0 g.c0 g.breaks (fun p hp => hx p.1 (hsub_g p hp)) (Q.le_refl x)
    have hc_eq := evalBijAux_left_ray (compBij f g).e0 (compBij f g).c0 (compBij f g).breaks
      (fun p hp => hx p.1 (hsub_c p hp)) (Q.le_refl x)
    have hf_le : ∀ p ∈ f.breaks, evalBij g x ≤ p.1 := fun p hp => by
      have h2 := evalBij_mono hg (hx _ (hsub_f p hp))
      rwa [evalBij_inv_right hg p.1] at h2
    have hf_eq := evalBijAux_left_ray f.e0 f.c0 f.breaks hf_le (Q.le_refl _)
    change evalBij (compBij f g) x = _ at hc_eq
    change evalBij g x = _ at hg_eq
    change evalBij f (evalBij g x) = _ at hf_eq
    rw [hc_eq, hf_eq, hg_eq]
    change Q.pow2 (f.e0 + g.e0) * x + (Q.pow2 f.e0 * g.c0 + f.c0) =
           Q.pow2 f.e0 * (Q.pow2 g.e0 * x + g.c0) + f.c0
    rw [Q.pow2_add, Q.left_distrib, Q.mul_assoc, Q.add_assoc]
  have hseg : ∀ {a b : Q}, a ≤ b → (∀ q ∈ P, ¬ (a < q ∧ q < b)) →
      evalBij (compBij f g) a = evalBij f (evalBij g a) →
      ∀ x : Q, a ≤ x → x ≤ b → evalBij (compBij f g) x = evalBij f (evalBij g x) := by
    intro a b hab hno ha x hax hxb
    have hno_f : ∀ p ∈ f.breaks, ¬ (evalBij g a < p.1 ∧ p.1 < evalBij g b) := by
      intro p hp ⟨h1, h2⟩
      have hlt1 := evalBij_strictMono (invBij_wf hg) h1; rw [evalBij_inv_left hg a] at hlt1
      have hlt2 := evalBij_strictMono (invBij_wf hg) h2; rw [evalBij_inv_left hg b] at hlt2
      exact hno _ (hsub_f p hp) ⟨hlt1, hlt2⟩
    have hg_x := evalBijAux_affine_of_no_breaks_in g.e0 g.c0 g.breaks hg.1 hab
      (fun p hp => hno p.1 (hsub_g p hp)) x hax hxb
    have hc_x := evalBijAux_affine_of_no_breaks_in (compBij f g).e0 (compBij f g).c0
      (compBij f g).breaks (compBij_wf hf hg).1 hab (fun p hp => hno p.1 (hsub_c p hp)) x hax hxb
    have hf_x := evalBijAux_affine_of_no_breaks_in f.e0 f.c0 f.breaks hf.1
      (evalBij_mono hg hab) hno_f (evalBij g x) (evalBij_mono hg hax) (evalBij_mono hg hxb)
    change evalBij (compBij f g) x = evalBij (compBij f g) a + Q.pow2 ((compBij f g).rightExp a) * (x - a) at hc_x
    change evalBij g x = evalBij g a + Q.pow2 (g.rightExp a) * (x - a) at hg_x
    change evalBij f (evalBij g x) = evalBij f (evalBij g a) +
      Q.pow2 (f.rightExp (evalBij g a)) * (evalBij g x - evalBij g a) at hf_x
    have hg_diff : evalBij g x - evalBij g a = Q.pow2 (g.rightExp a) * (x - a) := by
      rw [hg_x, Q.sub_eq_add_neg, Q.add_comm (evalBij g a), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hc_x, hf_x, ha, hg_diff, rightExp_compBij hf hg a, Q.pow2_add, Q.mul_assoc]
  have hright : ∀ {a : Q}, (∀ q ∈ P, q ≤ a) →
      evalBij (compBij f g) a = evalBij f (evalBij g a) →
      ∀ x : Q, a ≤ x → evalBij (compBij f g) x = evalBij f (evalBij g x) := by
    intro a hle ha x hax
    have hg_x := evalBijAux_right_ray g.e0 g.c0 g.breaks hg.1 (fun p hp => hle p.1 (hsub_g p hp)) hax
    have hc_x := evalBijAux_right_ray (compBij f g).e0 (compBij f g).c0 (compBij f g).breaks
      (compBij_wf hf hg).1 (fun p hp => hle p.1 (hsub_c p hp)) hax
    have hf_le : ∀ p ∈ f.breaks, p.1 ≤ evalBij g a := fun p hp => by
      have h2 := evalBij_mono hg (hle _ (hsub_f p hp))
      rwa [evalBij_inv_right hg p.1] at h2
    have hf_x := evalBijAux_right_ray f.e0 f.c0 f.breaks hf.1 hf_le (evalBij_mono hg hax)
    change evalBij (compBij f g) x = evalBij (compBij f g) a + Q.pow2 ((compBij f g).rightExp a) * (x - a) at hc_x
    change evalBij g x = evalBij g a + Q.pow2 (g.rightExp a) * (x - a) at hg_x
    change evalBij f (evalBij g x) = evalBij f (evalBij g a) +
      Q.pow2 (f.rightExp (evalBij g a)) * (evalBij g x - evalBij g a) at hf_x
    have hg_diff : evalBij g x - evalBij g a = Q.pow2 (g.rightExp a) * (x - a) := by
      rw [hg_x, Q.sub_eq_add_neg, Q.add_comm (evalBij g a), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hc_x, hf_x, ha, hg_diff, rightExp_compBij hf hg a, Q.pow2_add, Q.mul_assoc]
  cases hPeq : P with
  | nil => exact hleft_step (fun q hq => by rw [hPeq] at hq; cases hq)
  | cons p0 rest =>
    by_cases hu0 : u ≤ p0
    · apply hleft_step
      intro q hq; rw [hPeq] at hq
      cases hq with
      | head => exact hu0
      | tail _ hq' => rw [hPeq] at hP; exact Q.le_trans hu0 (Q.le_of_lt (qListStrictAsc_all_lt hP q hq'))
    · have hp0_eq : evalBij (compBij f g) p0 = evalBij f (evalBij g p0) := by
        apply hleft_step
        intro q hq; rw [hPeq] at hq
        cases hq with
        | head => exact Q.le_refl _
        | tail _ hq' => rw [hPeq] at hP; exact Q.le_of_lt (qListStrictAsc_all_lt hP q hq')
      have hsweep : ∀ (p : Q) (rs : List Q), QListStrictAsc (p :: rs) →
          (∀ q ∈ P, q ≤ p ∨ q ∈ rs) →
          evalBij (compBij f g) p = evalBij f (evalBij g p) →
          p ≤ u → evalBij (compBij f g) u = evalBij f (evalBij g u) := by
        intro p rs
        induction rs generalizing p with
        | nil =>
          intro _ hcov hp hpu
          exact hright (fun q hq => by rcases hcov q hq with h1 | h2; exact h1; cases h2) hp u hpu
        | cons p' rs' ih =>
          intro hasc hcov hp hpu
          have hno : ∀ q ∈ P, ¬ (p < q ∧ q < p') := by
            intro q hq ⟨h1, h2⟩
            rcases hcov q hq with hle | hmem
            · exact Q.lt_irrefl p (Q.lt_of_lt_of_le h1 hle)
            · cases hmem with
              | head => exact Q.lt_irrefl p' h2
              | tail _ hmem' => exact Q.lt_irrefl p' (Q.lt_trans (qListStrictAsc_all_lt hasc.2 q hmem') h2)
          by_cases hup' : u ≤ p'
          · exact hseg (Q.le_of_lt hasc.1) hno hp u hpu hup'
          · have hp'_eq := hseg (Q.le_of_lt hasc.1) hno hp p' (Q.le_of_lt hasc.1) (Q.le_refl p')
            have hcov' : ∀ q ∈ P, q ≤ p' ∨ q ∈ rs' := fun q hq => by
              rcases hcov q hq with hle | hmem
              · exact Or.inl (Q.le_trans hle (Q.le_of_lt hasc.1))
              · cases hmem with
                | head => exact Or.inl (Q.le_refl p')
                | tail _ hmem' => exact Or.inr hmem'
            exact ih p' hasc.2 hcov' hp'_eq (Q.le_of_lt (Q.not_le.mp hup'))
      rw [hPeq] at hP
      exact hsweep p0 rest hP
        (fun q hq => by rw [hPeq] at hq; cases hq with | head => exact Or.inl (Q.le_refl p0) | tail _ hq' => exact Or.inr hq')
        hp0_eq (Q.le_of_lt (Q.not_le.mp hu0))

/-- Exact `k`-fold power `powBij k f = f^k` of a 1D tropical rational bijection (`powBij 1 f = f`
    definitionally). -/
def powBij : Nat → TropBij → TropBij
  | 0, _ => idBij
  | 1, f => f
  | k + 2, f => compBij f (powBij (k + 1) f)

theorem powBij_wf {f : TropBij} (hwf : f.WF) : ∀ k : Nat, (powBij k f).WF
  | 0 => idBij_wf
  | 1 => hwf
  | k + 2 => compBij_wf hwf (powBij_wf hwf (k + 1))

theorem powBij_succ_eq_comp {f : TropBij} (hwf : f.WF) (k : Nat) (u : Q) :
    evalBij (powBij (k + 1) f) u = evalBij f (evalBij (powBij k f) u) := by
  cases k with
  | zero => simp [powBij, evalBij_id]
  | succ m =>
    change evalBij (compBij f (powBij (m + 1) f)) u = evalBij f (evalBij (powBij (m + 1) f) u)
    exact evalBij_compBij hwf (powBij_wf hwf (m + 1)) u


-- =============================================================================
-- PART 3: HEADLINE 1 — Unconditional Tropical Subadditivity (`R_cm_trop = 0`) &
--         Exact `35B` Breakpoint Deficit Conservation (ZERO UTLC Assumptions!)
-- =============================================================================

private theorem list_length_filter_partition {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.length_cons] <;> omega

private theorem list_sum_natAbs_filter_map (P : List Q) (val : Q → Int) :
    (((P.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))).map
      (fun q => q.2.natAbs)).sum = (P.map (fun p => (val p).natAbs)).sum := by
  induction P with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    dsimp only
    by_cases h : val a ≠ 0
    · rw [decide_eq_true h, if_pos rfl]; simp only [List.map_cons, List.sum_cons, ih]
    · have h0 : val a = 0 := by omega
      rw [decide_eq_false h, if_neg Bool.false_ne_true, h0]
      simp only [Int.natAbs_zero, Nat.zero_add]; exact ih

private theorem sum_natAbs_eq_of_candPts (P : List Q) (hP : QListStrictAsc P)
    (bs : List (Q × Int)) (hbs : QListStrictAsc (bs.map Prod.fst))
    (hsub : ∀ p ∈ bs, p.1 ∈ P) :
    (P.map (fun x => (jumpAtList bs x).natAbs)).sum = (bs.map (fun p => p.2.natAbs)).sum := by
  induction P generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons p rest => exact absurd (hsub p (List.Mem.head _)) (by simp)
  | cons a rest ih =>
    have hrest_asc := qListStrictAsc_tail hP
    simp only [List.map_cons, List.sum_cons]
    cases bs with
    | nil =>
      have hrec := ih hrest_asc [] trivial (fun _ hx => by cases hx)
      simp only [jumpAtList, List.map_nil, List.sum_nil, Int.natAbs_zero, Nat.zero_add] at hrec ⊢
      exact hrec
    | cons p bs' =>
      rcases p with ⟨b, j⟩
      have hbs' := qListStrictAsc_tail hbs
      cases hsub (b, j) (List.Mem.head _) with
      | head =>
        have hsub' : ∀ q ∈ bs', q.1 ∈ rest := by
          intro q hq
          cases hsub q (List.Mem.tail _ hq) with
          | head => exact absurd (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)) (Q.lt_irrefl _)
          | tail _ hm => exact hm
        have hrec := ih hrest_asc bs' hbs' hsub'
        have hja : jumpAtList ((b, j) :: bs') b = j := by simp [jumpAtList]
        have hrest_eq : rest.map (fun x => (jumpAtList ((b, j) :: bs') x).natAbs) =
            rest.map (fun x => (jumpAtList bs' x).natAbs) := by
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ b := (Q.ne_of_lt (qListStrictAsc_all_lt hP x hx)).symm
          simp [jumpAtList, hne]
        rw [hja, hrest_eq, hrec]; rfl
      | tail _ hb_rest =>
        have hab : a < b := qListStrictAsc_all_lt hP b hb_rest
        have hsub' : ∀ q ∈ (b, j) :: bs', q.1 ∈ rest := by
          intro q hq
          cases hq with
          | head => exact hb_rest
          | tail _ hq' =>
            cases hsub q (List.Mem.tail _ hq') with
            | head => exact absurd (Q.lt_trans hab (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))) (Q.lt_irrefl _)
            | tail _ hm => exact hm
        have hja : jumpAtList ((b, j) :: bs') a = 0 := by
          apply jumpAtList_zero_of_all_lt
          intro q hq
          cases hq with
          | head => exact hab
          | tail _ hq' => exact Q.lt_trans hab (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
        rw [hja]; change 0 + _ = _; rw [Nat.zero_add]
        exact ih hrest_asc ((b, j) :: bs') hbs hsub'

/-- **Exact `35B` Breakpoint & Variation Deficit Conservation (`theorem_tropical_breakpoint_deficit_exact`)**:
    For ALL well-formed 1D tropical rational bijections `f, g : TropBij`:
    1. `B_trop(f ∘ g) + collisionCount f g + cancelCount f g = B_trop(f) + B_trop(g)`,
    2. `V_trop(f ∘ g) + varCancelDeficit f g = V_trop(f) + V_trop(g)`. -/
theorem theorem_tropical_breakpoint_deficit_exact {f g : TropBij} (hf : f.WF) (hg : g.WF) :
    (compBij f g).B_trop + collisionCount f g + cancelCount f g = f.B_trop + g.B_trop ∧
    (compBij f g).V_trop + varCancelDeficit f g = f.V_trop + g.V_trop := by
  have hd_fg := (compBij f g).logTropRat_duality (compBij_wf hf hg)
  have hd_f := f.logTropRat_duality hf
  have hd_g := g.logTropRat_duality hg
  constructor
  · rw [hd_fg.2.2.2.2.1, hd_f.2.2.2.2.1, hd_g.2.2.2.2.1]
    have hpart : (compBij f g).breaks.length + cancelCount f g = (compCandPts f g).length := by
      unfold compBij cancelCount
      dsimp only
      let raw := (compCandPts f g).map (fun p => (p, f.jumpAt (evalBij g p) + g.jumpAt p))
      have h1 := list_length_filter_partition raw (fun q : Q × Int => decide (q.2 ≠ 0))
      have hnot : (fun q : Q × Int => !decide (q.2 ≠ 0)) = (fun q : Q × Int => decide (q.2 = 0)) := by
        funext q; by_cases h : q.2 = 0 <;> simp [h]
      rw [hnot] at h1
      simpa only [raw, List.length_map] using h1
    have hcol : (compCandPts f g).length + collisionCount f g = g.breaks.length + f.breaks.length := by
      unfold compCandPts collisionCount
      have hm := length_mergeSortedUnique_add_collision g.corners (f.corners.map (evalBij (invBij g)))
      simpa only [TropBij.corners, List.length_map] using hm
    omega
  · rw [hd_fg.2.2.2.2.2, hd_f.2.2.2.2.2, hd_g.2.2.2.2.2]
    have hP := compCandPts_strictAsc hf hg
    have h1 : ((compBij f g).breaks.map (fun p => p.2.natAbs)).sum =
        ((compCandPts f g).map (fun p => (f.jumpAt (evalBij g p) + g.jumpAt p).natAbs)).sum :=
      list_sum_natAbs_filter_map (compCandPts f g) (fun p => f.jumpAt (evalBij g p) + g.jumpAt p)
    have hg_sum : ((compCandPts f g).map (fun p => (g.jumpAt p).natAbs)).sum =
        (g.breaks.map (fun p => p.2.natAbs)).sum :=
      sum_natAbs_eq_of_candPts (compCandPts f g) hP g.breaks hg.1
        (fun p hp => mem_mergeSortedUnique.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    have hf_sum : ((compCandPts f g).map (fun p => (f.jumpAt (evalBij g p)).natAbs)).sum =
        (f.breaks.map (fun p => p.2.natAbs)).sum := by
      have hPg : QListStrictAsc ((compCandPts f g).map (evalBij g)) :=
        qListStrictAsc_map_mono (fun _ _ h => evalBij_strictMono hg h) hP
      have hsub_fg : ∀ p ∈ f.breaks, p.1 ∈ (compCandPts f g).map (evalBij g) := fun p hp =>
        List.mem_map.mpr ⟨evalBij (invBij g) p.1,
          mem_mergeSortedUnique.mpr (Or.inr (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)),
          evalBij_inv_right hg p.1⟩
      have hs := sum_natAbs_eq_of_candPts ((compCandPts f g).map (evalBij g)) hPg f.breaks hf.1 hsub_fg
      rwa [List.map_map] at hs
    have htri_sum : ∀ (l : List Q) (a b : Q → Int),
        (l.map (fun p => (a p + b p).natAbs)).sum +
        (l.map (fun p => (a p).natAbs + (b p).natAbs - (a p + b p).natAbs)).sum =
        (l.map (fun p => (a p).natAbs)).sum + (l.map (fun p => (b p).natAbs)).sum := by
      intro l a b
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have htri : (a x + b x).natAbs ≤ (a x).natAbs + (b x).natAbs := Int.natAbs_add_le _ _
        omega
    rw [h1, ← hf_sum, ← hg_sum]
    exact htri_sum (compCandPts f g) (fun p => f.jumpAt (evalBij g p)) (fun p => g.jumpAt p)

/-- Predicate asserting a composition `f ∘ g` violates tropical piece-count additivity (`R_cm`). -/
def isRcmViolation (f g : TropBij) : Prop :=
  (compBij f g).P_trop > f.P_trop + g.P_trop

/-- **HEADLINE THEOREM 1 (`theorem_tropical_rcm_zero_unconditional`)**:
    **`R_cm = 0` IS A UNIVERSAL THEOREM OF 1D TROPICAL RATIONAL BIJECTIONS!**
    For ALL well-formed 1D tropical rational bijections `f, g : TropBij` — with ZERO UTLC,
    ZERO abelian-grade, and ZERO schedule assumptions:
    1. `B_trop(f ∘ g) ≤ B_trop(f) + B_trop(g)` (corner-count subadditivity),
    2. `V_trop(f ∘ g) ≤ V_trop(f) + V_trop(g)` (tropical variation subadditivity),
    3. **`P_trop(f ∘ g) < P_trop(f) + P_trop(g)`** (strict piece-count subadditivity,
       `P_trop := B_trop + 1`),
    4. `¬ isRcmViolation f g` (`R_cm_trop = 0` universally!),
    5. Exact 1-cocycle law lifted to signed tropical multiplicities of `logTropRat`,
    6. Exact corner-locus inclusion `V(f ∘ g) ⊆ V(g) ∪ g⁻¹(V(f))`. -/
theorem theorem_tropical_rcm_zero_unconditional {f g : TropBij} (hf : f.WF) (hg : g.WF) :
    (compBij f g).B_trop ≤ f.B_trop + g.B_trop ∧
    (compBij f g).V_trop ≤ f.V_trop + g.V_trop ∧
    (compBij f g).P_trop < f.P_trop + g.P_trop ∧
    ¬ isRcmViolation f g ∧
    (∀ u : Q, signedTropMult (compBij f g).logTropRat u =
      signedTropMult f.logTropRat (evalBij g u) + signedTropMult g.logTropRat u) ∧
    (∀ u ∈ (compBij f g).corners, u ∈ g.corners ∨ evalBij g u ∈ f.corners) := by
  have hdef := theorem_tropical_breakpoint_deficit_exact hf hg
  have hB : (compBij f g).B_trop ≤ f.B_trop + g.B_trop := by omega
  have hV : (compBij f g).V_trop ≤ f.V_trop + g.V_trop := by omega
  have hP : (compBij f g).P_trop < f.P_trop + g.P_trop := by
    unfold TropBij.P_trop; omega
  have hRcm : ¬ isRcmViolation f g := by unfold isRcmViolation; omega
  have hd_fg := (compBij f g).logTropRat_duality (compBij_wf hf hg)
  have hd_f := f.logTropRat_duality hf
  have hd_g := g.logTropRat_duality hg
  have hcoc : ∀ u : Q, signedTropMult (compBij f g).logTropRat u =
      signedTropMult f.logTropRat (evalBij g u) + signedTropMult g.logTropRat u := fun u => by
    rw [hd_fg.2.2.2.1 u, hd_f.2.2.2.1 (evalBij g u), hd_g.2.2.2.1 u]
    exact breakpoint_cocycle_comp hf hg u
  have hsub : ∀ u ∈ (compBij f g).corners, u ∈ g.corners ∨ evalBij g u ∈ f.corners := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨x, hx, rfl⟩
    rcases mem_mergeSortedUnique.mp hx with hg_in | hf_in
    · exact Or.inl hg_in
    · rcases List.mem_map.mp hf_in with ⟨y, hy, rfl⟩
      right; rwa [evalBij_inv_right hg y]
  exact ⟨hB, hV, hP, hRcm, hcoc, hsub⟩

/-- Unconditional subadditivity of `powBij k f` for ALL `k : Nat` and `f : TropBij`. -/
theorem theorem_tropical_pow_subadditive {f : TropBij} (hwf : f.WF) :
    ∀ k : Nat,
      (powBij k f).B_trop ≤ k * f.B_trop ∧
      (powBij k f).V_trop ≤ k * f.V_trop ∧
      (1 ≤ k → (powBij k f).P_trop ≤ k * f.P_trop) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [powBij, idBij_B_trop], by simp [powBij, idBij_V_trop], fun h => by omega⟩
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨by simp [powBij], by simp [powBij], fun _ => by simp [powBij]⟩
    | succ n =>
      have hstep := theorem_tropical_rcm_zero_unconditional hwf (powBij_wf hwf (n + 1))
      have hB : (powBij (n + 2) f).B_trop ≤ (n + 2) * f.B_trop := by
        change (compBij f (powBij (n + 1) f)).B_trop ≤ (n + 2) * f.B_trop
        have hmul : (n + 2) * f.B_trop = f.B_trop + (n + 1) * f.B_trop := by
          rw [Nat.succ_mul, Nat.add_comm]
        omega
      have hV : (powBij (n + 2) f).V_trop ≤ (n + 2) * f.V_trop := by
        change (compBij f (powBij (n + 1) f)).V_trop ≤ (n + 2) * f.V_trop
        have hmul : (n + 2) * f.V_trop = f.V_trop + (n + 1) * f.V_trop := by
          rw [Nat.succ_mul, Nat.add_comm]
        omega
      have hP : 1 ≤ n + 2 → (powBij (n + 2) f).P_trop ≤ (n + 2) * f.P_trop := by
        intro _
        unfold TropBij.P_trop
        have hmul : (n + 2) * (f.B_trop + 1) = (n + 2) * f.B_trop + (n + 2) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      exact ⟨hB, hV, hP⟩

/-! ### 3.2 Pure-`F+` / Thompson-`F` Generators `genB i` & `x0x2Bij` -/

/-- Pure-`F+` / Thompson-`F` bracket generator `B_i`:
    `B_i(u) = u` (`u ≤ i`), `2u - i` (`i ≤ u ≤ i + 1`), `u + 1` (`u ≥ i + 1`). -/
def genB (i : Int) : TropBij :=
  ⟨0, 0, [(Q.ofInt i, 1), (Q.ofInt (i + 1), -1)]⟩

theorem genB_wf (i : Int) : (genB i).WF := by
  refine ⟨⟨(Q.ofInt_lt_iff i (i + 1)).mpr (by omega), trivial⟩, fun p hp => ?_⟩
  simp only [genB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> omega

theorem genB_invariants (i : Int) :
    (genB i).B_trop = 2 ∧ (genB i).V_trop = 2 ∧ (genB i).P_trop = 3 := by
  have hd := (genB i).logTropRat_duality (genB_wf i)
  refine ⟨by rw [hd.2.2.2.2.1]; rfl, by rw [hd.2.2.2.2.2]; rfl, ?_⟩
  unfold TropBij.P_trop; rw [hd.2.2.2.2.1]; rfl

theorem liftBij_genB (k : Nat) (i : Int) :
    liftBij k (genB i) = genB (i + (k : Int)) := by
  unfold liftBij genB
  simp only [Q.pow2_zero, Q.one_mul, Q.zero_add, Q.sub_self, List.map_cons, List.map_nil]
  congr 1
  simp only [← Q.ofInt_add]
  have h1 : i + 1 + (k : Int) = i + (k : Int) + 1 := by omega
  rw [h1]

/-- Exact piecewise evaluation of `genB i`. -/
theorem evalBij_genB (i : Int) (u : Q) :
    evalBij (genB i) u =
    if u ≤ Q.ofInt i then u
    else if u ≤ Q.ofInt (i + 1) then Q.ofInt 2 * u - Q.ofInt i
    else u + 1 := by
  unfold evalBij genB evalBijAux
  dsimp only
  have h1 : Q.pow2 0 = 1 := Q.pow2_zero
  have h2 : Q.pow2 (0 + 1) = Q.ofInt 2 := Q.pow2_one
  have h3 : Q.pow2 (0 + 1 + -1) = 1 := Q.pow2_zero
  have hc1 : Q.pow2 0 * Q.ofInt i + 0 - Q.pow2 (0 + 1) * Q.ofInt i = -(Q.ofInt i) := by
    rw [h1, h2, Q.one_mul, Q.add_zero, ← Q.ofInt_mul, ← Q.ofInt_sub, ← Q.ofInt_neg]
    congr 1; omega
  have hc2 : Q.pow2 (0 + 1) * Q.ofInt (i + 1) + -(Q.ofInt i) -
      Q.pow2 (0 + 1 + -1) * Q.ofInt (i + 1) = 1 := by
    rw [h2, h3, Q.one_mul, ← Q.ofInt_mul, ← Q.ofInt_neg, ← Q.ofInt_add, ← Q.ofInt_sub]
    show Q.ofInt (2 * (i + 1) + -i - (i + 1)) = Q.ofInt 1
    congr 1; omega
  by_cases hle1 : u ≤ Q.ofInt i
  · rw [if_pos hle1, if_pos hle1, h1, Q.one_mul, Q.add_zero]
  · rw [if_neg hle1, if_neg hle1, hc1]
    unfold evalBijAux; dsimp only
    by_cases hle2 : u ≤ Q.ofInt (i + 1)
    · rw [if_pos hle2, if_pos hle2, h2, Q.sub_eq_add_neg]
    · rw [if_neg hle2, if_neg hle2, hc2]; unfold evalBijAux; rw [h3, Q.one_mul]

/-- Exact Thompson's group `F` defining relation: `B_{i+1} ∘ B_j = B_j ∘ B_i` for all `j < i`. -/
theorem thompson_F_relation_genB {j i : Int} (hji : j < i) (u : Q) :
    evalBij (compBij (genB (i + 1)) (genB j)) u =
    evalBij (compBij (genB j) (genB i)) u := by
  rw [evalBij_compBij (genB_wf (i + 1)) (genB_wf j) u,
      evalBij_compBij (genB_wf j) (genB_wf i) u,
      evalBij_genB j u, evalBij_genB i u]
  have hj1i : Q.ofInt (j + 1) ≤ Q.ofInt i := (Q.ofInt_le_iff _ _).mpr (by omega)
  have hji_q : Q.ofInt j < Q.ofInt i := (Q.ofInt_lt_iff _ _).mpr hji
  have hii1 : Q.ofInt i < Q.ofInt (i + 1) := (Q.ofInt_lt_iff _ _).mpr (by omega)
  have hj01 : Q.ofInt j < Q.ofInt (j + 1) := (Q.ofInt_lt_iff _ _).mpr (by omega)
  by_cases h1 : u ≤ Q.ofInt j
  · have h2 : u ≤ Q.ofInt i := Q.le_trans h1 (Q.le_of_lt hji_q)
    have h3 : u ≤ Q.ofInt (i + 1) := Q.le_trans h2 (Q.le_of_lt hii1)
    rw [if_pos h1, if_pos h2, evalBij_genB (i + 1) u, evalBij_genB j u, if_pos h3, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : u ≤ Q.ofInt (j + 1)
    · have h3 : u ≤ Q.ofInt i := Q.le_trans h2 hj1i
      rw [if_pos h2, if_pos h3, evalBij_genB (i + 1), evalBij_genB j u, if_neg h1, if_pos h2]
      have h2u_le : Q.ofInt 2 * u - Q.ofInt j ≤ Q.ofInt (i + 1) := by
        have hm := Q.mul_le_mul_of_nonneg_left h2 (by rw [Q.nonneg_iff_num, Q.ofInt_num]; decide : (0 : Q) ≤ Q.ofInt 2)
        have hsub := Q.add_le_add_right hm (-Q.ofInt j)
        have hcalc : Q.ofInt 2 * Q.ofInt (j + 1) + -Q.ofInt j = Q.ofInt (j + 2) := by
          rw [← Q.ofInt_mul, ← Q.ofInt_neg, ← Q.ofInt_add]; congr 1; omega
        rw [← Q.sub_eq_add_neg, hcalc] at hsub
        exact Q.le_trans hsub ((Q.ofInt_le_iff (j + 2) (i + 1)).mpr (by omega))
      rw [if_pos h2u_le]
    · rw [if_neg h2]
      by_cases h3 : u ≤ Q.ofInt i
      · rw [if_pos h3, evalBij_genB (i + 1), evalBij_genB j u, if_neg h1, if_neg h2]
        have hu1_le : u + 1 ≤ Q.ofInt (i + 1) := by
          have := Q.add_le_add_right h3 1
          have hi1 : Q.ofInt i + 1 = Q.ofInt (i + 1) := (Q.ofInt_add i 1).symm
          rwa [hi1] at this
        rw [if_pos hu1_le]
      · rw [if_neg h3]
        have h3' : Q.ofInt i < u := Q.not_le.mp h3
        by_cases h4 : u ≤ Q.ofInt (i + 1)
        · rw [if_pos h4, evalBij_genB (i + 1), evalBij_genB j]
          have hgt_i1 : Q.ofInt (i + 1) < u + 1 := by
            have := Q.add_lt_add_right h3' 1
            have hi1 : Q.ofInt i + 1 = Q.ofInt (i + 1) := (Q.ofInt_add i 1).symm
            rwa [hi1] at this
          have hle_i2 : u + 1 ≤ Q.ofInt (i + 1 + 1) := by
            have := Q.add_le_add_right h4 1
            have hi2 : Q.ofInt (i + 1) + 1 = Q.ofInt (i + 1 + 1) := (Q.ofInt_add (i + 1) 1).symm
            rwa [hi2] at this
          have h2u_gt_j1 : Q.ofInt (j + 1) < Q.ofInt 2 * u - Q.ofInt i := by
            have hgt_i : Q.ofInt i < Q.ofInt 2 * u - Q.ofInt i := by
              have h2u : Q.ofInt 2 * u = u + u := by
                have : Q.ofInt 2 = (1 : Q) + 1 := by
                  show Q.ofInt 2 = Q.ofInt 1 + Q.ofInt 1; rw [← Q.ofInt_add]; rfl
                rw [this, Q.right_distrib, Q.one_mul]
              rw [h2u]
              have hsub := Q.add_lt_add_right (Q.add_lt_add h3' h3') (-Q.ofInt i)
              have hL : Q.ofInt i + Q.ofInt i + -Q.ofInt i = Q.ofInt i := by
                rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
              rwa [hL] at hsub
            exact Q.lt_of_le_of_lt hj1i hgt_i
          have h2u_gt_j : Q.ofInt j < Q.ofInt 2 * u - Q.ofInt i := Q.lt_trans hj01 h2u_gt_j1
          rw [if_neg (Q.not_le.mpr hgt_i1), if_pos hle_i2,
              if_neg (Q.not_le.mpr h2u_gt_j), if_neg (Q.not_le.mpr h2u_gt_j1)]
          rw [Q.left_distrib, Q.mul_one, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
          have hconst : Q.ofInt 2 + -Q.ofInt (i + 1) = -Q.ofInt i + 1 := by
            rw [← Q.ofInt_neg, ← Q.ofInt_neg, ← Q.ofInt_add,
                show (1 : Q) = Q.ofInt 1 from rfl, ← Q.ofInt_add]
            congr 1; omega
          rw [Q.add_assoc, hconst, ← Q.add_assoc]
        · rw [if_neg h4, evalBij_genB (i + 1), evalBij_genB j]
          have h4' : Q.ofInt (i + 1) < u := Q.not_le.mp h4
          have hgt_i2 : Q.ofInt (i + 1 + 1) < u + 1 := by
            have := Q.add_lt_add_right h4' 1
            have hi2 : Q.ofInt (i + 1) + 1 = Q.ofInt (i + 1 + 1) := (Q.ofInt_add (i + 1) 1).symm
            rwa [hi2] at this
          have hgt_i1 : Q.ofInt (i + 1) < u + 1 :=
            Q.lt_trans ((Q.ofInt_lt_iff (i + 1) (i + 1 + 1)).mpr (by omega)) hgt_i2
          have hu1_gt_j1 : Q.ofInt (j + 1) < u + 1 :=
            Q.lt_trans (Q.lt_of_le_of_lt hj1i (Q.lt_trans hii1 h4'))
              (by rw [← Q.sub_pos]; have h1' : (u + 1) - u = 1 := by
                    rw [Q.sub_eq_add_neg, Q.add_comm u 1, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
                  rw [h1', Q.pos_iff_num]; decide)
          have hu1_gt_j : Q.ofInt j < u + 1 := Q.lt_trans hj01 hu1_gt_j1
          rw [if_neg (Q.not_le.mpr hgt_i1), if_neg (Q.not_le.mpr hgt_i2),
              if_neg (Q.not_le.mpr hu1_gt_j), if_neg (Q.not_le.mpr hu1_gt_j1)]

/-- Canonical `(x_0 · x_2)` element `B_2 ∘ B_0` (`= B_0 ∘ B_1` by Thompson's relation!):
    `u ↦ u` (`u ≤ 0`), `2u` (`0 ≤ u ≤ 2`), `u + 2` (`u ≥ 2`), with breaks `[(0, +1), (2, -1)]`. -/
def x0x2Step : TropBij := ⟨0, 0, [(0, 1), (Q.ofInt 2, -1)]⟩

theorem x0x2Step_wf : x0x2Step.WF := by
  refine ⟨⟨(Q.ofInt_lt_iff 0 2).mpr (by omega), trivial⟩, fun p hp => ?_⟩
  simp only [x0x2Step, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> omega

theorem compBij_genB2_genB0_eq_x0x2Step : compBij (genB 2) (genB 0) = x0x2Step := by
  have hb0_0 : evalBij (genB 0) 0 = 0 := by
    rw [evalBij_genB]
    have h00 : (0 : Q) ≤ Q.ofInt 0 := Q.le_refl 0
    rw [if_pos h00]
  have hb0_1 : evalBij (genB 0) 1 = Q.ofInt 2 := by
    rw [evalBij_genB]
    have h01 : ¬ ((1 : Q) ≤ Q.ofInt 0) := Q.not_le.mpr ((Q.ofInt_lt_iff 0 1).mpr (by omega))
    have h11 : (1 : Q) ≤ Q.ofInt (0 + 1) := Q.le_refl _
    rw [if_neg h01, if_pos h11, Q.mul_one]
    show Q.ofInt 2 - 0 = Q.ofInt 2
    rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  have hb0_2 : evalBij (genB 0) (Q.ofInt 2) = Q.ofInt 3 := by
    rw [evalBij_genB]
    have h02 : ¬ (Q.ofInt 2 ≤ Q.ofInt 0) := Q.not_le.mpr ((Q.ofInt_lt_iff 0 2).mpr (by omega))
    have h12 : ¬ (Q.ofInt 2 ≤ Q.ofInt (0 + 1)) := Q.not_le.mpr ((Q.ofInt_lt_iff 1 2).mpr (by omega))
    rw [if_neg h02, if_neg h12]
    show Q.ofInt 2 + Q.ofInt 1 = Q.ofInt 3
    rw [← Q.ofInt_add]; rfl
  have hinv_2 : evalBij (invBij (genB 0)) (Q.ofInt 2) = 1 := by
    rw [← hb0_1, evalBij_inv_left (genB_wf 0)]
  have hinv_3 : evalBij (invBij (genB 0)) (Q.ofInt 3) = Q.ofInt 2 := by
    rw [← hb0_2, evalBij_inv_left (genB_wf 0)]
  have hP : compCandPts (genB 2) (genB 0) = [0, 1, Q.ofInt 2] := by
    have hgb0 : (genB 0).corners = [0, 1] := rfl
    have hgb2 : (genB 2).corners = [Q.ofInt 2, Q.ofInt 3] := rfl
    unfold compCandPts
    rw [hgb0, hgb2]
    simp only [List.map_cons, List.map_nil, hinv_2, hinv_3]
    have hlt01 : (0 : Q) < 1 := (Q.ofInt_lt_iff 0 1).mpr (by omega)
    rw [mergeSortedUnique, if_pos hlt01]
    rw [mergeSortedUnique, if_neg (Q.lt_irrefl 1), if_pos rfl]
    rw [mergeSortedUnique]
  unfold compBij x0x2Step
  dsimp only
  rw [hP]
  simp only [List.map_cons, List.map_nil, hb0_0, hb0_1, hb0_2]
  have hj0 : (genB 2).jumpAt 0 + (genB 0).jumpAt 0 = 1 := by
    have h1 : (genB 2).jumpAt 0 = 0 := by
      show jumpAtList [(Q.ofInt 2, 1), (Q.ofInt 3, -1)] 0 = 0
      have h02 : (0 : Q) ≠ Q.ofInt 2 := Q.ne_of_lt ((Q.ofInt_lt_iff 0 2).mpr (by omega))
      have h03 : (0 : Q) ≠ Q.ofInt 3 := Q.ne_of_lt ((Q.ofInt_lt_iff 0 3).mpr (by omega))
      simp only [jumpAtList, h02, h03, ite_false]
    have h2 : (genB 0).jumpAt 0 = 1 := by
      show jumpAtList [(0, 1), (1, -1)] 0 = 1
      simp only [jumpAtList, ite_true]
    rw [h1, h2]; rfl
  have hj1 : (genB 2).jumpAt (Q.ofInt 2) + (genB 0).jumpAt 1 = 0 := by
    have h1 : (genB 2).jumpAt (Q.ofInt 2) = 1 := by
      show jumpAtList [(Q.ofInt 2, 1), (Q.ofInt 3, -1)] (Q.ofInt 2) = 1
      simp only [jumpAtList, ite_true]
    have h2 : (genB 0).jumpAt 1 = -1 := by
      show jumpAtList [(0, 1), (1, -1)] 1 = -1
      have h10 : (1 : Q) ≠ 0 := (Q.ne_of_lt ((Q.ofInt_lt_iff 0 1).mpr (by omega))).symm
      simp only [jumpAtList, h10, ite_false, ite_true]
    rw [h1, h2]; rfl
  have hj2 : (genB 2).jumpAt (Q.ofInt 3) + (genB 0).jumpAt (Q.ofInt 2) = -1 := by
    have h1 : (genB 2).jumpAt (Q.ofInt 3) = -1 := by
      show jumpAtList [(Q.ofInt 2, 1), (Q.ofInt 3, -1)] (Q.ofInt 3) = -1
      have h32 : Q.ofInt 3 ≠ Q.ofInt 2 := (Q.ne_of_lt ((Q.ofInt_lt_iff 2 3).mpr (by omega))).symm
      simp only [jumpAtList, h32, ite_false, ite_true]
    have h2 : (genB 0).jumpAt (Q.ofInt 2) = 0 := by
      show jumpAtList [(0, 1), (1, -1)] (Q.ofInt 2) = 0
      have h20 : Q.ofInt 2 ≠ 0 := (Q.ne_of_lt ((Q.ofInt_lt_iff 0 2).mpr (by omega))).symm
      have h21 : Q.ofInt 2 ≠ 1 := (Q.ne_of_lt ((Q.ofInt_lt_iff 1 2).mpr (by omega))).symm
      simp only [jumpAtList, h20, h21, ite_false]
    rw [h1, h2]; rfl
  rw [hj0, hj1, hj2]
  show TropBij.mk (0 + 0) (Q.pow2 0 * 0 + 0)
    (List.filter (fun q : Q × Int => decide (q.2 ≠ 0)) [(0, 1), (1, 0), (Q.ofInt 2, -1)]) =
    ⟨0, 0, [(0, 1), (Q.ofInt 2, -1)]⟩
  rw [Q.pow2_zero, Q.mul_zero, Q.add_zero]
  rfl


-- =============================================================================
-- PART 4: HEADLINE 2 — Tropical Shared-DAG Strahler Width Algebra (`TropSLPDAG`,
--         `StCAS_trop`, Polynomial & Quasi-Polynomial Width + `DetQuasiPolyRAM`)
-- =============================================================================

/-- Node constructors of an arbitrary shared Straight-Line Program DAG over 1D Tropical
    Rational Bijections (`TropSLPDAG`), supporting arbitrary `l = r` sharing. -/
inductive TropSLPDAGNode where
  | leaf (f : TropBij)
  | comp (l r : Nat)
  | inv  (u : Nat)
  | lift (k u : Nat)
  | pow  (k u : Nat)
  deriving DecidableEq

/-- An arbitrary shared DAG of 1D tropical rational bijections in topological order
    (`l, r, u < i`). Notice ZERO `widthOk` or UTLC assumptions are postulated: local
    additivity is derived unconditionally from `theorem_tropical_rcm_zero_unconditional`! -/
structure TropSLPDAG where
  size   : Nat
  node   : Nat → TropSLPDAGNode
  topOrd : ∀ i, i < size → match node i with
    | .leaf f   => f.WF
    | .comp l r => l < i ∧ r < i
    | .inv u    => u < i
    | .lift _ u => u < i
    | .pow _ u  => u < i

/-- Exact semantic evaluation of node `i` of a `TropSLPDAG` to a canonical `TropBij`. -/
def TropSLPDAG.evalNode (D : TropSLPDAG) : Nat → TropBij
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .leaf f => f
      | .comp l r =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        compBij (D.evalNode l) (D.evalNode r)
      | .inv u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        invBij (D.evalNode u)
      | .lift k u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        liftBij k (D.evalNode u)
      | .pow k u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        powBij k (D.evalNode u)
    else idBij
termination_by i => i

theorem TropSLPDAG.evalNode_leaf (D : TropSLPDAG) {i : Nat} {f : TropBij} (hi : i < D.size)
    (hnd : D.node i = .leaf f) : D.evalNode i = f := by
  rw [TropSLPDAG.evalNode]; simp only [hi, dite_true]; split <;> simp_all

theorem TropSLPDAG.evalNode_comp (D : TropSLPDAG) {i l r : Nat} (hi : i < D.size)
    (hnd : D.node i = .comp l r) : D.evalNode i = compBij (D.evalNode l) (D.evalNode r) := by
  rw [TropSLPDAG.evalNode]; simp only [hi, dite_true]; split <;> simp_all

theorem TropSLPDAG.evalNode_inv (D : TropSLPDAG) {i u : Nat} (hi : i < D.size)
    (hnd : D.node i = .inv u) : D.evalNode i = invBij (D.evalNode u) := by
  rw [TropSLPDAG.evalNode]; simp only [hi, dite_true]; split <;> simp_all

theorem TropSLPDAG.evalNode_lift (D : TropSLPDAG) {i k u : Nat} (hi : i < D.size)
    (hnd : D.node i = .lift k u) : D.evalNode i = liftBij k (D.evalNode u) := by
  rw [TropSLPDAG.evalNode]; simp only [hi, dite_true]; split <;> simp_all

theorem TropSLPDAG.evalNode_pow (D : TropSLPDAG) {i k u : Nat} (hi : i < D.size)
    (hnd : D.node i = .pow k u) : D.evalNode i = powBij k (D.evalNode u) := by
  rw [TropSLPDAG.evalNode]; simp only [hi, dite_true]; split <;> simp_all

/-- Automatic semantic well-formedness of every node in ANY `TropSLPDAG`. -/
theorem TropSLPDAG.evalNode_wf (D : TropSLPDAG) :
    ∀ i, i < D.size → (D.evalNode i).WF := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    cases hnd : D.node i with
    | leaf f => rw [D.evalNode_leaf hi hnd]; rw [hnd] at htop; exact htop
    | comp l r =>
      rw [hnd] at htop; rw [D.evalNode_comp hi hnd]
      exact compBij_wf (ih l htop.1 (Nat.lt_trans htop.1 hi)) (ih r htop.2 (Nat.lt_trans htop.2 hi))
    | inv u =>
      rw [hnd] at htop; rw [D.evalNode_inv hi hnd]
      exact invBij_wf (ih u htop (Nat.lt_trans htop hi))
    | lift k u =>
      rw [hnd] at htop; rw [D.evalNode_lift hi hnd]
      exact liftBij_wf k (ih u htop (Nat.lt_trans htop hi))
    | pow k u =>
      rw [hnd] at htop; rw [D.evalNode_pow hi hnd]
      exact powBij_wf (ih u htop (Nat.lt_trans htop hi)) k

/-- Boolean check for whether node `i` of `D` is an `R_cm` violation (`P_trop(v) ≥ P_trop(l) + P_trop(r)`). -/
def TropSLPDAG.nodeIsRcmViolation (D : TropSLPDAG) (i : Nat) : Bool :=
  if i < D.size then
    match D.node i with
    | .comp l r => decide ((D.evalNode i).P_trop ≥ (D.evalNode l).P_trop + (D.evalNode r).P_trop)
    | _ => false
  else false

/-- Total count of `R_cm` violations across all nodes `0 ≤ i < D.size` of `D`. -/
def TropSLPDAG.rcmViolationCount (D : TropSLPDAG) : Nat :=
  ((List.range D.size).filter D.nodeIsRcmViolation).length

/-- **Universal Zero-`R_cm` Theorem on Arbitrary Shared DAGs (`theorem_tropSLPDAG_rcm_count_zero`)**:
    In EVERY shared `TropSLPDAG` `D`, the count of `R_cm` violations is identically `0`! -/
theorem theorem_tropSLPDAG_rcm_count_zero (D : TropSLPDAG) :
    D.rcmViolationCount = 0 ∧
    (∀ i l r, i < D.size → D.node i = .comp l r →
      (D.evalNode i).B_trop ≤ (D.evalNode l).B_trop + (D.evalNode r).B_trop ∧
      (D.evalNode i).V_trop ≤ (D.evalNode l).V_trop + (D.evalNode r).V_trop ∧
      (D.evalNode i).P_trop < (D.evalNode l).P_trop + (D.evalNode r).P_trop) := by
  have hall : ∀ i l r, i < D.size → D.node i = .comp l r →
      (D.evalNode i).B_trop ≤ (D.evalNode l).B_trop + (D.evalNode r).B_trop ∧
      (D.evalNode i).V_trop ≤ (D.evalNode l).V_trop + (D.evalNode r).V_trop ∧
      (D.evalNode i).P_trop < (D.evalNode l).P_trop + (D.evalNode r).P_trop := by
    intro i l r hi hnd
    have htop := D.topOrd i hi; rw [hnd] at htop
    have hwfL := D.evalNode_wf l (Nat.lt_trans htop.1 hi)
    have hwfR := D.evalNode_wf r (Nat.lt_trans htop.2 hi)
    have hrcm := theorem_tropical_rcm_zero_unconditional hwfL hwfR
    rw [D.evalNode_comp hi hnd]
    exact ⟨hrcm.1, hrcm.2.1, hrcm.2.2.1⟩
  refine ⟨?_, hall⟩
  unfold TropSLPDAG.rcmViolationCount
  have hfalse : ∀ x ∈ List.range D.size, D.nodeIsRcmViolation x = false := by
    intro x hx
    have hlt : x < D.size := List.mem_range.mp hx
    unfold TropSLPDAG.nodeIsRcmViolation
    rw [if_pos hlt]
    cases hnd : D.node x with
    | comp l r =>
      have h := (hall x l r hlt hnd).2.2
      exact decide_eq_false (by omega)
    | leaf _ => rfl
    | inv _ => rfl
    | lift _ _ => rfl
    | pow _ _ => rfl
  have hnil : ∀ (l : List Nat), (∀ x ∈ l, D.nodeIsRcmViolation x = false) →
      (l.filter D.nodeIsRcmViolation).length = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hf
      simp only [List.filter_cons, hf a (List.Mem.head _), Bool.false_eq_true, ite_false]
      exact ih (fun x hx => hf x (List.Mem.tail _ hx))
  exact hnil (List.range D.size) hfalse

/-! ### 4.1 Generic Subadditive Tropical Measure & Strahler Rank Algebra -/

/-- A subadditive invariant measure `μ : TropBij → Nat` whose local additivity is proved
    from `theorem_tropical_rcm_zero_unconditional`. -/
structure TropMeasure where
  val      : TropBij → Nat
  val_id   : ∀ f, f.WF → val idBij ≤ val f
  val_inv  : ∀ f, f.WF → val (invBij f) = val f
  val_lift : ∀ k f, f.WF → val (liftBij k f) = val f
  val_comp : ∀ f g, f.WF → g.WF → val (compBij f g) ≤ val f + val g
  val_pow  : ∀ k f, f.WF → 1 ≤ k → val (powBij k f) ≤ k * val f

/-- Tropical piece-count measure `P_trop(f) = B_trop(f) + 1`. -/
def measP : TropMeasure where
  val      := TropBij.P_trop
  val_id   := fun f _ => by unfold TropBij.P_trop; rw [idBij_B_trop]; omega
  val_inv  := fun _ hf => (invBij_preserves_invariants hf).2.2
  val_lift := fun k _ hf => (liftBij_preserves_invariants k hf).2.2
  val_comp := fun _ _ hf hg => Nat.le_of_lt (theorem_tropical_rcm_zero_unconditional hf hg).2.2.1
  val_pow  := fun k _ hf hk => (theorem_tropical_pow_subadditive hf k).2.2 hk

/-- Tropical corner-count measure `B_trop(f) = |corners(f)|`. -/
def measB : TropMeasure where
  val      := TropBij.B_trop
  val_id   := fun _ _ => by rw [idBij_B_trop]; exact Nat.zero_le _
  val_inv  := fun _ hf => (invBij_preserves_invariants hf).1
  val_lift := fun k _ hf => (liftBij_preserves_invariants k hf).1
  val_comp := fun _ _ hf hg => (theorem_tropical_rcm_zero_unconditional hf hg).1
  val_pow  := fun k _ hf _ => (theorem_tropical_pow_subadditive hf k).1

/-- Tropical degree/variation measure `V_trop(f) = deg(τ_+) + deg(τ_-)`. -/
def measV : TropMeasure where
  val      := TropBij.V_trop
  val_id   := fun _ _ => by rw [idBij_V_trop]; exact Nat.zero_le _
  val_inv  := fun _ hf => (invBij_preserves_invariants hf).2.1
  val_lift := fun k _ hf => (liftBij_preserves_invariants k hf).2.1
  val_comp := fun _ _ hf hg => (theorem_tropical_rcm_zero_unconditional hf hg).2.1
  val_pow  := fun k _ hf _ => (theorem_tropical_pow_subadditive hf k).2.1

/-- Binary Strahler rank combiner `comb(a, b) := if a = b then a + 1 else max a b`. -/
def strahlerComb (a b : Nat) : Nat :=
  if a = b then a + 1 else max a b

theorem strahlerComb_mono {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    strahlerComb a b ≤ strahlerComb a' b' := by
  unfold strahlerComb
  split <;> split <;> omega

theorem max_le_strahlerComb (a b : Nat) : max a b ≤ strahlerComb a b := by
  unfold strahlerComb; split <;> omega

/-- Leaf bound predicate: every leaf of `D` obeys `μ(f) ≤ B`. -/
def TropSLPDAG.LeafBound (μ : TropMeasure) (D : TropSLPDAG) (B : Nat) : Prop :=
  ∀ i, i < D.size → match D.node i with
    | .leaf f => μ.val f ≤ B
    | _ => True

/-- **Tropical Amplifying Strahler Rank `strahlerRank μ D i`** on an arbitrary shared `TropSLPDAG`:
    - `leaf`: `0`
    - `inv u` / `lift k u`: `rank(u)`
    - `comp l r`: if `μ(i) > max(μ(l), μ(r))` then `strahlerComb (rank l) (rank r)` else `max (rank l) (rank r)`
    - `pow k u`: if `μ(i) > μ(u)` then `rank(u) + ceilLog2 k` else `rank(u)`. -/
def TropSLPDAG.strahlerRank (μ : TropMeasure) (D : TropSLPDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .leaf _ => 0
      | .inv u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerRank μ u
      | .lift _ u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerRank μ u
      | .comp l r =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        let sl := D.strahlerRank μ l
        let sr := D.strahlerRank μ r
        if μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) then
          strahlerComb sl sr
        else max sl sr
      | .pow k u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        if μ.val (D.evalNode i) > μ.val (D.evalNode u) then
          D.strahlerRank μ u + ceilLog2 k
        else D.strahlerRank μ u
    else 0
termination_by i => i

/-- Drift-tolerant Tropical Amplifying Strahler Rank `strahlerRankDrift μ B D i` (allowing
    additive drift steps `μ(i) ≤ max(μ(l), μ(r)) + B` at rank `0`, matching Track 35G `StCAS`). -/
def TropSLPDAG.strahlerRankDrift (μ : TropMeasure) (B : Nat) (D : TropSLPDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .leaf _ => 0
      | .inv u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerRankDrift μ B u
      | .lift _ u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerRankDrift μ B u
      | .comp l r =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        let sl := D.strahlerRankDrift μ B l
        let sr := D.strahlerRankDrift μ B r
        if μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) + B then
          strahlerComb sl sr
        else max sl sr
      | .pow k u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        if μ.val (D.evalNode i) > μ.val (D.evalNode u) + B then
          D.strahlerRankDrift μ B u + ceilLog2 k
        else D.strahlerRankDrift μ B u
    else 0
termination_by i => i

/-- Joint Tropical Amplifying Strahler Rank tracking amplification of EITHER `P_trop` OR `V_trop`. -/
def TropSLPDAG.stcasJoint (D : TropSLPDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .leaf _ => 0
      | .inv u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.stcasJoint u
      | .lift _ u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.stcasJoint u
      | .comp l r =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        let sl := D.stcasJoint l
        let sr := D.stcasJoint r
        if (D.evalNode i).P_trop > max (D.evalNode l).P_trop (D.evalNode r).P_trop ∨
           (D.evalNode i).V_trop > max (D.evalNode l).V_trop (D.evalNode r).V_trop then
          strahlerComb sl sr
        else max sl sr
      | .pow k u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        if (D.evalNode i).P_trop > (D.evalNode u).P_trop ∨
           (D.evalNode i).V_trop > (D.evalNode u).V_trop then
          D.stcasJoint u + ceilLog2 k
        else D.stcasJoint u
    else 0
termination_by i => i

/-- Linear spine amplifying depth on a `TropSLPDAG` (`max(d l, d r) + 1` on amplifying `comp`). -/
def TropSLPDAG.spineAmpDepth (μ : TropMeasure) (D : TropSLPDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .leaf _ => 0
      | .inv u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.spineAmpDepth μ u
      | .lift _ u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.spineAmpDepth μ u
      | .comp l r =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        if μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) then
          max (D.spineAmpDepth μ l) (D.spineAmpDepth μ r) + 1
        else max (D.spineAmpDepth μ l) (D.spineAmpDepth μ r)
      | .pow k u =>
        have _ : u < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        if μ.val (D.evalNode i) > μ.val (D.evalNode u) then
          D.spineAmpDepth μ u + ceilLog2 k
        else D.spineAmpDepth μ u
    else 0
termination_by i => i

/-- Primary Tropical Amplifying Strahler Rank `StCAS_trop` (`P_trop`-amplifying). -/
abbrev TropSLPDAG.stcasTrop (D : TropSLPDAG) (i : Nat) : Nat := D.strahlerRank measP i

/-- Tropical Variation Amplifying Strahler Rank `StCAS_var` (`V_trop`-amplifying). -/
abbrev TropSLPDAG.stcasVar (D : TropSLPDAG) (i : Nat) : Nat := D.strahlerRank measV i

/-- Drift-tolerant Tropical Strahler Rank `StCAS_trop_drift` (matching Track 35G `StCAS`). -/
abbrev TropSLPDAG.stcasTropDrift (B : Nat) (D : TropSLPDAG) (i : Nat) : Nat := D.strahlerRankDrift measP B i

-- Unfolding lemmas for `strahlerRank`, `strahlerRankDrift`, `stcasJoint`, `spineAmpDepth`
private theorem strahlerRank_leaf (μ : TropMeasure) (D : TropSLPDAG) {i : Nat} {f : TropBij}
    (hi : i < D.size) (hnd : D.node i = .leaf f) : D.strahlerRank μ i = 0 := by
  rw [TropSLPDAG.strahlerRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRank_inv (μ : TropMeasure) (D : TropSLPDAG) {i u : Nat}
    (hi : i < D.size) (hnd : D.node i = .inv u) : D.strahlerRank μ i = D.strahlerRank μ u := by
  rw [TropSLPDAG.strahlerRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRank_lift (μ : TropMeasure) (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .lift k u) : D.strahlerRank μ i = D.strahlerRank μ u := by
  rw [TropSLPDAG.strahlerRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRank_comp (μ : TropMeasure) (D : TropSLPDAG) {i l r : Nat}
    (hi : i < D.size) (hnd : D.node i = .comp l r) :
    D.strahlerRank μ i =
      if μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) then
        strahlerComb (D.strahlerRank μ l) (D.strahlerRank μ r)
      else max (D.strahlerRank μ l) (D.strahlerRank μ r) := by
  rw [TropSLPDAG.strahlerRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRank_pow (μ : TropMeasure) (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .pow k u) :
    D.strahlerRank μ i =
      if μ.val (D.evalNode i) > μ.val (D.evalNode u) then
        D.strahlerRank μ u + ceilLog2 k
      else D.strahlerRank μ u := by
  rw [TropSLPDAG.strahlerRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRankDrift_leaf (μ : TropMeasure) (B : Nat) (D : TropSLPDAG) {i : Nat} {f : TropBij}
    (hi : i < D.size) (hnd : D.node i = .leaf f) : D.strahlerRankDrift μ B i = 0 := by
  rw [TropSLPDAG.strahlerRankDrift]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRankDrift_inv (μ : TropMeasure) (B : Nat) (D : TropSLPDAG) {i u : Nat}
    (hi : i < D.size) (hnd : D.node i = .inv u) :
    D.strahlerRankDrift μ B i = D.strahlerRankDrift μ B u := by
  rw [TropSLPDAG.strahlerRankDrift]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRankDrift_lift (μ : TropMeasure) (B : Nat) (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .lift k u) :
    D.strahlerRankDrift μ B i = D.strahlerRankDrift μ B u := by
  rw [TropSLPDAG.strahlerRankDrift]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRankDrift_comp (μ : TropMeasure) (B : Nat) (D : TropSLPDAG) {i l r : Nat}
    (hi : i < D.size) (hnd : D.node i = .comp l r) :
    D.strahlerRankDrift μ B i =
      if μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) + B then
        strahlerComb (D.strahlerRankDrift μ B l) (D.strahlerRankDrift μ B r)
      else max (D.strahlerRankDrift μ B l) (D.strahlerRankDrift μ B r) := by
  rw [TropSLPDAG.strahlerRankDrift]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahlerRankDrift_pow (μ : TropMeasure) (B : Nat) (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .pow k u) :
    D.strahlerRankDrift μ B i =
      if μ.val (D.evalNode i) > μ.val (D.evalNode u) + B then
        D.strahlerRankDrift μ B u + ceilLog2 k
      else D.strahlerRankDrift μ B u := by
  rw [TropSLPDAG.strahlerRankDrift]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasJoint_leaf (D : TropSLPDAG) {i : Nat} {f : TropBij}
    (hi : i < D.size) (hnd : D.node i = .leaf f) : D.stcasJoint i = 0 := by
  rw [TropSLPDAG.stcasJoint]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasJoint_inv (D : TropSLPDAG) {i u : Nat}
    (hi : i < D.size) (hnd : D.node i = .inv u) : D.stcasJoint i = D.stcasJoint u := by
  rw [TropSLPDAG.stcasJoint]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasJoint_lift (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .lift k u) : D.stcasJoint i = D.stcasJoint u := by
  rw [TropSLPDAG.stcasJoint]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasJoint_comp (D : TropSLPDAG) {i l r : Nat}
    (hi : i < D.size) (hnd : D.node i = .comp l r) :
    D.stcasJoint i =
      if (D.evalNode i).P_trop > max (D.evalNode l).P_trop (D.evalNode r).P_trop ∨
         (D.evalNode i).V_trop > max (D.evalNode l).V_trop (D.evalNode r).V_trop then
        strahlerComb (D.stcasJoint l) (D.stcasJoint r)
      else max (D.stcasJoint l) (D.stcasJoint r) := by
  rw [TropSLPDAG.stcasJoint]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasJoint_pow (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .pow k u) :
    D.stcasJoint i =
      if (D.evalNode i).P_trop > (D.evalNode u).P_trop ∨
         (D.evalNode i).V_trop > (D.evalNode u).V_trop then
        D.stcasJoint u + ceilLog2 k
      else D.stcasJoint u := by
  rw [TropSLPDAG.stcasJoint]; simp only [hi, dite_true]; split <;> simp_all

private theorem spineAmpDepth_leaf (μ : TropMeasure) (D : TropSLPDAG) {i : Nat} {f : TropBij}
    (hi : i < D.size) (hnd : D.node i = .leaf f) : D.spineAmpDepth μ i = 0 := by
  rw [TropSLPDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spineAmpDepth_inv (μ : TropMeasure) (D : TropSLPDAG) {i u : Nat}
    (hi : i < D.size) (hnd : D.node i = .inv u) : D.spineAmpDepth μ i = D.spineAmpDepth μ u := by
  rw [TropSLPDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spineAmpDepth_lift (μ : TropMeasure) (D : TropSLPDAG) {i k u : Nat}
    (hi : i < D.size) (hnd : D.node i = .lift k u) : D.spineAmpDepth μ i = D.spineAmpDepth μ u := by
  rw [TropSLPDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spineAmpDepth_comp (μ : TropMeasure) (D : TropSLPDAG) {i l r : Nat}
    (hi : i < D.size) (hnd : D.node i = .comp l r) :
    D.spineAmpDepth μ i =
      if μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) then
        max (D.spineAmpDepth μ l) (D.spineAmpDepth μ r) + 1
      else max (D.spineAmpDepth μ l) (D.spineAmpDepth μ r) := by
  rw [TropSLPDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

/-- Monotonicity hierarchy: `StCAS_trop_drift ≤ StCAS_trop ≤ StCAS_joint` and
    `StCAS_var ≤ StCAS_joint`, plus `StCAS_trop ≤ spineAmpDepth`. -/
theorem strahlerRank_hierarchy (D : TropSLPDAG) (B : Nat) :
    ∀ i, i < D.size →
      D.stcasTropDrift B i ≤ D.stcasTrop i ∧
      D.stcasTrop i ≤ D.stcasJoint i ∧
      D.stcasVar i ≤ D.stcasJoint i ∧
      D.stcasTrop i ≤ D.spineAmpDepth measP i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    dsimp only [TropSLPDAG.stcasTropDrift, TropSLPDAG.stcasTrop, TropSLPDAG.stcasVar]
    cases hnd : D.node i with
    | leaf f =>
      rw [strahlerRankDrift_leaf measP B D hi hnd, strahlerRank_leaf measP D hi hnd,
          strahlerRank_leaf measV D hi hnd, stcasJoint_leaf D hi hnd, spineAmpDepth_leaf measP D hi hnd]
      exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
    | inv u =>
      rw [hnd] at htop
      rw [strahlerRankDrift_inv measP B D hi hnd, strahlerRank_inv measP D hi hnd,
          strahlerRank_inv measV D hi hnd, stcasJoint_inv D hi hnd, spineAmpDepth_inv measP D hi hnd]
      exact ih u htop (Nat.lt_trans htop hi)
    | lift k u =>
      rw [hnd] at htop
      rw [strahlerRankDrift_lift measP B D hi hnd, strahlerRank_lift measP D hi hnd,
          strahlerRank_lift measV D hi hnd, stcasJoint_lift D hi hnd, spineAmpDepth_lift measP D hi hnd]
      exact ih u htop (Nat.lt_trans htop hi)
    | comp l r =>
      rw [hnd] at htop
      have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi)
      have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi)
      dsimp only [TropSLPDAG.stcasTropDrift, TropSLPDAG.stcasTrop, TropSLPDAG.stcasVar] at ihl ihr
      rw [strahlerRankDrift_comp measP B D hi hnd, strahlerRank_comp measP D hi hnd,
          strahlerRank_comp measV D hi hnd, stcasJoint_comp D hi hnd, spineAmpDepth_comp measP D hi hnd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split
        · rw [if_pos (by omega)]; exact strahlerComb_mono ihl.1 ihr.1
        · split
          · exact Nat.le_trans (by omega : max _ _ ≤ max (D.strahlerRank measP l) (D.strahlerRank measP r)) (max_le_strahlerComb _ _)
          · omega
      · split
        · rw [if_pos (Or.inl ‹_›)]; exact strahlerComb_mono ihl.2.1 ihr.2.1
        · split
          · exact Nat.le_trans (by omega : max _ _ ≤ max (D.stcasJoint l) (D.stcasJoint r)) (max_le_strahlerComb _ _)
          · omega
      · split
        · rw [if_pos (Or.inr ‹_›)]; exact strahlerComb_mono ihl.2.2.1 ihr.2.2.1
        · split
          · exact Nat.le_trans (by omega : max _ _ ≤ max (D.stcasJoint l) (D.stcasJoint r)) (max_le_strahlerComb _ _)
          · omega
      · split
        · unfold strahlerComb; split <;> omega
        · omega
    | pow k u =>
      rw [hnd] at htop
      have ihu := ih u htop (Nat.lt_trans htop hi)
      dsimp only [TropSLPDAG.stcasTropDrift, TropSLPDAG.stcasTrop, TropSLPDAG.stcasVar] at ihu
      rw [strahlerRankDrift_pow measP B D hi hnd, strahlerRank_pow measP D hi hnd,
          strahlerRank_pow measV D hi hnd, stcasJoint_pow D hi hnd]
      have hsp : D.spineAmpDepth measP i =
          if measP.val (D.evalNode i) > measP.val (D.evalNode u) then
            D.spineAmpDepth measP u + ceilLog2 k
          else D.spineAmpDepth measP u := by
        rw [TropSLPDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all
      rw [hsp]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split
        · rw [if_pos (by omega)]; omega
        · split <;> omega
      · split
        · rw [if_pos (Or.inl ‹_›)]; omega
        · split <;> omega
      · split
        · rw [if_pos (Or.inr ‹_›)]; omega
        · split <;> omega
      · split <;> omega

/-- **Sharp Universal Subadditive Strahler Induction (`strahler_measure_sharp_bound`)**:
    For ANY subadditive measure `μ : TropMeasure`, ANY shared `TropSLPDAG` `D` with leaf bound
    `B ≥ 1`, and ANY Strahler rank `s : Nat`:
      `∀ i < D.size, D.strahlerRank μ i ≤ s → μ.val (D.evalNode i) ≤ B * (D.size + 1) ^ s`!
    Derives local additivity strictly from `μ.val_comp` (which comes unconditionally from
    `theorem_tropical_rcm_zero_unconditional`)! -/
theorem strahler_measure_sharp_bound (μ : TropMeasure) (D : TropSLPDAG) (B : Nat)
    (_hB : 1 ≤ B) (hLeaf : D.LeafBound μ B) :
    ∀ s : Nat, ∀ i, i < D.size → D.strahlerRank μ i ≤ s →
      μ.val (D.evalNode i) ≤ B * (D.size + 1) ^ s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    cases s with
    | zero =>
      intro i
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        intro hi hri
        have htop := D.topOrd i hi
        have hlf := hLeaf i hi
        simp only [Nat.pow_zero, Nat.mul_one]
        cases hnd : D.node i with
        | leaf f =>
          rw [hnd] at hlf; rw [D.evalNode_leaf hi hnd]; exact hlf
        | inv u =>
          rw [hnd] at htop; rw [D.evalNode_inv hi hnd, μ.val_inv _ (D.evalNode_wf u (Nat.lt_trans htop hi))]
          have hru : D.strahlerRank μ u ≤ 0 := by rw [← strahlerRank_inv μ D hi hnd]; exact hri
          have h := ihi u htop (Nat.lt_trans htop hi) hru
          simpa only [Nat.pow_zero, Nat.mul_one] using h
        | lift k u =>
          rw [hnd] at htop; rw [D.evalNode_lift hi hnd, μ.val_lift k _ (D.evalNode_wf u (Nat.lt_trans htop hi))]
          have hru : D.strahlerRank μ u ≤ 0 := by rw [← strahlerRank_lift μ D hi hnd]; exact hri
          have h := ihi u htop (Nat.lt_trans htop hi) hru
          simpa only [Nat.pow_zero, Nat.mul_one] using h
        | comp l r =>
          rw [hnd] at htop
          have hst := strahlerRank_comp μ D hi hnd
          rw [hst] at hri
          by_cases hamp : μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r))
          · rw [if_pos hamp] at hri
            unfold strahlerComb at hri; split at hri <;> omega
          · rw [if_neg hamp] at hri
            have ihl := ihi l htop.1 (Nat.lt_trans htop.1 hi) (by omega)
            have ihr := ihi r htop.2 (Nat.lt_trans htop.2 hi) (by omega)
            simp only [Nat.pow_zero, Nat.mul_one] at ihl ihr
            omega
        | pow k u =>
          rw [hnd] at htop
          have hst := strahlerRank_pow μ D hi hnd
          rw [hst] at hri
          by_cases hamp : μ.val (D.evalNode i) > μ.val (D.evalNode u)
          · rw [if_pos hamp] at hri
            have hk2 : 2 ≤ k := by
              by_cases hk0 : k = 0
              · subst hk0; rw [D.evalNode_pow hi hnd] at hamp
                have := μ.val_id _ (D.evalNode_wf u (Nat.lt_trans htop hi)); simp only [powBij] at hamp; omega
              · by_cases hk1 : k = 1
                · subst hk1; rw [D.evalNode_pow hi hnd] at hamp; simp only [powBij] at hamp; omega
                · omega
            have hcl := ceilLog2_pos hk2; omega
          · rw [if_neg hamp] at hri
            have ihu := ihi u htop (Nat.lt_trans htop hi) hri
            simp only [Nat.pow_zero, Nat.mul_one] at ihu
            omega
    | succ k =>
      let E := B * (D.size + 1) ^ k
      have hB_le_E : B ≤ E := by
        have hp1 : 1 ≤ (D.size + 1) ^ k := Nat.pow_pos (by omega)
        calc B = B * 1 := (Nat.mul_one B).symm
          _ ≤ B * (D.size + 1) ^ k := Nat.mul_le_mul_left B hp1
      have hinner : ∀ i, i < D.size → D.strahlerRank μ i ≤ k + 1 →
          μ.val (D.evalNode i) ≤ E * (i + 1) := by
        intro i
        induction i using Nat.strongRecOn with
        | ind i ihi =>
          intro hi hri
          have htop := D.topOrd i hi
          have hlf := hLeaf i hi
          cases hnd : D.node i with
          | leaf f =>
            rw [hnd] at hlf; rw [D.evalNode_leaf hi hnd]
            have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
            omega
          | inv u =>
            rw [hnd] at htop
            rw [D.evalNode_inv hi hnd, μ.val_inv _ (D.evalNode_wf u (Nat.lt_trans htop hi))]
            have hru : D.strahlerRank μ u ≤ k + 1 := by rw [← strahlerRank_inv μ D hi hnd]; exact hri
            exact Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hru) (Nat.mul_le_mul_left E (by omega))
          | lift m u =>
            rw [hnd] at htop
            rw [D.evalNode_lift hi hnd, μ.val_lift m _ (D.evalNode_wf u (Nat.lt_trans htop hi))]
            have hru : D.strahlerRank μ u ≤ k + 1 := by rw [← strahlerRank_lift μ D hi hnd]; exact hri
            exact Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hru) (Nat.mul_le_mul_left E (by omega))
          | comp l r =>
            rw [hnd] at htop
            have hst := strahlerRank_comp μ D hi hnd
            rw [hst] at hri
            by_cases hamp : μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r))
            · rw [if_pos hamp] at hri
              have hle_both : D.strahlerRank μ l ≤ k + 1 ∧ D.strahlerRank μ r ≤ k + 1 := by
                unfold strahlerComb at hri; split at hri <;> omega
              have hone_le_k : D.strahlerRank μ l ≤ k ∨ D.strahlerRank μ r ≤ k := by
                unfold strahlerComb at hri
                by_cases hlr : D.strahlerRank μ l = D.strahlerRank μ r
                · rw [if_pos hlr] at hri; exact Or.inl (by omega)
                · rw [if_neg hlr] at hri; omega
              have hadd : μ.val (D.evalNode i) ≤ μ.val (D.evalNode l) + μ.val (D.evalNode r) := by
                rw [D.evalNode_comp hi hnd]
                exact μ.val_comp _ _ (D.evalNode_wf l (Nat.lt_trans htop.1 hi))
                                     (D.evalNode_wf r (Nat.lt_trans htop.2 hi))
              have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
              rcases hone_le_k with hlk | hrk
              · have hwl : μ.val (D.evalNode l) ≤ E := ihs k (by omega) l (Nat.lt_trans htop.1 hi) hlk
                have hwr : μ.val (D.evalNode r) ≤ E * i :=
                  Nat.le_trans (ihi r htop.2 (Nat.lt_trans htop.2 hi) hle_both.2)
                    (Nat.mul_le_mul_left E (by omega))
                omega
              · have hwr : μ.val (D.evalNode r) ≤ E := ihs k (by omega) r (Nat.lt_trans htop.2 hi) hrk
                have hwl : μ.val (D.evalNode l) ≤ E * i :=
                  Nat.le_trans (ihi l htop.1 (Nat.lt_trans htop.1 hi) hle_both.1)
                    (Nat.mul_le_mul_left E (by omega))
                omega
            · rw [if_neg hamp] at hri
              have hwl : μ.val (D.evalNode l) ≤ E * (i + 1) :=
                Nat.le_trans (ihi l htop.1 (Nat.lt_trans htop.1 hi) (by omega))
                  (Nat.mul_le_mul_left E (by omega))
              have hwr : μ.val (D.evalNode r) ≤ E * (i + 1) :=
                Nat.le_trans (ihi r htop.2 (Nat.lt_trans htop.2 hi) (by omega))
                  (Nat.mul_le_mul_left E (by omega))
              omega
          | pow m u =>
            rw [hnd] at htop
            have hst := strahlerRank_pow μ D hi hnd
            rw [hst] at hri
            by_cases hamp : μ.val (D.evalNode i) > μ.val (D.evalNode u)
            · rw [if_pos hamp] at hri
              have hm2 : 2 ≤ m := by
                by_cases hm0 : m = 0
                · subst hm0; rw [D.evalNode_pow hi hnd] at hamp
                  have := μ.val_id _ (D.evalNode_wf u (Nat.lt_trans htop hi)); simp only [powBij] at hamp; omega
                · by_cases hm1 : m = 1
                  · subst hm1; rw [D.evalNode_pow hi hnd] at hamp; simp only [powBij] at hamp; omega
                  · omega
              let r := ceilLog2 m
              have hr1 : 1 ≤ r := ceilLog2_pos hm2
              have hm_le : m ≤ 2 ^ r := le_pow2_ceilLog2 (by omega)
              have hru : D.strahlerRank μ u ≤ k + 1 - r := by omega
              have hwu : μ.val (D.evalNode u) ≤ B * (D.size + 1) ^ (k + 1 - r) :=
                ihs (k + 1 - r) (by omega) u (Nat.lt_trans htop hi) hru
              have h2r : 2 ^ r ≤ (D.size + 1) ^ (r - 1) * (i + 1) := by
                have hreq : r = (r - 1) + 1 := by omega
                have hbase : 2 ≤ D.size + 1 := by omega
                have hi2 : 2 ≤ i + 1 := by omega
                calc 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← hreq]
                  _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
                  _ ≤ (D.size + 1) ^ (r - 1) * (i + 1) :=
                      Nat.mul_le_mul (nat_pow_mono_base hbase) hi2
              have hpow_m : μ.val (D.evalNode i) ≤ m * μ.val (D.evalNode u) := by
                rw [D.evalNode_pow hi hnd]
                exact μ.val_pow m _ (D.evalNode_wf u (Nat.lt_trans htop hi)) (by omega)
              have hexp : (r - 1) + (k + 1 - r) = k := by omega
              calc μ.val (D.evalNode i)
                  ≤ m * μ.val (D.evalNode u) := hpow_m
                _ ≤ ((D.size + 1) ^ (r - 1) * (i + 1)) * (B * (D.size + 1) ^ (k + 1 - r)) :=
                    Nat.mul_le_mul (Nat.le_trans hm_le h2r) hwu
                _ = B * ((D.size + 1) ^ (r - 1) * (D.size + 1) ^ (k + 1 - r)) * (i + 1) := by ac_rfl
                _ = B * (D.size + 1) ^ ((r - 1) + (k + 1 - r)) * (i + 1) := by rw [← Nat.pow_add]
                _ = E * (i + 1) := by rw [hexp]
            · rw [if_neg hamp] at hri
              have hwu : μ.val (D.evalNode u) ≤ E * (i + 1) :=
                Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hri)
                  (Nat.mul_le_mul_left E (by omega))
              omega
      intro i hi hri
      have h1 := hinner i hi hri
      have hiN : i + 1 ≤ D.size + 1 := by omega
      calc μ.val (D.evalNode i)
          ≤ B * (D.size + 1) ^ k * (i + 1) := h1
        _ ≤ B * (D.size + 1) ^ k * (D.size + 1) := Nat.mul_le_mul_left _ hiN
        _ = B * ((D.size + 1) ^ k * (D.size + 1)) := Nat.mul_assoc _ _ _
        _ = B * (D.size + 1) ^ (k + 1) := by rw [← Nat.pow_succ]

/-- **Drift-Tolerant Subadditive Strahler Induction (`strahler_drift_poly_bound`)**:
    Matching Track 35G's exact `B * (|D| + 1)^(s + 1)` bound even when additive drift steps
    `+ B` are exempt from Strahler rank! -/
theorem strahler_drift_poly_bound (μ : TropMeasure) (D : TropSLPDAG) (B : Nat)
    (hB : 1 ≤ B) (hLeaf : D.LeafBound μ B) :
    ∀ s : Nat, ∀ i, i < D.size → D.strahlerRankDrift μ B i ≤ s →
      μ.val (D.evalNode i) ≤ B * (D.size + 1) ^ (s + 1) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    let E := B * (D.size + 1) ^ s
    have hB_le_E : B ≤ E := by
      have hp1 : 1 ≤ (D.size + 1) ^ s := Nat.pow_pos (by omega)
      calc B = B * 1 := (Nat.mul_one B).symm
        _ ≤ B * (D.size + 1) ^ s := Nat.mul_le_mul_left B hp1
    have hinner : ∀ i, i < D.size → D.strahlerRankDrift μ B i ≤ s →
        μ.val (D.evalNode i) ≤ E * (i + 1) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        intro hi hri
        have htop := D.topOrd i hi
        have hlf := hLeaf i hi
        cases hnd : D.node i with
        | leaf f =>
          rw [hnd] at hlf; rw [D.evalNode_leaf hi hnd]
          have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
          omega
        | inv u =>
          rw [hnd] at htop
          rw [D.evalNode_inv hi hnd, μ.val_inv _ (D.evalNode_wf u (Nat.lt_trans htop hi))]
          have hru : D.strahlerRankDrift μ B u ≤ s := by rw [← strahlerRankDrift_inv μ B D hi hnd]; exact hri
          exact Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hru) (Nat.mul_le_mul_left E (by omega))
        | lift m u =>
          rw [hnd] at htop
          rw [D.evalNode_lift hi hnd, μ.val_lift m _ (D.evalNode_wf u (Nat.lt_trans htop hi))]
          have hru : D.strahlerRankDrift μ B u ≤ s := by rw [← strahlerRankDrift_lift μ B D hi hnd]; exact hri
          exact Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hru) (Nat.mul_le_mul_left E (by omega))
        | comp l r =>
          rw [hnd] at htop
          have hst := strahlerRankDrift_comp μ B D hi hnd
          rw [hst] at hri
          have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
          by_cases hamp : μ.val (D.evalNode i) > max (μ.val (D.evalNode l)) (μ.val (D.evalNode r)) + B
          · rw [if_pos hamp] at hri
            have hs1 : 1 ≤ s := by unfold strahlerComb at hri; split at hri <;> omega
            have hle_both : D.strahlerRankDrift μ B l ≤ s ∧ D.strahlerRankDrift μ B r ≤ s := by
              unfold strahlerComb at hri; split at hri <;> omega
            have hone_le : D.strahlerRankDrift μ B l ≤ s - 1 ∨ D.strahlerRankDrift μ B r ≤ s - 1 := by
              unfold strahlerComb at hri
              by_cases hlr : D.strahlerRankDrift μ B l = D.strahlerRankDrift μ B r
              · rw [if_pos hlr] at hri; exact Or.inl (by omega)
              · rw [if_neg hlr] at hri; omega
            have hadd : μ.val (D.evalNode i) ≤ μ.val (D.evalNode l) + μ.val (D.evalNode r) := by
              rw [D.evalNode_comp hi hnd]
              exact μ.val_comp _ _ (D.evalNode_wf l (Nat.lt_trans htop.1 hi))
                                   (D.evalNode_wf r (Nat.lt_trans htop.2 hi))
            have hseq : (s - 1) + 1 = s := by omega
            rcases hone_le with hlk | hrk
            · have hwl : μ.val (D.evalNode l) ≤ E := by
                have := ihs (s - 1) (by omega) l (Nat.lt_trans htop.1 hi) hlk
                rwa [hseq] at this
              have hwr : μ.val (D.evalNode r) ≤ E * i :=
                Nat.le_trans (ihi r htop.2 (Nat.lt_trans htop.2 hi) hle_both.2)
                  (Nat.mul_le_mul_left E (by omega))
              omega
            · have hwr : μ.val (D.evalNode r) ≤ E := by
                have := ihs (s - 1) (by omega) r (Nat.lt_trans htop.2 hi) hrk
                rwa [hseq] at this
              have hwl : μ.val (D.evalNode l) ≤ E * i :=
                Nat.le_trans (ihi l htop.1 (Nat.lt_trans htop.1 hi) hle_both.1)
                  (Nat.mul_le_mul_left E (by omega))
              omega
          · rw [if_neg hamp] at hri
            have hwl : μ.val (D.evalNode l) ≤ E * i :=
              Nat.le_trans (ihi l htop.1 (Nat.lt_trans htop.1 hi) (by omega))
                (Nat.mul_le_mul_left E (by omega))
            have hwr : μ.val (D.evalNode r) ≤ E * i :=
              Nat.le_trans (ihi r htop.2 (Nat.lt_trans htop.2 hi) (by omega))
                (Nat.mul_le_mul_left E (by omega))
            omega
        | pow m u =>
          rw [hnd] at htop
          have hst := strahlerRankDrift_pow μ B D hi hnd
          rw [hst] at hri
          have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
          by_cases hamp : μ.val (D.evalNode i) > μ.val (D.evalNode u) + B
          · rw [if_pos hamp] at hri
            have hm2 : 2 ≤ m := by
              by_cases hm0 : m = 0
              · subst hm0; rw [D.evalNode_pow hi hnd] at hamp
                have := μ.val_id _ (D.evalNode_wf u (Nat.lt_trans htop hi)); simp only [powBij] at hamp; omega
              · by_cases hm1 : m = 1
                · subst hm1; rw [D.evalNode_pow hi hnd] at hamp; simp only [powBij] at hamp; omega
                · omega
            let r := ceilLog2 m
            have hr1 : 1 ≤ r := ceilLog2_pos hm2
            have hm_le : m ≤ 2 ^ r := le_pow2_ceilLog2 (by omega)
            have hru : D.strahlerRankDrift μ B u ≤ s - r := by omega
            have hwu : μ.val (D.evalNode u) ≤ B * (D.size + 1) ^ (s - r + 1) :=
              ihs (s - r) (by omega) u (Nat.lt_trans htop hi) hru
            have h2r : 2 ^ r ≤ (D.size + 1) ^ (r - 1) * (i + 1) := by
              have hreq : r = (r - 1) + 1 := by omega
              have hbase : 2 ≤ D.size + 1 := by omega
              have hi2 : 2 ≤ i + 1 := by omega
              calc 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← hreq]
                _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
                _ ≤ (D.size + 1) ^ (r - 1) * (i + 1) :=
                    Nat.mul_le_mul (nat_pow_mono_base hbase) hi2
            have hpow_m : μ.val (D.evalNode i) ≤ m * μ.val (D.evalNode u) := by
              rw [D.evalNode_pow hi hnd]
              exact μ.val_pow m _ (D.evalNode_wf u (Nat.lt_trans htop hi)) (by omega)
            have hexp : (r - 1) + (s - r + 1) = s := by omega
            calc μ.val (D.evalNode i)
                ≤ m * μ.val (D.evalNode u) := hpow_m
              _ ≤ ((D.size + 1) ^ (r - 1) * (i + 1)) * (B * (D.size + 1) ^ (s - r + 1)) :=
                  Nat.mul_le_mul (Nat.le_trans hm_le h2r) hwu
              _ = B * ((D.size + 1) ^ (r - 1) * (D.size + 1) ^ (s - r + 1)) * (i + 1) := by ac_rfl
              _ = B * (D.size + 1) ^ ((r - 1) + (s - r + 1)) * (i + 1) := by rw [← Nat.pow_add]
              _ = E * (i + 1) := by rw [hexp]
          · rw [if_neg hamp] at hri
            have hwu : μ.val (D.evalNode u) ≤ E * i :=
              Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hri)
                (Nat.mul_le_mul_left E (by omega))
            omega
    intro i hi hri
    have h1 := hinner i hi hri
    have hiN : i + 1 ≤ D.size + 1 := by omega
    calc μ.val (D.evalNode i)
        ≤ B * (D.size + 1) ^ s * (i + 1) := h1
      _ ≤ B * (D.size + 1) ^ s * (D.size + 1) := Nat.mul_le_mul_left _ hiN
      _ = B * ((D.size + 1) ^ s * (D.size + 1)) := Nat.mul_assoc _ _ _
      _ = B * (D.size + 1) ^ (s + 1) := by rw [← Nat.pow_succ]

/-- **HEADLINE THEOREM 2A (`theorem_tropical_strahler_poly_width`)**:
    **Tropical Shared-DAG Strahler Polynomial Width Theorem:**
    For ANY shared `TropSLPDAG` `D` with leaf bounds `B_P ≥ 1` (on `P_trop`) and `B_V ≥ 1`
    (on `V_trop`) — deriving local additivity strictly from `theorem_tropical_rcm_zero_unconditional`
    with ZERO UTLC assumptions:
    1. `StCAS_trop ≤ s` ⇒ sharp `P_trop(v) ≤ B_P · (|D| + 1)^s` AND `P_trop(v) ≤ B_P · (|D| + 1)^(s + 1)`
       (and `B_trop(v) ≤ B_P · (|D| + 1)^(s + 1)`),
    2. `StCAS_var ≤ s` ⇒ sharp `V_trop(v) ≤ B_V · (|D| + 1)^s` AND `V_trop(v) ≤ B_V · (|D| + 1)^(s + 1)`,
    3. Joint `StCAS_joint ≤ s` ⇒ BOTH `P_trop(v) ≤ B_P · (|D| + 1)^(s + 1)` AND
       `V_trop(v) ≤ B_V · (|D| + 1)^(s + 1)` simultaneously,
    4. Drift-tolerant `StCAS_trop_drift ≤ s` ⇒ `P_trop(v) ≤ B_P · (|D| + 1)^(s + 1)`! -/
theorem theorem_tropical_strahler_poly_width (D : TropSLPDAG) (B_P B_V s : Nat)
    (hBP : 1 ≤ B_P) (hBV : 1 ≤ B_V)
    (hLeafP : D.LeafBound measP B_P) (hLeafV : D.LeafBound measV B_V) :
    ((∀ i, i < D.size → D.stcasTrop i ≤ s) →
      ∀ i, i < D.size →
        (D.evalNode i).P_trop ≤ B_P * (D.size + 1) ^ s ∧
        (D.evalNode i).P_trop ≤ B_P * (D.size + 1) ^ (s + 1) ∧
        (D.evalNode i).B_trop ≤ B_P * (D.size + 1) ^ (s + 1)) ∧
    ((∀ i, i < D.size → D.stcasVar i ≤ s) →
      ∀ i, i < D.size →
        (D.evalNode i).V_trop ≤ B_V * (D.size + 1) ^ s ∧
        (D.evalNode i).V_trop ≤ B_V * (D.size + 1) ^ (s + 1)) ∧
    ((∀ i, i < D.size → D.stcasJoint i ≤ s) →
      ∀ i, i < D.size →
        (D.evalNode i).P_trop ≤ B_P * (D.size + 1) ^ (s + 1) ∧
        (D.evalNode i).V_trop ≤ B_V * (D.size + 1) ^ (s + 1)) ∧
    ((∀ i, i < D.size → D.stcasTropDrift B_P i ≤ s) →
      ∀ i, i < D.size → (D.evalNode i).P_trop ≤ B_P * (D.size + 1) ^ (s + 1)) := by
  have hpow_step : (D.size + 1) ^ s ≤ (D.size + 1) ^ (s + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hSt i hi
    have h1 := strahler_measure_sharp_bound measP D B_P hBP hLeafP s i hi (hSt i hi)
    have h2 : (D.evalNode i).P_trop ≤ B_P * (D.size + 1) ^ (s + 1) :=
      Nat.le_trans h1 (Nat.mul_le_mul_left B_P hpow_step)
    have h3 : (D.evalNode i).B_trop ≤ (D.evalNode i).P_trop := by unfold TropBij.P_trop; omega
    exact ⟨h1, h2, Nat.le_trans h3 h2⟩
  · intro hSt i hi
    have h1 := strahler_measure_sharp_bound measV D B_V hBV hLeafV s i hi (hSt i hi)
    exact ⟨h1, Nat.le_trans h1 (Nat.mul_le_mul_left B_V hpow_step)⟩
  · intro hSt i hi
    have hh := strahlerRank_hierarchy D B_P i hi
    have hP1 := strahler_measure_sharp_bound measP D B_P hBP hLeafP s i hi (Nat.le_trans hh.2.1 (hSt i hi))
    have hV1 := strahler_measure_sharp_bound measV D B_V hBV hLeafV s i hi (Nat.le_trans hh.2.2.1 (hSt i hi))
    exact ⟨Nat.le_trans hP1 (Nat.mul_le_mul_left B_P hpow_step),
           Nat.le_trans hV1 (Nat.mul_le_mul_left B_V hpow_step)⟩
  · intro hSt i hi
    exact strahler_drift_poly_bound measP D B_P hBP hLeafP s i hi (hSt i hi)

/-! ### 4.2 Deterministic RAM Trace Bridge (`DetPolyRAM` & `DetQuasiPolyRAM`) -/

/-- Deterministic RAM evaluation trace over a `TropSLPDAG` with DAG blowup `C_D`, RAM constant
    `C_R`, and height exponent `d_H`. -/
structure TropRAMTrace (C_D C_R d_H : Nat) where
  n        : Nat
  u        : Nat
  baseW    : Nat
  hBaseW   : 1 ≤ baseW
  dag      : TropSLPDAG
  hLeaf    : dag.LeafBound measP baseW
  hSize    : dag.size ≤ C_D * (n + u + 1)
  wMax     : Nat
  hWMaxAch : dag.size = 0 ∧ wMax = 0 ∨ ∃ i, i < dag.size ∧ wMax = (dag.evalNode i).P_trop
  totalRAM : Nat
  hRAM     : totalRAM ≤ C_R * (n + u + 1) ^ (d_H + 1) * (wMax + 1)

private theorem ram_poly_closure_helper
    {C_D C_R d_H n u baseW dagSize wMax totalRAM s : Nat}
    (hBaseW : 1 ≤ baseW)
    (hSize : dagSize ≤ C_D * (n + u + 1))
    (hwBound : wMax ≤ baseW * (dagSize + 1) ^ (s + 1))
    (hRAM : totalRAM ≤ C_R * (n + u + 1) ^ (d_H + 1) * (wMax + 1)) :
    wMax ≤ baseW * (C_D + 1) ^ (s + 1) * (n + u + 1) ^ (s + 1) ∧
    totalRAM ≤ (2 * C_R * baseW * (C_D + 1) ^ (s + 1)) * (n + u + 1) ^ (s + d_H + 2) := by
  let M := n + u + 1
  let A := baseW * (C_D + 1) ^ (s + 1)
  have hsz : dagSize + 1 ≤ (C_D + 1) * M := by
    have h1 : (C_D + 1) * (n + u + 1) = C_D * (n + u + 1) + (n + u + 1) := Nat.succ_mul C_D (n + u + 1)
    dsimp only [M]; omega
  have hw : wMax ≤ A * M ^ (s + 1) := by
    calc wMax ≤ baseW * (dagSize + 1) ^ (s + 1) := hwBound
      _ ≤ baseW * ((C_D + 1) * M) ^ (s + 1) := Nat.mul_le_mul_left _ (nat_pow_mono_base hsz)
      _ = baseW * ((C_D + 1) ^ (s + 1) * M ^ (s + 1)) := by rw [Nat.mul_pow]
      _ = A * M ^ (s + 1) := (Nat.mul_assoc _ _ _).symm
  refine ⟨hw, ?_⟩
  have hA1 : 1 ≤ A := Nat.mul_pos hBaseW (Nat.pow_pos (by omega))
  have hM1 : 1 ≤ M := by omega
  have hAM1 : 1 ≤ A * M ^ (s + 1) := Nat.mul_pos hA1 (Nat.pow_pos hM1)
  have hw1 : wMax + 1 ≤ 2 * (A * M ^ (s + 1)) := by omega
  have hexp : s + d_H + 2 = (s + 1) + (d_H + 1) := by omega
  have hcoef : 2 * C_R * baseW * (C_D + 1) ^ (s + 1) = 2 * C_R * A := by
    dsimp only [A]; rw [Nat.mul_assoc]
  rw [hcoef]
  change totalRAM ≤ (2 * C_R * A) * M ^ (s + d_H + 2)
  calc totalRAM
      ≤ C_R * M ^ (d_H + 1) * (wMax + 1) := hRAM
    _ ≤ C_R * M ^ (d_H + 1) * (2 * (A * M ^ (s + 1))) := Nat.mul_le_mul_left _ hw1
    _ = (2 * C_R * A) * (M ^ (s + 1) * M ^ (d_H + 1)) := by ac_rfl
    _ = (2 * C_R * A) * M ^ ((s + 1) + (d_H + 1)) := by rw [← Nat.pow_add]
    _ = (2 * C_R * A) * M ^ (s + d_H + 2) := by rw [hexp]

private theorem ram_quasipoly_closure_helper
    {C_D C_R d_H n u baseW totalRAM c_s s : Nat}
    (hPoly : totalRAM ≤ (2 * C_R * baseW * (C_D + 1) ^ (s + 1)) * (n + u + 1) ^ (s + d_H + 2))
    (hlog : s ≤ c_s * log2Nat (n + u + 2)) :
    let L := log2Nat (n + u + 2)
    let K_q := log2Nat (2 * C_R * baseW + 1) + 1
               + (c_s + 1) * (log2Nat (C_D + 1) + 1)
               + (c_s + d_H + 3) * 2
    totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2) := by
  intro L K_q
  let M := n + u + 1
  have hM_le : M ≤ 2 ^ (L + 1) := by
    have hlt : n + u + 2 < 2 ^ (L + 1) := lt_pow2_log2Nat_succ (n + u + 2)
    dsimp only [M]; omega
  have hC1 : 2 * C_R * baseW ≤ 2 ^ (log2Nat (2 * C_R * baseW + 1) + 1) :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow2_log2Nat_succ (2 * C_R * baseW + 1)))
  have hCD : C_D + 1 ≤ 2 ^ (log2Nat (C_D + 1) + 1) :=
    Nat.le_of_lt (lt_pow2_log2Nat_succ (C_D + 1))
  have hsL : s ≤ c_s * L := hlog
  have hs1 : s + 1 ≤ (c_s + 1) * (L + 1) := by
    have h1 : c_s * L ≤ c_s * (L + 1) := Nat.mul_le_mul_left c_s (by omega)
    have h2 : (c_s + 1) * (L + 1) = c_s * (L + 1) + (L + 1) := Nat.succ_mul c_s (L + 1)
    omega
  have hCDpow : (C_D + 1) ^ (s + 1) ≤ 2 ^ ((log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))) := by
    calc (C_D + 1) ^ (s + 1)
        ≤ (2 ^ (log2Nat (C_D + 1) + 1)) ^ (s + 1) := nat_pow_mono_base hCD
      _ = 2 ^ ((log2Nat (C_D + 1) + 1) * (s + 1)) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ ((log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))) :=
          pow2_mono_nat (Nat.mul_le_mul_left _ hs1)
  have hexpM : s + d_H + 2 ≤ (c_s + d_H + 3) * (L + 1) := by
    have h1 : c_s * L ≤ c_s * (L + 1) := Nat.mul_le_mul_left c_s (by omega)
    have h2 : (c_s + d_H + 3) * (L + 1) = c_s * (L + 1) + (d_H + 3) * (L + 1) := by
      have : c_s + d_H + 3 = c_s + (d_H + 3) := by omega
      rw [this, Nat.add_mul]
    have h3 : d_H + 2 ≤ (d_H + 3) * (L + 1) := by
      have : (d_H + 3) * 1 ≤ (d_H + 3) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  have hMpow : M ^ (s + d_H + 2) ≤ 2 ^ ((L + 1) * ((c_s + d_H + 3) * (L + 1))) := by
    calc M ^ (s + d_H + 2)
        ≤ (2 ^ (L + 1)) ^ (s + d_H + 2) := nat_pow_mono_base hM_le
      _ = 2 ^ ((L + 1) * (s + d_H + 2)) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ ((L + 1) * ((c_s + d_H + 3) * (L + 1))) :=
          pow2_mono_nat (Nat.mul_le_mul_left _ hexpM)
  have hprod :
      (2 * C_R * baseW * (C_D + 1) ^ (s + 1)) * M ^ (s + d_H + 2) ≤
      2 ^ (log2Nat (2 * C_R * baseW + 1) + 1
           + (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))
           + (L + 1) * ((c_s + d_H + 3) * (L + 1))) := by
    have hp1 := Nat.mul_le_mul hC1 hCDpow
    rw [← Nat.pow_add] at hp1
    have hp2 := Nat.mul_le_mul hp1 hMpow
    rw [← Nat.pow_add] at hp2
    exact hp2
  have hexp_le :
      log2Nat (2 * C_R * baseW + 1) + 1
        + (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1))
        + (L + 1) * ((c_s + d_H + 3) * (L + 1))
      ≤ K_q * (L + 1) ^ 2 := by
    have hLsq : 1 ≤ (L + 1) ^ 2 := Nat.pow_pos (by omega)
    have hL_le_Lsq : L + 1 ≤ (L + 1) ^ 2 := by
      have : (L + 1) * 1 ≤ (L + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      simpa [Nat.pow_two] using this
    let a1 := log2Nat (2 * C_R * baseW + 1) + 1
    let a2 := (c_s + 1) * (log2Nat (C_D + 1) + 1)
    let a3 := (c_s + d_H + 3) * 2
    have ht1 : a1 ≤ a1 * (L + 1) ^ 2 := by
      calc a1 = a1 * 1 := (Nat.mul_one a1).symm
        _ ≤ a1 * (L + 1) ^ 2 := Nat.mul_le_mul_left a1 hLsq
    have ht2 : (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1)) ≤ a2 * (L + 1) ^ 2 := by
      have heq : (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1)) = a2 * (L + 1) := by
        dsimp only [a2]; ac_rfl
      rw [heq]; exact Nat.mul_le_mul_left a2 hL_le_Lsq
    have ht3 : (L + 1) * ((c_s + d_H + 3) * (L + 1)) ≤ a3 * (L + 1) ^ 2 := by
      have heq : (L + 1) * ((c_s + d_H + 3) * (L + 1)) = (c_s + d_H + 3) * (L + 1) ^ 2 := by
        rw [Nat.pow_two]; ac_rfl
      rw [heq]
      exact Nat.mul_le_mul_right _ (by dsimp only [a3]; omega)
    have hsum : K_q * (L + 1) ^ 2 = a1 * (L + 1) ^ 2 + a2 * (L + 1) ^ 2 + a3 * (L + 1) ^ 2 := by
      dsimp only [K_q, a1, a2, a3]; rw [Nat.add_mul, Nat.add_mul]
    rw [hsum]; omega
  exact Nat.le_trans hPoly (Nat.le_trans hprod (pow2_mono_nat hexp_le))

/-- Constant `StCAS_trop_drift ≤ s` (hence also `StCAS_trop ≤ s`) ⇒ explicit `DetPolyRAM` of
    degree `s + d_H + 2` (quartic `O((n + u)^4)` at `s ≤ 1, d_H = 1`!). -/
theorem theorem_tropical_strahler_const_detpolyram
    {C_D C_R d_H : Nat} (T : TropRAMTrace C_D C_R d_H) (s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.stcasTropDrift T.baseW i ≤ s) :
    T.wMax ≤ T.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) ∧
    T.totalRAM ≤ (2 * C_R * T.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + d_H + 2) := by
  have hwBound : T.wMax ≤ T.baseW * (T.dag.size + 1) ^ (s + 1) := by
    rcases T.hWMaxAch with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
    · rw [hw0]; exact Nat.zero_le _
    · rw [hweq]; exact strahler_drift_poly_bound measP T.dag T.baseW T.hBaseW T.hLeaf s i hi (hSt i hi)
  exact ram_poly_closure_helper T.hBaseW T.hSize hwBound T.hRAM

/-- **HEADLINE THEOREM 2B (`theorem_tropical_strahler_log_quasipoly`)**:
    `StCAS_trop = O(log |D|)` ⇒ **Quasi-Polynomial Tropical Corner Count & `DetQuasiPolyRAM`**!
    1. Pure DAG statement: for ANY `TropSLPDAG` `D` with `StCAS_trop ≤ s ≤ c_s · log₂(|D| + 2)`,
       every node `i < |D|` has quasi-polynomial corner count & piece count
       `B_trop(i) < P_trop(i) ≤ 2 ^ (K_w · (log₂(|D| + 2) + 1)^2)`!
    2. RAM trace statement: for ANY `TropRAMTrace` `T` with `StCAS_trop_drift ≤ s ≤ c_s · log₂(n+u+2)`
       (in particular `StCAS_trop ≤ c_s · log₂(n+u+2)`), deterministic evaluation runs in explicit
       **`DetQuasiPolyRAM`**: `T.totalRAM ≤ 2 ^ (K_q · (log₂(n + u + 2) + 1)^2)`! -/
theorem theorem_tropical_strahler_log_quasipoly :
    (∀ (D : TropSLPDAG) (B c_s s : Nat), 1 ≤ B → D.LeafBound measP B →
      (∀ i, i < D.size → D.stcasTropDrift B i ≤ s) →
      s ≤ c_s * log2Nat (D.size + 2) →
      let L := log2Nat (D.size + 2)
      let K_w := log2Nat (B + 1) + 1 + (c_s + 1)
      ∀ i, i < D.size →
        (D.evalNode i).B_trop < (D.evalNode i).P_trop ∧
        (D.evalNode i).P_trop ≤ 2 ^ (K_w * (L + 1) ^ 2)) ∧
    (∀ (C_D C_R d_H : Nat) (T : TropRAMTrace C_D C_R d_H) (c_s s : Nat),
      (∀ i, i < T.dag.size → T.dag.stcasTropDrift T.baseW i ≤ s) →
      s ≤ c_s * log2Nat (T.n + T.u + 2) →
      let L := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + d_H + 3) * 2
      T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2)) := by
  constructor
  · intro D B c_s s hB hLeaf hSt hlog L K_w i hi
    have hltBP : (D.evalNode i).B_trop < (D.evalNode i).P_trop := by unfold TropBij.P_trop; omega
    refine ⟨hltBP, ?_⟩
    have hpoly := strahler_drift_poly_bound measP D B hB hLeaf s i hi (hSt i hi)
    have hB_pow : B ≤ 2 ^ (log2Nat (B + 1) + 1) :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow2_log2Nat_succ (B + 1)))
    have hD_le : D.size + 1 ≤ 2 ^ (L + 1) := by
      have hlt : D.size + 2 < 2 ^ (L + 1) := lt_pow2_log2Nat_succ (D.size + 2)
      omega
    have hsL : s ≤ c_s * L := hlog
    have hs1 : s + 1 ≤ (c_s + 1) * (L + 1) := by
      have h1 : c_s * L ≤ c_s * (L + 1) := Nat.mul_le_mul_left c_s (by omega)
      have h2 : (c_s + 1) * (L + 1) = c_s * (L + 1) + (L + 1) := Nat.succ_mul c_s (L + 1)
      omega
    have hDpow : (D.size + 1) ^ (s + 1) ≤ 2 ^ ((L + 1) * ((c_s + 1) * (L + 1))) := by
      calc (D.size + 1) ^ (s + 1)
          ≤ (2 ^ (L + 1)) ^ (s + 1) := nat_pow_mono_base hD_le
        _ = 2 ^ ((L + 1) * (s + 1)) := (Nat.pow_mul _ _ _).symm
        _ ≤ 2 ^ ((L + 1) * ((c_s + 1) * (L + 1))) := pow2_mono_nat (Nat.mul_le_mul_left _ hs1)
    have hmul := Nat.mul_le_mul hB_pow hDpow
    rw [← Nat.pow_add] at hmul
    have hLsq : 1 ≤ (L + 1) ^ 2 := Nat.pow_pos (by omega)
    have hexp : log2Nat (B + 1) + 1 + (L + 1) * ((c_s + 1) * (L + 1)) ≤ K_w * (L + 1) ^ 2 := by
      let a1 := log2Nat (B + 1) + 1
      have ht1 : a1 ≤ a1 * (L + 1) ^ 2 := by
        calc a1 = a1 * 1 := (Nat.mul_one a1).symm
          _ ≤ a1 * (L + 1) ^ 2 := Nat.mul_le_mul_left a1 hLsq
      have ht2 : (L + 1) * ((c_s + 1) * (L + 1)) = (c_s + 1) * (L + 1) ^ 2 := by
        rw [Nat.pow_two]; ac_rfl
      have hsum : K_w * (L + 1) ^ 2 = a1 * (L + 1) ^ 2 + (c_s + 1) * (L + 1) ^ 2 := by
        dsimp only [K_w, a1]; rw [Nat.add_mul]
      rw [hsum, ht2]; omega
    exact Nat.le_trans hpoly (Nat.le_trans hmul (pow2_mono_nat hexp))
  · intro C_D C_R d_H T c_s s hSt hlog
    exact ram_quasipoly_closure_helper (theorem_tropical_strahler_const_detpolyram T s hSt).2 hlog

/-! ### 4.3 Concrete Colliding-Corner Separation (`P_trop` vs `V_trop`) on a Real `TropSLPDAG` -/

/-- Single-corner positive hinge bijection `h_k(u) = u` (`u ≤ 0`), `2^k u` (`u ≥ 0`). -/
def hingeBij (k : Nat) : TropBij :=
  if k = 0 then idBij else ⟨0, 0, [(0, (k : Int))]⟩

theorem hingeBij_wf (k : Nat) : (hingeBij k).WF := by
  unfold hingeBij; split
  · exact idBij_wf
  · refine ⟨trivial, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]; omega

theorem compBij_hingeBij (k1 k2 : Nat) (h1 : 1 ≤ k1) (h2 : 1 ≤ k2) :
    compBij (hingeBij k1) (hingeBij k2) = hingeBij (k1 + k2) := by
  have hk1 : k1 ≠ 0 := by omega
  have hk2 : k2 ≠ 0 := by omega
  have hk12 : k1 + k2 ≠ 0 := by omega
  have hval0 : evalBij (hingeBij k2) 0 = 0 := by
    simp [hingeBij, hk2, evalBij, evalBijAux, Q.le_refl, Q.mul_zero, Q.add_zero]
  have hinv0 : evalBij (invBij (hingeBij k2)) 0 = 0 := by
    calc evalBij (invBij (hingeBij k2)) 0
        = evalBij (invBij (hingeBij k2)) (evalBij (hingeBij k2) 0) := by rw [hval0]
      _ = 0 := evalBij_inv_left (hingeBij_wf k2) 0
  have hP : compCandPts (hingeBij k1) (hingeBij k2) = [0] := by
    have hc1 : (hingeBij k1).corners = [0] := by simp [hingeBij, hk1, TropBij.corners]
    have hc2 : (hingeBij k2).corners = [0] := by simp [hingeBij, hk2, TropBij.corners]
    unfold compCandPts; rw [hc1, hc2]; simp only [List.map_cons, List.map_nil, hinv0]
    rw [mergeSortedUnique, if_neg (Q.lt_irrefl 0), if_pos rfl, mergeSortedUnique]
  unfold compBij; dsimp only; rw [hP]
  simp only [List.map_cons, List.map_nil, hval0]
  have hj : (hingeBij k1).jumpAt 0 + (hingeBij k2).jumpAt 0 = ((k1 + k2 : Nat) : Int) := by
    simp only [hingeBij, hk1, hk2, ite_false, TropBij.jumpAt, jumpAtList, ite_true]
    omega
  rw [hj]
  have hne : ((k1 + k2 : Nat) : Int) ≠ 0 := by omega
  simp only [hingeBij, hk1, hk2, hk12, ite_false, List.filter_cons, List.filter_nil,
             decide_eq_true hne, ite_true, Q.pow2_zero, Q.mul_zero, Q.add_zero]
  rfl

/-- Real `TropSLPDAG` squaring `hingeBij 1` `d` times: `P_trop = 2` (`StCAS_trop = 0`),
    yet `V_trop = 2^d` (`StCAS_var = d`) — proving `StCAS_trop` and `StCAS_var` separate! -/
def hingeSquaringDAG (d : Nat) : TropSLPDAG where
  size := d + 1
  node := fun i => match i with | 0 => .leaf (hingeBij 1) | k + 1 => .comp k k
  topOrd := by
    intro i _; cases i with
    | zero => exact hingeBij_wf 1
    | succ k => exact ⟨by omega, by omega⟩

theorem theorem_hinge_colliding_corner_separation (d : Nat) :
    let D := hingeSquaringDAG d
    D.evalNode d = hingeBij (2 ^ d) ∧
    (D.evalNode d).P_trop = 2 ∧
    (D.evalNode d).V_trop = 2 ^ d ∧
    D.stcasTrop d = 0 ∧
    D.stcasVar d = d := by
  intro D
  have heval : ∀ i, i ≤ d → D.evalNode i = hingeBij (2 ^ i) := by
    intro i
    induction i with
    | zero => intro _; exact D.evalNode_leaf (by simp [D, hingeSquaringDAG]) rfl
    | succ k ih =>
      intro hle
      have hi : k + 1 < D.size := by simp [D, hingeSquaringDAG]; omega
      rw [D.evalNode_comp hi rfl, ih (by omega),
          compBij_hingeBij (2 ^ k) (2 ^ k) (pow2_pos_nat k) (pow2_pos_nat k)]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow]
  have hinv_k : ∀ k : Nat, 1 ≤ k → (hingeBij k).P_trop = 2 ∧ (hingeBij k).V_trop = k := by
    intro k hk
    have hne : k ≠ 0 := by omega
    have hd := (hingeBij k).logTropRat_duality (hingeBij_wf k)
    refine ⟨?_, ?_⟩
    · unfold TropBij.P_trop; rw [hd.2.2.2.2.1]; simp [hingeBij, hne]
    · rw [hd.2.2.2.2.2]; simp [hingeBij, hne]
  have hstP : ∀ i, i ≤ d → D.stcasTrop i = 0 := by
    intro i
    induction i with
    | zero => intro _; exact strahlerRank_leaf measP D (by simp [D, hingeSquaringDAG]) rfl
    | succ k ih =>
      intro hle
      have hi : k + 1 < D.size := by simp [D, hingeSquaringDAG]; omega
      dsimp only [TropSLPDAG.stcasTrop]
      rw [strahlerRank_comp measP D hi rfl]
      have hp1 := (hinv_k (2 ^ (k + 1)) (pow2_pos_nat (k + 1))).1
      have hp0 := (hinv_k (2 ^ k) (pow2_pos_nat k)).1
      change (if (D.evalNode (k + 1)).P_trop > max (D.evalNode k).P_trop (D.evalNode k).P_trop
              then strahlerComb (D.stcasTrop k) (D.stcasTrop k)
              else max (D.stcasTrop k) (D.stcasTrop k)) = 0
      rw [heval (k + 1) hle, heval k (by omega), hp1, hp0]
      simp [ih (by omega)]
  have hstV : ∀ i, i ≤ d → D.stcasVar i = i := by
    intro i
    induction i with
    | zero => intro _; exact strahlerRank_leaf measV D (by simp [D, hingeSquaringDAG]) rfl
    | succ k ih =>
      intro hle
      have hi : k + 1 < D.size := by simp [D, hingeSquaringDAG]; omega
      dsimp only [TropSLPDAG.stcasVar]
      rw [strahlerRank_comp measV D hi rfl]
      have hv1 := (hinv_k (2 ^ (k + 1)) (pow2_pos_nat (k + 1))).2
      have hv0 := (hinv_k (2 ^ k) (pow2_pos_nat k)).2
      change (if (D.evalNode (k + 1)).V_trop > max (D.evalNode k).V_trop (D.evalNode k).V_trop
              then strahlerComb (D.stcasVar k) (D.stcasVar k)
              else max (D.stcasVar k) (D.stcasVar k)) = k + 1
      rw [heval (k + 1) hle, heval k (by omega), hv1, hv0]
      have hgt : 2 ^ (k + 1) > max (2 ^ k) (2 ^ k) := by
        have hpos := pow2_pos_nat k; rw [Nat.pow_succ]; omega
      rw [if_pos hgt, ih (by omega)]; simp [strahlerComb]
  have hd_eq := heval d (Nat.le_refl d)
  have hinv_d := hinv_k (2 ^ d) (pow2_pos_nat d)
  exact ⟨hd_eq, hd_eq ▸ hinv_d.1, hd_eq ▸ hinv_d.2, hstP d (Nat.le_refl d), hstV d (Nat.le_refl d)⟩


-- =============================================================================
-- PART 5: HEADLINE 3 — Ladder-Quotiented Tropical Strahler Algebra (`LadTropAtom`,
--         Exact `(x_0 x_2)^{2^m}` Raw-vs-Ladder Collapse, & `DetPolyRAM`/`DetQuasiPolyRAM`)
-- =============================================================================

/-- Affine-invariant Tropical Ladder Atoms generating the ladder-quotiented tropical complexity
    `|V_lad(f)|`:
    - `point x j`: single tropical corner at `x` with multiplicity `j`,
    - `arith a d len j`: arithmetic progression `a + t · d` (`0 ≤ t < len`),
    - `geom b s r len j`: dyadic geometric progression `b + s · 2^(t · r)` (`0 ≤ t < len`). -/
inductive LadTropAtom where
  | point (x : Q) (j : Int)
  | arith (a d : Q) (len : Nat) (j : Int)
  | geom  (b s : Q) (r : Int) (len : Nat) (j : Int)
  deriving DecidableEq

def LadTropAtom.len : LadTropAtom → Nat
  | .point _ _     => 1
  | .arith _ _ L _ => L
  | .geom _ _ _ L _ => L

def LadTropAtom.jump : LadTropAtom → Int
  | .point _ j     => j
  | .arith _ _ _ j => j
  | .geom _ _ _ _ j => j

def LadTropAtom.evalPoint : LadTropAtom → Nat → Q
  | .point x _, _     => x
  | .arith a d _ _, t => a + Q.ofInt (t : Int) * d
  | .geom b s r _ _, t => b + s * Q.pow2 ((t : Int) * r)

/-- Exact list of corner coordinates generated by a `LadTropAtom`. -/
def LadTropAtom.points (a : LadTropAtom) : List Q :=
  (List.range a.len).map a.evalPoint

/-- Exact finitely-supported jump divisor `Q → Int` of a single `LadTropAtom`. -/
def LadTropAtom.evalDiv (a : LadTropAtom) (u : Q) : Int :=
  (a.points.map (fun p => if p = u then a.jump else 0)).sum

/-- A Ladder-Tropical Representation is a finite list of `LadTropAtom`s. -/
abbrev LadTropRep := List LadTropAtom

/-- Exact jump divisor evaluated by a `LadTropRep`. -/
def LadTropRep.evalDiv (R : LadTropRep) (u : Q) : Int :=
  (R.map (fun a => a.evalDiv u)).sum

/-- Semantic soundness: `R` represents the exact tropical corner cocycle of `f : TropBij`. -/
def LadTropRep.Represents (R : LadTropRep) (f : TropBij) : Prop :=
  ∀ u : Q, R.evalDiv u = f.jumpAt u

/-- Existence of a semantically sound `LadTropRep` of `f` with at most `k` ladder atoms
    (`|V_lad(f)| ≤ k`). -/
def HasLadTropRankLe (f : TropBij) (k : Nat) : Prop :=
  ∃ R : LadTropRep, R.Represents f ∧ R.length ≤ k

private theorem int_list_sum_append (l1 l2 : List Int) :
    (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a rest ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem nat_list_sum_append (l1 l2 : List Nat) :
    (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a rest ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem LadTropRep.evalDiv_append (R1 R2 : LadTropRep) (u : Q) :
    (R1 ++ R2).evalDiv u = R1.evalDiv u + R2.evalDiv u := by
  unfold LadTropRep.evalDiv
  rw [List.map_append, int_list_sum_append]

/-- Every dyadic affine map `α(y) = 2^e · y + c` maps a SINGLE `LadTropAtom` to a SINGLE
    `LadTropAtom` (zero atom explosion under affine pullback!). -/
def affinePullbackAtom (e : Int) (c : Q) : LadTropAtom → LadTropAtom
  | .point x j     => .point (Q.pow2 e * x + c) j
  | .arith a d L j => .arith (Q.pow2 e * a + c) (Q.pow2 e * d) L j
  | .geom b s r L j => .geom (Q.pow2 e * b + c) (Q.pow2 e * s) r L j

theorem affinePullbackAtom_evalPoint (e : Int) (c : Q) (a : LadTropAtom) (t : Nat) :
    (affinePullbackAtom e c a).evalPoint t = Q.pow2 e * a.evalPoint t + c := by
  cases a with
  | point x j => rfl
  | arith a0 d L j =>
    simp only [affinePullbackAtom, LadTropAtom.evalPoint]
    rw [Q.left_distrib, ← Q.mul_assoc (Q.ofInt (t : Int)), Q.mul_comm (Q.ofInt (t : Int)) (Q.pow2 e),
        Q.mul_assoc (Q.pow2 e), Q.add_assoc (Q.pow2 e * a0), Q.add_comm c, ← Q.add_assoc]
  | geom b s r L j =>
    simp only [affinePullbackAtom, LadTropAtom.evalPoint]
    rw [Q.left_distrib, ← Q.mul_assoc, Q.add_assoc (Q.pow2 e * b), Q.add_comm c, ← Q.add_assoc]

theorem affinePullbackAtom_points (e : Int) (c : Q) (a : LadTropAtom) :
    (affinePullbackAtom e c a).points = a.points.map (fun y => Q.pow2 e * y + c) := by
  unfold LadTropAtom.points
  have hlen : (affinePullbackAtom e c a).len = a.len := by cases a <;> rfl
  rw [hlen, List.map_map]
  apply List.map_congr_left
  intro t _; exact affinePullbackAtom_evalPoint e c a t

theorem affinePullbackAtom_evalDiv_of_inv {g : TropBij} (hg : g.WF) (e : Int) (c : Q)
    (a : LadTropAtom) (hmatch : ∀ y ∈ a.points, evalBij (invBij g) y = Q.pow2 e * y + c) (u : Q) :
    (affinePullbackAtom e c a).evalDiv u = a.evalDiv (evalBij g u) := by
  unfold LadTropAtom.evalDiv
  have hj : (affinePullbackAtom e c a).jump = a.jump := by cases a <;> rfl
  rw [affinePullbackAtom_points, hj, List.map_map]
  congr 1
  apply List.map_congr_left
  intro y hy
  change (if Q.pow2 e * y + c = u then a.jump else 0) = (if y = evalBij g u then a.jump else 0)
  rw [← hmatch y hy]
  have hiff : evalBij (invBij g) y = u ↔ y = evalBij g u := by
    constructor
    · intro h; rw [← h, evalBij_inv_right hg y]
    · intro h; rw [h, evalBij_inv_left hg u]
  by_cases h : y = evalBij g u
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

/-- Exact translation-lift of a `LadTropRep`: preserves length identically (`0` overlap!). -/
def liftLadRep (k : Nat) (R : LadTropRep) : LadTropRep :=
  R.map (affinePullbackAtom 0 (Q.ofInt (k : Int)))

theorem liftLadRep_represents {f : TropBij} {R : LadTropRep} (k : Nat)
    (hR : R.Represents f) : (liftLadRep k R).Represents (liftBij k f) := by
  intro u
  rw [jumpAt_liftBij k f u, ← hR (u - Q.ofInt (k : Int))]
  unfold liftLadRep LadTropRep.evalDiv
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  change (affinePullbackAtom 0 (Q.ofInt (k : Int)) a).evalDiv u = a.evalDiv (u - Q.ofInt (k : Int))
  unfold LadTropAtom.evalDiv
  have hj : (affinePullbackAtom 0 (Q.ofInt (k : Int)) a).jump = a.jump := by cases a <;> rfl
  rw [affinePullbackAtom_points, hj, List.map_map]
  congr 1
  apply List.map_congr_left
  intro y _
  change (if Q.pow2 0 * y + Q.ofInt (k : Int) = u then a.jump else 0) =
         (if y = u - Q.ofInt (k : Int) then a.jump else 0)
  rw [Q.pow2_zero, Q.one_mul]
  have hiff : y + Q.ofInt (k : Int) = u ↔ y = u - Q.ofInt (k : Int) := by
    constructor
    · intro h; rw [← h, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    · intro h; rw [h, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
  by_cases h : y = u - Q.ofInt (k : Int)
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

/-- Raw point-atom `LadTropRep` of any `TropBij` (`|V_lad(f)| ≤ B_trop(f)` unconditionally!). -/
def TropBij.rawLadRep (f : TropBij) : LadTropRep :=
  f.breaks.map (fun p => .point p.1 p.2)

theorem TropBij.rawLadRep_represents {f : TropBij} (hwf : f.WF) :
    f.rawLadRep.Represents f ∧ f.rawLadRep.length = f.B_trop := by
  have hd := f.logTropRat_duality hwf
  refine ⟨?_, by unfold TropBij.rawLadRep; rw [List.length_map, hd.2.2.2.2.1]⟩
  intro u
  unfold TropBij.rawLadRep LadTropRep.evalDiv TropBij.jumpAt
  rw [List.map_map]
  have haux : ∀ (bs : List (Q × Int)), QListStrictAsc (bs.map Prod.fst) →
      (bs.map (fun p => (LadTropAtom.point p.1 p.2).evalDiv u)).sum = jumpAtList bs u := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hasc
      rcases p with ⟨b, j⟩
      have hih := ih (qListStrictAsc_tail hasc)
      simp only [List.map_cons, List.sum_cons, jumpAtList]
      have hpt : (LadTropAtom.point b j).evalDiv u = if b = u then j else 0 := by
        simp [LadTropAtom.evalDiv, LadTropAtom.points, LadTropAtom.len, LadTropAtom.evalPoint,
              LadTropAtom.jump, List.range_succ]
      rw [hpt]
      by_cases hub : u = b
      · subst hub
        have hnm : u ∉ rest.map Prod.fst := fun hm => Q.lt_irrefl u (qListStrictAsc_all_lt hasc u hm)
        rw [if_pos rfl, if_pos rfl, hih, jumpAtList_zero_of_not_mem hnm, Int.add_zero]
      · have hne : b ≠ u := fun h => hub h.symm
        rw [if_neg hne, if_neg hub, Int.zero_add, hih]
  exact haux f.breaks hwf.1

/-! ### 5.1 Constructive Piece-Splitting Composition & Overlap-Pairing (`compLadRep`) -/

/-- Sub-atom slice covering indices `[start, start + len')` of a `LadTropAtom`. -/
def sliceAtom : LadTropAtom → Nat → Nat → LadTropAtom
  | .point x j, _, L     => if L = 1 then .point x j else .arith x 0 L j
  | .arith a d _ j, s, L => .arith (a + Q.ofInt (s : Int) * d) d L j
  | .geom b s0 r _ j, s, L => .geom b (s0 * Q.pow2 ((s : Int) * r)) r L j

theorem sliceAtom_len (a : LadTropAtom) (s L : Nat) : (sliceAtom a s L).len = L := by
  cases a with
  | point x j =>
    simp only [sliceAtom]
    by_cases h : L = 1
    · rw [if_pos h, h]; rfl
    · rw [if_neg h]; rfl
  | arith _ _ _ _ => rfl
  | geom _ _ _ _ _ => rfl

theorem sliceAtom_jump (a : LadTropAtom) (s L : Nat) : (sliceAtom a s L).jump = a.jump := by
  cases a with
  | point x j =>
    simp only [sliceAtom]
    by_cases h : L = 1
    · rw [if_pos h]
    · rw [if_neg h]; rfl
  | arith _ _ _ _ => rfl
  | geom _ _ _ _ _ => rfl

theorem sliceAtom_evalPoint (a : LadTropAtom) (s L t : Nat) :
    (sliceAtom a s L).evalPoint t = a.evalPoint (s + t) := by
  cases a with
  | point x j =>
    simp only [sliceAtom]
    by_cases h : L = 1
    · rw [if_pos h]; rfl
    · rw [if_neg h]; simp [LadTropAtom.evalPoint, Q.mul_zero, Q.add_zero]
  | arith a0 d _ j =>
    simp only [sliceAtom, LadTropAtom.evalPoint]
    rw [Q.add_assoc, ← Q.right_distrib, ← Q.ofInt_add]
    have hst : (s : Int) + (t : Int) = ((s + t : Nat) : Int) := by omega
    rw [hst]
  | geom b s0 r _ j =>
    simp only [sliceAtom, LadTropAtom.evalPoint]
    rw [Q.mul_assoc, ← Q.pow2_add]
    congr 3; rw [Int.natCast_add, Int.add_mul]

/-- Exact affine piece `(pieceIdx, e_piece, c_piece)` of `evalBijAux e c bs y`. -/
def pieceOfAux (idx : Nat) (e : Int) (c : Q) : List (Q × Int) → Q → Nat × Int × Q
  | [], _ => (idx, e, c)
  | (b, j) :: rest, y =>
    if y ≤ b then (idx, e, c)
    else
      let y_b := Q.pow2 e * b + c
      let e' := e + j
      let c' := y_b - Q.pow2 e' * b
      pieceOfAux (idx + 1) e' c' rest y

def TropBij.pieceOf (f : TropBij) (y : Q) : Nat × Int × Q :=
  pieceOfAux 0 f.e0 f.c0 f.breaks y

private theorem pieceOfAux_eval (idx : Nat) (e : Int) (c : Q) (bs : List (Q × Int)) (y : Q) :
    let p := pieceOfAux idx e c bs y
    evalBijAux e c bs y = Q.pow2 p.2.1 * y + p.2.2 := by
  induction bs generalizing idx e c with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨b, j⟩
    simp only [pieceOfAux, evalBijAux]
    split
    · rfl
    · exact ih (idx + 1) (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b)

private theorem pieceOfAux_idx_ge (idx : Nat) (e : Int) (c : Q) (bs : List (Q × Int)) (y : Q) :
    idx ≤ (pieceOfAux idx e c bs y).1 := by
  induction bs generalizing idx e c with
  | nil => exact Nat.le_refl idx
  | cons q rest ih =>
    rcases q with ⟨b, j⟩
    simp only [pieceOfAux]
    split
    · exact Nat.le_refl idx
    · exact Nat.le_trans (Nat.le_succ idx) (ih (idx + 1) _ _)

private theorem pieceOfAux_same_idx (idx : Nat) (e : Int) (c : Q) (bs : List (Q × Int)) (y1 y2 : Q)
    (heq : (pieceOfAux idx e c bs y1).1 = (pieceOfAux idx e c bs y2).1) :
    (pieceOfAux idx e c bs y1).2 = (pieceOfAux idx e c bs y2).2 := by
  induction bs generalizing idx e c with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨b, j⟩
    simp only [pieceOfAux] at heq ⊢
    by_cases h1 : y1 ≤ b
    · by_cases h2 : y2 ≤ b
      · simp only [h1, h2, ite_true]
      · simp only [h1, h2, ite_true, ite_false] at heq
        have hge := pieceOfAux_idx_ge (idx + 1) (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) rest y2
        omega
    · by_cases h2 : y2 ≤ b
      · simp only [h1, h2, ite_true, ite_false] at heq
        have hge := pieceOfAux_idx_ge (idx + 1) (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) rest y1
        omega
      · simp only [h1, h2, ite_false] at heq ⊢
        exact ih (idx + 1) (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) heq

theorem TropBij.pieceOf_eval (f : TropBij) (y : Q) :
    evalBij f y = Q.pow2 (f.pieceOf y).2.1 * y + (f.pieceOf y).2.2 :=
  pieceOfAux_eval 0 f.e0 f.c0 f.breaks y

theorem TropBij.pieceOf_same_idx (f : TropBij) {y1 y2 : Q}
    (h : (f.pieceOf y1).1 = (f.pieceOf y2).1) : (f.pieceOf y1).2 = (f.pieceOf y2).2 :=
  pieceOfAux_same_idx 0 f.e0 f.c0 f.breaks y1 y2 h

/-- Scan remaining `rem` indices starting at `start + curLen` of atom `a`, splitting whenever
    `pieceOf (invBij g)` switches piece! -/
def splitAtomAux (gInv : TropBij) (a : LadTropAtom) :
    Nat → Nat → Nat → Int → Q → Nat → LadTropRep
  | start, curLen, _, curE, curC, 0 =>
    [affinePullbackAtom curE curC (sliceAtom a start curLen)]
  | start, curLen, curIdx, curE, curC, rem + 1 =>
    let nextP := gInv.pieceOf (a.evalPoint (start + curLen))
    if nextP.1 = curIdx then
      splitAtomAux gInv a start (curLen + 1) curIdx curE curC rem
    else
      affinePullbackAtom curE curC (sliceAtom a start curLen) ::
      splitAtomAux gInv a (start + curLen) 1 nextP.1 nextP.2.1 nextP.2.2 rem

/-- Exact count of consecutive piece switches of `invBij g` along atom `a`. -/
def atomOverlapAux (gInv : TropBij) (a : LadTropAtom) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | pos, curIdx, rem + 1 =>
    let nextIdx := (gInv.pieceOf (a.evalPoint pos)).1
    (if nextIdx = curIdx then 0 else 1) + atomOverlapAux gInv a (pos + 1) nextIdx rem

def splitAtomByPiece (g : TropBij) (a : LadTropAtom) : LadTropRep :=
  match a.len with
  | 0 => []
  | rem + 1 =>
    let p0 := (invBij g).pieceOf (a.evalPoint 0)
    splitAtomAux (invBij g) a 0 1 p0.1 p0.2.1 p0.2.2 rem

def atomOverlap (g : TropBij) (a : LadTropAtom) : Nat :=
  match a.len with
  | 0 => 0
  | rem + 1 => atomOverlapAux (invBij g) a 1 ((invBij g).pieceOf (a.evalPoint 0)).1 rem

/-- Total overlap-pairing `⟨R_f, g⟩_ov` across all atoms of `R_f`. -/
def ladOverlap (g : TropBij) (Rf : LadTropRep) : Nat :=
  (Rf.map (atomOverlap g)).sum

/-- Constructive ladder-quotiented composition `compLadRep Rf g Rg` representing `f ∘ g`. -/
def compLadRep (Rf : LadTropRep) (g : TropBij) (Rg : LadTropRep) : LadTropRep :=
  (Rf.flatMap (splitAtomByPiece g)) ++ Rg

private theorem splitAtomAux_length (gInv : TropBij) (a : LadTropAtom) :
    ∀ (rem start curLen curIdx : Nat) (curE : Int) (curC : Q),
      (splitAtomAux gInv a start curLen curIdx curE curC rem).length =
      1 + atomOverlapAux gInv a (start + curLen) curIdx rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ r ih =>
    intro start curLen curIdx curE curC
    simp only [splitAtomAux, atomOverlapAux]
    by_cases h : (gInv.pieceOf (a.evalPoint (start + curLen))).1 = curIdx
    · simp only [h, ite_true, Nat.zero_add]
      have hpos : start + (curLen + 1) = start + curLen + 1 := by omega
      rw [ih start (curLen + 1) curIdx curE curC, hpos]
    · simp only [h, ite_false, List.length_cons]
      rw [ih (start + curLen) 1 _ _ _]
      omega

private theorem range_add_split (s k : Nat) :
    List.range (s + k) = List.range s ++ (List.range k).map (fun t => s + t) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : s + (m + 1) = (s + m) + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        ih, List.append_assoc]

private theorem sliceAtom_evalDiv_sum_split (a : LadTropAtom) (s l1 l2 : Nat) (v : Q) :
    (sliceAtom a s (l1 + l2)).evalDiv v =
    (sliceAtom a s l1).evalDiv v + (sliceAtom a (s + l1) l2).evalDiv v := by
  unfold LadTropAtom.evalDiv LadTropAtom.points
  rw [sliceAtom_len, sliceAtom_len, sliceAtom_len, sliceAtom_jump, sliceAtom_jump, sliceAtom_jump,
      range_add_split l1 l2, List.map_append, List.map_append, int_list_sum_append]
  congr 1
  · congr 1
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro t _; simp only [Function.comp, sliceAtom_evalPoint]
  · congr 1
    rw [List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp, sliceAtom_evalPoint]
    have hadd : s + (l1 + t) = s + l1 + t := by omega
    rw [hadd]

private theorem splitAtomAux_evalDiv_pos {g : TropBij} (hg : g.WF) (a : LadTropAtom) :
    ∀ (rem start curLen curIdx : Nat) (curE : Int) (curC : Q),
      1 ≤ curLen →
      (∀ t, t < curLen →
        ((invBij g).pieceOf (a.evalPoint (start + t))).1 = curIdx ∧
        ((invBij g).pieceOf (a.evalPoint (start + t))).2 = (curE, curC)) →
      ∀ u : Q, (splitAtomAux (invBij g) a start curLen curIdx curE curC rem).evalDiv u =
               (sliceAtom a start (curLen + rem)).evalDiv (evalBij g u) := by
  intro rem
  induction rem with
  | zero =>
    intro start curLen curIdx curE curC _ hinv u
    simp only [splitAtomAux, LadTropRep.evalDiv, List.map_cons, List.map_nil, List.sum_cons,
               List.sum_nil, Int.add_zero, Nat.add_zero]
    apply affinePullbackAtom_evalDiv_of_inv hg curE curC (sliceAtom a start curLen)
    intro y hy
    unfold LadTropAtom.points at hy; rw [sliceAtom_len] at hy
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    rw [sliceAtom_evalPoint]
    have hm := (hinv t (List.mem_range.mp ht)).2
    have hev := (invBij g).pieceOf_eval (a.evalPoint (start + t))
    rw [hm] at hev; exact hev
  | succ r ih =>
    intro start curLen curIdx curE curC hcur hinv u
    simp only [splitAtomAux]
    by_cases h : ((invBij g).pieceOf (a.evalPoint (start + curLen))).1 = curIdx
    · simp only [h, ite_true]
      have hinv' : ∀ t, t < curLen + 1 →
          ((invBij g).pieceOf (a.evalPoint (start + t))).1 = curIdx ∧
          ((invBij g).pieceOf (a.evalPoint (start + t))).2 = (curE, curC) := by
        intro t ht
        by_cases hlt : t < curLen
        · exact hinv t hlt
        · have hteq : t = curLen := by omega
          rw [hteq]
          have h0 := hinv 0 (by omega)
          have hsame := (invBij g).pieceOf_same_idx (y1 := a.evalPoint (start + curLen))
            (y2 := a.evalPoint (start + 0)) (by rw [h, h0.1])
          exact ⟨h, by rw [hsame, h0.2]⟩
      have hrec := ih start (curLen + 1) curIdx curE curC (by omega) hinv' u
      have hadd : curLen + 1 + r = curLen + (r + 1) := by omega
      rwa [hadd] at hrec
    · simp only [h, ite_false]
      unfold LadTropRep.evalDiv
      simp only [List.map_cons, List.sum_cons]
      have hhead : (affinePullbackAtom curE curC (sliceAtom a start curLen)).evalDiv u =
          (sliceAtom a start curLen).evalDiv (evalBij g u) := by
        apply affinePullbackAtom_evalDiv_of_inv hg curE curC (sliceAtom a start curLen)
        intro y hy
        unfold LadTropAtom.points at hy; rw [sliceAtom_len] at hy
        rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
        rw [sliceAtom_evalPoint]
        have hm := (hinv t (List.mem_range.mp ht)).2
        have hev := (invBij g).pieceOf_eval (a.evalPoint (start + t))
        rw [hm] at hev; exact hev
      have hinv_next : ∀ t, t < 1 →
          ((invBij g).pieceOf (a.evalPoint (start + curLen + t))).1 =
            ((invBij g).pieceOf (a.evalPoint (start + curLen))).1 ∧
          ((invBij g).pieceOf (a.evalPoint (start + curLen + t))).2 =
            (((invBij g).pieceOf (a.evalPoint (start + curLen))).2.1,
             ((invBij g).pieceOf (a.evalPoint (start + curLen))).2.2) := by
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0; exact ⟨rfl, rfl⟩
      have htail := ih (start + curLen) 1 _ _ _ (Nat.le_refl 1) hinv_next u
      change _ + (splitAtomAux (invBij g) a (start + curLen) 1 _ _ _ r).evalDiv u = _
      rw [hhead, htail, sliceAtom_evalDiv_sum_split a start curLen (r + 1) (evalBij g u)]
      have h1r : 1 + r = r + 1 := by omega
      rw [h1r]

theorem splitAtomByPiece_spec {g : TropBij} (hg : g.WF) (a : LadTropAtom) :
    (splitAtomByPiece g a).length ≤ 1 + atomOverlap g a ∧
    ∀ u : Q, (splitAtomByPiece g a).evalDiv u = a.evalDiv (evalBij g u) := by
  unfold splitAtomByPiece atomOverlap
  cases hlen : a.len with
  | zero =>
    simp only [List.length_nil]
    refine ⟨by omega, fun u => ?_⟩
    unfold LadTropRep.evalDiv LadTropAtom.evalDiv LadTropAtom.points
    rw [hlen]; rfl
  | succ rem =>
    simp only
    refine ⟨?_, ?_⟩
    · rw [splitAtomAux_length]; exact Nat.le_refl _
    · intro u
      have hinv0 : ∀ t, t < 1 →
          ((invBij g).pieceOf (a.evalPoint (0 + t))).1 = ((invBij g).pieceOf (a.evalPoint 0)).1 ∧
          ((invBij g).pieceOf (a.evalPoint (0 + t))).2 =
            (((invBij g).pieceOf (a.evalPoint 0)).2.1, ((invBij g).pieceOf (a.evalPoint 0)).2.2) := by
        intro t ht
        have ht0 : t = 0 := by omega
        rw [ht0]
        exact ⟨rfl, rfl⟩
      rw [splitAtomAux_evalDiv_pos hg a rem 0 1 _ _ _ (Nat.le_refl 1) hinv0 u]
      unfold LadTropAtom.evalDiv LadTropAtom.points
      rw [sliceAtom_len, sliceAtom_jump, hlen]
      have h1r : 1 + rem = rem + 1 := by omega
      rw [h1r, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp, sliceAtom_evalPoint, Nat.zero_add]

/-- **Constructive Ladder-Tropical Composition & Overlap-Pairing Law (`theorem_ladTrop_comp_subadditive`)**:
    For ALL well-formed `f, g : TropBij` and sound representations `Rf.Represents f`, `Rg.Represents g`:
    1. `(compLadRep Rf g Rg).Represents (compBij f g)`,
    2. `(compLadRep Rf g Rg).length ≤ Rf.length + Rg.length + ladOverlap g Rf`,
    3. Zero-overlap exact subadditivity: `ladOverlap g Rf = 0 → (compLadRep Rf g Rg).length ≤ Rf.length + Rg.length`! -/
theorem theorem_ladTrop_comp_subadditive {f g : TropBij} (hf : f.WF) (hg : g.WF)
    {Rf Rg : LadTropRep} (hRf : Rf.Represents f) (hRg : Rg.Represents g) :
    (compLadRep Rf g Rg).Represents (compBij f g) ∧
    (compLadRep Rf g Rg).length ≤ Rf.length + Rg.length + ladOverlap g Rf ∧
    (ladOverlap g Rf = 0 → (compLadRep Rf g Rg).length ≤ Rf.length + Rg.length) := by
  have hflat : ∀ (R : LadTropRep),
      (R.flatMap (splitAtomByPiece g)).length ≤ R.length + ladOverlap g R ∧
      ∀ u : Q, LadTropRep.evalDiv (R.flatMap (splitAtomByPiece g)) u = R.evalDiv (evalBij g u) := by
    intro R
    induction R with
    | nil => exact ⟨Nat.zero_le 0, fun _ => rfl⟩
    | cons a rest ih =>
      have hsp := splitAtomByPiece_spec hg a
      refine ⟨?_, ?_⟩
      · simp only [List.flatMap_cons, List.length_append, List.length_cons, ladOverlap, List.map_cons, List.sum_cons]
        have := ih.1; unfold ladOverlap at this; omega
      · intro u
        rw [List.flatMap_cons, LadTropRep.evalDiv_append, hsp.2 u, ih.2 u]
        rfl
  have hf_sp := hflat Rf
  have hrep : (compLadRep Rf g Rg).Represents (compBij f g) := by
    intro u
    unfold compLadRep
    rw [LadTropRep.evalDiv_append, hf_sp.2 u, hRf (evalBij g u), hRg u,
        ← breakpoint_cocycle_comp hf hg u]
  have hlen : (compLadRep Rf g Rg).length ≤ Rf.length + Rg.length + ladOverlap g Rf := by
    unfold compLadRep
    rw [List.length_append]; omega
  exact ⟨hrep, hlen, fun hz => by omega⟩

/-! ### 5.2 Exact Closed Form of `(x_0 · x_2)^k` & Exponential Raw-vs-Ladder Collapse of `(x_0 · x_2)^{2^m}` -/

/-- The `k` negative-jump geometric ladder breakpoints `{2^{2-k}, 2^{3-k}, ..., 2^1}` of `(x_0 · x_2)^k`. -/
def geomNegBreaks (k : Nat) : List (Q × Int) :=
  (List.range k).map (fun (j : Nat) => (Q.pow2 (2 - (k : Int) + (j : Int)), (-1 : Int)))

/-- Exact closed-form `TropBij` of `(x_0 · x_2)^k`: `idBij` for `k = 0`, and
    `[(0, +k), (2^{2-k}, -1), ..., (2^1, -1)]` (`k + 1` raw corners!) for `k ≥ 1`. -/
def x0x2PowClosed (k : Nat) : TropBij :=
  if k = 0 then idBij else ⟨0, 0, (0, (k : Int)) :: geomNegBreaks k⟩

private theorem range_strictAsc_pow2 (a : Int) (k : Nat) :
    QListStrictAsc ((List.range k).map (fun (j : Nat) => Q.pow2 (a + (j : Int)))) := by
  suffices h : ∀ (n s : Nat),
      QListStrictAsc (((List.range n).map (fun (j : Nat) => s + j)).map (fun (j : Nat) => Q.pow2 (a + (j : Int)))) by
    have h0 := h k 0
    have hmap : (List.range k).map (fun (j : Nat) => 0 + j) = List.range k := by
      have : (fun (j : Nat) => 0 + j) = id := by funext j; simp
      rw [this, List.map_id]
    rwa [hmap] at h0
  intro n
  induction n with
  | zero => intro _; trivial
  | succ m ih =>
    intro s
    have hr : (List.range (m + 1)).map (fun (j : Nat) => s + j) =
        s :: (List.range m).map (fun (j : Nat) => (s + 1) + j) := by
      clear ih
      induction m generalizing s with
      | zero => rfl
      | succ p ihp =>
        rw [List.range_succ, List.map_append, ihp s, List.range_succ, List.map_append]
        simp only [List.map_cons, List.map_nil, List.cons_append]
        have hadd : s + (p + 1) = (s + 1) + p := by omega
        rw [hadd]
    rw [hr, List.map_cons]
    apply qListStrictAsc_cons_of_all_lt (ih (s + 1))
    intro z hz
    rw [List.map_map] at hz
    rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
    dsimp only [Function.comp]
    exact Q.pow2_strictMono (by omega)

theorem x0x2PowClosed_wf (k : Nat) : (x0x2PowClosed k).WF := by
  unfold x0x2PowClosed
  split
  · exact idBij_wf
  · constructor
    · simp only [List.map_cons, geomNegBreaks, List.map_map]
      apply qListStrictAsc_cons_of_all_lt (range_strictAsc_pow2 (2 - (k : Int)) k)
      intro z hz
      rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
      exact Q.pow2_pos _
    · intro p hp
      cases hp with
      | head => show (k : Int) ≠ 0; omega
      | tail _ hp' =>
        unfold geomNegBreaks at hp'
        rcases List.mem_map.mp hp' with ⟨j, _, rfl⟩
        omega

private theorem evalBij_x0x2PowClosed_le_first {k : Nat} (hk : 1 ≤ k) {u : Q}
    (hu0 : 0 ≤ u) (hu1 : u ≤ Q.pow2 (2 - (k : Int))) :
    evalBij (x0x2PowClosed k) u = Q.pow2 (k : Int) * u := by
  have hk0 : k ≠ 0 := by omega
  unfold evalBij x0x2PowClosed
  rw [if_neg hk0]
  dsimp only
  unfold evalBijAux
  by_cases h0 : u ≤ 0
  · have hu_eq : u = 0 := Q.le_antisymm h0 hu0
    subst hu_eq
    rw [if_pos (Q.le_refl 0), Q.mul_zero, Q.add_zero, Q.mul_zero]
  · rw [if_neg h0]
    rw [evalBijAux_le_all]
    · simp only [Int.zero_add, Q.mul_zero, Q.add_zero, Q.sub_self]
    · intro p hp
      unfold geomNegBreaks at hp
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      by_cases hj : j = 0
      · subst hj; simpa using hu1
      · exact Q.le_trans hu1 (Q.le_of_lt (Q.pow2_strictMono (by omega)))

private theorem evalBij_x0x2PowClosed_zero (k : Nat) : evalBij (x0x2PowClosed k) 0 = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [x0x2PowClosed, evalBij_id]
  · rw [evalBij_x0x2PowClosed_le_first (by omega) (Q.le_refl 0) (Q.le_of_lt (Q.pow2_pos _)), Q.mul_zero]

private theorem mergeSortedUnique_gt_append (xs ys : List Q)
    (hlt : ∀ y ∈ ys, ∀ x ∈ xs, y < x) :
    mergeSortedUnique xs ys = ys ++ xs := by
  induction ys with
  | nil => cases xs <;> simp [mergeSortedUnique]
  | cons a as ih =>
    cases xs with
    | nil => simp [mergeSortedUnique]
    | cons b bs =>
      have hab : a < b := hlt a (List.Mem.head _) b (List.Mem.head _)
      have hnba : ¬ (b < a) := fun h => Q.lt_irrefl a (Q.lt_trans hab h)
      have hne : b ≠ a := (Q.ne_of_lt hab).symm
      rw [mergeSortedUnique, if_neg hnba, if_neg hne,
          ih (fun y hy x hx => hlt y (List.Mem.tail _ hy) x hx)]
      rfl

/-- Exact multiplicative semigroup closure of `(x_0 · x_2)^k`:
    `compBij (x0x2PowClosed k1) (x0x2PowClosed k2) = x0x2PowClosed (k1 + k2)` for ALL `k1, k2 ≥ 1`! -/
theorem compBij_x0x2PowClosed {k1 k2 : Nat} (h1 : 1 ≤ k1) (h2 : 1 ≤ k2) :
    compBij (x0x2PowClosed k1) (x0x2PowClosed k2) = x0x2PowClosed (k1 + k2) := by
  have hk1 : k1 ≠ 0 := by omega
  have hk2 : k2 ≠ 0 := by omega
  have hk12 : k1 + k2 ≠ 0 := by omega
  have hpre0 : evalBij (invBij (x0x2PowClosed k2)) 0 = 0 := by
    calc evalBij (invBij (x0x2PowClosed k2)) 0
        = evalBij (invBij (x0x2PowClosed k2)) (evalBij (x0x2PowClosed k2) 0) := by
            rw [evalBij_x0x2PowClosed_zero k2]
      _ = 0 := evalBij_inv_left (x0x2PowClosed_wf k2) 0
  have hpre_j : ∀ j : Nat, j < k1 →
      evalBij (x0x2PowClosed k2) (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) =
      Q.pow2 (2 - (k1 : Int) + (j : Int)) := by
    intro j hj
    have hle : Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)) ≤ Q.pow2 (2 - (k2 : Int)) :=
      Q.le_of_lt (Q.pow2_strictMono (by omega))
    rw [evalBij_x0x2PowClosed_le_first h2 (Q.le_of_lt (Q.pow2_pos _)) hle, ← Q.pow2_add]
    congr 1; omega
  have hinv_j : ∀ j : Nat, j < k1 →
      evalBij (invBij (x0x2PowClosed k2)) (Q.pow2 (2 - (k1 : Int) + (j : Int))) =
      Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)) := by
    intro j hj
    rw [← hpre_j j hj, evalBij_inv_left (x0x2PowClosed_wf k2)]
  let pts1 := (List.range k1).map (fun (j : Nat) => Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)))
  let pts2 := (List.range k2).map (fun (j : Nat) => Q.pow2 (2 - (k2 : Int) + (j : Int)))
  have hc1_def : (x0x2PowClosed k1).corners =
      0 :: (List.range k1).map (fun (j : Nat) => Q.pow2 (2 - (k1 : Int) + (j : Int))) := by
    unfold TropBij.corners x0x2PowClosed geomNegBreaks
    rw [if_neg hk1]; simp only [List.map_cons, List.map_map]; rfl
  have hc1_inv : (x0x2PowClosed k1).corners.map (evalBij (invBij (x0x2PowClosed k2))) = 0 :: pts1 := by
    rw [hc1_def]
    simp only [List.map_cons, List.map_map]
    rw [hpre0]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact hinv_j j (List.mem_range.mp hj)
  have hc2 : (x0x2PowClosed k2).corners = 0 :: pts2 := by
    unfold TropBij.corners x0x2PowClosed geomNegBreaks
    rw [if_neg hk2]; simp only [List.map_cons, List.map_map]; rfl
  have hpts_append : pts1 ++ pts2 = (List.range (k1 + k2)).map
      (fun (j : Nat) => Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) := by
    rw [range_add_split k1 k2, List.map_append]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro j _; dsimp only [Function.comp]; congr 1; omega
  have hP : compCandPts (x0x2PowClosed k1) (x0x2PowClosed k2) =
      0 :: (List.range (k1 + k2)).map (fun (j : Nat) => Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) := by
    unfold compCandPts
    rw [hc2, hc1_inv, mergeSortedUnique, if_neg (Q.lt_irrefl 0), if_pos rfl]
    have hlt12 : ∀ x ∈ pts1, ∀ y ∈ pts2, x < y := by
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨j1, hj1, rfl⟩
      rcases List.mem_map.mp hy with ⟨j2, _, rfl⟩
      have hj1' := List.mem_range.mp hj1
      exact Q.pow2_strictMono (by omega)
    rw [mergeSortedUnique_gt_append pts2 pts1 hlt12, hpts_append]
  -- Evaluate jumps at every candidate point!
  have hjump_at : ∀ p ∈ compCandPts (x0x2PowClosed k1) (x0x2PowClosed k2),
      (x0x2PowClosed k1).jumpAt (evalBij (x0x2PowClosed k2) p) + (x0x2PowClosed k2).jumpAt p =
      if p = 0 then ((k1 + k2 : Nat) : Int) else -1 := by
    intro p hp
    rw [hP] at hp
    cases hp with
    | head =>
      rw [if_pos rfl, evalBij_x0x2PowClosed_zero k2]
      have hj1 : (x0x2PowClosed k1).jumpAt 0 = (k1 : Int) := by
        simp [TropBij.jumpAt, x0x2PowClosed, hk1, jumpAtList]
      have hj2 : (x0x2PowClosed k2).jumpAt 0 = (k2 : Int) := by
        simp [TropBij.jumpAt, x0x2PowClosed, hk2, jumpAtList]
      rw [hj1, hj2]; omega
    | tail _ hp' =>
      rcases List.mem_map.mp hp' with ⟨j, hj, rfl⟩
      have hj' := List.mem_range.mp hj
      have hne0 : Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)) ≠ 0 := Q.pow2_ne_zero _
      rw [if_neg hne0]
      by_cases hjk1 : j < k1
      · -- Point lies in `pts1`, strictly `<` all of `pts2`!
        have hj2 : (x0x2PowClosed k2).jumpAt (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) = 0 := by
          unfold TropBij.jumpAt x0x2PowClosed; rw [if_neg hk2]
          simp only [jumpAtList, hne0, ite_false]
          apply jumpAtList_zero_of_all_lt
          intro q hq; unfold geomNegBreaks at hq
          rcases List.mem_map.mp hq with ⟨j2, _, rfl⟩
          exact Q.pow2_strictMono (by omega)
        have hj1 : (x0x2PowClosed k1).jumpAt (evalBij (x0x2PowClosed k2)
            (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)))) = -1 := by
          rw [hpre_j j hjk1]
          unfold TropBij.jumpAt x0x2PowClosed; rw [if_neg hk1]
          have hne0' : Q.pow2 (2 - (k1 : Int) + (j : Int)) ≠ 0 := Q.pow2_ne_zero _
          simp only [jumpAtList, hne0', ite_false]
          have hmem : (Q.pow2 (2 - (k1 : Int) + (j : Int)), (-1 : Int)) ∈ geomNegBreaks k1 :=
            List.mem_map.mpr ⟨j, List.mem_range.mpr hjk1, rfl⟩
          -- Lookup in strictly ascending list of `(_, -1)` returns `-1`!
          have hlook : ∀ (l : List (Q × Int)) (x : Q), (x, (-1 : Int)) ∈ l →
              (∀ q ∈ l, q.2 = -1) → jumpAtList l x = -1 := by
            intro l x hm hall
            induction l with
            | nil => cases hm
            | cons q qs ih =>
              rcases q with ⟨b, v⟩
              simp only [jumpAtList]
              by_cases hxb : x = b
              · rw [if_pos hxb]; exact hall (b, v) (List.Mem.head _)
              · rw [if_neg hxb]
                cases hm with
                | head => exact absurd rfl hxb
                | tail _ hm' => exact ih hm' (fun z hz => hall z (List.Mem.tail _ hz))
          exact hlook (geomNegBreaks k1) _ hmem (fun q hq => by
            rcases List.mem_map.mp hq with ⟨_, _, rfl⟩; rfl)
        rw [hj1, hj2]; rfl
      · -- Point lies in `pts2` (`k1 ≤ j < k1 + k2`), so `evalBij > 2`, outside `V(x0x2PowClosed k1)`!
        have hj_eq : 2 - ((k1 + k2 : Nat) : Int) + (j : Int) = 2 - (k2 : Int) + ((j - k1 : Nat) : Int) := by omega
        have hj2 : (x0x2PowClosed k2).jumpAt (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) = -1 := by
          rw [hj_eq]
          unfold TropBij.jumpAt x0x2PowClosed; rw [if_neg hk2]
          have hne0' : Q.pow2 (2 - (k2 : Int) + ((j - k1 : Nat) : Int)) ≠ 0 := Q.pow2_ne_zero _
          simp only [jumpAtList, hne0', ite_false]
          have hmem : (Q.pow2 (2 - (k2 : Int) + ((j - k1 : Nat) : Int)), (-1 : Int)) ∈ geomNegBreaks k2 :=
            List.mem_map.mpr ⟨j - k1, List.mem_range.mpr (by omega), rfl⟩
          have hlook : ∀ (l : List (Q × Int)) (x : Q), (x, (-1 : Int)) ∈ l →
              (∀ q ∈ l, q.2 = -1) → jumpAtList l x = -1 := by
            intro l x hm hall
            induction l with
            | nil => cases hm
            | cons q qs ih =>
              rcases q with ⟨b, v⟩
              simp only [jumpAtList]
              by_cases hxb : x = b
              · rw [if_pos hxb]; exact hall (b, v) (List.Mem.head _)
              · rw [if_neg hxb]
                cases hm with
                | head => exact absurd rfl hxb
                | tail _ hm' => exact ih hm' (fun z hz => hall z (List.Mem.tail _ hz))
          exact hlook (geomNegBreaks k2) _ hmem (fun q hq => by
            rcases List.mem_map.mp hq with ⟨_, _, rfl⟩; rfl)
        have hgt2 : Q.ofInt 2 < evalBij (x0x2PowClosed k2) (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) := by
          have hlt_pt : Q.pow2 (1 - (k2 : Int)) < Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)) :=
            Q.pow2_strictMono (by omega)
          have hev_eq : evalBij (x0x2PowClosed k2) (Q.pow2 (1 - (k2 : Int))) = Q.ofInt 2 := by
            rw [evalBij_x0x2PowClosed_le_first h2 (Q.le_of_lt (Q.pow2_pos _))
                (Q.le_of_lt (Q.pow2_strictMono (by omega))), ← Q.pow2_add]
            have h1e : (k2 : Int) + (1 - (k2 : Int)) = 1 := by omega
            rw [h1e, Q.pow2_one]
          rw [← hev_eq]
          exact evalBij_strictMono (x0x2PowClosed_wf k2) hlt_pt
        have hj1 : (x0x2PowClosed k1).jumpAt (evalBij (x0x2PowClosed k2)
            (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int)))) = 0 := by
          apply jumpAtList_zero_of_not_mem
          intro hm
          change evalBij (x0x2PowClosed k2) (Q.pow2 (2 - ((k1 + k2 : Nat) : Int) + (j : Int))) ∈
              (x0x2PowClosed k1).corners at hm
          rw [hc1_def] at hm
          simp only [List.mem_cons] at hm
          rcases hm with heq0 | hrest
          · have h02 : (0 : Q) < Q.ofInt 2 := (Q.ofInt_lt_iff 0 2).mpr (by omega)
            rw [heq0] at hgt2; exact Q.lt_irrefl 0 (Q.lt_trans h02 hgt2)
          · rcases List.mem_map.mp hrest with ⟨j1, hj1, hval⟩
            have hj1' := List.mem_range.mp hj1
            have hle2 : Q.pow2 (2 - (k1 : Int) + (j1 : Int)) ≤ Q.ofInt 2 := by
              rw [← Q.pow2_one]
              by_cases htop : 2 - (k1 : Int) + (j1 : Int) = 1
              · rw [htop]; exact Q.le_refl _
              · exact Q.le_of_lt (Q.pow2_strictMono (by omega))
            rw [← hval] at hgt2
            exact Q.lt_irrefl _ (Q.lt_of_lt_of_le hgt2 hle2)
        rw [hj1, hj2]; rfl
  -- Assemble `compBij` structurally!
  unfold compBij
  dsimp only
  have he0 : (x0x2PowClosed k1).e0 + (x0x2PowClosed k2).e0 = 0 := by
    simp [x0x2PowClosed, hk1, hk2]
  have hc0 : Q.pow2 (x0x2PowClosed k1).e0 * (x0x2PowClosed k2).c0 + (x0x2PowClosed k1).c0 = 0 := by
    simp [x0x2PowClosed, hk1, hk2, Q.pow2_zero, Q.mul_zero, Q.add_zero]
  have hmap : (compCandPts (x0x2PowClosed k1) (x0x2PowClosed k2)).map
      (fun p => (p, (x0x2PowClosed k1).jumpAt (evalBij (x0x2PowClosed k2) p) + (x0x2PowClosed k2).jumpAt p)) =
      (0, ((k1 + k2 : Nat) : Int)) :: geomNegBreaks (k1 + k2) := by
    have hstep1 : (compCandPts (x0x2PowClosed k1) (x0x2PowClosed k2)).map
        (fun p => (p, (x0x2PowClosed k1).jumpAt (evalBij (x0x2PowClosed k2) p) + (x0x2PowClosed k2).jumpAt p)) =
        (compCandPts (x0x2PowClosed k1) (x0x2PowClosed k2)).map
        (fun p => (p, if p = 0 then ((k1 + k2 : Nat) : Int) else -1)) := by
      apply List.map_congr_left
      intro p hp; rw [hjump_at p hp]
    rw [hstep1, hP, List.map_cons, if_pos rfl]
    congr 1
    unfold geomNegBreaks; rw [List.map_map]
    apply List.map_congr_left
    intro j _; dsimp only [Function.comp]
    rw [if_neg (Q.pow2_ne_zero _)]
  have hfilt : (((0, ((k1 + k2 : Nat) : Int)) :: geomNegBreaks (k1 + k2)).filter
      (fun q => decide (q.2 ≠ 0))) = (0, ((k1 + k2 : Nat) : Int)) :: geomNegBreaks (k1 + k2) := by
    apply List.filter_eq_self.mpr
    intro q hq
    cases hq with
    | head => exact decide_eq_true (by omega)
    | tail _ hq' =>
      unfold geomNegBreaks at hq'
      rcases List.mem_map.mp hq' with ⟨_, _, rfl⟩
      exact decide_eq_true (by omega)
  rw [he0, hc0, hmap, hfilt]
  unfold x0x2PowClosed; rw [if_neg hk12]

/-- Exact closed form of `powBij k x0x2Step` for ALL `k : Nat`! -/
theorem powBij_x0x2Step_eq_closed : ∀ k : Nat, powBij k x0x2Step = x0x2PowClosed k
  | 0 => rfl
  | 1 => by
    unfold powBij x0x2PowClosed x0x2Step geomNegBreaks
    simp [Q.pow2_one]
  | k + 2 => by
    change compBij x0x2Step (powBij (k + 1) x0x2Step) = x0x2PowClosed (k + 2)
    rw [powBij_x0x2Step_eq_closed (k + 1)]
    have h1 : x0x2Step = x0x2PowClosed 1 := by
      unfold x0x2PowClosed x0x2Step geomNegBreaks; simp [Q.pow2_one]
    rw [h1, compBij_x0x2PowClosed (Nat.le_refl 1) (by omega)]
    have hadd : 1 + (k + 1) = k + 2 := by omega
    rw [hadd]

/-- Exact raw tropical Newton-polygon invariants of `(x_0 · x_2)^k` (`k ≥ 1`):
    `B_trop = k + 1`, `P_trop = k + 2`, `V_trop = 2 * k`! -/
theorem x0x2PowClosed_invariants {k : Nat} (hk : 1 ≤ k) :
    (x0x2PowClosed k).B_trop = k + 1 ∧
    (x0x2PowClosed k).P_trop = k + 2 ∧
    (x0x2PowClosed k).V_trop = 2 * k := by
  have hk0 : k ≠ 0 := by omega
  have hd := (x0x2PowClosed k).logTropRat_duality (x0x2PowClosed_wf k)
  have hB : (x0x2PowClosed k).B_trop = k + 1 := by
    rw [hd.2.2.2.2.1]; unfold x0x2PowClosed geomNegBreaks; rw [if_neg hk0]
    simp only [List.length_cons, List.length_map, List.length_range]
  have hV : (x0x2PowClosed k).V_trop = 2 * k := by
    rw [hd.2.2.2.2.2]; unfold x0x2PowClosed geomNegBreaks; rw [if_neg hk0]
    simp only [List.map_cons, List.sum_cons, List.map_map]
    have hsum1 : ∀ n : Nat, ((List.range n).map (fun _ => (1 : Nat))).sum = n := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.map_append, nat_list_sum_append, ih]; simp
    have heq : (List.range k).map ((fun p : Q × Int => p.2.natAbs) ∘
        fun (j : Nat) => (Q.pow2 (2 - (k : Int) + (j : Int)), (-1 : Int))) =
        (List.range k).map (fun _ => (1 : Nat)) := rfl
    rw [heq, hsum1 k]
    have habs : ((k : Int)).natAbs = k := Int.natAbs_natCast k
    omega
  exact ⟨hB, by unfold TropBij.P_trop; omega, hV⟩

/-- Exact 2-atom `LadTropRep` of `(x_0 · x_2)^k`: 1 point atom at `0` + 1 geometric ladder atom! -/
def x0x2LadRep (k : Nat) : LadTropRep :=
  [.point 0 (k : Int), .geom 0 (Q.pow2 (2 - (k : Int))) 1 k (-1)]

theorem x0x2LadRep_represents {k : Nat} (hk : 1 ≤ k) :
    (x0x2LadRep k).Represents (x0x2PowClosed k) ∧ (x0x2LadRep k).length = 2 := by
  refine ⟨?_, rfl⟩
  have hk0 : k ≠ 0 := by omega
  intro u
  unfold x0x2LadRep LadTropRep.evalDiv TropBij.jumpAt x0x2PowClosed
  rw [if_neg hk0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, jumpAtList]
  have hpt : (LadTropAtom.point 0 (k : Int)).evalDiv u = if (0 : Q) = u then (k : Int) else 0 := by
    simp [LadTropAtom.evalDiv, LadTropAtom.points, LadTropAtom.len, LadTropAtom.evalPoint,
          LadTropAtom.jump, List.range_succ]
  have hgeom_pts : (LadTropAtom.geom 0 (Q.pow2 (2 - (k : Int))) 1 k (-1)).points =
      (List.range k).map (fun (j : Nat) => Q.pow2 (2 - (k : Int) + (j : Int))) := by
    unfold LadTropAtom.points LadTropAtom.len
    apply List.map_congr_left
    intro j _
    change 0 + Q.pow2 (2 - (k : Int)) * Q.pow2 ((j : Int) * 1) = Q.pow2 (2 - (k : Int) + (j : Int))
    rw [Q.zero_add, Int.mul_one, ← Q.pow2_add]
  have hgeom_eq : (LadTropAtom.geom 0 (Q.pow2 (2 - (k : Int))) 1 k (-1)).evalDiv u =
      jumpAtList (geomNegBreaks k) u := by
    unfold LadTropAtom.evalDiv
    rw [hgeom_pts]
    change (((List.range k).map (fun (j : Nat) => Q.pow2 (2 - (k : Int) + (j : Int)))).map
            (fun p => if p = u then (-1 : Int) else 0)).sum = jumpAtList (geomNegBreaks k) u
    have hasc := range_strictAsc_pow2 (2 - (k : Int)) k
    have haux : ∀ (l : List Q), QListStrictAsc l →
        (l.map (fun p => if p = u then (-1 : Int) else 0)).sum =
        jumpAtList (l.map (fun p => (p, (-1 : Int)))) u := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro ha
        have hih := ih (qListStrictAsc_tail ha)
        simp only [List.map_cons, List.sum_cons, jumpAtList]
        by_cases hua : u = a
        · subst hua
          have hnm : u ∉ (rest.map (fun p => (p, (-1 : Int)))).map Prod.fst := by
            rw [List.map_map]; have hcomp : (Prod.fst ∘ fun p : Q => (p, (-1 : Int))) = id := rfl
            rw [hcomp, List.map_id]
            intro hm; exact Q.lt_irrefl u (qListStrictAsc_all_lt ha u hm)
          rw [if_pos rfl, if_pos rfl, hih, jumpAtList_zero_of_not_mem hnm, Int.add_zero]
        · have hau : a ≠ u := fun h => hua h.symm
          rw [if_neg hau, if_neg hua, Int.zero_add, hih]
    have hmap : geomNegBreaks k =
        ((List.range k).map (fun (j : Nat) => Q.pow2 (2 - (k : Int) + (j : Int)))).map (fun p => (p, (-1 : Int))) := by
      unfold geomNegBreaks; rw [List.map_map]; rfl
    rw [hmap]
    exact haux _ hasc
  rw [hpt, hgeom_eq]
  by_cases hu0 : u = 0
  · subst hu0
    have hnm : (0 : Q) ∉ (geomNegBreaks k).map Prod.fst := by
      unfold geomNegBreaks; rw [List.map_map]
      intro hm; rcases List.mem_map.mp hm with ⟨j, _, h0⟩
      exact Q.pow2_ne_zero _ h0
    rw [if_pos rfl, if_pos rfl, jumpAtList_zero_of_not_mem hnm, Int.add_zero]
  · have h0u : (0 : Q) ≠ u := fun h => hu0 h.symm
    rw [if_neg h0u, if_neg hu0, Int.zero_add]

/-- Concrete 4-node `TropSLPDAG` computing `(B_2 ∘ B_0)^{2^m}` via `pow (2^m)`. -/
def x0x2Pow2DAG (m : Nat) : TropSLPDAG where
  size := 4
  node := fun i => match i with
    | 0 => .leaf (genB 2)
    | 1 => .leaf (genB 0)
    | 2 => .comp 0 1
    | _ => .pow (2 ^ m) 2
  topOrd := by
    intro i hi
    match i with
    | 0 => exact genB_wf 2
    | 1 => exact genB_wf 0
    | 2 => exact ⟨by omega, by omega⟩
    | 3 => exact (by omega : 2 < 3)
    | n + 4 => omega

/-- Concrete shared-squaring `TropSLPDAG` computing `(x_0 · x_2)^{2^d}` by repeated `comp k k`:
    achieves `StCAS_trop = d` (unbounded!) and exponential `P_trop = 2^d + 2`! -/
def x0x2SquaringTropDAG (d : Nat) : TropSLPDAG where
  size := d + 1
  node := fun i => match i with
    | 0 => .leaf x0x2Step
    | k + 1 => .comp k k
  topOrd := by
    intro i _; cases i with
    | zero => exact x0x2Step_wf
    | succ k => exact ⟨by omega, by omega⟩

theorem x0x2SquaringTropDAG_spec (d : Nat) :
    let D := x0x2SquaringTropDAG d
    D.evalNode d = x0x2PowClosed (2 ^ d) ∧
    (D.evalNode d).B_trop = 2 ^ d + 1 ∧
    (D.evalNode d).P_trop = 2 ^ d + 2 ∧
    D.stcasTrop d = d := by
  intro D
  have heval : ∀ i, i ≤ d → D.evalNode i = x0x2PowClosed (2 ^ i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [D.evalNode_leaf (by simp [D, x0x2SquaringTropDAG]) rfl]
      unfold x0x2Step x0x2PowClosed geomNegBreaks; simp [Q.pow2_one]
    | succ k ih =>
      intro hle
      have hi : k + 1 < D.size := by simp [D, x0x2SquaringTropDAG]; omega
      rw [D.evalNode_comp hi rfl, ih (by omega),
          compBij_x0x2PowClosed (pow2_pos_nat k) (pow2_pos_nat k)]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow]
  have hst : ∀ i, i ≤ d → D.stcasTrop i = i := by
    intro i
    induction i with
    | zero => intro _; exact strahlerRank_leaf measP D (by simp [D, x0x2SquaringTropDAG]) rfl
    | succ k ih =>
      intro hle
      have hi : k + 1 < D.size := by simp [D, x0x2SquaringTropDAG]; omega
      dsimp only [TropSLPDAG.stcasTrop]
      rw [strahlerRank_comp measP D hi rfl]
      change (if (D.evalNode (k + 1)).P_trop > max (D.evalNode k).P_trop (D.evalNode k).P_trop
              then strahlerComb (D.stcasTrop k) (D.stcasTrop k)
              else max (D.stcasTrop k) (D.stcasTrop k)) = k + 1
      rw [heval (k + 1) hle, heval k (by omega),
          (x0x2PowClosed_invariants (pow2_pos_nat (k + 1))).2.1,
          (x0x2PowClosed_invariants (pow2_pos_nat k)).2.1]
      have hgt : 2 ^ (k + 1) + 2 > max (2 ^ k + 2) (2 ^ k + 2) := by
        have hp := pow2_pos_nat k; rw [Nat.pow_succ]; omega
      rw [if_pos hgt, ih (by omega)]; simp [strahlerComb]
  have hd_eq := heval d (Nat.le_refl d)
  have hinv := x0x2PowClosed_invariants (pow2_pos_nat d)
  exact ⟨hd_eq, hd_eq ▸ hinv.1, hd_eq ▸ hinv.2.1, hst d (Nat.le_refl d)⟩

/-! ### 5.3 Ladder-Quotiented Shared DAGs (`LadTropSLPDAG`) & `DetPolyRAM`/`DetQuasiPolyRAM` -/

/-- A Ladder-Quotiented Tropical Shared DAG (`LadTropSLPDAG`):
    wraps a genuine `TropSLPDAG` together with a **semantically verified** `LadTropRep` at EVERY
    node `i < dag.size`, where `ladWidth i := (rep i).length + 1` (`P_lad(i) = |V_lad(i)| + 1`),
    and ladder-closed powers (`pow k u` with `P_lad(i) ≤ max baseW (P_lad u)`) incur ZERO
    Strahler rank increase! -/
structure LadTropSLPDAG where
  dag    : TropSLPDAG
  baseW  : Nat
  hBaseW : 1 ≤ baseW
  rep    : Nat → LadTropRep
  hRep   : ∀ i, i < dag.size → (rep i).Represents (dag.evalNode i)
  ladOk  : ∀ i, i < dag.size → match dag.node i with
    | .leaf _   => (rep i).length + 1 ≤ baseW
    | .inv u    => (rep i).length + 1 ≤ (rep u).length + 1
    | .lift _ u => (rep i).length + 1 ≤ (rep u).length + 1
    | .comp l r => (rep i).length + 1 ≤ ((rep l).length + 1) + ((rep r).length + 1)
    | .pow k u  => (rep i).length + 1 ≤ max baseW ((rep u).length + 1) ∨
                   (1 ≤ k ∧ (rep i).length + 1 ≤ k * ((rep u).length + 1))

/-- Ladder-tropical piece complexity `P_lad(i) := |V_lad(i)| + 1`. -/
def LadTropSLPDAG.ladWidth (L : LadTropSLPDAG) (i : Nat) : Nat :=
  (L.rep i).length + 1

/-- Ladder-tropical corner rank `|V_lad(i)|`. -/
def LadTropSLPDAG.ladCornerRank (L : LadTropSLPDAG) (i : Nat) : Nat :=
  (L.rep i).length

/-- **Ladder-Quotiented Tropical Amplifying Strahler Rank `StCAS_ladTrop`** (with drift tolerance
    `+ baseW` matching Track 35G `StCAS`, and ZERO increase on ladder-closed powers like
    `(x_0 · x_2)^{2^m}`!). -/
def LadTropSLPDAG.stcasLadTrop (L : LadTropSLPDAG) : Nat → Nat
  | i =>
    if h : i < L.dag.size then
      match hnd : L.dag.node i with
      | .leaf _ => 0
      | .inv u =>
        have _ : u < i := by have ht := L.dag.topOrd i h; rw [hnd] at ht; exact ht
        L.stcasLadTrop u
      | .lift _ u =>
        have _ : u < i := by have ht := L.dag.topOrd i h; rw [hnd] at ht; exact ht
        L.stcasLadTrop u
      | .comp l r =>
        have hlr : l < i ∧ r < i := by have ht := L.dag.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        let sl := L.stcasLadTrop l
        let sr := L.stcasLadTrop r
        if L.ladWidth i > max (L.ladWidth l) (L.ladWidth r) + L.baseW then
          strahlerComb sl sr
        else max sl sr
      | .pow k u =>
        have _ : u < i := by have ht := L.dag.topOrd i h; rw [hnd] at ht; exact ht
        if L.ladWidth i > max L.baseW (L.ladWidth u) then
          L.stcasLadTrop u + ceilLog2 k
        else L.stcasLadTrop u
    else 0
termination_by i => i

private theorem stcasLadTrop_leaf (L : LadTropSLPDAG) {i : Nat} {f : TropBij}
    (hi : i < L.dag.size) (hnd : L.dag.node i = .leaf f) : L.stcasLadTrop i = 0 := by
  rw [LadTropSLPDAG.stcasLadTrop]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasLadTrop_inv (L : LadTropSLPDAG) {i u : Nat}
    (hi : i < L.dag.size) (hnd : L.dag.node i = .inv u) : L.stcasLadTrop i = L.stcasLadTrop u := by
  rw [LadTropSLPDAG.stcasLadTrop]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasLadTrop_lift (L : LadTropSLPDAG) {i k u : Nat}
    (hi : i < L.dag.size) (hnd : L.dag.node i = .lift k u) : L.stcasLadTrop i = L.stcasLadTrop u := by
  rw [LadTropSLPDAG.stcasLadTrop]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasLadTrop_comp (L : LadTropSLPDAG) {i l r : Nat}
    (hi : i < L.dag.size) (hnd : L.dag.node i = .comp l r) :
    L.stcasLadTrop i =
      if L.ladWidth i > max (L.ladWidth l) (L.ladWidth r) + L.baseW then
        strahlerComb (L.stcasLadTrop l) (L.stcasLadTrop r)
      else max (L.stcasLadTrop l) (L.stcasLadTrop r) := by
  rw [LadTropSLPDAG.stcasLadTrop]; simp only [hi, dite_true]; split <;> simp_all

private theorem stcasLadTrop_pow (L : LadTropSLPDAG) {i k u : Nat}
    (hi : i < L.dag.size) (hnd : L.dag.node i = .pow k u) :
    L.stcasLadTrop i =
      if L.ladWidth i > max L.baseW (L.ladWidth u) then
        L.stcasLadTrop u + ceilLog2 k
      else L.stcasLadTrop u := by
  rw [LadTropSLPDAG.stcasLadTrop]; simp only [hi, dite_true]; split <;> simp_all

/-- Concrete 4-node `LadTropSLPDAG` for `(B_2 ∘ B_0)^{2^m}`:
    - Raw `TropSLPDAG` has `B_trop = 2^m + 1` corners and `StCAS_trop = m` (unbounded in `m`!),
    - Ladder `LadTropSLPDAG` has `|V_lad| = 2`, `P_lad = 3`, AND **`StCAS_ladTrop = 0`** for ALL `m`! -/
def x0x2Pow2LadDAG (m : Nat) : LadTropSLPDAG where
  dag    := x0x2Pow2DAG m
  baseW  := 3
  hBaseW := by omega
  rep    := fun i => match i with
    | 0 => (genB 2).rawLadRep
    | 1 => (genB 0).rawLadRep
    | 2 => x0x2Step.rawLadRep
    | _ => x0x2LadRep (2 ^ m)
  hRep   := by
    intro i hi
    match i with
    | 0 =>
      rw [(x0x2Pow2DAG m).evalNode_leaf hi rfl]
      exact ((genB 2).rawLadRep_represents (genB_wf 2)).1
    | 1 =>
      rw [(x0x2Pow2DAG m).evalNode_leaf hi rfl]
      exact ((genB 0).rawLadRep_represents (genB_wf 0)).1
    | 2 =>
      rw [(x0x2Pow2DAG m).evalNode_comp hi rfl,
          (x0x2Pow2DAG m).evalNode_leaf (by simp [x0x2Pow2DAG]) rfl,
          (x0x2Pow2DAG m).evalNode_leaf (by simp [x0x2Pow2DAG]) rfl,
          compBij_genB2_genB0_eq_x0x2Step]
      exact (x0x2Step.rawLadRep_represents x0x2Step_wf).1
    | 3 =>
      rw [(x0x2Pow2DAG m).evalNode_pow hi rfl,
          (x0x2Pow2DAG m).evalNode_comp (by simp [x0x2Pow2DAG]) rfl,
          (x0x2Pow2DAG m).evalNode_leaf (by simp [x0x2Pow2DAG]) rfl,
          (x0x2Pow2DAG m).evalNode_leaf (by simp [x0x2Pow2DAG]) rfl,
          compBij_genB2_genB0_eq_x0x2Step, powBij_x0x2Step_eq_closed]
      exact (x0x2LadRep_represents (pow2_pos_nat m)).1
    | n + 4 => simp [x0x2Pow2DAG] at hi; omega
  ladOk  := by
    intro i hi
    match i with
    | 0 => simp [x0x2Pow2DAG, genB, TropBij.rawLadRep]
    | 1 => simp [x0x2Pow2DAG, genB, TropBij.rawLadRep]
    | 2 => simp [x0x2Pow2DAG, genB, x0x2Step, TropBij.rawLadRep]
    | 3 => left; simp [x0x2Step, TropBij.rawLadRep, x0x2LadRep]
    | n + 4 => simp [x0x2Pow2DAG] at hi; omega

/-- **HEADLINE THEOREM 3A (`theorem_x0x2_pow2_exact_raw_vs_ladder`)**:
    For EVERY `m : Nat`, the exact `(x_0 · x_2)^{2^m} = (B_2 ∘ B_0)^{2^m}` element obeys:
    1. **Raw Tropical Newton Polygon**: `B_trop = 2^m + 1` corners, `P_trop = 2^m + 2`,
       `V_trop = 2^(m + 1)`, and on the 4-node DAG `x0x2Pow2DAG m`, **`StCAS_trop = m`**!
    2. **Ladder-Quotiented Tropical Complexity**: exact 2-atom representation `x0x2LadRep (2^m)`
       (`|V_lad| = 2`, `P_lad = 3 = O(1)`), and on `x0x2Pow2LadDAG m`, **`StCAS_ladTrop = 0`**! -/
theorem theorem_x0x2_pow2_exact_raw_vs_ladder (m : Nat) :
    let h_m := powBij (2 ^ m) (compBij (genB 2) (genB 0))
    let D := x0x2Pow2DAG m
    let L := x0x2Pow2LadDAG m
    h_m.B_trop = 2 ^ m + 1 ∧
    h_m.P_trop = 2 ^ m + 2 ∧
    h_m.V_trop = 2 ^ (m + 1) ∧
    HasLadTropRankLe h_m 2 ∧
    D.evalNode 3 = h_m ∧
    D.stcasTrop 3 = m ∧
    L.ladCornerRank 3 = 2 ∧
    L.ladWidth 3 = 3 ∧
    L.stcasLadTrop 3 = 0 := by
  intro h_m D L
  have hmeq : h_m = x0x2PowClosed (2 ^ m) := by
    dsimp only [h_m]
    rw [compBij_genB2_genB0_eq_x0x2Step, powBij_x0x2Step_eq_closed]
  have hinv := x0x2PowClosed_invariants (pow2_pos_nat m)
  have hV : h_m.V_trop = 2 ^ (m + 1) := by
    rw [hmeq, hinv.2.2, Nat.pow_succ, Nat.mul_comm]
  have hlad : HasLadTropRankLe h_m 2 := by
    refine ⟨x0x2LadRep (2 ^ m), ?_, Nat.le_refl 2⟩
    rw [hmeq]; exact (x0x2LadRep_represents (pow2_pos_nat m)).1
  have hev0 : D.evalNode 0 = genB 2 := D.evalNode_leaf (by simp [D, x0x2Pow2DAG]) rfl
  have hev1 : D.evalNode 1 = genB 0 := D.evalNode_leaf (by simp [D, x0x2Pow2DAG]) rfl
  have hev2 : D.evalNode 2 = x0x2Step := by
    rw [D.evalNode_comp (by simp [D, x0x2Pow2DAG]) rfl, hev0, hev1, compBij_genB2_genB0_eq_x0x2Step]
  have hev3 : D.evalNode 3 = h_m := by
    rw [D.evalNode_pow (by simp [D, x0x2Pow2DAG]) rfl, hev2]
    dsimp only [h_m]; rw [compBij_genB2_genB0_eq_x0x2Step]
  have hst0 : D.stcasTrop 0 = 0 := strahlerRank_leaf measP D (by simp [D, x0x2Pow2DAG]) rfl
  have hst1 : D.stcasTrop 1 = 0 := strahlerRank_leaf measP D (by simp [D, x0x2Pow2DAG]) rfl
  have hst2 : D.stcasTrop 2 = 0 := by
    dsimp only [TropSLPDAG.stcasTrop]
    rw [strahlerRank_comp measP D (by simp [D, x0x2Pow2DAG]) rfl]
    change (if (D.evalNode 2).P_trop > max (D.evalNode 0).P_trop (D.evalNode 1).P_trop
            then strahlerComb (D.stcasTrop 0) (D.stcasTrop 1)
            else max (D.stcasTrop 0) (D.stcasTrop 1)) = 0
    have hp2 : x0x2Step.P_trop = 3 := by
      have h1 : x0x2Step = x0x2PowClosed 1 := by unfold x0x2Step x0x2PowClosed geomNegBreaks; simp [Q.pow2_one]
      rw [h1]; exact (x0x2PowClosed_invariants (Nat.le_refl 1)).2.1
    rw [hev2, hev0, hev1, hp2, (genB_invariants 2).2.2, (genB_invariants 0).2.2]
    simp [hst0, hst1]
  have hst3 : D.stcasTrop 3 = m := by
    dsimp only [TropSLPDAG.stcasTrop]
    rw [strahlerRank_pow measP D (by simp [D, x0x2Pow2DAG]) rfl]
    change (if (D.evalNode 3).P_trop > (D.evalNode 2).P_trop
            then D.stcasTrop 2 + ceilLog2 (2 ^ m) else D.stcasTrop 2) = m
    have hp2 : x0x2Step.P_trop = 3 := by
      have h1 : x0x2Step = x0x2PowClosed 1 := by unfold x0x2Step x0x2PowClosed geomNegBreaks; simp [Q.pow2_one]
      rw [h1]; exact (x0x2PowClosed_invariants (Nat.le_refl 1)).2.1
    rw [hev3, hmeq, hinv.2.1, hev2, hp2, hst2, ceilLog2_pow2 m]
    cases m with
    | zero => simp
    | succ k =>
      have hgt : 2 ^ (k + 1) + 2 > 3 := by
        have h2 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [if_pos hgt, Nat.zero_add]
  have hlst0 : L.stcasLadTrop 0 = 0 := stcasLadTrop_leaf L (by simp [L, x0x2Pow2LadDAG, x0x2Pow2DAG]) rfl
  have hlst1 : L.stcasLadTrop 1 = 0 := stcasLadTrop_leaf L (by simp [L, x0x2Pow2LadDAG, x0x2Pow2DAG]) rfl
  have hlst2 : L.stcasLadTrop 2 = 0 := by
    rw [stcasLadTrop_comp L (by simp [L, x0x2Pow2LadDAG, x0x2Pow2DAG]) rfl]
    have hno : ¬ (L.ladWidth 2 > max (L.ladWidth 0) (L.ladWidth 1) + L.baseW) := by
      simp [L, LadTropSLPDAG.ladWidth, x0x2Pow2LadDAG, genB, x0x2Step, TropBij.rawLadRep]
    rw [if_neg hno, hlst0, hlst1]; rfl
  have hlst3 : L.stcasLadTrop 3 = 0 := by
    rw [stcasLadTrop_pow L (by simp [L, x0x2Pow2LadDAG, x0x2Pow2DAG]) rfl]
    have hno : ¬ (L.ladWidth 3 > max L.baseW (L.ladWidth 2)) := by
      simp [L, LadTropSLPDAG.ladWidth, x0x2Pow2LadDAG, x0x2Step, TropBij.rawLadRep, x0x2LadRep]
    rw [if_neg hno, hlst2]
  exact ⟨hmeq ▸ hinv.1, hmeq ▸ hinv.2.1, hV, hlad, hev3, hst3, rfl, rfl, hlst3⟩

/-- **Ladder-Quotiented Tropical Shared-DAG Width Bound (`theorem_ladder_tropical_strahler_width_bound`)**:
    For ANY `LadTropSLPDAG` `L` and ANY Strahler rank `s : Nat`:
      `(∀ i < L.dag.size, L.stcasLadTrop i ≤ s) → ∀ i < L.dag.size, L.ladWidth i ≤ L.baseW * (L.dag.size + 1) ^ (s + 1)`! -/
theorem theorem_ladder_tropical_strahler_width_bound (L : LadTropSLPDAG) :
    ∀ s : Nat, ∀ i, i < L.dag.size → L.stcasLadTrop i ≤ s →
      L.ladWidth i ≤ L.baseW * (L.dag.size + 1) ^ (s + 1) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    let E := L.baseW * (L.dag.size + 1) ^ s
    have hB_le_E : L.baseW ≤ E := by
      have hp1 : 1 ≤ (L.dag.size + 1) ^ s := Nat.pow_pos (by omega)
      calc L.baseW = L.baseW * 1 := (Nat.mul_one L.baseW).symm
        _ ≤ L.baseW * (L.dag.size + 1) ^ s := Nat.mul_le_mul_left L.baseW hp1
    have hinner : ∀ i, i < L.dag.size → L.stcasLadTrop i ≤ s → L.ladWidth i ≤ E * (i + 1) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        intro hi hri
        have htop := L.dag.topOrd i hi
        have hlok := L.ladOk i hi
        unfold LadTropSLPDAG.ladWidth
        cases hnd : L.dag.node i with
        | leaf f =>
          rw [hnd] at hlok
          have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
          omega
        | inv u =>
          rw [hnd] at htop hlok
          have hru : L.stcasLadTrop u ≤ s := by rw [← stcasLadTrop_inv L hi hnd]; exact hri
          exact Nat.le_trans hlok (Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hru)
            (Nat.mul_le_mul_left E (by omega)))
        | lift m u =>
          rw [hnd] at htop hlok
          have hru : L.stcasLadTrop u ≤ s := by rw [← stcasLadTrop_lift L hi hnd]; exact hri
          exact Nat.le_trans hlok (Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hru)
            (Nat.mul_le_mul_left E (by omega)))
        | comp l r =>
          rw [hnd] at htop hlok
          have hst := stcasLadTrop_comp L hi hnd
          rw [hst] at hri
          have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
          by_cases hamp : L.ladWidth i > max (L.ladWidth l) (L.ladWidth r) + L.baseW
          · rw [if_pos hamp] at hri
            have hs1 : 1 ≤ s := by unfold strahlerComb at hri; split at hri <;> omega
            have hle_both : L.stcasLadTrop l ≤ s ∧ L.stcasLadTrop r ≤ s := by
              unfold strahlerComb at hri; split at hri <;> omega
            have hone_le : L.stcasLadTrop l ≤ s - 1 ∨ L.stcasLadTrop r ≤ s - 1 := by
              unfold strahlerComb at hri
              by_cases hlr : L.stcasLadTrop l = L.stcasLadTrop r
              · rw [if_pos hlr] at hri; exact Or.inl (by omega)
              · rw [if_neg hlr] at hri; omega
            have hseq : (s - 1) + 1 = s := by omega
            rcases hone_le with hlk | hrk
            · have hwl : L.ladWidth l ≤ E := by
                have := ihs (s - 1) (by omega) l (Nat.lt_trans htop.1 hi) hlk
                rwa [hseq] at this
              have hwr : L.ladWidth r ≤ E * i :=
                Nat.le_trans (ihi r htop.2 (Nat.lt_trans htop.2 hi) hle_both.2)
                  (Nat.mul_le_mul_left E (by omega))
              unfold LadTropSLPDAG.ladWidth at hwl hwr; omega
            · have hwr : L.ladWidth r ≤ E := by
                have := ihs (s - 1) (by omega) r (Nat.lt_trans htop.2 hi) hrk
                rwa [hseq] at this
              have hwl : L.ladWidth l ≤ E * i :=
                Nat.le_trans (ihi l htop.1 (Nat.lt_trans htop.1 hi) hle_both.1)
                  (Nat.mul_le_mul_left E (by omega))
              unfold LadTropSLPDAG.ladWidth at hwl hwr; omega
          · rw [if_neg hamp] at hri
            have hwl : L.ladWidth l ≤ E * i :=
              Nat.le_trans (ihi l htop.1 (Nat.lt_trans htop.1 hi) (by omega))
                (Nat.mul_le_mul_left E (by omega))
            have hwr : L.ladWidth r ≤ E * i :=
              Nat.le_trans (ihi r htop.2 (Nat.lt_trans htop.2 hi) (by omega))
                (Nat.mul_le_mul_left E (by omega))
            unfold LadTropSLPDAG.ladWidth at hamp hwl hwr; omega
        | pow m u =>
          rw [hnd] at htop hlok
          have hst := stcasLadTrop_pow L hi hnd
          rw [hst] at hri
          by_cases hamp : L.ladWidth i > max L.baseW (L.ladWidth u)
          · rw [if_pos hamp] at hri
            rcases hlok with hclosed | ⟨hm1, hmul⟩
            · unfold LadTropSLPDAG.ladWidth at hamp; omega
            · have hm2 : 2 ≤ m := by
                by_cases h1 : m = 1
                · subst h1; simp only [Nat.one_mul] at hmul; unfold LadTropSLPDAG.ladWidth at hamp; omega
                · omega
              let r := ceilLog2 m
              have hr1 : 1 ≤ r := ceilLog2_pos hm2
              have hm_le : m ≤ 2 ^ r := le_pow2_ceilLog2 hm1
              have hru : L.stcasLadTrop u ≤ s - r := by omega
              have hwu : L.ladWidth u ≤ L.baseW * (L.dag.size + 1) ^ (s - r + 1) :=
                ihs (s - r) (by omega) u (Nat.lt_trans htop hi) hru
              have h2r : 2 ^ r ≤ (L.dag.size + 1) ^ (r - 1) * (i + 1) := by
                have hreq : r = (r - 1) + 1 := by omega
                have hbase : 2 ≤ L.dag.size + 1 := by omega
                have hi2 : 2 ≤ i + 1 := by omega
                calc 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← hreq]
                  _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
                  _ ≤ (L.dag.size + 1) ^ (r - 1) * (i + 1) :=
                      Nat.mul_le_mul (nat_pow_mono_base hbase) hi2
              have hexp : (r - 1) + (s - r + 1) = s := by omega
              calc (L.rep i).length + 1
                  ≤ m * ((L.rep u).length + 1) := hmul
                _ ≤ ((L.dag.size + 1) ^ (r - 1) * (i + 1)) *
                    (L.baseW * (L.dag.size + 1) ^ (s - r + 1)) :=
                    Nat.mul_le_mul (Nat.le_trans hm_le h2r) hwu
                _ = L.baseW * ((L.dag.size + 1) ^ (r - 1) * (L.dag.size + 1) ^ (s - r + 1)) * (i + 1) := by ac_rfl
                _ = L.baseW * (L.dag.size + 1) ^ ((r - 1) + (s - r + 1)) * (i + 1) := by rw [← Nat.pow_add]
                _ = E * (i + 1) := by rw [hexp]
          · rw [if_neg hamp] at hri
            have hwu : L.ladWidth u ≤ E * (i + 1) :=
              Nat.le_trans (ihi u htop (Nat.lt_trans htop hi) hri)
                (Nat.mul_le_mul_left E (by omega))
            have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
            unfold LadTropSLPDAG.ladWidth at hamp hwu; omega
    intro i hi hri
    have h1 := hinner i hi hri
    have hiN : i + 1 ≤ L.dag.size + 1 := by omega
    calc L.ladWidth i
        ≤ L.baseW * (L.dag.size + 1) ^ s * (i + 1) := h1
      _ ≤ L.baseW * (L.dag.size + 1) ^ s * (L.dag.size + 1) := Nat.mul_le_mul_left _ hiN
      _ = L.baseW * ((L.dag.size + 1) ^ s * (L.dag.size + 1)) := Nat.mul_assoc _ _ _
      _ = L.baseW * (L.dag.size + 1) ^ (s + 1) := by rw [← Nat.pow_succ]

/-- Deterministic RAM trace parameterized by a Ladder-Quotiented Tropical DAG `LadTropSLPDAG`. -/
structure LadTropRAMTrace (C_D C_R d_H : Nat) where
  n        : Nat
  u        : Nat
  ldag     : LadTropSLPDAG
  hSize    : ldag.dag.size ≤ C_D * (n + u + 1)
  wMax     : Nat
  hWMaxAch : ldag.dag.size = 0 ∧ wMax = 0 ∨ ∃ i, i < ldag.dag.size ∧ wMax = ldag.ladWidth i
  totalRAM : Nat
  hRAM     : totalRAM ≤ C_R * (n + u + 1) ^ (d_H + 1) * (wMax + 1)

/-- **HEADLINE THEOREM 3B (`theorem_ladder_tropical_strahler_detpolyram`)**:
    **Ladder-Quotiented Tropical Strahler `DetPolyRAM` & `DetQuasiPolyRAM` Closure:**
    1. Constant `StCAS_ladTrop ≤ s` ⇒ explicit **`DetPolyRAM(n + u)`** of degree `s + d_H + 2`;
    2. **`StCAS_ladTrop ≤ 1` (`d_H = 1`)** ⇒ quadratic ladder width `O((n + u)^2)` and
       **4th-degree quartic `DetPolyRAM(n + u)`** (`totalRAM ≤ C · (n + u + 1)^4`);
    3. **`StCAS_ladTrop = 0` (`d_H = 1`)** ⇒ linear ladder width `O(n + u)` and
       **3rd-degree cubic `DetPolyRAM(n + u)`** (`totalRAM ≤ C · (n + u + 1)^3`);
    4. **`StCAS_ladTrop ≤ c_s · log₂(n + u + 2)` (`O(log u)`)** ⇒ explicit
       **`DetQuasiPolyRAM(n + u)`** (`totalRAM ≤ 2 ^ (K_q · (log₂(n + u + 2) + 1)^2)`)! -/
theorem theorem_ladder_tropical_strahler_detpolyram :
    (∀ (C_D C_R d_H : Nat) (T : LadTropRAMTrace C_D C_R d_H) (s : Nat),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ s) →
      T.wMax ≤ T.ldag.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) ∧
      T.totalRAM ≤ (2 * C_R * T.ldag.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + d_H + 2)) ∧
    (∀ (C_D C_R : Nat) (T : LadTropRAMTrace C_D C_R 1),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ 1) →
      T.wMax ≤ T.ldag.baseW * (C_D + 1) ^ 2 * (T.n + T.u + 1) ^ 2 ∧
      T.totalRAM ≤ (2 * C_R * T.ldag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4) ∧
    (∀ (C_D C_R : Nat) (T : LadTropRAMTrace C_D C_R 1),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i = 0) →
      T.wMax ≤ T.ldag.baseW * (C_D + 1) * (T.n + T.u + 1) ∧
      T.totalRAM ≤ (2 * C_R * T.ldag.baseW * (C_D + 1)) * (T.n + T.u + 1) ^ 3) ∧
    (∀ (C_D C_R d_H : Nat) (T : LadTropRAMTrace C_D C_R d_H) (c_s s : Nat),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ s) →
      s ≤ c_s * log2Nat (T.n + T.u + 2) →
      let L := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.ldag.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + d_H + 3) * 2
      T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2)) := by
  have hconst : ∀ (C_D C_R d_H : Nat) (T : LadTropRAMTrace C_D C_R d_H) (s : Nat),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ s) →
      T.wMax ≤ T.ldag.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) ∧
      T.totalRAM ≤ (2 * C_R * T.ldag.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + d_H + 2) := by
    intro C_D C_R d_H T s hSt
    have hwBound : T.wMax ≤ T.ldag.baseW * (T.ldag.dag.size + 1) ^ (s + 1) := by
      rcases T.hWMaxAch with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
      · rw [hw0]; exact Nat.zero_le _
      · rw [hweq]; exact theorem_ladder_tropical_strahler_width_bound T.ldag s i hi (hSt i hi)
    exact ram_poly_closure_helper T.ldag.hBaseW T.hSize hwBound T.hRAM
  refine ⟨hconst, ?_, ?_, ?_⟩
  · intro C_D C_R T hSt
    exact hconst C_D C_R 1 T 1 hSt
  · intro C_D C_R T hSt
    have hle : ∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ 0 := fun i hi => by
      rw [hSt i hi]; exact Nat.le_refl 0
    have h := hconst C_D C_R 1 T 0 hle
    simp only [Nat.zero_add, Nat.pow_one] at h
    exact h
  · intro C_D C_R d_H T c_s s hSt hlog
    exact ram_quasipoly_closure_helper (hconst C_D C_R d_H T s hSt).2 hlog


-- =============================================================================
-- PART 6: Grand Unification Master Theorem (`35O` + `35B` + `35C` + `35G` → `36M`)
-- =============================================================================

/-- **GRAND UNIFICATION MASTER THEOREM (`theorem_tropical_subadditive_strahler_master`)**:
    Unifies Sprint 35's `35O`, `35B`, `35C`, and `35G` into ONE self-contained pure-mathematical
    theorem of 1D Tropical Rational Bijections:
    1. **Unconditional `R_cm = 0` (`35O` + `35B`)**: For ALL `f, g : TropBij`,
       `B_trop(f ∘ g) + collisionCount + cancelCount = B_trop(f) + B_trop(g)`,
       `B_trop(f ∘ g) ≤ B_trop(f) + B_trop(g)`, `V_trop(f ∘ g) ≤ V_trop(f) + V_trop(g)`,
       `P_trop(f ∘ g) < P_trop(f) + P_trop(g)`, and `D.rcmViolationCount = 0` on EVERY `TropSLPDAG`;
    2. **Raw Tropical Strahler Polynomial Width (`35G` + `35O`)**: For ANY shared `TropSLPDAG`,
       `StCAS_trop ≤ s ⇒ P_trop(v) ≤ B · (|D| + 1)^(s + 1)` and `StCAS_var ≤ s ⇒ V_trop(v) ≤ B · (|D| + 1)^(s + 1)`;
    3. **Raw Tropical Strahler Quasi-Polynomial Closure**: `StCAS_trop = O(log |D|) ⇒`
       quasi-polynomial corner count & `DetQuasiPolyRAM`;
    4. **Exact `(x_0 · x_2)^{2^m}` Raw-vs-Ladder Collapse (`35C` + `35O`)**:
       `(B_2 ∘ B_0)^{2^m}` has `2^m + 1` raw tropical Newton corners (`StCAS_trop = m`) yet
       `|V_lad| = 2 = O(1)` ladder atoms (`StCAS_ladTrop = 0`);
    5. **Ladder-Quotiented Tropical Strahler `DetPolyRAM` & `DetQuasiPolyRAM`**:
       `StCAS_ladTrop ≤ 1` (`d_H = 1`) ⇒ 4th-degree quartic `DetPolyRAM`, and
       `StCAS_ladTrop = O(log u)` ⇒ `DetQuasiPolyRAM`! -/
theorem theorem_tropical_subadditive_strahler_master :
    -- (1) Universal unconditional R_cm = 0 & 35B deficit conservation
    (∀ f g : TropBij, f.WF → g.WF →
      (compBij f g).B_trop + collisionCount f g + cancelCount f g = f.B_trop + g.B_trop ∧
      (compBij f g).B_trop ≤ f.B_trop + g.B_trop ∧
      (compBij f g).V_trop ≤ f.V_trop + g.V_trop ∧
      (compBij f g).P_trop < f.P_trop + g.P_trop ∧
      ¬ isRcmViolation f g) ∧
    (∀ D : TropSLPDAG, D.rcmViolationCount = 0) ∧
    -- (2) Tropical Shared-DAG Strahler Polynomial Width
    (∀ (D : TropSLPDAG) (B_P B_V s : Nat), 1 ≤ B_P → 1 ≤ B_V →
      D.LeafBound measP B_P → D.LeafBound measV B_V →
      ((∀ i, i < D.size → D.stcasTrop i ≤ s) →
        ∀ i, i < D.size → (D.evalNode i).P_trop ≤ B_P * (D.size + 1) ^ (s + 1)) ∧
      ((∀ i, i < D.size → D.stcasVar i ≤ s) →
        ∀ i, i < D.size → (D.evalNode i).V_trop ≤ B_V * (D.size + 1) ^ (s + 1))) ∧
    -- (3) Tropical Strahler O(log u) ⇒ DetQuasiPolyRAM
    (∀ (C_D C_R d_H : Nat) (T : TropRAMTrace C_D C_R d_H) (c_s s : Nat),
      (∀ i, i < T.dag.size → T.dag.stcasTropDrift T.baseW i ≤ s) →
      s ≤ c_s * log2Nat (T.n + T.u + 2) →
      let L := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + d_H + 3) * 2
      T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2)) ∧
    -- (4) Exact (x_0 x_2)^{2^m} exponential raw-vs-ladder collapse
    (∀ m : Nat,
      let h_m := powBij (2 ^ m) (compBij (genB 2) (genB 0))
      h_m.B_trop = 2 ^ m + 1 ∧
      HasLadTropRankLe h_m 2 ∧
      (x0x2Pow2DAG m).stcasTrop 3 = m ∧
      (x0x2Pow2LadDAG m).stcasLadTrop 3 = 0) ∧
    -- (5) Ladder-Quotiented Tropical Strahler: StCAS_ladTrop ≤ 1 ⇒ quartic DetPolyRAM & O(log u) ⇒ DetQuasiPolyRAM
    (∀ (C_D C_R : Nat) (T : LadTropRAMTrace C_D C_R 1),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ 1) →
      T.totalRAM ≤ (2 * C_R * T.ldag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4) ∧
    (∀ (C_D C_R d_H : Nat) (T : LadTropRAMTrace C_D C_R d_H) (c_s s : Nat),
      (∀ i, i < T.ldag.dag.size → T.ldag.stcasLadTrop i ≤ s) →
      s ≤ c_s * log2Nat (T.n + T.u + 2) →
      let L := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.ldag.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + d_H + 3) * 2
      T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    have hd := theorem_tropical_breakpoint_deficit_exact hf hg
    have hr := theorem_tropical_rcm_zero_unconditional hf hg
    exact ⟨hd.1, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩
  · intro D; exact (theorem_tropSLPDAG_rcm_count_zero D).1
  · intro D B_P B_V s hBP hBV hLP hLV
    have h := theorem_tropical_strahler_poly_width D B_P B_V s hBP hBV hLP hLV
    exact ⟨fun hSt i hi => (h.1 hSt i hi).2.1, fun hSt i hi => (h.2.1 hSt i hi).2⟩
  · exact theorem_tropical_strahler_log_quasipoly.2
  · intro m
    have h := theorem_x0x2_pow2_exact_raw_vs_ladder m
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · intro C_D C_R T hSt
    exact (theorem_ladder_tropical_strahler_detpolyram.2.1 C_D C_R T hSt).2
  · exact theorem_ladder_tropical_strahler_detpolyram.2.2.2

end S8S10.TropicalSubadditiveStrahlerAlgebra
