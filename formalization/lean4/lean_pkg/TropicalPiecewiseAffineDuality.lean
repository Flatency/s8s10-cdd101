/-!
# Track 35O: Tropical Geometry & Newton-Polygon Duality for Pure-F+ Piecewise-Affine Actions

Standalone `Init`-only Lean 4.24.0 formalization of the Tropical Geometry Foundation for
`Candidate 101` (`s8s10-cdd101`).

## Architecture
- **Part 1:** Exact normalized rational field `Q`, dyadic powers `pow2`, and the exact max-plus
  tropical semiring `Trop` with full commutative idempotent semiring laws.
- **Part 2:** 1D Tropical Polynomials `TropPoly` and Tropical Rational Functions `TropRat`,
  exact constructive one-sided directional derivatives, active slopes, and tropical multiplicity.
- **Part 3:** Constructive Upper Convex Hull / Newton Polygon (`upperHull` via monotone chain),
  functional invariance, exact bijection with the Tropical Corner Locus, telescoping multiplicity
  sum = tropical degree, and canonical uniqueness of the Newton Polygon.
- **Part 4:** Piecewise-linear functions with integer slopes (`PLInt`), exact proof of
  `tropical_corner_locus_eq_breakpoint_cocycle`, Exact Canonical Decomposition Theorem
  (`deg(τ+) + deg(τ-) = V(f)`, `|V(τ+)| + |V(τ-)| = B(f)`), and global minimality.
- **Part 5:** Tropical Minkowski-Sum Theorem (`tropical_product_minkowski_sum`) and Newton-Polygon
  Supporting-Hyperplane Bounding Box (`tropical_bounding_box_from_newton_endpoints`), deriving
  `Candidate 101`'s 3-integer `BBox (lo, ts, sh)` as an exact geometric corollary.
- **Part 6:** 1D Tropical Rational Bijections (`DyadicPABij`, Thompson's group `F` / Pure-`F+`
  piecewise-affine actions), exact inverse & composition closure, Breakpoint 1-Cocycle law
  (`35B` unification), `tropical_composition_corner_bound`, and concrete verification on
  Pure-`F+` bracket generators `B_i` including Thompson's defining relation.
-/

namespace S8S10.TropicalPiecewiseAffineDuality

/-! ## Part 1: Exact Normalized Rationals `Q`, Dyadic Powers & Tropical Semiring `Trop` -/

private theorem nat_dvd_of_gcd_one_mul {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : b ∣ a * c) :
    b ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hg, Nat.one_mul]
  have h2 : b ∣ b * c := Nat.dvd_mul_right b c
  have h3 : b ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd hd h2
  rw [h1] at h3
  exact h3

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

theorem mkNorm_eq_iff (n1 : Int) (d1 : Nat) (h1 : 0 < d1) (n2 : Int) (d2 : Nat) (h2 : 0 < d2) :
    mkNorm n1 d1 h1 = mkNorm n2 d2 h2 ↔ n1 * (d2 : Int) = n2 * (d1 : Int) := by
  rw [eq_iff]
  have hc1 := mkNorm_cross n1 d1 h1
  have hc2 := mkNorm_cross n2 d2 h2
  have hd1 : (d1 : Int) ≠ 0 := by omega
  have hd2 : (d2 : Int) ≠ 0 := by omega
  have hq1 : ((mkNorm n1 d1 h1).den : Int) ≠ 0 := by have := (mkNorm n1 d1 h1).den_pos; omega
  have hq2 : ((mkNorm n2 d2 h2).den : Int) ≠ 0 := by have := (mkNorm n2 d2 h2).den_pos; omega
  constructor
  · intro heq
    have hmul : (n1 * (d2 : Int)) * (((mkNorm n1 d1 h1).den : Int) * ((mkNorm n2 d2 h2).den : Int)) =
                (n2 * (d1 : Int)) * (((mkNorm n1 d1 h1).den : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
      calc
        (n1 * (d2 : Int)) * (((mkNorm n1 d1 h1).den : Int) * ((mkNorm n2 d2 h2).den : Int))
          = (n1 * ((mkNorm n1 d1 h1).den : Int)) * ((d2 : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = ((mkNorm n1 d1 h1).num * (d1 : Int)) * ((d2 : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              rw [← hc1]
        _ = ((mkNorm n1 d1 h1).num * ((mkNorm n2 d2 h2).den : Int)) * ((d1 : Int) * (d2 : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = ((mkNorm n2 d2 h2).num * ((mkNorm n1 d1 h1).den : Int)) * ((d1 : Int) * (d2 : Int)) := by
              rw [heq]
        _ = ((mkNorm n2 d2 h2).num * (d2 : Int)) * ((d1 : Int) * ((mkNorm n1 d1 h1).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (n2 * ((mkNorm n2 d2 h2).den : Int)) * ((d1 : Int) * ((mkNorm n1 d1 h1).den : Int)) := by
              rw [hc2]
        _ = (n2 * (d1 : Int)) * (((mkNorm n1 d1 h1).den : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero hq1 hq2) hmul
  · intro heq
    have hmul : ((mkNorm n1 d1 h1).num * ((mkNorm n2 d2 h2).den : Int)) * ((d1 : Int) * (d2 : Int)) =
                ((mkNorm n2 d2 h2).num * ((mkNorm n1 d1 h1).den : Int)) * ((d1 : Int) * (d2 : Int)) := by
      calc
        ((mkNorm n1 d1 h1).num * ((mkNorm n2 d2 h2).den : Int)) * ((d1 : Int) * (d2 : Int))
          = ((mkNorm n1 d1 h1).num * (d1 : Int)) * ((d2 : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (n1 * ((mkNorm n1 d1 h1).den : Int)) * ((d2 : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              rw [hc1]
        _ = (n1 * (d2 : Int)) * (((mkNorm n1 d1 h1).den : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = (n2 * (d1 : Int)) * (((mkNorm n1 d1 h1).den : Int) * ((mkNorm n2 d2 h2).den : Int)) := by
              rw [heq]
        _ = (n2 * ((mkNorm n2 d2 h2).den : Int)) * ((d1 : Int) * ((mkNorm n1 d1 h1).den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = ((mkNorm n2 d2 h2).num * (d2 : Int)) * ((d1 : Int) * ((mkNorm n1 d1 h1).den : Int)) := by
              rw [← hc2]
        _ = ((mkNorm n2 d2 h2).num * ((mkNorm n1 d1 h1).den : Int)) * ((d1 : Int) * (d2 : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero hd1 hd2) hmul

/-- Embedding of integers into `Q`. -/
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

theorem mkNorm_self (a : Q) : mkNorm a.num a.den a.den_pos = a := by
  rw [eq_iff]
  exact mkNorm_cross a.num a.den a.den_pos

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
          ((a.den : Int) * (b.den : Int) * ((b + c).den : Int) * ((a + (b + c)).den : Int)) := by
            rw [h3]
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
          ((b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((a + b + c).den : Int)) := by
            rw [h4]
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

theorem add_zero (a : Q) : a + 0 = a := by
  rw [add_comm, zero_add]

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

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Q) : -(-a) = a := by
  apply Q.ext
  · simp [neg_num]
  · rfl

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

theorem mul_one (a : Q) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  rw [eq_iff]
  have hc := mul_cross 0 a
  simp only [zero_num, zero_den, Int.natCast_one, Int.zero_mul, Int.one_mul, Int.mul_one] at hc ⊢
  have hne : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  cases Int.mul_eq_zero.mp hc with
  | inl h => exact h
  | inr h => exact absurd h hne

theorem mul_zero (a : Q) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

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
  have h : (-a) * b + a * b = 0 := by
    rw [← right_distrib, neg_add_cancel, zero_mul]
  calc
    (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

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

theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) := by
  apply Q.ext <;> rfl

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have := congrArg Q.num h
  simpa [ofInt_num] using this

theorem num_eq_zero_iff (a : Q) : a.num = 0 ↔ a = 0 := by
  rw [eq_iff]
  simp [zero_num, zero_den]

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

/-! ### Exact Linear Order, `max`, `min`, `abs`, and Dyadic Powers `pow2` on `Q` -/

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
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  exact Int.le_of_mul_le_mul_right h3 hb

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
          (((a + c).den : Int) * ((b + c).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
  have hR : (b + c).num * ((a + c).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int) * (c.den : Int) + c.num * (a.den : Int) * (b.den : Int)) *
      (((a + c).den : Int) * ((b + c).den : Int)) := by
    calc
      (b + c).num * ((a + c).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int))
        = ((b + c).num * ((b.den : Int) * (c.den : Int))) * ((a.den : Int) * ((a + c).den : Int)) := by ac_rfl
      _ = ((b.num * (c.den : Int) + c.num * (b.den : Int)) * ((b + c).den : Int)) *
          ((a.den : Int) * ((a + c).den : Int)) := by rw [hbc]
      _ = (b.num * (a.den : Int) * (c.den : Int) + c.num * (a.den : Int) * (b.den : Int)) *
          (((a + c).den : Int) * ((b + c).den : Int)) := by
            simp only [Int.add_mul]; ac_rfl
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

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  have hL : (-a) + a + (-b) = -b := by rw [neg_add_cancel, zero_add]
  have hR : (-a) + b + (-b) = -a := by rw [add_assoc, add_neg_cancel, add_zero]
  rwa [hL, hR] at h1

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg_cancel] at h1
    exact h1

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
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h3

theorem nonneg_iff_num (a : Q) : 0 ≤ a ↔ 0 ≤ a.num := by
  show (0 : Q).num * (a.den : Int) ≤ a.num * ((0 : Q).den : Int) ↔ 0 ≤ a.num
  simp [zero_num, zero_den]

theorem pos_iff_num (a : Q) : 0 < a ↔ 0 < a.num := by
  show (0 : Q).num * (a.den : Int) < a.num * ((0 : Q).den : Int) ↔ 0 < a.num
  simp [zero_num, zero_den]

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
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
  have hcnum : 0 ≤ c.num := (nonneg_iff_num c).mp hc
  have hden_nn : (0 : Int) ≤ ((c * a).den : Int) * ((c * b).den : Int) := by
    have := Nat.mul_pos (c * a).den_pos (c * b).den_pos
    rw [← Int.natCast_mul]; omega
  exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h hcnum) hden_nn

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 := mul_cross a b
  have ha' : 0 < a.num := (pos_iff_num a).mp ha
  have hb' : 0 < b.num := (pos_iff_num b).mp hb
  rw [pos_iff_num]
  have hprod : 0 < (a.num * b.num) * ((a * b).den : Int) :=
    Int.mul_pos (Int.mul_pos ha' hb') (by have := (a * b).den_pos; omega)
  rw [← h1] at hprod
  have hden : 0 < (a.den : Int) * (b.den : Int) := by
    have := Nat.mul_pos a.den_pos b.den_pos
    rw [← Int.natCast_mul]; omega
  by_cases hle : (a * b).num ≤ 0
  · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hden)
    omega
  · omega

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos] at h ⊢
  rw [← mul_sub]
  exact mul_pos hc h

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  have hne : a ≠ 0 := (ne_of_lt ha).symm
  have h1 : a * inv a = 1 := mul_inv_cancel hne
  by_cases h : 0 < inv a
  · exact h
  · have hle : inv a ≤ 0 := not_lt.mp h
    have h2 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [h1, mul_zero] at h2
    have hbad : (1 : Int) ≤ 0 := by simpa [LE.le, le, one_num, one_den, zero_num, zero_den] using h2
    omega

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem ofInt_le_iff (a b : Int) : ofInt a ≤ ofInt b ↔ a ≤ b := by
  show a * (1 : Int) ≤ b * (1 : Int) ↔ a ≤ b; omega

theorem ofInt_lt_iff (a b : Int) : ofInt a < ofInt b ↔ a < b := by
  show a * (1 : Int) < b * (1 : Int) ↔ a < b; omega

/-- Maximum on `Q`. -/
def qmax (a b : Q) : Q := if a ≤ b then b else a

/-- Minimum on `Q`. -/
def qmin (a b : Q) : Q := if a ≤ b then a else b

/-- Absolute value on `Q`. -/
def qabs (a : Q) : Q := if 0 ≤ a then a else -a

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

theorem qmax_comm (a b : Q) : qmax a b = qmax b a := by
  apply le_antisymm
  · exact qmax_le (le_qmax_right b a) (le_qmax_left b a)
  · exact qmax_le (le_qmax_right a b) (le_qmax_left a b)

theorem qmax_assoc (a b c : Q) : qmax (qmax a b) c = qmax a (qmax b c) := by
  apply le_antisymm
  · exact qmax_le (qmax_le (le_qmax_left _ _) (le_trans (le_qmax_left _ _) (le_qmax_right _ _)))
                  (le_trans (le_qmax_right _ _) (le_qmax_right _ _))
  · exact qmax_le (le_trans (le_qmax_left _ _) (le_qmax_left _ _))
                  (qmax_le (le_trans (le_qmax_right _ _) (le_qmax_left _ _)) (le_qmax_right _ _))

theorem qmax_idem (a : Q) : qmax a a = a := by
  unfold qmax; simp [le_refl]

theorem add_qmax_left (a b c : Q) : a + qmax b c = qmax (a + b) (a + c) := by
  unfold qmax
  by_cases h : b ≤ c
  · have h' : a + b ≤ a + c := add_le_add_left h a
    simp [h, h']
  · have hlt : c < b := not_le.mp h
    have h' : ¬ (a + b ≤ a + c) := by
      rw [not_le]; exact add_lt_add_left hlt a
    simp [h, h']

theorem add_qmax_right (a b c : Q) : qmax a b + c = qmax (a + c) (b + c) := by
  rw [add_comm, add_qmax_left, add_comm c a, add_comm c b]

theorem qmax_le_qmax {a b c d : Q} (h1 : a ≤ c) (h2 : b ≤ d) : qmax a b ≤ qmax c d :=
  qmax_le (le_trans h1 (le_qmax_left c d)) (le_trans h2 (le_qmax_right c d))

theorem qmin_le_left (a b : Q) : qmin a b ≤ a := by
  unfold qmin; split
  · exact le_refl a
  · exact le_of_lt (not_le.mp ‹_›)

theorem qmin_le_right (a b : Q) : qmin a b ≤ b := by
  unfold qmin; split
  · assumption
  · exact le_refl b

theorem le_qmin {a b c : Q} (ha : c ≤ a) (hb : c ≤ b) : c ≤ qmin a b := by
  unfold qmin; split <;> assumption

theorem qmin_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < qmin a b := by
  unfold qmin; split <;> assumption

theorem qmax_eq_left {a b : Q} (h : b ≤ a) : qmax a b = a :=
  le_antisymm (qmax_le (le_refl a) h) (le_qmax_left a b)

theorem qmax_eq_right {a b : Q} (h : a ≤ b) : qmax a b = b :=
  le_antisymm (qmax_le h (le_refl b)) (le_qmax_right a b)

theorem mul_qmax_of_nonneg {k a b : Q} (hk : 0 ≤ k) : k * qmax a b = qmax (k * a) (k * b) := by
  by_cases h : a ≤ b
  · rw [qmax_eq_right h, qmax_eq_right (mul_le_mul_of_nonneg_left h hk)]
  · have h' : b ≤ a := le_of_lt (not_le.mp h)
    rw [qmax_eq_left h', qmax_eq_left (mul_le_mul_of_nonneg_left h' hk)]

/-! ### Exact Dyadic Powers `2^e` in `Q` -/

private theorem nat_pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Exact dyadic power `2^e ∈ Q` for any integer exponent `e : Int`. -/
def pow2 (e : Int) : Q :=
  if 0 ≤ e then ofInt ((2 ^ e.toNat : Nat) : Int)
  else mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)

theorem pow2_zero : pow2 0 = 1 := rfl

theorem pow2_one : pow2 1 = ofInt 2 := rfl

theorem pow2_pos (e : Int) : 0 < pow2 e := by
  unfold pow2
  split
  · rw [pos_iff_num, ofInt_num]
    have := nat_pow2_pos e.toNat; omega
  · rw [pos_iff_num]
    have hc := mkNorm_cross 1 (2 ^ (-e).toNat) (nat_pow2_pos _)
    have hd1 : (0 : Int) < ((2 ^ (-e).toNat : Nat) : Int) := by
      have := nat_pow2_pos (-e).toNat; omega
    have hd2 : (0 : Int) < ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den : Int) := by
      have := (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den_pos; omega
    have hr : 0 < (1 : Int) * ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den : Int) := by omega
    rw [← hc] at hr
    by_cases hle : (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).num ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1); omega
    · omega

theorem pow2_ne_zero (e : Int) : pow2 e ≠ 0 := (ne_of_lt (pow2_pos e)).symm

private theorem pow2_nat_succ (n : Nat) :
    ofInt ((2 ^ (n + 1) : Nat) : Int) = ofInt ((2 ^ n : Nat) : Int) * ofInt 2 := by
  rw [Nat.pow_succ, Int.natCast_mul, ofInt_mul]; rfl

theorem pow2_succ (e : Int) : pow2 (e + 1) = pow2 e * ofInt 2 := by
  unfold pow2
  by_cases h0 : 0 ≤ e
  · have h1 : 0 ≤ e + 1 := by omega
    rw [if_pos h1, if_pos h0]
    have ht : (e + 1).toNat = e.toNat + 1 := by omega
    rw [ht, pow2_nat_succ]
  · by_cases h1 : 0 ≤ e + 1
    · have he : e = -1 := by omega
      subst he
      rw [if_pos h1, if_neg h0]
      change ofInt 1 = mkNorm 1 2 (nat_pow2_pos 1) * ofInt 2
      rw [eq_iff]
      have hmul := mul_cross (mkNorm 1 2 (nat_pow2_pos 1)) (ofInt 2)
      have hc := mkNorm_cross 1 2 (nat_pow2_pos 1)
      simp only [ofInt_num, ofInt_den, Int.natCast_one, Int.mul_one, Int.one_mul] at hmul hc ⊢
      apply int_mul_cancel_pos (mkNorm 1 2 (nat_pow2_pos 1)).den_pos
      calc
        ((mkNorm 1 2 (nat_pow2_pos 1) * ofInt 2).den : Int) *
            ((mkNorm 1 2 (nat_pow2_pos 1)).den : Int)
          = ((mkNorm 1 2 (nat_pow2_pos 1)).num * 2) *
            ((mkNorm 1 2 (nat_pow2_pos 1) * ofInt 2).den : Int) := by
              rw [← hc]; ac_rfl
        _ = (mkNorm 1 2 (nat_pow2_pos 1) * ofInt 2).num *
            ((mkNorm 1 2 (nat_pow2_pos 1)).den : Int) := by rw [← hmul]
    · rw [if_neg h1, if_neg h0]
      rw [eq_iff]
      have ht : (-e).toNat = (-(e + 1)).toNat + 1 := by omega
      have hc1 := mkNorm_cross 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)
      have hc2 := mkNorm_cross 1 (2 ^ (-e).toNat) (nat_pow2_pos _)
      have hmul := mul_cross (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)) (ofInt 2)
      simp only [ofInt_num, ofInt_den, Int.natCast_one, Int.mul_one, Int.one_mul] at hc1 hc2 hmul ⊢
      have hpow : ((2 ^ (-e).toNat : Nat) : Int) =
                  ((2 ^ (-(e + 1)).toNat : Nat) : Int) * 2 := by
        rw [ht, Nat.pow_succ, Int.natCast_mul]; rfl
      have hpos : 0 < 2 ^ (-(e + 1)).toNat * (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den :=
        Nat.mul_pos (nat_pow2_pos _) (mkNorm _ _ _).den_pos
      apply int_mul_cancel_pos hpos
      rw [Int.natCast_mul]
      calc
        (mkNorm 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)).num *
            ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _) * ofInt 2).den : Int) *
            (((2 ^ (-(e + 1)).toNat : Nat) : Int) * ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den : Int))
          = ((mkNorm 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)).num * ((2 ^ (-(e + 1)).toNat : Nat) : Int)) *
            (((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den : Int) *
             ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _) * ofInt 2).den : Int)) := by ac_rfl
        _ = ((mkNorm 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)).den : Int) *
            (((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).num * ((2 ^ (-e).toNat : Nat) : Int)) *
             ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _) * ofInt 2).den : Int)) := by
              rw [hc1, hc2]
        _ = ((mkNorm 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)).den : Int) *
            ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).num * 2 *
             ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _) * ofInt 2).den : Int)) *
            ((2 ^ (-(e + 1)).toNat : Nat) : Int) := by
              rw [hpow]; ac_rfl
        _ = ((mkNorm 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)).den : Int) *
            ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _) * ofInt 2).num *
             ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den : Int)) *
            ((2 ^ (-(e + 1)).toNat : Nat) : Int) := by rw [← hmul]
        _ = (mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _) * ofInt 2).num *
            ((mkNorm 1 (2 ^ (-(e + 1)).toNat) (nat_pow2_pos _)).den : Int) *
            (((2 ^ (-(e + 1)).toNat : Nat) : Int) * ((mkNorm 1 (2 ^ (-e).toNat) (nat_pow2_pos _)).den : Int)) := by ac_rfl

theorem pow2_pred (e : Int) : pow2 (e - 1) * ofInt 2 = pow2 e := by
  have h := pow2_succ (e - 1)
  have he : e - 1 + 1 = e := by omega
  rw [he] at h
  exact h.symm

theorem pow2_add_nat (a : Int) (n : Nat) : pow2 (a + (n : Int)) = pow2 a * pow2 (n : Int) := by
  induction n with
  | zero =>
    rw [Int.natCast_zero, Int.add_zero, pow2_zero, mul_one]
  | succ k ih =>
    have h1 : a + ((k + 1 : Nat) : Int) = (a + (k : Int)) + 1 := by omega
    have h2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, pow2_succ, ih, h2, pow2_succ, mul_assoc]

theorem pow2_sub_nat (a : Int) (n : Nat) : pow2 (a - (n : Int)) * pow2 (n : Int) = pow2 a := by
  have h := pow2_add_nat (a - (n : Int)) n
  have he : a - (n : Int) + (n : Int) = a := by omega
  rw [he] at h
  exact h.symm

theorem pow2_neg_mul (e : Int) : pow2 (-e) * pow2 e = 1 := by
  cases e with
  | ofNat n =>
    have h := pow2_sub_nat 0 n
    have h0 : (0 : Int) - (n : Int) = -(n : Int) := by omega
    rw [h0, pow2_zero] at h
    exact h
  | negSucc n =>
    have hpos : -(Int.negSucc n) = ((n + 1 : Nat) : Int) := by omega
    have h1 := pow2_sub_nat 0 (n + 1)
    have h2 : (0 : Int) - ((n + 1 : Nat) : Int) = Int.negSucc n := by omega
    rw [h2, pow2_zero] at h1
    rw [hpos, mul_comm]
    exact h1

theorem pow2_mul_neg (e : Int) : pow2 e * pow2 (-e) = 1 := by
  rw [mul_comm]; exact pow2_neg_mul e

theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b := by
  cases b with
  | ofNat n => exact pow2_add_nat a n
  | negSucc n =>
    have hb : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    have h1 : pow2 (a + Int.negSucc n) * pow2 ((n + 1 : Nat) : Int) = pow2 a := by
      have h := pow2_sub_nat a (n + 1)
      have he : a - ((n + 1 : Nat) : Int) = a + Int.negSucc n := by omega
      rwa [he] at h
    calc
      pow2 (a + Int.negSucc n)
        = pow2 (a + Int.negSucc n) * 1 := (mul_one _).symm
      _ = pow2 (a + Int.negSucc n) * (pow2 ((n + 1 : Nat) : Int) * pow2 (-((n + 1 : Nat) : Int))) := by
            rw [pow2_mul_neg]
      _ = (pow2 (a + Int.negSucc n) * pow2 ((n + 1 : Nat) : Int)) * pow2 (Int.negSucc n) := by
            rw [← mul_assoc, ← hb]
      _ = pow2 a * pow2 (Int.negSucc n) := by rw [h1]

theorem pow2_strictMono {a b : Int} (h : a < b) : pow2 a < pow2 b := by
  have h1 : (1 : Q) < pow2 (b - a) := by
    unfold pow2
    have hnn : 0 ≤ b - a := by omega
    rw [if_pos hnn]
    rw [show (1 : Q) = ofInt 1 from rfl, ofInt_lt_iff]
    have hpow : 1 < 2 ^ (b - a).toNat := by
      cases hk : (b - a).toNat with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ]
        have := nat_pow2_pos k; omega
    omega
  have hmul : pow2 a * 1 < pow2 a * pow2 (b - a) := mul_lt_mul_of_pos_left h1 (pow2_pos a)
  rw [mul_one, ← pow2_add] at hmul
  have heq : a + (b - a) = b := by omega
  rwa [heq] at hmul

theorem pow2_inj {a b : Int} (h : pow2 a = pow2 b) : a = b := by
  by_cases hlt : a < b
  · exact absurd h (ne_of_lt (pow2_strictMono hlt))
  · by_cases hgt : b < a
    · exact absurd h.symm (ne_of_lt (pow2_strictMono hgt))
    · omega

theorem pow2_of_nonneg {e : Int} (he : 0 ≤ e) : pow2 e = ofInt ((2 ^ e.toNat : Nat) : Int) := by
  unfold pow2; rw [if_pos he]

end Q

/-! ### Exact Max-Plus Tropical Semiring `Trop = (Q ∪ {-∞}, max, +)` -/

/-- The exact max-plus tropical semiring `(Q ∪ {-∞}, ⊕ = max, ⊙ = +)`.
    Contains both `(Int ∪ {-∞}, max, +)` and `(Dyadic ∪ {-∞}, max, +)` as exact sub-semirings. -/
inductive Trop where
  | negInf : Trop
  | fin    : Q → Trop
  deriving DecidableEq

namespace Trop

/-- Tropical additive identity `0_trop = -∞`. -/
def tZero : Trop := Trop.negInf

/-- Tropical multiplicative identity `1_trop = 0`. -/
def tOne : Trop := Trop.fin 0

/-- Tropical addition `a ⊕ b = max(a, b)`. -/
def tAdd : Trop → Trop → Trop
  | .negInf, b => b
  | a, .negInf => a
  | .fin x, .fin y => .fin (Q.qmax x y)

/-- Tropical multiplication `a ⊙ b = a + b`. -/
def tMul : Trop → Trop → Trop
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .fin x, .fin y => .fin (x + y)

/-- Tropical order `a ≤_trop b` (`-∞ ≤ x` for all `x`). -/
def tLe : Trop → Trop → Prop
  | .negInf, _ => True
  | .fin _, .negInf => False
  | .fin x, .fin y => x ≤ y

/-- Integer embedding into the tropical semiring. -/
def ofInt (k : Int) : Trop := .fin (Q.ofInt k)

/-- Tropical power `u^{⊙ k} = k · u` for finite `u ∈ Q` and integer exponent `k ∈ Int`. -/
def tPow (u : Q) (k : Int) : Trop := .fin (Q.ofInt k * u)

theorem tAdd_comm (a b : Trop) : tAdd a b = tAdd b a := by
  cases a <;> cases b <;> simp [tAdd, Q.qmax_comm]

theorem tAdd_assoc (a b c : Trop) : tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [tAdd, Q.qmax_assoc]

theorem tAdd_zero_left (a : Trop) : tAdd tZero a = a := by
  cases a <;> rfl

theorem tAdd_zero_right (a : Trop) : tAdd a tZero = a := by
  cases a <;> rfl

theorem tAdd_idem (a : Trop) : tAdd a a = a := by
  cases a <;> simp [tAdd, Q.qmax_idem]

theorem tMul_comm (a b : Trop) : tMul a b = tMul b a := by
  cases a <;> cases b <;> simp [tMul, Q.add_comm]

theorem tMul_assoc (a b c : Trop) : tMul (tMul a b) c = tMul a (tMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [tMul, Q.add_assoc]

theorem tMul_one_left (a : Trop) : tMul tOne a = a := by
  cases a <;> simp [tMul, tOne, Q.zero_add]

theorem tMul_one_right (a : Trop) : tMul a tOne = a := by
  cases a <;> simp [tMul, tOne, Q.add_zero]

theorem tMul_zero_left (a : Trop) : tMul tZero a = tZero := by
  cases a <;> rfl

theorem tMul_zero_right (a : Trop) : tMul a tZero = tZero := by
  cases a <;> rfl

/-- Tropical left distributivity: `a + max(b, c) = max(a + b, a + c)`. -/
theorem tMul_tAdd_distrib_left (a b c : Trop) :
    tMul a (tAdd b c) = tAdd (tMul a b) (tMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [tMul, tAdd, Q.add_qmax_left]

/-- Tropical right distributivity: `max(a, b) + c = max(a + c, b + c)`. -/
theorem tMul_tAdd_distrib_right (a b c : Trop) :
    tMul (tAdd a b) c = tAdd (tMul a c) (tMul b c) := by
  rw [tMul_comm, tMul_tAdd_distrib_left, tMul_comm c a, tMul_comm c b]

/-- Complete packaged commutative idempotent tropical semiring law bundle. -/
theorem tropical_semiring_laws (a b c : Trop) :
    tAdd a b = tAdd b a ∧
    tAdd (tAdd a b) c = tAdd a (tAdd b c) ∧
    tAdd tZero a = a ∧
    tAdd a a = a ∧
    tMul a b = tMul b a ∧
    tMul (tMul a b) c = tMul a (tMul b c) ∧
    tMul tOne a = a ∧
    tMul tZero a = tZero ∧
    tMul a (tAdd b c) = tAdd (tMul a b) (tMul a c) ∧
    tMul (tAdd a b) c = tAdd (tMul a c) (tMul b c) :=
  ⟨tAdd_comm a b, tAdd_assoc a b c, tAdd_zero_left a, tAdd_idem a,
   tMul_comm a b, tMul_assoc a b c, tMul_one_left a, tMul_zero_left a,
   tMul_tAdd_distrib_left a b c, tMul_tAdd_distrib_right a b c⟩

theorem tAdd_le_compat {a b c d : Trop} (h1 : tLe a c) (h2 : tLe b d) :
    tLe (tAdd a b) (tAdd c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [tAdd, tLe] at h1 h2 ⊢
  · exact h2
  · exact Q.le_trans h2 (Q.le_qmax_right _ _)
  · exact h1
  · exact Q.le_trans h1 (Q.le_qmax_left _ _)
  · exact Q.qmax_le_qmax h1 h2

theorem tMul_le_compat {a b c d : Trop} (h1 : tLe a c) (h2 : tLe b d) :
    tLe (tMul a b) (tMul c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [tMul, tLe] at h1 h2 ⊢
  exact Q.add_le_add h1 h2

theorem ofInt_tMul (a b : Int) : tMul (ofInt a) (ofInt b) = ofInt (a + b) := by
  simp [ofInt, tMul, Q.ofInt_add]

theorem ofInt_tAdd (a b : Int) : tAdd (ofInt a) (ofInt b) = ofInt (max a b) := by
  simp only [ofInt, tAdd, Trop.fin.injEq]
  unfold Q.qmax
  by_cases h : a ≤ b
  · have hq : Q.ofInt a ≤ Q.ofInt b := (Q.ofInt_le_iff a b).mpr h
    rw [if_pos hq, Int.max_eq_right h]
  · have hq : ¬ (Q.ofInt a ≤ Q.ofInt b) := fun h' => h ((Q.ofInt_le_iff a b).mp h')
    rw [if_neg hq, Int.max_eq_left (by omega)]

theorem tPow_add (u : Q) (k1 k2 : Int) :
    tMul (tPow u k1) (tPow u k2) = tPow u (k1 + k2) := by
  simp [tPow, tMul, Q.ofInt_add, Q.right_distrib]

end Trop

/-! ## Part 2: 1D Tropical Polynomials `TropPoly`, Tropical Rationals `TropRat` & Exact Derivatives -/

/-- A 1D tropical monomial `c ⊙ u^{⊙ k}`, evaluating to the affine function `k · u + c`. -/
structure TropTerm where
  slope : Int
  const : Q
  deriving DecidableEq

/-- Evaluate a tropical term `k · u + c` at `u ∈ Q`. -/
def evalTerm (t : TropTerm) (u : Q) : Q :=
  Q.ofInt t.slope * u + t.const

/-- Evaluate a tropical term directly in the tropical semiring `Trop`. -/
def evalTermTrop (t : TropTerm) (u : Q) : Trop :=
  Trop.tMul (.fin t.const) (Trop.tPow u t.slope)

theorem evalTermTrop_eq (t : TropTerm) (u : Q) :
    evalTermTrop t u = .fin (evalTerm t u) := by
  simp [evalTermTrop, evalTerm, Trop.tMul, Trop.tPow, Q.add_comm]

/-- Evaluate a finite list of tropical terms in `Trop` (`[] ↦ -∞`). -/
def evalListTrop : List TropTerm → Q → Trop
  | [], _ => Trop.tZero
  | t :: ts, u => Trop.tAdd (evalTermTrop t u) (evalListTrop ts u)

/-- Evaluate a nonempty list of tropical terms as `max_{t ∈ head :: tail} (t.slope · u + t.const)`. -/
def evalNE : TropTerm → List TropTerm → Q → Q
  | t, [], u => evalTerm t u
  | t, t' :: ts, u => Q.qmax (evalTerm t u) (evalNE t' ts u)

/-- A 1D Tropical Polynomial: a nonempty finite list of linear terms `k_i · u + c_i`,
    evaluated as `max_i (k_i · u + c_i)`. -/
structure TropPoly where
  head : TropTerm
  tail : List TropTerm
  deriving DecidableEq

/-- All terms of a `TropPoly` as a nonempty list. -/
def TropPoly.toList (p : TropPoly) : List TropTerm := p.head :: p.tail

/-- Evaluate a 1D tropical polynomial `τ(u) = max_i (k_i · u + c_i)`. -/
def evalPoly (p : TropPoly) (u : Q) : Q :=
  evalNE p.head p.tail u

theorem evalListTrop_eq_fin (t : TropTerm) (ts : List TropTerm) (u : Q) :
    evalListTrop (t :: ts) u = .fin (evalNE t ts u) := by
  induction ts generalizing t with
  | nil => simp [evalListTrop, evalNE, evalTermTrop_eq, Trop.tAdd_zero_right]
  | cons t' rest ih =>
    rw [evalListTrop, evalTermTrop_eq, ih t']
    rfl

theorem evalPoly_eq_trop (p : TropPoly) (u : Q) :
    evalListTrop p.toList u = .fin (evalPoly p u) :=
  evalListTrop_eq_fin p.head p.tail u

theorem evalTerm_le_evalNE {t : TropTerm} {h : TropTerm} {ts : List TropTerm} {u : Q}
    (hmem : t ∈ h :: ts) : evalTerm t u ≤ evalNE h ts u := by
  induction ts generalizing h with
  | nil =>
    simp only [List.mem_singleton] at hmem
    subst hmem; exact Q.le_refl _
  | cons h' rest ih =>
    cases hmem with
    | head => exact Q.le_qmax_left _ _
    | tail _ hmem' => exact Q.le_trans (ih hmem') (Q.le_qmax_right _ _)

theorem evalNE_le_iff (h : TropTerm) (ts : List TropTerm) (u y : Q) :
    evalNE h ts u ≤ y ↔ ∀ t ∈ h :: ts, evalTerm t u ≤ y := by
  constructor
  · intro hle t hmem
    exact Q.le_trans (evalTerm_le_evalNE hmem) hle
  · intro hall
    induction ts generalizing h with
    | nil => exact hall h (List.Mem.head _)
    | cons h' rest ih =>
      exact Q.qmax_le (hall h (List.Mem.head _))
        (ih h' (fun t ht => hall t (List.Mem.tail _ ht)))

theorem exists_evalNE_eq (h : TropTerm) (ts : List TropTerm) (u : Q) :
    ∃ t ∈ h :: ts, evalTerm t u = evalNE h ts u := by
  induction ts generalizing h with
  | nil => exact ⟨h, List.Mem.head _, rfl⟩
  | cons h' rest ih =>
    simp only [evalNE]
    rcases ih h' with ⟨t, ht, hteq⟩
    by_cases hle : evalTerm h u ≤ evalNE h' rest u
    · refine ⟨t, List.Mem.tail _ ht, ?_⟩
      rw [Q.qmax_eq_right hle, hteq]
    · refine ⟨h, List.Mem.head _, ?_⟩
      rw [Q.qmax_eq_left (Q.le_of_lt (Q.not_le.mp hle))]

theorem evalTerm_le_evalPoly {p : TropPoly} {t : TropTerm} (ht : t ∈ p.toList) (u : Q) :
    evalTerm t u ≤ evalPoly p u :=
  evalTerm_le_evalNE ht

theorem evalPoly_le_iff (p : TropPoly) (u y : Q) :
    evalPoly p u ≤ y ↔ ∀ t ∈ p.toList, evalTerm t u ≤ y :=
  evalNE_le_iff p.head p.tail u y

theorem exists_active_term (p : TropPoly) (u : Q) :
    ∃ t ∈ p.toList, evalTerm t u = evalPoly p u :=
  exists_evalNE_eq p.head p.tail u

/-- Tropical addition of two tropical polynomials: `(τ₁ ⊕ τ₂)(u) = max(τ₁(u), τ₂(u))`. -/
def TropPoly.tAdd (p q : TropPoly) : TropPoly :=
  ⟨p.head, p.tail ++ q.toList⟩

/-- Tropical multiplication (Minkowski term sum) of two tropical polynomials:
    `(τ₁ ⊙ τ₂)(u) = τ₁(u) + τ₂(u)`. -/
def TropTerm.tMul (a b : TropTerm) : TropTerm :=
  ⟨a.slope + b.slope, a.const + b.const⟩

theorem evalTerm_tMul (a b : TropTerm) (u : Q) :
    evalTerm (a.tMul b) u = evalTerm a u + evalTerm b u := by
  simp only [TropTerm.tMul, evalTerm, Q.ofInt_add, Q.right_distrib]
  calc
    Q.ofInt a.slope * u + Q.ofInt b.slope * u + (a.const + b.const)
      = Q.ofInt a.slope * u + (Q.ofInt b.slope * u + (a.const + b.const)) := Q.add_assoc _ _ _
    _ = Q.ofInt a.slope * u + ((Q.ofInt b.slope * u + a.const) + b.const) := by
          rw [← Q.add_assoc (Q.ofInt b.slope * u)]
    _ = Q.ofInt a.slope * u + ((a.const + Q.ofInt b.slope * u) + b.const) := by
          rw [Q.add_comm (Q.ofInt b.slope * u) a.const]
    _ = Q.ofInt a.slope * u + (a.const + (Q.ofInt b.slope * u + b.const)) := by
          rw [Q.add_assoc a.const]
    _ = (Q.ofInt a.slope * u + a.const) + (Q.ofInt b.slope * u + b.const) :=
          (Q.add_assoc _ _ _).symm

/-- Scale a list of terms by a single term via tropical multiplication. -/
def scaleTermList (a : TropTerm) (ts : List TropTerm) : List TropTerm :=
  ts.map (TropTerm.tMul a)

/-- Pairwise Minkowski sum of two lists of terms. -/
def minkowskiTermList : List TropTerm → List TropTerm → List TropTerm
  | [], _ => []
  | a :: as, bs => scaleTermList a bs ++ minkowskiTermList as bs

/-- Tropical product of two tropical polynomials `p ⊙ q`. -/
def TropPoly.tMul (p q : TropPoly) : TropPoly :=
  ⟨p.head.tMul q.head,
   scaleTermList p.head q.tail ++ minkowskiTermList p.tail q.toList⟩

theorem mem_minkowskiTermList {t : TropTerm} {as bs : List TropTerm} :
    t ∈ minkowskiTermList as bs ↔ ∃ a ∈ as, ∃ b ∈ bs, t = a.tMul b := by
  induction as with
  | nil => simp [minkowskiTermList]
  | cons a rest ih =>
    simp only [minkowskiTermList, scaleTermList, List.mem_append, List.mem_map, ih,
      List.mem_cons]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨a', ha', b, hb, rfl⟩)
      · exact ⟨a, Or.inl rfl, b, hb, rfl⟩
      · exact ⟨a', Or.inr ha', b, hb, rfl⟩
    · rintro ⟨a', rfl | ha', b, hb, rfl⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨a', ha', b, hb, rfl⟩

theorem mem_tMul_toList {t : TropTerm} {p q : TropPoly} :
    t ∈ (p.tMul q).toList ↔ ∃ a ∈ p.toList, ∃ b ∈ q.toList, t = a.tMul b := by
  have heq : (p.tMul q).toList = minkowskiTermList p.toList q.toList := by
    simp [TropPoly.tMul, TropPoly.toList, minkowskiTermList, scaleTermList]
  rw [heq]
  exact mem_minkowskiTermList

theorem evalPoly_tAdd (p q : TropPoly) (u : Q) :
    evalPoly (p.tAdd q) u = Q.qmax (evalPoly p u) (evalPoly q u) := by
  apply Q.le_antisymm
  · rw [evalPoly_le_iff]
    intro t ht
    have hmem : t ∈ p.toList ∨ t ∈ q.toList := by
      simp only [TropPoly.tAdd, TropPoly.toList, List.mem_cons, List.mem_append] at ht ⊢
      rcases ht with rfl | ht' | ht'
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ht')
      · exact Or.inr ht'
    rcases hmem with hp | hq
    · exact Q.le_trans (evalTerm_le_evalPoly hp u) (Q.le_qmax_left _ _)
    · exact Q.le_trans (evalTerm_le_evalPoly hq u) (Q.le_qmax_right _ _)
  · apply Q.qmax_le
    · rw [evalPoly_le_iff]
      intro t ht
      apply evalTerm_le_evalPoly
      simp only [TropPoly.tAdd, TropPoly.toList, List.mem_cons, List.mem_append] at ht ⊢
      rcases ht with rfl | ht'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ht')
    · rw [evalPoly_le_iff]
      intro t ht
      apply evalTerm_le_evalPoly
      change t ∈ p.head :: (p.tail ++ q.toList)
      exact List.Mem.tail _ (List.mem_append_right _ ht)

/-- Pointwise evaluation of tropical product `(p ⊙ q)(u) = p(u) + q(u)`. -/
theorem evalPoly_tMul (p q : TropPoly) (u : Q) :
    evalPoly (p.tMul q) u = evalPoly p u + evalPoly q u := by
  apply Q.le_antisymm
  · rw [evalPoly_le_iff]
    intro t ht
    rcases mem_tMul_toList.mp ht with ⟨a, ha, b, hb, rfl⟩
    rw [evalTerm_tMul]
    exact Q.add_le_add (evalTerm_le_evalPoly ha u) (evalTerm_le_evalPoly hb u)
  · rcases exists_active_term p u with ⟨a, ha, haeq⟩
    rcases exists_active_term q u with ⟨b, hb, hbeq⟩
    rw [← haeq, ← hbeq, ← evalTerm_tMul]
    exact evalTerm_le_evalPoly (mem_tMul_toList.mpr ⟨a, ha, b, hb, rfl⟩) u

/-- A 1D Tropical Rational Function `r = (num, den)` representing `τ_+(u) - τ_-(u)`. -/
structure TropRat where
  num : TropPoly
  den : TropPoly
  deriving DecidableEq

/-- Evaluate a tropical rational function `r(u) = τ_+(u) - τ_-(u)`. -/
def evalRat (r : TropRat) (u : Q) : Q :=
  evalPoly r.num u - evalPoly r.den u

/-- Pointwise addition of tropical rational functions `(τ₁₊ - τ₁₋) + (τ₂₊ - τ₂₋) = (τ₁₊ ⊙ τ₂₊) - (τ₁₋ ⊙ τ₂₋)`. -/
def TropRat.add (r1 r2 : TropRat) : TropRat :=
  ⟨r1.num.tMul r2.num, r1.den.tMul r2.den⟩

/-- Pointwise negation of a tropical rational function `-(τ_+ - τ_-) = τ_- - τ_+`. -/
def TropRat.neg (r : TropRat) : TropRat :=
  ⟨r.den, r.num⟩

theorem evalRat_add (r1 r2 : TropRat) (u : Q) :
    evalRat (r1.add r2) u = evalRat r1 u + evalRat r2 u := by
  simp only [evalRat, TropRat.add, evalPoly_tMul, Q.sub_eq_add_neg, Q.neg_add]
  calc
    evalPoly r1.num u + evalPoly r2.num u + (-(evalPoly r1.den u) + -(evalPoly r2.den u))
      = evalPoly r1.num u + (evalPoly r2.num u + (-(evalPoly r1.den u) + -(evalPoly r2.den u))) :=
          Q.add_assoc _ _ _
    _ = evalPoly r1.num u + ((evalPoly r2.num u + -(evalPoly r1.den u)) + -(evalPoly r2.den u)) := by
          rw [← Q.add_assoc (evalPoly r2.num u)]
    _ = evalPoly r1.num u + ((-(evalPoly r1.den u) + evalPoly r2.num u) + -(evalPoly r2.den u)) := by
          rw [Q.add_comm (evalPoly r2.num u)]
    _ = evalPoly r1.num u + (-(evalPoly r1.den u) + (evalPoly r2.num u + -(evalPoly r2.den u))) := by
          rw [Q.add_assoc (-(evalPoly r1.den u))]
    _ = (evalPoly r1.num u + -(evalPoly r1.den u)) + (evalPoly r2.num u + -(evalPoly r2.den u)) :=
          (Q.add_assoc _ _ _).symm

theorem evalRat_neg (r : TropRat) (u : Q) :
    evalRat r.neg u = -(evalRat r u) := by
  simp only [evalRat, TropRat.neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]

/-! ### Exact One-Sided Directional Derivatives, Active Slopes & Tropical Multiplicity -/

/-- Exact piecewise-linear right derivative `f'_+(u) = k ∈ Int`:
    there exists `δ > 0` such that `f(u + h) = f(u) + k · h` for all `0 < h ≤ δ`. -/
def IsRightDeriv (f : Q → Q) (u : Q) (k : Int) : Prop :=
  ∃ δ : Q, 0 < δ ∧ ∀ h : Q, 0 < h → h ≤ δ → f (u + h) = f u + Q.ofInt k * h

/-- Exact piecewise-linear left derivative `f'_-(u) = k ∈ Int`:
    there exists `δ > 0` such that `f(u - h) = f(u) - k · h` for all `0 < h ≤ δ`. -/
def IsLeftDeriv (f : Q → Q) (u : Q) (k : Int) : Prop :=
  ∃ δ : Q, 0 < δ ∧ ∀ h : Q, 0 < h → h ≤ δ → f (u - h) = f u - Q.ofInt k * h

private theorem q_add_left_cancel {a b c : Q} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  simpa only [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] using h1

private theorem q_mul_right_cancel {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * Q.inv c) h
  simpa only [Q.mul_assoc, Q.mul_inv_cancel hc, Q.mul_one] using h1

theorem isRightDeriv_unique {f : Q → Q} {u : Q} {k1 k2 : Int}
    (h1 : IsRightDeriv f u k1) (h2 : IsRightDeriv f u k2) : k1 = k2 := by
  rcases h1 with ⟨δ1, hδ1, hf1⟩
  rcases h2 with ⟨δ2, hδ2, hf2⟩
  let δ := Q.qmin δ1 δ2
  have hδpos : 0 < δ := Q.qmin_pos hδ1 hδ2
  have he1 := hf1 δ hδpos (Q.qmin_le_left δ1 δ2)
  have he2 := hf2 δ hδpos (Q.qmin_le_right δ1 δ2)
  have hmul : Q.ofInt k1 * δ = Q.ofInt k2 * δ := q_add_left_cancel (he1.symm.trans he2)
  exact Q.ofInt_inj (q_mul_right_cancel (Q.ne_of_lt hδpos).symm hmul)

theorem isLeftDeriv_unique {f : Q → Q} {u : Q} {k1 k2 : Int}
    (h1 : IsLeftDeriv f u k1) (h2 : IsLeftDeriv f u k2) : k1 = k2 := by
  rcases h1 with ⟨δ1, hδ1, hf1⟩
  rcases h2 with ⟨δ2, hδ2, hf2⟩
  let δ := Q.qmin δ1 δ2
  have hδpos : 0 < δ := Q.qmin_pos hδ1 hδ2
  have he1 := hf1 δ hδpos (Q.qmin_le_left δ1 δ2)
  have he2 := hf2 δ hδpos (Q.qmin_le_right δ1 δ2)
  have hneg : -(Q.ofInt k1 * δ) = -(Q.ofInt k2 * δ) :=
    q_add_left_cancel (he1.symm.trans he2)
  have hmul : Q.ofInt k1 * δ = Q.ofInt k2 * δ := by
    have := congrArg (fun x => -x) hneg
    simpa only [Q.neg_neg] using this
  exact Q.ofInt_inj (q_mul_right_cancel (Q.ne_of_lt hδpos).symm hmul)

theorem isRightDeriv_congr {f g : Q → Q} {u : Q} {k : Int}
    (heq : ∀ x, f x = g x) (hf : IsRightDeriv f u k) : IsRightDeriv g u k := by
  rcases hf with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun x hx1 hx2 => by rw [← heq (u + x), ← heq u]; exact h x hx1 hx2⟩

theorem isLeftDeriv_congr {f g : Q → Q} {u : Q} {k : Int}
    (heq : ∀ x, f x = g x) (hf : IsLeftDeriv f u k) : IsLeftDeriv g u k := by
  rcases hf with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun x hx1 hx2 => by rw [← heq (u - x), ← heq u]; exact h x hx1 hx2⟩

theorem isRightDeriv_add {f g : Q → Q} {u : Q} {kf kg : Int}
    (hf : IsRightDeriv f u kf) (hg : IsRightDeriv g u kg) :
    IsRightDeriv (fun x => f x + g x) u (kf + kg) := by
  rcases hf with ⟨δ1, hδ1, h1⟩
  rcases hg with ⟨δ2, hδ2, h2⟩
  refine ⟨Q.qmin δ1 δ2, Q.qmin_pos hδ1 hδ2, fun h hh1 hh2 => ?_⟩
  dsimp only
  rw [h1 h hh1 (Q.le_trans hh2 (Q.qmin_le_left _ _)),
      h2 h hh1 (Q.le_trans hh2 (Q.qmin_le_right _ _)),
      Q.ofInt_add, Q.right_distrib]
  calc
    (f u + Q.ofInt kf * h) + (g u + Q.ofInt kg * h)
      = f u + (Q.ofInt kf * h + (g u + Q.ofInt kg * h)) := Q.add_assoc _ _ _
    _ = f u + ((Q.ofInt kf * h + g u) + Q.ofInt kg * h) := by rw [← Q.add_assoc (Q.ofInt kf * h)]
    _ = f u + ((g u + Q.ofInt kf * h) + Q.ofInt kg * h) := by rw [Q.add_comm (Q.ofInt kf * h)]
    _ = f u + (g u + (Q.ofInt kf * h + Q.ofInt kg * h)) := by rw [Q.add_assoc (g u)]
    _ = (f u + g u) + (Q.ofInt kf * h + Q.ofInt kg * h) := (Q.add_assoc _ _ _).symm

theorem isLeftDeriv_add {f g : Q → Q} {u : Q} {kf kg : Int}
    (hf : IsLeftDeriv f u kf) (hg : IsLeftDeriv g u kg) :
    IsLeftDeriv (fun x => f x + g x) u (kf + kg) := by
  rcases hf with ⟨δ1, hδ1, h1⟩
  rcases hg with ⟨δ2, hδ2, h2⟩
  refine ⟨Q.qmin δ1 δ2, Q.qmin_pos hδ1 hδ2, fun h hh1 hh2 => ?_⟩
  dsimp only
  rw [h1 h hh1 (Q.le_trans hh2 (Q.qmin_le_left _ _)),
      h2 h hh1 (Q.le_trans hh2 (Q.qmin_le_right _ _)),
      Q.ofInt_add, Q.right_distrib, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  calc
    (f u + -(Q.ofInt kf * h)) + (g u + -(Q.ofInt kg * h))
      = f u + (-(Q.ofInt kf * h) + (g u + -(Q.ofInt kg * h))) := Q.add_assoc _ _ _
    _ = f u + ((-(Q.ofInt kf * h) + g u) + -(Q.ofInt kg * h)) := by
          rw [← Q.add_assoc (-(Q.ofInt kf * h))]
    _ = f u + ((g u + -(Q.ofInt kf * h)) + -(Q.ofInt kg * h)) := by
          rw [Q.add_comm (-(Q.ofInt kf * h))]
    _ = f u + (g u + (-(Q.ofInt kf * h) + -(Q.ofInt kg * h))) := by rw [Q.add_assoc (g u)]
    _ = (f u + g u) + (-(Q.ofInt kf * h) + -(Q.ofInt kg * h)) := (Q.add_assoc _ _ _).symm

theorem isRightDeriv_sub {f g : Q → Q} {u : Q} {kf kg : Int}
    (hf : IsRightDeriv f u kf) (hg : IsRightDeriv g u kg) :
    IsRightDeriv (fun x => f x - g x) u (kf - kg) := by
  rcases hf with ⟨δ1, hδ1, h1⟩
  rcases hg with ⟨δ2, hδ2, h2⟩
  refine ⟨Q.qmin δ1 δ2, Q.qmin_pos hδ1 hδ2, fun h hh1 hh2 => ?_⟩
  dsimp only
  rw [h1 h hh1 (Q.le_trans hh2 (Q.qmin_le_left _ _)),
      h2 h hh1 (Q.le_trans hh2 (Q.qmin_le_right _ _)),
      Q.ofInt_sub, Q.sub_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  calc
    (f u + Q.ofInt kf * h) + (-(g u) + -(Q.ofInt kg * h))
      = f u + (Q.ofInt kf * h + (-(g u) + -(Q.ofInt kg * h))) := Q.add_assoc _ _ _
    _ = f u + ((Q.ofInt kf * h + -(g u)) + -(Q.ofInt kg * h)) := by
          rw [← Q.add_assoc (Q.ofInt kf * h)]
    _ = f u + ((-(g u) + Q.ofInt kf * h) + -(Q.ofInt kg * h)) := by
          rw [Q.add_comm (Q.ofInt kf * h)]
    _ = f u + (-(g u) + (Q.ofInt kf * h + -(Q.ofInt kg * h))) := by rw [Q.add_assoc (-(g u))]
    _ = (f u + -(g u)) + (Q.ofInt kf * h + -(Q.ofInt kg * h)) := (Q.add_assoc _ _ _).symm

theorem isLeftDeriv_sub {f g : Q → Q} {u : Q} {kf kg : Int}
    (hf : IsLeftDeriv f u kf) (hg : IsLeftDeriv g u kg) :
    IsLeftDeriv (fun x => f x - g x) u (kf - kg) := by
  rcases hf with ⟨δ1, hδ1, h1⟩
  rcases hg with ⟨δ2, hδ2, h2⟩
  refine ⟨Q.qmin δ1 δ2, Q.qmin_pos hδ1 hδ2, fun h hh1 hh2 => ?_⟩
  dsimp only
  rw [h1 h hh1 (Q.le_trans hh2 (Q.qmin_le_left _ _)),
      h2 h hh1 (Q.le_trans hh2 (Q.qmin_le_right _ _)),
      Q.ofInt_sub, Q.sub_mul]
  simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  calc
    (f u + -(Q.ofInt kf * h)) + (-(g u) + Q.ofInt kg * h)
      = f u + (-(Q.ofInt kf * h) + (-(g u) + Q.ofInt kg * h)) := Q.add_assoc _ _ _
    _ = f u + ((-(Q.ofInt kf * h) + -(g u)) + Q.ofInt kg * h) := by
          rw [← Q.add_assoc (-(Q.ofInt kf * h))]
    _ = f u + ((-(g u) + -(Q.ofInt kf * h)) + Q.ofInt kg * h) := by
          rw [Q.add_comm (-(Q.ofInt kf * h))]
    _ = f u + (-(g u) + (-(Q.ofInt kf * h) + Q.ofInt kg * h)) := by rw [Q.add_assoc (-(g u))]
    _ = (f u + -(g u)) + (-(Q.ofInt kf * h) + Q.ofInt kg * h) := (Q.add_assoc _ _ _).symm

/-- Active terms of `p` at `u`: terms achieving the maximum `evalPoly p u`. -/
def activeTerms (p : TropPoly) (u : Q) : List TropTerm :=
  p.toList.filter (fun t => decide (evalTerm t u = evalPoly p u))

theorem mem_activeTerms {p : TropPoly} {u : Q} {t : TropTerm} :
    t ∈ activeTerms p u ↔ t ∈ p.toList ∧ evalTerm t u = evalPoly p u := by
  simp [activeTerms]

theorem activeTerms_ne_nil (p : TropPoly) (u : Q) : activeTerms p u ≠ [] := by
  rcases exists_active_term p u with ⟨t, ht, heq⟩
  intro hnil
  have hm : t ∈ activeTerms p u := mem_activeTerms.mpr ⟨ht, heq⟩
  rw [hnil] at hm
  cases hm

/-- Minimum slope of a nonempty list of terms. -/
def minSlopeList : List TropTerm → Int
  | [] => 0
  | [t] => t.slope
  | t :: t' :: rest => min t.slope (minSlopeList (t' :: rest))

/-- Maximum slope of a nonempty list of terms. -/
def maxSlopeList : List TropTerm → Int
  | [] => 0
  | [t] => t.slope
  | t :: t' :: rest => max t.slope (maxSlopeList (t' :: rest))

theorem minSlopeList_le {l : List TropTerm} {t : TropTerm} (ht : t ∈ l) :
    minSlopeList l ≤ t.slope := by
  induction l with
  | nil => cases ht
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ht; subst ht; exact Int.le_refl _
    | cons b rest' =>
      simp only [minSlopeList]
      cases ht with
      | head => exact Int.min_le_left _ _
      | tail _ h' => exact Int.le_trans (Int.min_le_right _ _) (ih h')

theorem le_maxSlopeList {l : List TropTerm} {t : TropTerm} (ht : t ∈ l) :
    t.slope ≤ maxSlopeList l := by
  induction l with
  | nil => cases ht
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ht; subst ht; exact Int.le_refl _
    | cons b rest' =>
      simp only [maxSlopeList]
      cases ht with
      | head => exact Int.le_max_left _ _
      | tail _ h' => exact Int.le_trans (ih h') (Int.le_max_right _ _)

theorem exists_minSlopeList {l : List TropTerm} (hne : l ≠ []) :
    ∃ t ∈ l, t.slope = minSlopeList l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.Mem.head _, rfl⟩
    | cons b rest' =>
      rcases ih (List.cons_ne_nil b rest') with ⟨t, ht, hteq⟩
      simp only [minSlopeList]
      by_cases h : a.slope ≤ minSlopeList (b :: rest')
      · exact ⟨a, List.Mem.head _, (Int.min_eq_left h).symm⟩
      · exact ⟨t, List.Mem.tail _ ht, hteq.trans (Int.min_eq_right (by omega)).symm⟩

theorem exists_maxSlopeList {l : List TropTerm} (hne : l ≠ []) :
    ∃ t ∈ l, t.slope = maxSlopeList l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.Mem.head _, rfl⟩
    | cons b rest' =>
      rcases ih (List.cons_ne_nil b rest') with ⟨t, ht, hteq⟩
      simp only [maxSlopeList]
      by_cases h : a.slope ≤ maxSlopeList (b :: rest')
      · exact ⟨t, List.Mem.tail _ ht, hteq.trans (Int.max_eq_right h).symm⟩
      · exact ⟨a, List.Mem.head _, (Int.max_eq_left (by omega)).symm⟩

/-- Exact left slope `k_-(p, u)` of tropical polynomial `p` at `u`. -/
def leftSlope (p : TropPoly) (u : Q) : Int :=
  minSlopeList (activeTerms p u)

/-- Exact right slope `k_+(p, u)` of tropical polynomial `p` at `u`. -/
def rightSlope (p : TropPoly) (u : Q) : Int :=
  maxSlopeList (activeTerms p u)

/-- Exact tropical multiplicity `μ_p(u) = k_+(p, u) - k_-(p, u) ∈ Nat`. -/
def tropMult (p : TropPoly) (u : Q) : Nat :=
  (rightSlope p u - leftSlope p u).toNat

theorem leftSlope_le_rightSlope (p : TropPoly) (u : Q) :
    leftSlope p u ≤ rightSlope p u := by
  rcases exists_minSlopeList (activeTerms_ne_nil p u) with ⟨t, ht, hteq⟩
  rw [leftSlope, ← hteq]
  exact le_maxSlopeList ht

theorem tropMult_cast (p : TropPoly) (u : Q) :
    (tropMult p u : Int) = rightSlope p u - leftSlope p u := by
  have h := leftSlope_le_rightSlope p u
  unfold tropMult
  omega

theorem tropMult_pos_iff_two_active_slopes (p : TropPoly) (u : Q) :
    0 < tropMult p u ↔
    ∃ t1 ∈ p.toList, ∃ t2 ∈ p.toList,
      evalTerm t1 u = evalPoly p u ∧ evalTerm t2 u = evalPoly p u ∧ t1.slope < t2.slope := by
  have hcast := tropMult_cast p u
  constructor
  · intro hpos
    rcases exists_minSlopeList (activeTerms_ne_nil p u) with ⟨t1, ht1, he1⟩
    rcases exists_maxSlopeList (activeTerms_ne_nil p u) with ⟨t2, ht2, he2⟩
    rcases mem_activeTerms.mp ht1 with ⟨hm1, hv1⟩
    rcases mem_activeTerms.mp ht2 with ⟨hm2, hv2⟩
    refine ⟨t1, hm1, t2, hm2, hv1, hv2, ?_⟩
    show t1.slope < t2.slope
    rw [he1, he2]; change leftSlope p u < rightSlope p u; omega
  · rintro ⟨t1, hm1, t2, hm2, hv1, hv2, hlt⟩
    have hle1 : leftSlope p u ≤ t1.slope := minSlopeList_le (mem_activeTerms.mpr ⟨hm1, hv1⟩)
    have hle2 : t2.slope ≤ rightSlope p u := le_maxSlopeList (mem_activeTerms.mpr ⟨hm2, hv2⟩)
    omega

/-- Constructive positive step bound `δ > 0` keeping all non-active terms below `evalPoly p u + k*h`. -/
private def rightStepBound (u y : Q) (k : Int) : List TropTerm → Q
  | [] => 1
  | t :: ts =>
    let rest := rightStepBound u y k ts
    if evalTerm t u < y ∧ k < t.slope then
      Q.qmin ((y - evalTerm t u) / Q.ofInt (t.slope - k)) rest
    else rest

private theorem rightStepBound_pos (u y : Q) (k : Int) (ts : List TropTerm) :
    0 < rightStepBound u y k ts := by
  induction ts with
  | nil =>
    rw [rightStepBound, Q.pos_iff_num]; decide
  | cons t rest ih =>
    simp only [rightStepBound]
    split
    · rename_i h
      have hnum : 0 < y - evalTerm t u := Q.sub_pos.mpr h.1
      have hden : 0 < Q.ofInt (t.slope - k) := by
        rw [Q.pos_iff_num, Q.ofInt_num]; omega
      exact Q.qmin_pos (Q.div_pos hnum hden) ih
    · exact ih

private theorem rightStepBound_ok (u y : Q) (k : Int) (ts : List TropTerm)
    (hall : ∀ t ∈ ts, evalTerm t u ≤ y)
    (hact : ∀ t ∈ ts, evalTerm t u = y → t.slope ≤ k) :
    ∀ t ∈ ts, ∀ h : Q, 0 < h → h ≤ rightStepBound u y k ts →
      evalTerm t (u + h) ≤ y + Q.ofInt k * h := by
  induction ts with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht h hh1 hh2
    have hrest_le : rightStepBound u y k (a :: rest) ≤ rightStepBound u y k rest := by
      simp only [rightStepBound]
      split
      · exact Q.qmin_le_right _ _
      · exact Q.le_refl _
    cases ht with
    | head =>
      have ha_le : evalTerm a u ≤ y := hall a (List.Mem.head _)
      have ha_exp : evalTerm a (u + h) = evalTerm a u + Q.ofInt a.slope * h := by
        simp only [evalTerm, Q.left_distrib]
        calc
          Q.ofInt a.slope * u + Q.ofInt a.slope * h + a.const
            = Q.ofInt a.slope * u + (Q.ofInt a.slope * h + a.const) := Q.add_assoc _ _ _
          _ = Q.ofInt a.slope * u + (a.const + Q.ofInt a.slope * h) := by
                rw [Q.add_comm (Q.ofInt a.slope * h) a.const]
          _ = (Q.ofInt a.slope * u + a.const) + Q.ofInt a.slope * h := (Q.add_assoc _ _ _).symm
      rw [ha_exp]
      by_cases hlt : evalTerm a u < y
      · by_cases hsl : k < a.slope
        · have hcond : evalTerm a u < y ∧ k < a.slope := ⟨hlt, hsl⟩
          have hbound : h ≤ (y - evalTerm a u) / Q.ofInt (a.slope - k) := by
            have hstep : rightStepBound u y k (a :: rest) ≤
                (y - evalTerm a u) / Q.ofInt (a.slope - k) := by
              simp only [rightStepBound, hcond, and_self, ite_true]
              exact Q.qmin_le_left _ _
            exact Q.le_trans hh2 hstep
          have hdpos : 0 < Q.ofInt (a.slope - k) := by
            rw [Q.pos_iff_num, Q.ofInt_num]; omega
          have hdne : Q.ofInt (a.slope - k) ≠ 0 := (Q.ne_of_lt hdpos).symm
          have hmul : h * Q.ofInt (a.slope - k) ≤ y - evalTerm a u := by
            have h1 := Q.mul_le_mul_of_nonneg_right hbound (Q.le_of_lt hdpos)
            rwa [Q.div_mul_cancel hdne] at h1
          rw [Q.mul_comm, Q.ofInt_sub, Q.sub_mul] at hmul
          have hadd := Q.add_le_add_right (Q.add_le_add_left hmul (evalTerm a u)) (Q.ofInt k * h)
          have hL : evalTerm a u + (Q.ofInt a.slope * h - Q.ofInt k * h) + Q.ofInt k * h =
                    evalTerm a u + Q.ofInt a.slope * h := by
            rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
          have hR : evalTerm a u + (y - evalTerm a u) + Q.ofInt k * h = y + Q.ofInt k * h := by
            rw [Q.sub_eq_add_neg, Q.add_comm y, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          rwa [hL, hR] at hadd
        · have hkle : Q.ofInt a.slope ≤ Q.ofInt k := (Q.ofInt_le_iff _ _).mpr (by omega)
          exact Q.add_le_add ha_le (Q.mul_le_mul_of_nonneg_right hkle (Q.le_of_lt hh1))
      · have heq : evalTerm a u = y := Q.le_antisymm ha_le (Q.not_lt.mp hlt)
        have hkle : Q.ofInt a.slope ≤ Q.ofInt k :=
          (Q.ofInt_le_iff _ _).mpr (hact a (List.Mem.head _) heq)
        rw [heq]
        exact Q.add_le_add_left (Q.mul_le_mul_of_nonneg_right hkle (Q.le_of_lt hh1)) y
    | tail _ hmem' =>
      exact ih (fun x hx => hall x (List.Mem.tail _ hx))
               (fun x hx heq => hact x (List.Mem.tail _ hx) heq)
               t hmem' h hh1 (Q.le_trans hh2 hrest_le)

private def leftStepBound (u y : Q) (k : Int) : List TropTerm → Q
  | [] => 1
  | t :: ts =>
    let rest := leftStepBound u y k ts
    if evalTerm t u < y ∧ t.slope < k then
      Q.qmin ((y - evalTerm t u) / Q.ofInt (k - t.slope)) rest
    else rest

private theorem leftStepBound_pos (u y : Q) (k : Int) (ts : List TropTerm) :
    0 < leftStepBound u y k ts := by
  induction ts with
  | nil => rw [leftStepBound, Q.pos_iff_num]; decide
  | cons t rest ih =>
    simp only [leftStepBound]
    split
    · rename_i h
      have hnum : 0 < y - evalTerm t u := Q.sub_pos.mpr h.1
      have hden : 0 < Q.ofInt (k - t.slope) := by
        rw [Q.pos_iff_num, Q.ofInt_num]; omega
      exact Q.qmin_pos (Q.div_pos hnum hden) ih
    · exact ih

private theorem leftStepBound_ok (u y : Q) (k : Int) (ts : List TropTerm)
    (hall : ∀ t ∈ ts, evalTerm t u ≤ y)
    (hact : ∀ t ∈ ts, evalTerm t u = y → k ≤ t.slope) :
    ∀ t ∈ ts, ∀ h : Q, 0 < h → h ≤ leftStepBound u y k ts →
      evalTerm t (u - h) ≤ y - Q.ofInt k * h := by
  induction ts with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht h hh1 hh2
    have hrest_le : leftStepBound u y k (a :: rest) ≤ leftStepBound u y k rest := by
      simp only [leftStepBound]
      split
      · exact Q.qmin_le_right _ _
      · exact Q.le_refl _
    cases ht with
    | head =>
      have ha_le : evalTerm a u ≤ y := hall a (List.Mem.head _)
      have ha_exp : evalTerm a (u - h) = evalTerm a u - Q.ofInt a.slope * h := by
        unfold evalTerm
        rw [Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        calc
          Q.ofInt a.slope * u + -(Q.ofInt a.slope * h) + a.const
            = Q.ofInt a.slope * u + (-(Q.ofInt a.slope * h) + a.const) := Q.add_assoc _ _ _
          _ = Q.ofInt a.slope * u + (a.const + -(Q.ofInt a.slope * h)) := by
                rw [Q.add_comm (-(Q.ofInt a.slope * h)) a.const]
          _ = (Q.ofInt a.slope * u + a.const) + -(Q.ofInt a.slope * h) := (Q.add_assoc _ _ _).symm
      rw [ha_exp]
      by_cases hlt : evalTerm a u < y
      · by_cases hsl : a.slope < k
        · have hcond : evalTerm a u < y ∧ a.slope < k := ⟨hlt, hsl⟩
          have hbound : h ≤ (y - evalTerm a u) / Q.ofInt (k - a.slope) := by
            have hstep : leftStepBound u y k (a :: rest) ≤
                (y - evalTerm a u) / Q.ofInt (k - a.slope) := by
              simp only [leftStepBound, hcond, and_self, ite_true]
              exact Q.qmin_le_left _ _
            exact Q.le_trans hh2 hstep
          have hdpos : 0 < Q.ofInt (k - a.slope) := by
            rw [Q.pos_iff_num, Q.ofInt_num]; omega
          have hdne : Q.ofInt (k - a.slope) ≠ 0 := (Q.ne_of_lt hdpos).symm
          have hmul : h * Q.ofInt (k - a.slope) ≤ y - evalTerm a u := by
            have h1 := Q.mul_le_mul_of_nonneg_right hbound (Q.le_of_lt hdpos)
            rwa [Q.div_mul_cancel hdne] at h1
          rw [Q.mul_comm, Q.ofInt_sub, Q.sub_mul] at hmul
          have hadd := Q.add_le_add_right (Q.add_le_add_left hmul (evalTerm a u)) (-(Q.ofInt k * h))
          have hL : evalTerm a u + (Q.ofInt k * h - Q.ofInt a.slope * h) + -(Q.ofInt k * h) =
                    evalTerm a u - Q.ofInt a.slope * h := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
                Q.add_comm (Q.ofInt k * h), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          have hR : evalTerm a u + (y - evalTerm a u) + -(Q.ofInt k * h) = y - Q.ofInt k * h := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_comm y, ← Q.add_assoc,
                Q.add_neg_cancel, Q.zero_add]
          rwa [hL, hR] at hadd
        · have hkle : Q.ofInt k ≤ Q.ofInt a.slope := (Q.ofInt_le_iff _ _).mpr (by omega)
          have hmul : -(Q.ofInt a.slope * h) ≤ -(Q.ofInt k * h) :=
            Q.neg_le_neg (Q.mul_le_mul_of_nonneg_right hkle (Q.le_of_lt hh1))
          exact Q.add_le_add ha_le hmul
      · have heq : evalTerm a u = y := Q.le_antisymm ha_le (Q.not_lt.mp hlt)
        have hkle : Q.ofInt k ≤ Q.ofInt a.slope :=
          (Q.ofInt_le_iff _ _).mpr (hact a (List.Mem.head _) heq)
        rw [heq, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        exact Q.add_le_add_left (Q.neg_le_neg (Q.mul_le_mul_of_nonneg_right hkle (Q.le_of_lt hh1))) y
    | tail _ hmem' =>
      exact ih (fun x hx => hall x (List.Mem.tail _ hx))
               (fun x hx heq => hact x (List.Mem.tail _ hx) heq)
               t hmem' h hh1 (Q.le_trans hh2 hrest_le)

/-- **Exact Right Derivative of a 1D Tropical Polynomial**: `τ'_+(u) = rightSlope p u`. -/
theorem tropPoly_has_rightDeriv (p : TropPoly) (u : Q) :
    IsRightDeriv (evalPoly p) u (rightSlope p u) := by
  refine ⟨rightStepBound u (evalPoly p u) (rightSlope p u) p.toList,
          rightStepBound_pos _ _ _ _, fun h hh1 hh2 => ?_⟩
  apply Q.le_antisymm
  · rw [evalPoly_le_iff]
    intro t ht
    exact rightStepBound_ok u (evalPoly p u) (rightSlope p u) p.toList
      (fun a ha => evalTerm_le_evalPoly ha u)
      (fun a ha heq => le_maxSlopeList (mem_activeTerms.mpr ⟨ha, heq⟩))
      t ht h hh1 hh2
  · rcases exists_maxSlopeList (activeTerms_ne_nil p u) with ⟨t, ht, htsl⟩
    rcases mem_activeTerms.mp ht with ⟨hm, hv⟩
    have hle := evalTerm_le_evalPoly hm (u + h)
    have hexp : evalTerm t (u + h) = evalTerm t u + Q.ofInt t.slope * h := by
      simp only [evalTerm, Q.left_distrib]
      calc
        Q.ofInt t.slope * u + Q.ofInt t.slope * h + t.const
          = Q.ofInt t.slope * u + (Q.ofInt t.slope * h + t.const) := Q.add_assoc _ _ _
        _ = Q.ofInt t.slope * u + (t.const + Q.ofInt t.slope * h) := by
              rw [Q.add_comm (Q.ofInt t.slope * h) t.const]
        _ = (Q.ofInt t.slope * u + t.const) + Q.ofInt t.slope * h := (Q.add_assoc _ _ _).symm
    rw [hexp, hv, htsl] at hle
    exact hle

/-- **Exact Left Derivative of a 1D Tropical Polynomial**: `τ'_-(u) = leftSlope p u`. -/
theorem tropPoly_has_leftDeriv (p : TropPoly) (u : Q) :
    IsLeftDeriv (evalPoly p) u (leftSlope p u) := by
  refine ⟨leftStepBound u (evalPoly p u) (leftSlope p u) p.toList,
          leftStepBound_pos _ _ _ _, fun h hh1 hh2 => ?_⟩
  apply Q.le_antisymm
  · rw [evalPoly_le_iff]
    intro t ht
    exact leftStepBound_ok u (evalPoly p u) (leftSlope p u) p.toList
      (fun a ha => evalTerm_le_evalPoly ha u)
      (fun a ha heq => minSlopeList_le (mem_activeTerms.mpr ⟨ha, heq⟩))
      t ht h hh1 hh2
  · rcases exists_minSlopeList (activeTerms_ne_nil p u) with ⟨t, ht, htsl⟩
    rcases mem_activeTerms.mp ht with ⟨hm, hv⟩
    have hle := evalTerm_le_evalPoly hm (u - h)
    have hexp : evalTerm t (u - h) = evalTerm t u - Q.ofInt t.slope * h := by
      unfold evalTerm
      rw [Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      calc
        Q.ofInt t.slope * u + -(Q.ofInt t.slope * h) + t.const
          = Q.ofInt t.slope * u + (-(Q.ofInt t.slope * h) + t.const) := Q.add_assoc _ _ _
        _ = Q.ofInt t.slope * u + (t.const + -(Q.ofInt t.slope * h)) := by
              rw [Q.add_comm (-(Q.ofInt t.slope * h)) t.const]
        _ = (Q.ofInt t.slope * u + t.const) + -(Q.ofInt t.slope * h) := (Q.add_assoc _ _ _).symm
    rw [hexp, hv, htsl] at hle
    exact hle

/-- Functional invariance of `leftSlope`, `rightSlope`, and `tropMult`. -/
theorem slopes_eq_of_evalPoly_eq {p q : TropPoly} (heq : ∀ u, evalPoly p u = evalPoly q u) (u : Q) :
    leftSlope p u = leftSlope q u ∧
    rightSlope p u = rightSlope q u ∧
    tropMult p u = tropMult q u := by
  have hl : leftSlope p u = leftSlope q u :=
    isLeftDeriv_unique (isLeftDeriv_congr heq (tropPoly_has_leftDeriv p u))
      (tropPoly_has_leftDeriv q u)
  have hr : rightSlope p u = rightSlope q u :=
    isRightDeriv_unique (isRightDeriv_congr heq (tropPoly_has_rightDeriv p u))
      (tropPoly_has_rightDeriv q u)
  exact ⟨hl, hr, by unfold tropMult; rw [hl, hr]⟩

/-! ## Part 3: Constructive Upper Convex Hull (Newton Polygon) & Exact Corner-Locus Duality -/

/-- Exact intersection coordinate (outer edge normal) of two tropical terms with distinct slopes:
    `cornerPt a b = (a.const - b.const) / (b.slope - a.slope)`. -/
def cornerPt (a b : TropTerm) : Q :=
  (a.const - b.const) / Q.ofInt (b.slope - a.slope)

theorem evalTerm_le_iff_cornerPt {a b : TropTerm} (hsl : a.slope < b.slope) (u : Q) :
    evalTerm a u ≤ evalTerm b u ↔ cornerPt a b ≤ u := by
  have hdpos : 0 < Q.ofInt (b.slope - a.slope) := by
    rw [Q.pos_iff_num, Q.ofInt_num]; omega
  have hdne : Q.ofInt (b.slope - a.slope) ≠ 0 := (Q.ne_of_lt hdpos).symm
  unfold evalTerm cornerPt
  constructor
  · intro hle
    have h1 : a.const - b.const ≤ Q.ofInt (b.slope - a.slope) * u := by
      rw [Q.ofInt_sub, Q.sub_mul]
      have h2 := Q.add_le_add_right (Q.add_le_add_left hle (-(Q.ofInt a.slope * u))) (-b.const)
      have hL : -(Q.ofInt a.slope * u) + (Q.ofInt a.slope * u + a.const) + -b.const =
                a.const - b.const := by
        rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.sub_eq_add_neg]
      have hR : -(Q.ofInt a.slope * u) + (Q.ofInt b.slope * u + b.const) + -b.const =
                Q.ofInt b.slope * u - Q.ofInt a.slope * u := by
        rw [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_comm, Q.sub_eq_add_neg]
      rwa [hL, hR] at h2
    have hinv : 0 < Q.inv (Q.ofInt (b.slope - a.slope)) := Q.inv_pos hdpos
    have hmul := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hinv)
    have hR : Q.ofInt (b.slope - a.slope) * u * Q.inv (Q.ofInt (b.slope - a.slope)) = u := by
      rw [Q.mul_comm (Q.ofInt (b.slope - a.slope)) u, Q.mul_assoc, Q.mul_inv_cancel hdne, Q.mul_one]
    rw [hR] at hmul
    exact hmul
  · intro hle
    have h1 := Q.mul_le_mul_of_nonneg_right hle (Q.le_of_lt hdpos)
    rw [Q.div_mul_cancel hdne, Q.mul_comm u, Q.ofInt_sub, Q.sub_mul] at h1
    have h2 := Q.add_le_add_right (Q.add_le_add_left h1 (Q.ofInt a.slope * u)) b.const
    have hL : Q.ofInt a.slope * u + (a.const - b.const) + b.const =
              Q.ofInt a.slope * u + a.const := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    have hR : Q.ofInt a.slope * u + (Q.ofInt b.slope * u - Q.ofInt a.slope * u) + b.const =
              Q.ofInt b.slope * u + b.const := by
      rw [Q.sub_eq_add_neg, Q.add_comm (Q.ofInt b.slope * u), ← Q.add_assoc,
          Q.add_neg_cancel, Q.zero_add]
    rwa [hL, hR] at h2

theorem evalTerm_lt_iff_cornerPt {a b : TropTerm} (hsl : a.slope < b.slope) (u : Q) :
    evalTerm a u < evalTerm b u ↔ cornerPt a b < u := by
  have hdpos : 0 < Q.ofInt (b.slope - a.slope) := by
    rw [Q.pos_iff_num, Q.ofInt_num]; omega
  have hdne : Q.ofInt (b.slope - a.slope) ≠ 0 := (Q.ne_of_lt hdpos).symm
  unfold evalTerm cornerPt
  constructor
  · intro hlt
    have h1 : a.const - b.const < Q.ofInt (b.slope - a.slope) * u := by
      rw [Q.ofInt_sub, Q.sub_mul]
      have h2 := Q.add_lt_add_right (Q.add_lt_add_left hlt (-(Q.ofInt a.slope * u))) (-b.const)
      have hL : -(Q.ofInt a.slope * u) + (Q.ofInt a.slope * u + a.const) + -b.const =
                a.const - b.const := by
        rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.sub_eq_add_neg]
      have hR : -(Q.ofInt a.slope * u) + (Q.ofInt b.slope * u + b.const) + -b.const =
                Q.ofInt b.slope * u - Q.ofInt a.slope * u := by
        rw [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_comm, Q.sub_eq_add_neg]
      rwa [hL, hR] at h2
    have hinv : 0 < Q.inv (Q.ofInt (b.slope - a.slope)) := Q.inv_pos hdpos
    have hmul := Q.mul_lt_mul_of_pos_right h1 hinv
    have hR : Q.ofInt (b.slope - a.slope) * u * Q.inv (Q.ofInt (b.slope - a.slope)) = u := by
      rw [Q.mul_comm (Q.ofInt (b.slope - a.slope)) u, Q.mul_assoc, Q.mul_inv_cancel hdne, Q.mul_one]
    rwa [hR] at hmul
  · intro hlt
    have h1 := Q.mul_lt_mul_of_pos_right hlt hdpos
    rw [Q.div_mul_cancel hdne, Q.mul_comm u, Q.ofInt_sub, Q.sub_mul] at h1
    have h2 := Q.add_lt_add_right (Q.add_lt_add_left h1 (Q.ofInt a.slope * u)) b.const
    have hL : Q.ofInt a.slope * u + (a.const - b.const) + b.const =
              Q.ofInt a.slope * u + a.const := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    have hR : Q.ofInt a.slope * u + (Q.ofInt b.slope * u - Q.ofInt a.slope * u) + b.const =
              Q.ofInt b.slope * u + b.const := by
      rw [Q.sub_eq_add_neg, Q.add_comm (Q.ofInt b.slope * u), ← Q.add_assoc,
          Q.add_neg_cancel, Q.zero_add]
    rwa [hL, hR] at h2

theorem evalTerm_gt_iff_cornerPt {a b : TropTerm} (hsl : a.slope < b.slope) (u : Q) :
    evalTerm b u < evalTerm a u ↔ u < cornerPt a b := by
  rw [← Q.not_le, ← Q.not_le, evalTerm_le_iff_cornerPt hsl]

theorem evalTerm_eq_iff_cornerPt {a b : TropTerm} (hsl : a.slope < b.slope) (u : Q) :
    evalTerm a u = evalTerm b u ↔ u = cornerPt a b := by
  constructor
  · intro heq
    have h1 : cornerPt a b ≤ u := (evalTerm_le_iff_cornerPt hsl u).mp (by rw [heq]; exact Q.le_refl _)
    have h2 : u ≤ cornerPt a b := Q.not_lt.mp (fun hlt => by
      have hlt' : evalTerm a u < evalTerm b u := (evalTerm_lt_iff_cornerPt hsl u).mpr hlt
      rw [heq] at hlt'
      exact Q.lt_irrefl _ hlt')
    exact Q.le_antisymm h2 h1
  · intro heq
    subst heq
    have h1 : evalTerm a (cornerPt a b) ≤ evalTerm b (cornerPt a b) :=
      (evalTerm_le_iff_cornerPt hsl _).mpr (Q.le_refl _)
    have h2 : evalTerm b (cornerPt a b) ≤ evalTerm a (cornerPt a b) :=
      Q.not_lt.mp (fun hlt => Q.lt_irrefl _ ((evalTerm_lt_iff_cornerPt hsl _).mp hlt))
    exact Q.le_antisymm h1 h2

/-- **2-Line Upper-Convex-Hull Dominance Lemma**:
    If `k_a < k_b < k_c` and `cornerPt b c ≤ cornerPt a b`, then `b` is everywhere dominated by `max(a, c)`. -/
theorem term_dominated_of_corner_ge {a b c : TropTerm}
    (hab : a.slope < b.slope) (hbc : b.slope < c.slope)
    (hcor : cornerPt b c ≤ cornerPt a b) (u : Q) :
    evalTerm b u ≤ Q.qmax (evalTerm a u) (evalTerm c u) := by
  by_cases h : cornerPt a b < u
  · have hlt : cornerPt b c < u := Q.lt_of_le_of_lt hcor h
    exact Q.le_trans (Q.le_of_lt ((evalTerm_lt_iff_cornerPt hbc u).mpr hlt)) (Q.le_qmax_right _ _)
  · have hle : evalTerm b u ≤ evalTerm a u :=
      Q.not_lt.mp (fun hgt => h ((evalTerm_lt_iff_cornerPt hab u).mp hgt))
    exact Q.le_trans hle (Q.le_qmax_left _ _)

/-- Strictly increasing slope predicate on a list of terms. -/
def SlopesStrictAsc : List TropTerm → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.slope < b.slope ∧ SlopesStrictAsc (b :: rest)

/-- Strictly increasing edge-normal (strict concavity) predicate on a list of terms. -/
def CornersStrictAsc : List TropTerm → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => cornerPt a b < cornerPt b c ∧ CornersStrictAsc (b :: c :: rest)

/-- Exact Upper Convex Hull (Newton Polygon) invariant on a nonempty list of terms. -/
def IsUpperHull (hs : List TropTerm) : Prop :=
  hs ≠ [] ∧ SlopesStrictAsc hs ∧ CornersStrictAsc hs

/-- Sorted list of tropical corners (edge outer normals) read directly off an upper hull. -/
def hullCorners : List TropTerm → List Q
  | [] => []
  | [_] => []
  | a :: b :: rest => cornerPt a b :: hullCorners (b :: rest)

/-- Strictly ascending predicate on a list of rationals. -/
def QListStrictAsc : List Q → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ QListStrictAsc (y :: rest)

theorem hullCorners_strictAsc {hs : List TropTerm} (hc : CornersStrictAsc hs) :
    QListStrictAsc (hullCorners hs) := by
  match hs with
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | a :: b :: c :: rest =>
    exact ⟨hc.1, hullCorners_strictAsc hc.2⟩

/-- Step 1 of Upper Convex Hull: insert `t` into a strictly slope-ascending list,
    deduplicating equal slopes by keeping the maximum constant `c`. -/
def insertDedup (t : TropTerm) : List TropTerm → List TropTerm
  | [] => [t]
  | a :: rest =>
    if t.slope < a.slope then t :: a :: rest
    else if t.slope = a.slope then ⟨a.slope, Q.qmax t.const a.const⟩ :: rest
    else a :: insertDedup t rest

private theorem insertDedup_ne_nil (t : TropTerm) (l : List TropTerm) :
    insertDedup t l ≠ [] := by
  cases l with
  | nil => exact List.cons_ne_nil _ _
  | cons a rest =>
    simp only [insertDedup]
    split
    · exact List.cons_ne_nil _ _
    · split <;> exact List.cons_ne_nil _ _

private theorem insertDedup_slopes_asc (t : TropTerm) {l : List TropTerm}
    (hl : SlopesStrictAsc l) : SlopesStrictAsc (insertDedup t l) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    simp only [insertDedup]
    split
    · rename_i hlt
      exact ⟨hlt, hl⟩
    · split
      · rename_i hnot hEq
        cases rest with
        | nil => trivial
        | cons b rest' => exact ⟨hl.1, hl.2⟩
      · rename_i hnot hne
        have hgt : a.slope < t.slope := by omega
        cases rest with
        | nil => exact ⟨hgt, trivial⟩
        | cons b rest' =>
          have ih' := ih hl.2
          simp only [insertDedup] at ih' ⊢
          by_cases h1 : t.slope < b.slope
          · simp only [h1, ite_true] at ih' ⊢
            exact ⟨hgt, ih'⟩
          · simp only [h1, ite_false] at ih' ⊢
            by_cases h2 : t.slope = b.slope
            · simp only [h2, ite_true] at ih' ⊢
              exact ⟨hl.1, ih'⟩
            · simp only [h2, ite_false] at ih' ⊢
              exact ⟨hl.1, ih'⟩

private def evalListOr (l : List TropTerm) (u : Q) : Trop :=
  evalListTrop l u

private theorem evalListTrop_insertDedup (t : TropTerm) (l : List TropTerm) (u : Q) :
    evalListTrop (insertDedup t l) u = Trop.tAdd (evalTermTrop t u) (evalListTrop l u) := by
  induction l with
  | nil => simp [insertDedup, evalListTrop]
  | cons a rest ih =>
    simp only [insertDedup]
    split
    · rfl
    · split
      · rename_i _ heq
        simp only [evalListTrop, evalTermTrop_eq]
        rw [← Trop.tAdd_assoc]
        congr 1
        simp only [Trop.tAdd, evalTerm, heq, Q.add_qmax_left]
      · simp only [evalListTrop, ih]
        rw [← Trop.tAdd_assoc, Trop.tAdd_comm (evalTermTrop a u), Trop.tAdd_assoc]

/-- Deduplicate and sort a list of tropical terms strictly ascending by slope. -/
def sortDedup : List TropTerm → List TropTerm
  | [] => []
  | t :: ts => insertDedup t (sortDedup ts)

private theorem sortDedup_slopes_asc (l : List TropTerm) : SlopesStrictAsc (sortDedup l) := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact insertDedup_slopes_asc t ih

private theorem sortDedup_ne_nil {l : List TropTerm} (h : l ≠ []) : sortDedup l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons t ts => exact insertDedup_ne_nil t (sortDedup ts)

private theorem evalListTrop_sortDedup (l : List TropTerm) (u : Q) :
    evalListTrop (sortDedup l) u = evalListTrop l u := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [sortDedup, evalListTrop_insertDedup, ih, evalListTrop]

/-- Reverse-order upper hull invariant for Andrew's monotone chain stack
    (top of stack = largest slope). -/
def SlopesStrictDesc : List TropTerm → Prop
  | [] => True
  | [_] => True
  | b :: a :: rest => a.slope < b.slope ∧ SlopesStrictDesc (a :: rest)

def CornersStrictDesc : List TropTerm → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | c :: b :: a :: rest => cornerPt a b < cornerPt b c ∧ CornersStrictDesc (b :: a :: rest)

/-- Monotone-chain push onto a reverse upper-hull stack. -/
def hullPush : List TropTerm → TropTerm → List TropTerm
  | b :: a :: rest, c =>
    if cornerPt b c ≤ cornerPt a b then hullPush (a :: rest) c
    else c :: b :: a :: rest
  | stack, c => c :: stack

private theorem hullPush_ne_nil (stack : List TropTerm) (c : TropTerm) :
    hullPush stack c ≠ [] := by
  match stack with
  | [] => exact List.cons_ne_nil _ _
  | [_] => exact List.cons_ne_nil _ _
  | b :: a :: rest =>
    simp only [hullPush]
    split
    · exact hullPush_ne_nil (a :: rest) c
    · exact List.cons_ne_nil _ _

private theorem hullPush_head_eq (stack : List TropTerm) (c : TropTerm) :
    ∃ rest', hullPush stack c = c :: rest' := by
  match stack with
  | [] => exact ⟨[], rfl⟩
  | [a] => exact ⟨[a], rfl⟩
  | b :: a :: rest =>
    simp only [hullPush]
    split
    · exact hullPush_head_eq (a :: rest) c
    · exact ⟨b :: a :: rest, rfl⟩

private theorem hullPush_inv (stack : List TropTerm) (c : TropTerm)
    (hs : SlopesStrictDesc stack) (hc : CornersStrictDesc stack)
    (hgt : ∀ x ∈ stack, x.slope < c.slope) :
    SlopesStrictDesc (hullPush stack c) ∧
    CornersStrictDesc (hullPush stack c) ∧
    (∀ x ∈ hullPush stack c, x.slope ≤ c.slope) := by
  match stack with
  | [] =>
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    simp only [hullPush, List.mem_singleton] at hx; subst hx; exact Int.le_refl _
  | [a] =>
    have ha : a.slope < c.slope := hgt a (List.Mem.head _)
    refine ⟨⟨ha, trivial⟩, trivial, fun x hx => ?_⟩
    simp only [hullPush, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Int.le_refl _
    · omega
  | b :: a :: rest =>
    simp only [hullPush]
    split
    · have hc_tail : CornersStrictDesc (a :: rest) := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hc.2
      exact hullPush_inv (a :: rest) c hs.2 hc_tail
        (fun x hx => hgt x (List.Mem.tail _ hx))
    · rename_i hnot
      have hcor : cornerPt a b < cornerPt b c := Q.not_le.mp hnot
      have hbc : b.slope < c.slope := hgt b (List.Mem.head _)
      refine ⟨⟨hbc, hs⟩, ⟨hcor, hc⟩, fun x hx => ?_⟩
      cases hx with
      | head => exact Int.le_refl _
      | tail _ hx' => exact Int.le_of_lt (hgt x hx')

private theorem evalListTrop_hullPush (stack : List TropTerm) (c : TropTerm)
    (hs : SlopesStrictDesc stack) (hgt : ∀ x ∈ stack, x.slope < c.slope) (u : Q) :
    evalListTrop (hullPush stack c) u = Trop.tAdd (evalTermTrop c u) (evalListTrop stack u) := by
  match stack with
  | [] => simp [hullPush, evalListTrop]
  | [a] => simp [hullPush, evalListTrop]
  | b :: a :: rest =>
    simp only [hullPush]
    split
    · rename_i hle
      have hab : a.slope < b.slope := hs.1
      have hbc : b.slope < c.slope := hgt b (List.Mem.head _)
      have ih := evalListTrop_hullPush (a :: rest) c hs.2
        (fun x hx => hgt x (List.Mem.tail _ hx)) u
      rw [ih]
      simp only [evalListTrop, evalTermTrop_eq]
      -- Show max(c, max(a, rest)) = max(c, max(b, max(a, rest))) using dominance of b by max(a, c)
      have hdom : evalTerm b u ≤ Q.qmax (evalTerm a u) (evalTerm c u) :=
        term_dominated_of_corner_ge hab hbc hle u
      have hmax : Trop.tAdd (.fin (evalTerm c u)) (.fin (evalTerm a u)) =
                  Trop.tAdd (.fin (evalTerm c u))
                    (Trop.tAdd (.fin (evalTerm b u)) (.fin (evalTerm a u))) := by
        simp only [Trop.tAdd, Trop.fin.injEq]
        apply Q.le_antisymm
        · exact Q.qmax_le (Q.le_qmax_left _ _)
            (Q.le_trans (Q.le_qmax_right _ _) (Q.le_qmax_right _ _))
        · exact Q.qmax_le (Q.le_qmax_left _ _)
            (Q.qmax_le (by rw [Q.qmax_comm]; exact hdom) (Q.le_qmax_right _ _))
      calc
        Trop.tAdd (.fin (evalTerm c u)) (Trop.tAdd (.fin (evalTerm a u)) (evalListTrop rest u))
          = Trop.tAdd (Trop.tAdd (.fin (evalTerm c u)) (.fin (evalTerm a u))) (evalListTrop rest u) :=
              (Trop.tAdd_assoc _ _ _).symm
        _ = Trop.tAdd (Trop.tAdd (.fin (evalTerm c u))
              (Trop.tAdd (.fin (evalTerm b u)) (.fin (evalTerm a u)))) (evalListTrop rest u) := by
              rw [hmax]
        _ = Trop.tAdd (.fin (evalTerm c u))
              (Trop.tAdd (.fin (evalTerm b u))
                (Trop.tAdd (.fin (evalTerm a u)) (evalListTrop rest u))) := by
              rw [Trop.tAdd_assoc, Trop.tAdd_assoc]
    · simp [evalListTrop]

/-- Run monotone-chain scan over a strictly slope-ascending list. -/
def buildHullAcc (stack : List TropTerm) : List TropTerm → List TropTerm
  | [] => stack
  | c :: cs => buildHullAcc (hullPush stack c) cs

private theorem slopes_all_lt_of_asc {a : TropTerm} {cs : List TropTerm}
    (hasc : SlopesStrictAsc (a :: cs)) : ∀ x ∈ cs, a.slope < x.slope := by
  induction cs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    cases hx with
    | head => exact hasc.1
    | tail _ hx' => exact Int.lt_trans hasc.1 (ih hasc.2 x hx')

private theorem buildHullAcc_inv (stack cs : List TropTerm)
    (hs : SlopesStrictDesc stack) (hc : CornersStrictDesc stack)
    (hcs : SlopesStrictAsc cs)
    (hsep : ∀ x ∈ stack, ∀ y ∈ cs, x.slope < y.slope) :
    SlopesStrictDesc (buildHullAcc stack cs) ∧ CornersStrictDesc (buildHullAcc stack cs) := by
  induction cs generalizing stack with
  | nil => exact ⟨hs, hc⟩
  | cons c rest ih =>
    have hgt : ∀ x ∈ stack, x.slope < c.slope := fun x hx => hsep x hx c (List.Mem.head _)
    rcases hullPush_inv stack c hs hc hgt with ⟨hs', hc', hle'⟩
    have hrest_asc : SlopesStrictAsc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hcs.2
    have hsep' : ∀ x ∈ hullPush stack c, ∀ y ∈ rest, x.slope < y.slope := by
      intro x hx y hy
      exact Int.lt_of_le_of_lt (hle' x hx) (slopes_all_lt_of_asc hcs y hy)
    exact ih (hullPush stack c) hs' hc' hrest_asc hsep'

private theorem buildHullAcc_ne_nil (stack cs : List TropTerm)
    (hne : stack ≠ [] ∨ cs ≠ []) : buildHullAcc stack cs ≠ [] := by
  induction cs generalizing stack with
  | nil =>
    rcases hne with h | h
    · exact h
    · exact absurd rfl h
  | cons c rest ih =>
    exact ih (hullPush stack c) (Or.inl (hullPush_ne_nil stack c))

private theorem evalListTrop_buildHullAcc (stack cs : List TropTerm)
    (hs : SlopesStrictDesc stack) (hc : CornersStrictDesc stack)
    (hcs : SlopesStrictAsc cs)
    (hsep : ∀ x ∈ stack, ∀ y ∈ cs, x.slope < y.slope) (u : Q) :
    evalListTrop (buildHullAcc stack cs) u =
    Trop.tAdd (evalListTrop stack u) (evalListTrop cs u) := by
  induction cs generalizing stack with
  | nil => simp [buildHullAcc, evalListTrop, Trop.tAdd_zero_right]
  | cons c rest ih =>
    have hgt : ∀ x ∈ stack, x.slope < c.slope := fun x hx => hsep x hx c (List.Mem.head _)
    rcases hullPush_inv stack c hs hc hgt with ⟨hs', hc', hle'⟩
    have hrest_asc : SlopesStrictAsc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hcs.2
    have hsep' : ∀ x ∈ hullPush stack c, ∀ y ∈ rest, x.slope < y.slope := by
      intro x hx y hy
      exact Int.lt_of_le_of_lt (hle' x hx) (slopes_all_lt_of_asc hcs y hy)
    simp only [buildHullAcc, evalListTrop]
    rw [ih (hullPush stack c) hs' hc' hrest_asc hsep',
        evalListTrop_hullPush stack c hs hgt u,
        Trop.tAdd_comm (evalTermTrop c u), Trop.tAdd_assoc]

private theorem evalListTrop_append (l1 l2 : List TropTerm) (u : Q) :
    evalListTrop (l1 ++ l2) u = Trop.tAdd (evalListTrop l1 u) (evalListTrop l2 u) := by
  induction l1 with
  | nil => simp [evalListTrop, Trop.tAdd_zero_left]
  | cons a rest ih => simp [evalListTrop, ih, Trop.tAdd_assoc]

private theorem evalListTrop_reverse (l : List TropTerm) (u : Q) :
    evalListTrop l.reverse u = evalListTrop l u := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.reverse_cons, evalListTrop_append, ih]
    simp only [evalListTrop, Trop.tAdd_zero_right]
    exact Trop.tAdd_comm _ _

private theorem slopesStrictAsc_append_singleton {l : List TropTerm} {a : TropTerm}
    (hl : SlopesStrictAsc l) (hlast : ∀ x ∈ l, x.slope < a.slope) :
    SlopesStrictAsc (l ++ [a]) := by
  induction l with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨hlast x (List.Mem.head _), trivial⟩
    | cons y rest' =>
      exact ⟨hl.1, ih hl.2 (fun z hz => hlast z (List.Mem.tail _ hz))⟩

private theorem cornersStrictAsc_append_singleton {l : List TropTerm} {a : TropTerm}
    (hl : CornersStrictAsc l)
    (hlast : ∀ x y r, l.reverse = y :: x :: r → cornerPt x y < cornerPt y a) :
    CornersStrictAsc (l ++ [a]) := by
  induction l with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => trivial
    | cons y rest' =>
      cases rest' with
      | nil =>
        refine ⟨hlast x y [] ?_, trivial⟩
        rfl
      | cons z rest'' =>
        refine ⟨hl.1, ih hl.2 ?_⟩
        intro u v r hrev
        apply hlast u v (r ++ [x])
        have h1 : (x :: y :: z :: rest'').reverse = (y :: z :: rest'').reverse ++ [x] := by
          simp
        rw [h1, hrev]
        rfl

private theorem slopesStrictDesc_all_lt {b : TropTerm} {rest : List TropTerm}
    (hs : SlopesStrictDesc (b :: rest)) : ∀ x ∈ rest, x.slope < b.slope := by
  induction rest generalizing b with
  | nil => intro x hx; cases hx
  | cons a rest' ih =>
    intro x hx
    cases hx with
    | head => exact hs.1
    | tail _ hx' => exact Int.lt_trans (ih hs.2 x hx') hs.1

private theorem reverse_slopes_asc {l : List TropTerm} (hs : SlopesStrictDesc l) :
    SlopesStrictAsc l.reverse := by
  induction l with
  | nil => trivial
  | cons b rest ih =>
    rw [List.reverse_cons]
    have hrest : SlopesStrictDesc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hs.2
    exact slopesStrictAsc_append_singleton (ih hrest)
      (fun x hx => slopesStrictDesc_all_lt hs x (List.mem_reverse.mp hx))

private theorem reverse_corners_asc {l : List TropTerm} (hc : CornersStrictDesc l) :
    CornersStrictAsc l.reverse := by
  induction l with
  | nil => trivial
  | cons c rest ih =>
    rw [List.reverse_cons]
    have hrest : CornersStrictDesc rest := by
      cases rest with
      | nil => trivial
      | cons _ rest' =>
        cases rest' with
        | nil => trivial
        | cons _ _ => exact hc.2
    apply cornersStrictAsc_append_singleton (ih hrest)
    intro x y r hrev
    rw [List.reverse_reverse] at hrev
    rw [hrev] at hc
    exact hc.1

/-- Constructive Upper Convex Hull (Newton Polygon) of any 1D tropical polynomial `p`. -/
def upperHullList (p : TropPoly) : List TropTerm :=
  (buildHullAcc [] (sortDedup p.toList)).reverse

theorem upperHullList_isUpperHull (p : TropPoly) : IsUpperHull (upperHullList p) := by
  unfold upperHullList
  have hsd_ne : sortDedup p.toList ≠ [] := sortDedup_ne_nil (List.cons_ne_nil _ _)
  have hsd_asc : SlopesStrictAsc (sortDedup p.toList) := sortDedup_slopes_asc p.toList
  have hinv := buildHullAcc_inv [] (sortDedup p.toList) trivial trivial hsd_asc
    (fun _ hx => by cases hx)
  have hne : buildHullAcc [] (sortDedup p.toList) ≠ [] :=
    buildHullAcc_ne_nil [] (sortDedup p.toList) (Or.inr hsd_ne)
  refine ⟨?_, reverse_slopes_asc hinv.1, reverse_corners_asc hinv.2⟩
  intro hrev
  have := congrArg List.reverse hrev
  rw [List.reverse_reverse] at this
  exact hne this

theorem evalListTrop_upperHullList (p : TropPoly) (u : Q) :
    evalListTrop (upperHullList p) u = evalListTrop p.toList u := by
  unfold upperHullList
  rw [evalListTrop_reverse,
      evalListTrop_buildHullAcc [] (sortDedup p.toList) trivial trivial
        (sortDedup_slopes_asc p.toList) (fun _ hx => by cases hx) u]
  simp only [evalListTrop, Trop.tAdd_zero_left]
  exact evalListTrop_sortDedup p.toList u

/-- Convert a nonempty list into a `TropPoly`. -/
def ofNonemptyList (l : List TropTerm) (hne : l ≠ []) : TropPoly :=
  match l, hne with
  | h :: t, _ => ⟨h, t⟩

theorem ofNonemptyList_toList (l : List TropTerm) (hne : l ≠ []) :
    (ofNonemptyList l hne).toList = l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons h t => rfl

theorem ofNonemptyList_self (p : TropPoly) (hne : p.toList ≠ []) :
    ofNonemptyList p.toList hne = p := rfl

/-- Constructive Upper Convex Hull `upperHull p : TropPoly` (Newton Polygon of `p`). -/
def upperHull (p : TropPoly) : TropPoly :=
  ofNonemptyList (upperHullList p) (upperHullList_isUpperHull p).1

theorem upperHull_isUpperHull (p : TropPoly) : IsUpperHull (upperHull p).toList := by
  rw [upperHull, ofNonemptyList_toList]
  exact upperHullList_isUpperHull p

/-- Functional invariance of the Upper Convex Hull: `evalPoly (upperHull p) u = evalPoly p u`. -/
theorem evalPoly_upperHull (p : TropPoly) (u : Q) :
    evalPoly (upperHull p) u = evalPoly p u := by
  have h1 := evalPoly_eq_trop (upperHull p) u
  have h2 := evalPoly_eq_trop p u
  rw [upperHull, ofNonemptyList_toList, evalListTrop_upperHullList] at h1
  rw [h2] at h1
  exact Trop.fin.inj h1.symm

/-- Exact sorted list of tropical corners `V(p)` of a tropical polynomial `p`. -/
def corners (p : TropPoly) : List Q :=
  hullCorners (upperHull p).toList

/-- Leftmost slope `k_min(p)` of the Newton Polygon of `p`. -/
def minSlope (p : TropPoly) : Int :=
  (upperHull p).head.slope

/-- Rightmost slope `k_max(p)` of the Newton Polygon of `p`. -/
def maxSlope (p : TropPoly) : Int :=
  ((upperHull p).toList.getLast (upperHull_isUpperHull p).1).slope

/-- Tropical degree `deg(p) = k_max(p) - k_min(p)` (horizontal lattice width of Newton Polygon). -/
def tropDeg (p : TropPoly) : Nat :=
  (maxSlope p - minSlope p).toNat

/-! ### Exact Unimodal Evaluation & Newton-Polygon / Corner-Locus Bijection -/

private theorem hull_tail_lt_of_lt_first_corner {a b : TropTerm} {rest : List TropTerm}
    (hs : SlopesStrictAsc (a :: b :: rest)) (hc : CornersStrictAsc (a :: b :: rest))
    {u : Q} (hu : u < cornerPt a b) :
    ∀ w ∈ b :: rest, evalTerm w u < evalTerm a u := by
  induction rest generalizing a b with
  | nil =>
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw
    exact (evalTerm_gt_iff_cornerPt hs.1 u).mpr hu
  | cons c rest' ih =>
    intro w hw
    cases hw with
    | head => exact (evalTerm_gt_iff_cornerPt hs.1 u).mpr hu
    | tail _ hw' =>
      have hu' : u < cornerPt b c := Q.lt_trans hu hc.1
      have hwb : evalTerm w u < evalTerm b u := ih hs.2 hc.2 hu' w hw'
      have hba : evalTerm b u < evalTerm a u := (evalTerm_gt_iff_cornerPt hs.1 u).mpr hu
      exact Q.lt_trans hwb hba

private theorem hull_rest_lt_at_first_corner {a b : TropTerm} {rest : List TropTerm}
    (hs : SlopesStrictAsc (a :: b :: rest)) (hc : CornersStrictAsc (a :: b :: rest)) :
    ∀ w ∈ rest, evalTerm w (cornerPt a b) < evalTerm b (cornerPt a b) := by
  cases rest with
  | nil => intro w hw; cases hw
  | cons c rest' =>
    exact hull_tail_lt_of_lt_first_corner hs.2 hc.2 hc.1

/-- Complete 3-branch characterization of `evalPoly`, `leftSlope`, `rightSlope`, and `tropMult`
    on any upper convex hull `h :: t`. -/
theorem upperHull_slopes_and_mult :
    ∀ (l : List TropTerm) (hl : IsUpperHull l) (u : Q),
      let p := ofNonemptyList l hl.1
      (u ∈ hullCorners l ↔ 0 < tropMult p u) ∧
      (∀ (a b : TropTerm) (rest : List TropTerm), l = a :: b :: rest →
        (u < cornerPt a b →
          evalPoly p u = evalTerm a u ∧ leftSlope p u = a.slope ∧
          rightSlope p u = a.slope ∧ tropMult p u = 0) ∧
        (u = cornerPt a b →
          evalPoly p u = evalTerm a u ∧ evalPoly p u = evalTerm b u ∧
          leftSlope p u = a.slope ∧ rightSlope p u = b.slope ∧
          tropMult p u = (b.slope - a.slope).toNat) ∧
        (cornerPt a b < u →
          let p' := ofNonemptyList (b :: rest) (List.cons_ne_nil _ _)
          evalPoly p u = evalPoly p' u ∧ leftSlope p u = leftSlope p' u ∧
          rightSlope p u = rightSlope p' u ∧ tropMult p u = tropMult p' u)) := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl.1
  | cons a tail ih =>
    intro hl u
    cases tail with
    | nil =>
      -- Single vertex `[a]`: no corners, constant slope `a.slope`, mult = 0 everywhere.
      have hact : activeTerms (ofNonemptyList [a] hl.1) u = [a] := by
        simp [activeTerms, ofNonemptyList, TropPoly.toList, evalPoly, evalNE]
      have hls : leftSlope (ofNonemptyList [a] hl.1) u = a.slope := by
        simp [leftSlope, hact, minSlopeList]
      have hrs : rightSlope (ofNonemptyList [a] hl.1) u = a.slope := by
        simp [rightSlope, hact, maxSlopeList]
      have hm0 : tropMult (ofNonemptyList [a] hl.1) u = 0 := by
        simp [tropMult, hls, hrs]
      refine ⟨?_, fun _ _ _ heq => by cases heq⟩
      simp [hullCorners, hm0]
    | cons b rest =>
      have hl' : IsUpperHull (b :: rest) :=
        ⟨List.cons_ne_nil _ _, hl.2.1.2, by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hl.2.2.2⟩
      have ih_res := ih hl' u
      let p := ofNonemptyList (a :: b :: rest) hl.1
      let p' := ofNonemptyList (b :: rest) hl'.1
      have hbranch1 : u < cornerPt a b →
          evalPoly p u = evalTerm a u ∧ leftSlope p u = a.slope ∧
          rightSlope p u = a.slope ∧ tropMult p u = 0 := by
        intro hu
        have hlt := hull_tail_lt_of_lt_first_corner hl.2.1 hl.2.2 hu
        have heval : evalPoly p u = evalTerm a u := by
          apply Q.le_antisymm
          · rw [evalPoly_le_iff]
            intro w hw
            change w ∈ a :: b :: rest at hw
            cases hw with
            | head => exact Q.le_refl _
            | tail _ hw' => exact Q.le_of_lt (hlt w hw')
          · exact evalTerm_le_evalPoly (by simp [p, ofNonemptyList_toList]) u
        have hact : activeTerms p u = [a] := by
          have hnil : (b :: rest).filter (fun t => decide (evalTerm t u = evalPoly p u)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro w hw
            simp only [decide_eq_true_eq, heval]
            exact Q.ne_of_lt (hlt w hw)
          show (a :: b :: rest).filter (fun t => decide (evalTerm t u = evalPoly p u)) = [a]
          rw [List.filter_cons, heval]
          simp only [decide_eq_true_eq, ite_true]
          rw [← heval]
          exact congrArg (a :: ·) hnil
        have hls : leftSlope p u = a.slope := by simp [leftSlope, hact, minSlopeList]
        have hrs : rightSlope p u = a.slope := by simp [rightSlope, hact, maxSlopeList]
        exact ⟨heval, hls, hrs, by simp [tropMult, hls, hrs]⟩
      have hbranch2 : u = cornerPt a b →
          evalPoly p u = evalTerm a u ∧ evalPoly p u = evalTerm b u ∧
          leftSlope p u = a.slope ∧ rightSlope p u = b.slope ∧
          tropMult p u = (b.slope - a.slope).toNat := by
        intro hu
        subst hu
        have hab_eq : evalTerm a (cornerPt a b) = evalTerm b (cornerPt a b) :=
          (evalTerm_eq_iff_cornerPt hl.2.1.1 _).mpr rfl
        have hrest := hull_rest_lt_at_first_corner hl.2.1 hl.2.2
        have heval : evalPoly p (cornerPt a b) = evalTerm b (cornerPt a b) := by
          apply Q.le_antisymm
          · rw [evalPoly_le_iff]
            intro w hw
            simp only [p, ofNonemptyList_toList, List.mem_cons] at hw
            rcases hw with rfl | rfl | hw'
            · rw [hab_eq]; exact Q.le_refl _
            · exact Q.le_refl _
            · exact Q.le_of_lt (hrest w hw')
          · exact evalTerm_le_evalPoly (by simp [p, ofNonemptyList_toList]) _
        have hact : activeTerms p (cornerPt a b) = [a, b] := by
          have hnil : rest.filter (fun t => decide (evalTerm t (cornerPt a b) =
              evalPoly p (cornerPt a b))) = [] := by
            rw [List.filter_eq_nil_iff]
            intro w hw
            simp only [decide_eq_true_eq, heval]
            exact Q.ne_of_lt (hrest w hw)
          simp only [activeTerms, p, ofNonemptyList_toList, List.filter_cons, heval, hab_eq,
            decide_true, ite_true]
          rw [← heval]
          exact congrArg (fun l => a :: b :: l) hnil
        have hsl : a.slope < b.slope := hl.2.1.1
        have hls : leftSlope p (cornerPt a b) = a.slope := by
          simp only [leftSlope, hact, minSlopeList]
          exact Int.min_eq_left (Int.le_of_lt hsl)
        have hrs : rightSlope p (cornerPt a b) = b.slope := by
          simp only [rightSlope, hact, maxSlopeList]
          exact Int.max_eq_right (Int.le_of_lt hsl)
        exact ⟨heval.trans hab_eq.symm, heval, hls, hrs, by simp [tropMult, hls, hrs]⟩
      have hbranch3 : cornerPt a b < u →
          evalPoly p u = evalPoly p' u ∧ leftSlope p u = leftSlope p' u ∧
          rightSlope p u = rightSlope p' u ∧ tropMult p u = tropMult p' u := by
        intro hu
        have haltb : evalTerm a u < evalTerm b u := (evalTerm_lt_iff_cornerPt hl.2.1.1 u).mpr hu
        have hble : evalTerm b u ≤ evalPoly p' u :=
          evalTerm_le_evalPoly (by simp [p', ofNonemptyList_toList]) u
        have haltp' : evalTerm a u < evalPoly p' u := Q.lt_of_lt_of_le haltb hble
        have heval : evalPoly p u = evalPoly p' u := by
          show Q.qmax (evalTerm a u) (evalPoly p' u) = evalPoly p' u
          exact Q.qmax_eq_right (Q.le_of_lt haltp')
        have hact : activeTerms p u = activeTerms p' u := by
          show (a :: b :: rest).filter (fun t => decide (evalTerm t u = evalPoly p u)) =
               (b :: rest).filter (fun t => decide (evalTerm t u = evalPoly p' u))
          rw [heval, List.filter_cons]
          have hne : decide (evalTerm a u = evalPoly p' u) = false :=
            decide_eq_false (Q.ne_of_lt haltp')
          rw [hne]; rfl
        have hls : leftSlope p u = leftSlope p' u := by simp [leftSlope, hact]
        have hrs : rightSlope p u = rightSlope p' u := by simp [rightSlope, hact]
        exact ⟨heval, hls, hrs, by simp [tropMult, hls, hrs]⟩
      refine ⟨?_, fun a' b' rest' heq => by
        cases heq
        exact ⟨hbranch1, hbranch2, hbranch3⟩⟩
      -- Prove `u ∈ hullCorners (a :: b :: rest) ↔ 0 < tropMult p u`
      simp only [hullCorners, List.mem_cons]
      rcases Q.lt_trichotomy u (cornerPt a b) with hlt | rfl | hgt
      · have h0 := (hbranch1 hlt).2.2.2
        rw [h0]
        constructor
        · rintro (rfl | hmem)
          · exact absurd hlt (Q.lt_irrefl _)
          · -- Any corner in `hullCorners (b :: rest)` is > cornerPt a b > u!
            have hbig : cornerPt a b < u := by
              have hasc := hullCorners_strictAsc hl.2.2
              simp only [hullCorners] at hasc
              have : ∀ l : List Q, QListStrictAsc (cornerPt a b :: l) →
                  ∀ x ∈ l, cornerPt a b < x := by
                intro l'
                induction l' with
                | nil => intro _ x hx; cases hx
                | cons y ys ihy =>
                  intro ha' x hx
                  cases hx with
                  | head => exact ha'.1
                  | tail _ hx' =>
                    have ha'' : QListStrictAsc (cornerPt a b :: ys) := by
                      cases ys with
                      | nil => trivial
                      | cons z zs => exact ⟨Q.lt_trans ha'.1 ha'.2.1, ha'.2.2⟩
                    exact ihy ha'' x hx'
              exact this _ hasc u hmem
            exact absurd (Q.lt_trans hlt hbig) (Q.lt_irrefl _)
        · intro hpos; omega
      · have hm := (hbranch2 rfl).2.2.2.2
        have hsl : a.slope < b.slope := hl.2.1.1
        rw [hm]
        constructor
        · intro _; omega
        · intro _; exact Or.inl rfl
      · rcases hbranch3 hgt with ⟨_, _, _, hm⟩
        rw [hm]
        constructor
        · rintro (heq | hmem)
          · subst heq; exact absurd hgt (Q.lt_irrefl _)
          · exact ih_res.1.mp hmem
        · intro hpos
          exact Or.inr (ih_res.1.mpr hpos)

/-- **Newton-Polygon / Corner-Locus Exact Bijection**:
    For every 1D tropical polynomial `p` and every `u ∈ Q`,
    `u` belongs to the upper-hull corner list `corners p` iff `tropMult p u > 0`
    (equivalently, the maximum at `u` is achieved by at least two distinct slopes). -/
theorem newton_polygon_corner_duality (p : TropPoly) (u : Q) :
    u ∈ corners p ↔ 0 < tropMult p u := by
  have h1 := (upperHull_slopes_and_mult (upperHull p).toList (upperHull_isUpperHull p) u).1
  rw [ofNonemptyList_self] at h1
  have hmult := (slopes_eq_of_evalPoly_eq (evalPoly_upperHull p) u).2.2
  rw [hmult] at h1
  exact h1

/-- Exact edge-multiplicity formula on an upper hull: telescoping sum of corner multiplicities
    equals `lastSlope - firstSlope = tropDeg`. -/
private theorem sum_mult_upperHull :
    ∀ (l : List TropTerm) (hl : IsUpperHull l),
      let p := ofNonemptyList l hl.1
      ((hullCorners l).map (tropMult p)).sum =
      ((l.getLast hl.1).slope - (l.head hl.1).slope).toNat := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl.1
  | cons a tail ih =>
    intro hl
    cases tail with
    | nil => simp [hullCorners]
    | cons b rest =>
      have hl' : IsUpperHull (b :: rest) :=
        ⟨List.cons_ne_nil _ _, hl.2.1.2, by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hl.2.2.2⟩
      let p := ofNonemptyList (a :: b :: rest) hl.1
      let p' := ofNonemptyList (b :: rest) hl'.1
      have hhead_mult : tropMult p (cornerPt a b) = (b.slope - a.slope).toNat :=
        ((upperHull_slopes_and_mult _ hl (cornerPt a b)).2 a b rest rfl).2.1 rfl |>.2.2.2.2
      have htail_map : (hullCorners (b :: rest)).map (tropMult p) =
                       (hullCorners (b :: rest)).map (tropMult p') := by
        apply List.map_congr_left
        intro x hx
        -- Every x ∈ hullCorners (b :: rest) satisfies cornerPt a b < x
        have hgt : cornerPt a b < x := by
          have hasc := hullCorners_strictAsc hl.2.2
          simp only [hullCorners] at hasc
          have : ∀ l' : List Q, QListStrictAsc (cornerPt a b :: l') →
              ∀ y ∈ l', cornerPt a b < y := by
            intro l'
            induction l' with
            | nil => intro _ y hy; cases hy
            | cons z zs ihz =>
              intro ha' y hy
              cases hy with
              | head => exact ha'.1
              | tail _ hy' =>
                have ha'' : QListStrictAsc (cornerPt a b :: zs) := by
                  cases zs with
                  | nil => trivial
                  | cons w ws => exact ⟨Q.lt_trans ha'.1 ha'.2.1, ha'.2.2⟩
                exact ihz ha'' y hy'
          exact this _ hasc x hx
        exact ((upperHull_slopes_and_mult _ hl x).2 a b rest rfl).2.2 hgt |>.2.2.2
      change ((hullCorners (a :: b :: rest)).map (tropMult p)).sum =
             (((a :: b :: rest).getLast hl.1).slope - ((a :: b :: rest).head hl.1).slope).toNat
      simp only [hullCorners, List.map_cons, List.sum_cons]
      rw [hhead_mult, htail_map]
      have hih := ih hl'
      rw [hih]
      have hlast : (a :: b :: rest).getLast hl.1 = (b :: rest).getLast hl'.1 := rfl
      have hsl1 : a.slope < b.slope := hl.2.1.1
      have hsl2 : b.slope ≤ ((b :: rest).getLast hl'.1).slope := by
        have hmem : (b :: rest).getLast hl'.1 ∈ b :: rest := List.getLast_mem hl'.1
        rcases List.mem_cons.mp hmem with heqb | hmem'
        · rw [heqb]; exact Int.le_refl _
        · exact Int.le_of_lt (slopes_all_lt_of_asc hl'.2.1 _ hmem')
      rw [hlast]
      simp only [List.head_cons]
      omega

/-- **Telescoping Tropical Degree Theorem**:
    The sum of tropical multiplicities over the corner locus equals the exact tropical degree
    (horizontal lattice width of the Newton Polygon): `∑_{u ∈ V(p)} μ_p(u) = deg(p)`. -/
theorem sum_multiplicity_eq_tropDeg (p : TropPoly) :
    ((corners p).map (tropMult p)).sum = tropDeg p := by
  have h1 := sum_mult_upperHull (upperHull p).toList (upperHull_isUpperHull p)
  rw [ofNonemptyList_self] at h1
  have hmap : (corners p).map (tropMult p) = (corners p).map (tropMult (upperHull p)) := by
    apply List.map_congr_left
    intro u _
    exact (slopes_eq_of_evalPoly_eq (evalPoly_upperHull p) u).2.2.symm
  rw [hmap]
  exact h1

/-- Exact left-tail evaluation on an upper hull: for `u` at or below the first corner,
    `evalPoly` equals the leftmost Newton endpoint supporting line `k_min · u + c_left`. -/
theorem upperHull_left_tail (p : TropPoly) (u : Q)
    (hle : ∀ c ∈ corners p, u ≤ c) :
    evalPoly p u = evalTerm (upperHull p).head u := by
  rw [← evalPoly_upperHull p u]
  have hl := upperHull_isUpperHull p
  cases h : upperHull p with
  | mk a tail =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      have hmem : cornerPt a b ∈ corners p := by
        simp [corners, h, TropPoly.toList, hullCorners]
      have hu : u ≤ cornerPt a b := hle (cornerPt a b) hmem
      have hspec := (upperHull_slopes_and_mult (a :: b :: rest) (by simpa [h, TropPoly.toList] using hl) u).2
        a b rest rfl
      rcases Q.lt_trichotomy u (cornerPt a b) with hlt | heq | hgt
      · exact (hspec.1 hlt).1
      · exact (hspec.2.1 heq).1
      · exact absurd (Q.lt_of_le_of_lt hu hgt) (Q.lt_irrefl _)

/-- Exact right-tail evaluation on an upper hull: for `u` at or above all corners,
    `evalPoly` equals the rightmost Newton endpoint supporting line `k_max · u + c_right`. -/
private theorem upperHull_right_tail_aux :
    ∀ (l : List TropTerm) (hl : IsUpperHull l) (u : Q),
      (∀ c ∈ hullCorners l, c ≤ u) →
      evalPoly (ofNonemptyList l hl.1) u = evalTerm (l.getLast hl.1) u := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl.1
  | cons a tail ih =>
    intro hl u hge
    cases tail with
    | nil => rfl
    | cons b rest =>
      have hl' : IsUpperHull (b :: rest) :=
        ⟨List.cons_ne_nil _ _, hl.2.1.2, by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hl.2.2.2⟩
      have h0 : cornerPt a b ≤ u := hge (cornerPt a b) (by simp [hullCorners])
      have hspec := (upperHull_slopes_and_mult (a :: b :: rest) hl u).2 a b rest rfl
      rcases Q.lt_trichotomy (cornerPt a b) u with hgt | heq | hlt
      · rw [(hspec.2.2 hgt).1]
        exact ih hl' u (fun c hc => hge c (List.Mem.tail _ hc))
      · rw [(hspec.2.1 heq.symm).2.1]
        -- Since u = cornerPt a b and all corners ≤ u, rest must be empty!
        cases rest with
        | nil => rfl
        | cons c rest' =>
          have hcor : cornerPt a b < cornerPt b c := hl.2.2.1
          have hc_le : cornerPt b c ≤ cornerPt a b := by
            rw [heq]; exact hge (cornerPt b c) (by simp [hullCorners])
          exact absurd (Q.lt_of_lt_of_le hcor hc_le) (Q.lt_irrefl _)
      · exact absurd (Q.lt_of_le_of_lt h0 hlt) (Q.lt_irrefl _)

theorem upperHull_right_tail (p : TropPoly) (u : Q)
    (hge : ∀ c ∈ corners p, c ≤ u) :
    evalPoly p u = evalTerm ((upperHull p).toList.getLast (upperHull_isUpperHull p).1) u := by
  rw [← evalPoly_upperHull p u]
  have h1 := upperHull_right_tail_aux (upperHull p).toList (upperHull_isUpperHull p) u hge
  rwa [ofNonemptyList_self] at h1

/-- Minimum element of a list of rationals (or `0` if empty). -/
private def minQList : List Q → Q
  | [] => 0
  | [x] => x
  | x :: y :: rest => Q.qmin x (minQList (y :: rest))

private theorem minQList_le {l : List Q} {x : Q} (hx : x ∈ l) : minQList l ≤ x := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at hx; subst hx; exact Q.le_refl _
    | cons b rest' =>
      simp only [minQList]
      cases hx with
      | head => exact Q.qmin_le_left _ _
      | tail _ hx' => exact Q.le_trans (Q.qmin_le_right _ _) (ih hx')

/-- **Canonical Uniqueness of the Upper Convex Hull (Newton Polygon)**:
    Two upper convex hulls that represent the same piecewise-linear function are identical
    vertex-for-vertex. -/
theorem upperHull_list_unique :
    ∀ (l1 l2 : List TropTerm) (h1 : IsUpperHull l1) (h2 : IsUpperHull l2),
      (∀ u, evalPoly (ofNonemptyList l1 h1.1) u = evalPoly (ofNonemptyList l2 h2.1) u) →
      l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro _ h1; exact absurd rfl h1.1
  | cons a1 t1 ih =>
    intro l2 h1 h2 heq
    cases l2 with
    | nil => exact absurd rfl h2.1
    | cons a2 t2 =>
      -- Step 1: First vertices a1 and a2 must be identical (pick u strictly left of all corners!)
      let m := Q.qmin (minQList (hullCorners (a1 :: t1))) (minQList (hullCorners (a2 :: t2)))
      let u0 := m - 1
      let u1 := m - Q.ofInt 2
      have hleft1 : ∀ u, (∀ c ∈ hullCorners (a1 :: t1), u < c) →
          evalPoly (ofNonemptyList (a1 :: t1) h1.1) u = evalTerm a1 u := by
        intro u hu
        cases t1 with
        | nil => rfl
        | cons b1 r1 =>
          exact ((upperHull_slopes_and_mult _ h1 u).2 a1 b1 r1 rfl).1
            (hu (cornerPt a1 b1) (by simp [hullCorners])) |>.1
      have hleft2 : ∀ u, (∀ c ∈ hullCorners (a2 :: t2), u < c) →
          evalPoly (ofNonemptyList (a2 :: t2) h2.1) u = evalTerm a2 u := by
        intro u hu
        cases t2 with
        | nil => rfl
        | cons b2 r2 =>
          exact ((upperHull_slopes_and_mult _ h2 u).2 a2 b2 r2 rfl).1
            (hu (cornerPt a2 b2) (by simp [hullCorners])) |>.1
      have hu0_lt1 : ∀ c ∈ hullCorners (a1 :: t1), u0 < c := by
        intro c hc
        have hmle : m ≤ c := Q.le_trans (Q.qmin_le_left _ _) (minQList_le hc)
        have hlt : m - 1 < m := by
          rw [← Q.sub_pos]
          have : m - (m - 1) = 1 := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
                ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          rw [this, Q.pos_iff_num]; decide
        exact Q.lt_of_lt_of_le hlt hmle
      have hu0_lt2 : ∀ c ∈ hullCorners (a2 :: t2), u0 < c := by
        intro c hc
        have hmle : m ≤ c := Q.le_trans (Q.qmin_le_right _ _) (minQList_le hc)
        have hlt : m - 1 < m := by
          rw [← Q.sub_pos]
          have : m - (m - 1) = 1 := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
                ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          rw [this, Q.pos_iff_num]; decide
        exact Q.lt_of_lt_of_le hlt hmle
      have hu1_lt_u0 : u1 < u0 := by
        rw [← Q.sub_pos]
        have hdiff_eq : u0 - u1 = 1 := by
          show (m - 1) - (m - Q.ofInt 2) = 1
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
          have h12 : -1 + Q.ofInt 2 = (1 : Q) := by
            rw [Q.add_comm, ← Q.sub_eq_add_neg]
            show Q.ofInt 2 - Q.ofInt 1 = Q.ofInt 1
            rw [← Q.ofInt_sub]; rfl
          calc
            (m + -1) + (-m + Q.ofInt 2)
              = (m + -m) + (-1 + Q.ofInt 2) := by
                  rw [Q.add_assoc m (-1), ← Q.add_assoc (-1) (-m), Q.add_comm (-1) (-m),
                      Q.add_assoc (-m) (-1), ← Q.add_assoc m (-m)]
            _ = 0 + 1 := by rw [Q.add_neg_cancel, h12]
            _ = 1 := Q.zero_add 1
        rw [hdiff_eq, Q.pos_iff_num]; decide
      have he0 : evalTerm a1 u0 = evalTerm a2 u0 := by
        rw [← hleft1 u0 hu0_lt1, ← hleft2 u0 hu0_lt2]; exact heq u0
      have he1 : evalTerm a1 u1 = evalTerm a2 u1 := by
        rw [← hleft1 u1 (fun c hc => Q.lt_trans hu1_lt_u0 (hu0_lt1 c hc)),
            ← hleft2 u1 (fun c hc => Q.lt_trans hu1_lt_u0 (hu0_lt2 c hc))]
        exact heq u1
      have ha_eq : a1 = a2 := by
        have hdiff : evalTerm a1 u0 - evalTerm a1 u1 = evalTerm a2 u0 - evalTerm a2 u1 := by
          rw [he0, he1]
        have hsimp : ∀ t : TropTerm, evalTerm t u0 - evalTerm t u1 = Q.ofInt t.slope * (u0 - u1) := by
          intro t
          unfold evalTerm
          calc
            (Q.ofInt t.slope * u0 + t.const) - (Q.ofInt t.slope * u1 + t.const)
              = (Q.ofInt t.slope * u0 + t.const) + (-(Q.ofInt t.slope * u1) + -t.const) := by
                  rw [Q.sub_eq_add_neg, Q.neg_add]
            _ = Q.ofInt t.slope * u0 + (t.const + (-(Q.ofInt t.slope * u1) + -t.const)) :=
                  Q.add_assoc _ _ _
            _ = Q.ofInt t.slope * u0 + (-(Q.ofInt t.slope * u1) + (t.const + -t.const)) := by
                  rw [← Q.add_assoc t.const, Q.add_comm t.const, Q.add_assoc]
            _ = Q.ofInt t.slope * u0 + -(Q.ofInt t.slope * u1) := by
                  rw [Q.add_neg_cancel, Q.add_zero]
            _ = Q.ofInt t.slope * (u0 - u1) := by rw [← Q.sub_eq_add_neg, ← Q.mul_sub]
        rw [hsimp a1, hsimp a2] at hdiff
        have hdu : u0 - u1 ≠ 0 := (Q.ne_of_lt (Q.sub_pos.mpr hu1_lt_u0)).symm
        have hsl : a1.slope = a2.slope := Q.ofInt_inj (q_mul_right_cancel hdu hdiff)
        have hc : a1.const = a2.const := by
          unfold evalTerm at he0
          rw [hsl] at he0
          exact q_add_left_cancel he0
        cases a1; cases a2; simp only at hsl hc; subst hsl; subst hc; rfl
      subst ha_eq
      -- Step 2: Compare tails `t1` and `t2`
      cases t1 with
      | nil =>
        cases t2 with
        | nil => rfl
        | cons b2 r2 =>
          -- Corner `cornerPt a1 b2` has mult > 0 in l2, but mult = 0 in [a1]!
          have hm2 : 0 < tropMult (ofNonemptyList (a1 :: b2 :: r2) h2.1) (cornerPt a1 b2) :=
            (upperHull_slopes_and_mult _ h2 _).1.mp (by simp [hullCorners])
          have hm1 := (slopes_eq_of_evalPoly_eq heq (cornerPt a1 b2)).2.2
          have h0 : tropMult (ofNonemptyList [a1] h1.1) (cornerPt a1 b2) = 0 := by
            have hiff := (upperHull_slopes_and_mult [a1] h1 (cornerPt a1 b2)).1
            have hn : ¬ (cornerPt a1 b2 ∈ hullCorners [a1]) := by simp [hullCorners]
            have hnp : ¬ (0 < tropMult (ofNonemptyList [a1] h1.1) (cornerPt a1 b2)) :=
              fun hp => hn (hiff.mpr hp)
            omega
          omega
      | cons b1 r1 =>
        cases t2 with
        | nil =>
          have hm1 : 0 < tropMult (ofNonemptyList (a1 :: b1 :: r1) h1.1) (cornerPt a1 b1) :=
            (upperHull_slopes_and_mult _ h1 _).1.mp (by simp [hullCorners])
          have hm2 := (slopes_eq_of_evalPoly_eq heq (cornerPt a1 b1)).2.2
          have h0 : tropMult (ofNonemptyList [a1] h2.1) (cornerPt a1 b1) = 0 := by
            have hiff := (upperHull_slopes_and_mult [a1] h2 (cornerPt a1 b1)).1
            have hn : ¬ (cornerPt a1 b1 ∈ hullCorners [a1]) := by simp [hullCorners]
            have hnp : ¬ (0 < tropMult (ofNonemptyList [a1] h2.1) (cornerPt a1 b1)) :=
              fun hp => hn (hiff.mpr hp)
            omega
          omega
        | cons b2 r2 =>
          -- Both have a first corner; they must coincide and have equal right slopes!
          have hcor_eq : cornerPt a1 b1 = cornerPt a1 b2 := by
            have h1_in_2 : cornerPt a1 b1 ∈ hullCorners (a1 :: b2 :: r2) := by
              rw [(upperHull_slopes_and_mult _ h2 _).1,
                  ← (slopes_eq_of_evalPoly_eq heq _).2.2,
                  ← (upperHull_slopes_and_mult _ h1 _).1]
              simp [hullCorners]
            have h2_in_1 : cornerPt a1 b2 ∈ hullCorners (a1 :: b1 :: r1) := by
              rw [(upperHull_slopes_and_mult _ h1 _).1,
                  (slopes_eq_of_evalPoly_eq heq _).2.2,
                  ← (upperHull_slopes_and_mult _ h2 _).1]
              simp [hullCorners]
            have hmin : ∀ (x : Q) (xs : List Q), QListStrictAsc (x :: xs) → ∀ y ∈ x :: xs, x ≤ y := by
              intro x xs ha y hy
              cases hy with
              | head => exact Q.le_refl _
              | tail _ hy' =>
                induction xs generalizing x with
                | nil => cases hy'
                | cons z zs ihz =>
                  cases hy' with
                  | head => exact Q.le_of_lt ha.1
                  | tail _ hy'' =>
                    have ha' : QListStrictAsc (x :: zs) := by
                      cases zs with
                      | nil => trivial
                      | cons w ws => exact ⟨Q.lt_trans ha.1 ha.2.1, ha.2.2⟩
                    exact ihz x ha' hy''
            have hle1 : cornerPt a1 b2 ≤ cornerPt a1 b1 :=
              hmin _ _ (hullCorners_strictAsc h2.2.2) _ h1_in_2
            have hle2 : cornerPt a1 b1 ≤ cornerPt a1 b2 :=
              hmin _ _ (hullCorners_strictAsc h1.2.2) _ h2_in_1
            exact Q.le_antisymm hle2 hle1
          have hr1 := ((upperHull_slopes_and_mult _ h1 (cornerPt a1 b1)).2 a1 b1 r1 rfl).2.1 rfl
          have hr2 := ((upperHull_slopes_and_mult _ h2 (cornerPt a1 b1)).2 a1 b2 r2 rfl).2.1 hcor_eq
          have hrs_eq := (slopes_eq_of_evalPoly_eq heq (cornerPt a1 b1)).2.1
          have hbsl : b1.slope = b2.slope := by rw [← hr1.2.2.2.1, hrs_eq, hr2.2.2.2.1]
          have hbcst : b1.const = b2.const := by
            have hval : evalTerm b1 (cornerPt a1 b1) = evalTerm b2 (cornerPt a1 b1) := by
              rw [← hr1.2.1, heq (cornerPt a1 b1), hr2.2.1]
            unfold evalTerm at hval
            rw [hbsl] at hval
            exact q_add_left_cancel hval
          have hb_eq : b1 = b2 := by
            cases b1; cases b2; simp only at hbsl hbcst; subst hbsl; subst hbcst; rfl
          subst hb_eq
          have h1' : IsUpperHull (b1 :: r1) :=
            ⟨List.cons_ne_nil _ _, h1.2.1.2, by
              cases r1 with
              | nil => trivial
              | cons _ _ => exact h1.2.2.2⟩
          have h2' : IsUpperHull (b1 :: r2) :=
            ⟨List.cons_ne_nil _ _, h2.2.1.2, by
              cases r2 with
              | nil => trivial
              | cons _ _ => exact h2.2.2.2⟩
          have heq' : ∀ u, evalPoly (ofNonemptyList (b1 :: r1) h1'.1) u =
                           evalPoly (ofNonemptyList (b1 :: r2) h2'.1) u := by
            intro u
            by_cases hgt : cornerPt a1 b1 < u
            · have e1 := ((upperHull_slopes_and_mult _ h1 u).2 a1 b1 r1 rfl).2.2 hgt |>.1
              have e2 := ((upperHull_slopes_and_mult _ h2 u).2 a1 b1 r2 rfl).2.2 hgt |>.1
              rw [← e1, heq u, e2]
            · have hle : u ≤ cornerPt a1 b1 := Q.not_lt.mp hgt
              have hv1 : evalPoly (ofNonemptyList (b1 :: r1) h1'.1) u = evalTerm b1 u := by
                cases r1 with
                | nil => rfl
                | cons c1 s1 =>
                  have hlt : u < cornerPt b1 c1 := Q.lt_of_le_of_lt hle h1.2.2.1
                  exact ((upperHull_slopes_and_mult _ h1' u).2 b1 c1 s1 rfl).1 hlt |>.1
              have hv2 : evalPoly (ofNonemptyList (b1 :: r2) h2'.1) u = evalTerm b1 u := by
                cases r2 with
                | nil => rfl
                | cons c2 s2 =>
                  have hlt : u < cornerPt b1 c2 := Q.lt_of_le_of_lt hle h2.2.2.1
                  exact ((upperHull_slopes_and_mult _ h2' u).2 b1 c2 s2 rfl).1 hlt |>.1
              rw [hv1, hv2]
          have htail := ih (b1 :: r2) h1' h2' heq'
          exact congrArg (a1 :: ·) htail

theorem upperHull_unique {p q : TropPoly} (heq : ∀ u, evalPoly p u = evalPoly q u) :
    upperHull p = upperHull q := by
  have hl : (upperHull p).toList = (upperHull q).toList := by
    apply upperHull_list_unique _ _ (upperHull_isUpperHull p) (upperHull_isUpperHull q)
    intro u
    rw [ofNonemptyList_self, ofNonemptyList_self, evalPoly_upperHull, evalPoly_upperHull]
    exact heq u
  cases hp : upperHull p
  cases hq : upperHull q
  rw [hp, hq] at hl
  simp only [TropPoly.toList, List.cons.injEq] at hl
  rw [hl.1, hl.2]

/-! ## Part 4: Breakpoint 1-Cocycle Duality & Exact Canonical Decomposition Theorem -/

/-- Left slope of a tropical rational function `r = τ_+ - τ_-` at `u`. -/
def ratLeftSlope (r : TropRat) (u : Q) : Int :=
  leftSlope r.num u - leftSlope r.den u

/-- Right slope of a tropical rational function `r = τ_+ - τ_-` at `u`. -/
def ratRightSlope (r : TropRat) (u : Q) : Int :=
  rightSlope r.num u - rightSlope r.den u

/-- Slope-jump cocycle `J_r(u) = r'_+(u) - r'_-(u)` of a tropical rational function `r`. -/
def ratSlopeJump (r : TropRat) (u : Q) : Int :=
  ratRightSlope r u - ratLeftSlope r u

/-- Signed tropical multiplicity `μ_{τ_+}(u) - μ_{τ_-}(u)` of `r = (τ_+, τ_-)`. -/
def signedTropMult (r : TropRat) (u : Q) : Int :=
  (tropMult r.num u : Int) - (tropMult r.den u : Int)

theorem tropRat_has_leftDeriv (r : TropRat) (u : Q) :
    IsLeftDeriv (evalRat r) u (ratLeftSlope r u) :=
  isLeftDeriv_sub (tropPoly_has_leftDeriv r.num u) (tropPoly_has_leftDeriv r.den u)

theorem tropRat_has_rightDeriv (r : TropRat) (u : Q) :
    IsRightDeriv (evalRat r) u (ratRightSlope r u) :=
  isRightDeriv_sub (tropPoly_has_rightDeriv r.num u) (tropPoly_has_rightDeriv r.den u)

/-- **Headline Theorem (Corner-Locus / Breakpoint 1-Cocycle Duality)**:
    For any tropical rational function `r = (τ_+, τ_-)`, its exact slope-jump cocycle
    `J_r(u) = r'_+(u) - r'_-(u)` equals the signed tropical multiplicity `μ_{τ_+}(u) - μ_{τ_-}(u)`. -/
theorem tropical_corner_locus_eq_breakpoint_cocycle (r : TropRat) (u : Q) :
    IsLeftDeriv (evalRat r) u (ratLeftSlope r u) ∧
    IsRightDeriv (evalRat r) u (ratRightSlope r u) ∧
    ratSlopeJump r u = signedTropMult r u := by
  refine ⟨tropRat_has_leftDeriv r u, tropRat_has_rightDeriv r u, ?_⟩
  unfold ratSlopeJump ratRightSlope ratLeftSlope signedTropMult
  rw [tropMult_cast r.num u, tropMult_cast r.den u]
  omega

/-- Semantic form: for ANY piecewise-linear function `f = τ_+ - τ_-` with one-sided derivatives
    `kL, kR` at `u`, its slope-jump cocycle `kR - kL` equals `μ_{τ_+}(u) - μ_{τ_-}(u)`. -/
theorem tropical_corner_locus_eq_breakpoint_cocycle_semantic
    {f : Q → Q} {r : TropRat} (hf : ∀ u, f u = evalRat r u)
    {u : Q} {kL kR : Int} (hL : IsLeftDeriv f u kL) (hR : IsRightDeriv f u kR) :
    kR - kL = (tropMult r.num u : Int) - (tropMult r.den u : Int) := by
  have hkL : kL = ratLeftSlope r u :=
    isLeftDeriv_unique (isLeftDeriv_congr hf hL) (tropRat_has_leftDeriv r u)
  have hkR : kR = ratRightSlope r u :=
    isRightDeriv_unique (isRightDeriv_congr hf hR) (tropRat_has_rightDeriv r u)
  rw [hkL, hkR]
  exact (tropical_corner_locus_eq_breakpoint_cocycle r u).2.2

/-! ### Finitely-Supported Integer-Slope Piecewise-Linear Functions & Exact Canonical Decomposition -/

/-- A continuous piecewise-linear function with integer slopes and finitely many breakpoints:
    `f(u) = k0 · u + c0 + ∑_{(b, j) ∈ jumps} j · max(0, u - b)`. -/
structure PLInt where
  k0    : Int
  c0    : Q
  jumps : List (Q × Int)
  deriving DecidableEq

/-- Well-formedness: breakpoints strictly ascending and every slope jump non-zero. -/
def PLInt.WF (f : PLInt) : Prop :=
  QListStrictAsc (f.jumps.map Prod.fst) ∧ ∀ p ∈ f.jumps, p.2 ≠ 0

/-- Elementary hinge `j · max(0, u - b)`. -/
def evalHinge (b : Q) (j : Int) (u : Q) : Q :=
  Q.ofInt j * Q.qmax 0 (u - b)

/-- Sum of hinges over a jump list. -/
def evalJumps : List (Q × Int) → Q → Q
  | [], _ => 0
  | (b, j) :: rest, u => evalHinge b j u + evalJumps rest u

/-- Exact evaluation of a `PLInt` function at `u ∈ Q`. -/
def evalPL (f : PLInt) (u : Q) : Q :=
  Q.ofInt f.k0 * u + f.c0 + evalJumps f.jumps u

/-- Breakpoint list of `f`. -/
def PLInt.breakpoints (f : PLInt) : List Q :=
  f.jumps.map Prod.fst

/-- Number of breakpoints `B(f) = |V(f)|`. -/
def PLInt.breakpointCount (f : PLInt) : Nat :=
  f.jumps.length

/-- Exact total slope variation `V(f) = ∑_b |J_f(b)|`. -/
def PLInt.totalVariation (f : PLInt) : Nat :=
  (f.jumps.map (fun p => p.2.natAbs)).sum

/-- Lookup the jump cocycle value `J_f(u)` at `u ∈ Q` (`0` if `u` is not a breakpoint). -/
def jumpAtList : List (Q × Int) → Q → Int
  | [], _ => 0
  | (b, j) :: rest, u => if u = b then j else jumpAtList rest u

def PLInt.jumpAt (f : PLInt) (u : Q) : Int :=
  jumpAtList f.jumps u

/-- Strictly positive jump entries `(b, j)` with `j > 0`. -/
def posJumps (js : List (Q × Int)) : List (Q × Int) :=
  js.filter (fun p => decide (0 < p.2))

/-- Strictly negative jump entries `(b, -j)` with `j < 0`, stored with positive weight `-j > 0`. -/
def negJumps (js : List (Q × Int)) : List (Q × Int) :=
  (js.filter (fun p => decide (p.2 < 0))).map (fun p => (p.1, -p.2))

/-- Build the exact upper-hull vertex list from initial `(k, c)` and sorted positive jumps. -/
def hingesToHullList (k : Int) (c : Q) : List (Q × Int) → List TropTerm
  | [] => [⟨k, c⟩]
  | (b, w) :: rest => ⟨k, c⟩ :: hingesToHullList (k + w) (c - Q.ofInt w * b) rest

theorem hingesToHullList_ne_nil (k : Int) (c : Q) (js : List (Q × Int)) :
    hingesToHullList k c js ≠ [] := by
  cases js with
  | nil => exact List.cons_ne_nil _ _
  | cons p rest => exact List.cons_ne_nil _ _

/-- Construct the convex tropical polynomial from `(k, c)` and sorted positive jumps. -/
def hingesToPoly (k : Int) (c : Q) (js : List (Q × Int)) : TropPoly :=
  ofNonemptyList (hingesToHullList k c js) (hingesToHullList_ne_nil k c js)

/-- Canonical positive convex tropical polynomial `τ_+` (captures all positive jumps). -/
def decompPos (f : PLInt) : TropPoly :=
  hingesToPoly f.k0 f.c0 (posJumps f.jumps)

/-- Canonical negative convex tropical polynomial `τ_-` (captures all negative jumps). -/
def decompNeg (f : PLInt) : TropPoly :=
  hingesToPoly 0 0 (negJumps f.jumps)

/-- Canonical Tropical Rational Decomposition `f = τ_+ - τ_-`. -/
def canonicalDecomp (f : PLInt) : TropRat :=
  ⟨decompPos f, decompNeg f⟩

/-! ### Properties of `QListStrictAsc` and `hingesToPoly` -/

private theorem qListStrictAsc_all_lt {x : Q} {xs : List Q}
    (h : QListStrictAsc (x :: xs)) : ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy
    cases hy with
    | head => exact h.1
    | tail _ hy' => exact Q.lt_trans h.1 (ih h.2 y hy')

private theorem qListStrictAsc_filter {l : List (Q × Int)} (P : Q × Int → Bool)
    (h : QListStrictAsc (l.map Prod.fst)) :
    QListStrictAsc ((l.filter P).map Prod.fst) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    have hrest : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    simp only [List.filter_cons]
    cases hP : P a with
    | false => exact ih hrest
    | true =>
      have ih' := ih hrest
      cases hflt : rest.filter P with
      | nil => trivial
      | cons b bs =>
        rw [hflt] at ih'
        simp only [List.map_cons] at ih' ⊢
        have hbmem : b ∈ rest := (List.mem_filter.mp (by rw [hflt]; exact List.Mem.head _)).1
        have hlt : a.1 < b.1 :=
          qListStrictAsc_all_lt h b.1 (List.mem_map.mpr ⟨b, hbmem, rfl⟩)
        exact ⟨hlt, ih'⟩

private theorem cornerPt_hinge_step (k w : Int) (hw : 0 < w) (c b : Q) :
    cornerPt ⟨k, c⟩ ⟨k + w, c - Q.ofInt w * b⟩ = b := by
  unfold cornerPt
  have h1 : (k + w) - k = w := by omega
  have h2 : c - (c - Q.ofInt w * b) = Q.ofInt w * b := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
        ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have hwne : Q.ofInt w ≠ 0 := by
    have hpos : 0 < Q.ofInt w := by rw [Q.pos_iff_num, Q.ofInt_num]; omega
    exact (Q.ne_of_lt hpos).symm
  rw [h1, h2, Q.mul_comm (Q.ofInt w) b, Q.mul_div_cancel hwne]

private theorem hingesToHullList_head (k : Int) (c : Q) (js : List (Q × Int)) :
    (hingesToHullList k c js).head (hingesToHullList_ne_nil k c js) = ⟨k, c⟩ := by
  cases js <;> rfl

private theorem hingesToHullList_corners (k : Int) (c : Q) (js : List (Q × Int))
    (hpos : ∀ p ∈ js, 0 < p.2) :
    hullCorners (hingesToHullList k c js) = js.map Prod.fst := by
  induction js generalizing k c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hw : 0 < w := hpos (b, w) (List.Mem.head _)
    have hrest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
    have hrec := ih (k + w) (c - Q.ofInt w * b) hrest
    cases rest with
    | nil =>
      simp only [hingesToHullList, hullCorners, List.map_cons, List.map_nil]
      rw [cornerPt_hinge_step k w hw c b]
    | cons p2 rest2 =>
      rcases p2 with ⟨b2, w2⟩
      simp only [hingesToHullList, hullCorners, List.map_cons] at hrec ⊢
      rw [cornerPt_hinge_step k w hw c b, hrec]

private theorem hingesToHullList_isUpperHull (k : Int) (c : Q) (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hpos : ∀ p ∈ js, 0 < p.2) :
    IsUpperHull (hingesToHullList k c js) := by
  refine ⟨hingesToHullList_ne_nil k c js, ?_, ?_⟩
  · -- SlopesStrictAsc
    induction js generalizing k c with
    | nil => trivial
    | cons p rest ih =>
      rcases p with ⟨b, w⟩
      have hw : 0 < w := hpos (b, w) (List.Mem.head _)
      have hrest_pos : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
      have hrest_asc : QListStrictAsc (rest.map Prod.fst) := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hasc.2
      have hrec := ih (k + w) (c - Q.ofInt w * b) hrest_asc hrest_pos
      cases rest with
      | nil =>
        simp only [hingesToHullList, SlopesStrictAsc]
        exact ⟨by omega, trivial⟩
      | cons p2 rest2 =>
        rcases p2 with ⟨b2, w2⟩
        simp only [hingesToHullList, SlopesStrictAsc] at hrec ⊢
        exact ⟨by omega, hrec⟩
  · -- CornersStrictAsc
    induction js generalizing k c with
    | nil => trivial
    | cons p rest ih =>
      rcases p with ⟨b, w⟩
      have hw : 0 < w := hpos (b, w) (List.Mem.head _)
      have hrest_pos : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
      cases rest with
      | nil => trivial
      | cons p2 rest2 =>
        rcases p2 with ⟨b2, w2⟩
        have hw2 : 0 < w2 := hrest_pos (b2, w2) (List.Mem.head _)
        have hrec := ih (k + w) (c - Q.ofInt w * b) hasc.2 hrest_pos
        cases rest2 with
        | nil =>
          simp only [hingesToHullList, CornersStrictAsc]
          rw [cornerPt_hinge_step k w hw c b,
              cornerPt_hinge_step (k + w) w2 hw2 (c - Q.ofInt w * b) b2]
          exact ⟨hasc.1, trivial⟩
        | cons p3 rest3 =>
          rcases p3 with ⟨b3, w3⟩
          simp only [hingesToHullList, CornersStrictAsc] at hrec ⊢
          rw [cornerPt_hinge_step k w hw c b,
              cornerPt_hinge_step (k + w) w2 hw2 (c - Q.ofInt w * b) b2]
          exact ⟨hasc.1, hrec⟩

private theorem hingesToHullList_lastSlope (k : Int) (c : Q) (js : List (Q × Int)) :
    ((hingesToHullList k c js).getLast (hingesToHullList_ne_nil k c js)).slope =
    k + (js.map Prod.snd).sum := by
  induction js generalizing k c with
  | nil => simp [hingesToHullList]
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hlast : (hingesToHullList k c ((b, w) :: rest)).getLast
        (hingesToHullList_ne_nil k c ((b, w) :: rest)) =
        (hingesToHullList (k + w) (c - Q.ofInt w * b) rest).getLast
        (hingesToHullList_ne_nil _ _ _) := by
      simp only [hingesToHullList]
      exact List.getLast_cons (hingesToHullList_ne_nil _ _ _)
    rw [hlast, ih (k + w) (c - Q.ofInt w * b)]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem evalJumps_zero_of_all_ge {js : List (Q × Int)} {u : Q}
    (hle : ∀ p ∈ js, u ≤ p.1) : evalJumps js u = 0 := by
  induction js with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hb : u ≤ b := hle (b, w) (List.Mem.head _)
    have hsub : u - b ≤ 0 := by
      have h1 := Q.add_le_add_right hb (-b)
      rwa [Q.add_neg_cancel] at h1
    have hmax : Q.qmax 0 (u - b) = 0 := Q.qmax_eq_left hsub
    simp only [evalJumps, evalHinge, hmax, Q.mul_zero, Q.zero_add]
    exact ih (fun q hq => hle q (List.Mem.tail _ hq))

private theorem evalJumps_nonneg {js : List (Q × Int)} (hpos : ∀ p ∈ js, 0 < p.2) (u : Q) :
    0 ≤ evalJumps js u := by
  induction js with
  | nil => exact Q.le_refl 0
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hw : 0 ≤ Q.ofInt w := by
      rw [Q.nonneg_iff_num, Q.ofInt_num]
      have := hpos (b, w) (List.Mem.head _); omega
    have h1 : 0 ≤ evalHinge b w u := by
      unfold evalHinge
      have hq : (0 : Q) ≤ Q.qmax 0 (u - b) := Q.le_qmax_left _ _
      have := Q.mul_le_mul_of_nonneg_left hq hw
      rwa [Q.mul_zero] at this
    have h2 : 0 ≤ evalJumps rest u := ih (fun q hq => hpos q (List.Mem.tail _ hq))
    have hadd := Q.add_le_add h1 h2
    rwa [Q.zero_add] at hadd

/-- Exact functional evaluation of `hingesToPoly`: equals `k·u + c + ∑ w_i · max(0, u - b_i)`. -/
theorem evalPoly_hingesToPoly (k : Int) (c : Q) (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hpos : ∀ p ∈ js, 0 < p.2) (u : Q) :
    evalPoly (hingesToPoly k c js) u = Q.ofInt k * u + c + evalJumps js u := by
  induction js generalizing k c with
  | nil =>
    simp [hingesToPoly, hingesToHullList, ofNonemptyList, evalPoly, evalNE, evalTerm,
      evalJumps, Q.add_zero]
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hw : 0 < w := hpos (b, w) (List.Mem.head _)
    have hrest_pos : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
    have hrest_asc : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    have hrec := ih (k + w) (c - Q.ofInt w * b) hrest_asc hrest_pos
    have hstep_eval : evalPoly (hingesToPoly k c ((b, w) :: rest)) u =
        Q.qmax (evalTerm ⟨k, c⟩ u) (evalPoly (hingesToPoly (k + w) (c - Q.ofInt w * b) rest) u) := by
      cases rest with
      | nil => rfl
      | cons p2 rest2 => rfl
    rw [hstep_eval, hrec]
    have halg : Q.ofInt (k + w) * u + (c - Q.ofInt w * b) =
                Q.ofInt k * u + c + Q.ofInt w * (u - b) := by
      rw [Q.ofInt_add, Q.right_distrib, Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      calc
        Q.ofInt k * u + Q.ofInt w * u + (c + -(Q.ofInt w * b))
          = Q.ofInt k * u + (Q.ofInt w * u + (c + -(Q.ofInt w * b))) := Q.add_assoc _ _ _
        _ = Q.ofInt k * u + ((Q.ofInt w * u + c) + -(Q.ofInt w * b)) := by
              rw [← Q.add_assoc (Q.ofInt w * u)]
        _ = Q.ofInt k * u + ((c + Q.ofInt w * u) + -(Q.ofInt w * b)) := by
              rw [Q.add_comm (Q.ofInt w * u) c]
        _ = Q.ofInt k * u + (c + (Q.ofInt w * u + -(Q.ofInt w * b))) := by
              rw [Q.add_assoc c]
        _ = Q.ofInt k * u + c + (Q.ofInt w * u + -(Q.ofInt w * b)) := (Q.add_assoc _ _ _).symm
    rw [halg]
    unfold evalTerm
    simp only [evalJumps, evalHinge]
    by_cases hle : u ≤ b
    · have hrest0 : evalJumps rest u = 0 := by
        apply evalJumps_zero_of_all_ge
        intro q hq
        have hlt : b < q.1 := qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact Q.le_trans hle (Q.le_of_lt hlt)
      have hsub : u - b ≤ 0 := by
        have h1 := Q.add_le_add_right hle (-b)
        rwa [Q.add_neg_cancel] at h1
      have hmax0 : Q.qmax 0 (u - b) = 0 := Q.qmax_eq_left hsub
      have hw0 : 0 ≤ Q.ofInt w := by rw [Q.nonneg_iff_num, Q.ofInt_num]; omega
      have hprod : Q.ofInt w * (u - b) ≤ 0 := by
        have := Q.mul_le_mul_of_nonneg_left hsub hw0
        rwa [Q.mul_zero] at this
      rw [hrest0, hmax0, Q.add_zero, Q.mul_zero, Q.add_zero, Q.add_zero]
      apply Q.qmax_eq_left
      have := Q.add_le_add_left hprod (Q.ofInt k * u + c)
      rwa [Q.add_zero] at this
    · have hgt : b < u := Q.not_le.mp hle
      have hsub : 0 ≤ u - b := Q.sub_nonneg.mpr (Q.le_of_lt hgt)
      have hmax1 : Q.qmax 0 (u - b) = u - b := Q.qmax_eq_right hsub
      have hw0 : 0 ≤ Q.ofInt w := by rw [Q.nonneg_iff_num, Q.ofInt_num]; omega
      have hprod : 0 ≤ Q.ofInt w * (u - b) := by
        have := Q.mul_le_mul_of_nonneg_left hsub hw0
        rwa [Q.mul_zero] at this
      have hrnn : 0 ≤ evalJumps rest u := evalJumps_nonneg hrest_pos u
      have htot : 0 ≤ Q.ofInt w * (u - b) + evalJumps rest u := by
        have := Q.add_le_add hprod hrnn; rwa [Q.zero_add] at this
      rw [hmax1, Q.add_assoc (Q.ofInt k * u + c)]
      apply Q.qmax_eq_right
      have := Q.add_le_add_left htot (Q.ofInt k * u + c)
      rwa [Q.add_zero] at this

theorem upperHull_hingesToPoly (k : Int) (c : Q) (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hpos : ∀ p ∈ js, 0 < p.2) :
    upperHull (hingesToPoly k c js) = hingesToPoly k c js := by
  have hhull_p : IsUpperHull (hingesToPoly k c js).toList := by
    unfold hingesToPoly
    rw [ofNonemptyList_toList]
    exact hingesToHullList_isUpperHull k c js hasc hpos
  have hl : (upperHull (hingesToPoly k c js)).toList = (hingesToPoly k c js).toList := by
    apply upperHull_list_unique _ _ (upperHull_isUpperHull _) hhull_p
    intro u
    rw [ofNonemptyList_self, ofNonemptyList_self, evalPoly_upperHull]
  cases h1 : upperHull (hingesToPoly k c js)
  cases h2 : hingesToPoly k c js
  rw [h1, h2] at hl
  simp only [TropPoly.toList, List.cons.injEq] at hl
  rw [hl.1, hl.2]

theorem corners_hingesToPoly (k : Int) (c : Q) (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hpos : ∀ p ∈ js, 0 < p.2) :
    corners (hingesToPoly k c js) = js.map Prod.fst := by
  unfold corners
  rw [upperHull_hingesToPoly k c js hasc hpos, hingesToPoly, ofNonemptyList_toList]
  exact hingesToHullList_corners k c js hpos

private theorem list_getLast_congr {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (hn1 : l1 ≠ []) (hn2 : l2 ≠ []) : l1.getLast hn1 = l2.getLast hn2 := by
  subst h; rfl

private theorem sum_snd_nonneg (l : List (Q × Int)) (h : ∀ q ∈ l, 0 < q.2) :
    0 ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons q qs ih =>
    have hq : 0 < q.2 := h q (List.Mem.head _)
    have hqs := ih (fun x hx => h x (List.Mem.tail _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem tropDeg_hingesToPoly (k : Int) (c : Q) (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hpos : ∀ p ∈ js, 0 < p.2) :
    tropDeg (hingesToPoly k c js) = (js.map (fun p => p.2.natAbs)).sum := by
  unfold tropDeg maxSlope minSlope
  have huh := upperHull_hingesToPoly k c js hasc hpos
  have h1 : ((upperHull (hingesToPoly k c js)).toList.getLast
      (upperHull_isUpperHull _).1).slope = k + (js.map Prod.snd).sum := by
    have hlist : (upperHull (hingesToPoly k c js)).toList = hingesToHullList k c js := by
      rw [huh, hingesToPoly, ofNonemptyList_toList]
    rw [list_getLast_congr hlist (upperHull_isUpperHull _).1 (hingesToHullList_ne_nil k c js)]
    exact hingesToHullList_lastSlope k c js
  have h2 : (upperHull (hingesToPoly k c js)).head.slope = k := by
    rw [huh]
    have hhd : (hingesToPoly k c js).head =
        (hingesToHullList k c js).head (hingesToHullList_ne_nil k c js) := by
      cases js <;> rfl
    rw [hhd, hingesToHullList_head]
  rw [h1, h2]
  have hdiff : k + (js.map Prod.snd).sum - k = (js.map Prod.snd).sum := by omega
  rw [hdiff]
  clear h1 h2 hdiff huh hasc
  induction js with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hw : 0 < w := hpos (b, w) (List.Mem.head _)
    have hrest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
    have hsum_nn : 0 ≤ (rest.map Prod.snd).sum := sum_snd_nonneg rest hrest
    simp only [List.map_cons, List.sum_cons]
    have hih := ih hrest
    omega

private theorem posJumps_cons_pos (b : Q) {j : Int} (hj : 0 < j) (rest : List (Q × Int)) :
    posJumps ((b, j) :: rest) = (b, j) :: posJumps rest := by
  simp [posJumps, hj]

private theorem posJumps_cons_nonpos (b : Q) {j : Int} (hj : ¬ (0 < j)) (rest : List (Q × Int)) :
    posJumps ((b, j) :: rest) = posJumps rest := by
  simp [posJumps, hj]

private theorem negJumps_cons_neg (b : Q) {j : Int} (hj : j < 0) (rest : List (Q × Int)) :
    negJumps ((b, j) :: rest) = (b, -j) :: negJumps rest := by
  simp [negJumps, hj]

private theorem negJumps_cons_nonneg (b : Q) {j : Int} (hj : ¬ (j < 0)) (rest : List (Q × Int)) :
    negJumps ((b, j) :: rest) = negJumps rest := by
  simp [negJumps, hj]

private theorem evalJumps_split_pos_neg (js : List (Q × Int)) (hne : ∀ p ∈ js, p.2 ≠ 0) (u : Q) :
    evalJumps (posJumps js) u - evalJumps (negJumps js) u = evalJumps js u := by
  induction js with
  | nil => simp [posJumps, negJumps, evalJumps, Q.sub_self]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hjne : j ≠ 0 := hne (b, j) (List.Mem.head _)
    have hrec := ih (fun q hq => hne q (List.Mem.tail _ hq))
    by_cases hpos : 0 < j
    · have hnotneg : ¬ (j < 0) := by omega
      rw [posJumps_cons_pos b hpos rest, negJumps_cons_nonneg b hnotneg rest]
      simp only [evalJumps]
      rw [← hrec]
      simp only [Q.sub_eq_add_neg, Q.add_assoc]
    · have hneg : j < 0 := by omega
      rw [posJumps_cons_nonpos b hpos rest, negJumps_cons_neg b hneg rest]
      simp only [evalJumps]
      rw [← hrec]
      have hneg_hinge : -(evalHinge b (-j) u) = evalHinge b j u := by
        unfold evalHinge
        rw [Q.ofInt_neg, Q.neg_mul, Q.neg_neg]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, hneg_hinge]
      calc
        evalJumps (posJumps rest) u + (evalHinge b j u + -(evalJumps (negJumps rest) u))
          = (evalJumps (posJumps rest) u + evalHinge b j u) + -(evalJumps (negJumps rest) u) :=
              (Q.add_assoc _ _ _).symm
        _ = (evalHinge b j u + evalJumps (posJumps rest) u) + -(evalJumps (negJumps rest) u) := by
              rw [Q.add_comm (evalJumps (posJumps rest) u)]
        _ = evalHinge b j u + (evalJumps (posJumps rest) u + -(evalJumps (negJumps rest) u)) :=
              Q.add_assoc _ _ _

private theorem posJumps_wf {js : List (Q × Int)} (hasc : QListStrictAsc (js.map Prod.fst)) :
    QListStrictAsc ((posJumps js).map Prod.fst) ∧ ∀ p ∈ posJumps js, 0 < p.2 := by
  refine ⟨qListStrictAsc_filter _ hasc, fun p hp => ?_⟩
  have := (List.mem_filter.mp hp).2
  simpa using this

private theorem negJumps_wf {js : List (Q × Int)} (hasc : QListStrictAsc (js.map Prod.fst)) :
    QListStrictAsc ((negJumps js).map Prod.fst) ∧ ∀ p ∈ negJumps js, 0 < p.2 := by
  have hmap : (negJumps js).map Prod.fst = (js.filter (fun p => decide (p.2 < 0))).map Prod.fst := by
    unfold negJumps
    rw [List.map_map]
    rfl
  refine ⟨by rw [hmap]; exact qListStrictAsc_filter _ hasc, fun p hp => ?_⟩
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have hlt : q.2 < 0 := by simpa using (List.mem_filter.mp hq).2
  show 0 < -q.2; omega

private theorem length_pos_add_neg (js : List (Q × Int)) (hne : ∀ p ∈ js, p.2 ≠ 0) :
    (posJumps js).length + (negJumps js).length = js.length := by
  induction js with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hjne : j ≠ 0 := hne (b, j) (List.Mem.head _)
    have hih := ih (fun q hq => hne q (List.Mem.tail _ hq))
    by_cases hpos : 0 < j
    · have hnotneg : ¬ (j < 0) := by omega
      simp only [posJumps, negJumps, List.filter_cons, hpos, decide_true, hnotneg, decide_false,
        ite_true, Bool.false_eq_true, ite_false, List.length_cons, List.length_map] at hih ⊢
      omega
    · have hneg : j < 0 := by omega
      simp only [posJumps, negJumps, List.filter_cons, hpos, decide_false, hneg, decide_true,
        ite_true, Bool.false_eq_true, ite_false, List.length_cons, List.length_map, List.map_cons] at hih ⊢
      omega

private theorem var_pos_add_neg (js : List (Q × Int)) (hne : ∀ p ∈ js, p.2 ≠ 0) :
    ((posJumps js).map (fun p => p.2.natAbs)).sum +
    ((negJumps js).map (fun p => p.2.natAbs)).sum =
    (js.map (fun p => p.2.natAbs)).sum := by
  induction js with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hjne : j ≠ 0 := hne (b, j) (List.Mem.head _)
    have hih := ih (fun q hq => hne q (List.Mem.tail _ hq))
    by_cases hpos : 0 < j
    · have hnotneg : ¬ (j < 0) := by omega
      simp only [posJumps, negJumps, List.filter_cons, hpos, decide_true, hnotneg, decide_false,
        ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons] at hih ⊢
      omega
    · have hneg : j < 0 := by omega
      simp only [posJumps, negJumps, List.filter_cons, hpos, decide_false, hneg, decide_true,
        ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, Int.natAbs_neg] at hih ⊢
      omega

private theorem jumpAtList_zero_of_all_lt {l : List (Q × Int)} {u : Q}
    (hall : ∀ q ∈ l, u < q.1) : jumpAtList l u = 0 := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    have hlt : u < q.1 := hall q (List.Mem.head _)
    simp only [jumpAtList, Q.ne_of_lt hlt, ite_false]
    exact ih (fun x hx => hall x (List.Mem.tail _ hx))

/-- Exact multiplicity of `hingesToPoly k c js` at any `u ∈ Q` equals `jumpAtList js u`. -/
theorem tropMult_hingesToPoly (k : Int) (c : Q) (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hpos : ∀ p ∈ js, 0 < p.2) (u : Q) :
    (tropMult (hingesToPoly k c js) u : Int) = jumpAtList js u := by
  induction js generalizing k c with
  | nil =>
    have h0 : ¬ (u ∈ corners (hingesToPoly k c [])) := by
      rw [corners_hingesToPoly k c [] hasc hpos]; simp
    have hm : ¬ (0 < tropMult (hingesToPoly k c []) u) :=
      fun hp => h0 ((newton_polygon_corner_duality _ u).mpr hp)
    have hzero : tropMult (hingesToPoly k c []) u = 0 := by omega
    simp [jumpAtList, hzero]
  | cons p rest ih =>
    rcases p with ⟨b, w⟩
    have hw : 0 < w := hpos (b, w) (List.Mem.head _)
    have hrest_pos : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
    have hrest_asc : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    have hih := ih (k + w) (c - Q.ofInt w * b) hrest_asc hrest_pos
    have hhull := hingesToHullList_isUpperHull k c ((b, w) :: rest) hasc hpos
    have hcor : cornerPt ⟨k, c⟩ ⟨k + w, c - Q.ofInt w * b⟩ = b :=
      cornerPt_hinge_step k w hw c b
    have hcons_eq : hingesToHullList k c ((b, w) :: rest) =
        ⟨k, c⟩ :: ⟨k + w, c - Q.ofInt w * b⟩ ::
          (hingesToHullList (k + w) (c - Q.ofInt w * b) rest).tail := by
      cases rest with
      | nil => rfl
      | cons _ _ => rfl
    have hspec := (upperHull_slopes_and_mult _ hhull u).2
      ⟨k, c⟩ ⟨k + w, c - Q.ofInt w * b⟩
      (hingesToHullList (k + w) (c - Q.ofInt w * b) rest).tail hcons_eq
    rcases Q.lt_trichotomy u b with hlt | heq | hgt
    · have h0 := (hspec.1 (by rw [hcor]; exact hlt)).2.2.2
      have hne : u ≠ b := Q.ne_of_lt hlt
      have hj0 : jumpAtList rest u = 0 := by
        apply jumpAtList_zero_of_all_lt
        intro q hq
        exact Q.lt_trans hlt (qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
      show (tropMult (ofNonemptyList (hingesToHullList k c ((b, w) :: rest)) _) u : Int) = _
      rw [h0]
      simp [jumpAtList, hne, hj0]
    · subst heq
      have hm := (hspec.2.1 hcor.symm).2.2.2.2
      show (tropMult (ofNonemptyList (hingesToHullList k c ((u, w) :: rest)) _) u : Int) = _
      rw [hm]
      simp only [jumpAtList, ite_true]
      omega
    · have hm := (hspec.2.2 (by rw [hcor]; exact hgt)).2.2.2
      have hne : u ≠ b := (Q.ne_of_lt hgt).symm
      have hp_eq : ofNonemptyList (⟨k + w, c - Q.ofInt w * b⟩ ::
            (hingesToHullList (k + w) (c - Q.ofInt w * b) rest).tail) (List.cons_ne_nil _ _) =
          hingesToPoly (k + w) (c - Q.ofInt w * b) rest := by
        unfold hingesToPoly
        cases rest <;> rfl
      show (tropMult (ofNonemptyList (hingesToHullList k c ((b, w) :: rest)) _) u : Int) = _
      rw [hm, hp_eq, hih]
      simp [jumpAtList, hne]

/-- Exact jump lookup split for strictly ascending jump lists. -/
private theorem jumpAtList_pos_sub_neg_asc (js : List (Q × Int))
    (hasc : QListStrictAsc (js.map Prod.fst)) (hne : ∀ p ∈ js, p.2 ≠ 0) (u : Q) :
    jumpAtList (posJumps js) u - jumpAtList (negJumps js) u = jumpAtList js u := by
  induction js with
  | nil => simp [posJumps, negJumps, jumpAtList]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hjne : j ≠ 0 := hne (b, j) (List.Mem.head _)
    have hrest_asc : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    have hrec := ih hrest_asc (fun q hq => hne q (List.Mem.tail _ hq))
    by_cases hpos : 0 < j
    · have hnotneg : ¬ (j < 0) := by omega
      rw [posJumps_cons_pos b hpos rest, negJumps_cons_nonneg b hnotneg rest]
      simp only [jumpAtList]
      by_cases hub : u = b
      · subst hub
        have h0 : jumpAtList (negJumps rest) u = 0 := by
          apply jumpAtList_zero_of_all_lt
          intro q hq
          rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
          have hmem : q' ∈ rest := (List.mem_filter.mp hq').1
          exact qListStrictAsc_all_lt hasc q'.1 (List.mem_map.mpr ⟨q', hmem, rfl⟩)
        simp [h0]
      · simp only [hub, ite_false]; exact hrec
    · have hneg : j < 0 := by omega
      rw [posJumps_cons_nonpos b hpos rest, negJumps_cons_neg b hneg rest]
      simp only [jumpAtList]
      by_cases hub : u = b
      · subst hub
        have h0 : jumpAtList (posJumps rest) u = 0 := by
          apply jumpAtList_zero_of_all_lt
          intro q hq
          have hmem : q ∈ rest := (List.mem_filter.mp hq).1
          exact qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hmem, rfl⟩)
        simp [h0]
      · simp only [hub, ite_false]; exact hrec

/-- **Headline Theorem (Exact Canonical Tropical Decomposition Theorem)**:
    Every finitely-supported piecewise-linear function `f : PLInt` with integer slopes decomposes
    canonically into a difference `τ_+ - τ_-` of two convex tropical polynomials (`positive jumps → τ_+`,
    `negative jumps → τ_-`) with:
    1. Exact pointwise identity `evalRat (canonicalDecomp f) u = evalPL f u`,
    2. Disjoint corner loci `corners τ_+ ∩ corners τ_- = ∅`,
    3. Exact signed multiplicity = slope-jump cocycle `μ_{τ_+}(u) - μ_{τ_-}(u) = J_f(u)`,
    4. Exact total variation identity **`deg(τ_+) + deg(τ_-) = V(f)`**,
    5. Exact breakpoint count identity **`|V(τ_+)| + |V(τ_-)| = B(f)`**. -/
theorem exact_pl_tropical_decomposition (f : PLInt) (hwf : f.WF) :
    let τp := decompPos f
    let τm := decompNeg f
    (∀ u : Q, evalPoly τp u - evalPoly τm u = evalPL f u) ∧
    (∀ u : Q, ¬ (u ∈ corners τp ∧ u ∈ corners τm)) ∧
    (∀ u : Q, (tropMult τp u : Int) - (tropMult τm u : Int) = f.jumpAt u) ∧
    tropDeg τp + tropDeg τm = f.totalVariation ∧
    (corners τp).length + (corners τm).length = f.breakpointCount := by
  have hp_wf := posJumps_wf hwf.1
  have hm_wf := negJumps_wf hwf.1
  have heval : ∀ u : Q, evalPoly (decompPos f) u - evalPoly (decompNeg f) u = evalPL f u := by
    intro u
    unfold decompPos decompNeg evalPL
    rw [evalPoly_hingesToPoly f.k0 f.c0 (posJumps f.jumps) hp_wf.1 hp_wf.2 u,
        evalPoly_hingesToPoly 0 0 (negJumps f.jumps) hm_wf.1 hm_wf.2 u]
    have h0 : Q.ofInt 0 * u + 0 = 0 := by
      change (0 : Q) * u + 0 = 0
      rw [Q.zero_mul, Q.zero_add]
    rw [h0, Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, ← Q.sub_eq_add_neg,
        evalJumps_split_pos_neg f.jumps hwf.2 u]
  have hdisj : ∀ u : Q, ¬ (u ∈ corners (decompPos f) ∧ u ∈ corners (decompNeg f)) := by
    intro u ⟨h1, h2⟩
    rw [decompPos, corners_hingesToPoly _ _ _ hp_wf.1 hp_wf.2] at h1
    rw [decompNeg, corners_hingesToPoly _ _ _ hm_wf.1 hm_wf.2] at h2
    rcases List.mem_map.mp h1 with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨p2, hp2, hp2eq⟩
    rcases List.mem_filter.mp hp1 with ⟨hm1, hgt0⟩
    rcases List.mem_map.mp hp2 with ⟨q2, hq2, rfl⟩
    rcases List.mem_filter.mp hq2 with ⟨hm2, hlt0⟩
    have hgt : 0 < p1.2 := by simpa using hgt0
    have hlt : q2.2 < 0 := by simpa using hlt0
    -- In a strictly ascending list, equal first coordinates imply identical entries!
    have huniq : ∀ (l : List (Q × Int)), QListStrictAsc (l.map Prod.fst) →
        ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
      intro l
      induction l with
      | nil => intro _ x hx; cases hx
      | cons a rest ih =>
        intro hasc x hx y hy hfst
        have hrest : QListStrictAsc (rest.map Prod.fst) := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hasc.2
        cases hx with
        | head =>
          cases hy with
          | head => rfl
          | tail _ hy' =>
            have hlt' : a.1 < y.1 := qListStrictAsc_all_lt hasc y.1 (List.mem_map.mpr ⟨y, hy', rfl⟩)
            rw [hfst] at hlt'; exact absurd hlt' (Q.lt_irrefl _)
        | tail _ hx' =>
          cases hy with
          | head =>
            have hlt' : a.1 < x.1 := qListStrictAsc_all_lt hasc x.1 (List.mem_map.mpr ⟨x, hx', rfl⟩)
            rw [← hfst] at hlt'; exact absurd hlt' (Q.lt_irrefl _)
          | tail _ hy' => exact ih hrest x hx' y hy' hfst
    have heq := huniq f.jumps hwf.1 p1 hm1 q2 hm2 hp2eq.symm
    rw [heq] at hgt; omega
  have hmult : ∀ u : Q, (tropMult (decompPos f) u : Int) - (tropMult (decompNeg f) u : Int) =
      f.jumpAt u := by
    intro u
    unfold decompPos decompNeg PLInt.jumpAt
    rw [tropMult_hingesToPoly _ _ _ hp_wf.1 hp_wf.2 u,
        tropMult_hingesToPoly _ _ _ hm_wf.1 hm_wf.2 u]
    exact jumpAtList_pos_sub_neg_asc f.jumps hwf.1 hwf.2 u
  have hdeg : tropDeg (decompPos f) + tropDeg (decompNeg f) = f.totalVariation := by
    unfold decompPos decompNeg PLInt.totalVariation
    rw [tropDeg_hingesToPoly _ _ _ hp_wf.1 hp_wf.2,
        tropDeg_hingesToPoly _ _ _ hm_wf.1 hm_wf.2]
    exact var_pos_add_neg f.jumps hwf.2
  have hcnt : (corners (decompPos f)).length + (corners (decompNeg f)).length =
      f.breakpointCount := by
    unfold decompPos decompNeg PLInt.breakpointCount
    rw [corners_hingesToPoly _ _ _ hp_wf.1 hp_wf.2,
        corners_hingesToPoly _ _ _ hm_wf.1 hm_wf.2,
        List.length_map, List.length_map]
    exact length_pos_add_neg f.jumps hwf.2
  exact ⟨heval, hdisj, hmult, hdeg, hcnt⟩

/-! ### Global Minimality of the Canonical Tropical Decomposition -/

private theorem qListStrictAsc_nodup {l : List Q} (h : QListStrictAsc l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    have hrest : QListStrictAsc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hrest⟩
    exact Q.lt_irrefl x (qListStrictAsc_all_lt h x hmem)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.Mem.head _)
    let l2' := l2.erase a
    have hsub' : ∀ x ∈ rest, x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail _ hx))
    have hih := ih l2' hnd.2 hsub'
    have hlen : l2'.length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_subset_sum_le {α : Type} [DecidableEq α] (g1 g2 : α → Nat) :
    ∀ (l1 l2 : List α), l1.Nodup →
      (∀ x ∈ l1, x ∈ l2) → (∀ x ∈ l1, g1 x ≤ g2 x) →
      (l1.map g1).sum ≤ (l2.map g2).sum := by
  intro l1
  induction l1 with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro l2 hnd hsub hle
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.Mem.head _)
    let l2' := l2.erase a
    have hsub' : ∀ x ∈ rest, x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail _ hx))
    have hih := ih l2' hnd.2 hsub' (fun x hx => hle x (List.Mem.tail _ hx))
    have hsum_erase : g2 a + (l2'.map g2).sum = (l2.map g2).sum := by
      clear ih hnd hsub hsub' hih hle
      induction l2 with
      | nil => cases ha
      | cons b bs ihb =>
        by_cases hab : b = a
        · subst hab
          simp [l2', List.erase_cons_head]
        · have ha' : a ∈ bs := by
            cases ha with
            | head => exact absurd rfl hab
            | tail _ h' => exact h'
          have hbeq : (b == a) = false := beq_false_of_ne hab
          have herase : (b :: bs).erase a = b :: bs.erase a := by
            simp [hbeq]
          have hrec := ihb ha'
          simp only [l2', herase, List.map_cons, List.sum_cons] at hrec ⊢
          omega
    have hga : g1 a ≤ g2 a := hle a (List.Mem.head _)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Global Minimality of the Canonical Tropical Decomposition**:
    For ANY tropical rational representation `r = (σ_+, σ_-)` of a well-formed `f : PLInt`,
    the canonical decomposition `(τ_+, τ_-)` achieves the exact minimum multiplicity at every point,
    the exact minimum total tropical degree `V(f)`, and the exact minimum corner count `B(f)`. -/
theorem canonical_decomp_minimal (f : PLInt) (hwf : f.WF) (r : TropRat)
    (heq : ∀ u : Q, evalRat r u = evalPL f u) :
    (∀ u : Q, tropMult (decompPos f) u ≤ tropMult r.num u ∧
              tropMult (decompNeg f) u ≤ tropMult r.den u) ∧
    f.totalVariation ≤ tropDeg r.num + tropDeg r.den ∧
    f.breakpointCount ≤ (corners r.num).length + (corners r.den).length := by
  have hdec := exact_pl_tropical_decomposition f hwf
  have hmult_le : ∀ u : Q, tropMult (decompPos f) u ≤ tropMult r.num u ∧
      tropMult (decompNeg f) u ≤ tropMult r.den u := by
    intro u
    have hrat_eq : ∀ x, evalRat r x = evalRat (canonicalDecomp f) x := fun x => by
      rw [heq x]; exact (hdec.1 x).symm
    have hcoc := tropical_corner_locus_eq_breakpoint_cocycle_semantic hrat_eq
      (tropRat_has_leftDeriv r u) (tropRat_has_rightDeriv r u)
    have hcoc_r := (tropical_corner_locus_eq_breakpoint_cocycle r u).2.2
    have hsame : (tropMult r.num u : Int) - (tropMult r.den u : Int) =
                 (tropMult (decompPos f) u : Int) - (tropMult (decompNeg f) u : Int) :=
      hcoc_r.symm.trans hcoc
    have hdisj := hdec.2.1 u
    by_cases hp : 0 < tropMult (decompPos f) u
    · have hnotm : ¬ (0 < tropMult (decompNeg f) u) := fun hm =>
        hdisj ⟨(newton_polygon_corner_duality _ u).mpr hp,
               (newton_polygon_corner_duality _ u).mpr hm⟩
      omega
    · have hzero : tropMult (decompPos f) u = 0 := by omega
      omega
  have hsub_num : ∀ u ∈ corners (decompPos f), u ∈ corners r.num := by
    intro u hu
    rw [newton_polygon_corner_duality] at hu ⊢
    have := (hmult_le u).1; omega
  have hsub_den : ∀ u ∈ corners (decompNeg f), u ∈ corners r.den := by
    intro u hu
    rw [newton_polygon_corner_duality] at hu ⊢
    have := (hmult_le u).2; omega
  have hnd_pos : (corners (decompPos f)).Nodup :=
    qListStrictAsc_nodup (hullCorners_strictAsc (upperHull_isUpperHull _).2.2)
  have hnd_neg : (corners (decompNeg f)).Nodup :=
    qListStrictAsc_nodup (hullCorners_strictAsc (upperHull_isUpperHull _).2.2)
  have hdeg_pos : tropDeg (decompPos f) ≤ tropDeg r.num := by
    rw [← sum_multiplicity_eq_tropDeg, ← sum_multiplicity_eq_tropDeg]
    exact nodup_subset_sum_le (tropMult (decompPos f)) (tropMult r.num)
      _ _ hnd_pos hsub_num (fun u _ => (hmult_le u).1)
  have hdeg_neg : tropDeg (decompNeg f) ≤ tropDeg r.den := by
    rw [← sum_multiplicity_eq_tropDeg, ← sum_multiplicity_eq_tropDeg]
    exact nodup_subset_sum_le (tropMult (decompNeg f)) (tropMult r.den)
      _ _ hnd_neg hsub_den (fun u _ => (hmult_le u).2)
  have hlen_pos : (corners (decompPos f)).length ≤ (corners r.num).length :=
    nodup_subset_length_le _ _ hnd_pos hsub_num
  have hlen_neg : (corners (decompNeg f)).length ≤ (corners r.den).length :=
    nodup_subset_length_le _ _ hnd_neg hsub_den
  refine ⟨hmult_le, ?_, ?_⟩
  · rw [← hdec.2.2.2.1]; omega
  · rw [← hdec.2.2.2.2]; omega

/-! ## Part 5: Tropical Minkowski-Sum Theorem & Newton-Polygon Bounding Box -/

/-- The exact Newton Polygon (upper-hull hypograph in `(slope, intercept)` space)
    defined by Legendre-Fenchel convex duality:
    `(k, c) ∈ NP(p)` iff `minSlope p ≤ k ≤ maxSlope p` and `k·u + c ≤ τ_p(u)` for all `u`. -/
def InNewtonPolygon (p : TropPoly) (k c : Q) : Prop :=
  Q.ofInt (minSlope p) ≤ k ∧ k ≤ Q.ofInt (maxSlope p) ∧
  ∀ u : Q, k * u + c ≤ evalPoly p u

private theorem mem_insertDedup_subset {t x : TropTerm} {l : List TropTerm}
    (hx : x ∈ insertDedup t l) : x = t ∨ x ∈ l := by
  induction l with
  | nil =>
    simp only [insertDedup, List.mem_singleton] at hx
    exact Or.inl hx
  | cons a rest ih =>
    simp only [insertDedup] at hx
    split at hx
    · cases hx with
      | head => exact Or.inl rfl
      | tail _ h' => exact Or.inr h'
    · split at hx
      · rename_i _ heq
        cases hx with
        | head =>
          unfold Q.qmax
          by_cases hle : t.const ≤ a.const
          · rw [if_pos hle]; exact Or.inr (List.Mem.head _)
          · rw [if_neg hle]
            left
            cases t; cases a; simp only at heq; subst heq; rfl
        | tail _ h' => exact Or.inr (List.Mem.tail _ h')
      · cases hx with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ h' =>
          rcases ih h' with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (List.Mem.tail _ hm)

private theorem mem_sortDedup_subset {x : TropTerm} {l : List TropTerm}
    (hx : x ∈ sortDedup l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons t ts ih =>
    simp only [sortDedup] at hx
    rcases mem_insertDedup_subset hx with rfl | hm
    · exact List.Mem.head _
    · exact List.Mem.tail _ (ih hm)

private theorem mem_hullPush_subset {x c : TropTerm} {stack : List TropTerm}
    (hx : x ∈ hullPush stack c) : x = c ∨ x ∈ stack := by
  match stack with
  | [] =>
    simp only [hullPush, List.mem_singleton] at hx
    exact Or.inl hx
  | [a] =>
    simp only [hullPush, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (List.Mem.head _)
  | b :: a :: rest =>
    simp only [hullPush] at hx
    split at hx
    · rcases mem_hullPush_subset hx with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (List.Mem.tail _ hm)
    · cases hx with
      | head => exact Or.inl rfl
      | tail _ h' => exact Or.inr h'

private theorem mem_buildHullAcc_subset {x : TropTerm} {stack cs : List TropTerm}
    (hx : x ∈ buildHullAcc stack cs) : x ∈ stack ∨ x ∈ cs := by
  induction cs generalizing stack with
  | nil => exact Or.inl hx
  | cons c rest ih =>
    simp only [buildHullAcc] at hx
    rcases ih hx with hm | hm
    · rcases mem_hullPush_subset hm with rfl | hs
      · exact Or.inr (List.Mem.head _)
      · exact Or.inl hs
    · exact Or.inr (List.Mem.tail _ hm)

/-- Every vertex of the Upper Convex Hull `upperHull p` is an original term of `p`. -/
theorem mem_upperHull_toList {p : TropPoly} {v : TropTerm}
    (hv : v ∈ (upperHull p).toList) : v ∈ p.toList := by
  rw [upperHull, ofNonemptyList_toList] at hv
  unfold upperHullList at hv
  rw [List.mem_reverse] at hv
  rcases mem_buildHullAcc_subset hv with hnil | hsd
  · cases hnil
  · exact mem_sortDedup_subset hsd

/-- Exact left/right slopes and multiplicities under tropical multiplication `p ⊙ q`. -/
theorem slopes_tMul (p q : TropPoly) (u : Q) :
    leftSlope (p.tMul q) u = leftSlope p u + leftSlope q u ∧
    rightSlope (p.tMul q) u = rightSlope p u + rightSlope q u ∧
    tropMult (p.tMul q) u = tropMult p u + tropMult q u := by
  have heval : ∀ x, evalPoly (p.tMul q) x = evalPoly p x + evalPoly q x := evalPoly_tMul p q
  have hL : leftSlope (p.tMul q) u = leftSlope p u + leftSlope q u :=
    isLeftDeriv_unique
      (isLeftDeriv_congr heval (tropPoly_has_leftDeriv (p.tMul q) u))
      (isLeftDeriv_add (tropPoly_has_leftDeriv p u) (tropPoly_has_leftDeriv q u))
  have hR : rightSlope (p.tMul q) u = rightSlope p u + rightSlope q u :=
    isRightDeriv_unique
      (isRightDeriv_congr heval (tropPoly_has_rightDeriv (p.tMul q) u))
      (isRightDeriv_add (tropPoly_has_rightDeriv p u) (tropPoly_has_rightDeriv q u))
  have hM : tropMult (p.tMul q) u = tropMult p u + tropMult q u := by
    have h1 := tropMult_cast (p.tMul q) u
    have h2 := tropMult_cast p u
    have h3 := tropMult_cast q u
    omega
  exact ⟨hL, hR, hM⟩

private theorem maxQList_ge {l : List Q} :
    ∃ M : Q, ∀ x ∈ l, x ≤ M := by
  induction l with
  | nil => exact ⟨0, fun _ hx => by cases hx⟩
  | cons a rest ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨Q.qmax a M, fun x hx => ?_⟩
    cases hx with
    | head => exact Q.le_qmax_left _ _
    | tail _ hx' => exact Q.le_trans (hM x hx') (Q.le_qmax_right _ _)

private theorem minQList_exists_lt (l : List Q) :
    ∃ u : Q, ∀ c ∈ l, u < c := by
  refine ⟨minQList l - 1, fun c hc => ?_⟩
  have hle : minQList l ≤ c := minQList_le hc
  have hlt : minQList l - 1 < minQList l := by
    rw [← Q.sub_pos]
    have h1 : minQList l - (minQList l - 1) = 1 := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rw [h1, Q.pos_iff_num]; decide
  exact Q.lt_of_lt_of_le hlt hle

private theorem maxQList_exists_gt (l : List Q) :
    ∃ u : Q, ∀ c ∈ l, c < u := by
  rcases maxQList_ge (l := l) with ⟨M, hM⟩
  refine ⟨M + 1, fun c hc => ?_⟩
  have hlt : M < M + 1 := by
    rw [← Q.sub_pos]
    have h1 : (M + 1) - M = 1 := by
      rw [Q.sub_eq_add_neg, Q.add_comm M 1, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [h1, Q.pos_iff_num]; decide
  exact Q.lt_of_le_of_lt (hM c hc) hlt

private theorem leftSlope_eq_minSlope_of_all_lt (p : TropPoly) (u : Q)
    (hlt : ∀ c ∈ corners p, u < c) : leftSlope p u = minSlope p := by
  rw [← (slopes_eq_of_evalPoly_eq (evalPoly_upperHull p) u).1]
  unfold minSlope
  have hl := upperHull_isUpperHull p
  cases h : upperHull p with
  | mk a tail =>
    cases tail with
    | nil =>
      have hact : activeTerms ⟨a, []⟩ u = [a] := by
        simp [activeTerms, TropPoly.toList, evalPoly, evalNE]
      simp [leftSlope, hact, minSlopeList]
    | cons b rest =>
      have hmem : cornerPt a b ∈ corners p := by
        simp [corners, h, TropPoly.toList, hullCorners]
      have hspec := (upperHull_slopes_and_mult (a :: b :: rest)
        (by simpa [h, TropPoly.toList] using hl) u).2 a b rest rfl
      exact (hspec.1 (hlt (cornerPt a b) hmem)).2.1

private theorem rightSlope_eq_maxSlope_of_all_gt_aux :
    ∀ (l : List TropTerm) (hl : IsUpperHull l) (u : Q),
      (∀ c ∈ hullCorners l, c < u) →
      rightSlope (ofNonemptyList l hl.1) u = (l.getLast hl.1).slope := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl.1
  | cons a tail ih =>
    intro hl u hgt
    cases tail with
    | nil =>
      have hact : activeTerms (ofNonemptyList [a] hl.1) u = [a] := by
        simp [activeTerms, ofNonemptyList, TropPoly.toList, evalPoly, evalNE]
      simp [rightSlope, hact, maxSlopeList]
    | cons b rest =>
      have hl' : IsUpperHull (b :: rest) :=
        ⟨List.cons_ne_nil _ _, hl.2.1.2, by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hl.2.2.2⟩
      have h0 : cornerPt a b < u := hgt (cornerPt a b) (by simp [hullCorners])
      have hspec := (upperHull_slopes_and_mult (a :: b :: rest) hl u).2 a b rest rfl
      rw [(hspec.2.2 h0).2.2.1]
      exact ih hl' u (fun c hc => hgt c (List.Mem.tail _ hc))

private theorem rightSlope_eq_maxSlope_of_all_gt (p : TropPoly) (u : Q)
    (hgt : ∀ c ∈ corners p, c < u) : rightSlope p u = maxSlope p := by
  rw [← (slopes_eq_of_evalPoly_eq (evalPoly_upperHull p) u).2.1]
  unfold maxSlope
  have h1 := rightSlope_eq_maxSlope_of_all_gt_aux (upperHull p).toList (upperHull_isUpperHull p) u hgt
  rwa [ofNonemptyList_self] at h1

theorem minSlope_tMul (p q : TropPoly) : minSlope (p.tMul q) = minSlope p + minSlope q := by
  rcases minQList_exists_lt (corners (p.tMul q) ++ corners p ++ corners q) with ⟨u, hu⟩
  have h1 : ∀ c ∈ corners (p.tMul q), u < c := fun c hc =>
    hu c (List.mem_append_left _ (List.mem_append_left _ hc))
  have h2 : ∀ c ∈ corners p, u < c := fun c hc =>
    hu c (List.mem_append_left _ (List.mem_append_right _ hc))
  have h3 : ∀ c ∈ corners q, u < c := fun c hc =>
    hu c (List.mem_append_right _ hc)
  rw [← leftSlope_eq_minSlope_of_all_lt (p.tMul q) u h1,
      ← leftSlope_eq_minSlope_of_all_lt p u h2,
      ← leftSlope_eq_minSlope_of_all_lt q u h3]
  exact (slopes_tMul p q u).1

theorem maxSlope_tMul (p q : TropPoly) : maxSlope (p.tMul q) = maxSlope p + maxSlope q := by
  rcases maxQList_exists_gt (corners (p.tMul q) ++ corners p ++ corners q) with ⟨u, hu⟩
  have h1 : ∀ c ∈ corners (p.tMul q), c < u := fun c hc =>
    hu c (List.mem_append_left _ (List.mem_append_left _ hc))
  have h2 : ∀ c ∈ corners p, c < u := fun c hc =>
    hu c (List.mem_append_left _ (List.mem_append_right _ hc))
  have h3 : ∀ c ∈ corners q, c < u := fun c hc =>
    hu c (List.mem_append_right _ hc)
  rw [← rightSlope_eq_maxSlope_of_all_gt (p.tMul q) u h1,
      ← rightSlope_eq_maxSlope_of_all_gt p u h2,
      ← rightSlope_eq_maxSlope_of_all_gt q u h3]
  exact (slopes_tMul p q u).2.1

theorem minSlope_le_maxSlope (p : TropPoly) : minSlope p ≤ maxSlope p := by
  unfold minSlope maxSlope
  have hl := upperHull_isUpperHull p
  have hmem : (upperHull p).toList.getLast hl.1 ∈ (upperHull p).toList := List.getLast_mem hl.1
  rcases List.mem_cons.mp hmem with heq | htail
  · rw [heq]; exact Int.le_refl _
  · exact Int.le_of_lt (slopes_all_lt_of_asc hl.2.1 _ htail)

theorem tropDeg_tMul (p q : TropPoly) : tropDeg (p.tMul q) = tropDeg p + tropDeg q := by
  unfold tropDeg
  rw [minSlope_tMul, maxSlope_tMul]
  have hp := minSlope_le_maxSlope p
  have hq := minSlope_le_maxSlope q
  omega

private theorem nodup_subset_union_length_le {α : Type} [DecidableEq α]
    (l l1 l2 : List α) (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ l1 ∨ x ∈ l2) :
    l.length ≤ l1.length + l2.length := by
  have hsub' : ∀ x ∈ l, x ∈ l1 ++ l2 := fun x hx =>
    List.mem_append.mpr (hsub x hx)
  have hle := nodup_subset_length_le l (l1 ++ l2) hnd hsub'
  rwa [List.length_append] at hle

/-- **Headline Theorem (Tropical Multiplication = Exact Minkowski Sum of Newton Polygons)**:
    Tropical product `(τ₁ ⊙ τ₂)(u) = τ₁(u) + τ₂(u)` corresponds to exact Minkowski sum of
    Newton polygons:
    - Exact Newton slope interval Minkowski sum `[k_min, k_max]`,
    - Exact tropical degree additivity `deg(τ₁ ⊙ τ₂) = deg(τ₁) + deg(τ₂)`,
    - Exact hypograph & vertex Minkowski sum of Newton polygons,
    - Exact tropical multiplicity additivity `μ_{τ₁ ⊙ τ₂}(u) = μ_{τ₁}(u) + μ_{τ₂}(u)`,
    - Exact corner locus union `V(τ₁ ⊙ τ₂) = V(τ₁) ∪ V(τ₂)` (hence `corners(τ₁ ⊙ τ₂) ⊆ corners(τ₁) ∪ corners(τ₂)`
      and `|V(τ₁ ⊙ τ₂)| ≤ |V(τ₁)| + |V(τ₂)|`). -/
theorem tropical_product_minkowski_sum (p q : TropPoly) :
    (∀ u : Q, evalPoly (p.tMul q) u = evalPoly p u + evalPoly q u) ∧
    minSlope (p.tMul q) = minSlope p + minSlope q ∧
    maxSlope (p.tMul q) = maxSlope p + maxSlope q ∧
    tropDeg (p.tMul q) = tropDeg p + tropDeg q ∧
    (∀ k1 c1 k2 c2 : Q, InNewtonPolygon p k1 c1 → InNewtonPolygon q k2 c2 →
      InNewtonPolygon (p.tMul q) (k1 + k2) (c1 + c2)) ∧
    (∀ v ∈ (upperHull (p.tMul q)).toList,
      ∃ a ∈ (upperHull p).toList, ∃ b ∈ (upperHull q).toList, v = a.tMul b) ∧
    (∀ u : Q, tropMult (p.tMul q) u = tropMult p u + tropMult q u) ∧
    (∀ u : Q, u ∈ corners (p.tMul q) ↔ u ∈ corners p ∨ u ∈ corners q) ∧
    (corners (p.tMul q)).length ≤ (corners p).length + (corners q).length := by
  have hmink_poly : ∀ k1 c1 k2 c2 : Q, InNewtonPolygon p k1 c1 → InNewtonPolygon q k2 c2 →
      InNewtonPolygon (p.tMul q) (k1 + k2) (c1 + c2) := by
    intro k1 c1 k2 c2 ⟨hp1, hp2, hp3⟩ ⟨hq1, hq2, hq3⟩
    refine ⟨?_, ?_, fun u => ?_⟩
    · rw [minSlope_tMul, Q.ofInt_add]; exact Q.add_le_add hp1 hq1
    · rw [maxSlope_tMul, Q.ofInt_add]; exact Q.add_le_add hp2 hq2
    · rw [evalPoly_tMul, Q.right_distrib]
      have halg : k1 * u + k2 * u + (c1 + c2) = (k1 * u + c1) + (k2 * u + c2) := by
        calc
          k1 * u + k2 * u + (c1 + c2)
            = k1 * u + (k2 * u + (c1 + c2)) := Q.add_assoc _ _ _
          _ = k1 * u + ((k2 * u + c1) + c2) := by rw [← Q.add_assoc (k2 * u)]
          _ = k1 * u + ((c1 + k2 * u) + c2) := by rw [Q.add_comm (k2 * u) c1]
          _ = k1 * u + (c1 + (k2 * u + c2)) := by rw [Q.add_assoc c1]
          _ = (k1 * u + c1) + (k2 * u + c2) := (Q.add_assoc _ _ _).symm
      rw [halg]
      exact Q.add_le_add (hp3 u) (hq3 u)
  have hverts : ∀ v ∈ (upperHull (p.tMul q)).toList,
      ∃ a ∈ (upperHull p).toList, ∃ b ∈ (upperHull q).toList, v = a.tMul b := by
    have huh_eq : upperHull (p.tMul q) = upperHull ((upperHull p).tMul (upperHull q)) := by
      apply upperHull_unique
      intro u
      rw [evalPoly_tMul, evalPoly_tMul, evalPoly_upperHull, evalPoly_upperHull]
    intro v hv
    rw [huh_eq] at hv
    exact mem_tMul_toList.mp (mem_upperHull_toList hv)
  have hcor_iff : ∀ u : Q, u ∈ corners (p.tMul q) ↔ u ∈ corners p ∨ u ∈ corners q := by
    intro u
    rw [newton_polygon_corner_duality, newton_polygon_corner_duality,
        newton_polygon_corner_duality, (slopes_tMul p q u).2.2]
    omega
  have hnd : (corners (p.tMul q)).Nodup :=
    qListStrictAsc_nodup (hullCorners_strictAsc (upperHull_isUpperHull _).2.2)
  have hlen : (corners (p.tMul q)).length ≤ (corners p).length + (corners q).length :=
    nodup_subset_union_length_le _ _ _ hnd (fun u hu => (hcor_iff u).mp hu)
  exact ⟨evalPoly_tMul p q, minSlope_tMul p q, maxSlope_tMul p q, tropDeg_tMul p q,
         hmink_poly, hverts, fun u => (slopes_tMul p q u).2.2, hcor_iff, hlen⟩

/-! ### Newton-Polygon Supporting-Hyperplane Bounding Box & `Candidate 101` `BBox` Corollary -/

/-- Leftmost Newton endpoint intercept `c_left(p)`. -/
def leftConst (p : TropPoly) : Q :=
  (upperHull p).head.const

/-- Rightmost Newton endpoint intercept `c_right(p)`. -/
def rightConst (p : TropPoly) : Q :=
  ((upperHull p).toList.getLast (upperHull_isUpperHull p).1).const

/-- Minimum intercept over a nonempty list of terms. -/
def minConstList : List TropTerm → Q
  | [] => 0
  | [t] => t.const
  | t :: t' :: rest => Q.qmin t.const (minConstList (t' :: rest))

/-- Maximum intercept over a nonempty list of terms. -/
def maxConstList : List TropTerm → Q
  | [] => 0
  | [t] => t.const
  | t :: t' :: rest => Q.qmax t.const (maxConstList (t' :: rest))

theorem minConstList_le {l : List TropTerm} {t : TropTerm} (ht : t ∈ l) :
    minConstList l ≤ t.const := by
  induction l with
  | nil => cases ht
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at ht; subst ht; exact Q.le_refl _
    | cons b rest' =>
      simp only [minConstList]
      cases ht with
      | head => exact Q.qmin_le_left _ _
      | tail _ h' => exact Q.le_trans (Q.qmin_le_right _ _) (ih h')

theorem le_maxConstList {l : List TropTerm} {t : TropTerm} (ht : t ∈ l) :
    t.const ≤ maxConstList l := by
  induction l with
  | nil => cases ht
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at ht; subst ht; exact Q.le_refl _
    | cons b rest' =>
      simp only [maxConstList]
      cases ht with
      | head => exact Q.le_qmax_left _ _
      | tail _ h' => exact Q.le_trans (ih h') (Q.le_qmax_right _ _)

/-- Minimum intercept `c_min(p)` across all Newton-polygon vertices of `p`. -/
def cMin (p : TropPoly) : Q := minConstList (upperHull p).toList

/-- Maximum intercept `c_max(p)` across all Newton-polygon vertices of `p`. -/
def cMax (p : TropPoly) : Q := maxConstList (upperHull p).toList

private theorem upperHull_slopes_bounded (p : TropPoly) {v : TropTerm}
    (hv : v ∈ (upperHull p).toList) :
    minSlope p ≤ v.slope ∧ v.slope ≤ maxSlope p := by
  have hl := upperHull_isUpperHull p
  unfold minSlope maxSlope
  -- Prove for any strictly ascending slope list
  have haux : ∀ (l : List TropTerm) (hne : l ≠ []) (ha : SlopesStrictAsc l) (x : TropTerm),
      x ∈ l → (l.head hne).slope ≤ x.slope ∧ x.slope ≤ (l.getLast hne).slope := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a rest ih =>
      intro hne ha x hx
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hx; subst hx
        exact ⟨Int.le_refl _, Int.le_refl _⟩
      | cons b rest' =>
        have hlast : (a :: b :: rest').getLast hne = (b :: rest').getLast (List.cons_ne_nil _ _) := rfl
        rw [hlast]
        cases hx with
        | head =>
          refine ⟨Int.le_refl _, ?_⟩
          have hmem : (b :: rest').getLast (List.cons_ne_nil _ _) ∈ b :: rest' :=
            List.getLast_mem _
          exact Int.le_of_lt (slopes_all_lt_of_asc ha _ hmem)
        | tail _ hx' =>
          have hrec := ih (List.cons_ne_nil _ _) ha.2 x hx'
          exact ⟨Int.le_of_lt (slopes_all_lt_of_asc ha x hx'), hrec.2⟩
  have h1 := haux (upperHull p).toList hl.1 hl.2.1 v hv
  exact ⟨h1.1, h1.2⟩

/-- Every vertex of the Newton polygon defines a global supporting hyperplane of `τ_p`. -/
theorem newton_vertex_supporting_hyperplane (p : TropPoly) {v : TropTerm}
    (hv : v ∈ (upperHull p).toList) :
    InNewtonPolygon p (Q.ofInt v.slope) v.const ∧
    ∀ u : Q, Q.ofInt v.slope * u + v.const ≤ evalPoly p u := by
  have hb := upperHull_slopes_bounded p hv
  have hle : ∀ u : Q, Q.ofInt v.slope * u + v.const ≤ evalPoly p u := fun u => by
    rw [← evalPoly_upperHull p u]
    exact evalTerm_le_evalPoly hv u
  exact ⟨⟨(Q.ofInt_le_iff _ _).mpr hb.1, (Q.ofInt_le_iff _ _).mpr hb.2, hle⟩, hle⟩

/-- **Headline Theorem (Newton-Polygon Supporting Hyperplanes ⇒ Tropical Bounding Box)**:
    For every 1D tropical polynomial `p`, the two Newton endpoints `(minSlope p, leftConst p)`
    and `(maxSlope p, rightConst p)` together with `cMin p / cMax p` yield:
    1. Global supporting-hyperplane lower envelope for ALL `u ∈ Q`,
    2. Exact Tropical Bounding Box enclosure `[min_slope·u + c_min, max_slope·u + c_max]` for all `u ≥ 0`
       (and tighter lower bound `min_slope·u + c_left`),
    3. Exact mirror enclosure for all `u ≤ 0`,
    4. Exact left-tail & right-tail linearity outside the Newton corner span. -/
theorem tropical_bounding_box_from_newton_endpoints (p : TropPoly) :
    (∀ u : Q, Q.qmax (Q.ofInt (minSlope p) * u + leftConst p)
                     (Q.ofInt (maxSlope p) * u + rightConst p) ≤ evalPoly p u) ∧
    (∀ u : Q, 0 ≤ u →
      Q.ofInt (minSlope p) * u + cMin p ≤ evalPoly p u ∧
      Q.ofInt (minSlope p) * u + leftConst p ≤ evalPoly p u ∧
      evalPoly p u ≤ Q.ofInt (maxSlope p) * u + cMax p) ∧
    (∀ u : Q, u ≤ 0 →
      Q.ofInt (maxSlope p) * u + rightConst p ≤ evalPoly p u ∧
      evalPoly p u ≤ Q.ofInt (minSlope p) * u + cMax p) ∧
    (∀ u : Q, (∀ c ∈ corners p, u ≤ c) →
      evalPoly p u = Q.ofInt (minSlope p) * u + leftConst p) ∧
    (∀ u : Q, (∀ c ∈ corners p, c ≤ u) →
      evalPoly p u = Q.ofInt (maxSlope p) * u + rightConst p) := by
  have hhead_mem : (upperHull p).head ∈ (upperHull p).toList := List.Mem.head _
  have hlast_mem : (upperHull p).toList.getLast (upperHull_isUpperHull p).1 ∈ (upperHull p).toList :=
    List.getLast_mem _
  have hsupL := (newton_vertex_supporting_hyperplane p hhead_mem).2
  have hsupR := (newton_vertex_supporting_hyperplane p hlast_mem).2
  refine ⟨fun u => Q.qmax_le (hsupL u) (hsupR u), ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hcmin : cMin p ≤ leftConst p := minConstList_le hhead_mem
    have hlow1 : Q.ofInt (minSlope p) * u + cMin p ≤ Q.ofInt (minSlope p) * u + leftConst p :=
      Q.add_le_add_left hcmin _
    have hup : evalPoly p u ≤ Q.ofInt (maxSlope p) * u + cMax p := by
      rw [← evalPoly_upperHull p u, evalPoly_le_iff]
      intro v hv
      have hvb := upperHull_slopes_bounded p hv
      have hvc : v.const ≤ cMax p := le_maxConstList hv
      have hmul : Q.ofInt v.slope * u ≤ Q.ofInt (maxSlope p) * u :=
        Q.mul_le_mul_of_nonneg_right ((Q.ofInt_le_iff _ _).mpr hvb.2) hu
      exact Q.add_le_add hmul hvc
    exact ⟨Q.le_trans hlow1 (hsupL u), hsupL u, hup⟩
  · intro u hu
    have hup : evalPoly p u ≤ Q.ofInt (minSlope p) * u + cMax p := by
      rw [← evalPoly_upperHull p u, evalPoly_le_iff]
      intro v hv
      have hvb := upperHull_slopes_bounded p hv
      have hvc : v.const ≤ cMax p := le_maxConstList hv
      have hneg_u : 0 ≤ -u := by
        have h1 := Q.neg_le_neg hu
        have h0 : -(0 : Q) = 0 := by apply Q.ext <;> rfl
        rwa [h0] at h1
      have hmul_neg : Q.ofInt (minSlope p) * (-u) ≤ Q.ofInt v.slope * (-u) :=
        Q.mul_le_mul_of_nonneg_right ((Q.ofInt_le_iff _ _).mpr hvb.1) hneg_u
      have hmul : Q.ofInt v.slope * u ≤ Q.ofInt (minSlope p) * u := by
        rw [Q.mul_neg, Q.mul_neg] at hmul_neg
        have h2 := Q.neg_le_neg hmul_neg
        rwa [Q.neg_neg, Q.neg_neg] at h2
      exact Q.add_le_add hmul hvc
    exact ⟨hsupR u, hup⟩
  · intro u hle
    exact upperHull_left_tail p u hle
  · intro u hge
    exact upperHull_right_tail p u hge

/-- Two-sided Tropical Bounding Box enclosure for any Tropical Rational Function `r = (τ_+, τ_-)`
    on `u ≥ 0`, derived directly from the Newton polygon endpoints of `τ_+` and `τ_-`. -/
theorem tropRat_bounding_box_from_newton_endpoints (r : TropRat) (u : Q) (hu : 0 ≤ u) :
    Q.ofInt (minSlope r.num - maxSlope r.den) * u + (cMin r.num - cMax r.den) ≤ evalRat r u ∧
    evalRat r u ≤ Q.ofInt (maxSlope r.num - minSlope r.den) * u + (cMax r.num - cMin r.den) := by
  have hnum := (tropical_bounding_box_from_newton_endpoints r.num).2.1 u hu
  have hden := (tropical_bounding_box_from_newton_endpoints r.den).2.1 u hu
  unfold evalRat
  constructor
  · have h1 := Q.add_le_add hnum.1 (Q.neg_le_neg hden.2.2)
    have halg : Q.ofInt (minSlope r.num - maxSlope r.den) * u + (cMin r.num - cMax r.den) =
        (Q.ofInt (minSlope r.num) * u + cMin r.num) + -(Q.ofInt (maxSlope r.den) * u + cMax r.den) := by
      rw [Q.ofInt_sub, Q.sub_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      calc
        Q.ofInt (minSlope r.num) * u + -(Q.ofInt (maxSlope r.den) * u) + (cMin r.num + -cMax r.den)
          = Q.ofInt (minSlope r.num) * u + (-(Q.ofInt (maxSlope r.den) * u) + (cMin r.num + -cMax r.den)) :=
              Q.add_assoc _ _ _
        _ = Q.ofInt (minSlope r.num) * u + ((-(Q.ofInt (maxSlope r.den) * u) + cMin r.num) + -cMax r.den) := by
              rw [← Q.add_assoc (-(Q.ofInt (maxSlope r.den) * u))]
        _ = Q.ofInt (minSlope r.num) * u + ((cMin r.num + -(Q.ofInt (maxSlope r.den) * u)) + -cMax r.den) := by
              rw [Q.add_comm (-(Q.ofInt (maxSlope r.den) * u))]
        _ = Q.ofInt (minSlope r.num) * u + (cMin r.num + (-(Q.ofInt (maxSlope r.den) * u) + -cMax r.den)) := by
              rw [Q.add_assoc (cMin r.num)]
        _ = (Q.ofInt (minSlope r.num) * u + cMin r.num) +
            (-(Q.ofInt (maxSlope r.den) * u) + -cMax r.den) := (Q.add_assoc _ _ _).symm
    rw [halg, Q.sub_eq_add_neg]
    exact h1
  · have h2 := Q.add_le_add hnum.2.2 (Q.neg_le_neg hden.1)
    have halg : Q.ofInt (maxSlope r.num - minSlope r.den) * u + (cMax r.num - cMin r.den) =
        (Q.ofInt (maxSlope r.num) * u + cMax r.num) + -(Q.ofInt (minSlope r.den) * u + cMin r.den) := by
      rw [Q.ofInt_sub, Q.sub_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      calc
        Q.ofInt (maxSlope r.num) * u + -(Q.ofInt (minSlope r.den) * u) + (cMax r.num + -cMin r.den)
          = Q.ofInt (maxSlope r.num) * u + (-(Q.ofInt (minSlope r.den) * u) + (cMax r.num + -cMin r.den)) :=
              Q.add_assoc _ _ _
        _ = Q.ofInt (maxSlope r.num) * u + ((-(Q.ofInt (minSlope r.den) * u) + cMax r.num) + -cMin r.den) := by
              rw [← Q.add_assoc (-(Q.ofInt (minSlope r.den) * u))]
        _ = Q.ofInt (maxSlope r.num) * u + ((cMax r.num + -(Q.ofInt (minSlope r.den) * u)) + -cMin r.den) := by
              rw [Q.add_comm (-(Q.ofInt (minSlope r.den) * u))]
        _ = Q.ofInt (maxSlope r.num) * u + (cMax r.num + (-(Q.ofInt (minSlope r.den) * u) + -cMin r.den)) := by
              rw [Q.add_assoc (cMax r.num)]
        _ = (Q.ofInt (maxSlope r.num) * u + cMax r.num) +
            (-(Q.ofInt (minSlope r.den) * u) + -cMin r.den) := (Q.add_assoc _ _ _).symm
    rw [halg, Q.sub_eq_add_neg]
    exact h2

/-- **`Candidate 101` 3-Integer `BBox (lo, ts, sh)` Soundness Corollary from Newton Endpoints**:
    Whenever a tropical rational function `r = (τ_+, τ_-)` has Pure-`F+` Newton endpoint asymptotics
    (leftmost edge difference `1·u + 0`, rightmost edge difference `1·u + sh`) and all corners of
    `τ_+` and `τ_-` lie in `[lo, ts]`, then `r` is the exact identity on `(-∞, lo]` and exact
    translation `+sh` on `[ts, +∞)`. -/
theorem candidate101_bbox_from_newton_endpoints (r : TropRat) (lo ts : Q) (sh : Int)
    (hL_sl : minSlope r.num - minSlope r.den = 1)
    (hL_c  : leftConst r.num - leftConst r.den = 0)
    (hR_sl : maxSlope r.num - maxSlope r.den = 1)
    (hR_c  : rightConst r.num - rightConst r.den = Q.ofInt sh)
    (hlo   : ∀ c ∈ corners r.num ++ corners r.den, lo ≤ c)
    (hts   : ∀ c ∈ corners r.num ++ corners r.den, c ≤ ts) :
    (∀ u : Q, u ≤ lo → evalRat r u = u) ∧
    (∀ u : Q, ts ≤ u → evalRat r u = u + Q.ofInt sh) := by
  have hbb_num := tropical_bounding_box_from_newton_endpoints r.num
  have hbb_den := tropical_bounding_box_from_newton_endpoints r.den
  have hsub_lin : ∀ (k1 k2 : Int) (c1 c2 u : Q),
      (Q.ofInt k1 * u + c1) - (Q.ofInt k2 * u + c2) =
      Q.ofInt (k1 - k2) * u + (c1 - c2) := by
    intro k1 k2 c1 c2 u
    rw [Q.ofInt_sub, Q.sub_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    calc
      Q.ofInt k1 * u + c1 + (-(Q.ofInt k2 * u) + -c2)
        = Q.ofInt k1 * u + (c1 + (-(Q.ofInt k2 * u) + -c2)) := Q.add_assoc _ _ _
      _ = Q.ofInt k1 * u + ((c1 + -(Q.ofInt k2 * u)) + -c2) := by rw [← Q.add_assoc c1]
      _ = Q.ofInt k1 * u + ((-(Q.ofInt k2 * u) + c1) + -c2) := by rw [Q.add_comm c1]
      _ = Q.ofInt k1 * u + (-(Q.ofInt k2 * u) + (c1 + -c2)) := by rw [Q.add_assoc (-(Q.ofInt k2 * u))]
      _ = (Q.ofInt k1 * u + -(Q.ofInt k2 * u)) + (c1 + -c2) := (Q.add_assoc _ _ _).symm
  constructor
  · intro u hu
    unfold evalRat
    rw [hbb_num.2.2.2.1 u (fun c hc => Q.le_trans hu (hlo c (List.mem_append_left _ hc))),
        hbb_den.2.2.2.1 u (fun c hc => Q.le_trans hu (hlo c (List.mem_append_right _ hc))),
        hsub_lin, hL_sl, hL_c]
    show (1 : Q) * u + 0 = u
    rw [Q.one_mul, Q.add_zero]
  · intro u hu
    unfold evalRat
    rw [hbb_num.2.2.2.2 u (fun c hc => Q.le_trans (hts c (List.mem_append_left _ hc)) hu),
        hbb_den.2.2.2.2 u (fun c hc => Q.le_trans (hts c (List.mem_append_right _ hc)) hu),
        hsub_lin, hR_sl, hR_c]
    show (1 : Q) * u + Q.ofInt sh = u + Q.ofInt sh
    rw [Q.one_mul]

/-! ## Part 6: 1D Tropical Rational Bijections (`DyadicPABij`), 1-Cocycle Algebra & Composition Bounds -/

/-- A 1D Tropical Rational Bijection (Thompson's group `F` / Pure-`F+` piecewise-affine bijection
    on `Q`) with dyadic-power slopes `2^{e_r}` and finitely many breakpoints `b_1 < ... < b_m`.
    - `e0`: leftmost log-slope exponent (slope `2^{e0}` on `(-∞, b_1]`)
    - `c0`: leftmost intercept (`f(u) = 2^{e0} · u + c0` on `(-∞, b_1]`)
    - `breaks`: strictly ascending `(b_r, Δe_r)` where `Δe_r ≠ 0` is the log-slope jump `J_f(b_r)`. -/
structure DyadicPABij where
  e0     : Int
  c0     : Q
  breaks : List (Q × Int)
  deriving DecidableEq

/-- Well-formedness: strictly ascending breakpoints with non-zero integer log-slope jumps. -/
def DyadicPABij.WF (f : DyadicPABij) : Prop :=
  QListStrictAsc (f.breaks.map Prod.fst) ∧ ∀ p ∈ f.breaks, p.2 ≠ 0

/-- Sum of log-slope jumps strictly left of `u`. -/
def expSumLt : List (Q × Int) → Q → Int
  | [], _ => 0
  | (b, j) :: rest, u => (if b < u then j else 0) + expSumLt rest u

/-- Sum of log-slope jumps at or left of `u`. -/
def expSumLe : List (Q × Int) → Q → Int
  | [], _ => 0
  | (b, j) :: rest, u => (if b ≤ u then j else 0) + expSumLe rest u

/-- Exact left log-slope `log_2(f'_-(u))` of `f` at `u`. -/
def DyadicPABij.leftExp (f : DyadicPABij) (u : Q) : Int :=
  f.e0 + expSumLt f.breaks u

/-- Exact right log-slope `log_2(f'_+(u))` of `f` at `u`. -/
def DyadicPABij.rightExp (f : DyadicPABij) (u : Q) : Int :=
  f.e0 + expSumLe f.breaks u

/-- Exact Breakpoint 1-Cocycle `J_f(u) = log_2(f'_+(u) / f'_-(u)) ∈ Int` (`35B`). -/
def DyadicPABij.jumpAt (f : DyadicPABij) (u : Q) : Int :=
  jumpAtList f.breaks u

/-- Breakpoint list `V(f)` of a tropical rational bijection `f`. -/
def DyadicPABij.breakpoints (f : DyadicPABij) : List Q :=
  f.breaks.map Prod.fst

/-- Logarithmic tropical potential `Ψ_f : PLInt` whose integer slopes are `log_2(f')`
    and whose slope-jump cocycle is identically `J_f`. -/
def DyadicPABij.logPotential (f : DyadicPABij) : PLInt :=
  ⟨f.e0, 0, f.breaks⟩

/-- Canonical 1D Tropical Rational Function `logTropRat f = (τ_+, τ_-)` representing `Ψ_f`. -/
def DyadicPABij.logTropRat (f : DyadicPABij) : TropRat :=
  canonicalDecomp f.logPotential

/-- Tropical corner count `|V(f)| = |V(τ_+)| + |V(τ_-)|` of a tropical rational bijection `f`. -/
def DyadicPABij.tropCornerCount (f : DyadicPABij) : Nat :=
  (corners f.logTropRat.num).length + (corners f.logTropRat.den).length

/-- Tropical variation `V_trop(f) = deg(τ_+) + deg(τ_-) = ∑_u |J_f(u)|` of `f`. -/
def DyadicPABij.tropVariation (f : DyadicPABij) : Nat :=
  tropDeg f.logTropRat.num + tropDeg f.logTropRat.den

theorem DyadicPABij.logPotential_wf {f : DyadicPABij} (hwf : f.WF) : f.logPotential.WF :=
  hwf

/-- Exact identity between `rightExp - leftExp` and the Breakpoint 1-Cocycle `J_f(u)`. -/
theorem DyadicPABij.rightExp_sub_leftExp (f : DyadicPABij) (hwf : f.WF) (u : Q) :
    f.rightExp u - f.leftExp u = f.jumpAt u := by
  unfold DyadicPABij.rightExp DyadicPABij.leftExp DyadicPABij.jumpAt
  suffices h : ∀ (bs : List (Q × Int)), QListStrictAsc (bs.map Prod.fst) →
      expSumLe bs u - expSumLt bs u = jumpAtList bs u by
    have := h f.breaks hwf.1; omega
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro hasc
    rcases p with ⟨b, j⟩
    have hrest : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    have hih := ih hrest
    simp only [expSumLe, expSumLt, jumpAtList]
    rcases Q.lt_trichotomy b u with hlt | heq | hgt
    · have hle : b ≤ u := Q.le_of_lt hlt
      have hne : u ≠ b := (Q.ne_of_lt hlt).symm
      simp only [hlt, hle, hne, ite_true, ite_false]
      omega
    · subst heq
      have hle : b ≤ b := Q.le_refl b
      have hnlt : ¬ (b < b) := Q.lt_irrefl b
      have hrest0 : expSumLe rest b = 0 ∧ expSumLt rest b = 0 := by
        have hall : ∀ q ∈ rest, b < q.1 := fun q hq =>
          qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        clear ih hih hrest hasc
        induction rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons q qs ihq =>
          have hqb : b < q.1 := hall q (List.Mem.head _)
          have h1 : ¬ (q.1 ≤ b) := Q.not_le.mpr hqb
          have h2 : ¬ (q.1 < b) := fun hlt' => Q.lt_irrefl b (Q.lt_trans hqb hlt')
          have hr := ihq (fun x hx => hall x (List.Mem.tail _ hx))
          simp [expSumLe, expSumLt, h1, h2, hr.1, hr.2]
      simp only [hle, hnlt, ite_true, ite_false, hrest0.1, hrest0.2]
      omega
    · have hnle : ¬ (b ≤ u) := Q.not_le.mpr hgt
      have hnlt : ¬ (b < u) := fun hlt' => Q.lt_irrefl u (Q.lt_trans hgt hlt')
      have hne : u ≠ b := Q.ne_of_lt hgt
      simp only [hnle, hnlt, hne, ite_false]
      omega

/-- Exact bridge connecting `DyadicPABij` invariants to `logTropRat` via Part 4's decomposition. -/
theorem DyadicPABij.logTropRat_duality (f : DyadicPABij) (hwf : f.WF) :
    (∀ u : Q, signedTropMult f.logTropRat u = f.jumpAt u) ∧
    f.tropVariation = (f.breaks.map (fun p => p.2.natAbs)).sum ∧
    f.tropCornerCount = f.breaks.length := by
  have hdec := exact_pl_tropical_decomposition f.logPotential hwf
  refine ⟨fun u => hdec.2.2.1 u, hdec.2.2.2.1, hdec.2.2.2.2⟩

/-- Piecewise-affine evaluation recursion along strictly ascending breakpoints. -/
def evalBijAux (e : Int) (c : Q) : List (Q × Int) → Q → Q
  | [], u => Q.pow2 e * u + c
  | (b, j) :: rest, u =>
    if u ≤ b then Q.pow2 e * u + c
    else
      let y_b := Q.pow2 e * b + c
      let e' := e + j
      let c' := y_b - Q.pow2 e' * b
      evalBijAux e' c' rest u

/-- Exact evaluation of a 1D tropical rational bijection `f : DyadicPABij` at `u ∈ Q`. -/
def evalBij (f : DyadicPABij) (u : Q) : Q :=
  evalBijAux f.e0 f.c0 f.breaks u

private theorem evalBijAux_le_all (e : Int) (c : Q) (bs : List (Q × Int)) {u : Q}
    (hle : ∀ p ∈ bs, u ≤ p.1) : evalBijAux e c bs u = Q.pow2 e * u + c := by
  cases bs with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨b, j⟩
    simp only [evalBijAux, hle (b, j) (List.Mem.head _), ite_true]

/-- **Strict Monotonicity of Every Tropical Rational Bijection**: `u1 < u2 → f(u1) < f(u2)`. -/
theorem evalBijAux_strictMono (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) {u1 u2 : Q} (hlt : u1 < u2) :
    evalBijAux e c bs u1 < evalBijAux e c bs u2 := by
  induction bs generalizing e c u1 u2 with
  | nil =>
    exact Q.add_lt_add_right (Q.mul_lt_mul_of_pos_left hlt (Q.pow2_pos e)) c
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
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

theorem evalBij_strictMono {f : DyadicPABij} (hwf : f.WF) {u1 u2 : Q} (hlt : u1 < u2) :
    evalBij f u1 < evalBij f u2 :=
  evalBijAux_strictMono f.e0 f.c0 f.breaks hwf.1 hlt

theorem evalBij_mono {f : DyadicPABij} (hwf : f.WF) {u1 u2 : Q} (hle : u1 ≤ u2) :
    evalBij f u1 ≤ evalBij f u2 := by
  rcases Q.lt_trichotomy u1 u2 with hlt | rfl | hgt
  · exact Q.le_of_lt (evalBij_strictMono hwf hlt)
  · exact Q.le_refl _
  · exact absurd (Q.lt_of_le_of_lt hle hgt) (Q.lt_irrefl _)

theorem evalBij_inj {f : DyadicPABij} (hwf : f.WF) {u1 u2 : Q}
    (heq : evalBij f u1 = evalBij f u2) : u1 = u2 := by
  rcases Q.lt_trichotomy u1 u2 with hlt | h | hgt
  · exact absurd heq (Q.ne_of_lt (evalBij_strictMono hwf hlt))
  · exact h
  · exact absurd heq.symm (Q.ne_of_lt (evalBij_strictMono hwf hgt))

/-! ### Exact Constructive Inverse `invBij` & Bijectivity -/

/-- Compute the breakpoint list of `f⁻¹`: maps `(b_r, Δe_r) ↦ (f(b_r), -Δe_r)`. -/
def invBreaksAux (e : Int) (c : Q) : List (Q × Int) → List (Q × Int)
  | [] => []
  | (b, j) :: rest =>
    let y_b := Q.pow2 e * b + c
    let e' := e + j
    let c' := y_b - Q.pow2 e' * b
    (y_b, -j) :: invBreaksAux e' c' rest

/-- Exact constructive inverse `f⁻¹ : DyadicPABij` of any tropical rational bijection `f`. -/
def invBij (f : DyadicPABij) : DyadicPABij :=
  ⟨-f.e0, -(Q.pow2 (-f.e0) * f.c0), invBreaksAux f.e0 f.c0 f.breaks⟩

private theorem invBreaksAux_eq_map (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst)) :
    invBreaksAux e c bs = bs.map (fun p => (evalBijAux e c bs p.1, -p.2)) := by
  induction bs generalizing e c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    simp only [invBreaksAux, List.map_cons]
    congr 1
    · simp [evalBijAux, Q.le_refl]
    · rw [ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) hrest]
      apply List.map_congr_left
      intro q hq
      have hgt : b < q.1 := qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hnle : ¬ (q.1 ≤ b) := Q.not_le.mpr hgt
      simp [evalBijAux, hnle]

private theorem qListStrictAsc_map_mono {g : Q → Q}
    (hmono : ∀ x y, x < y → g x < g y) {l : List Q} (h : QListStrictAsc l) :
    QListStrictAsc (l.map g) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' =>
      exact ⟨hmono a b h.1, ih h.2⟩

theorem invBij_wf {f : DyadicPABij} (hwf : f.WF) : (invBij f).WF := by
  have heq : (invBij f).breaks = f.breaks.map (fun p => (evalBij f p.1, -p.2)) :=
    invBreaksAux_eq_map f.e0 f.c0 f.breaks hwf.1
  constructor
  · rw [heq, List.map_map]
    have hcomp : (Prod.fst ∘ fun p : Q × Int => (evalBij f p.1, -p.2)) =
        evalBij f ∘ Prod.fst := rfl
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
  rw [hxb, hneg_exp]
  rw [Q.mul_sub, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul, Q.sub_eq_add_neg,
      Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]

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
    have hrest : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    simp only [invBreaksAux, evalBijAux]
    by_cases hub : u ≤ b
    · simp only [hub, ite_true]
      have hy : Q.pow2 e * u + c ≤ Q.pow2 e * b + c :=
        Q.add_le_add_right (Q.mul_le_mul_of_nonneg_left hub (Q.le_of_lt (Q.pow2_pos e))) c
      rw [if_pos hy]
      rw [Q.left_distrib, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul,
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

/-- Left inverse cancellation: `f⁻¹(f(u)) = u` for every `u ∈ Q`. -/
theorem evalBij_inv_left {f : DyadicPABij} (hwf : f.WF) (u : Q) :
    evalBij (invBij f) (evalBij f u) = u :=
  evalBijAux_inv_left f.e0 f.c0 f.breaks hwf.1 u

/-- Exact involution of `invBij`: `(f⁻¹)⁻¹ = f`. -/
theorem invBij_invBij {f : DyadicPABij} (hwf : f.WF) :
    invBij (invBij f) = f := by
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

/-- Right inverse cancellation: `f(f⁻¹(y)) = y` for every `y ∈ Q`. -/
theorem evalBij_inv_right {f : DyadicPABij} (hwf : f.WF) (y : Q) :
    evalBij f (evalBij (invBij f) y) = y := by
  have h := evalBij_inv_left (invBij_wf hwf) y
  rwa [invBij_invBij hwf] at h

/-- Exact Breakpoint 1-Cocycle law for the inverse: `J_{f⁻¹}(y) = -J_f(f⁻¹(y))`. -/
theorem breakpoint_cocycle_inv {f : DyadicPABij} (hwf : f.WF) (y : Q) :
    (invBij f).jumpAt y = -(f.jumpAt (evalBij (invBij f) y)) := by
  unfold DyadicPABij.jumpAt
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
      · have hinv : evalBij (invBij f) y = b := by
          rw [h]; exact evalBij_inv_left hwf b
        rw [if_pos h, if_pos hinv]
      · have hinv : evalBij (invBij f) y ≠ b := fun he =>
          h (by rw [← he, evalBij_inv_right hwf y])
        rw [if_neg h, if_neg hinv, ih]
  exact hlook f.breaks

/-- Exact preservation of corner count and tropical variation under inversion `f ↦ f⁻¹`. -/
theorem tropical_inv_preserves_corners_and_variation {f : DyadicPABij} (hwf : f.WF) :
    (invBij f).tropCornerCount = f.tropCornerCount ∧
    (invBij f).tropVariation = f.tropVariation := by
  have hd1 := (invBij f).logTropRat_duality (invBij_wf hwf)
  have hd2 := f.logTropRat_duality hwf
  have heq : (invBij f).breaks = f.breaks.map (fun p => (evalBij f p.1, -p.2)) :=
    invBreaksAux_eq_map f.e0 f.c0 f.breaks hwf.1
  rw [hd1.2.2, hd2.2.2, hd1.2.1, hd2.2.1, heq, List.length_map, List.map_map]
  refine ⟨rfl, ?_⟩
  congr 1
  apply List.map_congr_left
  intro p _
  exact Int.natAbs_neg p.2

/-! ### Exact Piecewise-Affine Segment & Ray Lemmas for `evalBij` -/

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
    have hrest_asc : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    have hno_rest : ∀ q ∈ rest, ¬ (a < q.1 ∧ q.1 < b) :=
      fun q hq => hno q (List.Mem.tail _ hq)
    intro u hau hub
    by_cases hbx : b ≤ x
    · have hax : a ≤ x := Q.le_trans hab hbx
      have hux : u ≤ x := Q.le_trans hub hbx
      by_cases haeq : a = b
      · have hua : u = a := Q.le_antisymm (haeq ▸ hub) hau
        subst hua
        rw [Q.sub_self, Q.mul_zero, Q.add_zero]
      · have hab_lt : a < b := Q.lt_iff_le_not_le.mpr ⟨hab, fun hba => haeq (Q.le_antisymm hab hba)⟩
        have hax_lt : a < x := Q.lt_of_lt_of_le hab_lt hbx
        have hexp0 : expSumLe ((x, j) :: rest) a = 0 := by
          apply expSumLe_zero_of_all_gt
          intro q hq
          cases hq with
          | head => exact hax_lt
          | tail _ hq' =>
            exact Q.lt_trans hax_lt (qListStrictAsc_all_lt hasc q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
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

/-! ### Sorted Merge Without Duplicates & Exact Composition `compBij` -/

/-- Merge two strictly ascending `List Q` without duplicates. -/
def mergeSortedUnique : List Q → List Q → List Q
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSortedUnique xs (y :: ys)
    else if x = y then x :: mergeSortedUnique xs ys
    else y :: mergeSortedUnique (x :: xs) ys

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

theorem length_mergeSortedUnique_le (xs ys : List Q) :
    (mergeSortedUnique xs ys).length ≤ xs.length + ys.length := by
  match xs, ys with
  | [], ys => simp [mergeSortedUnique]
  | x :: xs, [] => simp [mergeSortedUnique]
  | x :: xs, y :: ys =>
    simp only [mergeSortedUnique]
    split
    · have ih := length_mergeSortedUnique_le xs (y :: ys)
      simp only [List.length_cons] at ih ⊢; omega
    · split
      · have ih := length_mergeSortedUnique_le xs ys
        simp only [List.length_cons] at ih ⊢; omega
      · have ih := length_mergeSortedUnique_le (x :: xs) ys
        simp only [List.length_cons] at ih ⊢; omega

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
    have hxs : QListStrictAsc xs := by cases xs with | nil => trivial | cons _ _ => exact hx.2
    have hys : QListStrictAsc ys := by cases ys with | nil => trivial | cons _ _ => exact hy.2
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

/-- Candidate breakpoint set of `f ∘ g`: sorted union `V(g) ∪ g⁻¹(V(f))`. -/
def compCandPts (f g : DyadicPABij) : List Q :=
  mergeSortedUnique g.breakpoints (f.breakpoints.map (evalBij (invBij g)))

/-- Exact canonical composition `f ∘ g : DyadicPABij` of two tropical rational bijections. -/
def compBij (f g : DyadicPABij) : DyadicPABij :=
  let P := compCandPts f g
  let raw := P.map (fun p => (p, f.jumpAt (evalBij g p) + g.jumpAt p))
  let breaks := raw.filter (fun q => decide (q.2 ≠ 0))
  ⟨f.e0 + g.e0, Q.pow2 f.e0 * g.c0 + f.c0, breaks⟩

private theorem qListStrictAsc_filter_map {P : List Q} (hP : QListStrictAsc P)
    (val : Q → Int) :
    QListStrictAsc (((P.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))).map Prod.fst) := by
  apply qListStrictAsc_filter
  rw [List.map_map]
  have hid : (Prod.fst ∘ fun p => (p, val p)) = id := rfl
  rwa [hid, List.map_id]

theorem compCandPts_strictAsc {f g : DyadicPABij} (hf : f.WF) (hg : g.WF) :
    QListStrictAsc (compCandPts f g) :=
  mergeSortedUnique_strictAsc hg.1
    (qListStrictAsc_map_mono (fun _ _ h => evalBij_strictMono (invBij_wf hg) h) hf.1)

theorem compBij_wf {f g : DyadicPABij} (hf : f.WF) (hg : g.WF) :
    (compBij f g).WF := by
  refine ⟨qListStrictAsc_filter_map (compCandPts_strictAsc hf hg) _, fun q hq => ?_⟩
  have := (List.mem_filter.mp hq).2
  simpa using this

private theorem jumpAtList_zero_of_not_mem {bs : List (Q × Int)} {u : Q}
    (hnm : u ∉ bs.map Prod.fst) : jumpAtList bs u = 0 := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    simp only [jumpAtList, hnm.1, ite_false]
    exact ih hnm.2

private theorem jumpAtList_filter_map (P : List Q) (hP : QListStrictAsc P) (val : Q → Int) (u : Q) :
    jumpAtList ((P.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))) u =
    if u ∈ P then val u else 0 := by
  induction P with
  | nil => simp [jumpAtList]
  | cons a rest ih =>
    have hrest : QListStrictAsc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hP.2
    have hih := ih hrest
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

/-- **Exact Breakpoint 1-Cocycle Law under Composition (`35B` Unification)**:
    For all well-formed tropical rational bijections `f, g` and every `u ∈ Q`,
    `J_{f ∘ g}(u) = J_f(g(u)) + J_g(u)`. -/
theorem breakpoint_cocycle_comp {f g : DyadicPABij} (hf : f.WF) (hg : g.WF) (u : Q) :
    (compBij f g).jumpAt u = f.jumpAt (evalBij g u) + g.jumpAt u := by
  change jumpAtList (compBij f g).breaks u = f.jumpAt (evalBij g u) + g.jumpAt u
  unfold compBij
  dsimp only
  rw [jumpAtList_filter_map (compCandPts f g) (compCandPts_strictAsc hf hg)]
  by_cases hmem : u ∈ compCandPts f g
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    have hnot_g : u ∉ g.breakpoints := fun h =>
      hmem (mem_mergeSortedUnique.mpr (Or.inl h))
    have hnot_f : evalBij g u ∉ f.breakpoints := fun h => by
      have hm : u ∈ f.breakpoints.map (evalBij (invBij g)) :=
        List.mem_map.mpr ⟨evalBij g u, h, evalBij_inv_left hg u⟩
      exact hmem (mem_mergeSortedUnique.mpr (Or.inr hm))
    have hg0 : g.jumpAt u = 0 := jumpAtList_zero_of_not_mem hnot_g
    have hf0 : f.jumpAt (evalBij g u) = 0 := jumpAtList_zero_of_not_mem hnot_f
    rw [hf0, hg0]; rfl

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
    have hrest_asc : QListStrictAsc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hP.2
    simp only [List.map_cons, List.sum_cons]
    cases bs with
    | nil =>
      have h0 : jumpAtList [] a = 0 := rfl
      have hrec := ih hrest_asc [] trivial (fun _ hx => by cases hx)
      simp only [expSumLe, h0, ite_self, Int.zero_add] at hrec ⊢
      exact hrec
    | cons p bs' =>
      rcases p with ⟨b, j⟩
      have hbs' : QListStrictAsc (bs'.map Prod.fst) := by
        cases bs' with
        | nil => trivial
        | cons _ _ => exact hbs.2
      have hbP : b ∈ a :: rest := hsub (b, j) (List.Mem.head _)
      cases hbP with
      | head =>
        have hsub' : ∀ q ∈ bs', q.1 ∈ rest := by
          intro q hq
          have hmem := hsub q (List.Mem.tail _ hq)
          cases hmem with
          | head =>
            have hlt := qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
            exact absurd hlt (Q.lt_irrefl _)
          | tail _ hm => exact hm
        have hrec := ih hrest_asc bs' hbs' hsub'
        have hja : jumpAtList ((a, j) :: bs') a = j := by simp [jumpAtList]
        have hrest_eq : rest.map (fun x => if x ≤ u then jumpAtList ((a, j) :: bs') x else 0) =
            rest.map (fun x => if x ≤ u then jumpAtList bs' x else 0) := by
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ a := (Q.ne_of_lt (qListStrictAsc_all_lt hP x hx)).symm
          simp [jumpAtList, hne]
        rw [hja, hrest_eq, ← hrec]
        rfl
      | tail _ hb_rest =>
        have hab : a < b := qListStrictAsc_all_lt hP b hb_rest
        have hsub' : ∀ q ∈ (b, j) :: bs', q.1 ∈ rest := by
          intro q hq
          cases hq with
          | head => exact hb_rest
          | tail _ hq' =>
            have hmem := hsub q (List.Mem.tail _ hq')
            cases hmem with
            | head =>
              have hbq : b < q.1 := qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩)
              exact absurd (Q.lt_trans hab hbq) (Q.lt_irrefl _)
            | tail _ hm => exact hm
        have hja : jumpAtList ((b, j) :: bs') a = 0 := by
          apply jumpAtList_zero_of_all_lt
          intro q hq
          cases hq with
          | head => exact hab
          | tail _ hq' =>
            exact Q.lt_trans hab (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
        rw [hja, ite_self, Int.zero_add]
        exact ih hrest_asc ((b, j) :: bs') hbs hsub'

private theorem expSumLe_map_mono (f g : DyadicPABij) (hf : f.WF) (hg : g.WF) (u : Q) :
    expSumLe f.breaks (evalBij g u) =
    ((compCandPts f g).map (fun x => if x ≤ u then f.jumpAt (evalBij g x) else 0)).sum := by
  let P := compCandPts f g
  have hP : QListStrictAsc P := compCandPts_strictAsc hf hg
  have hPg : QListStrictAsc (P.map (evalBij g)) :=
    qListStrictAsc_map_mono (fun _ _ h => evalBij_strictMono hg h) hP
  have hsub : ∀ p ∈ f.breaks, p.1 ∈ P.map (evalBij g) := by
    intro p hp
    have hm : evalBij (invBij g) p.1 ∈ P := by
      apply mem_mergeSortedUnique.mpr
      right
      exact List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    exact List.mem_map.mpr ⟨evalBij (invBij g) p.1, hm, evalBij_inv_right hg p.1⟩
  rw [expSumLe_eq_sum_jumpAt (P.map (evalBij g)) hPg f.breaks hf.1 hsub (evalBij g u),
      List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change (if evalBij g x ≤ evalBij g u then f.jumpAt (evalBij g x) else 0) =
         (if x ≤ u then f.jumpAt (evalBij g x) else 0)
  by_cases hxu : x ≤ u
  · rw [if_pos hxu, if_pos (evalBij_mono hg hxu)]
  · have hux : u < x := Q.not_le.mp hxu
    have hgt : evalBij g u < evalBij g x := evalBij_strictMono hg hux
    rw [if_neg hxu, if_neg (Q.not_le.mpr hgt)]

private theorem list_sum_map_add {α : Type} (l : List α) (f1 f2 : α → Int) :
    (l.map (fun x => f1 x + f2 x)).sum = (l.map f1).sum + (l.map f2).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Exact chain rule for right log-slopes: `rightExp (f ∘ g) u = rightExp f (g(u)) + rightExp g u`. -/
theorem rightExp_compBij {f g : DyadicPABij} (hf : f.WF) (hg : g.WF) (u : Q) :
    (compBij f g).rightExp u = f.rightExp (evalBij g u) + g.rightExp u := by
  unfold DyadicPABij.rightExp
  have hP := compCandPts_strictAsc hf hg
  have hsub_c : ∀ p ∈ (compBij f g).breaks, p.1 ∈ compCandPts f g := by
    intro p hp
    have hmem := (List.mem_filter.mp hp).1
    rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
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
    · simp only [hxu, ite_true]
      exact breakpoint_cocycle_comp hf hg x
    · simp [hxu]
  change (f.e0 + g.e0) + ((compCandPts f g).map (fun x => if x ≤ u then (compBij f g).jumpAt x else 0)).sum =
         (f.e0 + ((compCandPts f g).map (fun x => if x ≤ u then f.jumpAt (evalBij g x) else 0)).sum) +
         (g.e0 + ((compCandPts f g).map (fun x => if x ≤ u then g.jumpAt x else 0)).sum)
  rw [hmap_eq, list_sum_map_add]
  omega

/-- **Exact Pointwise Composition Soundness**:
    `evalBij (compBij f g) u = evalBij f (evalBij g u)` for EVERY `u ∈ Q`! -/
theorem evalBij_compBij {f g : DyadicPABij} (hf : f.WF) (hg : g.WF) (u : Q) :
    evalBij (compBij f g) u = evalBij f (evalBij g u) := by
  let P := compCandPts f g
  have hP : QListStrictAsc P := compCandPts_strictAsc hf hg
  have hsub_c : ∀ p ∈ (compBij f g).breaks, p.1 ∈ P := by
    intro p hp
    rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨x, hx, rfl⟩
    exact hx
  have hsub_g : ∀ p ∈ g.breaks, p.1 ∈ P := fun p hp =>
    mem_mergeSortedUnique.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hsub_f : ∀ p ∈ f.breaks, evalBij (invBij g) p.1 ∈ P := fun p hp =>
    mem_mergeSortedUnique.mpr (Or.inr (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))
  have hleft_step : ∀ {x : Q}, (∀ q ∈ P, x ≤ q) →
      evalBij (compBij f g) x = evalBij f (evalBij g x) := by
    intro x hx
    have hg_eq : evalBij g x = Q.pow2 g.e0 * x + g.c0 :=
      evalBijAux_left_ray g.e0 g.c0 g.breaks (fun p hp => hx p.1 (hsub_g p hp)) (Q.le_refl x)
    have hc_eq : evalBij (compBij f g) x = Q.pow2 (f.e0 + g.e0) * x + (Q.pow2 f.e0 * g.c0 + f.c0) :=
      evalBijAux_left_ray _ _ _ (fun p hp => hx p.1 (hsub_c p hp)) (Q.le_refl x)
    have hf_le : ∀ p ∈ f.breaks, evalBij g x ≤ p.1 := by
      intro p hp
      have h1 : x ≤ evalBij (invBij g) p.1 := hx _ (hsub_f p hp)
      have h2 := evalBij_mono hg h1
      rwa [evalBij_inv_right hg p.1] at h2
    have hf_eq : evalBij f (evalBij g x) = Q.pow2 f.e0 * evalBij g x + f.c0 :=
      evalBijAux_left_ray f.e0 f.c0 f.breaks hf_le (Q.le_refl _)
    rw [hc_eq, hf_eq, hg_eq, Q.pow2_add, Q.left_distrib, Q.mul_assoc, Q.add_assoc]
  -- Helper: on any interval [a, b] with no elements of P in (a, b), agreement at a lifts to [a, b]
  have hseg : ∀ {a b : Q}, a ≤ b → (∀ q ∈ P, ¬ (a < q ∧ q < b)) →
      evalBij (compBij f g) a = evalBij f (evalBij g a) →
      ∀ x : Q, a ≤ x → x ≤ b → evalBij (compBij f g) x = evalBij f (evalBij g x) := by
    intro a b hab hno ha x hax hxb
    have hno_g : ∀ p ∈ g.breaks, ¬ (a < p.1 ∧ p.1 < b) :=
      fun p hp => hno p.1 (hsub_g p hp)
    have hno_c : ∀ p ∈ (compBij f g).breaks, ¬ (a < p.1 ∧ p.1 < b) :=
      fun p hp => hno p.1 (hsub_c p hp)
    have hno_f : ∀ p ∈ f.breaks, ¬ (evalBij g a < p.1 ∧ p.1 < evalBij g b) := by
      intro p hp ⟨h1, h2⟩
      have hlt1 : a < evalBij (invBij g) p.1 := by
        have := evalBij_strictMono (invBij_wf hg) h1
        rwa [evalBij_inv_left hg a] at this
      have hlt2 : evalBij (invBij g) p.1 < b := by
        have := evalBij_strictMono (invBij_wf hg) h2
        rwa [evalBij_inv_left hg b] at this
      exact hno _ (hsub_f p hp) ⟨hlt1, hlt2⟩
    have hg_x := evalBijAux_affine_of_no_breaks_in g.e0 g.c0 g.breaks hg.1 hab hno_g x hax hxb
    have hc_x := evalBijAux_affine_of_no_breaks_in (compBij f g).e0 (compBij f g).c0
      (compBij f g).breaks (compBij_wf hf hg).1 hab hno_c x hax hxb
    have hf_x := evalBijAux_affine_of_no_breaks_in f.e0 f.c0 f.breaks hf.1
      (evalBij_mono hg hab) hno_f (evalBij g x) (evalBij_mono hg hax) (evalBij_mono hg hxb)
    change evalBij (compBij f g) x = evalBij (compBij f g) a +
      Q.pow2 ((compBij f g).rightExp a) * (x - a) at hc_x
    change evalBij g x = evalBij g a + Q.pow2 (g.rightExp a) * (x - a) at hg_x
    change evalBij f (evalBij g x) = evalBij f (evalBij g a) +
      Q.pow2 (f.rightExp (evalBij g a)) * (evalBij g x - evalBij g a) at hf_x
    have hg_diff : evalBij g x - evalBij g a = Q.pow2 (g.rightExp a) * (x - a) := by
      rw [hg_x, Q.sub_eq_add_neg, Q.add_comm (evalBij g a), Q.add_assoc,
          Q.add_neg_cancel, Q.add_zero]
    rw [hc_x, hf_x, ha, hg_diff, rightExp_compBij hf hg a, Q.pow2_add, Q.mul_assoc]
  -- Helper: on right ray [a, ∞) with all elements of P ≤ a, agreement at a lifts to [a, ∞)
  have hright : ∀ {a : Q}, (∀ q ∈ P, q ≤ a) →
      evalBij (compBij f g) a = evalBij f (evalBij g a) →
      ∀ x : Q, a ≤ x → evalBij (compBij f g) x = evalBij f (evalBij g x) := by
    intro a hle ha x hax
    have hg_x := evalBijAux_right_ray g.e0 g.c0 g.breaks hg.1
      (fun p hp => hle p.1 (hsub_g p hp)) hax
    have hc_x := evalBijAux_right_ray (compBij f g).e0 (compBij f g).c0
      (compBij f g).breaks (compBij_wf hf hg).1 (fun p hp => hle p.1 (hsub_c p hp)) hax
    have hf_le : ∀ p ∈ f.breaks, p.1 ≤ evalBij g a := by
      intro p hp
      have h1 : evalBij (invBij g) p.1 ≤ a := hle _ (hsub_f p hp)
      have h2 := evalBij_mono hg h1
      rwa [evalBij_inv_right hg p.1] at h2
    have hf_x := evalBijAux_right_ray f.e0 f.c0 f.breaks hf.1 hf_le (evalBij_mono hg hax)
    change evalBij (compBij f g) x = evalBij (compBij f g) a +
      Q.pow2 ((compBij f g).rightExp a) * (x - a) at hc_x
    change evalBij g x = evalBij g a + Q.pow2 (g.rightExp a) * (x - a) at hg_x
    change evalBij f (evalBij g x) = evalBij f (evalBij g a) +
      Q.pow2 (f.rightExp (evalBij g a)) * (evalBij g x - evalBij g a) at hf_x
    have hg_diff : evalBij g x - evalBij g a = Q.pow2 (g.rightExp a) * (x - a) := by
      rw [hg_x, Q.sub_eq_add_neg, Q.add_comm (evalBij g a), Q.add_assoc,
          Q.add_neg_cancel, Q.add_zero]
    rw [hc_x, hf_x, ha, hg_diff, rightExp_compBij hf hg a, Q.pow2_add, Q.mul_assoc]
  -- Sweep across the finite sorted list P!
  cases hPeq : P with
  | nil =>
    exact hleft_step (fun q hq => by rw [hPeq] at hq; cases hq)
  | cons p0 rest =>
    by_cases hu0 : u ≤ p0
    · apply hleft_step
      intro q hq
      rw [hPeq] at hq
      cases hq with
      | head => exact hu0
      | tail _ hq' =>
        rw [hPeq] at hP
        exact Q.le_trans hu0 (Q.le_of_lt (qListStrictAsc_all_lt hP q hq'))
    · have hp0_eq : evalBij (compBij f g) p0 = evalBij f (evalBij g p0) := by
        apply hleft_step
        intro q hq
        rw [hPeq] at hq
        cases hq with
        | head => exact Q.le_refl _
        | tail _ hq' =>
          rw [hPeq] at hP
          exact Q.le_of_lt (qListStrictAsc_all_lt hP q hq')
      -- Induction over suffix `p :: rs` with invariant: every `q ∈ P` satisfies `q ≤ p ∨ q ∈ rs`
      have hsweep : ∀ (p : Q) (rs : List Q), QListStrictAsc (p :: rs) →
          (∀ q ∈ P, q ≤ p ∨ q ∈ rs) →
          evalBij (compBij f g) p = evalBij f (evalBij g p) →
          p ≤ u → evalBij (compBij f g) u = evalBij f (evalBij g u) := by
        intro p rs
        induction rs generalizing p with
        | nil =>
          intro _ hcov hp hpu
          exact hright (fun q hq => by
            rcases hcov q hq with h1 | h2
            · exact h1
            · cases h2) hp u hpu
        | cons p' rs' ih =>
          intro hasc hcov hp hpu
          have hno : ∀ q ∈ P, ¬ (p < q ∧ q < p') := by
            intro q hq ⟨h1, h2⟩
            rcases hcov q hq with hle | hmem
            · exact Q.lt_irrefl p (Q.lt_of_lt_of_le h1 hle)
            · cases hmem with
              | head => exact Q.lt_irrefl p' h2
              | tail _ hmem' =>
                have hgt := qListStrictAsc_all_lt hasc.2 q hmem'
                exact Q.lt_irrefl p' (Q.lt_trans hgt h2)
          by_cases hup' : u ≤ p'
          · exact hseg (Q.le_of_lt hasc.1) hno hp u hpu hup'
          · have hp'_eq : evalBij (compBij f g) p' = evalBij f (evalBij g p') :=
              hseg (Q.le_of_lt hasc.1) hno hp p' (Q.le_of_lt hasc.1) (Q.le_refl p')
            have hcov' : ∀ q ∈ P, q ≤ p' ∨ q ∈ rs' := by
              intro q hq
              rcases hcov q hq with hle | hmem
              · exact Or.inl (Q.le_trans hle (Q.le_of_lt hasc.1))
              · cases hmem with
                | head => exact Or.inl (Q.le_refl p')
                | tail _ hmem' => exact Or.inr hmem'
            exact ih p' hasc.2 hcov' hp'_eq (Q.le_of_lt (Q.not_le.mp hup'))
      rw [hPeq] at hP
      exact hsweep p0 rest hP
        (fun q hq => by
          rw [hPeq] at hq
          cases hq with
          | head => exact Or.inl (Q.le_refl p0)
          | tail _ hq' => exact Or.inr hq')
        hp0_eq (Q.le_of_lt (Q.not_le.mp hu0))

private theorem list_sum_natAbs_filter_map (P : List Q) (val : Q → Int) :
    (((P.map (fun p => (p, val p))).filter (fun q => decide (q.2 ≠ 0))).map
      (fun q => q.2.natAbs)).sum = (P.map (fun p => (val p).natAbs)).sum := by
  induction P with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    dsimp only
    by_cases h : val a ≠ 0
    · rw [decide_eq_true h, if_pos rfl]
      simp only [List.map_cons, List.sum_cons, ih]
    · have h0 : val a = 0 := by omega
      rw [decide_eq_false h, if_neg Bool.false_ne_true, h0]
      simp only [Int.natAbs_zero, Nat.zero_add]
      exact ih

private theorem list_sum_natAbs_add_le {α : Type} (l : List α) (f1 f2 : α → Int) :
    (l.map (fun x => (f1 x + f2 x).natAbs)).sum ≤
    (l.map (fun x => (f1 x).natAbs)).sum + (l.map (fun x => (f2 x).natAbs)).sum := by
  induction l with
  | nil => exact Nat.zero_le 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have htri : (f1 a + f2 a).natAbs ≤ (f1 a).natAbs + (f2 a).natAbs := Int.natAbs_add_le _ _
    omega

private theorem sum_natAbs_eq_of_candPts (P : List Q) (hP : QListStrictAsc P)
    (bs : List (Q × Int)) (hbs : QListStrictAsc (bs.map Prod.fst))
    (hsub : ∀ p ∈ bs, p.1 ∈ P) :
    (P.map (fun x => (jumpAtList bs x).natAbs)).sum =
    (bs.map (fun p => p.2.natAbs)).sum := by
  induction P generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons p rest => exact absurd (hsub p (List.Mem.head _)) (by simp)
  | cons a rest ih =>
    have hrest_asc : QListStrictAsc rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hP.2
    simp only [List.map_cons, List.sum_cons]
    cases bs with
    | nil =>
      have hrec := ih hrest_asc [] trivial (fun _ hx => by cases hx)
      simp only [jumpAtList, List.map_nil, List.sum_nil, Int.natAbs_zero, Nat.zero_add] at hrec ⊢
      exact hrec
    | cons p bs' =>
      rcases p with ⟨b, j⟩
      have hbs' : QListStrictAsc (bs'.map Prod.fst) := by
        cases bs' with
        | nil => trivial
        | cons _ _ => exact hbs.2
      have hbP : b ∈ a :: rest := hsub (b, j) (List.Mem.head _)
      cases hbP with
      | head =>
        have hsub' : ∀ q ∈ bs', q.1 ∈ rest := by
          intro q hq
          have hmem := hsub q (List.Mem.tail _ hq)
          cases hmem with
          | head =>
            have hlt := qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
            exact absurd hlt (Q.lt_irrefl _)
          | tail _ hm => exact hm
        have hrec := ih hrest_asc bs' hbs' hsub'
        have hja : jumpAtList ((a, j) :: bs') a = j := by simp [jumpAtList]
        have hrest_eq : rest.map (fun x => (jumpAtList ((a, j) :: bs') x).natAbs) =
            rest.map (fun x => (jumpAtList bs' x).natAbs) := by
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ a := (Q.ne_of_lt (qListStrictAsc_all_lt hP x hx)).symm
          simp [jumpAtList, hne]
        rw [hja, hrest_eq, hrec]
        rfl
      | tail _ hb_rest =>
        have hab : a < b := qListStrictAsc_all_lt hP b hb_rest
        have hsub' : ∀ q ∈ (b, j) :: bs', q.1 ∈ rest := by
          intro q hq
          cases hq with
          | head => exact hb_rest
          | tail _ hq' =>
            have hmem := hsub q (List.Mem.tail _ hq')
            cases hmem with
            | head =>
              have hbq : b < q.1 := qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩)
              exact absurd (Q.lt_trans hab hbq) (Q.lt_irrefl _)
            | tail _ hm => exact hm
        have hja : jumpAtList ((b, j) :: bs') a = 0 := by
          apply jumpAtList_zero_of_all_lt
          intro q hq
          cases hq with
          | head => exact hab
          | tail _ hq' =>
            exact Q.lt_trans hab (qListStrictAsc_all_lt hbs q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
        rw [hja]
        change 0 + _ = _
        rw [Nat.zero_add]
        exact ih hrest_asc ((b, j) :: bs') hbs hsub'

/-- **Headline Theorem (Tropical Bézout Composition Corner & Variation Bound — `35B` Unification)**:
    Under composition `f ∘ g` of any two 1D tropical rational bijections `f, g : DyadicPABij`:
    1. Exact functional composition `evalBij (compBij f g) u = evalBij f (evalBij g u)`,
    2. Exact Breakpoint 1-Cocycle Law `J_{f ∘ g}(u) = J_f(g(u)) + J_g(u)` (equivalently in
       signed tropical multiplicities of `logTropRat`),
    3. Corner locus inclusion `V(f ∘ g) ⊆ V(g) ∪ g⁻¹(V(f))`,
    4. **Corner-Count Subadditivity**: `|V(f ∘ g)| ≤ |V(f)| + |V(g)|`,
    5. **Tropical Variation Subadditivity**: `V_trop(f ∘ g) ≤ V_trop(f) + V_trop(g)`. -/
theorem tropical_composition_corner_bound {f g : DyadicPABij} (hf : f.WF) (hg : g.WF) :
    (compBij f g).WF ∧
    (∀ u : Q, evalBij (compBij f g) u = evalBij f (evalBij g u)) ∧
    (∀ u : Q, signedTropMult (compBij f g).logTropRat u =
      signedTropMult f.logTropRat (evalBij g u) + signedTropMult g.logTropRat u) ∧
    (∀ u ∈ (compBij f g).breakpoints, u ∈ g.breakpoints ∨ evalBij g u ∈ f.breakpoints) ∧
    (compBij f g).tropCornerCount ≤ f.tropCornerCount + g.tropCornerCount ∧
    (compBij f g).tropVariation ≤ f.tropVariation + g.tropVariation := by
  have hcomp_wf := compBij_wf hf hg
  have hd_fg := (compBij f g).logTropRat_duality hcomp_wf
  have hd_f := f.logTropRat_duality hf
  have hd_g := g.logTropRat_duality hg
  have hcoc : ∀ u : Q, signedTropMult (compBij f g).logTropRat u =
      signedTropMult f.logTropRat (evalBij g u) + signedTropMult g.logTropRat u := fun u => by
    rw [hd_fg.1 u, hd_f.1 (evalBij g u), hd_g.1 u]
    exact breakpoint_cocycle_comp hf hg u
  have hsub_bp : ∀ u ∈ (compBij f g).breakpoints,
      u ∈ g.breakpoints ∨ evalBij g u ∈ f.breakpoints := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
    have hmem := (List.mem_filter.mp hp).1
    rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
    rcases mem_mergeSortedUnique.mp hx with hg_in | hf_in
    · exact Or.inl hg_in
    · rcases List.mem_map.mp hf_in with ⟨y, hy, rfl⟩
      right
      rwa [evalBij_inv_right hg y]
  have hcnt : (compBij f g).tropCornerCount ≤ f.tropCornerCount + g.tropCornerCount := by
    rw [hd_fg.2.2, hd_f.2.2, hd_g.2.2]
    have h1 : (compBij f g).breaks.length ≤ (compCandPts f g).length := by
      unfold compBij
      dsimp only
      have := List.length_filter_le (fun q : Q × Int => decide (q.2 ≠ 0))
        ((compCandPts f g).map (fun p => (p, f.jumpAt (evalBij g p) + g.jumpAt p)))
      rwa [List.length_map] at this
    have h2 : (compCandPts f g).length ≤ g.breaks.length + f.breaks.length := by
      have hm := length_mergeSortedUnique_le g.breakpoints (f.breakpoints.map (evalBij (invBij g)))
      simp only [DyadicPABij.breakpoints, List.length_map] at hm
      exact hm
    omega
  have hvar : (compBij f g).tropVariation ≤ f.tropVariation + g.tropVariation := by
    rw [hd_fg.2.1, hd_f.2.1, hd_g.2.1]
    have hP := compCandPts_strictAsc hf hg
    have h1 : ((compBij f g).breaks.map (fun p => p.2.natAbs)).sum =
        ((compCandPts f g).map (fun p => (f.jumpAt (evalBij g p) + g.jumpAt p).natAbs)).sum :=
      list_sum_natAbs_filter_map (compCandPts f g) (fun p => f.jumpAt (evalBij g p) + g.jumpAt p)
    have h2 := list_sum_natAbs_add_le (compCandPts f g)
      (fun p => f.jumpAt (evalBij g p)) (fun p => g.jumpAt p)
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
      rw [List.map_map] at hs
      exact hs
    rw [h1]
    omega
  exact ⟨hcomp_wf, evalBij_compBij hf hg, hcoc, hsub_bp, hcnt, hvar⟩

/-! ### Iterated Word Subadditivity & Direct Tropical Representation of Pure-`F+` Generators -/

/-- Identity tropical rational bijection `id(u) = u`. -/
def idBij : DyadicPABij := ⟨0, 0, []⟩

theorem idBij_wf : idBij.WF := ⟨trivial, fun _ h => by cases h⟩

theorem evalBij_id (u : Q) : evalBij idBij u = u := by
  simp [evalBij, evalBijAux, idBij, Q.pow2_zero, Q.one_mul, Q.add_zero]

/-- Compose a finite word of tropical rational bijections `[g_1, ..., g_n]`. -/
def compWord : List DyadicPABij → DyadicPABij
  | [] => idBij
  | g :: gs => compBij g (compWord gs)

/-- **Iterated Word Composition Bound**: for any word of `n` tropical rational bijections,
    both `|V|` and `V_trop` are subadditive over the word length. -/
theorem tropical_word_composition_bound (ws : List DyadicPABij)
    (hwf : ∀ g ∈ ws, g.WF) :
    (compWord ws).WF ∧
    (compWord ws).tropCornerCount ≤ (ws.map DyadicPABij.tropCornerCount).sum ∧
    (compWord ws).tropVariation ≤ (ws.map DyadicPABij.tropVariation).sum := by
  induction ws with
  | nil =>
    refine ⟨idBij_wf, ?_, ?_⟩
    · simp only [compWord, List.map_nil, List.sum_nil]
      have hd := idBij.logTropRat_duality idBij_wf
      rw [hd.2.2]; exact Nat.zero_le 0
    · simp only [compWord, List.map_nil, List.sum_nil]
      have hd := idBij.logTropRat_duality idBij_wf
      rw [hd.2.1]; exact Nat.zero_le 0
  | cons g rest ih =>
    have hg : g.WF := hwf g (List.Mem.head _)
    have hrest := ih (fun x hx => hwf x (List.Mem.tail _ hx))
    have hstep := tropical_composition_corner_bound hg hrest.1
    simp only [compWord, List.map_cons, List.sum_cons]
    exact ⟨hstep.1, Nat.le_trans hstep.2.2.2.2.1 (Nat.add_le_add_left hrest.2.1 _),
                    Nat.le_trans hstep.2.2.2.2.2 (Nat.add_le_add_left hrest.2.2 _)⟩

/-! ### Exact Direct Tropical Representation of Pure-`F+` Bracket Generators `B_i` & Thompson's `F` Relation -/

/-- Exact Pure-`F+` / Thompson-`F` bracket generator `B_i` (`push B_i` in `LazyDyadicTropical`):
    `B_i(u) = u` for `u ≤ i`, `2u - i` for `i ≤ u ≤ i + 1`, `u + 1` for `u ≥ i + 1`. -/
def genB (i : Int) : DyadicPABij :=
  ⟨0, 0, [(Q.ofInt i, 1), (Q.ofInt (i + 1), -1)]⟩

/-- Explicit 2-term Tropical Rational representation of `B_i`:
    `τ_+(u) = max(u, 2u - i)`, `τ_-(u) = max(0, u - (i + 1))`. -/
def genBTropRat (i : Int) : TropRat :=
  ⟨⟨⟨1, 0⟩, [⟨2, Q.ofInt (-i)⟩]⟩, ⟨⟨0, 0⟩, [⟨1, Q.ofInt (-(i + 1))⟩]⟩⟩

theorem genB_wf (i : Int) : (genB i).WF := by
  refine ⟨⟨(Q.ofInt_lt_iff i (i + 1)).mpr (by omega), trivial⟩, fun p hp => ?_⟩
  simp only [genB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> omega

/-- Exact piecewise evaluation of `genB i` matching `LazyDyadicTropical.evalGen .push .B i`. -/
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
    unfold evalBijAux
    dsimp only
    by_cases hle2 : u ≤ Q.ofInt (i + 1)
    · rw [if_pos hle2, if_pos hle2, h2, Q.sub_eq_add_neg]
    · rw [if_neg hle2, if_neg hle2, hc2]
      unfold evalBijAux
      rw [h3, Q.one_mul]

/-- **Exact Tropical Rational Realization of Pure-`F+` Generator `B_i`**:
    `evalBij (genB i) u = max(u, 2u - i) - max(0, u - (i + 1))` for ALL `u ∈ Q`,
    with `|V(B_i)| = 2`, `V_trop(B_i) = 2`, and `Candidate 101` `BBox = (lo = i, ts = i + 1, sh = +1)`. -/
theorem genB_exact_tropical_duality (i : Int) :
    (∀ u : Q, evalBij (genB i) u = evalRat (genBTropRat i) u) ∧
    (genB i).tropCornerCount = 2 ∧
    (genB i).tropVariation = 2 ∧
    (∀ u : Q, u ≤ Q.ofInt i → evalRat (genBTropRat i) u = u) ∧
    (∀ u : Q, Q.ofInt (i + 1) ≤ u → evalRat (genBTropRat i) u = u + 1) := by
  have heval : ∀ u : Q, evalBij (genB i) u = evalRat (genBTropRat i) u := by
    intro u
    rw [evalBij_genB]
    change (if u ≤ Q.ofInt i then u
            else if u ≤ Q.ofInt (i + 1) then Q.ofInt 2 * u - Q.ofInt i
            else u + 1) =
           Q.qmax (Q.ofInt 1 * u + 0) (Q.ofInt 2 * u + Q.ofInt (-i)) -
           Q.qmax (Q.ofInt 0 * u + 0) (Q.ofInt 1 * u + Q.ofInt (-(i + 1)))
    have hnum_split : Q.qmax (Q.ofInt 1 * u + 0) (Q.ofInt 2 * u + Q.ofInt (-i)) =
        if u ≤ Q.ofInt i then u else Q.ofInt 2 * u - Q.ofInt i := by
      have h1 : Q.ofInt 1 * u + 0 = u := by
        show (1 : Q) * u + 0 = u; rw [Q.one_mul, Q.add_zero]
      have h2 : Q.ofInt 2 * u + Q.ofInt (-i) = Q.ofInt 2 * u - Q.ofInt i := by
        rw [Q.ofInt_neg, Q.sub_eq_add_neg]
      rw [h1, h2]
      have hcmp : u ≤ Q.ofInt 2 * u - Q.ofInt i ↔ Q.ofInt i ≤ u := by
        have h2u : Q.ofInt 2 * u = u + u := by
          have : Q.ofInt 2 = (1 : Q) + 1 := by
            show Q.ofInt 2 = Q.ofInt 1 + Q.ofInt 1; rw [← Q.ofInt_add]; rfl
          rw [this, Q.right_distrib, Q.one_mul]
        rw [h2u]
        constructor
        · intro h
          have h' := Q.add_le_add_left (Q.add_le_add_right h (Q.ofInt i)) (-u)
          have hL : -u + (u + Q.ofInt i) = Q.ofInt i := by
            rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
          have hR : -u + ((u + u - Q.ofInt i) + Q.ofInt i) = u := by
            rw [Q.sub_eq_add_neg, Q.add_assoc (u + u), Q.neg_add_cancel, Q.add_zero,
                ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
          rwa [hL, hR] at h'
        · intro h
          have h' := Q.add_le_add_right (Q.add_le_add_left h u) (-Q.ofInt i)
          have hL : u + Q.ofInt i + -Q.ofInt i = u := by
            rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          have hR : u + u + -Q.ofInt i = u + u - Q.ofInt i := rfl
          rwa [hL, hR] at h'
      by_cases hle : u ≤ Q.ofInt i
      · rw [if_pos hle]
        by_cases heq : u = Q.ofInt i
        · subst heq
          have hr : Q.ofInt 2 * Q.ofInt i - Q.ofInt i = Q.ofInt i := by
            rw [← Q.ofInt_mul, ← Q.ofInt_sub]; congr 1; omega
          rw [hr, Q.qmax_idem]
        · have hlt : u < Q.ofInt i := Q.lt_iff_le_not_le.mpr ⟨hle, fun h => heq (Q.le_antisymm hle h)⟩
          have hgt : Q.ofInt 2 * u - Q.ofInt i < u :=
            Q.not_le.mp (fun h => Q.lt_irrefl _ (Q.lt_of_lt_of_le hlt (hcmp.mp h)))
          exact Q.qmax_eq_left (Q.le_of_lt hgt)
      · rw [if_neg hle]
        exact Q.qmax_eq_right (hcmp.mpr (Q.le_of_lt (Q.not_le.mp hle)))
    have hden_split : Q.qmax (Q.ofInt 0 * u + 0) (Q.ofInt 1 * u + Q.ofInt (-(i + 1))) =
        if u ≤ Q.ofInt (i + 1) then 0 else u - Q.ofInt (i + 1) := by
      have h0 : Q.ofInt 0 * u + 0 = 0 := by
        show (0 : Q) * u + 0 = 0; rw [Q.zero_mul, Q.zero_add]
      have h1 : Q.ofInt 1 * u + Q.ofInt (-(i + 1)) = u - Q.ofInt (i + 1) := by
        rw [Q.ofInt_neg, Q.sub_eq_add_neg]; show (1 : Q) * u + _ = _; rw [Q.one_mul]
      rw [h0, h1]
      by_cases hle : u ≤ Q.ofInt (i + 1)
      · rw [if_pos hle]
        have hsub : u - Q.ofInt (i + 1) ≤ 0 := by
          have := Q.add_le_add_right hle (-Q.ofInt (i + 1))
          rwa [Q.add_neg_cancel] at this
        exact Q.qmax_eq_left hsub
      · rw [if_neg hle]
        exact Q.qmax_eq_right (Q.sub_nonneg.mpr (Q.le_of_lt (Q.not_le.mp hle)))
    rw [hnum_split, hden_split]
    by_cases h1 : u ≤ Q.ofInt i
    · have h2 : u ≤ Q.ofInt (i + 1) :=
        Q.le_trans h1 (Q.le_of_lt ((Q.ofInt_lt_iff i (i + 1)).mpr (by omega)))
      rw [if_pos h1, if_pos h1, if_pos h2, Q.sub_eq_add_neg]
      have hneg0 : -(0 : Q) = 0 := by apply Q.ext <;> rfl
      rw [hneg0, Q.add_zero]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : u ≤ Q.ofInt (i + 1)
      · rw [if_pos h2, if_pos h2]
        have hneg0 : -(0 : Q) = 0 := by apply Q.ext <;> rfl
        rw [Q.sub_eq_add_neg (Q.ofInt 2 * u - Q.ofInt i) 0, hneg0, Q.add_zero]
      · rw [if_neg h2, if_neg h2]
        have h2u : Q.ofInt 2 * u = u + u := by
          have : Q.ofInt 2 = (1 : Q) + 1 := by
            show Q.ofInt 2 = Q.ofInt 1 + Q.ofInt 1; rw [← Q.ofInt_add]; rfl
          rw [this, Q.right_distrib, Q.one_mul]
        have hi1 : Q.ofInt (i + 1) = Q.ofInt i + 1 := Q.ofInt_add i 1
        rw [h2u, hi1, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        symm
        calc
          (u + u + -Q.ofInt i) + (-u + (Q.ofInt i + 1))
            = u + (u + (-Q.ofInt i + (-u + (Q.ofInt i + 1)))) := by
                rw [Q.add_assoc u u, Q.add_assoc u (u + -Q.ofInt i), Q.add_assoc u (-Q.ofInt i)]
          _ = u + (u + (-u + (-Q.ofInt i + (Q.ofInt i + 1)))) := by
                rw [← Q.add_assoc (-Q.ofInt i) (-u), Q.add_comm (-Q.ofInt i) (-u),
                    Q.add_assoc (-u) (-Q.ofInt i)]
          _ = u + ((u + -u) + ((-Q.ofInt i + Q.ofInt i) + 1)) := by
                rw [← Q.add_assoc u (-u), ← Q.add_assoc (-Q.ofInt i) (Q.ofInt i)]
          _ = u + (0 + (0 + 1)) := by rw [Q.add_neg_cancel, Q.neg_add_cancel]
          _ = u + 1 := by rw [Q.zero_add, Q.zero_add]
  have hd := (genB i).logTropRat_duality (genB_wf i)
  refine ⟨heval, ?_, ?_, ?_, ?_⟩
  · rw [hd.2.2]; rfl
  · rw [hd.2.1]; rfl
  · intro u hu
    rw [← heval u, evalBij_genB, if_pos hu]
  · intro u hu
    rw [← heval u, evalBij_genB]
    have hgt : Q.ofInt i < u :=
      Q.lt_of_lt_of_le ((Q.ofInt_lt_iff i (i + 1)).mpr (by omega)) hu
    rw [if_neg (Q.not_le.mpr hgt)]
    by_cases heq : u = Q.ofInt (i + 1)
    · subst heq
      rw [if_pos (Q.le_refl _), ← Q.ofInt_mul, ← Q.ofInt_sub]
      show Q.ofInt (2 * (i + 1) - i) = Q.ofInt (i + 1) + Q.ofInt 1
      rw [← Q.ofInt_add]; congr 1; omega
    · have hgt2 : Q.ofInt (i + 1) < u :=
        Q.lt_iff_le_not_le.mpr ⟨hu, fun h => heq (Q.le_antisymm h hu)⟩
      rw [if_neg (Q.not_le.mpr hgt2)]

/-- **Exact Thompson's Group `F` Defining Relation in Tropical Rational Bijections**:
    For all integers `j < i`, `B_{i+1} ∘ B_j = B_j ∘ B_i` pointwise on all of `Q`! -/
theorem thompson_F_relation_genB {j i : Int} (hji : j < i) (u : Q) :
    evalBij (compBij (genB (i + 1)) (genB j)) u =
    evalBij (compBij (genB j) (genB i)) u := by
  rw [evalBij_compBij (genB_wf (i + 1)) (genB_wf j) u,
      evalBij_compBij (genB_wf j) (genB_wf i) u,
      evalBij_genB j u, evalBij_genB i u]
  have hj1i : Q.ofInt (j + 1) ≤ Q.ofInt i := (Q.ofInt_le_iff _ _).mpr (by omega)
  have hji_q : Q.ofInt j < Q.ofInt i := (Q.ofInt_lt_iff _ _).mpr hji
  have hii1 : Q.ofInt i < Q.ofInt (i + 1) := (Q.ofInt_lt_iff _ _).mpr (by omega)
  have hi12 : Q.ofInt (i + 1) < Q.ofInt (i + 2) := (Q.ofInt_lt_iff _ _).mpr (by omega)
  have hj01 : Q.ofInt j < Q.ofInt (j + 1) := (Q.ofInt_lt_iff _ _).mpr (by omega)
  by_cases h1 : u ≤ Q.ofInt j
  · have h2 : u ≤ Q.ofInt i := Q.le_trans h1 (Q.le_of_lt hji_q)
    have h3 : u ≤ Q.ofInt (i + 1) := Q.le_trans h2 (Q.le_of_lt hii1)
    rw [if_pos h1, if_pos h2, evalBij_genB (i + 1) u, evalBij_genB j u, if_pos h3, if_pos h1]
  · rw [if_neg h1]
    have h1' : Q.ofInt j < u := Q.not_le.mp h1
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
      have h2' : Q.ofInt (j + 1) < u := Q.not_le.mp h2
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
              have := Q.add_lt_add h3' h3'
              have hsub := Q.add_lt_add_right this (-Q.ofInt i)
              have hL : Q.ofInt i + Q.ofInt i + -Q.ofInt i = Q.ofInt i := by
                rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
              rwa [hL] at hsub
            exact Q.lt_of_le_of_lt hj1i hgt_i
          have h2u_gt_j : Q.ofInt j < Q.ofInt 2 * u - Q.ofInt i :=
            Q.lt_trans hj01 h2u_gt_j1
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

/-! ### Universal Direct Tropical Rational Realization of Every `DyadicPABij` -/

/-- Minimum cumulative log-slope exponent along `bs` starting from `e`. -/
def minCumExp (e : Int) : List (Q × Int) → Int
  | [] => e
  | (_, j) :: rest => min e (minCumExp (e + j) rest)

/-- Non-negative dyadic shift `D` clearing all negative slope exponents of `f`. -/
def DyadicPABij.minExpShift (f : DyadicPABij) : Nat :=
  let m := minCumExp f.e0 f.breaks
  if m < 0 then (-m).toNat else 0

/-- Scaled integer slope-jump list of `2^D · f`. -/
def scaledJumpsAux (D : Nat) (e : Int) : List (Q × Int) → List (Q × Int)
  | [] => []
  | (b, j) :: rest =>
    (b, ((2 ^ (e + j + (D : Int)).toNat : Nat) : Int) -
        ((2 ^ (e + (D : Int)).toNat : Nat) : Int)) ::
    scaledJumpsAux D (e + j) rest

/-- Exact integer-slope piecewise-linear representation of `2^D · f`. -/
def DyadicPABij.directScaledPL (f : DyadicPABij) : PLInt :=
  let D := f.minExpShift
  ⟨((2 ^ (f.e0 + (D : Int)).toNat : Nat) : Int),
   Q.pow2 (D : Int) * f.c0,
   scaledJumpsAux D f.e0 f.breaks⟩

/-- Canonical direct 1D Tropical Rational representation of `2^D · f` as `τ_+^dir - τ_-^dir`. -/
def DyadicPABij.directTropRat (f : DyadicPABij) : TropRat :=
  canonicalDecomp f.directScaledPL

private theorem minCumExp_le_self (e : Int) (bs : List (Q × Int)) :
    minCumExp e bs ≤ e := by
  cases bs with
  | nil => exact Int.le_refl e
  | cons p rest => exact Int.min_le_left _ _

private theorem scaledJumpsAux_map_fst (D : Nat) (e : Int) (bs : List (Q × Int)) :
    (scaledJumpsAux D e bs).map Prod.fst = bs.map Prod.fst := by
  induction bs generalizing e with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    simp only [scaledJumpsAux, List.map_cons, ih (e + j)]

private theorem nat_pow2_strictMono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hlt : a < k
    · have h1 := ih hlt
      rw [Nat.pow_succ]; omega
    · have heq : a = k := by omega
      subst heq
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ a := by
        induction a with
        | zero => exact Nat.zero_lt_one
        | succ m ihm => rw [Nat.pow_succ]; omega
      omega

private theorem scaledJumpsAux_ne_zero (D : Nat) (e : Int) (bs : List (Q × Int))
    (hge : 0 ≤ minCumExp e bs + (D : Int)) (hne : ∀ p ∈ bs, p.2 ≠ 0) :
    ∀ p ∈ scaledJumpsAux D e bs, p.2 ≠ 0 := by
  induction bs generalizing e with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hj : j ≠ 0 := hne (b, j) (List.Mem.head _)
    have hmin_e : minCumExp e ((b, j) :: rest) ≤ e := Int.min_le_left _ _
    have hmin_r : minCumExp e ((b, j) :: rest) ≤ minCumExp (e + j) rest := Int.min_le_right _ _
    have hmin_ej : minCumExp (e + j) rest ≤ e + j := minCumExp_le_self (e + j) rest
    have he_nn : 0 ≤ e + (D : Int) := by omega
    have hej_nn : 0 ≤ e + j + (D : Int) := by omega
    intro q hq
    cases hq with
    | head =>
      show ((2 ^ (e + j + (D : Int)).toNat : Nat) : Int) -
           ((2 ^ (e + (D : Int)).toNat : Nat) : Int) ≠ 0
      by_cases hjpos : 0 < j
      · have hlt : (e + (D : Int)).toNat < (e + j + (D : Int)).toNat := by omega
        have hp := nat_pow2_strictMono hlt
        omega
      · have hlt : (e + j + (D : Int)).toNat < (e + (D : Int)).toNat := by omega
        have hp := nat_pow2_strictMono hlt
        omega
    | tail _ hq' =>
      exact ih (e + j) (by omega) (fun x hx => hne x (List.Mem.tail _ hx)) q hq'

theorem DyadicPABij.directScaledPL_wf {f : DyadicPABij} (hwf : f.WF) :
    f.directScaledPL.WF := by
  unfold DyadicPABij.directScaledPL PLInt.WF
  dsimp only
  have hge : 0 ≤ minCumExp f.e0 f.breaks + (f.minExpShift : Int) := by
    unfold DyadicPABij.minExpShift
    dsimp only
    split <;> omega
  exact ⟨by rw [scaledJumpsAux_map_fst]; exact hwf.1,
         scaledJumpsAux_ne_zero f.minExpShift f.e0 f.breaks hge hwf.2⟩

private theorem evalBijAux_scaled_eq_evalJumps (D : Nat) (e : Int) (c : Q) (bs : List (Q × Int))
    (hasc : QListStrictAsc (bs.map Prod.fst))
    (hge : 0 ≤ minCumExp e bs + (D : Int)) (u : Q) :
    Q.pow2 (D : Int) * evalBijAux e c bs u =
    Q.ofInt ((2 ^ (e + (D : Int)).toNat : Nat) : Int) * u + Q.pow2 (D : Int) * c +
    evalJumps (scaledJumpsAux D e bs) u := by
  induction bs generalizing e c with
  | nil =>
    have he_nn : 0 ≤ e + (D : Int) := by simpa [minCumExp] using hge
    simp only [evalBijAux, scaledJumpsAux, evalJumps, Q.add_zero, Q.left_distrib, ← Q.mul_assoc]
    rw [← Q.pow2_add, Int.add_comm (D : Int) e, Q.pow2_of_nonneg he_nn]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest_asc : QListStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    have hmin_e : minCumExp e ((b, j) :: rest) ≤ e := Int.min_le_left _ _
    have hmin_r : minCumExp e ((b, j) :: rest) ≤ minCumExp (e + j) rest := Int.min_le_right _ _
    have hmin_ej : minCumExp (e + j) rest ≤ e + j := minCumExp_le_self (e + j) rest
    have he_nn : 0 ≤ e + (D : Int) := by omega
    have hej_nn : 0 ≤ e + j + (D : Int) := by omega
    have hpow_e : Q.pow2 (D : Int) * Q.pow2 e = Q.ofInt ((2 ^ (e + (D : Int)).toNat : Nat) : Int) := by
      rw [← Q.pow2_add, Int.add_comm (D : Int) e, Q.pow2_of_nonneg he_nn]
    have hpow_ej : Q.pow2 (D : Int) * Q.pow2 (e + j) =
        Q.ofInt ((2 ^ (e + j + (D : Int)).toNat : Nat) : Int) := by
      rw [← Q.pow2_add, Int.add_comm (D : Int) (e + j), Q.pow2_of_nonneg hej_nn]
    simp only [evalBijAux, scaledJumpsAux, evalJumps, evalHinge]
    by_cases hub : u ≤ b
    · rw [if_pos hub]
      have hsub : u - b ≤ 0 := by
        have := Q.add_le_add_right hub (-b); rwa [Q.add_neg_cancel] at this
      have hmax0 : Q.qmax 0 (u - b) = 0 := Q.qmax_eq_left hsub
      have hrest0 : evalJumps (scaledJumpsAux D (e + j) rest) u = 0 := by
        apply evalJumps_zero_of_all_ge
        intro q hq
        have hmem : q.1 ∈ rest.map Prod.fst := by
          rw [← scaledJumpsAux_map_fst D (e + j) rest]
          exact List.mem_map.mpr ⟨q, hq, rfl⟩
        exact Q.le_trans hub (Q.le_of_lt (qListStrictAsc_all_lt hasc q.1 hmem))
      rw [hmax0, Q.mul_zero, hrest0, Q.add_zero, Q.add_zero, Q.left_distrib, ← Q.mul_assoc, hpow_e]
    · rw [if_neg hub]
      have hbu : b < u := Q.not_le.mp hub
      have hmax1 : Q.qmax 0 (u - b) = u - b := Q.qmax_eq_right (Q.sub_nonneg.mpr (Q.le_of_lt hbu))
      rw [hmax1]
      rw [ih (e + j) (Q.pow2 e * b + c - Q.pow2 (e + j) * b) hrest_asc (by omega)]
      have hcoeff : Q.pow2 (D : Int) * (Q.pow2 e * b + c - Q.pow2 (e + j) * b) =
          Q.ofInt ((2 ^ (e + (D : Int)).toNat : Nat) : Int) * b + Q.pow2 (D : Int) * c -
          Q.ofInt ((2 ^ (e + j + (D : Int)).toNat : Nat) : Int) * b := by
        rw [Q.mul_sub, Q.left_distrib, ← Q.mul_assoc, ← Q.mul_assoc, hpow_e, hpow_ej]
      rw [hcoeff, Q.ofInt_sub, Q.sub_mul, Q.mul_sub, Q.mul_sub]
      -- Linear identity in Q: (s2·u + (s1·b + dc - s2·b)) + rest = (s1·u + dc) + ((s2·u - s2·b) - (s1·u - s1·b)) + rest
      rw [← Q.add_assoc (Q.ofInt ((2 ^ (e + (D : Int)).toNat : Nat) : Int) * u + Q.pow2 (D : Int) * c)]
      congr 1
      set_option linter.unusedVariables false in
      have halg : ∀ (s1 s2 dc : Q),
          s2 * u + (s1 * b + dc - s2 * b) =
          s1 * u + dc + ((s2 * u - s2 * b) - (s1 * u - s1 * b)) := by
        intro s1 s2 dc
        simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        calc
          s2 * u + (s1 * b + dc + -(s2 * b))
            = (s2 * u + -(s2 * b)) + (s1 * b + dc) := by
                rw [Q.add_comm (s1 * b + dc), ← Q.add_assoc]
          _ = ((s1 * u + -(s1 * u)) + (s2 * u + -(s2 * b))) + (s1 * b + dc) := by
                rw [Q.add_neg_cancel, Q.zero_add]
          _ = s1 * u + ((-(s1 * u) + (s2 * u + -(s2 * b))) + (s1 * b + dc)) := by
                rw [Q.add_assoc (s1 * u), Q.add_assoc (s1 * u)]
          _ = s1 * u + ((s2 * u + -(s2 * b) + -(s1 * u)) + (s1 * b + dc)) := by
                rw [Q.add_comm (-(s1 * u))]
          _ = s1 * u + ((s2 * u + -(s2 * b)) + (-(s1 * u) + (s1 * b + dc))) := by
                rw [Q.add_assoc (s2 * u + -(s2 * b))]
          _ = s1 * u + ((s2 * u + -(s2 * b)) + ((-(s1 * u) + s1 * b) + dc)) := by
                rw [← Q.add_assoc (-(s1 * u))]
          _ = s1 * u + ((s2 * u + -(s2 * b)) + (dc + (-(s1 * u) + s1 * b))) := by
                rw [Q.add_comm (-(s1 * u) + s1 * b) dc]
          _ = s1 * u + (dc + ((s2 * u + -(s2 * b)) + (-(s1 * u) + s1 * b))) := by
                rw [← Q.add_assoc (s2 * u + -(s2 * b)) dc, Q.add_comm (s2 * u + -(s2 * b)) dc,
                    Q.add_assoc dc]
          _ = (s1 * u + dc) + ((s2 * u + -(s2 * b)) + (-(s1 * u) + s1 * b)) :=
                (Q.add_assoc _ _ _).symm
      exact halg _ _ _

/-- **Universal Direct Tropical Rational Realization Theorem**:
    EVERY element `f : DyadicPABij` of Thompson's group `F` / Pure-`F+` is directly realized
    as a scaled 1D Tropical Rational Function `2^{-D} · (τ_+^dir - τ_-^dir)` with exact integer
    slopes and identical corner count `|V(τ_+^dir)| + |V(τ_-^dir)| = |V(f)|`.
    When all slopes of `f` are `≥ 1` (`0 ≤ minCumExp`), `D = 0` so `f = τ_+^dir - τ_-^dir` directly! -/
theorem dyadicPABij_direct_tropical_rational {f : DyadicPABij} (hwf : f.WF) :
    (∀ u : Q, Q.pow2 (f.minExpShift : Int) * evalBij f u = evalRat f.directTropRat u) ∧
    (∀ u : Q, evalBij f u = Q.pow2 (-(f.minExpShift : Int)) * evalRat f.directTropRat u) ∧
    (corners f.directTropRat.num).length + (corners f.directTropRat.den).length =
      f.tropCornerCount := by
  have hpl_wf := f.directScaledPL_wf hwf
  have hdec := exact_pl_tropical_decomposition f.directScaledPL hpl_wf
  have hd_log := f.logTropRat_duality hwf
  have hge : 0 ≤ minCumExp f.e0 f.breaks + (f.minExpShift : Int) := by
    unfold DyadicPABij.minExpShift; dsimp only; split <;> omega
  have hscaled : ∀ u : Q, Q.pow2 (f.minExpShift : Int) * evalBij f u =
      evalRat f.directTropRat u := by
    intro u
    change Q.pow2 (f.minExpShift : Int) * evalBijAux f.e0 f.c0 f.breaks u =
           evalPoly (decompPos f.directScaledPL) u - evalPoly (decompNeg f.directScaledPL) u
    rw [hdec.1 u]
    exact evalBijAux_scaled_eq_evalJumps f.minExpShift f.e0 f.c0 f.breaks hwf.1 hge u
  have hunscaled : ∀ u : Q, evalBij f u =
      Q.pow2 (-(f.minExpShift : Int)) * evalRat f.directTropRat u := by
    intro u
    rw [← hscaled u, ← Q.mul_assoc, Q.pow2_neg_mul, Q.one_mul]
  have hcnt : (corners f.directTropRat.num).length + (corners f.directTropRat.den).length =
      f.tropCornerCount := by
    rw [hd_log.2.2]
    change (corners (decompPos f.directScaledPL)).length +
           (corners (decompNeg f.directScaledPL)).length = f.breaks.length
    rw [hdec.2.2.2.2]
    unfold PLInt.breakpointCount DyadicPABij.directScaledPL
    dsimp only
    have hlen : (scaledJumpsAux f.minExpShift f.e0 f.breaks).length = f.breaks.length := by
      have hm := scaledJumpsAux_map_fst f.minExpShift f.e0 f.breaks
      have := congrArg List.length hm
      simpa only [List.length_map] using this
    exact hlen
  exact ⟨hscaled, hunscaled, hcnt⟩

/-! ### Grand Crown Unification Theorem (Track 35O Master Summary) -/

/-- **Track 35O Master Synthesis Theorem (`tropical_piecewise_affine_duality_master`)**:
    Packages the entire Tropical Geometry & Newton-Polygon Duality Foundation of `Candidate 101`:
    1. Exact tropical semiring laws on `(Q ∪ {-∞}, max, +)`,
    2. Exact Newton-Polygon / Corner-Locus bijection & telescoping degree sum,
    3. Exact Corner-Locus = Breakpoint 1-Cocycle duality (`35B`),
    4. Exact Canonical Decomposition (`deg(τ_+) + deg(τ_-) = V(f)` and `|V(τ_+)| + |V(τ_-)| = B(f)`),
    5. Exact Tropical Minkowski-Sum theorem (`corners(τ₁ ⊙ τ₂) = corners(τ₁) ∪ corners(τ₂)`),
    6. Exact Newton-Polygon Supporting-Hyperplane Tropical Bounding Box,
    7. Exact Tropical Rational Bijection composition bounds (`|V(f ∘ g)| ≤ |V(f)| + |V(g)|` and
       `V_trop(f ∘ g) ≤ V_trop(f) + V_trop(g)`) & Thompson's group `F` relation. -/
theorem tropical_piecewise_affine_duality_master
    (a b c : Trop) (p q : TropPoly) (r : TropRat) (u : Q)
    (pl : PLInt) (hpl : pl.WF)
    (f g : DyadicPABij) (hf : f.WF) (hg : g.WF)
    (j i : Int) (hji : j < i) :
    -- (1) Exact tropical semiring laws
    (Trop.tMul a (Trop.tAdd b c) = Trop.tAdd (Trop.tMul a b) (Trop.tMul a c)) ∧
    -- (2) Newton-Polygon / Corner-Locus bijection & telescoping degree
    ((u ∈ corners p ↔ 0 < tropMult p u) ∧ ((corners p).map (tropMult p)).sum = tropDeg p) ∧
    -- (3) Corner-Locus = Breakpoint 1-Cocycle
    (ratSlopeJump r u = signedTropMult r u) ∧
    -- (4) Exact Canonical Decomposition
    ((∀ x, evalPoly (decompPos pl) x - evalPoly (decompNeg pl) x = evalPL pl x) ∧
     tropDeg (decompPos pl) + tropDeg (decompNeg pl) = pl.totalVariation ∧
     (corners (decompPos pl)).length + (corners (decompNeg pl)).length = pl.breakpointCount) ∧
    -- (5) Tropical Minkowski-Sum theorem
    (tropDeg (p.tMul q) = tropDeg p + tropDeg q ∧
     (u ∈ corners (p.tMul q) ↔ u ∈ corners p ∨ u ∈ corners q) ∧
     (corners (p.tMul q)).length ≤ (corners p).length + (corners q).length) ∧
    -- (6) Newton-Polygon Bounding Box
    (0 ≤ u → Q.ofInt (minSlope p) * u + cMin p ≤ evalPoly p u ∧
             evalPoly p u ≤ Q.ofInt (maxSlope p) * u + cMax p) ∧
    -- (7) Composition Corner & Variation Bounds + Thompson F relation
    ((compBij f g).tropCornerCount ≤ f.tropCornerCount + g.tropCornerCount ∧
     (compBij f g).tropVariation ≤ f.tropVariation + g.tropVariation ∧
     evalBij (compBij (genB (i + 1)) (genB j)) u = evalBij (compBij (genB j) (genB i)) u) := by
  have hdec := exact_pl_tropical_decomposition pl hpl
  have hmink := tropical_product_minkowski_sum p q
  have hbb := tropical_bounding_box_from_newton_endpoints p
  have hcomp := tropical_composition_corner_bound hf hg
  exact ⟨Trop.tMul_tAdd_distrib_left a b c,
         ⟨newton_polygon_corner_duality p u, sum_multiplicity_eq_tropDeg p⟩,
         (tropical_corner_locus_eq_breakpoint_cocycle r u).2.2,
         ⟨hdec.1, hdec.2.2.2.1, hdec.2.2.2.2⟩,
         ⟨hmink.2.2.2.1, hmink.2.2.2.2.2.2.2.1 u, hmink.2.2.2.2.2.2.2.2⟩,
         fun hu => ⟨(hbb.2.1 u hu).1, (hbb.2.1 u hu).2.2⟩,
         ⟨hcomp.2.2.2.2.1, hcomp.2.2.2.2.2, thompson_F_relation_genB hji u⟩⟩

end S8S10.TropicalPiecewiseAffineDuality
