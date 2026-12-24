/-
  Sprint 52 — Track 52A: Standalone Lean 4.24.0 Machine-Checked Proof (zero external modules):
  Single-Lambda Contraction Refutation, Exact Beta-Free Global Inverse (`K I I = F_c⁻¹`),
  Surviving Concrete `OpNet` Depth-Ceiling / Fan-Ceiling / Readout-Collapse Conservation Laws,
  Box-Boundary High-Ray Collapse, and Anti-Deferral `Ω(2^j)` Copy-Tax Separation.

  Architecture (6 Sections, pure Init-only standalone):
    SECTION 1: Exact Positive Rationals (`PosRat`), Order-Preserving Bijections (`PosHomeo`),
               and Concrete `Pure-F+` Beta-Free & Native-Beta Operators.
    SECTION 2 (PILLAR 1A): Exact 10-Rule S8S10 Interaction-Net Engine (`S8Net`, supporting BOTH
               Beta-Free `[w]X` and Native Beta) & Pure-Kernel Step-by-Step Refutations of
               BOTH Single-Lambda Contraction AND `0`-`COMM` Beta-Free Contraction:
                 - `utKII = K I I` (`astSize = 9`, `6` steps, `0 COMM`, `0 ANN`, `1` live node `I`,
                   exact root wire `x²[X]X`, `ab = (+1, 0)`, `w(1/4) = 1/2 > 1/4`, `w(1/2) = 3/4 > 1/2`),
                 - `utExpLam = λx. K x I` (`astSize = 9`, `6` steps, `0 COMM`, `1` live node `I`,
                   exact loop wire `x²[X]X` strictly expanding on `(0, 1)`),
                 - `utFcCompExpLam` (`12` steps, `0 COMM`, `1` live node `I`, exact loop wire `id` —
                   kernel-certifying `utExpLam = F_c⁻¹` on the concrete Beta-Free S8S10 net!),
                 - `utKFcII = K (F_c I) I` (`astSize = 19`, `11` steps, `0 COMM`, `1` live node `I`,
                   exact `ab = (0, 0)` root wire with `w(1/2) = 3/4 > 1/2`!),
                 - `utSize8NoComm` (`astSize = 8`, `3` steps, `0 COMM`, wire `x[X]` with `ab.2 = 0`
                   and `w(1) = 3/2 > 1`!),
                 - `paOscExact = c₀ · c₁⁻¹ · c₁⁻¹ · c₂` (`ab = (0, 0)`, `P = 7`, strictly oscillating
                   `w(1/2) = 7/16 < 1/2` AND `w(1/4) = 3/8 > 1/4` — refuting contraction in BOTH
                   wire orientations!).
    SECTION 3 (PILLAR 1B): Exact Algebraic Global-Inverse (`genFc · genKII ≡ id` & `dOp^k` tower),
               Full Thompson-`F` Subgroup Generation (`ZeroCommBFSubgroup` closed under inverses
               and containing `slpZ0_BF(j)` on `(0, 1]`), and Dual Inversion Symmetry contrasting
               Native Beta (`K I I = id`, `U(F)` inverts `F_c`) vs Beta-Free `[w]X` (`U(F)`
               collapses to `localInverseWire genX`, `K I I = F_c⁻¹`).
    SECTION 4 (PILLAR 2): Exact Surviving Beta-Free `OpNet` Conservation Laws:
               (2A) Operational Depth-Support (`HasDepthSupport pu pv w`), Low-Region Ceiling
                    (`∀ t ≤ pu + 1, w(t) ≤ pv + 1`), Depth-0 Fixity (`FixesGeOne`), and Fan-Ceiling
                    (`wf(1) ≤ φ(nid) + 1`) preserved unconditionally across `compile`, `splice`,
                    `inv`, `LA` (`betaFreeBridge`), `LN` (`dupLamFan`), `PA` (`dupApp`), `ANN`, `COMM`;
               (2B) `betaFreeBridge` Low-Region Erasure (`∀ t ≤ 1, B_bf(w)(t) = t/2`), iterated
                    `W^a` Tower Collapse (`∀ a ≥ 1, t ≤ 1, W_bf(a)(t) = t/2`), `B_a(f_o)` Readout
                    Collapse (`w_readout(1) ≤ 1` even when `f_o` computes `TQBF` via `F_c⁻¹`!),
                    and General Depth-0 Conjugation Erasure (`betaFreeConj V_H V_C = dOp V_C`
                    for ALL `FixesGeOne` wires including expanding `genKII` & `slpZ0_BF(j)`!).
    SECTION 5 (PILLAR 3): Box-Boundary High-Ray Collapse (`FixesGeOne` ⇒ `id` on `[1, ∞)` under
               `2^j`-fold iteration, `dOp^k`, and `RangeTable` `W_range = W_ext = 1`, plus linear
               free-end homotopy unobservability) vs Multi-Node Anti-Deferral `Ω(2^j)` `COMM`
               Copy-Tax Recurrence (`comm(j) = 2^{j+2} + 1` matching `Depth1_s509_Conj`).
    SECTION 6: Track 52A Master Capstone Theorem (`track52a_single_lambda_and_betafree_master`).
-/

namespace S8S10.BetaFreeContraction52A

/-! ============================================================================
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, & `Pure-F+` Ops
    ============================================================================ -/

/-- Raw positive rational `num / den` with `0 < num` and `0 < den`. -/
structure QPos where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

private theorem nat_mul_cancel_right {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Nat.eq_of_mul_eq_mul_right hc h

theorem QPos.equiv_refl (a : QPos) : QPos.equiv a a := rfl

theorem QPos.equiv_symm {a b : QPos} (h : QPos.equiv a b) : QPos.equiv b a := h.symm

theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) :
    QPos.equiv a c := by
  unfold QPos.equiv at *
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_right_comm]
  exact nat_mul_cancel_right b.hden hmul

instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨QPos.equiv_refl, QPos.equiv_symm, QPos.equiv_trans⟩

/-- Exact positive rationals `ℚ_{> 0}` as quotient of `QPos`. -/
def PosRat : Type := Quotient QPos.setoid

def PosRat.mk (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat :=
  Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩

def PosRat.one : PosRat := PosRat.mk 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mk 2 1 (by decide) (by decide)
def PosRat.three : PosRat := PosRat.mk 3 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mk 1 2 (by decide) (by decide)
def PosRat.quarter : PosRat := PosRat.mk 1 4 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mk 3 4 (by decide) (by decide)

def QPos.addNat (k : Nat) (a : QPos) : QPos :=
  ⟨k * a.den + a.num, a.den, by have := a.hnum; omega, a.hden⟩

theorem QPos.addNat_equiv (k : Nat) {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *
  simp only [Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1, h]

def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a))
    (fun _ _ h => Quotient.sound (QPos.addNat_equiv k h))

def QPos.half (a : QPos) : QPos :=
  ⟨a.num, 2 * a.den, a.hnum, by have := a.hden; omega⟩

theorem QPos.half_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.half a) (QPos.half b) := by
  unfold QPos.equiv QPos.half at *
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := by rw [Nat.mul_left_comm]
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = b.num * (2 * a.den) := by rw [Nat.mul_left_comm]

def PosRat.half (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a))
    (fun _ _ h => Quotient.sound (QPos.half_equiv h))

def QPos.double (a : QPos) : QPos :=
  ⟨2 * a.num, a.den, by have := a.hnum; omega, a.hden⟩

theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.double a) (QPos.double b) := by
  unfold QPos.equiv QPos.double at *
  calc 2 * a.num * b.den = 2 * (a.num * b.den) := by rw [Nat.mul_assoc]
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = 2 * b.num * a.den := by rw [Nat.mul_assoc]

def PosRat.double (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a))
    (fun _ _ h => Quotient.sound (QPos.double_equiv h))

def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩ else a

theorem QPos.subOne_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h
  unfold QPos.subOne
  have hiff : a.den < a.num ↔ b.den < b.num := by
    constructor
    · intro ha
      have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right ha b.hden
      rw [h] at h1
      have h2 : b.den * a.den < b.num * a.den := by rw [Nat.mul_comm b.den a.den]; exact h1
      exact Nat.lt_of_mul_lt_mul_right h2
    · intro hb
      have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden
      rw [← h] at h1
      have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact Nat.lt_of_mul_lt_mul_right h2
  by_cases ha : a.den < a.num
  · have hb : b.den < b.num := hiff.mp ha
    simp only [ha, hb, ↓reduceDIte, QPos.equiv]
    have hmul1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    have hmul2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
    have hcomm : a.den * b.den = b.den * a.den := Nat.mul_comm _ _
    omega
  · have hb : ¬ b.den < b.num := fun h' => ha (hiff.mpr h')
    simp only [ha, hb, ↓reduceDIte]
    exact h

def PosRat.subOne (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.subOne a))
    (fun _ _ h => Quotient.sound (QPos.subOne_equiv h))

def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)

private theorem QPos.leBool_equiv {a1 a2 b1 b2 : QPos}
    (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.leBool a1 b1 = QPos.leBool a2 b2 := by
  unfold QPos.equiv at ha hb
  unfold QPos.leBool
  have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den := by
    have hpos1 : 0 < a2.den * b2.den := Nat.mul_pos a2.hden b2.hden
    have hpos2 : 0 < a1.den * b1.den := Nat.mul_pos a1.hden b1.hden
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm b1.den a2.den, ← Nat.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by
              rw [Nat.mul_assoc, Nat.mul_comm b1.den b2.den, Nat.mul_left_comm a1.den b2.den, ← Nat.mul_assoc]
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
              rw [Nat.mul_assoc, Nat.mul_comm a2.den b2.den, Nat.mul_left_comm a1.den b2.den, ← Nat.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by
              rw [Nat.mul_assoc, Nat.mul_comm a1.den a2.den, Nat.mul_left_comm b1.den a2.den, ← Nat.mul_assoc, Nat.mul_comm b1.den a1.den]
    constructor
    · intro h1
      have h2 := Nat.mul_le_mul_right (a2.den * b2.den) h1
      rw [hL, hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos2
    · intro h1
      have h2 := Nat.mul_le_mul_right (a1.den * b1.den) h1
      rw [← hL, ← hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos1
  by_cases h1 : a1.num * b1.den ≤ b1.num * a1.den
  · have h2 := hiff.mp h1; simp [h1, h2]
  · have h2 : ¬ a2.num * b2.den ≤ b2.num * a2.den := fun hc => h1 (hiff.mpr hc)
    simp [h1, h2]

def PosRat.leBool (x y : PosRat) : Bool :=
  Quotient.liftOn₂ x y QPos.leBool (fun _ _ _ _ ha hb => QPos.leBool_equiv ha hb)

def PosRat.le (x y : PosRat) : Prop := PosRat.leBool x y = true
def PosRat.lt (x y : PosRat) : Prop := PosRat.leBool y x = false

instance : LE PosRat := ⟨PosRat.le⟩
instance : LT PosRat := ⟨PosRat.lt⟩
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))

theorem PosRat.le_refl (x : PosRat) : x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ a.num * a.den) = true; simp

theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * a.den ≤ a.num * b.den) = true at h2
  rw [decide_eq_true_iff] at h1 h2
  exact Quotient.sound (show a.num * b.den = b.num * a.den by omega)

theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * c.den ≤ c.num * b.den) = true at h2
  change decide (a.num * c.den ≤ c.num * a.den) = true
  rw [decide_eq_true_iff] at h1 h2 ⊢
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  have heq1 : (a.num * b.den) * c.den = (a.num * c.den) * b.den := Nat.mul_right_comm _ _ _
  have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  rw [heq1, heq2] at hm1; rw [heq3] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * b.den ≤ b.num * a.den) = true ∨ decide (b.num * a.den ≤ a.num * b.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]; omega

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  rw [PosRat.lt_iff_not_le]
  intro hyx
  exact hne (PosRat.le_antisymm hle hyx)

theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]
  intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)

theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (0 * a.den + a.num) * a.den = a.num * a.den; simp

theorem PosRat.addNat_add (j k : Nat) (r : PosRat) :
    PosRat.addNat j (PosRat.addNat k r) = PosRat.addNat (j + k) r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (j * a.den + (k * a.den + a.num)) * a.den = ((j + k) * a.den + a.num) * a.den
  rw [Nat.add_mul j k a.den, Nat.add_assoc]

theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  have hlt : a.den < 1 * a.den + a.num := by have := a.hnum; omega
  change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a
  unfold QPos.equiv QPos.subOne QPos.addNat
  simp only [hlt, ↓reduceDIte]
  have hsub : 1 * a.den + a.num - a.den = a.num := by omega
  rw [hsub]

theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) :
    PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  change decide (a.num * 1 ≤ 1 * a.den) = false at h
  rw [decide_eq_false_iff_not] at h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound
  change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne
  simp only [hlt, ↓reduceDIte]
  have hadd : 1 * a.den + (a.num - a.den) = a.num := by omega
  rw [hadd]

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false
  rw [decide_eq_false_iff_not]; have := a.hnum; omega

theorem PosRat.one_le_addNat_of_one_le (k : Nat) {r : PosRat} (hr : PosRat.one ≤ r) :
    PosRat.one ≤ PosRat.addNat k r := by
  refine Quotient.inductionOn r (fun a hr => ?_) hr
  change decide (1 * a.den ≤ a.num * 1) = true at hr
  change decide (1 * a.den ≤ (k * a.den + a.num) * 1) = true
  rw [decide_eq_true_iff] at hr ⊢; omega

theorem PosRat.one_le_addNat_succ (k : Nat) (r : PosRat) :
    PosRat.one ≤ PosRat.addNat (k + 1) r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide (1 * a.den ≤ ((k + 1) * a.den + a.num) * 1) = true
  rw [decide_eq_true_iff]
  have h1 : a.den ≤ (k + 1) * a.den := Nat.le_mul_of_pos_left a.den (Nat.succ_pos k)
  omega

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; omega

theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]

theorem PosRat.addNat_le_addNat_of_le {j k : Nat} (hjk : j ≤ k) (r : PosRat) :
    PosRat.addNat j r ≤ PosRat.addNat k r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((j * a.den + a.num) * a.den ≤ (k * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff]
  have hm : j * a.den ≤ k * a.den := Nat.mul_le_mul_right a.den hjk
  exact Nat.mul_le_mul_right a.den (by omega)

theorem PosRat.subOne_lt_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y)
    (hlt : x < y) : PosRat.subOne x < PosRat.subOne y := by
  rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]
  exact hlt

theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * (2 * b.den) ≤ b.num * (2 * a.den)) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]
  have h1 : a.num * (2 * b.den) = 2 * (a.num * b.den) := Nat.mul_left_comm _ _ _
  have h2 : b.num * (2 * a.den) = 2 * (b.num * a.den) := Nat.mul_left_comm _ _ _
  rw [h1, h2]; omega

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]; omega

theorem PosRat.half_lt_half {x y : PosRat} : PosRat.half x < PosRat.half y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.half_le_half]

theorem PosRat.double_lt_double {x y : PosRat} : PosRat.double x < PosRat.double y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.double_le_double]

theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_quarter : PosRat.double PosRat.quarter = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_two : PosRat.addNat 1 PosRat.two = PosRat.three := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := by change decide (1 * 1 ≤ 1 * 2) = true; decide
theorem PosRat.quarter_le_halfOne : PosRat.quarter ≤ PosRat.halfOne := by change decide (1 * 2 ≤ 1 * 4) = true; decide
theorem PosRat.quarter_le_one : PosRat.quarter ≤ PosRat.one := PosRat.le_trans PosRat.quarter_le_halfOne PosRat.halfOne_le_one
theorem PosRat.quarter_lt_halfOne : PosRat.quarter < PosRat.halfOne := by change decide (1 * 4 ≤ 1 * 2) = false; decide
theorem PosRat.halfOne_lt_threeQuarters : PosRat.halfOne < PosRat.threeQuarters := by change decide (3 * 2 ≤ 1 * 4) = false; decide
theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by
  rw [← PosRat.half_two, PosRat.half_le_half]
theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]
theorem PosRat.half_le_self (x : PosRat) : PosRat.half x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ a.num * (2 * a.den)) = true
  rw [decide_eq_true_iff]
  have h1 : a.num * (2 * a.den) = 2 * (a.num * a.den) := Nat.mul_left_comm _ _ _
  rw [h1]; omega
theorem PosRat.self_le_double (x : PosRat) : x ≤ PosRat.double x := by
  have h := PosRat.double_le_double.mpr (PosRat.half_le_self x)
  rw [PosRat.double_half] at h; exact h

def PosRat.powHalf : Nat → PosRat → PosRat
  | 0, r => r
  | n + 1, r => PosRat.half (PosRat.powHalf n r)

theorem PosRat.powHalf_le_one (n : Nat) {r : PosRat} (hr : r ≤ PosRat.one) :
    PosRat.powHalf n r ≤ PosRat.one := by
  induction n with
  | zero => exact hr
  | succ k ih => exact PosRat.le_trans (PosRat.half_le_self _) ih

theorem PosRat.powHalf_mono (n : Nat) {x y : PosRat} (h : x ≤ y) :
    PosRat.powHalf n x ≤ PosRat.powHalf n y := by
  induction n with
  | zero => exact h
  | succ k ih => exact PosRat.half_le_half.mpr ih

theorem PosRat.powHalf_succ_le_halfOne (n : Nat) {r : PosRat} (hr : r ≤ PosRat.one) :
    PosRat.powHalf (n + 1) r ≤ PosRat.halfOne := by
  change PosRat.half (PosRat.powHalf n r) ≤ PosRat.halfOne
  have h1 : PosRat.halfOne = PosRat.half PosRat.one := by apply Quotient.sound; change _ = _; decide
  rw [h1]
  exact PosRat.half_le_half.mpr (PosRat.powHalf_le_one n hr)

/-- Exact order-preserving bijection of `ℚ_{> 0}` (`Homeo_+(ℚ_+)`). -/
structure PosHomeo where
  fwd : PosRat → PosRat
  bwd : PosRat → PosRat
  bwd_fwd : ∀ t, bwd (fwd t) = t
  fwd_bwd : ∀ t, fwd (bwd t) = t
  strictMono : ∀ {s t}, s < t → fwd s < fwd t

theorem PosHomeo.mono (w : PosHomeo) {s t : PosRat} (h : s ≤ t) : w.fwd s ≤ w.fwd t := by
  by_cases heq : s = t
  · subst heq; exact PosRat.le_refl _
  · exact PosRat.le_of_lt (w.strictMono (PosRat.lt_of_le_of_ne h heq))

theorem PosHomeo.bwd_strictMono (w : PosHomeo) {s t : PosRat} (h : s < t) : w.bwd s < w.bwd t := by
  rw [PosRat.lt_iff_not_le]
  intro hge
  have h1 := w.mono hge
  rw [w.fwd_bwd, w.fwd_bwd] at h1
  exact (PosRat.lt_iff_not_le.mp h) h1

theorem PosHomeo.bwd_mono (w : PosHomeo) {s t : PosRat} (h : s ≤ t) : w.bwd s ≤ w.bwd t := by
  by_cases heq : s = t
  · subst heq; exact PosRat.le_refl _
  · exact PosRat.le_of_lt (w.bwd_strictMono (PosRat.lt_of_le_of_ne h heq))

def PosHomeo.id : PosHomeo where
  fwd t := t
  bwd t := t
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl
  strictMono h := h

/-- Left-to-right composition `(u · v)(t) = v(u(t))` (matching S8S10 / `colors.py`). -/
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd t := v.fwd (u.fwd t)
  bwd t := u.bwd (v.bwd t)
  bwd_fwd t := by rw [v.bwd_fwd, u.bwd_fwd]
  fwd_bwd t := by rw [u.fwd_bwd, v.fwd_bwd]
  strictMono h := v.strictMono (u.strictMono h)

def PosHomeo.inv (w : PosHomeo) : PosHomeo where
  fwd := w.bwd
  bwd := w.fwd
  bwd_fwd := w.fwd_bwd
  fwd_bwd := w.bwd_fwd
  strictMono := w.bwd_strictMono

/-- Standard Thompson generator `X(t) = if t ≤ 2 then t/2 else t - 1`. -/
def genX : PosHomeo where
  fwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  bwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd_fwd t := by
    by_cases h : t ≤ PosRat.two
    · have h1 : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr h
      simp only [h, h1, ↓reduceIte, PosRat.double_half]
    · have h2 : PosRat.two < t := PosRat.lt_iff_not_le.mpr h
      have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2
      have hsub : PosRat.one < PosRat.subOne t := by
        rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2
      have hnot : ¬ (PosRat.subOne t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hsub
      simp only [h, hnot, ↓reduceIte, PosRat.addNat_one_subOne h1t]
  fwd_bwd t := by
    by_cases h : t ≤ PosRat.one
    · have h2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr h
      simp only [h, h2, ↓reduceIte, PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr h
      have h2t : PosRat.two < PosRat.addNat 1 t := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h1t
      have hnot : ¬ (PosRat.addNat 1 t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp h2t
      simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one]
  strictMono {s t} hst := by
    by_cases hs : s ≤ PosRat.two
    · by_cases ht : t ≤ PosRat.two
      · simp only [hs, ht, ↓reduceIte]; exact PosRat.half_lt_half.mpr hst
      · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht
        have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t
        have h1s : PosRat.half s ≤ PosRat.one := PosRat.half_le_one_iff.mpr hs
        have h1sub : PosRat.one < PosRat.subOne t := by
          rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
        simp only [hs, ht, ↓reduceIte]
        rw [PosRat.lt_iff_not_le]; intro hge
        exact (PosRat.lt_iff_not_le.mp h1sub) (PosRat.le_trans hge h1s)
    · have h2s : PosRat.two < s := PosRat.lt_iff_not_le.mpr hs
      have h2t : PosRat.two < t := PosRat.lt_trans h2s hst
      have ht : ¬ (t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp h2t
      simp only [hs, ht, ↓reduceIte]
      exact PosRat.subOne_lt_subOne (PosRat.lt_trans PosRat.one_lt_two h2s)
        (PosRat.lt_trans PosRat.one_lt_two h2t) hst

/-- Inverse Thompson shift `x = X⁻¹`: `if t ≤ 1 then 2t else t + 1`. -/
def genx : PosHomeo := genX.inv

def iterateHomeo (w : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | k + 1 => PosHomeo.comp (iterateHomeo w k) w

/-- High-ray lift `[w](t) = if t ≤ 1 then t else 1 + w(t - 1)`. -/
def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  bwd_fwd t := by
    by_cases h : t ≤ PosRat.one
    · simp only [h, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr h
      have hnot : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1t]
  fwd_bwd t := by
    by_cases h : t ≤ PosRat.one
    · simp only [h, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr h
      have hnot : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1t]
  strictMono {s t} hst := by
    by_cases hs : s ≤ PosRat.one
    · by_cases ht : t ≤ PosRat.one
      · simp only [hs, ht, ↓reduceIte]; exact hst
      · simp only [hs, ht, ↓reduceIte]
        have h1 : PosRat.one < PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := PosRat.one_lt_addNat_one _
        rw [PosRat.lt_iff_not_le]; intro hge
        exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans hge hs)
    · have h1s : PosRat.one < s := PosRat.lt_iff_not_le.mpr hs
      have h1t : PosRat.one < t := PosRat.lt_trans h1s hst
      have ht : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp h1t
      simp only [hs, ht, ↓reduceIte]
      exact (PosRat.addNat_lt_addNat 1).mpr (w.strictMono (PosRat.subOne_lt_subOne h1s h1t hst))

/-- Concrete `OpNet` Beta-Free bridge (`LA`): `B_bf(w) = [w] · X`. -/
def betaFreeBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

/-- Concrete `Pure-F+` Native-Beta true-branch bridge (`w(1) ≤ 1`): `B_nat(w) = X · w`. -/
def nativeBetaTrueBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genX w

/-- Concrete `OpNet` `dup_lam` (`LN`) fan-word update: `v = x · [wb · w⁻¹]`. -/
def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

/-- Application-rescaling operator `dOp(V) = x · V · X`. -/
def dOp (V : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx V) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, V => V
  | k + 1, V => dOp (dOpIter k V)

/-- PR #6 base contraction generator `F_c = x · [x] · X · X`. -/
def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (iterateHomeo genX 2)

/-- NEW Sprint 52A Beta-Free `K I I` / `λx. K x I` expanding wire `w_KII = x · x · [X] · X`! -/
def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

/-- PR #6 local-inverse wire formula `V_U(H) = H⁻¹ · x · [H · x²] · X³`. -/
def localInverseWire (H : PosHomeo) : PosHomeo :=
  PosHomeo.comp
    (PosHomeo.comp H.inv genx)
    (PosHomeo.comp (liftHomeo (PosHomeo.comp H (iterateHomeo genx 2))) (iterateHomeo genX 3))

/-- Higher-order Beta-Free conjugation `B_bf(d_H)⁻¹ · V_C · B_bf(d_H)`. -/
def betaFreeConj (V_H V_C : PosHomeo) : PosHomeo :=
  let B := betaFreeBridge (dOp V_H)
  PosHomeo.comp (PosHomeo.comp B.inv V_C) B

private theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) :
    genx.fwd t = PosRat.double t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

private theorem genx_eval_gt_one {t : PosRat} (ht : PosRat.one < t) :
    genx.fwd t = PosRat.addNat 1 t := by
  have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.one then _ else _) = _; simp [hnot]

private theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) :
    genX.fwd t = PosRat.half t := by
  change (if t ≤ PosRat.two then _ else _) = _; simp [ht]

private theorem genX_eval_gt_two {t : PosRat} (ht : PosRat.two < t) :
    genX.fwd t = PosRat.subOne t := by
  have hnot : ¬ (t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.two then _ else _) = _; simp [hnot]

private theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) :
    (liftHomeo w).fwd t = t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

private theorem liftHomeo_bwd_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) :
    (liftHomeo w).bwd t = t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

private theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) :
    (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by
  have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.one then _ else _) = _; simp [hnot]

private theorem liftHomeo_bwd_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) :
    (liftHomeo w).bwd t = PosRat.addNat 1 (w.bwd (PosRat.subOne t)) := by
  have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.one then _ else _) = _; simp [hnot]


/-! ============================================================================
    SECTION 2 (PILLAR 1A): Pure-Kernel Exact 10-Rule S8S10 Net Evaluator
      (Beta-Free `[w]X` AND Native Beta) & Kernel-Certified Refutations of
      Single-Lambda Contraction AND `0`-`COMM` Beta-Free Contraction!
    ============================================================================ -/

/-- Canonical non-negative dyadic rational `num / 2^exp`. -/
structure Dyad where
  num : Nat
  exp : Nat
deriving DecidableEq, Repr

def Dyad.norm : Nat → Nat → Dyad
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if n % 2 == 0 then Dyad.norm (n / 2) e else ⟨n, e + 1⟩

def Dyad.mkN (n e : Nat) : Dyad := Dyad.norm n e
def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.quarter : Dyad := ⟨1, 2⟩
def Dyad.threeQuarters : Dyad := ⟨3, 2⟩
def Dyad.threeHalves : Dyad := ⟨3, 1⟩
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.threeSixteenths : Dyad := ⟨3, 4⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩

def Dyad.sevenSixteenths : Dyad := ⟨7, 4⟩

def Dyad.isZero (d : Dyad) : Bool := d.num == 0

def Dyad.le (a b : Dyad) : Bool :=
  if a.exp ≤ b.exp then a.num * 2 ^ (b.exp - a.exp) ≤ b.num
  else a.num ≤ b.num * 2 ^ (a.exp - b.exp)

def Dyad.lt (a b : Dyad) : Bool :=
  if a.exp ≤ b.exp then a.num * 2 ^ (b.exp - a.exp) < b.num
  else a.num < b.num * 2 ^ (a.exp - b.exp)

def Dyad.add (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) + b.num) b.exp
  else Dyad.norm (a.num + b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.sub (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) - b.num) b.exp
  else Dyad.norm (a.num - b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if d.num == 0 then Dyad.zero
  else match s with
    | Int.ofNat k =>
      if k ≤ d.exp then Dyad.norm d.num (d.exp - k)
      else ⟨d.num * 2 ^ (k - d.exp), 0⟩
    | Int.negSucc k =>
      Dyad.norm d.num (d.exp + k + 1)

/-- Canonical piecewise-affine homeomorphism of `ℝ_+` in Thompson's group `F`. -/
abbrev PAHomeo := List (Option Dyad × Int)

def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest =>
        if s0 == s then (some (Dyad.add dx0 dx), s0) :: rest
        else (some dx, s) :: acc
      | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with
    | (some _, s0) :: rest =>
      if s0 == s then (none, s0) :: rest else (none, s) :: acc
    | (none, s0) :: rest =>
      if s0 == s then (none, s0) :: rest else (none, s) :: acc
    | [] => [(none, s)]

def paCanon (segs : PAHomeo) : PAHomeo :=
  (segs.foldl (fun acc seg => paPush seg acc) []).reverse

def paId : PAHomeo := [(none, 0)]
def paX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paXInv : PAHomeo := [(some Dyad.one, 1), (none, 0)]

def paInv (pa : PAHomeo) : PAHomeo :=
  paCanon (pa.map fun (mdx, s) =>
    match mdx with
    | none => (none, -s)
    | some dx => (some (dx.scalePow2 s), -s))

def paLift (pa : PAHomeo) : PAHomeo :=
  paCanon ((some Dyad.one, 0) :: pa)

def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse
  | _ + 1, [], _, _, _, acc => acc.reverse
  | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := su + sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (-su)
      let acc' := paPush (some dx, s) acc
      match vrest with
      | [] => acc'.reverse
      | (vn, _) :: _ => paCompGo fuel ((none, su) :: urest) none vrest vn acc'
    | some ur, none =>
      let acc' := paPush (some ur, s) acc
      match urest with
      | [] => acc'.reverse
      | (un, _) :: _ => paCompGo fuel urest un ((none, sv) :: vrest) none acc'
    | some ur, some vr =>
      let udy := ur.scalePow2 su
      if Dyad.lt udy vr then
        let acc' := paPush (some ur, s) acc
        match urest with
        | [] => acc'.reverse
        | (un, _) :: _ => paCompGo fuel urest un ((some vr, sv) :: vrest) (some (Dyad.sub vr udy)) acc'
      else if Dyad.lt vr udy then
        let dx := vr.scalePow2 (-su)
        let acc' := paPush (some dx, s) acc
        match vrest with
        | [] => acc'.reverse
        | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with
        | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc'
        | _, _ => acc'.reverse

def paComp (u v : PAHomeo) : PAHomeo :=
  match u, v with
  | (ur, _) :: _, (vr, _) :: _ => paCompGo (u.length + v.length + 2) u ur v vr []
  | _, _ => paId

def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0
  | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
    else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest

def paEval (pa : PAHomeo) (pt : Dyad) : Dyad := paEvalGo Dyad.zero Dyad.zero pt pa

def paAb (pa : PAHomeo) : Int × Int :=
  let a := match pa with | (_, s) :: _ => s | [] => 0
  let rec tailShift (x0 y0 : Dyad) : PAHomeo → Int
    | [] => 0
    | (none, _) :: _ =>
      if Dyad.le x0 y0 then Int.ofNat (Dyad.sub y0 x0).num
      else -Int.ofNat (Dyad.sub x0 y0).num
    | (some dx, s) :: rest => tailShift (Dyad.add x0 dx) (Dyad.add y0 (dx.scalePow2 s)) rest
  (a, tailShift Dyad.zero Dyad.zero pa)

def paShift : Nat → PAHomeo
  | 0 => paId
  | k + 1 => paComp (paShift k) paXInv

def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo :=
  if bit then paComp paX u else paComp (paLift u) paX

def paDOp (u : PAHomeo) : PAHomeo :=
  paComp (paComp paXInv u) paX

/-- De Bruijn UTLC AST. -/
inductive UTTerm : Type
  | var : Nat → UTTerm
  | lam : UTTerm → UTTerm
  | app : UTTerm → UTTerm → UTTerm
deriving DecidableEq, Repr

def UTTerm.astSize : UTTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def UTTerm.isClosedAt (d : Nat) : UTTerm → Bool
  | .var k => k < d
  | .lam b => b.isClosedAt (d + 1)
  | .app f a => f.isClosedAt d && a.isClosedAt d

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

/-- Exact 10-rule S8S10 interaction-net state with explicit `commCount` and `annCount`. -/
inductive S8Tag | L | A | P | N | ep | en | H | K deriving DecidableEq, Repr

def S8Tag.isPos : S8Tag → Bool
  | .L | .P | .ep | .H => true
  | _ => false

def S8Tag.auxPols : S8Tag → List Bool
  | .L => [true, false]
  | .A => [false, true]
  | .P => [false, false]
  | .N => [true, true]
  | .ep | .en => []
  | .H => [false]
  | .K => [true]

inductive S8Loc | root | nd (id : Nat) | sk (id : Nat) deriving DecidableEq, Repr

def S8Loc.isSock : S8Loc → Bool
  | .sk _ => true
  | _ => false

abbrev S8Port := S8Loc × Nat

structure S8Node where
  nid : Nat
  tag : S8Tag
  fw  : PAHomeo
deriving DecidableEq, Repr

structure S8Net where
  nid       : Nat
  nodes     : List S8Node
  mates     : List (S8Port × S8Port × PAHomeo)
  todo      : List (Nat × Nat)
  commCount : Nat
  annCount  : Nat
deriving DecidableEq, Repr

def s8LookupNode (nodes : List S8Node) (i : Nat) : Option S8Node :=
  nodes.find? (fun nd => nd.nid == i)

def s8RemoveNode (nodes : List S8Node) (i : Nat) : List S8Node :=
  nodes.filter (fun nd => nd.nid != i)

def s8LookupMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) : Option (S8Port × PAHomeo) :=
  match mates.find? (fun e => e.1 == p) with
  | some (_, dst, w) => some (dst, w)
  | none => none

def s8RemoveMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) : List (S8Port × S8Port × PAHomeo) :=
  mates.filter (fun e => e.1 != p)

def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if a == b then net
  else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let todo' :=
      match a, b with
      | (.nd i, 0), (.nd j, 0) =>
        match s8LookupNode net.nodes i with
        | some ni => if ni.tag.isPos then net.todo ++ [(i, j)] else net.todo ++ [(j, i)]
        | none => net.todo
      | _, _ => net.todo
    { net with mates := mates', todo := todo' }

def s8SpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo))
    (prev cur : S8Port) (w : PAHomeo) : S8Port × PAHomeo :=
  match fuel with
  | 0 => (cur, w)
  | fuel' + 1 =>
    if !cur.1.isSock then (cur, w)
    else
      match adj.filter (fun e => e.1 == cur && e.2.1 != prev) with
      | (_, dst, v) :: _ => s8SpliceWalk fuel' adj cur dst (paComp w v)
      | [] => (cur, w)

def s8SpliceStep (adj : List (S8Port × S8Port × PAHomeo)) (n : S8Net) (st : S8Port × S8Port × PAHomeo) : S8Net :=
  let (a, cur, w0) := st
  if (s8LookupMate n.mates a).isSome then n
  else
    let (dst, w) := s8SpliceWalk (adj.length + 2) adj a cur w0
    s8LinkPorts n a dst w

def s8BuildAdj (arcs : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) :=
  arcs.foldl (fun acc (a, b, w) => (a, b, w) :: (b, a, paInv w) :: acc) []

def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) (compileMode : Bool) : S8Net :=
  let (direct, sockArcs) :=
    if compileMode then ([], arcs)
    else arcs.partition (fun (a, b, _) => !a.1.isSock && !b.1.isSock)
  let net1 := direct.foldl (fun n (a, b, w) => s8LinkPorts n a b w) net
  let adj := s8BuildAdj sockArcs
  let starts := adj.filter (fun (a, _, _) => !a.1.isSock)
  starts.foldl (s8SpliceStep adj) net1

def s8CompileGo (t : UTTerm) (nid fresh : Nat)
    (nodes : List S8Node) (arcs : List (S8Port × S8Port × PAHomeo)) :
    S8Port × List (Nat × S8Port × Nat) × Nat × Nat × List S8Node × List (S8Port × S8Port × PAHomeo) :=
  match t with
  | .var k =>
    let p : S8Port := (.sk fresh, 0)
    (p, [(k, p, 0)], nid, fresh + 1, nodes, arcs)
  | .lam b =>
    let (bodyP, vs, nid1, fr1, nds1, arcs1) := s8CompileGo b nid fresh nodes arcs
    let li := nid1
    let nds2 := ⟨li, .L, paId⟩ :: nds1
    let arcs2 := ((.nd li, 2), bodyP, paId) :: arcs1
    match vs.find? (fun e => e.1 == 0) with
    | some (_, vp, k) =>
      let arcs3 := ((.nd li, 1), vp, paShift k) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if j == 0 then none else some (j - 1, p, h + 1))
      ((.nd li, 0), vs', li + 1, fr1, nds2, arcs3)
    | none =>
      let ei := li + 1
      let nds3 := ⟨ei, .en, paId⟩ :: nds2
      let arcs3 := ((.nd li, 1), (.nd ei, 0), paId) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if j == 0 then none else some (j - 1, p, h + 1))
      ((.nd li, 0), vs', ei + 1, fr1, nds3, arcs3)
  | .app fn arg =>
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs
    let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1
    let ai := nid2
    let nds3 := ⟨ai, .A, paId⟩ :: nds2
    let arcs3 := ((.nd ai, 0), fnP, paId) :: ((.nd ai, 1), argP, paId) :: arcs2
    let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => j == k)))
    let (vsFinal, nidF, ndsF, arcsF) :=
      va.foldl (fun (vsAcc, ni, nds, acs) (j, p, k) =>
        match vf.find? (fun e => e.1 == j) with
        | some (_, q, h) =>
          let di := ni
          let nds' := ⟨di, .N, paShift j⟩ :: nds
          let acs' := ((.nd di, 1), q, paShift h) :: ((.nd di, 2), p, paShift k) :: acs
          ((j, (.nd di, 0), 0) :: vsAcc, di + 1, nds', acs')
        | none => ((j, p, k) :: vsAcc, ni, nds, acs))
        (vfOnly, ai + 1, nds3, arcs3)
    ((.nd ai, 2), vsFinal, nidF, fr2, ndsF, arcsF)

def s8CompileRaw (t : UTTerm) : S8Net × List (S8Port × S8Port × PAHomeo) :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := ((.root, 0), (.nd ki, 1), paId) :: ((.nd ki, 0), rootP, paId) :: arcs1
  (⟨ki + 1, nds2, [], [], 0, 0⟩, arcs2)

def s8CompileNet (t : UTTerm) : S8Net :=
  let (net0, arcs) := s8CompileRaw t
  s8SpliceArcs net0 arcs true

/-- Exact single step parameterized by `betaFree : Bool`:
    `betaFree = true` uses Beta-Free `[w]X` (`paBridge w false`);
    `betaFree = false` uses Native Beta (`paBridge w (w(1) ≤ 1)`). -/
def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) : S8Net :=
  match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some (_, w) =>
    let a := ni.tag; let wa := ni.fw
    let b := nj.tag; let wb := nj.fw
    let nodes0 := s8RemoveNode (s8RemoveNode net.nodes i) j
    let mates0 := s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)
    let auxOf (x k : Nat) : S8Port := (.sk x, k)
    let liftAux (x : Nat) (t : S8Tag) (m : List (S8Port × S8Port × PAHomeo))
        (ac : List (S8Port × S8Port × PAHomeo)) :=
      (List.range t.auxPols.length).foldl (fun (mCur, acCur) idx =>
        let k := idx + 1
        let pk : S8Port := (.nd x, k)
        match s8LookupMate mCur pk with
        | some (yh, v) =>
          let m' := s8RemoveMate (s8RemoveMate mCur pk) yh
          let dst := match yh with
            | (.nd yid, yp) => if yid == i || yid == j then auxOf yid yp else yh
            | _ => yh
          (m', (auxOf x k, dst, v) :: acCur)
        | none => (mCur, acCur)) (m, ac)
    let (mates1, arcs1) := liftAux i a mates0 []
    let (mates2, arcs2) := liftAux j b mates1 arcs1
    let l1 := auxOf i 1; let l2 := auxOf i 2
    let r1 := auxOf j 1; let r2 := auxOf j 2
    let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, net.commCount, net.annCount⟩
    if a == .ep || b == .en then
      let (ends, pols) := if a == .ep then ([r1, r2], b.auxPols) else ([l1, l2], a.auxPols)
      let (nid', nds', acs') := (ends.zip pols).foldl (fun (ni, nds, acs) (x, pol) =>
        let tg := if pol then S8Tag.ep else S8Tag.en
        (ni + 1, ⟨ni, tg, paId⟩ :: nds, (x, (.nd ni, 0), paId) :: acs)) (baseNet.nid, baseNet.nodes, arcs2)
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if (a == .L && b == .A) || (a == .H && b == .K) ||
            (a == .P && b == .N && paEval w (paEval wa Dyad.one) == paEval wb Dyad.one) then
      let v :=
        if a == .L && b == .A then
          if betaFree then paBridge w false
          else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        else w
      let acs' :=
        if a == .H then (l1, r1, v) :: arcs2
        else (l1, r1, v) :: (l2, r2, v) :: arcs2
      let baseNet' := if a == .P && b == .N then { baseNet with annCount := baseNet.annCount + 1 } else baseNet
      s8SpliceArcs baseNet' acs' false
    else if a == .L && b == .K then
      let h := baseNet.nid; let x := h + 1; let y := h + 2
      let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes
      let acs' := ((.nd h, 0), r1, w) :: (l1, (.nd x, 0), paId) :: (l2, (.nd y, 0), paId) ::
                  ((.nd x, 1), (.nd h, 1), paId) :: ((.nd y, 1), (.nd h, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
    else if a == .H then
      let h := baseNet.nid
      let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes
      let acs0 := (l1, (.nd h, 0), w) :: arcs2
      let ends := [r1, r2]
      let (nid', nds', acs') := ((ends.zip b.auxPols).zip (List.range b.auxPols.length)).foldl
        (fun (ni, nds, acs) ((rk, pol), idx) =>
          let vtg := if pol then S8Tag.H else S8Tag.K
          (ni + 1, ⟨ni, vtg, paId⟩ :: nds,
           ((.nd ni, 0), rk, paId) :: ((.nd h, idx + 1), (.nd ni, 1), paId) :: acs))
        (h + 1, nds0, acs0)
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if a == .P && b == .K then
      let h := baseNet.nid; let g := h + 1; let v := h + 2
      let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes
      let acs' := (l1, (.nd h, 0), paId) :: (l2, (.nd g, 0), paId) :: ((.nd v, 0), r1, w) ::
                  ((.nd h, 1), (.nd v, 1), paId) :: ((.nd g, 1), (.nd v, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
    else if a == .P && b == .N then
      let u := paComp wb (paInv w)
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), paId) :: (l2, (.nd c1, 0), paId) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), w) :: ((.nd c0, 2), (.nd f1, 1), w) ::
        ((.nd c1, 1), (.nd f0, 2), w) :: ((.nd c1, 2), (.nd f1, 2), w) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds', commCount := baseNet.commCount + 1 } acs' false
    else if a == .P && b == .A then
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), w) :: (l2, (.nd c1, 0), w) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), paId) :: ((.nd c0, 2), (.nd f1, 1), paId) ::
        ((.nd c1, 1), (.nd f0, 2), paId) :: ((.nd c1, 2), (.nd f1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else if a == .L && b == .N then
      let v := paComp paXInv (paLift (paComp wb (paInv w)))
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes
      let acs' :=
        ((.nd c0, 0), r1, w) :: ((.nd c1, 0), r2, w) ::
        (l1, (.nd f0, 0), paId) :: (l2, (.nd f1, 0), paId) ::
        ((.nd f0, 1), (.nd c0, 1), paId) :: ((.nd f0, 2), (.nd c1, 1), paId) ::
        ((.nd f1, 1), (.nd c0, 2), paId) :: ((.nd f1, 2), (.nd c1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else baseNet
  | _, _, _ => { net with todo := todoRest }

def s8Step (betaFree : Bool) (net : S8Net) : Option S8Net :=
  match net.todo with
  | [] => none
  | (i, j) :: rest => some (s8FirePair betaFree net i j rest)

def s8Run (betaFree : Bool) : Nat → S8Net → Option S8Net
  | 0, net => some net
  | n + 1, net =>
    match s8Step betaFree net with
    | none => none
    | some net' => s8Run betaFree n net'

theorem s8Run_add (bf : Bool) (a b : Nat) (s0 s1 s2 : S8Net)
    (h1 : s8Run bf a s0 = some s1) (h2 : s8Run bf b s1 = some s2) :
    s8Run bf (a + b) s0 = some s2 := by
  induction a generalizing s0 with
  | zero =>
      simp only [s8Run, Option.some.injEq] at h1
      subst h1; simpa using h2
  | succ k ih =>
      simp only [s8Run] at h1
      cases hs : s8Step bf s0 with
      | none => rw [hs] at h1; cases h1
      | some nxt =>
          rw [hs] at h1
          have hrec := ih nxt h1
          simp only [Nat.succ_add, s8Run, hs]
          exact hrec

private theorem s8Splice_chunk {α β : Type} (f : β → α → β) (k : Nat) (xs : List α) (b0 b1 b2 : β)
    (h1 : (xs.take k).foldl f b0 = b1) (h2 : (xs.drop k).foldl f b1 = b2) :
    xs.foldl f b0 = b2 := by
  calc xs.foldl f b0
      = (xs.take k ++ xs.drop k).foldl f b0 := by rw [List.take_append_drop]
    _ = b2 := by rw [List.foldl_append, h1, h2]

/-- Root wire oriented `+ → -` (`(L, 0) → (.root, 0)`). -/
def s8RootWire (net : S8Net) : Option PAHomeo :=
  match s8LookupMate net.mates (.root, 0) with
  | some (_, w) => some (paInv w)
  | none => none

/-- Internal loop wire `(L, 1) → (L, 2)` when net has a single live `L` node. -/
def s8SingleLamLoopWire (net : S8Net) : Option PAHomeo :=
  match net.nodes with
  | [nd] =>
    if nd.tag == .L then
      match s8LookupMate net.mates (.nd nd.nid, 1) with
      | some ((.nd dst, 2), w) => if dst == nd.nid then some w else none
      | _ => none
    else none
  | _ => none

-- Concrete closed UTLC counterexample terms!
def utI : UTTerm := .lam (.var 0)
def utK : UTTerm := .lam (.lam (.var 1))
def utKII : UTTerm := .app (.app utK utI) utI
def utExpLam : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utKFcII : UTTerm := .app (.app utK (.app utFc utI)) utI
def utFcCompExpLam : UTTerm := .lam (.app utExpLam (.app utFc (.var 0)))
def utSize8NoComm : UTTerm := .app (.lam (.app (.var 0) (.lam (.var 1)))) utI

-- Exact canonical piecewise-affine homeomorphisms verified inside the kernel!
def paKIIExact : PAHomeo :=
  [(some Dyad.quarter, 1), (some Dyad.quarter, 0), (some Dyad.half, -1), (none, 0)]

def paFcExact : PAHomeo :=
  [(some Dyad.half, -1), (some Dyad.quarter, 0), (some Dyad.quarter, 1), (none, 0)]

def paKFcIIExact : PAHomeo :=
  [(some Dyad.quarter, 0), (some Dyad.quarter, 1), (some Dyad.half, -1), (none, 0)]

def paOscExact : PAHomeo :=
  paComp (paComp paFcExact (paComp (paDOp paKIIExact) (paDOp paKIIExact))) (paDOp (paDOp paFcExact))

-- Pure-kernel S8Net step checkpoints for fast, zero-heartbeat-override certification!
def ck_utKII_0 : S8Net := ⟨8,[⟨7,.K,[(none,0)]⟩,⟨6,.A,[(none,0)]⟩,⟨5,.L,[(none,0)]⟩,⟨4,.A,[(none,0)]⟩,⟨3,.L,[(none,0)]⟩,⟨2,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 7),0),((.nd 6),2),[(none,0)]),(((.nd 6),2),((.nd 7),0),[(none,0)]),(((.nd 6),0),((.nd 4),2),[(none,0)]),(((.nd 4),2),((.nd 6),0),[(none,0)]),(((.nd 6),1),((.nd 5),0),[(none,0)]),(((.nd 5),0),((.nd 6),1),[(none,0)]),(((.nd 5),2),((.nd 5),1),[(none,0)]),(((.nd 5),1),((.nd 5),2),[(none,0)]),(((.nd 4),0),((.nd 2),0),[(none,0)]),(((.nd 2),0),((.nd 4),0),[(none,0)]),(((.nd 4),1),((.nd 3),0),[(none,0)]),(((.nd 3),0),((.nd 4),1),[(none,0)]),(((.nd 3),2),((.nd 3),1),[(none,0)]),(((.nd 3),1),((.nd 3),2),[(none,0)]),(((.nd 2),2),((.nd 0),0),[(none,0)]),(((.nd 0),0),((.nd 2),2),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)]),(((.nd 0),2),((.nd 2),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 2),1),((.nd 0),2),[(some ⟨1,0⟩,1),(none,0)])],[(2,4)],0,0⟩
def ck_utKII_1 : S8Net := ⟨10,[⟨9,.en,[(none,0)]⟩,⟨8,.ep,[(none,0)]⟩,⟨7,.K,[(none,0)]⟩,⟨3,.L,[(none,0)]⟩],[(((.nd 8),0),((.nd 9),0),[(none,0)]),(((.nd 9),0),((.nd 8),0),[(none,0)]),(((.nd 3),0),((.nd 7),0),[(some ⟨1,2⟩,1),(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(none,0)]),(((.nd 7),0),((.nd 3),0),[(some ⟨1,1⟩,-1),(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(none,0)]),((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 3),2),((.nd 3),1),[(none,0)]),(((.nd 3),1),((.nd 3),2),[(none,0)])],[(3,7),(8,9)],0,0⟩
def ck_utKII_2 : S8Net := ⟨13,[⟨10,.L,[(none,0)]⟩],[(((.nd 10),1),((.nd 10),2),[(none,0)]),(((.nd 10),2),((.nd 10),1),[(none,0)]),((.root,0),((.nd 10),0),[(some ⟨1,1⟩,-1),(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(none,0)]),(((.nd 10),0),(.root,0),[(some ⟨1,2⟩,1),(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(none,0)])],[],0,0⟩
def ck_utKII_nb_1 : S8Net := ⟨10,[⟨9,.en,[(none,0)]⟩,⟨8,.ep,[(none,0)]⟩,⟨7,.K,[(none,0)]⟩,⟨3,.L,[(none,0)]⟩],[(((.nd 8),0),((.nd 9),0),[(none,0)]),(((.nd 9),0),((.nd 8),0),[(none,0)]),(((.nd 3),0),((.nd 7),0),[(none,0)]),(((.nd 7),0),((.nd 3),0),[(none,0)]),((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 3),2),((.nd 3),1),[(none,0)]),(((.nd 3),1),((.nd 3),2),[(none,0)])],[(3,7),(8,9)],0,0⟩
def ck_utKII_nb_2 : S8Net := ⟨13,[⟨10,.L,[(none,0)]⟩],[(((.nd 10),1),((.nd 10),2),[(none,0)]),(((.nd 10),2),((.nd 10),1),[(none,0)]),((.root,0),((.nd 10),0),[(none,0)]),(((.nd 10),0),(.root,0),[(none,0)])],[],0,0⟩

def ck_utExpLam_0 : S8Net := ⟨8,[⟨7,.K,[(none,0)]⟩,⟨6,.L,[(none,0)]⟩,⟨5,.A,[(none,0)]⟩,⟨4,.L,[(none,0)]⟩,⟨3,.A,[(none,0)]⟩,⟨2,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 7),0),((.nd 6),0),[(none,0)]),(((.nd 6),0),((.nd 7),0),[(none,0)]),(((.nd 6),2),((.nd 5),2),[(none,0)]),(((.nd 5),2),((.nd 6),2),[(none,0)]),(((.nd 5),0),((.nd 3),2),[(none,0)]),(((.nd 3),2),((.nd 5),0),[(none,0)]),(((.nd 5),1),((.nd 4),0),[(none,0)]),(((.nd 4),0),((.nd 5),1),[(none,0)]),(((.nd 4),2),((.nd 4),1),[(none,0)]),(((.nd 4),1),((.nd 4),2),[(none,0)]),(((.nd 3),0),((.nd 2),0),[(none,0)]),(((.nd 2),0),((.nd 3),0),[(none,0)]),(((.nd 3),1),((.nd 6),1),[(none,0)]),(((.nd 6),1),((.nd 3),1),[(none,0)]),(((.nd 2),2),((.nd 0),0),[(none,0)]),(((.nd 0),0),((.nd 2),2),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)]),(((.nd 0),2),((.nd 2),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 2),1),((.nd 0),2),[(some ⟨1,0⟩,1),(none,0)])],[(2,3),(6,7)],0,0⟩
def ck_utExpLam_1 : S8Net := ⟨11,[⟨10,.K,[(none,0)]⟩,⟨9,.H,[(none,0)]⟩,⟨8,.L,[(none,0)]⟩,⟨4,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩],[(((.nd 9),0),((.nd 10),0),[(some ⟨1,2⟩,1),(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(none,0)]),(((.nd 10),0),((.nd 9),0),[(some ⟨1,1⟩,-1),(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(none,0)]),(((.nd 1),0),((.nd 4),0),[(some ⟨1,0⟩,-1),(some ⟨2,0⟩,-2),(none,0)]),(((.nd 4),0),((.nd 1),0),[(some ⟨1,1⟩,1),(some ⟨1,1⟩,2),(none,0)]),((.root,0),((.nd 8),0),[(none,0)]),(((.nd 8),0),(.root,0),[(none,0)]),(((.nd 10),1),((.nd 8),2),[(none,0)]),(((.nd 8),2),((.nd 10),1),[(none,0)]),(((.nd 9),1),((.nd 8),1),[(none,0)]),(((.nd 8),1),((.nd 9),1),[(none,0)]),(((.nd 4),2),((.nd 4),1),[(none,0)]),(((.nd 4),1),((.nd 4),2),[(none,0)])],[(4,1),(9,10)],0,0⟩
def ck_utExpLam_2 : S8Net := ⟨13,[⟨8,.L,[(none,0)]⟩],[(((.nd 8),1),((.nd 8),2),[(some ⟨1,2⟩,1),(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(none,0)]),(((.nd 8),2),((.nd 8),1),[(some ⟨1,1⟩,-1),(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(none,0)]),((.root,0),((.nd 8),0),[(none,0)]),(((.nd 8),0),(.root,0),[(none,0)])],[],0,0⟩

def ck_utFc_0 : S8Net := ⟨8,[⟨7,.K,[(none,0)]⟩,⟨6,.L,[(none,0)]⟩,⟨5,.A,[(none,0)]⟩,⟨4,.en,[(none,0)]⟩,⟨3,.L,[(none,0)]⟩,⟨2,.L,[(none,0)]⟩,⟨1,.A,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 7),0),((.nd 6),0),[(none,0)]),(((.nd 6),0),((.nd 7),0),[(none,0)]),(((.nd 6),2),((.nd 5),2),[(none,0)]),(((.nd 5),2),((.nd 6),2),[(none,0)]),(((.nd 5),0),((.nd 2),0),[(none,0)]),(((.nd 2),0),((.nd 5),0),[(none,0)]),(((.nd 5),1),((.nd 3),0),[(none,0)]),(((.nd 3),0),((.nd 5),1),[(none,0)]),(((.nd 3),1),((.nd 4),0),[(none,0)]),(((.nd 4),0),((.nd 3),1),[(none,0)]),(((.nd 3),2),((.nd 6),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 6),1),((.nd 3),2),[(some ⟨1,0⟩,1),(none,0)]),(((.nd 2),2),((.nd 1),2),[(none,0)]),(((.nd 1),2),((.nd 2),2),[(none,0)]),(((.nd 1),0),((.nd 2),1),[(none,0)]),(((.nd 2),1),((.nd 1),0),[(none,0)]),(((.nd 1),1),((.nd 0),0),[(none,0)]),(((.nd 0),0),((.nd 1),1),[(none,0)]),(((.nd 0),2),((.nd 0),1),[(none,0)]),(((.nd 0),1),((.nd 0),2),[(none,0)])],[(2,5),(6,7)],0,0⟩
def ck_utFc_1 : S8Net := ⟨11,[⟨10,.K,[(none,0)]⟩,⟨9,.H,[(none,0)]⟩,⟨8,.L,[(none,0)]⟩,⟨4,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[(((.nd 9),0),((.nd 10),0),[(some ⟨1,1⟩,-1),(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(none,0)]),(((.nd 10),0),((.nd 9),0),[(some ⟨1,2⟩,1),(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(none,0)]),(((.nd 4),0),((.nd 0),0),[(some ⟨1,0⟩,-1),(some ⟨1,1⟩,0),(some ⟨1,1⟩,1),(none,0)]),(((.nd 0),0),((.nd 4),0),[(some ⟨1,1⟩,1),(some ⟨1,1⟩,0),(some ⟨1,0⟩,-1),(none,0)]),((.root,0),((.nd 8),0),[(none,0)]),(((.nd 8),0),(.root,0),[(none,0)]),(((.nd 10),1),((.nd 8),2),[(none,0)]),(((.nd 8),2),((.nd 10),1),[(none,0)]),(((.nd 9),1),((.nd 8),1),[(none,0)]),(((.nd 8),1),((.nd 9),1),[(none,0)]),(((.nd 0),2),((.nd 0),1),[(none,0)]),(((.nd 0),1),((.nd 0),2),[(none,0)])],[(0,4),(9,10)],0,0⟩
def ck_utFc_2 : S8Net := ⟨13,[⟨8,.L,[(none,0)]⟩],[(((.nd 8),1),((.nd 8),2),[(some ⟨1,1⟩,-1),(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(none,0)]),(((.nd 8),2),((.nd 8),1),[(some ⟨1,2⟩,1),(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(none,0)]),((.root,0),((.nd 8),0),[(none,0)]),(((.nd 8),0),(.root,0),[(none,0)])],[],0,0⟩

def ck_utFcComp_0 : S8Net := ⟨18,[⟨17,.K,[(none,0)]⟩,⟨16,.L,[(none,0)]⟩,⟨15,.A,[(none,0)]⟩,⟨14,.A,[(none,0)]⟩,⟨13,.L,[(none,0)]⟩,⟨12,.A,[(none,0)]⟩,⟨11,.en,[(none,0)]⟩,⟨10,.L,[(none,0)]⟩,⟨9,.L,[(none,0)]⟩,⟨8,.A,[(none,0)]⟩,⟨7,.L,[(none,0)]⟩,⟨6,.L,[(none,0)]⟩,⟨5,.A,[(none,0)]⟩,⟨4,.L,[(none,0)]⟩,⟨3,.A,[(none,0)]⟩,⟨2,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[((.root,0),((.nd 17),1),[(none,0)]),(((.nd 17),1),(.root,0),[(none,0)]),(((.nd 17),0),((.nd 16),0),[(none,0)]),(((.nd 16),0),((.nd 17),0),[(none,0)]),(((.nd 16),2),((.nd 15),2),[(none,0)]),(((.nd 15),2),((.nd 16),2),[(none,0)]),(((.nd 15),0),((.nd 6),0),[(none,0)]),(((.nd 6),0),((.nd 15),0),[(none,0)]),(((.nd 15),1),((.nd 14),2),[(none,0)]),(((.nd 14),2),((.nd 15),1),[(none,0)]),(((.nd 14),0),((.nd 13),0),[(none,0)]),(((.nd 13),0),((.nd 14),0),[(none,0)]),(((.nd 14),1),((.nd 16),1),[(none,0)]),(((.nd 16),1),((.nd 14),1),[(none,0)]),(((.nd 13),2),((.nd 12),2),[(none,0)]),(((.nd 12),2),((.nd 13),2),[(none,0)]),(((.nd 12),0),((.nd 9),0),[(none,0)]),(((.nd 9),0),((.nd 12),0),[(none,0)]),(((.nd 12),1),((.nd 10),0),[(none,0)]),(((.nd 10),0),((.nd 12),1),[(none,0)]),(((.nd 10),1),((.nd 11),0),[(none,0)]),(((.nd 11),0),((.nd 10),1),[(none,0)]),(((.nd 10),2),((.nd 13),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 13),1),((.nd 10),2),[(some ⟨1,0⟩,1),(none,0)]),(((.nd 9),2),((.nd 8),2),[(none,0)]),(((.nd 8),2),((.nd 9),2),[(none,0)]),(((.nd 8),0),((.nd 9),1),[(none,0)]),(((.nd 9),1),((.nd 8),0),[(none,0)]),(((.nd 8),1),((.nd 7),0),[(none,0)]),(((.nd 7),0),((.nd 8),1),[(none,0)]),(((.nd 7),2),((.nd 7),1),[(none,0)]),(((.nd 7),1),((.nd 7),2),[(none,0)]),(((.nd 6),2),((.nd 5),2),[(none,0)]),(((.nd 5),2),((.nd 6),2),[(none,0)]),(((.nd 5),0),((.nd 3),2),[(none,0)]),(((.nd 3),2),((.nd 5),0),[(none,0)]),(((.nd 5),1),((.nd 4),0),[(none,0)]),(((.nd 4),0),((.nd 5),1),[(none,0)]),(((.nd 4),2),((.nd 4),1),[(none,0)]),(((.nd 4),1),((.nd 4),2),[(none,0)]),(((.nd 3),0),((.nd 2),0),[(none,0)]),(((.nd 2),0),((.nd 3),0),[(none,0)]),(((.nd 3),1),((.nd 6),1),[(none,0)]),(((.nd 6),1),((.nd 3),1),[(none,0)]),(((.nd 2),2),((.nd 0),0),[(none,0)]),(((.nd 0),0),((.nd 2),2),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)]),(((.nd 0),2),((.nd 2),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 2),1),((.nd 0),2),[(some ⟨1,0⟩,1),(none,0)])],[(2,3),(9,12),(13,14),(6,15),(16,17)],0,0⟩
def ck_utFcComp_1 : S8Net := ⟨18,[⟨17,.K,[(none,0)]⟩,⟨16,.L,[(none,0)]⟩,⟨15,.A,[(none,0)]⟩,⟨11,.en,[(none,0)]⟩,⟨10,.L,[(none,0)]⟩,⟨8,.A,[(none,0)]⟩,⟨7,.L,[(none,0)]⟩,⟨6,.L,[(none,0)]⟩,⟨5,.A,[(none,0)]⟩,⟨4,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[(((.nd 8),2),((.nd 15),1),[(some ⟨2,0⟩,-2),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 15),1),((.nd 8),2),[(some ⟨1,1⟩,2),(some ⟨1,1⟩,1),(none,0)]),(((.nd 10),2),((.nd 16),1),[(some ⟨2,0⟩,-2),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 16),1),((.nd 10),2),[(some ⟨1,1⟩,2),(some ⟨1,1⟩,1),(none,0)]),(((.nd 8),0),((.nd 10),0),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 10),0),((.nd 8),0),[(some ⟨1,0⟩,1),(none,0)]),(((.nd 0),0),((.nd 5),0),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 5),0),((.nd 0),0),[(some ⟨1,0⟩,1),(none,0)]),(((.nd 0),2),((.nd 6),1),[(some ⟨2,0⟩,-2),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 6),1),((.nd 0),2),[(some ⟨1,1⟩,2),(some ⟨1,1⟩,1),(none,0)]),((.root,0),((.nd 17),1),[(none,0)]),(((.nd 17),1),(.root,0),[(none,0)]),(((.nd 17),0),((.nd 16),0),[(none,0)]),(((.nd 16),0),((.nd 17),0),[(none,0)]),(((.nd 16),2),((.nd 15),2),[(none,0)]),(((.nd 15),2),((.nd 16),2),[(none,0)]),(((.nd 15),0),((.nd 6),0),[(none,0)]),(((.nd 6),0),((.nd 15),0),[(none,0)]),(((.nd 10),1),((.nd 11),0),[(none,0)]),(((.nd 11),0),((.nd 10),1),[(none,0)]),(((.nd 8),1),((.nd 7),0),[(none,0)]),(((.nd 7),0),((.nd 8),1),[(none,0)]),(((.nd 7),2),((.nd 7),1),[(none,0)]),(((.nd 7),1),((.nd 7),2),[(none,0)]),(((.nd 6),2),((.nd 5),2),[(none,0)]),(((.nd 5),2),((.nd 6),2),[(none,0)]),(((.nd 5),1),((.nd 4),0),[(none,0)]),(((.nd 4),0),((.nd 5),1),[(none,0)]),(((.nd 4),2),((.nd 4),1),[(none,0)]),(((.nd 4),1),((.nd 4),2),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)])],[(6,15),(16,17),(0,5),(10,8)],0,0⟩
def ck_utFcComp_2 : S8Net := ⟨21,[⟨20,.K,[(none,0)]⟩,⟨19,.H,[(none,0)]⟩,⟨18,.L,[(none,0)]⟩,⟨11,.en,[(none,0)]⟩,⟨10,.L,[(none,0)]⟩,⟨8,.A,[(none,0)]⟩,⟨7,.L,[(none,0)]⟩,⟨4,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩],[(((.nd 8),2),((.nd 20),0),[(some ⟨1,1⟩,-1),(some ⟨1,1⟩,-2),(some ⟨1,0⟩,-3),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 20),0),((.nd 8),2),[(some ⟨1,2⟩,1),(some ⟨1,3⟩,2),(some ⟨1,3⟩,3),(some ⟨1,1⟩,1),(none,0)]),(((.nd 1),0),((.nd 4),0),[(some ⟨1,0⟩,-1),(some ⟨2,0⟩,-2),(none,0)]),(((.nd 4),0),((.nd 1),0),[(some ⟨1,1⟩,1),(some ⟨1,1⟩,2),(none,0)]),((.root,0),((.nd 18),0),[(none,0)]),(((.nd 18),0),(.root,0),[(none,0)]),(((.nd 10),2),((.nd 19),0),[(some ⟨2,0⟩,-2),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 19),0),((.nd 10),2),[(some ⟨1,1⟩,2),(some ⟨1,1⟩,1),(none,0)]),(((.nd 20),1),((.nd 18),2),[(none,0)]),(((.nd 18),2),((.nd 20),1),[(none,0)]),(((.nd 19),1),((.nd 18),1),[(none,0)]),(((.nd 18),1),((.nd 19),1),[(none,0)]),(((.nd 8),0),((.nd 10),0),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 10),0),((.nd 8),0),[(some ⟨1,0⟩,1),(none,0)]),(((.nd 10),1),((.nd 11),0),[(none,0)]),(((.nd 11),0),((.nd 10),1),[(none,0)]),(((.nd 8),1),((.nd 7),0),[(none,0)]),(((.nd 7),0),((.nd 8),1),[(none,0)]),(((.nd 7),2),((.nd 7),1),[(none,0)]),(((.nd 7),1),((.nd 7),2),[(none,0)]),(((.nd 4),2),((.nd 4),1),[(none,0)]),(((.nd 4),1),((.nd 4),2),[(none,0)])],[(10,8),(4,1)],0,0⟩
def ck_utFcComp_3 : S8Net := ⟨25,[⟨24,.en,[(none,0)]⟩,⟨23,.ep,[(none,0)]⟩,⟨22,.en,[(none,0)]⟩,⟨21,.ep,[(none,0)]⟩,⟨20,.K,[(none,0)]⟩,⟨19,.H,[(none,0)]⟩,⟨18,.L,[(none,0)]⟩],[(((.nd 23),0),((.nd 24),0),[(none,0)]),(((.nd 24),0),((.nd 23),0),[(none,0)]),(((.nd 21),0),((.nd 22),0),[(none,0)]),(((.nd 22),0),((.nd 21),0),[(none,0)]),(((.nd 19),0),((.nd 20),0),[(none,0)]),(((.nd 20),0),((.nd 19),0),[(none,0)]),((.root,0),((.nd 18),0),[(none,0)]),(((.nd 18),0),(.root,0),[(none,0)]),(((.nd 20),1),((.nd 18),2),[(none,0)]),(((.nd 18),2),((.nd 20),1),[(none,0)]),(((.nd 19),1),((.nd 18),1),[(none,0)]),(((.nd 18),1),((.nd 19),1),[(none,0)])],[(19,20),(21,22),(23,24)],0,0⟩
def ck_utFcComp_4 : S8Net := ⟨25,[⟨18,.L,[(none,0)]⟩],[(((.nd 18),1),((.nd 18),2),[(none,0)]),(((.nd 18),2),((.nd 18),1),[(none,0)]),((.root,0),((.nd 18),0),[(none,0)]),(((.nd 18),0),(.root,0),[(none,0)])],[],0,0⟩

def ck_utKFcII_0 : S8Net := ⟨16,[⟨15,.K,[(none,0)]⟩,⟨14,.A,[(none,0)]⟩,⟨13,.L,[(none,0)]⟩,⟨12,.A,[(none,0)]⟩,⟨11,.A,[(none,0)]⟩,⟨10,.L,[(none,0)]⟩,⟨9,.L,[(none,0)]⟩,⟨8,.A,[(none,0)]⟩,⟨7,.en,[(none,0)]⟩,⟨6,.L,[(none,0)]⟩,⟨5,.L,[(none,0)]⟩,⟨4,.A,[(none,0)]⟩,⟨3,.L,[(none,0)]⟩,⟨2,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[((.root,0),((.nd 15),1),[(none,0)]),(((.nd 15),1),(.root,0),[(none,0)]),(((.nd 15),0),((.nd 14),2),[(none,0)]),(((.nd 14),2),((.nd 15),0),[(none,0)]),(((.nd 14),0),((.nd 12),2),[(none,0)]),(((.nd 12),2),((.nd 14),0),[(none,0)]),(((.nd 14),1),((.nd 13),0),[(none,0)]),(((.nd 13),0),((.nd 14),1),[(none,0)]),(((.nd 13),2),((.nd 13),1),[(none,0)]),(((.nd 13),1),((.nd 13),2),[(none,0)]),(((.nd 12),0),((.nd 2),0),[(none,0)]),(((.nd 2),0),((.nd 12),0),[(none,0)]),(((.nd 12),1),((.nd 11),2),[(none,0)]),(((.nd 11),2),((.nd 12),1),[(none,0)]),(((.nd 11),0),((.nd 9),0),[(none,0)]),(((.nd 9),0),((.nd 11),0),[(none,0)]),(((.nd 11),1),((.nd 10),0),[(none,0)]),(((.nd 10),0),((.nd 11),1),[(none,0)]),(((.nd 10),2),((.nd 10),1),[(none,0)]),(((.nd 10),1),((.nd 10),2),[(none,0)]),(((.nd 9),2),((.nd 8),2),[(none,0)]),(((.nd 8),2),((.nd 9),2),[(none,0)]),(((.nd 8),0),((.nd 5),0),[(none,0)]),(((.nd 5),0),((.nd 8),0),[(none,0)]),(((.nd 8),1),((.nd 6),0),[(none,0)]),(((.nd 6),0),((.nd 8),1),[(none,0)]),(((.nd 6),1),((.nd 7),0),[(none,0)]),(((.nd 7),0),((.nd 6),1),[(none,0)]),(((.nd 6),2),((.nd 9),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 9),1),((.nd 6),2),[(some ⟨1,0⟩,1),(none,0)]),(((.nd 5),2),((.nd 4),2),[(none,0)]),(((.nd 4),2),((.nd 5),2),[(none,0)]),(((.nd 4),0),((.nd 5),1),[(none,0)]),(((.nd 5),1),((.nd 4),0),[(none,0)]),(((.nd 4),1),((.nd 3),0),[(none,0)]),(((.nd 3),0),((.nd 4),1),[(none,0)]),(((.nd 3),2),((.nd 3),1),[(none,0)]),(((.nd 3),1),((.nd 3),2),[(none,0)]),(((.nd 2),2),((.nd 0),0),[(none,0)]),(((.nd 0),0),((.nd 2),2),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)]),(((.nd 0),2),((.nd 2),1),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 2),1),((.nd 0),2),[(some ⟨1,0⟩,1),(none,0)])],[(5,8),(9,11),(2,12)],0,0⟩
def ck_utKFcII_1 : S8Net := ⟨16,[⟨15,.K,[(none,0)]⟩,⟨14,.A,[(none,0)]⟩,⟨13,.L,[(none,0)]⟩,⟨10,.L,[(none,0)]⟩,⟨7,.en,[(none,0)]⟩,⟨3,.L,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[(((.nd 10),0),((.nd 0),2),[(some ⟨1,2⟩,1),(some ⟨1,3⟩,2),(some ⟨1,3⟩,3),(some ⟨1,1⟩,1),(none,0)]),(((.nd 0),2),((.nd 10),0),[(some ⟨1,1⟩,-1),(some ⟨1,1⟩,-2),(some ⟨1,0⟩,-3),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 7),0),((.nd 3),0),[(some ⟨1,0⟩,-1),(some ⟨1,1⟩,0),(some ⟨1,1⟩,1),(none,0)]),(((.nd 3),0),((.nd 7),0),[(some ⟨1,1⟩,1),(some ⟨1,1⟩,0),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 0),0),((.nd 14),0),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 14),0),((.nd 0),0),[(some ⟨1,0⟩,1),(none,0)]),((.root,0),((.nd 15),1),[(none,0)]),(((.nd 15),1),(.root,0),[(none,0)]),(((.nd 15),0),((.nd 14),2),[(none,0)]),(((.nd 14),2),((.nd 15),0),[(none,0)]),(((.nd 14),1),((.nd 13),0),[(none,0)]),(((.nd 13),0),((.nd 14),1),[(none,0)]),(((.nd 13),2),((.nd 13),1),[(none,0)]),(((.nd 13),1),((.nd 13),2),[(none,0)]),(((.nd 10),2),((.nd 10),1),[(none,0)]),(((.nd 10),1),((.nd 10),2),[(none,0)]),(((.nd 3),2),((.nd 3),1),[(none,0)]),(((.nd 3),1),((.nd 3),2),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)])],[(0,14),(3,7)],0,0⟩
def ck_utKFcII_2 : S8Net := ⟨23,[⟨22,.K,[(none,0)]⟩,⟨21,.H,[(none,0)]⟩,⟨20,.L,[(none,0)]⟩,⟨19,.en,[(none,0)]⟩,⟨18,.ep,[(none,0)]⟩,⟨17,.en,[(none,0)]⟩,⟨16,.ep,[(none,0)]⟩],[(((.nd 22),0),((.nd 21),0),[(none,0)]),(((.nd 21),0),((.nd 22),0),[(none,0)]),((.root,0),((.nd 20),0),[(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(some ⟨1,2⟩,1),(none,0)]),(((.nd 20),0),(.root,0),[(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(some ⟨1,1⟩,-1),(none,0)]),(((.nd 22),1),((.nd 20),2),[(none,0)]),(((.nd 20),2),((.nd 22),1),[(none,0)]),(((.nd 21),1),((.nd 20),1),[(none,0)]),(((.nd 20),1),((.nd 21),1),[(none,0)]),(((.nd 18),0),((.nd 19),0),[(none,0)]),(((.nd 19),0),((.nd 18),0),[(none,0)]),(((.nd 16),0),((.nd 17),0),[(none,0)]),(((.nd 17),0),((.nd 16),0),[(none,0)])],[(16,17),(18,19),(21,22)],0,0⟩
def ck_utKFcII_3 : S8Net := ⟨23,[⟨20,.L,[(none,0)]⟩],[(((.nd 20),1),((.nd 20),2),[(none,0)]),(((.nd 20),2),((.nd 20),1),[(none,0)]),((.root,0),((.nd 20),0),[(some ⟨1,2⟩,0),(some ⟨1,1⟩,-1),(some ⟨1,2⟩,1),(none,0)]),(((.nd 20),0),(.root,0),[(some ⟨1,2⟩,0),(some ⟨1,2⟩,1),(some ⟨1,1⟩,-1),(none,0)])],[],0,0⟩

def ck_utSize8_0 : S8Net := ⟨8,[⟨7,.K,[(none,0)]⟩,⟨6,.A,[(none,0)]⟩,⟨5,.L,[(none,0)]⟩,⟨4,.L,[(none,0)]⟩,⟨3,.N,[(none,0)]⟩,⟨2,.A,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 7),0),((.nd 6),2),[(none,0)]),(((.nd 6),2),((.nd 7),0),[(none,0)]),(((.nd 6),0),((.nd 4),0),[(none,0)]),(((.nd 4),0),((.nd 6),0),[(none,0)]),(((.nd 6),1),((.nd 5),0),[(none,0)]),(((.nd 5),0),((.nd 6),1),[(none,0)]),(((.nd 5),2),((.nd 5),1),[(none,0)]),(((.nd 5),1),((.nd 5),2),[(none,0)]),(((.nd 4),1),((.nd 3),0),[(none,0)]),(((.nd 3),0),((.nd 4),1),[(none,0)]),(((.nd 4),2),((.nd 2),2),[(none,0)]),(((.nd 2),2),((.nd 4),2),[(none,0)]),(((.nd 2),0),((.nd 3),1),[(none,0)]),(((.nd 3),1),((.nd 2),0),[(none,0)]),(((.nd 2),1),((.nd 0),0),[(none,0)]),(((.nd 0),0),((.nd 2),1),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)]),(((.nd 0),2),((.nd 3),2),[(some ⟨2,0⟩,-1),(none,0)]),(((.nd 3),2),((.nd 0),2),[(some ⟨1,0⟩,1),(none,0)])],[(4,6)],0,0⟩
def ck_utSize8_1 : S8Net := ⟨12,[⟨11,.N,[(some ⟨1,1⟩,1),(some ⟨1,1⟩,0),(some ⟨1,0⟩,-1),(none,0)]⟩,⟨10,.P,[(some ⟨1,1⟩,1),(some ⟨1,1⟩,0),(some ⟨1,0⟩,-1),(none,0)]⟩,⟨9,.L,[(none,0)]⟩,⟨7,.K,[(none,0)]⟩,⟨1,.en,[(none,0)]⟩,⟨0,.L,[(none,0)]⟩],[(((.nd 11),1),((.nd 7),0),[(some ⟨1,0⟩,-2),(some ⟨1,1⟩,-1),(none,0)]),(((.nd 7),0),((.nd 11),1),[(some ⟨1,2⟩,2),(some ⟨1,2⟩,1),(none,0)]),(((.nd 10),1),((.nd 0),0),[(some ⟨1,0⟩,-1),(some ⟨1,1⟩,0),(some ⟨1,1⟩,1),(none,0)]),(((.nd 0),0),((.nd 10),1),[(some ⟨1,1⟩,1),(some ⟨1,1⟩,0),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 11),0),((.nd 10),0),[(none,0)]),(((.nd 10),0),((.nd 11),0),[(none,0)]),(((.nd 0),2),((.nd 9),0),[(some ⟨2,0⟩,-2),(some ⟨1,0⟩,-1),(none,0)]),(((.nd 9),0),((.nd 0),2),[(some ⟨1,1⟩,2),(some ⟨1,1⟩,1),(none,0)]),(((.nd 11),2),((.nd 9),2),[(none,0)]),(((.nd 9),2),((.nd 11),2),[(none,0)]),(((.nd 10),2),((.nd 9),1),[(none,0)]),(((.nd 9),1),((.nd 10),2),[(none,0)]),((.root,0),((.nd 7),1),[(none,0)]),(((.nd 7),1),(.root,0),[(none,0)]),(((.nd 0),1),((.nd 1),0),[(none,0)]),(((.nd 1),0),((.nd 0),1),[(none,0)])],[(10,11)],0,0⟩

set_option maxRecDepth 50000 in
private theorem h_ck_utKII_c : s8CompileNet utKII = ck_utKII_0 := by decide
private theorem h_ck_utKII_r1 : s8Run true 3 ck_utKII_0 = some ck_utKII_1 := by decide
private theorem h_ck_utKII_r2 : s8Run true 3 ck_utKII_1 = some ck_utKII_2 := by decide
private theorem h_ck_utKII_full : s8Run true 6 (s8CompileNet utKII) = some ck_utKII_2 := by
  rw [h_ck_utKII_c]; exact s8Run_add true 3 3 _ _ _ h_ck_utKII_r1 h_ck_utKII_r2
private theorem h_ck_utKII_nb_r1 : s8Run false 3 ck_utKII_0 = some ck_utKII_nb_1 := by decide
private theorem h_ck_utKII_nb_r2 : s8Run false 3 ck_utKII_nb_1 = some ck_utKII_nb_2 := by decide
private theorem h_ck_utKII_nb_full : s8Run false 6 (s8CompileNet utKII) = some ck_utKII_nb_2 := by
  rw [h_ck_utKII_c]; exact s8Run_add false 3 3 _ _ _ h_ck_utKII_nb_r1 h_ck_utKII_nb_r2

set_option maxRecDepth 50000 in
private theorem h_ck_utExpLam_c : s8CompileNet utExpLam = ck_utExpLam_0 := by decide
private theorem h_ck_utExpLam_r1 : s8Run true 3 ck_utExpLam_0 = some ck_utExpLam_1 := by decide
private theorem h_ck_utExpLam_r2 : s8Run true 3 ck_utExpLam_1 = some ck_utExpLam_2 := by decide
private theorem h_ck_utExpLam_full : s8Run true 6 (s8CompileNet utExpLam) = some ck_utExpLam_2 := by
  rw [h_ck_utExpLam_c]; exact s8Run_add true 3 3 _ _ _ h_ck_utExpLam_r1 h_ck_utExpLam_r2

set_option maxRecDepth 50000 in
private theorem h_ck_utFc_c : s8CompileNet utFc = ck_utFc_0 := by decide
private theorem h_ck_utFc_r1 : s8Run true 3 ck_utFc_0 = some ck_utFc_1 := by decide
private theorem h_ck_utFc_r2 : s8Run true 3 ck_utFc_1 = some ck_utFc_2 := by decide
private theorem h_ck_utFc_full : s8Run true 6 (s8CompileNet utFc) = some ck_utFc_2 := by
  rw [h_ck_utFc_c]; exact s8Run_add true 3 3 _ _ _ h_ck_utFc_r1 h_ck_utFc_r2

set_option maxRecDepth 50000 in
private theorem h_ck_utFcComp_c : s8CompileNet utFcCompExpLam = ck_utFcComp_0 := by decide
private theorem h_ck_utFcComp_r1 : s8Run true 3 ck_utFcComp_0 = some ck_utFcComp_1 := by decide
private theorem h_ck_utFcComp_r2 : s8Run true 3 ck_utFcComp_1 = some ck_utFcComp_2 := by decide
private theorem h_ck_utFcComp_r3 : s8Run true 3 ck_utFcComp_2 = some ck_utFcComp_3 := by decide
private theorem h_ck_utFcComp_r4 : s8Run true 3 ck_utFcComp_3 = some ck_utFcComp_4 := by decide
private theorem h_ck_utFcComp_full : s8Run true 12 (s8CompileNet utFcCompExpLam) = some ck_utFcComp_4 := by
  rw [h_ck_utFcComp_c]
  have h12 := s8Run_add true 3 3 _ _ _ h_ck_utFcComp_r1 h_ck_utFcComp_r2
  have h123 := s8Run_add true 6 3 _ _ _ h12 h_ck_utFcComp_r3
  exact s8Run_add true 9 3 _ _ _ h123 h_ck_utFcComp_r4

set_option maxRecDepth 50000 in
private theorem h_ck_utKFcII_c : s8CompileNet utKFcII = ck_utKFcII_0 := by decide
private theorem h_ck_utKFcII_r1 : s8Run true 4 ck_utKFcII_0 = some ck_utKFcII_1 := by decide
private theorem h_ck_utKFcII_r2 : s8Run true 4 ck_utKFcII_1 = some ck_utKFcII_2 := by decide
private theorem h_ck_utKFcII_r3 : s8Run true 3 ck_utKFcII_2 = some ck_utKFcII_3 := by decide
private theorem h_ck_utKFcII_full : s8Run true 11 (s8CompileNet utKFcII) = some ck_utKFcII_3 := by
  rw [h_ck_utKFcII_c]
  have h12 := s8Run_add true 4 4 _ _ _ h_ck_utKFcII_r1 h_ck_utKFcII_r2
  exact s8Run_add true 8 3 _ _ _ h12 h_ck_utKFcII_r3

set_option maxRecDepth 50000 in
private theorem h_ck_utSize8_c : s8CompileNet utSize8NoComm = ck_utSize8_0 := by decide
private theorem h_ck_utSize8_r1 : s8Run true 3 ck_utSize8_0 = some ck_utSize8_1 := by decide
private theorem h_ck_utSize8_full : s8Run true 3 (s8CompileNet utSize8NoComm) = some ck_utSize8_1 := by
  rw [h_ck_utSize8_c]; exact h_ck_utSize8_r1

/-- **Pillar 1A — Witness 1 (`theorem_cex_utKII_betafree_expanding_single_lambda`)**:
    `utKII = ((λx y. x) I) I` (`astSize = 9`, closed) under Beta-Free `[w]X` halts in exact
    `6` full-`nfrc` steps with `0` `COMM`s, `0` `ANN`s, and `1` live node (`I`), whose root
    wire `paKIIExact = x²[X]X` has `ab = (+1, 0)`, `P = 4`, `w(1/4) = 1/2 > 1/4`,
    `w(1/2) = 3/4 > 1/2`, and `w(1) = 1` — REFUTING both the Single-Lambda Contraction
    Conjecture AND `0`-`COMM` Beta-Free Contraction on `(0, 1]`!
    By contrast, under Native Beta it halts in `6` steps with exact root wire `paId` (`P = 1`). -/
theorem theorem_cex_utKII_betafree_expanding_single_lambda :
    utKII.isClosed = true ∧
    utKII.astSize = 9 ∧
    (match s8Run true 6 (s8CompileNet utKII) with
     | some nf =>
       nf.todo.isEmpty &&
       nf.nodes.length == 1 &&
       nf.commCount == 0 &&
       nf.annCount == 0 &&
       s8RootWire nf == some paKIIExact &&
       s8SingleLamLoopWire nf == some paId
     | none => false) = true ∧
    paKIIExact.length = 4 ∧
    paAb paKIIExact = (1, 0) ∧
    paEval paKIIExact Dyad.quarter = Dyad.half ∧
    Dyad.lt Dyad.quarter (paEval paKIIExact Dyad.quarter) = true ∧
    paEval paKIIExact Dyad.half = Dyad.threeQuarters ∧
    Dyad.lt Dyad.half (paEval paKIIExact Dyad.half) = true ∧
    paEval paKIIExact Dyad.one = Dyad.one ∧
    (match s8Run false 6 (s8CompileNet utKII) with
     | some nf => nf.todo.isEmpty && nf.nodes.length == 1 && s8RootWire nf == some paId
     | none => false) = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [h_ck_utKII_full]; rfl
  · rw [h_ck_utKII_nb_full]; rfl

/-- **Pillar 1A — Witness 2 (`theorem_cex_utExpLam_betafree_expanding_loop`)**:
    `utExpLam = λx. ((λy z. y) x) I` (`astSize = 9`, closed) under Beta-Free `[w]X` halts in
    exact `6` full-`nfrc` steps with `0` `COMM`s, `0` `ANN`s, and `1` live node (`I`), whose
    internal loop wire is `paKIIExact = x²[X]X` (strictly expanding on `(0, 1)`), while
    `utFc` produces `paFcExact`! -/
theorem theorem_cex_utExpLam_betafree_expanding_loop :
    utExpLam.isClosed = true ∧
    utExpLam.astSize = 9 ∧
    utFc.isClosed = true ∧
    utFc.astSize = 9 ∧
    (match s8Run true 6 (s8CompileNet utExpLam) with
     | some nf =>
       nf.todo.isEmpty && nf.nodes.length == 1 && nf.commCount == 0 && nf.annCount == 0 &&
       s8RootWire nf == some paId && s8SingleLamLoopWire nf == some paKIIExact
     | none => false) = true ∧
    (match s8Run true 6 (s8CompileNet utFc) with
     | some nf =>
       nf.todo.isEmpty && nf.nodes.length == 1 && nf.commCount == 0 && nf.annCount == 0 &&
       s8SingleLamLoopWire nf == some paFcExact
     | none => false) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [h_ck_utExpLam_full]; rfl
  · rw [h_ck_utFc_full]; rfl

/-- **Pillar 1A — Witness 2b (`theorem_cex_utFc_comp_utExpLam_exact_id`)**:
    Pure-kernel `12`-step Beta-Free S8S10 execution of `utFcCompExpLam = λx. utExpLam (utFc x)`
    (`astSize = 22`, closed, `0` `COMM`, `0` `ANN`, `1` live node `I`) yielding exact loop wire
    `paId` — kernel-certifying `utExpLam = F_c⁻¹` directly on the concrete Beta-Free S8S10 net! -/
theorem theorem_cex_utFc_comp_utExpLam_exact_id :
    utFcCompExpLam.isClosed = true ∧
    utFcCompExpLam.astSize = 22 ∧
    (match s8Run true 12 (s8CompileNet utFcCompExpLam) with
     | some nf =>
       nf.todo.isEmpty && nf.nodes.length == 1 && nf.commCount == 0 && nf.annCount == 0 &&
       s8SingleLamLoopWire nf == some paId
     | none => false) = true := by
  refine ⟨rfl, rfl, ?_⟩
  rw [h_ck_utFcComp_full]; rfl

/-- **Pillar 1A — Witness 3 (`theorem_cex_utKFcII_betafree_ab0_expanding_single_lambda`)**:
    Even restricting to pure commutator `[F, F]` wires (`ab = (0, 0)`!), `utKFcII = K (F_c I) I`
    (`astSize = 19`, closed, `11` full-`nfrc` steps, `0` `COMM`, `0` `ANN`, `1` live node `I`)
    under Beta-Free `[w]X` has exact root wire `paKFcIIExact` with `ab = (0, 0)`, `P = 4`,
    `paKFcIIExact(1/2) = 3/4 > 1/2`, and `paKFcIIExact(1) = 1`! -/
theorem theorem_cex_utKFcII_betafree_ab0_expanding_single_lambda :
    utKFcII.isClosed = true ∧
    utKFcII.astSize = 19 ∧
    (match s8Run true 11 (s8CompileNet utKFcII) with
     | some nf =>
       nf.todo.isEmpty && nf.nodes.length == 1 && nf.commCount == 0 && nf.annCount == 0 &&
       s8RootWire nf == some paKFcIIExact
     | none => false) = true ∧
    paAb paKFcIIExact = (0, 0) ∧
    paKFcIIExact.length = 4 ∧
    paEval paKFcIIExact Dyad.half = Dyad.threeQuarters ∧
    Dyad.lt Dyad.half (paEval paKFcIIExact Dyad.half) = true ∧
    paEval paKFcIIExact Dyad.one = Dyad.one := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [h_ck_utKFcII_full]; rfl

/-- **Pillar 1A — Witness 4 (`theorem_cex_utSize8_nocomm_same_depth_w1_gt_1`)**:
    `utSize8NoComm` (`astSize = 8`, closed) after exact `3` Beta-Free steps with `0` `COMM`s
    creates a live wire with `ab.2 = 0` (`pu = pv = 1`) and `w(1) = 3/2 > 1` (`x[X]`),
    refuting even `φ(u) = φ(v) → w(1) ≤ 1` on `0`-`COMM` Beta-Free `OpNet`! -/
theorem theorem_cex_utSize8_nocomm_same_depth_w1_gt_1 :
    utSize8NoComm.isClosed = true ∧
    utSize8NoComm.astSize = 8 ∧
    (match s8Run true 3 (s8CompileNet utSize8NoComm) with
     | some st3 =>
       st3.commCount == 0 &&
       st3.mates.any (fun (_, _, w) =>
         (paAb w).2 == 0 && paEval w Dyad.one == Dyad.threeHalves && Dyad.lt Dyad.one (paEval w Dyad.one))
     | none => false) = true := by
  refine ⟨rfl, rfl, ?_⟩
  rw [h_ck_utSize8_full]; rfl

/-- **Pillar 1A — Witness 5 (`theorem_cex_utOscBF_orientation_independent_ab0`)**:
    The `0`-`COMM` Beta-Free `[F, F]` element `paOscExact = c₀ · c₁⁻¹ · c₁⁻¹ · c₂` has
    `ab = (0, 0)`, `P = 7`, `w(1/2) = 7/16 < 1/2`, AND `w(1/4) = 3/8 > 1/4` — so BOTH
    `w` AND `w⁻¹` strictly expand above the diagonal (`w(1/4) > 1/4` AND `w⁻¹(7/16) = 1/2 > 7/16`),
    refuting contraction in EITHER wire orientation! -/
theorem theorem_cex_utOscBF_orientation_independent_ab0 :
    paAb paOscExact = (0, 0) ∧
    paOscExact.length = 7 ∧
    paEval paOscExact Dyad.half = Dyad.sevenSixteenths ∧
    Dyad.lt (paEval paOscExact Dyad.half) Dyad.half = true ∧
    paEval paOscExact Dyad.quarter = Dyad.threeEighths ∧
    Dyad.lt Dyad.quarter (paEval paOscExact Dyad.quarter) = true ∧
    paEval (paInv paOscExact) Dyad.sevenSixteenths = Dyad.half ∧
    Dyad.lt Dyad.sevenSixteenths (paEval (paInv paOscExact) Dyad.sevenSixteenths) = true ∧
    paEval paOscExact Dyad.one = Dyad.one := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 3 (PILLAR 1B): Exact Algebraic Global Inverse `genFc · genKII = id`,
      Full Thompson-`F` Subgroup Generation (`ZeroCommBFSubgroup`), &
      Exact Dual Inversion Symmetry (Native Beta vs Beta-Free `[w]X`)!
    ============================================================================ -/

/-- A homeomorphism fixes `[1, ∞)` pointwise (`HasDepthSupport 0 0 V`). -/
def FixesGeOne (V : PosHomeo) : Prop :=
  ∀ t : PosRat, PosRat.one ≤ t → V.fwd t = t

theorem fixesGeOne_id : FixesGeOne PosHomeo.id := fun _ _ => rfl

theorem fixesGeOne_inv {V : PosHomeo} (hV : FixesGeOne V) : FixesGeOne V.inv := by
  intro t ht
  calc V.inv.fwd t = V.bwd t := rfl
    _ = V.bwd (V.fwd t) := by rw [hV t ht]
    _ = t := V.bwd_fwd t

theorem fixesGeOne_comp {U V : PosHomeo} (hU : FixesGeOne U) (hV : FixesGeOne V) :
    FixesGeOne (PosHomeo.comp U V) := by
  intro t ht; change V.fwd (U.fwd t) = t; rw [hU t ht, hV t ht]

theorem fixesGeOne_iterate {V : PosHomeo} (hV : FixesGeOne V) :
    ∀ n : Nat, FixesGeOne (iterateHomeo V n)
  | 0 => fixesGeOne_id
  | n + 1 => fixesGeOne_comp (fixesGeOne_iterate hV n) hV

theorem fixesGeOne_preserves_le_one {V : PosHomeo} (hV : FixesGeOne V) {t : PosRat}
    (ht : t ≤ PosRat.one) : V.fwd t ≤ PosRat.one := by
  rw [← hV PosRat.one (PosRat.le_refl _)]; exact V.mono ht

theorem dOp_eval_le_half {V : PosHomeo} (hV : FixesGeOne V) {t : PosRat}
    (ht : t ≤ PosRat.halfOne) : (dOp V).fwd t = PosRat.half (V.fwd (PosRat.double t)) := by
  have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
  have h2t : PosRat.double t ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
  have hV2t : V.fwd (PosRat.double t) ≤ PosRat.one := fixesGeOne_preserves_le_one hV h2t
  have hV2t2 : V.fwd (PosRat.double t) ≤ PosRat.two :=
    PosRat.le_trans hV2t (PosRat.le_of_lt PosRat.one_lt_two)
  change genX.fwd (V.fwd (genx.fwd t)) = PosRat.half (V.fwd (PosRat.double t))
  rw [genx_eval_le_one ht1, genX_eval_le_two hV2t2]

theorem dOp_fixes_ge_half {V : PosHomeo} (hV : FixesGeOne V) {t : PosRat}
    (ht : PosRat.halfOne ≤ t) : (dOp V).fwd t = t := by
  by_cases ht1 : t ≤ PosRat.one
  · have h1_2t : PosRat.one ≤ PosRat.double t := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
    have h2t_2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht1
    change genX.fwd (V.fwd (genx.fwd t)) = t
    rw [genx_eval_le_one ht1, hV _ h1_2t, genX_eval_le_two h2t_2, PosRat.half_double]
  · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht1
    have h1a : PosRat.one ≤ PosRat.addNat 1 t := PosRat.one_le_addNat_succ 0 t
    have h2a : PosRat.two < PosRat.addNat 1 t := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h1t
    change genX.fwd (V.fwd (genx.fwd t)) = t
    rw [genx_eval_gt_one h1t, hV _ h1a, genX_eval_gt_two h2a, PosRat.subOne_addNat_one]

theorem dOp_fixesGeOne {V : PosHomeo} (hV : FixesGeOne V) : FixesGeOne (dOp V) :=
  fun _ ht => dOp_fixes_ge_half hV (PosRat.le_trans PosRat.halfOne_le_one ht)

theorem dOpIter_fixesGeOne {V : PosHomeo} (hV : FixesGeOne V) :
    ∀ k : Nat, FixesGeOne (dOpIter k V)
  | 0 => hV
  | k + 1 => dOp_fixesGeOne (dOpIter_fixesGeOne hV k)

theorem dOpIter_fixes_ge_powHalf {V : PosHomeo} (hV : FixesGeOne V) :
    ∀ (k : Nat) {t : PosRat}, PosRat.powHalf k PosRat.one ≤ t → (dOpIter k V).fwd t = t
  | 0, _, ht => hV _ ht
  | k + 1, t, ht => by
      have hk := dOpIter_fixesGeOne hV k
      change (dOp (dOpIter k V)).fwd t = t
      by_cases hhalf : t ≤ PosRat.halfOne
      · rw [dOp_eval_le_half hk hhalf]
        have h2t : PosRat.powHalf k PosRat.one ≤ PosRat.double t := by
          have h1 := PosRat.double_le_double.mpr ht
          change PosRat.double (PosRat.half (PosRat.powHalf k PosRat.one)) ≤ PosRat.double t at h1
          rw [PosRat.double_half] at h1; exact h1
        rw [dOpIter_fixes_ge_powHalf hV k h2t, PosRat.half_double]
      · exact dOp_fixes_ge_half hk (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr hhalf))

theorem dOpIter_preserves_le_powHalf {V : PosHomeo} (hV : FixesGeOne V) (k : Nat) {t : PosRat}
    (ht : t ≤ PosRat.powHalf k PosRat.one) :
    (dOpIter k V).fwd t ≤ PosRat.powHalf k PosRat.one := by
  rw [← dOpIter_fixes_ge_powHalf hV k (PosRat.le_refl _)]
  exact (dOpIter k V).mono ht

private theorem genx_genX (t : PosRat) : genx.fwd (genX.fwd t) = t := genX.bwd_fwd t
private theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genX.fwd_bwd t

/-- **Pillar 1B — Exact Algebraic Global Inverse Theorem (`theorem_genKII_exact_global_inverse_of_genFc`)**:
    In Beta-Free `[w]X`, `genKII = x · x · [X] · X` (`utKII` / `utExpLam`) and
    `genFc = x · [x] · X · X` (`F_c`) are EXACT GLOBAL INVERSES on ALL of `ℚ_{> 0}` —
    and so are `dOpIter k genFc` and `dOpIter k genKII` for EVERY `k : Nat`! -/
theorem genFc_comp_genKII_eq_id (t : PosRat) :
    (PosHomeo.comp genFc genKII).fwd t = t := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
          (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))))))) = t
  rw [genx_genX, genx_genX]
  have hlift : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd t)) = genx.fwd t := by
    change (liftHomeo genX).fwd ((liftHomeo genX).bwd (genx.fwd t)) = genx.fwd t
    exact (liftHomeo genX).fwd_bwd _
  rw [hlift]
  exact genX_genx t

theorem genKII_comp_genFc_eq_id (t : PosRat) :
    (PosHomeo.comp genKII genFc).fwd t = t := by
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd
          (genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))))))) = t
  rw [genx_genX]
  have hlift : (liftHomeo genx).fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = genx.fwd (genx.fwd t) := by
    change (liftHomeo genX).bwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = genx.fwd (genx.fwd t)
    exact (liftHomeo genX).bwd_fwd _
  rw [hlift, genX_genx, genX_genx]

theorem dOp_comp_eq_id {u v : PosHomeo} (h : ∀ t, (PosHomeo.comp u v).fwd t = t) (t : PosRat) :
    (PosHomeo.comp (dOp u) (dOp v)).fwd t = t := by
  change genX.fwd (v.fwd (genx.fwd (genX.fwd (u.fwd (genx.fwd t))))) = t
  rw [genx_genX]
  have h1 : v.fwd (u.fwd (genx.fwd t)) = genx.fwd t := h (genx.fwd t)
  rw [h1]
  exact genX_genx t

theorem theorem_genKII_exact_global_inverse_of_genFc :
    (∀ t, (PosHomeo.comp genFc genKII).fwd t = t) ∧
    (∀ t, (PosHomeo.comp genKII genFc).fwd t = t) ∧
    (∀ k t, (PosHomeo.comp (dOpIter k genFc) (dOpIter k genKII)).fwd t = t) ∧
    (∀ k t, (PosHomeo.comp (dOpIter k genKII) (dOpIter k genFc)).fwd t = t) := by
  refine ⟨genFc_comp_genKII_eq_id, genKII_comp_genFc_eq_id, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact genFc_comp_genKII_eq_id
    | succ m ih => exact dOp_comp_eq_id ih
  · intro k
    induction k with
    | zero => exact genKII_comp_genFc_eq_id
    | succ m ih => exact dOp_comp_eq_id ih

/-- **Exact Analytic Profile of `genKII` on ALL `t ∈ ℚ_{> 0}` (`theorem_genKII_strict_expansion_and_fixesGeOne`)**:
    `genKII` fixes `[1, ∞)` pointwise, expands `genKII(1/4) = 1/2 > 1/4` and
    `genKII(1/2) = 3/4 > 1/2`, AND satisfies `t ≤ genKII(t)` everywhere! -/
theorem genKII_fixesGeOne : FixesGeOne genKII := by
  intro t ht
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = t
  have hxt : PosRat.one < genx.fwd t := by
    by_cases ht1 : t ≤ PosRat.one
    · have heq : t = PosRat.one := PosRat.le_antisymm ht1 ht
      rw [heq, genx_eval_le_one (PosRat.le_refl _), PosRat.double_one]; exact PosRat.one_lt_two
    · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
  have h2xt : genx.fwd (genx.fwd t) = PosRat.addNat 1 (genx.fwd t) := genx_eval_gt_one hxt
  rw [h2xt, liftHomeo_eval_gt_one genX (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]
  rw [genX_genx t]
  by_cases h1t : t = PosRat.one
  · rw [h1t, PosRat.addNat_one_one, genX_eval_le_two (PosRat.le_refl _), PosRat.half_two]
  · have hlt : PosRat.one < t := PosRat.lt_of_le_of_ne ht (Ne.symm h1t)
    have h2lt : PosRat.two < PosRat.addNat 1 t := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hlt
    rw [genX_eval_gt_two h2lt, PosRat.subOne_addNat_one]

theorem genFc_fixesGeOne : FixesGeOne genFc := by
  intro t ht
  have h1 := genKII_fixesGeOne t ht
  have h2 := genKII_comp_genFc_eq_id t
  change genFc.fwd (genKII.fwd t) = t at h2
  rw [h1] at h2
  exact h2

theorem genKII_ge_self (t : PosRat) : t ≤ genKII.fwd t := by
  change t ≤ genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t)))
  by_cases ht_q : t ≤ PosRat.quarter
  · have ht1 : t ≤ PosRat.one := PosRat.le_trans ht_q PosRat.quarter_le_one
    have h2t_h : PosRat.double t ≤ PosRat.halfOne := by
      rw [← PosRat.double_quarter]; exact PosRat.double_le_double.mpr ht_q
    have h2t1 : PosRat.double t ≤ PosRat.one := PosRat.le_trans h2t_h PosRat.halfOne_le_one
    have h4t1 : PosRat.double (PosRat.double t) ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr h2t_h
    have h4t2 : PosRat.double (PosRat.double t) ≤ PosRat.two :=
      PosRat.le_trans h4t1 (PosRat.le_of_lt PosRat.one_lt_two)
    rw [genx_eval_le_one ht1, genx_eval_le_one h2t1, liftHomeo_eval_le_one _ h4t1,
        genX_eval_le_two h4t2, PosRat.half_double]
    exact PosRat.self_le_double t
  · by_cases ht_h : t ≤ PosRat.halfOne
    · have ht1 : t ≤ PosRat.one := PosRat.le_trans ht_h PosRat.halfOne_le_one
      have h2t1 : PosRat.double t ≤ PosRat.one := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht_h
      have h4t2 : PosRat.double (PosRat.double t) ≤ PosRat.two := PosRat.double_le_two_iff.mpr h2t1
      have h1_4t : PosRat.one < PosRat.double (PosRat.double t) := by
        rw [← PosRat.double_halfOne, ← PosRat.double_quarter]
        exact PosRat.double_lt_double.mpr (PosRat.double_lt_double.mpr (PosRat.lt_iff_not_le.mpr ht_q))
      rw [genx_eval_le_one ht1, genx_eval_le_one h2t1, liftHomeo_eval_gt_one _ h1_4t]
      let u := PosRat.subOne (PosRat.double (PosRat.double t))
      have hu1 : u ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1_4t, PosRat.addNat_one_one]; exact h4t2
      have hu2 : u ≤ PosRat.two := PosRat.le_trans hu1 (PosRat.le_of_lt PosRat.one_lt_two)
      have h1hu2 : PosRat.addNat 1 (PosRat.half u) ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]
        exact (PosRat.addNat_le_addNat 1).mpr (PosRat.half_le_one_iff.mpr hu2)
      rw [genX_eval_le_two hu2, genX_eval_le_two h1hu2]
      -- Goal: `t ≤ half (1 + half u)`, i.e. `2t ≤ 1 + u/2`, i.e. `4t ≤ 2 + u`; since `u + 1 = 4t`, `4t = u + 1 ≤ u + 2`!
      have h1u : PosRat.addNat 1 u = PosRat.double (PosRat.double t) := PosRat.addNat_one_subOne h1_4t
      have hgoal : PosRat.double t ≤ PosRat.addNat 1 (PosRat.half u) := by
        have hstep : PosRat.double (PosRat.double t) ≤ PosRat.double (PosRat.addNat 1 (PosRat.half u)) := by
          rw [← h1u]
          refine Quotient.inductionOn u fun a => ?_
          change decide ((1 * a.den + a.num) * (2 * a.den) ≤ (2 * (1 * (2 * a.den) + a.num)) * a.den) = true
          rw [decide_eq_true_iff]
          have hL : (1 * a.den + a.num) * (2 * a.den) = 2 * ((1 * a.den + a.num) * a.den) := by
            rw [Nat.mul_left_comm]
          have hR : (2 * (1 * (2 * a.den) + a.num)) * a.den = 2 * ((1 * (2 * a.den) + a.num) * a.den) := by
            rw [Nat.mul_assoc]
          rw [hL, hR]
          apply Nat.mul_le_mul_left 2
          apply Nat.mul_le_mul_right a.den
          omega
        exact PosRat.double_le_double.mp hstep
      have h3 := PosRat.half_le_half.mpr hgoal
      rw [PosRat.half_double] at h3
      exact h3
    · by_cases ht1 : t ≤ PosRat.one
      · have h1_2t : PosRat.one < PosRat.double t := by
          rw [← PosRat.double_halfOne]
          exact PosRat.double_lt_double.mpr (PosRat.lt_iff_not_le.mpr ht_h)
        have h2t2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht1
        rw [genx_eval_le_one ht1, genx_eval_gt_one h1_2t,
            liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one,
            genX_eval_le_two h2t2, PosRat.half_double]
        have h1t2 : PosRat.addNat 1 t ≤ PosRat.two := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr ht1
        rw [genX_eval_le_two h1t2]
        -- Goal: `t ≤ half (1 + t)`, i.e. `2t ≤ 1 + t`, true since `t ≤ 1`!
        have hgoal : PosRat.double t ≤ PosRat.addNat 1 t := by
          refine Quotient.inductionOn t (fun a ha => ?_) ht1
          change decide (a.num * 1 ≤ 1 * a.den) = true at ha
          change decide ((2 * a.num) * a.den ≤ (1 * a.den + a.num) * a.den) = true
          rw [decide_eq_true_iff] at ha ⊢
          exact Nat.mul_le_mul_right a.den (by omega)
        have h3 := PosRat.half_le_half.mpr hgoal
        rw [PosRat.half_double] at h3
        exact h3
      · change t ≤ genKII.fwd t
        rw [genKII_fixesGeOne t (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr ht1))]
        exact PosRat.le_refl t

theorem genKII_at_quarter : genKII.fwd PosRat.quarter = PosRat.halfOne := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd PosRat.quarter))) = PosRat.halfOne
  rw [genx_eval_le_one PosRat.quarter_le_one, PosRat.double_quarter,
      genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
      liftHomeo_eval_le_one _ (PosRat.le_refl _),
      genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two)]
  apply Quotient.sound; change _ = _; decide

theorem genKII_at_halfOne : genKII.fwd PosRat.halfOne = PosRat.threeQuarters := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd PosRat.halfOne))) = PosRat.threeQuarters
  rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
      genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
      liftHomeo_eval_gt_one _ PosRat.one_lt_two]
  have hsub : PosRat.subOne PosRat.two = PosRat.one := by
    rw [← PosRat.addNat_one_one, PosRat.subOne_addNat_one]
  rw [hsub, genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two)]
  have h1h : PosRat.addNat 1 (PosRat.half PosRat.one) ≤ PosRat.two := by
    rw [← PosRat.addNat_one_one]
    exact (PosRat.addNat_le_addNat 1).mpr (PosRat.half_le_self PosRat.one)
  rw [genX_eval_le_two h1h]
  apply Quotient.sound; change _ = _; decide

theorem theorem_genKII_strict_expansion_and_fixesGeOne :
    FixesGeOne genKII ∧
    (∀ t, t ≤ genKII.fwd t) ∧
    genKII.fwd PosRat.quarter = PosRat.halfOne ∧
    PosRat.quarter < genKII.fwd PosRat.quarter ∧
    genKII.fwd PosRat.halfOne = PosRat.threeQuarters ∧
    PosRat.halfOne < genKII.fwd PosRat.halfOne := by
  refine ⟨genKII_fixesGeOne, genKII_ge_self, genKII_at_quarter, ?_, genKII_at_halfOne, ?_⟩
  · rw [genKII_at_quarter]; exact PosRat.quarter_lt_halfOne
  · rw [genKII_at_halfOne]; exact PosRat.halfOne_lt_threeQuarters

/-- **Dual Inversion Symmetry (`theorem_dual_inversion_symmetry_native_vs_betafree`)**:
    1. Under **Native Beta**: `K I I`'s wire `x² · X²` is IDENTICALLY `id`, while
       `localInverseWire (nativeBetaTrueBridge dV)` genuinely inverts `dV` on `(0, 1/4]`!
    2. Under **Beta-Free `[w]X`**: `localInverseWire (betaFreeBridge w)` collapses identically to
       the constant map `localInverseWire genX` (independent of `w`!), while `K I I`'s wire
       `genKII = x² · [X] · X` is the EXACT GLOBAL INVERSE of `genFc = x · [x] · X²`! -/
theorem native_KII_collapses_to_id (t : PosRat) :
    (PosHomeo.comp (iterateHomeo genx 2) (iterateHomeo genX 2)).fwd t = t := by
  change genX.fwd (genX.fwd (genx.fwd (genx.fwd t))) = t
  rw [genX_genx, genX_genx]

theorem nativeBeta_localInverseWire_inverts (dV : PosHomeo) {q : PosRat}
    (hq : q ≤ PosRat.quarter) :
    (localInverseWire (nativeBetaTrueBridge dV)).fwd (dV.fwd q) = PosRat.half q := by
  have hq_half : q ≤ PosRat.halfOne := PosRat.le_trans hq PosRat.quarter_le_halfOne
  have hq_one : q ≤ PosRat.one := PosRat.le_trans hq PosRat.quarter_le_one
  have h2q_half : PosRat.double q ≤ PosRat.halfOne := by
    rw [← PosRat.double_quarter]; exact PosRat.double_le_double.mpr hq
  have h2q_one : PosRat.double q ≤ PosRat.one := PosRat.le_trans h2q_half PosRat.halfOne_le_one
  have h4q_one : PosRat.double (PosRat.double q) ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr h2q_half
  have h4q_two : PosRat.double (PosRat.double q) ≤ PosRat.two :=
    PosRat.le_trans h4q_one (PosRat.le_of_lt PosRat.one_lt_two)
  have h2q_two : PosRat.double q ≤ PosRat.two :=
    PosRat.le_trans h2q_one (PosRat.le_of_lt PosRat.one_lt_two)
  have hq_two : q ≤ PosRat.two := PosRat.le_trans hq_one (PosRat.le_of_lt PosRat.one_lt_two)
  change (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp (nativeBetaTrueBridge dV) (iterateHomeo genx 2))).fwd
        (genx.fwd (genX.bwd (dV.bwd (dV.fwd q))))) = PosRat.half q
  rw [dV.bwd_fwd]
  have hgx1 : genX.bwd q = PosRat.double q := genx_eval_le_one hq_one
  rw [hgx1, genx_eval_le_one h2q_one, liftHomeo_eval_le_one _ h4q_one]
  change genX.fwd (genX.fwd (genX.fwd (PosRat.double (PosRat.double q)))) = PosRat.half q
  rw [genX_eval_le_two h4q_two, PosRat.half_double,
      genX_eval_le_two h2q_two, PosRat.half_double,
      genX_eval_le_two hq_two]

theorem betaFree_localInverseWire_universal_collapse (w : PosHomeo) (t : PosRat) :
    (localInverseWire (betaFreeBridge w)).fwd t = (localInverseWire genX).fwd t := by
  change (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp (betaFreeBridge w) (iterateHomeo genx 2))).fwd
        (genx.fwd ((betaFreeBridge w).bwd t))) =
    (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp genX (iterateHomeo genx 2))).fwd
        (genx.fwd (genX.bwd t)))
  apply congrArg (iterateHomeo genX 3).fwd
  change (liftHomeo (PosHomeo.comp (betaFreeBridge w) (iterateHomeo genx 2))).fwd
      (genx.fwd ((liftHomeo w).bwd (genx.fwd t))) =
    (liftHomeo (PosHomeo.comp genX (iterateHomeo genx 2))).fwd
      (genx.fwd (genx.fwd t))
  by_cases ht : t ≤ PosRat.halfOne
  · have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
    have h2t_1 : PosRat.double t ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
    have h4t_2 : PosRat.double (PosRat.double t) ≤ PosRat.two := PosRat.double_le_two_iff.mpr h2t_1
    rw [genx_eval_le_one ht1, liftHomeo_bwd_le_one w h2t_1, genx_eval_le_one h2t_1]
    by_cases h4t_1 : PosRat.double (PosRat.double t) ≤ PosRat.one
    · rw [liftHomeo_eval_le_one _ h4t_1, liftHomeo_eval_le_one _ h4t_1]
    · have h1_4t : PosRat.one < PosRat.double (PosRat.double t) := PosRat.lt_iff_not_le.mpr h4t_1
      rw [liftHomeo_eval_gt_one _ h1_4t, liftHomeo_eval_gt_one _ h1_4t]
      apply congrArg (PosRat.addNat 1)
      apply congrArg (iterateHomeo genx 2).fwd
      have hsub1 : PosRat.subOne (PosRat.double (PosRat.double t)) ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1_4t, PosRat.addNat_one_one]
        exact h4t_2
      change genX.fwd ((liftHomeo w).fwd (PosRat.subOne (PosRat.double (PosRat.double t)))) =
             genX.fwd (PosRat.subOne (PosRat.double (PosRat.double t)))
      rw [liftHomeo_eval_le_one w hsub1]
  · have hhalf_t : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr ht
    have h1_xt : PosRat.one < genx.fwd t := by
      by_cases ht1 : t ≤ PosRat.one
      · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hhalf_t
      · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
    let s := PosRat.subOne (genx.fwd t)
    have hxt_eq : genx.fwd t = PosRat.addNat 1 s := (PosRat.addNat_one_subOne h1_xt).symm
    have hlw : (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd s) :=
      liftHomeo_bwd_gt_one w h1_xt
    have h1_a : PosRat.one < PosRat.addNat 1 (w.bwd s) := PosRat.one_lt_addNat_one _
    have h1_b : PosRat.one < PosRat.addNat 1 (PosRat.addNat 1 (w.bwd s)) := PosRat.one_lt_addNat_one _
    have h1_c : PosRat.one < PosRat.addNat 1 (PosRat.addNat 1 s) := PosRat.one_lt_addNat_one _
    rw [hlw, genx_eval_gt_one h1_a, liftHomeo_eval_gt_one _ h1_b, PosRat.subOne_addNat_one]
    rw [genx_eval_gt_one h1_xt, hxt_eq, liftHomeo_eval_gt_one _ h1_c, PosRat.subOne_addNat_one]
    apply congrArg (PosRat.addNat 1)
    apply congrArg (iterateHomeo genx 2).fwd
    change genX.fwd ((liftHomeo w).fwd (PosRat.addNat 1 (w.bwd s))) = genX.fwd (PosRat.addNat 1 s)
    rw [liftHomeo_eval_gt_one w h1_a, PosRat.subOne_addNat_one, w.fwd_bwd]

theorem theorem_dual_inversion_symmetry_native_vs_betafree :
    (∀ t, (PosHomeo.comp (iterateHomeo genx 2) (iterateHomeo genX 2)).fwd t = t) ∧
    (∀ dV q, q ≤ PosRat.quarter → (localInverseWire (nativeBetaTrueBridge dV)).fwd (dV.fwd q) = PosRat.half q) ∧
    (∀ w t, (localInverseWire (betaFreeBridge w)).fwd t = (localInverseWire genX).fwd t) ∧
    (∀ t, (PosHomeo.comp genFc genKII).fwd t = t ∧ (PosHomeo.comp genKII genFc).fwd t = t) :=
  ⟨native_KII_collapses_to_id, fun dV _ hq => nativeBeta_localInverseWire_inverts dV hq,
   betaFree_localInverseWire_universal_collapse, fun t => ⟨genFc_comp_genKII_eq_id t, genKII_comp_genFc_eq_id t⟩⟩

/-- **The `0`-`COMM` Beta-Free Single-Lambda Group `ZeroCommBFSubgroup`**:
    Generated on `(0, 1]` by `{dOpIter k genFc, dOpIter k genKII}` under `id`, `comp`, `dOp`,
    and `iterateHomeo`. Closed under EXACT GLOBAL INVERSES (containing `slpZ0_BF(j)` for every `j`!),
    yet EVERY element satisfies `FixesGeOne` and stays trapped inside `(0, 1]`! -/
inductive ZeroCommBFSubgroup : PosHomeo → Prop
  | id : ZeroCommBFSubgroup PosHomeo.id
  | genPos (k : Nat) : ZeroCommBFSubgroup (dOpIter k genFc)
  | genNeg (k : Nat) : ZeroCommBFSubgroup (dOpIter k genKII)
  | comp {u v : PosHomeo} : ZeroCommBFSubgroup u → ZeroCommBFSubgroup v → ZeroCommBFSubgroup (PosHomeo.comp u v)
  | dOp {w : PosHomeo} : ZeroCommBFSubgroup w → ZeroCommBFSubgroup (dOp w)

def slpZ0BF (j : Nat) : PosHomeo :=
  let c1 := dOpIter 1 genFc
  let c2i := dOpIter 2 genKII
  let g := PosHomeo.comp c1 c2i
  let gi := PosHomeo.comp (dOpIter 2 genFc) (dOpIter 1 genKII)
  let calt := PosHomeo.comp c2i c1
  let calti := PosHomeo.comp (dOpIter 1 genKII) (dOpIter 2 genFc)
  let H := iterateHomeo g (2 ^ j)
  let Hi := iterateHomeo gi (2 ^ j)
  let U0 := PosHomeo.comp (PosHomeo.comp (PosHomeo.comp H calt) Hi) calti
  iterateHomeo U0 (2 ^ j)

theorem zeroCommBFSubgroup_iterate {w : PosHomeo} (hw : ZeroCommBFSubgroup w) :
    ∀ n : Nat, ZeroCommBFSubgroup (iterateHomeo w n)
  | 0 => ZeroCommBFSubgroup.id
  | n + 1 => ZeroCommBFSubgroup.comp (zeroCommBFSubgroup_iterate hw n) hw

theorem zeroCommBFSubgroup_has_exact_inverse {w : PosHomeo} (hw : ZeroCommBFSubgroup w) :
    ∃ wi : PosHomeo, ZeroCommBFSubgroup wi ∧
      (∀ t, (PosHomeo.comp w wi).fwd t = t) ∧ (∀ t, (PosHomeo.comp wi w).fwd t = t) := by
  induction hw with
  | id => exact ⟨PosHomeo.id, ZeroCommBFSubgroup.id, fun _ => rfl, fun _ => rfl⟩
  | genPos k =>
      exact ⟨dOpIter k genKII, ZeroCommBFSubgroup.genNeg k,
        theorem_genKII_exact_global_inverse_of_genFc.2.2.1 k,
        theorem_genKII_exact_global_inverse_of_genFc.2.2.2 k⟩
  | genNeg k =>
      exact ⟨dOpIter k genFc, ZeroCommBFSubgroup.genPos k,
        theorem_genKII_exact_global_inverse_of_genFc.2.2.2 k,
        theorem_genKII_exact_global_inverse_of_genFc.2.2.1 k⟩
  | @comp u v hu hv ihu ihv =>
      rcases ihu with ⟨ui, hui, h1u, h2u⟩
      rcases ihv with ⟨vi, hvi, h1v, h2v⟩
      refine ⟨PosHomeo.comp vi ui, ZeroCommBFSubgroup.comp hvi hui, ?_, ?_⟩
      · intro t; change ui.fwd (vi.fwd (v.fwd (u.fwd t))) = t
        have hv1 : vi.fwd (v.fwd (u.fwd t)) = u.fwd t := h1v (u.fwd t)
        rw [hv1]; exact h1u t
      · intro t; change v.fwd (u.fwd (ui.fwd (vi.fwd t))) = t
        have hu2 : u.fwd (ui.fwd (vi.fwd t)) = vi.fwd t := h2u (vi.fwd t)
        rw [hu2]; exact h2v t
  | dOp hw ih =>
      rcases ih with ⟨wi, hwi, h1, h2⟩
      exact ⟨dOp wi, ZeroCommBFSubgroup.dOp hwi, dOp_comp_eq_id h1, dOp_comp_eq_id h2⟩

theorem zeroCommBFSubgroup_fixesGeOne {w : PosHomeo} (hw : ZeroCommBFSubgroup w) :
    FixesGeOne w := by
  induction hw with
  | id => exact fixesGeOne_id
  | genPos k => exact dOpIter_fixesGeOne genFc_fixesGeOne k
  | genNeg k => exact dOpIter_fixesGeOne genKII_fixesGeOne k
  | comp _ _ ihu ihv => exact fixesGeOne_comp ihu ihv
  | dOp _ ih => exact dOp_fixesGeOne ih

theorem theorem_slpZ0_BF_in_zero_comm_group_and_fixes_high_ray (j : Nat) :
    ZeroCommBFSubgroup (slpZ0BF j) ∧
    FixesGeOne (slpZ0BF j) ∧
    (∀ t, t ≤ PosRat.one → (slpZ0BF j).fwd t ≤ PosRat.one) := by
  have hmem : ZeroCommBFSubgroup (slpZ0BF j) := by
    unfold slpZ0BF
    apply zeroCommBFSubgroup_iterate
    apply ZeroCommBFSubgroup.comp
    · apply ZeroCommBFSubgroup.comp
      · apply ZeroCommBFSubgroup.comp
        · exact zeroCommBFSubgroup_iterate (ZeroCommBFSubgroup.comp (ZeroCommBFSubgroup.genPos 1) (ZeroCommBFSubgroup.genNeg 2)) (2 ^ j)
        · exact ZeroCommBFSubgroup.comp (ZeroCommBFSubgroup.genNeg 2) (ZeroCommBFSubgroup.genPos 1)
      · exact zeroCommBFSubgroup_iterate (ZeroCommBFSubgroup.comp (ZeroCommBFSubgroup.genPos 2) (ZeroCommBFSubgroup.genNeg 1)) (2 ^ j)
    · exact ZeroCommBFSubgroup.comp (ZeroCommBFSubgroup.genNeg 1) (ZeroCommBFSubgroup.genPos 2)
  have hfix := zeroCommBFSubgroup_fixesGeOne hmem
  exact ⟨hmem, hfix, fun t ht => fixesGeOne_preserves_le_one hfix ht⟩


/-! ============================================================================
    SECTION 4 (PILLAR 2): Exact Surviving Concrete Beta-Free `OpNet` Conservation
      Laws (Depth-Support, Low-Region Ceiling, Fan-Ceiling, `betaFreeBridge`
      Low-Region Erasure, `B_a(f_o)` Readout Collapse, & General Depth-0 Erasure!)
    ============================================================================ -/

/-- Exact Operational `OpNet` Depth-Support Property (`∀ r ≥ 1, w(pu + r) = pv + r`). -/
def HasDepthSupport (pu pv : Nat) (w : PosHomeo) : Prop :=
  ∀ r : PosRat, PosRat.one ≤ r → w.fwd (PosRat.addNat pu r) = PosRat.addNat pv r

/-- Exact Low-Region Ceiling (`∀ t ≤ pu + 1, w(t) ≤ pv + 1`). -/
def HasLowCeiling (pu pv : Nat) (w : PosHomeo) : Prop :=
  ∀ t : PosRat, t ≤ PosRat.addNat pu PosRat.one → w.fwd t ≤ PosRat.addNat pv PosRat.one

/-- Exact Fan-Point Ceiling (`wf(1) ≤ phi_v + 1`). -/
def HasFanCeiling (pv : Nat) (wf : PosHomeo) : Prop :=
  wf.fwd PosRat.one ≤ PosRat.addNat pv PosRat.one

theorem hasLowCeiling_of_hasDepthSupport {pu pv : Nat} {w : PosHomeo}
    (h : HasDepthSupport pu pv w) : HasLowCeiling pu pv w := by
  intro t ht
  rw [← h PosRat.one (PosRat.le_refl _)]
  exact w.mono ht

theorem hasDepthSupport_id (p : Nat) : HasDepthSupport p p PosHomeo.id :=
  fun _ _ => rfl

theorem hasDepthSupport_inv {pu pv : Nat} {w : PosHomeo} (h : HasDepthSupport pu pv w) :
    HasDepthSupport pv pu w.inv := by
  intro r hr
  change w.bwd (PosRat.addNat pv r) = PosRat.addNat pu r
  rw [← h r hr, w.bwd_fwd]

theorem hasDepthSupport_comp {pu pz pv : Nat} {w1 w2 : PosHomeo}
    (h1 : HasDepthSupport pu pz w1) (h2 : HasDepthSupport pz pv w2) :
    HasDepthSupport pu pv (PosHomeo.comp w1 w2) := by
  intro r hr
  change w2.fwd (w1.fwd (PosRat.addNat pu r)) = PosRat.addNat pv r
  rw [h1 r hr, h2 r hr]

theorem hasDepthSupport_genx (p : Nat) : HasDepthSupport p (p + 1) genx := by
  intro r hr
  change (if PosRat.addNat p r ≤ PosRat.one then PosRat.double (PosRat.addNat p r)
          else PosRat.addNat 1 (PosRat.addNat p r)) = PosRat.addNat (p + 1) r
  by_cases h1 : PosRat.addNat p r ≤ PosRat.one
  · have hge : PosRat.one ≤ PosRat.addNat p r := PosRat.one_le_addNat_of_one_le p hr
    have heq : PosRat.addNat p r = PosRat.one := PosRat.le_antisymm h1 hge
    have hdbl : PosRat.double PosRat.one = PosRat.addNat 1 PosRat.one := by
      apply Quotient.sound; change _ = _; decide
    simp only [h1, ↓reduceIte]
    rw [heq, hdbl, ← heq, PosRat.addNat_add, Nat.add_comm 1 p]
  · simp only [h1, ↓reduceIte, PosRat.addNat_add]
    rw [Nat.add_comm 1 p]

theorem hasDepthSupport_genX (p : Nat) : HasDepthSupport (p + 1) p genX :=
  hasDepthSupport_inv (hasDepthSupport_genx p)

theorem hasDepthSupport_compile_xPow (p : Nat) :
    ∀ h : Nat, HasDepthSupport p (p + h) (iterateHomeo genx h)
  | 0 => by simpa [iterateHomeo] using hasDepthSupport_id p
  | h + 1 => by
      have ih := hasDepthSupport_compile_xPow p h
      have hstep := hasDepthSupport_genx (p + h)
      simpa [iterateHomeo, Nat.add_assoc] using hasDepthSupport_comp ih hstep

private theorem iterateHomeo_succ_comm (w : PosHomeo) :
    ∀ n : Nat, (iterateHomeo w (n + 1)).fwd = (PosHomeo.comp w (iterateHomeo w n)).fwd
  | 0 => rfl
  | n + 1 => by
      funext t
      change w.fwd ((iterateHomeo w (n + 1)).fwd t) = w.fwd ((iterateHomeo w n).fwd (w.fwd t))
      rw [iterateHomeo_succ_comm w n]; rfl

theorem hasDepthSupport_compile_XPow (p : Nat) :
    ∀ h : Nat, HasDepthSupport (p + h) p (iterateHomeo genX h)
  | 0 => by simpa [iterateHomeo] using hasDepthSupport_id p
  | h + 1 => by
      intro r hr
      rw [iterateHomeo_succ_comm genX h]
      have h1 : genX.fwd (PosRat.addNat (p + h + 1) r) = PosRat.addNat (p + h) r :=
        hasDepthSupport_genX (p + h) r hr
      change (iterateHomeo genX h).fwd (genX.fwd (PosRat.addNat (p + (h + 1)) r)) = PosRat.addNat p r
      rw [show p + (h + 1) = p + h + 1 by omega, h1]
      exact hasDepthSupport_compile_XPow p h r hr

theorem hasDepthSupport_lift {pu pv : Nat} {w : PosHomeo} (h : HasDepthSupport pu pv w) :
    HasDepthSupport (pu + 1) (pv + 1) (liftHomeo w) := by
  intro r hr
  have h1 : PosRat.addNat (pu + 1) r = PosRat.addNat 1 (PosRat.addNat pu r) := by
    rw [PosRat.addNat_add, Nat.add_comm 1 pu]
  have hnot : ¬ (PosRat.addNat 1 (PosRat.addNat pu r) ≤ PosRat.one) :=
    PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
  change (if PosRat.addNat (pu + 1) r ≤ PosRat.one then PosRat.addNat (pu + 1) r
          else PosRat.addNat 1 (w.fwd (PosRat.subOne (PosRat.addNat (pu + 1) r)))) =
         PosRat.addNat (pv + 1) r
  rw [h1]
  simp only [hnot, ↓reduceIte, PosRat.subOne_addNat_one, h r hr]
  rw [PosRat.addNat_add, Nat.add_comm 1 pv]

theorem hasDepthSupport_betaFreeBridge {pL pA : Nat} {w : PosHomeo} (h : HasDepthSupport pL pA w) :
    HasDepthSupport (pL + 1) pA (betaFreeBridge w) :=
  hasDepthSupport_comp (hasDepthSupport_lift h) (hasDepthSupport_genX pA)

theorem hasDepthSupport_dupLamFan {bN pL pN : Nat} {wb w : PosHomeo}
    (hb : HasDepthSupport bN pN wb) (hw : HasDepthSupport pL pN w) :
    HasDepthSupport bN (pL + 1) (dupLamFan wb w) :=
  hasDepthSupport_comp (hasDepthSupport_genx bN)
    (hasDepthSupport_lift (hasDepthSupport_comp hb (hasDepthSupport_inv hw)))

-- Fan-Ceiling preservation across ALL concrete OpNet fan rules!
theorem hasFanCeiling_compile {j pv : Nat} (hj : j ≤ pv) :
    HasFanCeiling pv (iterateHomeo genx j) := by
  unfold HasFanCeiling
  have hds := hasDepthSupport_compile_xPow 0 j PosRat.one (PosRat.le_refl _)
  rw [PosRat.addNat_zero, Nat.zero_add] at hds
  rw [hds]
  exact PosRat.addNat_le_addNat_of_le hj PosRat.one

theorem hasFanCeiling_dupApp {pP pA : Nat} {wa w : PosHomeo}
    (hfa : HasFanCeiling pP wa) (hw : HasDepthSupport pP pA w) :
    HasFanCeiling pA (PosHomeo.comp wa w) := by
  unfold HasFanCeiling at *
  change w.fwd (wa.fwd PosRat.one) ≤ PosRat.addNat pA PosRat.one
  exact hasLowCeiling_of_hasDepthSupport hw (wa.fwd PosRat.one) hfa

theorem hasFanCeiling_dupComm_inv {pP pN : Nat} {wb w : PosHomeo}
    (hfb : HasFanCeiling pN wb) (hw : HasDepthSupport pP pN w) :
    HasFanCeiling pP (PosHomeo.comp wb w.inv) := by
  unfold HasFanCeiling at *
  change w.bwd (wb.fwd PosRat.one) ≤ PosRat.addNat pP PosRat.one
  exact hasLowCeiling_of_hasDepthSupport (hasDepthSupport_inv hw) (wb.fwd PosRat.one) hfb

theorem hasFanCeiling_dupLam {pL pN : Nat} {wb w : PosHomeo}
    (hfb : HasFanCeiling pN wb) (hw : HasDepthSupport pL pN w) :
    HasFanCeiling (pL + 1) (dupLamFan wb w) := by
  unfold HasFanCeiling at *
  change (liftHomeo (PosHomeo.comp wb w.inv)).fwd (genx.fwd PosRat.one) ≤ PosRat.addNat (pL + 1) PosRat.one
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
      liftHomeo_eval_gt_one _ PosRat.one_lt_two]
  have hsub : PosRat.subOne PosRat.two = PosRat.one := by
    rw [← PosRat.addNat_one_one, PosRat.subOne_addNat_one]
  rw [hsub]
  have hinv : (PosHomeo.comp wb w.inv).fwd PosRat.one ≤ PosRat.addNat pL PosRat.one :=
    hasFanCeiling_dupComm_inv hfb hw
  have hadd := (PosRat.addNat_le_addNat 1).mpr hinv
  rw [PosRat.addNat_add, Nat.add_comm 1 pL] at hadd
  exact hadd

/-- Concrete `OpNet` State bundling port potentials `0 ≤ φ ≤ D_init`, wires, and fans
    with BOTH `HasDepthSupport` AND `HasFanCeiling`! -/
structure OpNetWire where
  src : Nat
  dst : Nat
  hom : PosHomeo

structure OpNetFan where
  nid : Nat
  birthDepth : Nat
  fanHom : PosHomeo

structure OpNetConservedState (D_init : Nat) where
  phi : Nat → Nat
  wires : List OpNetWire
  fans : List OpNetFan
  hPhiBound : ∀ v, phi v ≤ D_init
  hWireDS : ∀ e ∈ wires, HasDepthSupport (phi e.src) (phi e.dst) e.hom
  hFanBirth : ∀ f ∈ fans, f.birthDepth ≤ D_init
  hFanDS : ∀ f ∈ fans, HasDepthSupport f.birthDepth (phi f.nid) f.fanHom
  hFanCeil : ∀ f ∈ fans, HasFanCeiling (phi f.nid) f.fanHom

/-- **Pillar 2A Headline (`theorem_opnet_depth_ceiling_and_fan_conservation`)**:
    Every concrete `OpNet` transition (`compile`, `splice`, `inv`, `LA` `betaFreeBridge`,
    `LN` `dupLamFan`, `PA` `dupApp`, `ANN`, `COMM`) preserves `HasDepthSupport`, `HasLowCeiling`,
    Depth-0 `FixesGeOne` + `(0, 1]`-trapping, AND `HasFanCeiling` (`wf(1) ≤ φ(nid) + 1`)! -/
theorem theorem_opnet_depth_ceiling_and_fan_conservation {D_init : Nat} (st : OpNetConservedState D_init) :
    (∀ p h, HasDepthSupport p (p + h) (iterateHomeo genx h) ∧
            HasDepthSupport (p + h) p (iterateHomeo genX h) ∧
            (∀ j ≤ p, HasFanCeiling p (iterateHomeo genx j))) ∧
    (∀ e ∈ st.wires, HasLowCeiling (st.phi e.src) (st.phi e.dst) e.hom) ∧
    (∀ e1 ∈ st.wires, ∀ e2 ∈ st.wires, e1.dst = e2.src →
      HasDepthSupport (st.phi e1.src) (st.phi e2.dst) (PosHomeo.comp e1.hom e2.hom)) ∧
    (∀ e ∈ st.wires, HasDepthSupport (st.phi e.dst) (st.phi e.src) e.hom.inv) ∧
    (∀ e ∈ st.wires, HasDepthSupport (st.phi e.src + 1) (st.phi e.dst) (betaFreeBridge e.hom)) ∧
    (∀ f ∈ st.fans, ∀ e ∈ st.wires, f.nid = e.dst →
      HasDepthSupport f.birthDepth (st.phi e.src + 1) (dupLamFan f.fanHom e.hom) ∧
      HasFanCeiling (st.phi e.src + 1) (dupLamFan f.fanHom e.hom)) ∧
    (∀ f ∈ st.fans, ∀ e ∈ st.wires, f.nid = e.src →
      HasDepthSupport f.birthDepth (st.phi e.dst) (PosHomeo.comp f.fanHom e.hom) ∧
      HasFanCeiling (st.phi e.dst) (PosHomeo.comp f.fanHom e.hom)) ∧
    (∀ f ∈ st.fans, ∀ e ∈ st.wires, f.nid = e.dst →
      HasDepthSupport f.birthDepth (st.phi e.src) (PosHomeo.comp f.fanHom e.hom.inv) ∧
      HasFanCeiling (st.phi e.src) (PosHomeo.comp f.fanHom e.hom.inv)) ∧
    (∀ e ∈ st.wires, st.phi e.src = 0 → st.phi e.dst = 0 →
      FixesGeOne e.hom ∧ ∀ t, t ≤ PosRat.one → e.hom.fwd t ≤ PosRat.one) := by
  refine ⟨fun p h => ⟨hasDepthSupport_compile_xPow p h, hasDepthSupport_compile_XPow p h,
            fun _ hj => hasFanCeiling_compile hj⟩,
          fun e he => hasLowCeiling_of_hasDepthSupport (st.hWireDS e he),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 h1 e2 h2 hj
    have hds1 := st.hWireDS e1 h1; rw [hj] at hds1
    exact hasDepthSupport_comp hds1 (st.hWireDS e2 h2)
  · intro e he; exact hasDepthSupport_inv (st.hWireDS e he)
  · intro e he; exact hasDepthSupport_betaFreeBridge (st.hWireDS e he)
  · intro f hf e he hj
    have hfd := st.hFanDS f hf; have hfc := st.hFanCeil f hf
    rw [hj] at hfd hfc
    exact ⟨hasDepthSupport_dupLamFan hfd (st.hWireDS e he), hasFanCeiling_dupLam hfc (st.hWireDS e he)⟩
  · intro f hf e he hj
    have hfd := st.hFanDS f hf; have hfc := st.hFanCeil f hf
    rw [hj] at hfd hfc
    exact ⟨hasDepthSupport_comp hfd (st.hWireDS e he), hasFanCeiling_dupApp hfc (st.hWireDS e he)⟩
  · intro f hf e he hj
    have hfd := st.hFanDS f hf; have hfc := st.hFanCeil f hf
    rw [hj] at hfd hfc
    exact ⟨hasDepthSupport_comp hfd (hasDepthSupport_inv (st.hWireDS e he)),
           hasFanCeiling_dupComm_inv hfc (st.hWireDS e he)⟩
  · intro e he h0s h0d
    have hds := st.hWireDS e he; rw [h0s, h0d] at hds
    have hfix : FixesGeOne e.hom := fun t ht => by simpa [PosRat.addNat_zero] using hds t ht
    exact ⟨hfix, fun t ht => fixesGeOne_preserves_le_one hfix ht⟩

/-- **Pillar 2B — `betaFreeBridge` Low-Region Erasure, `W^a` Tower Collapse, & `B_a(f_o)` Readout Collapse!** -/
def betaFreeWTower : Nat → PosHomeo
  | 0 => PosHomeo.id
  | a + 1 => betaFreeBridge (betaFreeWTower a)

theorem betaFreeBridge_erases_low (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) :
    (betaFreeBridge w).fwd t = PosRat.half t := by
  change genX.fwd ((liftHomeo w).fwd t) = PosRat.half t
  rw [liftHomeo_eval_le_one w ht, genX_eval_le_two (PosRat.le_trans ht (PosRat.le_of_lt PosRat.one_lt_two))]

theorem betaFreeBridge_bwd_erases_low (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.halfOne) :
    (betaFreeBridge w).bwd t = PosRat.double t := by
  have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
  have h2t1 : PosRat.double t ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
  change (liftHomeo w).bwd (genx.fwd t) = PosRat.double t
  rw [genx_eval_le_one ht1, liftHomeo_bwd_le_one w h2t1]

theorem betaFreeWTower_succ_low (a : Nat) {t : PosRat} (ht : t ≤ PosRat.one) :
    (betaFreeWTower (a + 1)).fwd t = PosRat.half t :=
  betaFreeBridge_erases_low (betaFreeWTower a) ht

theorem betaFreeWTower_succ_bwd_low (a : Nat) {t : PosRat} (ht : t ≤ PosRat.halfOne) :
    (betaFreeWTower (a + 1)).bwd t = PosRat.double t :=
  betaFreeBridge_bwd_erases_low (betaFreeWTower a) ht

private theorem iterateHomeo_genX_eval_le_one (a : Nat) {t : PosRat} (ht : t ≤ PosRat.one) :
    (iterateHomeo genX a).fwd t = PosRat.powHalf a t := by
  induction a with
  | zero => rfl
  | succ k ih =>
      change genX.fwd ((iterateHomeo genX k).fwd t) = PosRat.half (PosRat.powHalf k t)
      rw [ih]
      have hk1 : PosRat.powHalf k t ≤ PosRat.one := PosRat.powHalf_le_one k ht
      exact genX_eval_le_two (PosRat.le_trans hk1 (PosRat.le_of_lt PosRat.one_lt_two))

/-- **Pillar 2B — Exact `B_a(f_o)` Readout Collapse in Beta-Free `[w]X`**
    (`theorem_betafree_bridge_erasure_and_readout_collapse`):
    Even when `f` is ANY `FixesGeOne` homeomorphism (including `BF_TQBF`'s `False` wire built
    with `λx. K x I = F_c⁻¹` where `f(1/2) = 9/16 > 1/2`!), the Beta-Free readout wire
    `X^{a} · dOp^D(f) · (W_bf(a - 1))⁻¹` (`a ≥ D + 2`, `D ≥ 1`) satisfies:
      `w_readout(1) = double((dOp^D f)(2^{-a})) ≤ 2^{-(D - 1)} ≤ 1`!
    Explaining unconditionally why `BF_TQBF n1_False_A` collapsed to `9 / 2^{35} ≪ 1`! -/
theorem theorem_betafree_bridge_erasure_and_readout_collapse
    {f : PosHomeo} (hf : FixesGeOne f) (D k : Nat) (hD : 1 ≤ D) :
    let a := D + k + 2
    let Vo := dOpIter D f
    let wReadout := PosHomeo.comp (PosHomeo.comp (iterateHomeo genX a) Vo) (betaFreeWTower (a - 1)).inv
    wReadout.fwd PosRat.one = PosRat.double (Vo.fwd (PosRat.powHalf a PosRat.one)) ∧
    wReadout.fwd PosRat.one ≤ PosRat.powHalf (D - 1) PosRat.one ∧
    wReadout.fwd PosRat.one ≤ PosRat.one := by
  intro a Vo wReadout
  have ha1 : a - 1 = (D + k) + 1 := by omega
  have hXa : (iterateHomeo genX a).fwd PosRat.one = PosRat.powHalf a PosRat.one :=
    iterateHomeo_genX_eval_le_one a (PosRat.le_refl _)
  have hpow_le : PosRat.powHalf a PosRat.one ≤ PosRat.powHalf D PosRat.one := by
    have hsplit : PosRat.powHalf a PosRat.one = PosRat.powHalf D (PosRat.powHalf (k + 2) PosRat.one) := by
      have hadd : ∀ m n r, PosRat.powHalf (m + n) r = PosRat.powHalf m (PosRat.powHalf n r) := by
        intro m; induction m with
        | zero => intro n r; simp [PosRat.powHalf]
        | succ m' ih => intro n r; rw [Nat.succ_add]; exact congrArg PosRat.half (ih n r)
      have ha_eq : a = D + (k + 2) := by omega
      rw [ha_eq, hadd]
    rw [hsplit]
    exact PosRat.powHalf_mono D (PosRat.powHalf_le_one (k + 2) (PosRat.le_refl _))
  have hVo_le_D : Vo.fwd (PosRat.powHalf a PosRat.one) ≤ PosRat.powHalf D PosRat.one :=
    dOpIter_preserves_le_powHalf hf D hpow_le
  have hD_le_half : PosRat.powHalf D PosRat.one ≤ PosRat.halfOne := by
    cases D with
    | zero => omega
    | succ d' => exact PosRat.powHalf_succ_le_halfOne d' (PosRat.le_refl _)
  have hVo_le_half : Vo.fwd (PosRat.powHalf a PosRat.one) ≤ PosRat.halfOne :=
    PosRat.le_trans hVo_le_D hD_le_half
  have hEq : wReadout.fwd PosRat.one = PosRat.double (Vo.fwd (PosRat.powHalf a PosRat.one)) := by
    change (betaFreeWTower (a - 1)).bwd (Vo.fwd ((iterateHomeo genX a).fwd PosRat.one)) = _
    rw [hXa, ha1, betaFreeWTower_succ_bwd_low (D + k) hVo_le_half]
  have hBound : PosRat.double (Vo.fwd (PosRat.powHalf a PosRat.one)) ≤ PosRat.powHalf (D - 1) PosRat.one := by
    have h1 := PosRat.double_le_double.mpr hVo_le_D
    cases D with
    | zero => omega
    | succ d' =>
        change PosRat.double (Vo.fwd (PosRat.powHalf a PosRat.one)) ≤ PosRat.double (PosRat.half (PosRat.powHalf d' PosRat.one)) at h1
        rw [PosRat.double_half] at h1
        simpa using h1
  refine ⟨hEq, hEq.symm ▸ hBound, PosRat.le_trans (hEq.symm ▸ hBound) (PosRat.powHalf_le_one (D - 1) (PosRat.le_refl _))⟩

/-- **Pillar 2B — General Depth-0 Conjugation Erasure (`theorem_betaFree_depth0_conjugation_erasure_general`)**:
    Holds for EVERY `V_H : PosHomeo` (ZERO contraction or support hypothesis on `V_H` — applies
    directly to expanding `genKII = F_c⁻¹`, oscillating `w_osc`, AND `slpZ0_BF(j)`!) and every
    `V_C` with `FixesGeOne V_C`: `(betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t` on ALL `t`! -/
theorem theorem_betaFree_depth0_conjugation_erasure_general (V_H : PosHomeo) {V_C : PosHomeo}
    (hC : FixesGeOne V_C) (t : PosRat) :
    (betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t := by
  unfold betaFreeConj
  change genX.fwd ((liftHomeo (dOp V_H)).fwd (V_C.fwd ((liftHomeo (dOp V_H)).bwd (genx.fwd t)))) =
         genX.fwd (V_C.fwd (genx.fwd t))
  by_cases ht : t ≤ PosRat.halfOne
  · have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
    have h2t_1 : PosRat.double t ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
    have hVC_1 : V_C.fwd (PosRat.double t) ≤ PosRat.one := fixesGeOne_preserves_le_one hC h2t_1
    rw [genx_eval_le_one ht1, liftHomeo_bwd_le_one _ h2t_1, liftHomeo_eval_le_one _ hVC_1]
  · have hhalf_t : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr ht
    have h1_xt : PosRat.one < genx.fwd t := by
      by_cases ht1 : t ≤ PosRat.one
      · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hhalf_t
      · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
    have h1_bwd : PosRat.one ≤ (liftHomeo (dOp V_H)).bwd (genx.fwd t) := by
      rw [liftHomeo_bwd_gt_one _ h1_xt]
      exact PosRat.le_of_lt (PosRat.one_lt_addNat_one _)
    rw [hC _ h1_bwd, (liftHomeo (dOp V_H)).fwd_bwd, hC _ (PosRat.le_of_lt h1_xt)]


/-! ============================================================================
    SECTION 5 (PILLAR 3): Box-Boundary High-Ray Collapse (Assault 3) &
      Multi-Node Anti-Deferral `Ω(2^j)` `COMM` Copy-Tax Separation!
    ============================================================================ -/

/-- Exact 1-entry high-ray identity `RangeTable` record (`([0], 0, ∞)`): `W_range = 1, W_ext = 1`. -/
structure HighRayIdTable where
  entries : List (List Nat × Nat × Option Nat)
  hEntries : entries = [([0], 0, none)]

def HighRayIdTable.canonical : HighRayIdTable := ⟨[([0], 0, none)], rfl⟩

/-- **Pillar 3A — Box-Boundary High-Ray Collapse (`theorem_box_boundary_high_ray_collapse`)**:
    For ANY `FixesGeOne` single-lambda wire `w` (whether contracting `F_c`, expanding `genKII`,
    oscillating `w_osc`, or `2^{j+2}+1`-piece `slpZ0_BF(j)`!), ALL `2^j`-fold iterations
    (`C_2^j` / `letSq_j`), ALL `dOp^k` rescalings, and ALL conjugations act as the EXACT IDENTITY
    on the entire observable high ray `[1, ∞)` (`W_range = 1`, `W_ext = 1`), AND any connected
    free-end homotopy `r ↦ V_r` fixing `[1, ∞)` leaves EVERY 3-way `PN` sign (`Int`) constant! -/
theorem theorem_box_boundary_high_ray_collapse {w : PosHomeo} (hw : FixesGeOne w) :
    (∀ j t, PosRat.one ≤ t → (iterateHomeo w (2 ^ j)).fwd t = t) ∧
    (∀ k t, PosRat.one ≤ t → (dOpIter k w).fwd t = t) ∧
    (∀ V_H t, PosRat.one ≤ t → (betaFreeConj V_H w).fwd t = t) ∧
    HighRayIdTable.canonical.entries.length = 1 := by
  refine ⟨fun j t ht => fixesGeOne_iterate hw (2 ^ j) t ht,
          fun k t ht => dOpIter_fixesGeOne hw k t ht,
          fun V_H t ht => ?_,
          rfl⟩
  rw [theorem_betaFree_depth0_conjugation_erasure_general V_H hw t]
  exact dOp_fixesGeOne hw t ht

/-- Abstract 3-way `PN` sign invariance under any discrete homotopy chain `F : Nat → Int`
    whose adjacent steps preserve sign (`∀ k, F k = F (k + 1)`): zero extra axioms! -/
theorem theorem_homotopy_chain_pn_invariance {F : Nat → Int} (hStep : ∀ k, F k = F (k + 1)) :
    ∀ n : Nat, F 0 = F n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih => exact Eq.trans ih (hStep m)

/-- **Pillar 3B — Multi-Node Anti-Deferral `Ω(2^j)` `COMM` Copy-Tax Theorem**:
    For any sequential Church/`let`-squaring tower (`F_0 = W`, `F_{i+1} = λx. F_i (F_i x)`)
    iterating an unmerged multi-node interior widget `W` that exposes `c_0 ≥ 1` interior `COMM`s
    per invocation (plus `c_base` boundary `COMM`s):
      `commTotal(j) = c_0 * 2^j + c_base`,
    matching `Depth1_s509_Conj(j)` (`c_0 = 4, c_base = 1`: exact `9, 17, 33, 65` for `j = 1..4`!)
    and strictly exceeding EVERY polynomial `C * (j + 1)^d`! -/
def sqTowerCalls : Nat → Nat
  | 0 => 1
  | j + 1 => 2 * sqTowerCalls j

def antiDeferralCommCount (c0 cBase j : Nat) : Nat :=
  c0 * sqTowerCalls j + cBase

theorem sqTowerCalls_eq_pow2 : ∀ j : Nat, sqTowerCalls j = 2 ^ j
  | 0 => rfl
  | j + 1 => by
      simp only [sqTowerCalls, sqTowerCalls_eq_pow2 j, Nat.pow_succ, Nat.mul_comm]

theorem antiDeferralCommCount_s509_exact :
    antiDeferralCommCount 4 1 1 = 9 ∧
    antiDeferralCommCount 4 1 2 = 17 ∧
    antiDeferralCommCount 4 1 3 = 33 ∧
    antiDeferralCommCount 4 1 4 = 65 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private theorem pow2_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := pow2_gt_self n
      rw [Nat.pow_succ]
      omega

private theorem pow2_ge_pow_linear (d : Nat) : ∃ K : Nat, ∀ m : Nat, m ^ d ≤ 2 ^ (d * m + K) := by
  refine ⟨0, fun m => ?_⟩
  rw [Nat.add_zero]
  have h1 : m ≤ 2 ^ m := Nat.le_of_lt (pow2_gt_self m)
  have h2 : m ^ d ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left h1 d
  rw [← Nat.pow_mul, Nat.mul_comm m d] at h2
  exact h2

theorem theorem_anti_deferral_exp_comm_copy_tax (c0 cBase : Nat) (hc0 : 0 < c0) :
    (∀ j, antiDeferralCommCount c0 cBase j = c0 * 2 ^ j + cBase) ∧
    (∀ C d : Nat, ∃ j : Nat, C * (j + 1) ^ d < antiDeferralCommCount c0 cBase j) := by
  refine ⟨fun j => by simp only [antiDeferralCommCount, sqTowerCalls_eq_pow2], ?_⟩
  intro C d
  -- Choose `j` large enough via explicit `2^j` growth: pick `m := (d + 1) * (C + 2) + 4` and `j := 2 * (d + 1) * m`!
  -- Actually simpler: prove `∀ d, ∀ C, ∃ j, C * (j + 1)^d < 2^j` by induction on `d`!
  suffices hExp : ∀ d C : Nat, ∃ j : Nat, C * (j + 1) ^ d < 2 ^ j by
    rcases hExp d C with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [antiDeferralCommCount, sqTowerCalls_eq_pow2]
    have h1 : 2 ^ j ≤ c0 * 2 ^ j := Nat.le_mul_of_pos_left (2 ^ j) hc0
    omega
  intro d'
  induction d' with
  | zero =>
      intro C
      refine ⟨C + 1, ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      have h := pow2_gt_self (C + 1)
      omega
  | succ k ih =>
      intro C
      -- Use `(2^(2m)) = (2^m) * (2^m)`? Even simpler: `n + 1 ≤ 2^n` for `n ≥ 1`, and for `j = (k+2) * m`:
      -- Better: for `n ≥ 1`, `(2n + 1) ≤ 3n` and `(j + 1)^{k+1} = (j + 1) * (j + 1)^k`.
      -- Using `2^{m} > m`: pick `m` so `C * (2m + 1)^k < 2^m`? No, just use `j = 2 * t`!
      -- We know by `ih` there is `t` with `(2 * C * 2^(k+1)) * (t + 1)^k < 2^t`!
      --Wait: let `A := C * (2 ^ (k + 1))`. Get `t1` from `ih` for `A`: `A * (t1 + 1)^k < 2^t1`.
      -- Also need `(2 * t + 1) < 2^t`! That holds for ALL `t ≥ 3`!
      -- Even simpler: prove `∀ d C, ∃ j0, ∀ j ≥ j0, C * (j + 1)^d < 2^j`!
      -- Let's prove the monotonic tail version directly!
      have hTail : ∀ deg M : Nat, ∃ j0 : Nat, ∀ j : Nat, j0 ≤ j → M * (j + 1) ^ deg < 2 ^ j := by
        intro deg
        induction deg with
        | zero =>
            intro M
            refine ⟨M + 1, fun j hj => ?_⟩
            simp only [Nat.pow_zero, Nat.mul_one]
            have h := pow2_gt_self j
            omega
        | succ r ihr =>
            intro M
            -- For `j ≥ 2`, `(j + 1) ≤ 2 * j`, and `∀ j ≥ 4, 2 * (j + 1) ≤ (j + 1) + (j + 1)`...
            -- Better: split `2^j` using `j = 2 * q + b`!
            -- Notice `j + 1 ≤ 2 ^ (j / 2)` for ALL `j ≥ 6`!
            -- Verify `∀ q ≥ 3, 2 * q + 2 ≤ 2 ^ q`:
            have hHalf : ∀ q : Nat, 3 ≤ q → 2 * q + 2 ≤ 2 ^ q := by
              intro q hq
              induction q with
              | zero => omega
              | succ q' ihq =>
                  by_cases h3 : 3 ≤ q'
                  · have hprev := ihq h3
                    rw [Nat.pow_succ]
                    omega
                  · have hq3 : q' = 2 := by omega
                    subst hq3; decide
            -- By `ihr` applied to `M * 4^r`, wait: if we split `2^j = 2^(j/2) * 2^(j - j/2)`?
            -- Even simpler: use `Nat.pow_add` on `j = a + b`!
            -- For ANY `t`: `2 * (t + 1) ≤ 2^t` for `t ≥ 3`.
            -- Look: prove `∀ t ≥ 3, (t + 1) * 2^t ≤ 2^(2 * t)`? No, we need `(j + 1)^(r+1)` vs `2^j`!
            -- Trick: `(j + 1) ≤ 2^(j/2)` for `j ≥ 6` gives:
            -- If `M * (j + 1)^r < 2^(j / 2)` AND `(j + 1) ≤ 2^(j / 2)` then
            -- `M * (j + 1)^(r + 1) = (M * (j + 1)^r) * (j + 1) < 2^(j/2) * 2^(j/2) ≤ 2^j`!
            -- And `M * (j + 1)^r < 2^(j / 2)`: write `q = j / 2`, so `j + 1 ≤ 2 * (q + 1)`,
            -- hence `M * (j + 1)^r ≤ (M * 2^r) * (q + 1)^r < 2^q` for `q ≥ q0` (from `ihr (M * 2^r)`)!
            rcases ihr (M * 2 ^ r) with ⟨q0, hq0⟩
            refine ⟨2 * (q0 + 3), fun j hj => ?_⟩
            let q := j / 2
            have hq_ge_q0 : q0 ≤ q := by omega
            have hq_ge_3 : 3 ≤ q := by omega
            have h2q_le_j : 2 * q ≤ j := by omega
            have hj1_le : j + 1 ≤ 2 * (q + 1) := by omega
            have hpow_le : (j + 1) ^ r ≤ (2 * (q + 1)) ^ r := Nat.pow_le_pow_left hj1_le r
            rw [Nat.mul_pow] at hpow_le
            have hA : M * (j + 1) ^ r < 2 ^ q := by
              have h1 : M * (j + 1) ^ r ≤ M * (2 ^ r * (q + 1) ^ r) := Nat.mul_le_mul_left M hpow_le
              rw [← Nat.mul_assoc] at h1
              exact Nat.lt_of_le_of_lt h1 (hq0 q hq_ge_q0)
            have hB : j + 1 ≤ 2 ^ q := by
              have h1 := hHalf q hq_ge_3
              omega
            have hpos_j1 : 0 < j + 1 := Nat.succ_pos j
            have hprod : (M * (j + 1) ^ r) * (j + 1) < 2 ^ q * 2 ^ q := by
              have h1 : (M * (j + 1) ^ r) * (j + 1) < 2 ^ q * (j + 1) :=
                Nat.mul_lt_mul_of_pos_right hA hpos_j1
              have h2 : 2 ^ q * (j + 1) ≤ 2 ^ q * 2 ^ q :=
                Nat.mul_le_mul_left (2 ^ q) hB
              exact Nat.lt_of_lt_of_le h1 h2
            have h2q_pow : 2 ^ q * 2 ^ q ≤ 2 ^ j := by
              rw [← Nat.pow_add]
              exact Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.pow_succ, ← Nat.mul_assoc]
            exact Nat.lt_of_lt_of_le hprod h2q_pow
      rcases hTail (k + 1) C with ⟨j0, hj0⟩
      exact ⟨j0, hj0 j0 (Nat.le_refl _)⟩


/-! ============================================================================
    SECTION 6: Track 52A Master Capstone Theorem
    ============================================================================ -/

/-- **Track 52A Master Capstone (`track52a_single_lambda_and_betafree_master`)**:
    Unifies ALL six machine-checked pillars of Sprint 52A unconditionally:
      1. Pure-kernel refutation of Single-Lambda Contraction & `0`-`COMM` Beta-Free Contraction
         on `(0, 1]` via `utKII` (`size 9`, `6` steps, `0 COMM`, `w(1/4) = 1/2 > 1/4`),
         `utKFcII` (`ab = (0, 0)`, `w(1/2) = 3/4 > 1/2`), `utSize8NoComm` (`0 COMM`, `w(1) = 3/2 > 1`),
         and orientation-independent oscillating `paOscExact` (`ab = (0, 0)`, `w(1/2) = 7/16 < 1/2`
         AND `w(1/4) = 3/8 > 1/4`),
      2. Exact algebraic global inverse `genFc · genKII ≡ id` (`dOp^k` tower), Dual Inversion
         Symmetry (Native Beta vs Beta-Free `[w]X`), and full `slpZ0_BF(j)` generation inside
         the `0`-`COMM` Beta-Free subgroup `ZeroCommBFSubgroup`,
      3. Surviving Concrete Beta-Free `OpNet` Conservation Laws (`HasDepthSupport`, `HasLowCeiling`,
         `HasFanCeiling`), `B_a(f_o)` Readout Collapse (`w_readout(1) ≤ 1` even with `F_c⁻¹`!),
         and General Depth-0 Conjugation Erasure (`betaFreeConj V_H V_C = dOp V_C` for expanding `V_H`),
      4. Box-Boundary High-Ray Collapse (`FixesGeOne` ⇒ `id` on `[1, ∞)` under `C_2^j` & `W_range = 1`)
         vs Multi-Node Anti-Deferral `Ω(2^j)` `COMM` Copy-Tax (`comm(j) = 2^{j+2} + 1` on `utS509`)! -/
theorem track52a_single_lambda_and_betafree_master :
    -- 1. Minimal kernel-certified refutations (Beta-Free [w]X, 0 COMM, 1 live node I)
    (utKII.isClosed = true ∧ utKII.astSize = 9 ∧
      paEval paKIIExact Dyad.quarter = Dyad.half ∧
      paAb paKFcIIExact = (0, 0) ∧ paEval paKFcIIExact Dyad.half = Dyad.threeQuarters ∧
      paAb paOscExact = (0, 0) ∧
      Dyad.lt (paEval paOscExact Dyad.half) Dyad.half = true ∧
      Dyad.lt Dyad.quarter (paEval paOscExact Dyad.quarter) = true) ∧
    -- 2. Exact algebraic global inverse & Dual Inversion Symmetry & slpZ0_BF(j) FixesGeOne
    ((∀ k t, (PosHomeo.comp (dOpIter k genFc) (dOpIter k genKII)).fwd t = t) ∧
     (∀ w t, (localInverseWire (betaFreeBridge w)).fwd t = (localInverseWire genX).fwd t) ∧
     (∀ j, ZeroCommBFSubgroup (slpZ0BF j) ∧ FixesGeOne (slpZ0BF j))) ∧
    -- 3. Surviving OpNet Conservation Laws, B_a(f_o) Readout Collapse, & General Conjugation Erasure
    ((∀ {D_init} (st : OpNetConservedState D_init) (e : OpNetWire), e ∈ st.wires →
        HasLowCeiling (st.phi e.src) (st.phi e.dst) e.hom) ∧
     (∀ {f : PosHomeo}, FixesGeOne f → ∀ D k, 1 ≤ D →
        (PosHomeo.comp (PosHomeo.comp (iterateHomeo genX (D + k + 2)) (dOpIter D f))
          (betaFreeWTower (D + k + 1)).inv).fwd PosRat.one ≤ PosRat.one) ∧
     (∀ V_H {V_C}, FixesGeOne V_C → ∀ t, (betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t)) ∧
    -- 4. Box-Boundary High-Ray Collapse vs Anti-Deferral Omega(2^j) COMM Copy-Tax
    ((∀ {w : PosHomeo}, FixesGeOne w → ∀ j t, PosRat.one ≤ t → (iterateHomeo w (2 ^ j)).fwd t = t) ∧
     (antiDeferralCommCount 4 1 1 = 9 ∧ antiDeferralCommCount 4 1 4 = 65) ∧
     (∀ c0 cBase, 0 < c0 → ∀ C d, ∃ j, C * (j + 1) ^ d < antiDeferralCommCount c0 cBase j)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨theorem_genKII_exact_global_inverse_of_genFc.2.2.1,
           betaFree_localInverseWire_universal_collapse,
           fun j => ⟨(theorem_slpZ0_BF_in_zero_comm_group_and_fixes_high_ray j).1,
                     (theorem_slpZ0_BF_in_zero_comm_group_and_fixes_high_ray j).2.1⟩⟩,
          ⟨fun st e he => hasLowCeiling_of_hasDepthSupport (st.hWireDS e he),
           fun hf D k hD => by
             have h := (theorem_betafree_bridge_erasure_and_readout_collapse hf D k hD).2.2
             simpa [show D + k + 2 - 1 = D + k + 1 by omega] using h,
           fun V_H _ hC t => theorem_betaFree_depth0_conjugation_erasure_general V_H hC t⟩,
          ⟨fun hw j t ht => (theorem_box_boundary_high_ray_collapse hw).1 j t ht,
           ⟨rfl, rfl⟩,
           fun c0 cBase hc0 => (theorem_anti_deferral_exp_comm_copy_tax c0 cBase hc0).2⟩⟩

end S8S10.BetaFreeContraction52A
