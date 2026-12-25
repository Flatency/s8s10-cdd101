/-
  Sprint 60 — Track 60D: Operational `FanIntervalDisjoint` Closure Across `8/9` `NonBeta`
  Rules (Including `dl >= 1` vs `dl >= 1` `dup_comm`), Exact `beta` Wire-Floor Closure,
  Extended Multi-`beta` `(H1)` Algebra, & Direct Operational Bridge to `59B`/`60B`
  Interior Attracting Fixed-Germ Capture.

  Standalone Init-only Lean 4.24.0 formalization (zero third-party packages, zero proof holes,
  zero unchecked reductions, zero custom postulates, 100% ZERO `Classical.choice`!).

  Architecture (7 Sections):
    SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, `barrierPt`,
               `HalfBarrierScreened`, and the exact `FanIntv` interval algebra.
    SECTION 2: Concrete S8S10 `OpNet` Machine (ALL 9/9 Core Rules) + Unified Bridge Laws
               (`B^-1(t) = 1 + w^-1(t)` and `B(1 + s) = w(s)` for BOTH `BF` and `NB`) +
               `beta` Wire-Floor Preservation (`PosFanWireBetaGeOne` & `LamBinderWireGeOne`,
               even when `w(1) < 1` on `P.0` wires, closing `obsNet2` on the exact boundary!).
    SECTION 3: Constructive Ordered Commutation-Stack Context Typing (`OpNetContextTyping`
               via `PopCtx` + `CtxOracle` + `DisjSwapClosed`):
               - `theorem_translateOpNet_fullHalfBarrierInv`: EVERY `translateOpNet ct` satisfies it;
               - `theorem_obsNet1_fails_contextTyping` & `theorem_obsNet2_fails_p0_beta_floor`;
               - `theorem_stepOpNet_nonBeta8_preserves_fullHalfBarrierInv` &
                 `theorem_runOpSched_nonBeta8_closes_all_dl_dup_comm`:
                 UNCONDITIONAL preservation across ALL `8/9` `NonBeta` rules INCLUDING arbitrary
                 `dl >= 1` vs `dl >= 1` `dup_comm` (CLOSING `obsNet1` completely!);
               - `theorem_stepOpNet_linearGeOneBeta_preserves_contextTyping`:
                 exact `beta` preservation on the `LinearGeOneBeta` boundary (BOTH `BF` and `NB`!).
    SECTION 4: Assault 2 — Extended Operational `(H1)` (`RightmostLe(w_NB, id)`) Closure:
               multi-`beta` `nbDoubleBridge`, `COMM`-conjugated `nbCommConjBridge`,
               iterated `nbIterBridge`, and 20-constructor `SingleLamOpBridgeExpr60D`.
    SECTION 5: Direct Operational Bridge to `59B`/`60B` (`theorem_H1_and_a0Pos_implies_interior_fixed_germ_capture`):
               ANY continuous piecewise-linear dyadic homeomorphism obeying `(H1)` with
               `a_0(w) > 0` MUST possess a `SelfCapturingFixedGermPL` (`slope < 0`,
               `lo <= f(lo)`, `f(hi) <= hi`, unique attracting rational fixed point `p_*` in `[lo, hi]`,
               forever self-capturing orbits!), plus `utEqExp_H2_comm3` instantiation (`p_* = 1/24`).
    SECTION 6: Pure-Kernel Zero-Postulate (`{}`!) Concrete `S8Net` Certifications:
               `utP0Contract` (refutes `w(1) >= 1` on `P.0` at step 4 while `w(beta(P)) = 1 >= 1`),
               `utM1` (step 31 `dl=1` vs `dl=1` `p < q` disjoint `dup_comm`),
               `utComm3Kret` (`COMM = 3` single-`L` `(H1)` witness), and
               `utS509_nest_comm2` (`COMM = 2` NB-vs-BF `(H1)` separation).
    SECTION 7: Track 60D Crown Master Theorem (`track60d_fan_interval_disjoint_and_h1_operational_master`).
-/

namespace S8S10.FanIntervalDisjointAndH1Operational60D

/-! ============================================================================
    SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, `barrierPt`,
               `HalfBarrierScreened`, and `FanIntv` Interval Algebra
    ============================================================================ -/

structure QPos where
  num  : Nat
  den  : Nat
  hnum : 0 < num
  hden : 0 < den

def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

theorem QPos.equiv_refl (a : QPos) : QPos.equiv a a := rfl
theorem QPos.equiv_symm {a b : QPos} (h : QPos.equiv a b) : QPos.equiv b a := h.symm

theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) :
    QPos.equiv a c := by
  unfold QPos.equiv at *
  have hm : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_right b.hden hm

instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨QPos.equiv_refl, QPos.equiv_symm, QPos.equiv_trans⟩

def PosRat : Type := Quotient QPos.setoid

def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat :=
  Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩

def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.three : PosRat := PosRat.mkQ 3 1 (by decide) (by decide)
def PosRat.four : PosRat := PosRat.mkQ 4 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)
def PosRat.quarter : PosRat := PosRat.mkQ 1 4 (by decide) (by decide)
def PosRat.eighth : PosRat := PosRat.mkQ 1 8 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mkQ 3 4 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mkQ 3 2 (by decide) (by decide)

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hge))

private theorem nat_mul_swap4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Nat.mul_assoc _ _ _
    _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm

def QPos.addNat (k : Nat) (a : QPos) : QPos :=
  ⟨k * a.den + a.num, a.den, Nat.add_pos_right _ a.hnum, a.hden⟩

private theorem QPos.addNat_equiv (k : Nat) {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *
  rw [Nat.add_mul, Nat.add_mul, h]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]

def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a))
    (fun _ _ h => Quotient.sound (QPos.addNat_equiv k h))

def QPos.half (a : QPos) : QPos :=
  ⟨a.num, 2 * a.den, a.hnum, Nat.mul_pos (by decide) a.hden⟩

private theorem QPos.half_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.half a) (QPos.half b) := by
  unfold QPos.equiv QPos.half at *
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := Nat.mul_left_comm _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = b.num * (2 * a.den) := (Nat.mul_left_comm _ _ _).symm

def PosRat.half (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a))
    (fun _ _ h => Quotient.sound (QPos.half_equiv h))

def QPos.double (a : QPos) : QPos :=
  ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.hnum, a.hden⟩

private theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.double a) (QPos.double b) := by
  unfold QPos.equiv QPos.double at *
  calc 2 * a.num * b.den = 2 * (a.num * b.den) := Nat.mul_assoc _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = 2 * b.num * a.den := (Nat.mul_assoc _ _ _).symm

def PosRat.double (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a))
    (fun _ _ h => Quotient.sound (QPos.double_equiv h))

def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, Nat.sub_pos_of_lt h, a.hden⟩ else a

private theorem QPos.subOne_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h; unfold QPos.subOne
  have hiff : a.den < a.num ↔ b.den < b.num := by
    constructor
    · intro ha
      have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right ha b.hden
      rw [h] at h1
      have h2 : b.den * a.den < b.num * a.den := by rw [Nat.mul_comm b.den a.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
    · intro hb
      have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden
      rw [← h] at h1
      have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
  by_cases ha : a.den < a.num
  · have hb : b.den < b.num := hiff.mp ha
    rw [dif_pos ha, dif_pos hb]; unfold QPos.equiv
    have hmul1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    have hmul2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
    have hsum : (a.num - a.den) * b.den + a.den * b.den = (b.num - b.den) * a.den + a.den * b.den := by
      rw [hmul1, h, ← hmul2, Nat.mul_comm a.den b.den]
    exact Nat.add_right_cancel hsum
  · have hb : ¬ b.den < b.num := fun h' => ha (hiff.mpr h')
    rw [dif_neg ha, dif_neg hb]; exact h

def PosRat.subOne (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.subOne a))
    (fun _ _ h => Quotient.sound (QPos.subOne_equiv h))

def QPos.mid (a b : QPos) : QPos :=
  ⟨a.num * b.den + b.num * a.den, 2 * (a.den * b.den),
   Nat.add_pos_left (Nat.mul_pos a.hnum b.hden) _,
   Nat.mul_pos (by decide) (Nat.mul_pos a.hden b.hden)⟩

private theorem QPos.mid_equiv {a1 a2 b1 b2 : QPos} (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.equiv (QPos.mid a1 b1) (QPos.mid a2 b2) := by
  unfold QPos.equiv QPos.mid at *
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a1.num * b1.den * (2 * (a2.den * b2.den)) = a2.num * b2.den * (2 * (a1.den * b1.den)) := by
    calc a1.num * b1.den * (2 * (a2.den * b2.den))
        = 2 * ((a1.num * b1.den) * (a2.den * b2.den)) := Nat.mul_left_comm _ _ _
      _ = 2 * ((a1.num * a2.den) * (b1.den * b2.den)) := by rw [nat_mul_swap4]
      _ = 2 * ((a2.num * a1.den) * (b1.den * b2.den)) := by rw [ha]
      _ = 2 * ((a2.num * a1.den) * (b2.den * b1.den)) := by rw [Nat.mul_comm b1.den b2.den]
      _ = 2 * ((a2.num * b2.den) * (a1.den * b1.den)) := by rw [nat_mul_swap4]
      _ = a2.num * b2.den * (2 * (a1.den * b1.den)) := (Nat.mul_left_comm _ _ _).symm
  have h2 : b1.num * a1.den * (2 * (a2.den * b2.den)) = b2.num * a2.den * (2 * (a1.den * b1.den)) := by
    calc b1.num * a1.den * (2 * (a2.den * b2.den))
        = 2 * ((b1.num * a1.den) * (a2.den * b2.den)) := Nat.mul_left_comm _ _ _
      _ = 2 * ((b1.num * a1.den) * (b2.den * a2.den)) := by rw [Nat.mul_comm a2.den b2.den]
      _ = 2 * ((b1.num * b2.den) * (a1.den * a2.den)) := by rw [nat_mul_swap4]
      _ = 2 * ((b2.num * b1.den) * (a1.den * a2.den)) := by rw [hb]
      _ = 2 * ((b2.num * b1.den) * (a2.den * a1.den)) := by rw [Nat.mul_comm a1.den a2.den]
      _ = 2 * ((b2.num * a2.den) * (b1.den * a1.den)) := by rw [nat_mul_swap4]
      _ = 2 * ((b2.num * a2.den) * (a1.den * b1.den)) := by rw [Nat.mul_comm b1.den a1.den]
      _ = b2.num * a2.den * (2 * (a1.den * b1.den)) := (Nat.mul_left_comm _ _ _).symm
  rw [h1, h2]

def PosRat.mid (x y : PosRat) : PosRat :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk QPos.setoid (QPos.mid a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPos.mid_equiv ha hb))

def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)

private theorem QPos.leBool_equiv {a1 a2 b1 b2 : QPos}
    (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.leBool a1 b1 = QPos.leBool a2 b2 := by
  unfold QPos.equiv at ha hb; unfold QPos.leBool
  have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den := by
    have hpos1 : 0 < a2.den * b2.den := Nat.mul_pos a2.hden b2.hden
    have hpos2 : 0 < a1.den * b1.den := Nat.mul_pos a1.hden b1.hden
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := nat_mul_swap4 _ _ _ _
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * a1.den) * (b2.den * b1.den) := by rw [Nat.mul_comm b1.den b2.den]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := nat_mul_swap4 _ _ _ _
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den)
          = (b1.num * a1.den) * (b2.den * a2.den) := by rw [Nat.mul_comm a2.den b2.den]
        _ = (b1.num * b2.den) * (a1.den * a2.den) := nat_mul_swap4 _ _ _ _
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * b1.den) * (a2.den * a1.den) := by rw [Nat.mul_comm a1.den a2.den]
        _ = (b2.num * a2.den) * (b1.den * a1.den) := nat_mul_swap4 _ _ _ _
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by rw [Nat.mul_comm b1.den a1.den]
    constructor
    · intro h1; have h2 := Nat.mul_le_mul_right (a2.den * b2.den) h1; rw [hL, hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos2
    · intro h1; have h2 := Nat.mul_le_mul_right (a1.den * b1.den) h1; rw [← hL, ← hR] at h2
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

def PosRat.max (x y : PosRat) : PosRat := if x ≤ y then y else x

theorem PosRat.le_refl (x : PosRat) : x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ a.num * a.den) = true; simp

theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * a.den ≤ a.num * b.den) = true at h2
  rw [decide_eq_true_iff] at h1 h2
  exact Quotient.sound (Nat.le_antisymm h1 h2)

instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2)
    else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))

theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * c.den ≤ c.num * b.den) = true at h2
  change decide (a.num * c.den ≤ c.num * a.den) = true
  rw [decide_eq_true_iff] at h1 h2 ⊢
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1
  rw [Nat.mul_right_comm c.num b.den a.den] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * b.den ≤ b.num * a.den) = true ∨ decide (b.num * a.den ≤ a.num * b.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]; exact Nat.le_total _ _

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  rw [PosRat.lt_iff_not_le]; intro hyx; exact hne (PosRat.le_antisymm hle hyx)

theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := by
  rw [PosRat.lt_iff_not_le]; exact fun h => h (PosRat.le_refl x)

theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)

theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))

theorem PosRat.left_le_max (x y : PosRat) : x ≤ PosRat.max x y := by
  unfold PosRat.max; by_cases h : x ≤ y <;> simp [h, PosRat.le_refl]

theorem PosRat.right_le_max (x y : PosRat) : y ≤ PosRat.max x y := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp [h, PosRat.le_refl]
  · simp [h]; exact PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)

theorem PosRat.max_lt_iff {x y z : PosRat} : PosRat.max x y < z ↔ x < z ∧ y < z := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]; exact ⟨fun hyz => ⟨PosRat.lt_of_le_of_lt h hyz, hyz⟩, fun h' => h'.2⟩
  · simp only [h, ↓reduceIte]
    have hyx : y ≤ x := PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)
    exact ⟨fun hxz => ⟨hxz, PosRat.lt_of_le_of_lt hyx hxz⟩, fun h' => h'.1⟩

theorem PosRat.lt_mid {x y : PosRat} (h : x < y) : x < PosRat.mid x y ∧ PosRat.mid x y < y := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  change decide (b.num * a.den ≤ a.num * b.den) = false at h
  rw [decide_eq_false_iff_not] at h
  have hlt : a.num * b.den < b.num * a.den := Nat.lt_of_not_le h
  constructor
  · change decide ((a.num * b.den + b.num * a.den) * a.den ≤ a.num * (2 * (a.den * b.den))) = false
    rw [decide_eq_false_iff_not]
    have hmul : a.num * (2 * (a.den * b.den)) = (2 * (a.num * b.den)) * a.den := by
      calc a.num * (2 * (a.den * b.den))
          = 2 * (a.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * (a.num * (b.den * a.den)) := by rw [Nat.mul_comm a.den b.den]
        _ = 2 * ((a.num * b.den) * a.den) := by rw [Nat.mul_assoc a.num b.den a.den]
        _ = (2 * (a.num * b.den)) * a.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle a.hden; omega
  · change decide (b.num * (2 * (a.den * b.den)) ≤ (a.num * b.den + b.num * a.den) * b.den) = false
    rw [decide_eq_false_iff_not]
    have hmul : b.num * (2 * (a.den * b.den)) = (2 * (b.num * a.den)) * b.den := by
      calc b.num * (2 * (a.den * b.den))
          = 2 * (b.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * ((b.num * a.den) * b.den) := by rw [Nat.mul_assoc b.num a.den b.den]
        _ = (2 * (b.num * a.den)) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle b.hden; omega

theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound; change (0 * a.den + a.num) * a.den = a.num * a.den; simp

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
  unfold QPos.equiv QPos.subOne QPos.addNat; rw [dif_pos hlt]
  have hsub : 1 * a.den + a.num - a.den = a.num := by omega
  dsimp only; rw [hsub]

theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) :
    PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  change decide (a.num * 1 ≤ 1 * a.den) = false at h; rw [decide_eq_false_iff_not] at h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound; change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne; rw [dif_pos hlt]
  have hadd : 1 * a.den + (a.num - a.den) = a.num := by omega
  dsimp only; rw [hadd]

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false
  rw [decide_eq_false_iff_not]; have := a.hnum; omega

theorem PosRat.le_addNat (k : Nat) (x : PosRat) : x ≤ PosRat.addNat k x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ (k * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff, Nat.add_mul]; omega

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; exact Nat.add_le_add_iff_left

theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]

theorem PosRat.addNat_one_inj {x y : PosRat} (h : PosRat.addNat 1 x = PosRat.addNat 1 y) : x = y := by
  have := congrArg PosRat.subOne h
  rwa [PosRat.subOne_addNat_one, PosRat.subOne_addNat_one] at this

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

theorem PosRat.subOne_lt_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x < PosRat.subOne y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.subOne_le_subOne hy hx]

theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound; change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound; change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), Nat.mul_le_mul_left 2⟩

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]

theorem PosRat.half_lt_half {x y : PosRat} : PosRat.half x < PosRat.half y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.half_le_half]

theorem PosRat.double_lt_double {x y : PosRat} : PosRat.double x < PosRat.double y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.double_le_double]

theorem PosRat.le_double (x : PosRat) : x ≤ PosRat.double x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ 2 * a.num * a.den) = true
  rw [decide_eq_true_iff, Nat.mul_assoc]; omega

theorem PosRat.half_le_self (x : PosRat) : PosRat.half x ≤ x := by
  have h := PosRat.le_double (PosRat.half x); rwa [PosRat.double_half] at h

theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_halfOne : PosRat.half PosRat.halfOne = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_quarter : PosRat.double PosRat.quarter = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_two : PosRat.addNat 1 PosRat.two = PosRat.three := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_three : PosRat.addNat 1 PosRat.three = PosRat.four := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_halfOne : PosRat.addNat 1 PosRat.halfOne = PosRat.threeHalves := by apply Quotient.sound; change _ = _; decide
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.two_lt_three : PosRat.two < PosRat.three := by change decide (3 * 1 ≤ 2 * 1) = false; decide
theorem PosRat.three_lt_four : PosRat.three < PosRat.four := by change decide (4 * 1 ≤ 3 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
theorem PosRat.quarter_lt_halfOne : PosRat.quarter < PosRat.halfOne := by change decide (1 * 4 ≤ 1 * 2) = false; decide
theorem PosRat.quarter_le_halfOne : PosRat.quarter ≤ PosRat.halfOne := PosRat.le_of_lt PosRat.quarter_lt_halfOne
theorem PosRat.halfOne_lt_threeQuarters : PosRat.halfOne < PosRat.threeQuarters := by change decide (3 * 2 ≤ 1 * 4) = false; decide
theorem PosRat.threeQuarters_lt_one : PosRat.threeQuarters < PosRat.one := by change decide (1 * 4 ≤ 3 * 1) = false; decide
theorem PosRat.threeQuarters_le_one : PosRat.threeQuarters ≤ PosRat.one := PosRat.le_of_lt PosRat.threeQuarters_lt_one
theorem PosRat.one_lt_threeHalves : PosRat.one < PosRat.threeHalves := by change decide (3 * 1 ≤ 1 * 2) = false; decide
theorem PosRat.threeHalves_lt_two : PosRat.threeHalves < PosRat.two := by change decide (2 * 2 ≤ 3 * 1) = false; decide

theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by
  rw [← PosRat.half_two, PosRat.half_le_half]

theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]

theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h

theorem PosRat.one_lt_double_of_halfOne_lt {t : PosRat} (h : PosRat.halfOne < t) :
    PosRat.one < PosRat.double t := by
  rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr h

theorem PosRat.halfOne_lt_mid_one (a : PosRat) : PosRat.halfOne < PosRat.mid a PosRat.one := by
  refine Quotient.inductionOn a fun q => ?_
  change decide ((q.num * 1 + 1 * q.den) * 2 ≤ 1 * (2 * (q.den * 1))) = false
  rw [decide_eq_false_iff_not]; have := q.hnum; omega

theorem PosRat.lt_subOne_double_of_mid_one_lt {a t : PosRat} (h : PosRat.mid a PosRat.one < t) :
    a < PosRat.subOne (PosRat.double t) := by
  have ht_half : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one a) h
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt ht_half
  rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1dt]
  have hmid_eq : PosRat.double (PosRat.mid a PosRat.one) = PosRat.addNat 1 a := by
    refine Quotient.inductionOn a fun q => ?_
    apply Quotient.sound
    change (2 * (q.num * 1 + 1 * q.den)) * q.den = (1 * q.den + q.num) * (2 * (q.den * 1))
    have h1 : q.num * 1 + 1 * q.den = 1 * q.den + q.num := by omega
    rw [h1, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm 2 ((1 * q.den + q.num) * q.den),
        Nat.mul_assoc, Nat.mul_comm q.den 2]
  rw [← hmid_eq]; exact PosRat.double_lt_double.mpr h

theorem PosRat.subOne_double_lt_self {t : PosRat} (h1 : PosRat.halfOne < t) (h2 : t < PosRat.one) :
    PosRat.subOne (PosRat.double t) < t := by
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt h1
  rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1dt]
  refine Quotient.inductionOn t (fun a h2 => ?_) h2
  change decide (1 * a.den ≤ a.num * 1) = false at h2; rw [decide_eq_false_iff_not] at h2
  change decide ((1 * a.den + a.num) * a.den ≤ (2 * a.num) * a.den) = false
  rw [decide_eq_false_iff_not]; intro hle
  have hle' := Nat.le_of_mul_le_mul_right hle a.hden; omega

def oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) : PosRat :=
  PosRat.mkQ (2 ^ n - 1) (2 ^ n)
    (by
      have h2 : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
        simpa using this
      omega)
    (Nat.pow_pos (by decide))

theorem oneMinusInvPow2_congr {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = b) :
    oneMinusInvPow2 a ha = oneMinusInvPow2 b hb := by subst h; rfl

theorem oneMinusInvPow2_one : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := by
  apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide

theorem oneMinusInvPow2_two : oneMinusInvPow2 2 (by decide) = PosRat.threeQuarters := by
  apply Quotient.sound; change (2 ^ 2 - 1) * 4 = 3 * 2 ^ 2; decide

theorem oneMinusInvPow2_lt_one (n : Nat) (hn : 1 ≤ n) : oneMinusInvPow2 n hn < PosRat.one := by
  change decide (1 * 2 ^ n ≤ (2 ^ n - 1) * 1) = false
  rw [decide_eq_false_iff_not]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide); omega

theorem double_oneMinusInvPow2_succ (n : Nat) (hn : 1 ≤ n) :
    PosRat.double (oneMinusInvPow2 (n + 1) (Nat.le_succ_of_le hn)) =
    PosRat.addNat 1 (oneMinusInvPow2 n hn) := by
  apply Quotient.sound
  change (2 * (2 ^ (n + 1) - 1)) * 2 ^ n = (1 * 2 ^ n + (2 ^ n - 1)) * 2 ^ (n + 1)
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [hpow]
  have hL : 1 * 2 ^ n + (2 ^ n - 1) = 2 * 2 ^ n - 1 := by omega
  rw [hL, Nat.mul_comm 2 (2 * 2 ^ n - 1), Nat.mul_assoc]

/-- Constructive order-preserving bijection of `Q_{> 0}` (`Homeo_+(Q_+)`). -/
structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have hfy : y ≤ x := by simpa [f.fwd_bwd] using f.mono hge
    rw [PosRat.le_antisymm h hfy]; exact PosRat.le_refl _

theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩

theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]

theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y :=
  f.fwd_lt_iff.mpr h

theorem PosHomeo.bwd_strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.bwd x < f.bwd y := by
  rw [← f.fwd_lt_iff, f.fwd_bwd, f.fwd_bwd]; exact h

def PosHomeo.id : PosHomeo where
  fwd x := x
  bwd x := x
  fwd_bwd _ := rfl
  bwd_fwd _ := rfl
  mono h := h

def PosHomeo.inv (f : PosHomeo) : PosHomeo where
  fwd := f.bwd
  bwd := f.fwd
  fwd_bwd := f.bwd_fwd
  bwd_fwd := f.fwd_bwd
  mono h := f.bwd_mono h

/-- Left-to-right composition `(u · v)(t) = v(u(t))`. -/
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd x := v.fwd (u.fwd x)
  bwd x := u.bwd (v.bwd x)
  fwd_bwd x := by rw [u.fwd_bwd, v.fwd_bwd]
  bwd_fwd x := by rw [v.bwd_fwd, u.bwd_fwd]
  mono h := v.mono (u.mono h)

def PosHomeo.conj (v w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp v.inv w) v

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · have hhalf : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr ht
      simp only [ht, ↓reduceIte, hhalf, PosRat.double_half]
    · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht
      have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t
      have h1sub : PosRat.one < PosRat.subOne t := by
        rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
      have hnot : ¬ (PosRat.subOne t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp h1sub
      simp only [ht, ↓reduceIte, hnot, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · have hd2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht
      simp only [ht, ↓reduceIte, hd2, PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have h2a : PosRat.two < PosRat.addNat 1 t := PosRat.two_lt_addNat_one_of_one_lt h1t
      have hnot : ¬ (PosRat.addNat 1 t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp h2a
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]
        have h2a : PosRat.double a ≤ PosRat.two := PosRat.double_le_two_iff.mpr ha
        have h2b : PosRat.two ≤ PosRat.addNat 1 b :=
          PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb))
        exact PosRat.le_trans h2a h2b
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hab

def genX : PosHomeo := genx.inv

def iterateHomeo (w : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | k + 1 => PosHomeo.comp (iterateHomeo w k) w

def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have hnot : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have hnot : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1t]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact hab
      · simp only [ha, hb, ↓reduceIte]
        exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      have h1a : PosRat.one < a := PosRat.lt_iff_not_le.mpr ha
      have h1b : PosRat.one < b := PosRat.lt_iff_not_le.mpr hb
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne h1a h1b).mpr hab))

def dOp (V : PosHomeo) : PosHomeo := PosHomeo.comp (PosHomeo.comp genx V) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, V => V
  | k + 1, V => dOp (dOpIter k V)

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

def betaFreeBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (iterateHomeo genX 2)

def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

def pr6UWire (dF : PosHomeo) : PosHomeo :=
  let H := PosHomeo.comp genX dF
  PosHomeo.comp
    (PosHomeo.comp (PosHomeo.comp H.inv genx) (liftHomeo (PosHomeo.comp H (iterateHomeo genx 2))))
    (iterateHomeo genX 3)

theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  by_cases h1 : t ≤ PosRat.one
  · have heq : t = PosRat.one := PosRat.le_antisymm h1 ht
    subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · change (if t ≤ PosRat.one then _ else _) = _; simp [h1]

theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := by
  change (if t ≤ PosRat.two then _ else _) = _; simp [ht]

theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  by_cases h2 : t ≤ PosRat.two
  · have heq : t = PosRat.two := PosRat.le_antisymm h2 ht
    subst heq; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
  · change (if t ≤ PosRat.two then _ else _) = _; simp [h2]

theorem genX_eval_addNat_one {u : PosRat} (hu : PosRat.one ≤ u) :
    genX.fwd (PosRat.addNat 1 u) = u := by
  have h2 : PosRat.two ≤ PosRat.addNat 1 u := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hu
  rw [genX_eval_ge_two h2, PosRat.subOne_addNat_one]

theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) :
    (liftHomeo w).fwd t = t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) :
    (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by
  have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.one then _ else _) = _; simp [hnot]

theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) :
    (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by
  rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]

theorem liftHomeo_bwd_addNat_one (w : PosHomeo) (u : PosRat) :
    (liftHomeo w).bwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.bwd u) := by
  have hnot : ¬ (PosRat.addNat 1 u ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one u)
  change (if PosRat.addNat 1 u ≤ PosRat.one then _ else _) = _
  simp only [hnot, ↓reduceIte, PosRat.subOne_addNat_one]

theorem genx_genX (t : PosRat) : genx.fwd (genX.fwd t) = t := genx.fwd_bwd t
theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genx.bwd_fwd t

theorem genx_ge_id (t : PosRat) : t ≤ genx.fwd t := by
  by_cases h : t ≤ PosRat.one
  · rw [genx_eval_le_one h]; exact PosRat.le_double t
  · rw [genx_eval_ge_one (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h))]; exact PosRat.le_addNat 1 t

theorem iterateHomeo_genx_addNat (k a : Nat) {t : PosRat} (ht : PosRat.one ≤ t) :
    (iterateHomeo genx k).fwd (PosRat.addNat a t) = PosRat.addNat (a + k) t := by
  induction k with
  | zero => simp [iterateHomeo, PosHomeo.id]
  | succ m ih =>
    change genx.fwd ((iterateHomeo genx m).fwd (PosRat.addNat a t)) = PosRat.addNat (a + (m + 1)) t
    rw [ih]
    have hge : PosRat.one ≤ PosRat.addNat (a + m) t := PosRat.le_trans ht (PosRat.le_addNat (a + m) t)
    rw [genx_eval_ge_one hge, PosRat.addNat_add]
    have heq : 1 + (a + m) = a + (m + 1) := by omega
    rw [heq]

def IsExpanding (w : PosHomeo) : Prop := ∀ t : PosRat, t ≤ w.fwd t
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def FixesGeHalf (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.halfOne ≤ t → w.fwd t = t

theorem isExpanding_id : IsExpanding PosHomeo.id := fun _ => PosRat.le_refl _
theorem isExpanding_genx : IsExpanding genx := genx_ge_id
theorem isExpanding_comp {u v : PosHomeo} (hu : IsExpanding u) (hv : IsExpanding v) :
    IsExpanding (PosHomeo.comp u v) := fun t => PosRat.le_trans (hu t) (hv (u.fwd t))
theorem isExpanding_iterate {w : PosHomeo} (hw : IsExpanding w) (k : Nat) :
    IsExpanding (iterateHomeo w k) := by
  induction k with | zero => exact isExpanding_id | succ _ ih => exact isExpanding_comp ih hw
theorem isExpanding_bwd_le {w : PosHomeo} (hw : IsExpanding w) (t : PosRat) : w.bwd t ≤ t := by
  have h := hw (w.bwd t); rwa [w.fwd_bwd] at h

/-- Exact canonical Thompson-`F` stack separation depth predicate for `x < 1`. -/
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h

theorem hasExactDSepStack_exists_of_le_oneMinusInvPow2 (dl : Nat) (hdl : 1 ≤ dl)
    (x : PosRat) (hx : x ≤ oneMinusInvPow2 dl hdl) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack x d := by
  induction dl with
  | zero => exfalso; omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, by decide, by decide, by decide,
              PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one 1 (by decide)), Or.inl rfl, fun _ => hx⟩
    · have hm1 : 1 ≤ m := by omega
      by_cases hle : x ≤ oneMinusInvPow2 m hm1
      · rcases ih hm1 hle with ⟨d, hd1, hdm, hds⟩
        exact ⟨d, hd1, Nat.le_succ_of_le hdm, hds⟩
      · have hgt : oneMinusInvPow2 m hm1 < x := PosRat.lt_iff_not_le.mpr hle
        refine ⟨m + 1, by omega, Nat.le_refl _, by omega,
                PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one (m + 1) hdl), Or.inr ?_, fun _ => hx⟩
        intro hsub; rw [oneMinusInvPow2_congr hsub hm1 (by omega)]; exact hgt

inductive FanStep : Type
  | dupLam   (w : PosHomeo) : FanStep
  | dupCommN (w : PosHomeo) : FanStep
  | dupCommP (w : PosHomeo) : FanStep

def applyFanStep (f : PosHomeo) : FanStep → PosHomeo
  | .dupLam w   => dupLamFan f w
  | .dupCommN w => PosHomeo.comp f w.inv
  | .dupCommP w => PosHomeo.comp f w

def evalFanTower (base : PosHomeo) : List FanStep → PosHomeo
  | [] => base
  | s :: rest => applyFanStep (evalFanTower base rest) s

def dupLamCount : List FanStep → Nat
  | [] => 0
  | .dupLam _ :: rest => dupLamCount rest + 1
  | .dupCommN _ :: rest => dupLamCount rest
  | .dupCommP _ :: rest => dupLamCount rest

def HalfBarrierScreened : List FanStep → PosRat → Prop
  | [], _ => False
  | .dupCommN w :: rest, y => HalfBarrierScreened rest (w.fwd y)
  | .dupCommP w :: rest, y => HalfBarrierScreened rest (w.bwd y)
  | .dupLam w :: rest, y => y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))

def barrierPt (fw : PosHomeo) (dl : Nat) : Option PosRat :=
  if h : 1 ≤ dl then some (fw.fwd (oneMinusInvPow2 dl h)) else none

theorem barrierPt_lt_fanPt (fw : PosHomeo) (dl : Nat) {b : PosRat}
    (hb : barrierPt fw dl = some b) : b < fw.fwd PosRat.one := by
  unfold barrierPt at hb
  by_cases h : 1 ≤ dl
  · rw [dif_pos h] at hb; cases hb; exact fw.strictMono (oneMinusInvPow2_lt_one dl h)
  · rw [dif_neg h] at hb; cases hb

theorem barrierPt_dupCommN (fw w : PosHomeo) (dl : Nat) :
    barrierPt (PosHomeo.comp fw w.inv) dl = (barrierPt fw dl).map w.bwd := by
  unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, PosHomeo.comp, PosHomeo.inv]

theorem barrierPt_dupCommP (fw w : PosHomeo) (dl : Nat) :
    barrierPt (PosHomeo.comp fw w) dl = (barrierPt fw dl).map w.fwd := by
  unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, PosHomeo.comp]

theorem barrierPt_dupLam_zero (fw w : PosHomeo) :
    barrierPt (dupLamFan fw w) 1 = some PosRat.one := by
  unfold barrierPt; rw [dif_pos (by decide)]; apply congrArg some
  change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd (oneMinusInvPow2 1 (by decide))) = PosRat.one
  rw [oneMinusInvPow2_one, genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
      liftHomeo_eval_le_one _ (PosRat.le_refl _)]

theorem barrierPt_dupLam_succ (fw w : PosHomeo) (dl : Nat) (hdl : 1 ≤ dl) :
    barrierPt (dupLamFan fw w) (dl + 1) =
    some (PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 dl hdl)))) := by
  unfold barrierPt; rw [dif_pos (Nat.le_succ_of_le hdl)]; apply congrArg some
  change (liftHomeo (PosHomeo.comp fw w.inv)).fwd
           (genx.fwd (oneMinusInvPow2 (dl + 1) (Nat.le_succ_of_le hdl))) = _
  rw [genx_eval_le_one (PosRat.le_of_lt (oneMinusInvPow2_lt_one (dl + 1) _)),
      double_oneMinusInvPow2_succ dl hdl, liftHomeo_eval_addNat_one]; rfl

theorem barrierPt_dupLam_ge_one (fw w : PosHomeo) (dl : Nat) :
    ∃ b : PosRat, barrierPt (dupLamFan fw w) (dl + 1) = some b ∧ PosRat.one ≤ b := by
  cases dl with
  | zero => exact ⟨PosRat.one, barrierPt_dupLam_zero fw w, PosRat.le_refl _⟩
  | succ m =>
    exact ⟨PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 (m + 1) (by omega)))),
           barrierPt_dupLam_succ fw w (m + 1) (by omega),
           PosRat.le_of_lt (PosRat.one_lt_addNat_one _)⟩

theorem theorem_halfBarrierScreened_iff_le_barrierPt (base : PosHomeo) (steps : List FanStep) :
    ∀ y : PosRat,
      HalfBarrierScreened steps y ↔
      ∃ b : PosRat, barrierPt (evalFanTower base steps) (dupLamCount steps) = some b ∧ y ≤ b := by
  induction steps with
  | nil =>
    intro y; simp only [HalfBarrierScreened, dupLamCount, barrierPt]
    exact ⟨fun h => False.elim h, fun ⟨_, hb, _⟩ => by simp at hb⟩
  | cons st rest ih =>
    intro y
    cases st with
    | dupCommN w =>
      change HalfBarrierScreened rest (w.fwd y) ↔
             ∃ b, barrierPt (PosHomeo.comp (evalFanTower base rest) w.inv) (dupLamCount rest) = some b ∧ y ≤ b
      rw [ih (w.fwd y), barrierPt_dupCommN]
      constructor
      · rintro ⟨b, hb, hle⟩
        refine ⟨w.bwd b, by rw [hb]; rfl, ?_⟩
        have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
      · rintro ⟨b', hb', hle⟩
        cases hb : barrierPt (evalFanTower base rest) (dupLamCount rest) with
        | none => rw [hb] at hb'; cases hb'
        | some b =>
          rw [hb] at hb'; cases hb'
          refine ⟨b, rfl, ?_⟩; have := w.mono hle; rwa [w.fwd_bwd] at this
    | dupCommP w =>
      change HalfBarrierScreened rest (w.bwd y) ↔
             ∃ b, barrierPt (PosHomeo.comp (evalFanTower base rest) w) (dupLamCount rest) = some b ∧ y ≤ b
      rw [ih (w.bwd y), barrierPt_dupCommP]
      constructor
      · rintro ⟨b, hb, hle⟩
        refine ⟨w.fwd b, by rw [hb]; rfl, ?_⟩
        have := w.mono hle; rwa [w.fwd_bwd] at this
      · rintro ⟨b', hb', hle⟩
        cases hb : barrierPt (evalFanTower base rest) (dupLamCount rest) with
        | none => rw [hb] at hb'; cases hb'
        | some b =>
          rw [hb] at hb'; cases hb'
          refine ⟨b, rfl, ?_⟩; have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
    | dupLam w =>
      change (y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))) ↔
             ∃ b, barrierPt (dupLamFan (evalFanTower base rest) w) (dupLamCount rest + 1) = some b ∧ y ≤ b
      cases hdl : dupLamCount rest with
      | zero =>
        rw [barrierPt_dupLam_zero]
        constructor
        · intro h
          rcases h with hy1 | hrest
          · exact ⟨PosRat.one, rfl, hy1⟩
          · rcases (ih _).mp hrest with ⟨b, hb, _⟩; rw [hdl] at hb; unfold barrierPt at hb; simp at hb
        · rintro ⟨b, hb, hle⟩; cases hb; exact Or.inl hle
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        rw [barrierPt_dupLam_succ (evalFanTower base rest) w (m + 1) hm1]
        have hbrest : barrierPt (evalFanTower base rest) (dupLamCount rest) =
            some ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
          rw [hdl]; unfold barrierPt; rw [dif_pos hm1]
        constructor
        · intro h
          refine ⟨PosRat.addNat 1 (w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1))), rfl, ?_⟩
          rcases h with hy1 | hrest
          · exact PosRat.le_trans hy1 (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
          · rcases (ih _).mp hrest with ⟨b, hb, hle⟩
            rw [hbrest] at hb; cases hb
            by_cases hy1 : y ≤ PosRat.one
            · exact PosRat.le_trans hy1 (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
            · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
              have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
                have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
              have hadd := (PosRat.addNat_le_addNat 1).mpr hsub
              rwa [PosRat.addNat_one_subOne h1y] at hadd
        · rintro ⟨b, hb, hle⟩; cases hb
          by_cases hy1 : y ≤ PosRat.one
          · exact Or.inl hy1
          · right; rw [ih]
            refine ⟨(evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1), hbrest, ?_⟩
            have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
            have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
              rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1y]; exact hle
            have := w.mono hsub; rwa [w.fwd_bwd] at this

theorem theorem_barrierPt_implies_exact_dSep_le_dupLam (fw : PosHomeo) (dl : Nat)
    (y b : PosRat) (hb : barrierPt fw dl = some b) (hy : y ≤ b) :
    1 ≤ dl ∧ ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack (fw.bwd y) d := by
  unfold barrierPt at hb
  by_cases h : 1 ≤ dl
  · rw [dif_pos h] at hb; cases hb
    have hle : fw.bwd y ≤ oneMinusInvPow2 dl h := by
      have hm := fw.bwd_mono hy; rwa [fw.bwd_fwd] at hm
    exact ⟨h, hasExactDSepStack_exists_of_le_oneMinusInvPow2 dl h (fw.bwd y) hle⟩
  · rw [dif_neg h] at hb; cases hb

/-! ### Part 1.2: Exact Active Fan-Interval Algebra `FanIntv` -/

/-- Exact open-closed active barrier interval `(lo, hi]` of a fan node:
    `lo = none` represents `(0, hi]` (when `dl = 0`), and `lo = some b` represents `(b, hi]`
    (when `dl >= 1` and `barrierPt = some b`). Constructive `DecidableEq` (ZERO `Classical.choice`!). -/
structure FanIntv where
  lo : Option PosRat
  hi : PosRat
  deriving DecidableEq

def FanIntv.unit : FanIntv := ⟨none, PosRat.one⟩

def FanIntv.WF (I : FanIntv) : Prop :=
  ∀ b : PosRat, I.lo = some b → b < I.hi

def mapIntv (w : PosHomeo) (I : FanIntv) : FanIntv :=
  ⟨I.lo.map w.fwd, w.fwd I.hi⟩

def bwdIntv (w : PosHomeo) (I : FanIntv) : FanIntv :=
  mapIntv w.inv I

def shiftUpIntv (I : FanIntv) : FanIntv :=
  ⟨some (match I.lo with | none => PosRat.one | some b => PosRat.addNat 1 b),
   PosRat.addNat 1 I.hi⟩

def IntvDisjoint (I J : FanIntv) : Prop :=
  (∃ bJ : PosRat, J.lo = some bJ ∧ I.hi ≤ bJ) ∨
  (∃ bI : PosRat, I.lo = some bI ∧ J.hi ≤ bI)

def IntvGeOne (I : FanIntv) : Prop :=
  ∃ b : PosRat, I.lo = some b ∧ PosRat.one ≤ b

def IntvHiLeOne (I : FanIntv) : Prop :=
  I.hi ≤ PosRat.one

def isHiLeOneBool (I : FanIntv) : Bool := PosRat.leBool I.hi PosRat.one

def isGeOneBool (I : FanIntv) : Bool :=
  match I.lo with
  | none => false
  | some b => PosRat.leBool PosRat.one b

theorem isHiLeOneBool_iff (I : FanIntv) : isHiLeOneBool I = true ↔ IntvHiLeOne I := Iff.rfl

theorem isGeOneBool_iff (I : FanIntv) : isGeOneBool I = true ↔ IntvGeOne I := by
  unfold isGeOneBool IntvGeOne
  cases h : I.lo with
  | none => simp
  | some b =>
    constructor
    · intro hb; exact ⟨b, rfl, hb⟩
    · rintro ⟨b', hb', h1⟩; cases hb'; exact h1

theorem intv_hiLeOne_not_geOne {I : FanIntv} (hwf : I.WF) (hhi : IntvHiLeOne I) : ¬ IntvGeOne I := by
  rintro ⟨b, hlo, h1b⟩
  have hlt := hwf b hlo
  exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_le_of_lt h1b (PosRat.lt_of_lt_of_le hlt hhi))

theorem intvDisjoint_symm {I J : FanIntv} (h : IntvDisjoint I J) : IntvDisjoint J I :=
  h.elim Or.inr Or.inl

theorem intvDisjoint_irrefl {I : FanIntv} (hwf : I.WF) : ¬ IntvDisjoint I I := by
  rintro (⟨b, hlo, hle⟩ | ⟨b, hlo, hle⟩) <;>
    exact PosRat.lt_irrefl b (PosRat.lt_of_lt_of_le (hwf b hlo) hle)

theorem intvDisjoint_ne {I J : FanIntv} (hwf : I.WF) (h : IntvDisjoint I J) : I ≠ J :=
  fun heq => intvDisjoint_irrefl hwf (heq ▸ h)

theorem intvDisjoint_of_hiLeOne_geOne {I J : FanIntv} (hI : IntvHiLeOne I) (hJ : IntvGeOne J) :
    IntvDisjoint I J := by
  rcases hJ with ⟨b, hlo, h1b⟩
  exact Or.inl ⟨b, hlo, PosRat.le_trans hI h1b⟩

theorem mapIntv_id (I : FanIntv) : mapIntv PosHomeo.id I = I := by
  cases I with | mk lo hi => cases lo <;> rfl

theorem mapIntv_comp (u v : PosHomeo) (I : FanIntv) :
    mapIntv (PosHomeo.comp u v) I = mapIntv v (mapIntv u I) := by
  cases I with | mk lo hi => cases lo <;> rfl

theorem mapIntv_bwdIntv (w : PosHomeo) (I : FanIntv) : mapIntv w (bwdIntv w I) = I := by
  cases I with
  | mk lo hi =>
    cases lo with
    | none => simp [mapIntv, bwdIntv, PosHomeo.inv, w.fwd_bwd]
    | some b => simp [mapIntv, bwdIntv, PosHomeo.inv, w.fwd_bwd]

theorem bwdIntv_mapIntv (w : PosHomeo) (I : FanIntv) : bwdIntv w (mapIntv w I) = I := by
  cases I with
  | mk lo hi =>
    cases lo with
    | none => simp [mapIntv, bwdIntv, PosHomeo.inv, w.bwd_fwd]
    | some b => simp [mapIntv, bwdIntv, PosHomeo.inv, w.bwd_fwd]

theorem mapIntv_inj (w : PosHomeo) {I J : FanIntv} (h : mapIntv w I = mapIntv w J) : I = J := by
  have := congrArg (bwdIntv w) h; rwa [bwdIntv_mapIntv, bwdIntv_mapIntv] at this

theorem mapIntv_wf (w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (mapIntv w I).WF := by
  intro b' hlo
  cases h : I.lo with
  | none => simp [mapIntv, h] at hlo
  | some b =>
    simp [mapIntv, h] at hlo; subst hlo
    exact w.strictMono (hwf b h)

theorem mapIntv_disjoint_iff (w : PosHomeo) (I J : FanIntv) :
    IntvDisjoint (mapIntv w I) (mapIntv w J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · cases hJ : J.lo with
      | none => simp [mapIntv, hJ] at hlo
      | some bJ =>
        simp [mapIntv, hJ] at hlo; subst hlo
        exact Or.inl ⟨bJ, hJ, w.fwd_le_iff.mp hle⟩
    · cases hI : I.lo with
      | none => simp [mapIntv, hI] at hlo
      | some bI =>
        simp [mapIntv, hI] at hlo; subst hlo
        exact Or.inr ⟨bI, hI, w.fwd_le_iff.mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩)
    · exact Or.inl ⟨w.fwd bJ, by simp [mapIntv, hlo], w.mono hle⟩
    · exact Or.inr ⟨w.fwd bI, by simp [mapIntv, hlo], w.mono hle⟩

theorem shiftUpIntv_wf {I : FanIntv} (hwf : I.WF) : (shiftUpIntv I).WF := by
  intro b hlo
  unfold shiftUpIntv at hlo ⊢; dsimp only at hlo ⊢
  cases h : I.lo with
  | none => rw [h] at hlo; cases hlo; exact PosRat.one_lt_addNat_one I.hi
  | some b0 => rw [h] at hlo; cases hlo; exact (PosRat.addNat_lt_addNat 1).mpr (hwf b0 h)

theorem shiftUpIntv_geOne (I : FanIntv) : IntvGeOne (shiftUpIntv I) := by
  unfold shiftUpIntv IntvGeOne; dsimp only
  cases I.lo with
  | none => exact ⟨PosRat.one, rfl, PosRat.le_refl _⟩
  | some b => exact ⟨PosRat.addNat 1 b, rfl, PosRat.le_of_lt (PosRat.one_lt_addNat_one b)⟩

theorem shiftUpIntv_inj {I J : FanIntv} (h : shiftUpIntv I = shiftUpIntv J) : I = J := by
  cases I with
  | mk loI hiI =>
    cases J with
    | mk loJ hiJ =>
      unfold shiftUpIntv at h; dsimp only at h
      have hhi : hiI = hiJ := PosRat.addNat_one_inj (congrArg FanIntv.hi h)
      have hlo_eq := congrArg FanIntv.lo h; dsimp only at hlo_eq
      cases loI with
      | none =>
        cases loJ with
        | none => subst hhi; rfl
        | some bJ =>
          injection hlo_eq with h1; dsimp only at h1
          exact False.elim (PosRat.lt_irrefl PosRat.one (h1 ▸ PosRat.one_lt_addNat_one bJ))
      | some bI =>
        cases loJ with
        | none =>
          injection hlo_eq with h1; dsimp only at h1
          exact False.elim (PosRat.lt_irrefl PosRat.one (h1.symm ▸ PosRat.one_lt_addNat_one bI))
        | some bJ =>
          injection hlo_eq with h1
          have hb := PosRat.addNat_one_inj h1
          subst hhi; subst hb; rfl

theorem shiftUpIntv_disjoint_iff (I J : FanIntv) :
    IntvDisjoint (shiftUpIntv I) (shiftUpIntv J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle
      cases hJ : J.lo with
      | none =>
        rw [hJ] at hlo; cases hlo
        exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one I.hi) hle))
      | some bJ =>
        rw [hJ] at hlo; cases hlo
        exact Or.inl ⟨bJ, hJ, (PosRat.addNat_le_addNat 1).mp hle⟩
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle
      cases hI : I.lo with
      | none =>
        rw [hI] at hlo; cases hlo
        exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one J.hi) hle))
      | some bI =>
        rw [hI] at hlo; cases hlo
        exact Or.inr ⟨bI, hI, (PosRat.addNat_le_addNat 1).mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩)
    · exact Or.inl ⟨PosRat.addNat 1 bJ, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩
    · exact Or.inr ⟨PosRat.addNat 1 bI, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩

/-- **UNIFIED `LN` INTERVAL FORMULA**: For ALL `dl : Nat` (`dl = 0` AND `dl >= 1`!),
    `dupLamFan fw w` maps `(barrierPt fw dl, fw(1)]` EXACTLY to `shiftUpIntv (bwdIntv w _)`! -/
theorem fanIntv_dupLamFan_eq_shiftUp (fw w : PosHomeo) (dl : Nat) :
    (⟨barrierPt (dupLamFan fw w) (dl + 1), (dupLamFan fw w).fwd PosRat.one⟩ : FanIntv) =
    shiftUpIntv (bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩) := by
  have hhi : (dupLamFan fw w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (fw.fwd PosRat.one)) := by
    change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]; rfl
  cases dl with
  | zero =>
    have h0 : barrierPt fw 0 = none := by unfold barrierPt; simp
    rw [barrierPt_dupLam_zero, hhi, h0]; rfl
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hbp : barrierPt fw (m + 1) = some (fw.fwd (oneMinusInvPow2 (m + 1) hm1)) := by
      unfold barrierPt; rw [dif_pos hm1]
    rw [barrierPt_dupLam_succ fw w (m + 1) hm1, hhi, hbp]; rfl

theorem fanIntv_dupCommP_eq_mapIntv (fw w : PosHomeo) (dl : Nat) :
    (⟨barrierPt (PosHomeo.comp fw w) dl, (PosHomeo.comp fw w).fwd PosRat.one⟩ : FanIntv) =
    mapIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by
  rw [barrierPt_dupCommP]; rfl

theorem fanIntv_dupCommN_eq_bwdIntv (fw w : PosHomeo) (dl : Nat) :
    (⟨barrierPt (PosHomeo.comp fw w.inv) dl, (PosHomeo.comp fw w.inv).fwd PosRat.one⟩ : FanIntv) =
    bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by
  rw [barrierPt_dupCommN]; rfl


/-! ============================================================================
    SECTION 2: Concrete S8S10 `OpNet` Machine (ALL 9/9 Core Rules), Exact Unified
               Bridge Laws, & `beta` Wire-Floor Preservation (`Attacking obsNet2`!)
    ============================================================================ -/

inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.ClosedAt (k : Nat) : UTLC → Prop
  | .var i => i < k
  | .lam b => b.ClosedAt (k + 1)
  | .app f a => f.ClosedAt k ∧ a.ClosedAt k

structure ClosedTerm where
  term   : UTLC
  closed : term.ClosedAt 0

inductive PosTag where | lam | lapp | nfrcPos | eraPos | dupPos deriving DecidableEq, Repr
inductive NegTag where | app | frc | nfrcNeg | eraNeg | dupNeg deriving DecidableEq, Repr
inductive NodeTag where | posTag (t : PosTag) | negTag (t : NegTag) deriving DecidableEq, Repr

def isFanTag (tg : NodeTag) : Prop := tg = .posTag .dupPos ∨ tg = .negTag .dupNeg

inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  | sock (sid : Nat)
  deriving DecidableEq, Repr

structure OpNode where
  id      : Nat
  tag     : NodeTag
  origin  : Nat
  fanWire : PosHomeo
  baseJ   : Nat
  tower   : List FanStep

def OpNode.fanPt (nd : OpNode) : PosRat := nd.fanWire.fwd PosRat.one
def OpNode.dl (nd : OpNode) : Nat := dupLamCount nd.tower
def OpNode.betaPt (nd : OpNode) : Option PosRat := barrierPt nd.fanWire nd.dl
def OpNode.fanIntv (nd : OpNode) : FanIntv := ⟨nd.betaPt, nd.fanPt⟩

theorem OpNode.fanIntv_wf (nd : OpNode) : nd.fanIntv.WF :=
  fun _ hb => barrierPt_lt_fanPt nd.fanWire nd.dl hb

structure OpWire where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : PosHomeo

structure OpNet where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode :=
  nodes.find? (fun nd => nd.id == nid)

def pnQueryWire (u v : OpNode) (em : OpWire) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp u.fanWire em.weight) v.fanWire.inv

inductive OpPlug where | port (ep : PortEndpoint) | var (dbIdx : Nat)

structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) :
    OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, orig, PosHomeo.id, 0, []⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)

def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : PosHomeo) :
    OpCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesOp (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) PosHomeo.id
  | [(ep, k)] =>
    st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    let st2 := st1.addWire srcEp (.node dupId .p0) PosHomeo.id
    let st3 := st2.addWire (.node dupId .p1) ep1 (iterateHomeo genx k1)
    wireVarUsesOp (.node dupId .p2) rest st3

def compileOpRec (t : UTLC) (st : OpCompileState) :
    OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesOp (.node lid .p1) boundUses st3
    (.port (.node lid .p0), freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileOpRec fn st1
    let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateOpNet (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  let res := compileOpRec ct.term st0
  let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root PosHomeo.id
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩

inductive PNKind where | ann | comm deriving DecidableEq, Repr

def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire :=
  ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep

def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest

def contractSockets4Op (ws : List OpWire) : List OpWire :=
  contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))

def stepOpStage1 (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) :
    OpNet × Option PNKind :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := bridgeOf net.eventClock w
      let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if w.fwd u.fanPt = v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := PosHomeo.comp v.fanWire w.inv
        let wP := PosHomeo.comp u.fanWire w
        let tN := FanStep.dupCommN w :: v.tower
        let tP := FanStep.dupCommP w :: u.tower
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ ::
          ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w
      let tNew := FanStep.dupCommP w :: u.tower
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ::
        ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w
      let tNew := FanStep.dupLam w :: v.tower
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepOpNet (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) :
    OpNet × Option PNKind :=
  let (st1, pn) := stepOpStage1 bridgeOf net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, pn)

def runOpSched (bridgeOf : Nat → PosHomeo → PosHomeo) :
    OpNet → List (Nat × Nat) → OpNet × List (Option PNKind)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, pn) := stepOpNet bridgeOf net uid vid
    let (netF, pns) := runOpSched bridgeOf net1 rest
    (netF, pn :: pns)

structure OpNetFreshWF (net : OpNet) : Prop where
  idLt   : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodup  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ net.wires,
    (∀ id sl, e.src = .node id sl → id < net.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < net.nextId)

def FanTowerConsistent (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, isFanTag nd.tag →
    ∀ t : PosRat, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t

def PosFanHasDupLam (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl

def FanIntervalDisjoint (u v : OpNode) (em : OpWire) : Prop :=
  em.weight.fwd u.fanPt = v.fanPt ∨
  (∃ bv : PosRat, v.betaPt = some bv ∧ em.weight.fwd u.fanPt ≤ bv) ∨
  (∃ bu : PosRat, u.betaPt = some bu ∧ v.fanPt ≤ em.weight.fwd bu)

theorem fanIntervalDisjoint_of_intvDisjOrEq {u v : OpNode} {em : OpWire}
    (h : mapIntv em.weight u.fanIntv = v.fanIntv ∨ IntvDisjoint (mapIntv em.weight u.fanIntv) v.fanIntv) :
    FanIntervalDisjoint u v em := by
  rcases h with heq | hdisj
  · left; exact congrArg FanIntv.hi heq
  · rcases hdisj with ⟨bv, hlo, hle⟩ | ⟨bu', hlo, hle⟩
    · exact Or.inr (Or.inl ⟨bv, hlo, hle⟩)
    · cases hbu : u.betaPt with
      | none => simp [mapIntv, OpNode.fanIntv, hbu] at hlo
      | some bu =>
        simp [mapIntv, OpNode.fanIntv, hbu] at hlo; subst hlo
        exact Or.inr (Or.inr ⟨bu, hbu, hle⟩)

def IsNonBetaStep (net : OpNet) (uid vid : Nat) : Prop :=
  ∀ u v : OpNode, findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
    ¬ (u.tag = .posTag .lam ∧ v.tag = .negTag .app)

def IsNonBetaTrace (bridgeOf : Nat → PosHomeo → PosHomeo) : OpNet → List (Nat × Nat) → Prop
  | _, [] => True
  | net, (uid, vid) :: rest =>
    IsNonBetaStep net uid vid ∧ IsNonBetaTrace bridgeOf (stepOpNet bridgeOf net uid vid).1 rest

/-! ### Part 2.1: Generic Transitive Socket-Contraction Combinator -/

private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩
    | false =>
      rw [hpx] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩

theorem contractOneSocketOp_rel (sid : Nat) (ws : List OpWire)
    (R : PortEndpoint → PortEndpoint → PosHomeo → Prop)
    (htrans : ∀ a c w1 w2, R a (.sock sid) w1 → R (.sock sid) c w2 → R a c (PosHomeo.comp w1 w2))
    (hws : ∀ e ∈ ws, R e.src e.dst e.weight) :
    ∀ e ∈ contractOneSocketOp sid ws, R e.src e.dst e.weight := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; exact hws e (List.mem_filter.mp he).1
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; exact hws e (List.mem_filter.mp he).1
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; exact hws e (List.mem_filter.mp he).1
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc
          obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout
          have h1d : e1.dst = .sock sid := beq_iff_eq.mp h1b
          have h2s : e2.src = .sock sid := beq_iff_eq.mp h2b
          exact htrans e1.src e2.dst e1.weight e2.weight (h1d ▸ hws e1 h1m) (h2s ▸ hws e2 h2m)
        · exact hws e (List.mem_filter.mp hrest).1

theorem contractSockets4Op_rel (ws : List OpWire)
    (R : PortEndpoint → PortEndpoint → PosHomeo → Prop)
    (htrans : ∀ s a c w1 w2, R a (.sock s) w1 → R (.sock s) c w2 → R a c (PosHomeo.comp w1 w2))
    (hws : ∀ e ∈ ws, R e.src e.dst e.weight) :
    ∀ e ∈ contractSockets4Op ws, R e.src e.dst e.weight :=
  contractOneSocketOp_rel 3 _ R (htrans 3)
    (contractOneSocketOp_rel 2 _ R (htrans 2)
      (contractOneSocketOp_rel 1 _ R (htrans 1)
        (contractOneSocketOp_rel 0 _ R (htrans 0) hws)))

private theorem contractOneSocketOp_no_sid (sid : Nat) (ws : List OpWire) :
    ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none =>
    intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none =>
      intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; have hf := (List.mem_filter.mp he).2
        simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop; exact hloop
        · have hf := (List.mem_filter.mp hrest).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf

private theorem contractSockets4Op_noSock (ws : List OpWire)
    (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) :
    ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k
  have hkeep : ∀ (s : Nat) (ws' : List OpWire) (P : PortEndpoint → Prop),
      (∀ w ∈ ws', P w.src ∧ P w.dst) → ∀ w ∈ contractOneSocketOp s ws', P w.src ∧ P w.dst :=
    fun s ws' P h => contractOneSocketOp_rel s ws' (fun a b _ => P a ∧ P b) (fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) h
  by_cases h3 : k = 3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · by_cases h2 : k = 2
    · subst h2; exact hkeep 3 _ (· ≠ .sock 2) (contractOneSocketOp_no_sid 2 _) e he
    · by_cases h1 : k = 1
      · subst h1; exact hkeep 3 _ (· ≠ .sock 1) (hkeep 2 _ (· ≠ .sock 1) (contractOneSocketOp_no_sid 1 _)) e he
      · by_cases h0 : k = 0
        · subst h0; exact hkeep 3 _ (· ≠ .sock 0) (hkeep 2 _ (· ≠ .sock 0) (hkeep 1 _ (· ≠ .sock 0) (contractOneSocketOp_no_sid 0 _))) e he
        · have hk4 : 4 ≤ k := by omega
          exact contractSockets4Op_rel ws (fun a b _ => a ≠ .sock k ∧ b ≠ .sock k)
            (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) (fun w hw => hge4 w hw k hk4) e he

private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat)
    (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) :
    ∀ e ∈ contractSockets4Op ws,
      (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) :=
  contractSockets4Op_rel ws
    (fun a b _ => (∀ id sl, a = .node id sl → id < bound) ∧ (∀ id sl, b = .node id sl → id < bound))
    (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws

/-! ### Part 2.2: Exact Unified Bridge Laws (BOTH `betaFreeBridge` AND `nativeBetaBridge`!) -/

/-- Exact bridge contract satisfied by BOTH `betaFreeBridge` and `nativeBetaBridge`:
    `∀ t ≥ 1, B.bwd t = 1 + w.bwd t`! -/
def BridgeExactShift (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop :=
  ∀ (k : Nat) (w : PosHomeo) (t : PosRat), PosRat.one ≤ t →
    (bridgeOf k w).bwd t = PosRat.addNat 1 (w.bwd t)

/-- **SECTION 2 HEADLINE 1 (`theorem_both_bridges_exact_bwd_and_shift_laws`)**:
    UNIVERSAL UNIFIED BRIDGE IDENTITY FOR BOTH `betaFreeBridge` AND `nativeBetaBridge`!
    For EVERY `w : PosHomeo` and BOTH bridges `B ∈ {betaFreeBridge w, nativeBetaBridge w}`:
      1. `∀ t ≥ 1, B.bwd t = 1 + w.bwd t` (EXACT inverse shift on `[1, infty)`);
      2. `∀ t ≥ 1, 1 < B.bwd t` (argument-to-binder bridge `B^-1` maps `[1, infty)` strictly above `1`);
      3. `∀ s ≥ w.bwd 1, B.fwd (1 + s) = w.fwd s` (EXACT forward shift above `1 + w^-1(1)`);
      4. `∀ y ≥ 1 + w.bwd 1, 1 ≤ B.fwd y` (explaining why `w(beta(P)) >= 1` survives `beta` even when `w(1) < 1`!);
      5. `∀ I : FanIntv, IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I)`;
      6. `∀ I : FanIntv, (∃ b, I.lo = some b ∧ w.bwd 1 ≤ b) → mapIntv B (shiftUpIntv I) = mapIntv w I`! -/
theorem betaFreeBridge_exactShift : BridgeExactShift (fun _ => betaFreeBridge) := by
  intro _ w t ht
  change (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd t)
  rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]

theorem nativeBetaBridge_exactShift : BridgeExactShift (fun _ => nativeBetaBridge) := by
  intro k w t ht
  dsimp only; unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change genx.fwd (w.bwd t) = PosRat.addNat 1 (w.bwd t)
    have h1w : PosRat.one ≤ w.bwd t := by
      have hm := w.bwd_mono (PosRat.le_trans hw ht); rwa [w.bwd_fwd] at hm
    exact genx_eval_ge_one h1w
  · rw [if_neg hw]
    exact betaFreeBridge_exactShift k w t ht

theorem theorem_both_bridges_exact_bwd_and_shift_laws
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    (k : Nat) (w : PosHomeo) :
    let B := bridgeOf k w
    (∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t)) ∧
    (∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t) ∧
    (∀ s : PosRat, w.bwd PosRat.one ≤ s → B.fwd (PosRat.addNat 1 s) = w.fwd s) ∧
    (∀ y : PosRat, PosRat.addNat 1 (w.bwd PosRat.one) ≤ y → PosRat.one ≤ B.fwd y) ∧
    (∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I)) ∧
    (∀ I : FanIntv, I.WF → (∃ b, I.lo = some b ∧ w.bwd PosRat.one ≤ b) →
      mapIntv B (shiftUpIntv I) = mapIntv w I) := by
  intro B
  have h1 : ∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t) := hBr k w
  have h2 : ∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t := fun t ht => by
    rw [h1 t ht]; exact PosRat.one_lt_addNat_one _
  have h3 : ∀ s : PosRat, w.bwd PosRat.one ≤ s → B.fwd (PosRat.addNat 1 s) = w.fwd s := fun s hs => by
    have hwge : PosRat.one ≤ w.fwd s := by have hm := w.mono hs; rwa [w.fwd_bwd] at hm
    have hb := h1 (w.fwd s) hwge
    rw [w.bwd_fwd] at hb
    rw [← hb, B.fwd_bwd]
  have h4 : ∀ y : PosRat, PosRat.addNat 1 (w.bwd PosRat.one) ≤ y → PosRat.one ≤ B.fwd y := fun y hy => by
    have hlow : B.fwd (PosRat.addNat 1 (w.bwd PosRat.one)) = PosRat.one := by
      rw [h3 (w.bwd PosRat.one) (PosRat.le_refl _), w.fwd_bwd]
    rw [← hlow]; exact B.mono hy
  have h5 : ∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I) := by
    intro I hwf ⟨b, hlo, h1b⟩
    cases I with
    | mk loI hiI =>
      dsimp only at hlo; subst hlo
      have h1hi : PosRat.one ≤ hiI := PosRat.le_of_lt (PosRat.lt_of_le_of_lt h1b (hwf b rfl))
      simp only [bwdIntv, mapIntv, shiftUpIntv, PosHomeo.inv, Option.map]
      rw [h1 b h1b, h1 hiI h1hi]
  have h6 : ∀ I : FanIntv, I.WF → (∃ b, I.lo = some b ∧ w.bwd PosRat.one ≤ b) →
      mapIntv B (shiftUpIntv I) = mapIntv w I := by
    intro I hwf ⟨b, hlo, hwb⟩
    cases I with
    | mk loI hiI =>
      dsimp only at hlo; subst hlo
      have hwhi : w.bwd PosRat.one ≤ hiI := PosRat.le_of_lt (PosRat.lt_of_le_of_lt hwb (hwf b rfl))
      simp only [mapIntv, shiftUpIntv, Option.map]
      rw [h3 b hwb, h3 hiI hwhi]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Part 2.3: Exact `beta` Wire-Floor Preservation (`PosFanWireBetaGeOne` & `LamBinderWireGeOne`, Closing `obsNet2`!) -/

def PosFanBetaGeOne (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos → ∃ b : PosRat, nd.betaPt = some b ∧ PosRat.one ≤ b

def PosFanWireBetaGeOne (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos →
    ∀ e ∈ net.wires, e.src = .node nd.id .p0 →
      ∃ b : PosRat, nd.betaPt = some b ∧ PosRat.one ≤ e.weight.fwd b

def LamBinderWireGeOne (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
    ∀ e ∈ net.wires, e.src = .node nd.id .p1 →
      PosRat.one ≤ e.weight.fwd PosRat.one

/-- Exact surviving `beta`-boundary contract (`BetaFloorSafe`) at a live `beta` redex `(u:L, v:A, em:w)`:
    1. Aux-port polarity orientation on `u` and `v` (`u.2`/`v.1` are negative inputs, `u.1`/`v.2` are positive outputs);
    2. There exists a required floor `r3 : PosRat` at `v.2` (`A.2`) such that:
       - every wire leaving `v.2` maps `r3` into `[1, infty)`;
       - any self-loop `u.1 -> u.2` maps `B.bwd 1` to `>= B.bwd r3`;
       - every `P.0` wire entering `u.2` maps `beta(P)` to `>= B.bwd r3` (matching `ExtSpine` at `L.2`!);
       - every `L'.1` (`L' != u`) wire entering `u.2` maps `1` to `>= B.bwd r3`. -/
def BetaFloorSafe (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : Prop :=
  ∀ u v : OpNode, ∀ em : OpWire,
    findOpNode net.nodes uid = some u →
    findOpNode net.nodes vid = some v →
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
    u.tag = .posTag .lam → v.tag = .negTag .app →
    let B := bridgeOf net.eventClock em.weight
    (∀ e ∈ net.wires, e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧
                      e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node vid .p2 ∧
                      ¬ (e.src = .node vid .p2 ∧ e.dst = .node uid .p2)) ∧
    ∃ r3 : PosRat,
      (∀ e ∈ net.wires, e.src = .node vid .p2 → PosRat.one ≤ e.weight.fwd r3) ∧
      (∀ e ∈ net.wires, e.src = .node uid .p1 → e.dst = .node uid .p2 →
        B.bwd r3 ≤ e.weight.fwd (B.bwd PosRat.one)) ∧
      (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd.tag = .posTag .dupPos →
        ∀ e ∈ net.wires, e.src = .node nd.id .p0 → e.dst = .node uid .p2 →
          ∃ b : PosRat, nd.betaPt = some b ∧ B.bwd r3 ≤ e.weight.fwd b) ∧
      (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd.tag = .posTag .lam →
        ∀ e ∈ net.wires, e.src = .node nd.id .p1 → e.dst = .node uid .p2 →
          B.bwd r3 ≤ e.weight.fwd PosRat.one)

/-- **SECTION 2 HEADLINE 2 (`theorem_stepOpNet_beta_preserves_p0_beta_floor_and_l1_floor`)**:
    ACROSS `beta` (FOR BOTH `betaFreeBridge` AND `nativeBetaBridge`!), UNDER THE EXACT
    `ExtSpine`-DERIVED BOUNDARY `BetaFloorSafe`:
      - `PosFanBetaGeOne` (`1 <= beta(P)`),
      - `PosFanWireBetaGeOne` (`1 <= e.weight(beta(P))` on EVERY `P.0` wire — EVEN WHEN `e.weight(1) < 1`!), AND
      - `LamBinderWireGeOne` (`1 <= e.weight(1)` on EVERY `L.1` wire)
    ARE 100% PRESERVED! -/
theorem theorem_stepOpNet_beta_preserves_p0_beta_floor_and_l1_floor
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    {net : OpNet} (hWF : OpNetFreshWF net)
    (hPB : PosFanBetaGeOne net) (hPW : PosFanWireBetaGeOne net) (hLW : LamBinderWireGeOne net)
    (uid vid : Nat) (hSafe : BetaFloorSafe bridgeOf net uid vid)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    PosFanBetaGeOne net' ∧ PosFanWireBetaGeOne net' ∧ LamBinderWireGeOne net' := by
  have hmemU : u ∈ net.nodes := (mem_of_find?_eq_some hfu).1
  have hmemV : v ∈ net.nodes := (mem_of_find?_eq_some hfv).1
  have huid : u.id = uid := beq_iff_eq.mp (mem_of_find?_eq_some hfu).2
  have hvid : v.id = vid := beq_iff_eq.mp (mem_of_find?_eq_some hfv).2
  have hne_uv : uid ≠ vid := by
    intro heq; rw [← huid, ← hvid] at heq
    have := hWF.nodup u hmemU v hmemV heq; rw [this, hvt] at hut; cases hut
  let B := bridgeOf net.eventClock em.weight
  rcases hSafe u v em hfu hfv hfm hut hvt with ⟨hPol, r3, hA2, hLoop, hP_L2, hL_L2⟩
  have hBinv1_ge1 : PosRat.one ≤ B.bwd PosRat.one :=
    PosRat.le_of_lt ((theorem_both_bridges_exact_bwd_and_shift_laws bridgeOf hBr net.eventClock em.weight).2.1 PosRat.one (PosRat.le_refl _))
  let bn := removeOpNodes uid vid net.nodes
  let srcFloor : PortEndpoint → PosRat := fun ep =>
    match ep with
    | .sock 0 => B.bwd PosRat.one
    | .sock 1 => B.bwd r3
    | .sock 2 => PosRat.one
    | .sock 3 => r3
    | .node id .p0 =>
      match findOpNode bn id with
      | some nd =>
        if nd.tag = .posTag .dupPos then
          match nd.betaPt with | some b => b | none => PosRat.one
        else PosRat.one
      | none => PosRat.one
    | _ => PosRat.one
  let dstFloor : PortEndpoint → PosRat := fun ep =>
    match ep with
    | .sock 0 => B.bwd PosRat.one
    | .sock 1 => B.bwd r3
    | .sock 2 => PosRat.one
    | .sock 3 => r3
    | _ => PosRat.one
  have hfindBn : ∀ nd ∈ bn, findOpNode bn nd.id = some nd := by
    intro nd hnd
    have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
    have hEx : ∀ (l : List OpNode), nd ∈ l → ∃ m, findOpNode l nd.id = some m := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        unfold findOpNode; simp only [List.find?]
        cases hxb : (x.id == nd.id) with
        | true => exact ⟨x, rfl⟩
        | false =>
          rcases List.mem_cons.mp hl with rfl | hxs
          · have hne : (nd.id == nd.id) = true := beq_iff_eq.mpr rfl
            rw [hxb] at hne; cases hne
          · exact ih hxs
    rcases hEx bn hnd with ⟨m, hm⟩
    obtain ⟨hmMem, hmId⟩ := mem_of_find?_eq_some hm
    have heq := hWF.nodup m (List.mem_filter.mp hmMem).1 nd hnd0 (beq_iff_eq.mp hmId)
    subst heq; exact hm
  have hsrcP : ∀ nd ∈ bn, nd.tag = .posTag .dupPos →
      ∃ b : PosRat, nd.betaPt = some b ∧ srcFloor (.node nd.id .p0) = b := by
    intro nd hnd ht
    rcases hPB nd (List.mem_filter.mp hnd).1 ht with ⟨b, hb, _⟩
    exact ⟨b, hb, by simp only [srcFloor, hfindBn nd hnd, ht, ↓reduceIte, hb]⟩
  let isActiveSrc : PortEndpoint → Prop := fun ep =>
    ep = .sock 0 ∨ ep = .sock 1 ∨ ep = .sock 2 ∨ ep = .sock 3 ∨
    (∃ nd ∈ bn, (nd.tag = .posTag .dupPos ∧ ep = .node nd.id .p0) ∨
                (nd.tag = .posTag .lam ∧ ep = .node nd.id .p1))
  let R : PortEndpoint → PortEndpoint → PosHomeo → Prop := fun src dst w =>
    isActiveSrc src → dstFloor dst ≤ w.fwd (srcFloor src)
  have hstepR : ∀ (s : Nat) (hs : s < 4) (ws : List OpWire),
      (∀ e ∈ ws, R e.src e.dst e.weight) →
      ∀ e ∈ contractOneSocketOp s ws, R e.src e.dst e.weight := by
    intro s hs ws hws
    refine contractOneSocketOp_rel s ws R (fun a c w1 w2 h1 h2 ha => ?_) hws
    have hact : isActiveSrc (.sock s) := by
      cases s with
      | zero => exact Or.inl rfl
      | succ s1 =>
        cases s1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ s2 =>
          cases s2 with
          | zero => exact Or.inr (Or.inr (Or.inl rfl))
          | succ s3 =>
            cases s3 with
            | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | succ _ => omega
    have hsd : srcFloor (.sock s) = dstFloor (.sock s) := by
      cases s with
      | zero => rfl
      | succ s1 =>
        cases s1 with
        | zero => rfl
        | succ s2 =>
          cases s2 with
          | zero => rfl
          | succ s3 =>
            cases s3 with
            | zero => rfl
            | succ _ => omega
    have h1' := h1 ha
    rw [← hsd] at h1'
    exact PosRat.le_trans (h2 hact) (w2.mono h1')
  have hdst_other : ∀ ep, ep ≠ .node uid .p1 → ep ≠ .node uid .p2 →
      ep ≠ .node vid .p1 → ep ≠ .node vid .p2 → (∀ k, ep ≠ .sock k) →
      dstFloor (detachAux4 uid vid ep) = PosRat.one := by
    intro ep h1 h2 h3 h4 hns
    have hdet : detachAux4 uid vid ep = ep := by
      unfold detachAux4
      simp [h1, h2, h3, h4]
    rw [hdet]
    cases ep with
    | root => rfl
    | node _ _ => rfl
    | sock k => exact False.elim (hns k rfl)
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  have hbwR : ∀ e ∈ bw, R e.src e.dst e.weight := by
    intro e he hact
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hp0 := hPol e0 he0
    have hns0 := hWF.noSock e0 he0
    dsimp only at hact ⊢
    -- Helper: compute `dstFloor (detachAux4 uid vid e0.dst)` for `e0.dst ≠ u.2`
    have hdst_ne_u2 : e0.dst ≠ .node uid .p2 → dstFloor (detachAux4 uid vid e0.dst) = PosRat.one := by
      intro hne_u2
      by_cases hdv1 : e0.dst = .node vid .p1
      · rw [hdv1]; simp [detachAux4, hne_uv.symm, dstFloor]
      · exact hdst_other e0.dst hp0.2.2.1 hne_u2 hdv1 hp0.2.2.2.1 (fun k => (hns0 k).2)
    -- Case split on `e0.src`:
    by_cases hsu1 : e0.src = .node uid .p1
    · have hds : detachAux4 uid vid e0.src = .sock 0 := by rw [hsu1]; simp [detachAux4]
      rw [hds]; change dstFloor (detachAux4 uid vid e0.dst) ≤ e0.weight.fwd (B.bwd PosRat.one)
      by_cases hdu2 : e0.dst = .node uid .p2
      · have hdd : detachAux4 uid vid e0.dst = .sock 1 := by rw [hdu2]; simp [detachAux4]
        rw [hdd]; exact hLoop e0 he0 hsu1 hdu2
      · rw [hdst_ne_u2 hdu2]
        have h1e := hLW u hmemU hut e0 he0 (by rw [huid]; exact hsu1)
        exact PosRat.le_trans h1e (e0.weight.mono hBinv1_ge1)
    · by_cases hsv2 : e0.src = .node vid .p2
      · have hds : detachAux4 uid vid e0.src = .sock 3 := by rw [hsv2]; simp [detachAux4, hne_uv.symm]
        rw [hds]; change dstFloor (detachAux4 uid vid e0.dst) ≤ e0.weight.fwd r3
        by_cases hdu2 : e0.dst = .node uid .p2
        · exact False.elim (hp0.2.2.2.2 ⟨hsv2, hdu2⟩)
        · rw [hdst_ne_u2 hdu2]; exact hA2 e0 he0 hsv2
      · have hds : detachAux4 uid vid e0.src = e0.src := by
          unfold detachAux4; simp [hsu1, hp0.1, hp0.2.1, hsv2]
        rw [hds] at hact ⊢
        rcases hact with h0 | h1 | h2 | h3 | ⟨nd, hndBn, hndCase⟩
        · exact False.elim ((hns0 0).1 h0)
        · exact False.elim ((hns0 1).1 h1)
        · exact False.elim ((hns0 2).1 h2)
        · exact False.elim ((hns0 3).1 h3)
        · have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hndBn).1
          have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
            have hf := (List.mem_filter.mp hndBn).2
            simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
          rcases hndCase with ⟨hPtag, hsrcEq⟩ | ⟨hLtag, hsrcEq⟩
          · obtain ⟨b, hb, hsf⟩ := hsrcP nd hndBn hPtag
            rw [hsrcEq, hsf]
            by_cases hdu2 : e0.dst = .node uid .p2
            · have hdd : detachAux4 uid vid e0.dst = .sock 1 := by rw [hdu2]; simp [detachAux4]
              rw [hdd]
              rcases hP_L2 nd hnd0 hndNe.1 hndNe.2 hPtag e0 he0 hsrcEq hdu2 with ⟨b', hb', hle⟩
              rw [hb] at hb'; cases hb'; exact hle
            · rw [hdst_ne_u2 hdu2]
              rcases hPW nd hnd0 hPtag e0 he0 hsrcEq with ⟨b', hb', hle⟩
              rw [hb] at hb'; cases hb'; exact hle
          · have hsf : srcFloor e0.src = PosRat.one := by rw [hsrcEq]
            rw [hsf]
            by_cases hdu2 : e0.dst = .node uid .p2
            · have hdd : detachAux4 uid vid e0.dst = .sock 1 := by rw [hdu2]; simp [detachAux4]
              rw [hdd]; exact hL_L2 nd hnd0 hndNe.1 hndNe.2 hLtag e0 he0 hsrcEq hdu2
            · rw [hdst_ne_u2 hdu2]; exact hLW nd hnd0 hLtag e0 he0 hsrcEq
  -- Now verify the two new stage-1 bridge wires satisfy `R`!
  let ws1 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw
  have hws1R : ∀ e ∈ ws1, R e.src e.dst e.weight := by
    intro e he hact
    rcases List.mem_cons.mp he with rfl | h1
    · change B.bwd PosRat.one ≤ B.bwd PosRat.one; exact PosRat.le_refl _
    · rcases List.mem_cons.mp h1 with rfl | h2
      · change r3 ≤ B.fwd (B.bwd r3); rw [B.fwd_bwd]; exact PosRat.le_refl _
      · exact hbwR e h2 hact
  have hwsFR : ∀ e ∈ contractSockets4Op ws1, R e.src e.dst e.weight :=
    hstepR 3 (by decide) _ (hstepR 2 (by decide) _ (hstepR 1 (by decide) _ (hstepR 0 (by decide) _ hws1R)))
  -- Unfold stepOpNet at our beta redex
  have hnet' : (stepOpNet bridgeOf net uid vid).1 =
      ⟨bn, contractSockets4Op ws1, net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  rw [hnet']
  have hnoSock' : ∀ e ∈ contractSockets4Op ws1, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
    refine contractSockets4Op_noSock ws1 fun e he k hk => ?_
    rcases List.mem_cons.mp he with rfl | h1
    · constructor <;> (intro h; cases h; omega)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · constructor <;> (intro h; cases h; omega)
      · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
        have hns := hWF.noSock e0 (List.mem_filter.mp he0f).1 k
        have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
          intro ep hep; unfold detachAux4
          split
          · intro h; cases h; omega
          · split
            · intro h; cases h; omega
            · split
              · intro h; cases h; omega
              · split
                · intro h; cases h; omega
                · exact hep
        exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  refine ⟨fun nd hnd ht => hPB nd (List.mem_filter.mp hnd).1 ht, ?_, ?_⟩
  · intro nd hnd ht e he hsrc
    obtain ⟨b, hb, hsf⟩ := hsrcP nd hnd ht
    have hact : isActiveSrc e.src := Or.inr (Or.inr (Or.inr (Or.inr ⟨nd, hnd, Or.inl ⟨ht, hsrc⟩⟩)))
    have hr := hwsFR e he hact
    have hdst1 : dstFloor e.dst = PosRat.one := by
      cases hd : e.dst with
      | root => rfl
      | node _ _ => rfl
      | sock k => exact False.elim ((hnoSock' e he k).2 hd)
    rw [hdst1, hsrc, hsf] at hr
    exact ⟨b, hb, hr⟩
  · intro nd hnd ht e he hsrc
    have hact : isActiveSrc e.src := Or.inr (Or.inr (Or.inr (Or.inr ⟨nd, hnd, Or.inr ⟨ht, hsrc⟩⟩)))
    have hr := hwsFR e he hact
    have hdst1 : dstFloor e.dst = PosRat.one := by
      cases hd : e.dst with
      | root => rfl
      | node _ _ => rfl
      | sock k => exact False.elim ((hnoSock' e he k).2 hd)
    have hsf : srcFloor e.src = PosRat.one := by rw [hsrc]
    rw [hdst1, hsf] at hr; exact hr


/-! ============================================================================
    SECTION 3: Constructive Ordered Commutation-Stack Context Typing
               (`OpNetContextTyping` via `PopCtx` + `CtxOracle` + `DisjSwapClosed`)
               CLOSING `obsNet1` ACROSS ALL `8/9` `NonBeta` RULES (`dl >= 1` vs `dl >= 1`!)
               AND CLOSING `LinearGeOneBeta` ACROSS `beta`!
    ============================================================================ -/

abbrev Ctx := List (FanIntv × Bool)
abbrev CtxOracle := FanIntv → Nat → Bool

def AllIntvWF (c : Ctx) : Prop := ∀ p ∈ c, p.1.WF
def AllHiLeOne (c : Ctx) : Prop := ∀ p ∈ c, IntvHiLeOne p.1
def AllGeOne (c : Ctx) : Prop := ∀ p ∈ c, IntvGeOne p.1
def SplitWF (c : Ctx) : Prop := ∀ p ∈ c, p.1.WF ∧ (IntvHiLeOne p.1 ∨ IntvGeOne p.1)

def lowPart (c : Ctx) : Ctx := c.filter (fun p => isHiLeOneBool p.1)
def highPart (c : Ctx) : Ctx := c.filter (fun p => isGeOneBool p.1)

def mapCtx (w : PosHomeo) (c : Ctx) : Ctx := c.map (fun p => (mapIntv w p.1, p.2))
def shiftUpCtx (c : Ctx) : Ctx := c.map (fun p => (shiftUpIntv p.1, p.2))

def tailOracle (I : FanIntv) (σ : CtxOracle) : CtxOracle :=
  fun J k => if J = I then σ J (k + 1) else σ J k

def shiftOracle (I : FanIntv) (b : Bool) (σ : CtxOracle) : CtxOracle :=
  fun J k => if J = I then (match k with | 0 => b | k' + 1 => σ J k') else σ J k

def mapOracle (w : PosHomeo) (σ : CtxOracle) : CtxOracle :=
  fun J k => σ (mapIntv w J) k

def shiftUpOracle (σ : CtxOracle) : CtxOracle :=
  fun J k => σ (shiftUpIntv J) k

def ConsistentWith : CtxOracle → Ctx → Prop
  | _, [] => True
  | σ, (I, b) :: rest => b = σ I 0 ∧ ConsistentWith (tailOracle I σ) rest

/-- Ordered commutation-stack pop relation: `(I, b)` is legally popped from `c` leaving `c'`,
    skipping ONLY intervals `J` strictly disjoint from `I` (`IntvDisjoint I J`). -/
inductive PopCtx (I : FanIntv) (b : Bool) : Ctx → Ctx → Prop
  | here (rest : Ctx) : PopCtx I b ((I, b) :: rest) rest
  | skip (J : FanIntv) (b' : Bool) {c c' : Ctx} :
      IntvDisjoint I J → PopCtx I b c c' → PopCtx I b ((J, b') :: c) ((J, b') :: c')

/-- Closure of a context predicate under swapping adjacent disjoint intervals. -/
def DisjSwapClosed (S : Ctx → Prop) : Prop :=
  ∀ (a d : Ctx) (I J : FanIntv) (b1 b2 : Bool),
    IntvDisjoint I J → S (a ++ (I, b1) :: (J, b2) :: d) → S (a ++ (J, b2) :: (I, b1) :: d)

theorem mapCtx_id (c : Ctx) : mapCtx PosHomeo.id c = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    change (mapIntv PosHomeo.id I, b) :: mapCtx PosHomeo.id rest = (I, b) :: rest
    rw [mapIntv_id, ih]

theorem mapCtx_comp (u v : PosHomeo) (c : Ctx) :
    mapCtx (PosHomeo.comp u v) c = mapCtx v (mapCtx u c) := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    change (mapIntv (PosHomeo.comp u v) I, b) :: mapCtx (PosHomeo.comp u v) rest =
      (mapIntv v (mapIntv u I), b) :: mapCtx v (mapCtx u rest)
    rw [mapIntv_comp, ih]

theorem mapCtx_bwd_fwd (w : PosHomeo) (c : Ctx) : mapCtx w.inv (mapCtx w c) = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [mapCtx, List.map]
    have h1 : mapIntv w.inv (mapIntv w I) = I := bwdIntv_mapIntv w I
    rw [h1]; exact congrArg ((I, b) :: ·) ih

theorem mapCtx_fwd_bwd (w : PosHomeo) (c : Ctx) : mapCtx w (mapCtx w.inv c) = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [mapCtx, List.map]
    have h1 : mapIntv w (mapIntv w.inv I) = I := mapIntv_bwdIntv w I
    rw [h1]; exact congrArg ((I, b) :: ·) ih

theorem mapCtx_append (w : PosHomeo) (a b : Ctx) : mapCtx w (a ++ b) = mapCtx w a ++ mapCtx w b :=
  List.map_append

theorem shiftUpCtx_append (a b : Ctx) : shiftUpCtx (a ++ b) = shiftUpCtx a ++ shiftUpCtx b :=
  List.map_append

theorem mapCtx_allIntvWF (w : PosHomeo) {c : Ctx} (h : AllIntvWF c) : AllIntvWF (mapCtx w c) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
  exact mapIntv_wf w (h p0 hp0)

theorem shiftUpCtx_allIntvWF {c : Ctx} (h : AllIntvWF c) : AllIntvWF (shiftUpCtx c) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
  exact shiftUpIntv_wf (h p0 hp0)

theorem shiftUpCtx_allGeOne (c : Ctx) : AllGeOne (shiftUpCtx c) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨p0, _, rfl⟩
  exact shiftUpIntv_geOne p0.1

theorem shiftUpCtx_inj {c1 c2 : Ctx} (h : shiftUpCtx c1 = shiftUpCtx c2) : c1 = c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 with | nil => rfl | cons _ _ => cases h
  | cons p1 r1 ih =>
    cases c2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p1 with ⟨I1, b1⟩; rcases p2 with ⟨I2, b2⟩
      simp only [shiftUpCtx, List.map] at h
      injection h with hp hr
      injection hp with hI hb
      rw [shiftUpIntv_inj hI, hb, ih hr]

/-- **CORE 4-LINE LEMMA (`popCtx_disjOrEq`)**: Any two intervals poppable from the SAME ordered
    commutation-stack `c` MUST be either IDENTICAL or STRICTLY DISJOINT! -/
theorem popCtx_disjOrEq {I1 I2 : FanIntv} {b1 b2 : Bool} {c c1 c2 : Ctx}
    (h1 : PopCtx I1 b1 c c1) (h2 : PopCtx I2 b2 c c2) :
    I1 = I2 ∨ IntvDisjoint I1 I2 := by
  induction h1 generalizing c2 with
  | here rest =>
    cases h2 with
    | here => exact Or.inl rfl
    | skip _ _ hdisj _ => exact Or.inr (intvDisjoint_symm hdisj)
  | skip J b' hdisj1 h1' ih =>
    cases h2 with
    | here => exact Or.inr hdisj1
    | skip _ _ _ h2' => exact ih h2'

theorem popCtx_unique {I : FanIntv} (hwf : I.WF) {b1 b2 : Bool} {c c1 c2 : Ctx}
    (h1 : PopCtx I b1 c c1) (h2 : PopCtx I b2 c c2) :
    b1 = b2 ∧ c1 = c2 := by
  induction h1 generalizing c2 with
  | here rest =>
    cases h2 with
    | here => exact ⟨rfl, rfl⟩
    | skip _ _ hdisj _ => exact False.elim (intvDisjoint_irrefl hwf hdisj)
  | skip J b' hdisj1 h1' ih =>
    cases h2 with
    | here => exact False.elim (intvDisjoint_irrefl hwf hdisj1)
    | skip _ _ _ h2' =>
      obtain ⟨hb, hc⟩ := ih h2'; exact ⟨hb, by rw [hc]⟩

theorem popCtx_diamond {I1 I2 : FanIntv} (hne : I1 ≠ I2) {b1 b2 : Bool} {c c1 c2 : Ctx}
    (h1 : PopCtx I1 b1 c c1) (h2 : PopCtx I2 b2 c c2) :
    IntvDisjoint I1 I2 ∧ ∃ c12 : Ctx, PopCtx I2 b2 c1 c12 ∧ PopCtx I1 b1 c2 c12 := by
  induction h1 generalizing c2 with
  | here rest =>
    cases h2 with
    | here => exact False.elim (hne rfl)
    | skip _ _ hdisj h2' =>
      exact ⟨intvDisjoint_symm hdisj, _, h2', PopCtx.here _⟩
  | skip J b' hdisj1 h1' ih =>
    cases h2 with
    | here =>
      exact ⟨hdisj1, _, PopCtx.here _, h1'⟩
    | skip _ _ hdisj2 h2' =>
      obtain ⟨hd12, c12, hp1, hp2⟩ := ih h2'
      exact ⟨hd12, (J, b') :: c12, PopCtx.skip J b' hdisj2 hp1, PopCtx.skip J b' hdisj1 hp2⟩

theorem popCtx_allIntvWF_out {I : FanIntv} {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') (hwf : AllIntvWF c) : AllIntvWF c' := by
  induction hpop with
  | here rest => intro p hp; exact hwf p (List.mem_cons_of_mem _ hp)
  | skip J b' _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hr
    · exact hwf _ (List.mem_cons_self ..)
    · exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) p hr

theorem popCtx_allIntvWF_in {I : FanIntv} {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') (hI : I.WF) (hwf : AllIntvWF c') : AllIntvWF c := by
  induction hpop with
  | here rest =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | hr
    · exact hI
    · exact hwf p hr
  | skip J b' _ _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | hr
    · exact hwf _ (List.mem_cons_self ..)
    · exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) p hr

theorem popCtx_mapCtx (w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') : PopCtx (mapIntv w I) b (mapCtx w c) (mapCtx w c') := by
  induction h with
  | here rest => exact PopCtx.here (mapCtx w rest)
  | skip J b' hdisj _ ih =>
    exact PopCtx.skip (mapIntv w J) b' ((mapIntv_disjoint_iff w I J).mpr hdisj) ih

theorem popCtx_bwdCtx (w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx (mapIntv w I) b (mapCtx w c) c') :
    ∃ c0 : Ctx, c' = mapCtx w c0 ∧ PopCtx I b c c0 := by
  have h1 := popCtx_mapCtx w.inv h
  rw [show mapIntv w.inv (mapIntv w I) = I from bwdIntv_mapIntv w I, mapCtx_bwd_fwd w c] at h1
  exact ⟨mapCtx w.inv c', (mapCtx_fwd_bwd w c').symm, h1⟩

theorem popCtx_shiftUpCtx {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') : PopCtx (shiftUpIntv I) b (shiftUpCtx c) (shiftUpCtx c') := by
  induction h with
  | here rest => exact PopCtx.here (shiftUpCtx rest)
  | skip J b' hdisj _ ih =>
    exact PopCtx.skip (shiftUpIntv J) b' ((shiftUpIntv_disjoint_iff I J).mpr hdisj) ih

theorem popCtx_cons_of_ne {I J : FanIntv} (hne : I ≠ J) {b b' : Bool} {rest c' : Ctx}
    (h : PopCtx I b ((J, b') :: rest) c') :
    ∃ r', c' = (J, b') :: r' ∧ PopCtx I b rest r' := by
  cases h with
  | here => exact False.elim (hne rfl)
  | skip _ _ _ h' => exact ⟨_, rfl, h'⟩

theorem popCtx_shiftUpCtx_inv {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx (shiftUpIntv I) b (shiftUpCtx c) c') :
    ∃ c1 : Ctx, c' = shiftUpCtx c1 ∧ PopCtx I b c c1 := by
  generalize hSI : shiftUpIntv I = SI at h
  generalize hsc : shiftUpCtx c = sc at h
  induction h generalizing c with
  | here rest =>
    cases c with
    | nil => simp [shiftUpCtx] at hsc
    | cons p r =>
      rcases p with ⟨J, b'⟩
      simp only [shiftUpCtx, List.map] at hsc
      injection hsc with hp hr
      injection hp with hJ hb
      have hIJ : I = J := shiftUpIntv_inj (hSI.trans hJ.symm)
      subst hIJ; subst hb; exact ⟨r, hr.symm, PopCtx.here r⟩
  | skip J b' hdisj hpop ih =>
    cases c with
    | nil => simp [shiftUpCtx] at hsc
    | cons p r =>
      rcases p with ⟨J0, b0⟩
      simp only [shiftUpCtx, List.map] at hsc
      injection hsc with hp hr
      injection hp with hJ hb
      subst hJ; subst hb
      obtain ⟨r1, hr1, h1⟩ := ih hr
      exact ⟨(J0, b0) :: r1, by simp [shiftUpCtx, hr1],
             PopCtx.skip J0 b0 ((shiftUpIntv_disjoint_iff I J0).mp (hSI ▸ hdisj)) h1⟩

theorem popCtx_shiftUpCtx_back {I : FanIntv} {b : Bool} {c c1 : Ctx}
    (h : PopCtx (shiftUpIntv I) b c (shiftUpCtx c1)) :
    ∃ c0 : Ctx, c = shiftUpCtx c0 ∧ PopCtx I b c0 c1 := by
  generalize heq : shiftUpCtx c1 = sc1 at h
  induction h generalizing c1 with
  | here rest =>
    subst heq
    exact ⟨(I, b) :: c1, rfl, PopCtx.here c1⟩
  | skip J b' hdisj hpop ih =>
    cases c1 with
    | nil => simp [shiftUpCtx] at heq
    | cons p r1 =>
      rcases p with ⟨J0, b0⟩
      simp only [shiftUpCtx, List.map] at heq
      injection heq with hp hr
      injection hp with hJ hb
      subst hJ; subst hb
      obtain ⟨r0, rfl, h0⟩ := ih hr
      exact ⟨(J0, b0) :: r0, rfl, PopCtx.skip J0 b0 ((shiftUpIntv_disjoint_iff I J0).mp hdisj) h0⟩

theorem disjSwapClosed_cons {S : Ctx → Prop} (hS : DisjSwapClosed S) (p : FanIntv × Bool) :
    DisjSwapClosed (fun xs => S (p :: xs)) := by
  intro a d I J b1 b2 hdisj h
  exact hS (p :: a) d I J b1 b2 hdisj h

theorem disjSwapClosed_iff_popCtx {S : Ctx → Prop} (hS : DisjSwapClosed S)
    {I : FanIntv} {b : Bool} {c c' : Ctx} (hpop : PopCtx I b c c') :
    S c ↔ S ((I, b) :: c') := by
  induction hpop generalizing S with
  | here rest => exact Iff.rfl
  | skip J b' hdisj hpop' ih =>
    have hcons : S ((J, b') :: _) ↔ S ((J, b') :: (I, b) :: _) :=
      ih (disjSwapClosed_cons hS (J, b'))
    constructor
    · intro hc
      have h1 := hcons.mp hc
      exact hS [] _ J I b' b (intvDisjoint_symm hdisj) h1
    · intro hc
      have h1 := hS [] _ I J b b' hdisj hc
      exact hcons.mpr h1

theorem disjSwapClosed_mapCtx (w : PosHomeo) {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => S (mapCtx w c)) := by
  intro a d I J b1 b2 hdisj h
  rw [mapCtx_append] at h ⊢
  exact hS (mapCtx w a) (mapCtx w d) (mapIntv w I) (mapIntv w J) b1 b2
    ((mapIntv_disjoint_iff w I J).mpr hdisj) h

theorem disjSwapClosed_shiftUp_img {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpCtx c0) := by
  intro a d I J b1 b2 hdisj ⟨c0, hc0, heq⟩
  -- Split `c0` at `a.length`
  have hsplit : ∀ (xs a' : Ctx) (I' J' : FanIntv) (b1' b2' : Bool) (d' : Ctx),
      a' ++ (I', b1') :: (J', b2') :: d' = shiftUpCtx xs →
      ∃ a0 d0 I0 J0, xs = a0 ++ (I0, b1') :: (J0, b2') :: d0 ∧
        a' = shiftUpCtx a0 ∧ d' = shiftUpCtx d0 ∧ I' = shiftUpIntv I0 ∧ J' = shiftUpIntv J0 := by
    intro xs a'
    induction a' generalizing xs with
    | nil =>
      intro I' J' b1' b2' d' h
      cases xs with
      | nil => simp [shiftUpCtx] at h
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [shiftUpCtx] at h
        | cons p2 r2 =>
          rcases p1 with ⟨I0, u1⟩; rcases p2 with ⟨J0, u2⟩
          simp only [List.nil_append, shiftUpCtx, List.map] at h
          injection h with h1 hrest; injection hrest with h2 hr
          injection h1 with hI hu1; injection h2 with hJ hu2
          subst hu1; subst hu2; exact ⟨[], r2, I0, J0, rfl, rfl, hr, hI, hJ⟩
    | cons hd tl ih =>
      intro I' J' b1' b2' d' h
      cases xs with
      | nil => simp [shiftUpCtx] at h
      | cons p0 r0 =>
        simp only [List.cons_append, shiftUpCtx, List.map] at h
        injection h with hhd htl
        obtain ⟨a0, d0, I0, J0, rfl, ha, hd', hI, hJ⟩ := ih r0 I' J' b1' b2' d' htl
        exact ⟨p0 :: a0, d0, I0, J0, rfl, by simp [shiftUpCtx, hhd, ha], hd', hI, hJ⟩
  obtain ⟨a0, d0, I0, J0, rfl, ha, hd', hI, hJ⟩ := hsplit c0 a I J b1 b2 d heq
  subst ha; subst hd'; subst hI; subst hJ
  have hdisj0 : IntvDisjoint I0 J0 := (shiftUpIntv_disjoint_iff I0 J0).mp hdisj
  refine ⟨a0 ++ (J0, b2) :: (I0, b1) :: d0, hS a0 d0 I0 J0 b1 b2 hdisj0 hc0, ?_⟩
  simp [shiftUpCtx]

-- Oracle algebra lemmas
theorem tailOracle_shiftOracle (I : FanIntv) (b : Bool) (σ : CtxOracle) :
    tailOracle I (shiftOracle I b σ) = σ := by
  funext J k; unfold tailOracle shiftOracle
  by_cases h : J = I <;> simp [h]

theorem tailOracle_comm {I J : FanIntv} (hne : I ≠ J) (σ : CtxOracle) :
    tailOracle I (tailOracle J σ) = tailOracle J (tailOracle I σ) := by
  funext K k; unfold tailOracle
  by_cases h1 : K = I
  · subst h1; simp [hne]
  · by_cases h2 : K = J <;> simp [h1, h2]

theorem tailOracle_mapOracle (w : PosHomeo) (I : FanIntv) (σ : CtxOracle) :
    tailOracle I (mapOracle w σ) = mapOracle w (tailOracle (mapIntv w I) σ) := by
  funext J k; unfold tailOracle mapOracle
  by_cases h : J = I
  · subst h; simp
  · have hne : mapIntv w J ≠ mapIntv w I := fun heq => h (mapIntv_inj w heq)
    simp [h, hne]

theorem tailOracle_shiftUpOracle (I : FanIntv) (σ : CtxOracle) :
    tailOracle I (shiftUpOracle σ) = shiftUpOracle (tailOracle (shiftUpIntv I) σ) := by
  funext J k; unfold tailOracle shiftUpOracle
  by_cases h : J = I
  · subst h; simp
  · have hne : shiftUpIntv J ≠ shiftUpIntv I := fun heq => h (shiftUpIntv_inj heq)
    simp [h, hne]

theorem consistentWith_mapCtx (w : PosHomeo) (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (mapOracle w σ) c ↔ ConsistentWith σ (mapCtx w c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [mapCtx, List.map, ConsistentWith, tailOracle_mapOracle]
    exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩

theorem consistentWith_shiftUpCtx (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (shiftUpOracle σ) c ↔ ConsistentWith σ (shiftUpCtx c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [shiftUpCtx, List.map, ConsistentWith, tailOracle_shiftUpOracle]
    exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩

theorem consistentWith_popCtx {I : FanIntv} (hwfI : I.WF) {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') (σ : CtxOracle) (hc : ConsistentWith σ c) :
    b = σ I 0 ∧ ConsistentWith (tailOracle I σ) c' := by
  induction hpop generalizing σ with
  | here rest => exact hc
  | skip J b' hdisj _ ih =>
    have hne : I ≠ J := intvDisjoint_ne hwfI hdisj
    rcases hc with ⟨hb', hrest⟩
    obtain ⟨hb, htr⟩ := ih (tailOracle J σ) hrest
    have hσI : tailOracle J σ I 0 = σ I 0 := by unfold tailOracle; simp [hne]
    rw [hσI] at hb
    refine ⟨hb, ?_, ?_⟩
    · unfold tailOracle; simp [hne.symm, hb']
    · rwa [tailOracle_comm hne] at htr

theorem consistentWith_append_disjKeys {cl ch : Ctx}
    (hdisj : ∀ p ∈ cl, ∀ q ∈ ch, p.1 ≠ q.1)
    {σ : CtxOracle} (hcl : ConsistentWith σ cl) (hch : ConsistentWith σ ch) :
    ConsistentWith σ (cl ++ ch) := by
  induction cl generalizing σ with
  | nil => exact hch
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    rcases hcl with ⟨hb, hr⟩
    refine ⟨hb, ih (fun p' hp' q hq => hdisj p' (List.mem_cons_of_mem _ hp') q hq) hr ?_⟩
    have hkeep : ∀ (xs : Ctx) (τ : CtxOracle), (∀ q ∈ xs, I ≠ q.1) →
        ConsistentWith τ xs → ConsistentWith (tailOracle I τ) xs := by
      intro xs
      induction xs with
      | nil => intro _ _ _; trivial
      | cons q qr ihq =>
        intro τ hne ⟨hqb, hqr⟩
        have hIq : q.1 ≠ I := (hne q (List.mem_cons_self ..)).symm
        refine ⟨?_, ?_⟩
        · unfold tailOracle; simp [hIq, hqb]
        · rw [tailOracle_comm hIq]
          exact ihq (tailOracle q.1 τ) (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hqr
    exact hkeep ch σ (fun q hq => hdisj (I, b) (List.mem_cons_self ..) q hq) hch

-- Low/High split lemmas for `LamGate` and `LN`!
theorem lowPart_append (a b : Ctx) : lowPart (a ++ b) = lowPart a ++ lowPart b := List.filter_append a b
theorem highPart_append (a b : Ctx) : highPart (a ++ b) = highPart a ++ highPart b := List.filter_append a b

theorem lowPart_of_allHiLeOne {c : Ctx} (h : AllHiLeOne c) : lowPart c = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isHiLeOneBool p.1 = true := (isHiLeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))
    simp only [lowPart, List.filter, hp]
    exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem highPart_of_allHiLeOne {c : Ctx} (hwf : AllIntvWF c) (h : AllHiLeOne c) : highPart c = [] := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isGeOneBool p.1 = false := by
      cases hg : isGeOneBool p.1 with
      | false => rfl
      | true =>
        exact False.elim (intv_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..))
          (h p (List.mem_cons_self ..)) ((isGeOneBool_iff p.1).mp hg))
    simp only [highPart, List.filter, hp]
    exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem lowPart_of_allGeOne {c : Ctx} (hwf : AllIntvWF c) (h : AllGeOne c) : lowPart c = [] := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isHiLeOneBool p.1 = false := by
      cases hl : isHiLeOneBool p.1 with
      | false => rfl
      | true =>
        exact False.elim (intv_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..))
          ((isHiLeOneBool_iff p.1).mp hl) (h p (List.mem_cons_self ..)))
    simp only [lowPart, List.filter, hp]
    exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem highPart_of_allGeOne {c : Ctx} (h : AllGeOne c) : highPart c = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isGeOneBool p.1 = true := (isGeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))
    simp only [highPart, List.filter, hp]
    exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem popCtx_geOne_split {I : FanIntv} (hIwf : I.WF) (hIge : IntvGeOne I) {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') :
    (SplitWF c → SplitWF c' ∧ lowPart c' = lowPart c ∧ PopCtx I b (highPart c) (highPart c')) ∧
    (SplitWF c' → SplitWF c) := by
  have hIhiF : isHiLeOneBool I = false := by
    cases h : isHiLeOneBool I with
    | false => rfl
    | true => exact False.elim (intv_hiLeOne_not_geOne hIwf ((isHiLeOneBool_iff I).mp h) hIge)
  have hIgeT : isGeOneBool I = true := (isGeOneBool_iff I).mpr hIge
  induction hpop with
  | here rest =>
    constructor
    · intro hsp
      refine ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), ?_, ?_⟩
      · simp [lowPart, List.filter, hIhiF]
      · simp only [highPart, List.filter, hIgeT]; exact PopCtx.here _
    · intro hsp p hp
      rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨hIwf, Or.inr hIge⟩
      · exact hsp p hr
  | skip J b' hdisj hpop' ih =>
    constructor
    · intro hsp
      have hspR : SplitWF _ := fun p hp => hsp p (List.mem_cons_of_mem _ hp)
      obtain ⟨hsp', hlow, hhigh⟩ := ih.1 hspR
      have hJsp := hsp (J, b') (List.mem_cons_self ..)
      refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hJsp; exact hsp' p hr, ?_, ?_⟩
      · unfold lowPart; simp only [List.filter]
        cases isHiLeOneBool J <;> simp [lowPart] at hlow ⊢ <;> exact hlow
      · unfold highPart; simp only [List.filter]
        cases hJg : isGeOneBool J with
        | false => exact hhigh
        | true => exact PopCtx.skip J b' hdisj hhigh
    · intro hsp p hp
      have hJsp := hsp (J, b') (List.mem_cons_self ..)
      have hsp' : SplitWF _ := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hp with rfl | hr
      · exact hJsp
      · exact ih.2 hsp' p hr

theorem popCtx_lift_from_highPart {I : FanIntv} (hIwf : I.WF) (hIge : IntvGeOne I) {b : Bool}
    {c h' : Ctx} (hsp : SplitWF c) (hpop : PopCtx I b (highPart c) h') :
    ∃ c' : Ctx, PopCtx I b c c' ∧ SplitWF c' ∧ lowPart c' = lowPart c ∧ highPart c' = h' := by
  induction c generalizing h' with
  | nil => simp [highPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨J, b'⟩
    have hJsp := hsp (J, b') (List.mem_cons_self ..)
    have hspR : SplitWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hJg : isGeOneBool J with
    | false =>
      have hJhi : IntvHiLeOne J := by
        rcases hJsp.2 with h1 | h2
        · exact h1
        · rw [(isGeOneBool_iff J).mpr h2] at hJg; cases hJg
      have hdisj : IntvDisjoint I J := intvDisjoint_symm (intvDisjoint_of_hiLeOne_geOne hJhi hIge)
      have hhigh : highPart ((J, b') :: rest) = highPart rest := by simp [highPart, List.filter, hJg]
      rw [hhigh] at hpop
      obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpop
      have hJhiT : isHiLeOneBool J = true := (isHiLeOneBool_iff J).mpr hJhi
      refine ⟨(J, b') :: rest', PopCtx.skip J b' hdisj hpR, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hr; exact hJsp; exact hspR' q hr
      · simp [lowPart, List.filter, hJhiT]; exact hlowR
      · simp [highPart, List.filter, hJg]; exact hhighR
    | true =>
      have hhigh : highPart ((J, b') :: rest) = (J, b') :: highPart rest := by simp [highPart, List.filter, hJg]
      rw [hhigh] at hpop
      cases hpop with
      | here =>
        have hIhiF : isHiLeOneBool I = false := by
          cases h : isHiLeOneBool I with
          | false => rfl
          | true => exact False.elim (intv_hiLeOne_not_geOne hIwf ((isHiLeOneBool_iff I).mp h) hIge)
        exact ⟨rest, PopCtx.here rest, hspR, by simp [lowPart, List.filter, hIhiF], rfl⟩
      | skip _ _ hdisj hpopR =>
        obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpopR
        have hJhiF : isHiLeOneBool J = false := by
          cases h : isHiLeOneBool J with
          | false => rfl
          | true => exact False.elim (intv_hiLeOne_not_geOne hJsp.1 ((isHiLeOneBool_iff J).mp h) ((isGeOneBool_iff J).mp hJg))
        refine ⟨(J, b') :: rest', PopCtx.skip J b' hdisj hpR, ?_, ?_, ?_⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hr; exact hJsp; exact hspR' q hr
        · simp [lowPart, List.filter, hJhiF]; exact hlowR
        · simp [highPart, List.filter, hJg]; exact hhighR

theorem disjSwapClosed_split_pred {Low High : Ctx → Prop}
    (hL : DisjSwapClosed Low) (hH : DisjSwapClosed High) :
    DisjSwapClosed (fun c => SplitWF c ∧ Low (lowPart c) ∧ High (highPart c)) := by
  intro a d I J b1 b2 hdisj ⟨hsp, hlow, hhigh⟩
  have hsp' : SplitWF (a ++ (J, b2) :: (I, b1) :: d) := by
    intro p hp
    rcases List.mem_append.mp hp with ha | hrest
    · exact hsp p (List.mem_append_left _ ha)
    · rcases List.mem_cons.mp hrest with rfl | hr1
      · exact hsp (J, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · rcases List.mem_cons.mp hr1 with rfl | hr2
        · exact hsp (I, b1) (List.mem_append_right _ (List.mem_cons_self ..))
        · exact hsp p (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2)))
  refine ⟨hsp', ?_, ?_⟩
  · rw [lowPart_append] at hlow ⊢
    unfold lowPart at hlow ⊢; simp only [List.filter] at hlow ⊢
    cases hIl : isHiLeOneBool I <;> cases hJl : isHiLeOneBool J <;> simp only [hIl, hJl] at hlow ⊢
    · exact hlow
    · exact hlow
    · exact hlow
    · exact hL (lowPart a) (lowPart d) I J b1 b2 hdisj hlow
  · rw [highPart_append] at hhigh ⊢
    unfold highPart at hhigh ⊢; simp only [List.filter] at hhigh ⊢
    cases hIg : isGeOneBool I <;> cases hJg : isGeOneBool J <;> simp only [hIg, hJg] at hhigh ⊢
    · exact hhigh
    · exact hhigh
    · exact hhigh
    · exact hH (highPart a) (highPart d) I J b1 b2 hdisj hhigh

/-! ### Part 3.1: `CtxTypingCert` & `HasOpNetContextTyping` Definition and Immediate `FanIntervalDisjoint` Closure! -/

def FanGate (ep0 ep1 ep2 : PortEndpoint) (I : FanIntv) (Valid : PortEndpoint → Ctx → Prop) : Prop :=
  ∀ c : Ctx, Valid ep0 c ↔ ∃ b : Bool, ∃ c' : Ctx, PopCtx I b c c' ∧ Valid (if b then ep2 else ep1) c'

structure CtxTypingCert (net : OpNet) where
  Valid      : PortEndpoint → Ctx → Prop
  wfCtx      : ∀ ep c, Valid ep c → AllIntvWF c
  swapClosed : ∀ ep, DisjSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ net.wires, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)
  fanLaw     : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) nd.fanIntv Valid
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app →
                 (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧
                 (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
                 (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
                 ∃ Low : Ctx → Prop,
                   (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧
                   DisjSwapClosed Low ∧
                   (∀ σ : CtxOracle, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, Valid (.node nd.id .p1) c ↔
                     SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, ∀ σ : CtxOracle,
                 ∃ c : Ctx, ConsistentWith σ c ∧ Valid (.node nd.id sl) c

def HasOpNetContextTyping (net : OpNet) : Prop := Nonempty (CtxTypingCert net)

/-- **SECTION 3 HEADLINE 1 (`theorem_contextTyping_implies_fanIntervalDisjoint_all_dl`)**:
    ON ANY `OpNet` CARRYING `HasOpNetContextTyping` (WITH NO `dl = 0` RESTRICTION AND NO `IsExpanding`
    RESTRICTION!), EVERY LIVE `P.0 -> N.0` WIRE `(u, v, em)` AUTOMATICALLY SATISFIES:
      1. `mapIntv em.weight u.fanIntv = v.fanIntv ∨ IntvDisjoint (mapIntv em.weight u.fanIntv) v.fanIntv`,
      2. `FanIntervalDisjoint u v em`!
    HENCE EVERY `dup_comm` (`em.weight(u.fanPt) != v.fanPt`, INCLUDING `dl >= 1` vs `dl >= 1`!)
    SATISFIES `HalfBarrierScreened` AND `1 <= d_sep_stack <= dupLamCount`! -/
theorem theorem_contextTyping_implies_fanIntervalDisjoint_all_dl
    {net : OpNet} (hCT : HasOpNetContextTyping net)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    (mapIntv em.weight u.fanIntv = v.fanIntv ∨ IntvDisjoint (mapIntv em.weight u.fanIntv) v.fanIntv) ∧
    FanIntervalDisjoint u v em := by
  rcases hCT with ⟨C⟩
  obtain ⟨c0, _, hc0⟩ := C.realizable u hu .p0 (fun _ _ => false)
  obtain ⟨bu, cu, hpopU, _⟩ := (C.fanLaw u hu (Or.inl hut) c0).mp hc0
  have hcV : C.Valid (.node v.id .p0) (mapCtx em.weight c0) := by
    have hw := (C.wireLaw em hem c0).mp; rw [hsrc, hdst] at hw; exact hw hc0
  obtain ⟨bv, cv, hpopV, _⟩ := (C.fanLaw v hv (Or.inr hvt) (mapCtx em.weight c0)).mp hcV
  have hpopU' := popCtx_mapCtx em.weight hpopU
  have hde := popCtx_disjOrEq hpopU' hpopV
  exact ⟨hde, fanIntervalDisjoint_of_intvDisjOrEq hde⟩

/-- Complete bridge from `FanTowerConsistent + HasOpNetContextTyping` directly to
    `HalfBarrierScreened` and `1 <= d_sep_stack <= dupLamCount` on ALL `dl` collisions! -/
theorem theorem_contextTyping_closes_halfBarrier_and_dSep
    {net : OpNet} (hT : FanTowerConsistent net) (hCT : HasOpNetContextTyping net)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0)
    (hcomm : em.weight.fwd u.fanPt ≠ v.fanPt) :
    (em.weight.fwd u.fanPt < v.fanPt ∧
      HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧
      1 ≤ v.dl ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
    (v.fanPt < em.weight.fwd u.fanPt ∧
      HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
      1 ≤ u.dl ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) := by
  have hdisj := (theorem_contextTyping_implies_fanIntervalDisjoint_all_dl hCT hu hv hem hut hvt hsrc hdst).2
  have huT := hT u hu (Or.inl hut)
  have hvT := hT v hv (Or.inr hvt)
  have hbetaEq : ∀ (f g : PosHomeo) (dl : Nat), (∀ t, f.fwd t = g.fwd t) → barrierPt f dl = barrierPt g dl := by
    intro f g dl hfg; unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, hfg]
  rcases hdisj with heq | ⟨bv, hbv, hle⟩ | ⟨bu, hbu, hle⟩
  · exact False.elim (hcomm heq)
  · left
    have hlt : em.weight.fwd u.fanPt < v.fanPt :=
      PosRat.lt_of_le_of_lt hle (barrierPt_lt_fanPt v.fanWire v.dl hbv)
    have hbvT : barrierPt (evalFanTower (iterateHomeo genx v.baseJ) v.tower) (dupLamCount v.tower) = some bv := by
      rw [← hbetaEq v.fanWire _ (dupLamCount v.tower) hvT]; exact hbv
    have hscr : HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) :=
      (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx v.baseJ) v.tower _).mpr ⟨bv, hbvT, hle⟩
    exact ⟨hlt, hscr, theorem_barrierPt_implies_exact_dSep_le_dupLam v.fanWire v.dl (em.weight.fwd u.fanPt) bv hbv hle⟩
  · right
    have hbu_lt : bu < u.fanPt := barrierPt_lt_fanPt u.fanWire u.dl hbu
    have hlt : v.fanPt < em.weight.fwd u.fanPt := PosRat.lt_of_le_of_lt hle (em.weight.strictMono hbu_lt)
    have hy_le : em.weight.bwd v.fanPt ≤ bu := by have hm := em.weight.bwd_mono hle; rwa [em.weight.bwd_fwd] at hm
    have hbuT : barrierPt (evalFanTower (iterateHomeo genx u.baseJ) u.tower) (dupLamCount u.tower) = some bu := by
      rw [← hbetaEq u.fanWire _ (dupLamCount u.tower) huT]; exact hbu
    have hscr : HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) :=
      (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx u.baseJ) u.tower _).mpr ⟨bu, hbuT, hy_le⟩
    exact ⟨hlt, hscr, theorem_barrierPt_implies_exact_dSep_le_dupLam u.fanWire u.dl (em.weight.bwd v.fanPt) bu hbu hy_le⟩

/-! ### Part 3.2: Step-by-Step Preservation of `HasOpNetContextTyping` Across ALL `8/9` `NonBeta` Rules! -/

def updateCtxValid (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) : PortEndpoint → Ctx → Prop
  | .sock 0 => Valid (.node uid .p1)
  | .sock 1 => Valid (.node uid .p2)
  | .sock 2 => Valid (.node vid .p1)
  | .sock 3 => Valid (.node vid .p2)
  | .node id sl =>
    if id = base then f0 sl
    else if id = base + 1 then f1 sl
    else if id = base + 2 then f2 sl
    else if id = base + 3 then f3 sl
    else Valid (.node id sl)
  | ep => Valid ep

private theorem updateCtxValid_old (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) {id : Nat} (hlt : id < base) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node id sl) = Valid (.node id sl) := by
  unfold updateCtxValid
  have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem updateCtxValid_new0 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node base sl) = f0 sl := by
  unfold updateCtxValid; exact if_pos rfl

private theorem updateCtxValid_new1 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node (base + 1) sl) = f1 sl := by
  unfold updateCtxValid; dsimp only
  have h0 : base + 1 ≠ base := Nat.ne_of_gt (Nat.lt_succ_self base)
  rw [if_neg h0, if_pos rfl]

private theorem updateCtxValid_new2 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node (base + 2) sl) = f2 sl := by
  unfold updateCtxValid; dsimp only
  have h0 : base + 2 ≠ base := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self base) (Nat.lt_succ_self (base + 1)))
  have h1 : base + 2 ≠ base + 1 := Nat.ne_of_gt (Nat.lt_succ_self (base + 1))
  rw [if_neg h0, if_neg h1, if_pos rfl]

private theorem updateCtxValid_new3 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node (base + 3) sl) = f3 sl := by
  unfold updateCtxValid; dsimp only
  have h0 : base + 3 ≠ base := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self base) (Nat.lt_succ_self (base + 1))) (Nat.lt_succ_self (base + 2)))
  have h1 : base + 3 ≠ base + 1 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (base + 1)) (Nat.lt_succ_self (base + 2)))
  have h2 : base + 3 ≠ base + 2 := Nat.ne_of_gt (Nat.lt_succ_self (base + 2))
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]

private theorem updateCtxValid_detachAux4 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (ep : PortEndpoint)
    (hnoSock : ∀ k : Nat, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < base) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (detachAux4 uid vid ep) = Valid ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0, beq_iff_eq.mp h0]; rfl
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1, beq_iff_eq.mp h1]; rfl
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2, beq_iff_eq.mp h2]; rfl
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3, beq_iff_eq.mp h3]; rfl
        · rw [if_neg h3]
          cases ep with
          | root => rfl
          | sock sid => exact False.elim (hnoSock sid rfl)
          | node id sl => exact updateCtxValid_old Valid uid vid base f0 f1 f2 f3 (hlt id sl rfl) sl

private theorem contractSockets4Op_wireLaw (ws : List OpWire) (Valid : PortEndpoint → Ctx → Prop)
    (hws : ∀ e ∈ ws, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)) :
    ∀ e ∈ contractSockets4Op ws, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c) :=
  contractSockets4Op_rel ws
    (fun a b w => ∀ c : Ctx, Valid a c ↔ Valid b (mapCtx w c))
    (fun _ a b w1 w2 h1 h2 c => by rw [h1 c, h2 (mapCtx w1 c), mapCtx_comp]) hws

private theorem baseWires_fresh_and_ctxLaw (net : OpNet) (hW : OpNetFreshWF net) (C : CtxTypingCert net)
    (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (extra : Nat) :
    let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
    let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    (∀ e ∈ bw, ∀ c : Ctx, V' e.src c ↔ V' e.dst (mapCtx e.weight c)) ∧
    (∀ e ∈ bw, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
    (∀ e ∈ bw, (∀ id sl, e.src = .node id sl → id < net.nextId + extra) ∧
               (∀ id sl, e.dst = .node id sl → id < net.nextId + extra)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e he c
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
    dsimp only
    rw [updateCtxValid_detachAux4 C.Valid uid vid net.nextId f0 f1 f2 f3 e0.src (fun k => (hns k).1) hlt.1,
        updateCtxValid_detachAux4 C.Valid uid vid net.nextId f0 f1 f2 f3 e0.dst (fun k => (hns k).2) hlt.2]
    exact C.wireLaw e0 he0 c
  · intro e he k hk
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
    have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
      intro ep hep; unfold detachAux4
      split
      · intro h; cases h; omega
      · split
        · intro h; cases h; omega
        · split
          · intro h; cases h; omega
          · split
            · intro h; cases h; omega
            · exact hep
    exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
    have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
        ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + extra := by
      intro ep hep id sl hdet; unfold detachAux4 at hdet
      split at hdet
      · cases hdet
      · split at hdet
        · cases hdet
        · split at hdet
          · cases hdet
          · split at hdet
            · cases hdet
            · have := hep id sl hdet; omega
    exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩

private theorem updateCtxValid_wf_swap (C : CtxTypingCert net) (uid vid : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop)
    (hwf0 : ∀ sl c, f0 sl c → AllIntvWF c) (hwf1 : ∀ sl c, f1 sl c → AllIntvWF c)
    (hwf2 : ∀ sl c, f2 sl c → AllIntvWF c) (hwf3 : ∀ sl c, f3 sl c → AllIntvWF c)
    (hsw0 : ∀ sl, DisjSwapClosed (f0 sl)) (hsw1 : ∀ sl, DisjSwapClosed (f1 sl))
    (hsw2 : ∀ sl, DisjSwapClosed (f2 sl)) (hsw3 : ∀ sl, DisjSwapClosed (f3 sl)) :
    let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
    (∀ ep c, V' ep c → AllIntvWF c) ∧ (∀ ep, DisjSwapClosed (V' ep)) := by
  constructor
  · intro ep c hc
    cases ep with
    | root => exact C.wfCtx .root c hc
    | sock k =>
      cases k with
      | zero => exact C.wfCtx _ c hc
      | succ k1 =>
        cases k1 with
        | zero => exact C.wfCtx _ c hc
        | succ k2 =>
          cases k2 with
          | zero => exact C.wfCtx _ c hc
          | succ k3 =>
            cases k3 with
            | zero => exact C.wfCtx _ c hc
            | succ _ => exact C.wfCtx _ c hc
    | node id sl =>
      dsimp only [updateCtxValid] at hc
      split at hc
      · exact hwf0 sl c hc
      · split at hc
        · exact hwf1 sl c hc
        · split at hc
          · exact hwf2 sl c hc
          · split at hc
            · exact hwf3 sl c hc
            · exact C.wfCtx _ c hc
  · intro ep
    cases ep with
    | root => exact C.swapClosed .root
    | sock k =>
      cases k with
      | zero => exact C.swapClosed _
      | succ k1 =>
        cases k1 with
        | zero => exact C.swapClosed _
        | succ k2 =>
          cases k2 with
          | zero => exact C.swapClosed _
          | succ k3 =>
            cases k3 with
            | zero => exact C.swapClosed _
            | succ _ => exact C.swapClosed _
    | node id sl =>
      dsimp only [updateCtxValid]
      split
      · exact hsw0 sl
      · split
        · exact hsw1 sl
        · split
          · exact hsw2 sl
          · split
            · exact hsw3 sl
            · exact C.swapClosed _

/-- **SECTION 3 HEADLINE 2 (`theorem_stepOpNet_nonBeta8_preserves_fullInv`)**:
    ALL `8/9` `NonBeta` CORE S8S10 RULES (`era`x5, `PA`, `LN`, `dup_ann`, `dup_comm` —
    INCLUDING ARBITRARY `dl >= 1` vs `dl >= 1` `dup_comm`!) UNCONDITIONALLY PRESERVE:
      `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasOpNetContextTyping`!
    THIS COMPLETELY CLOSES SPRINT 59D'S `obsNet1` ACROSS ALL `8/9` `NonBeta` RULES! -/
theorem theorem_stepOpNet_nonBeta8_preserves_fullInv
    (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet}
    (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (hCT : HasOpNetContextTyping net) (uid vid : Nat) (hNoBeta : IsNonBetaStep net uid vid) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasOpNetContextTyping net' := by
  rcases hCT with ⟨C⟩
  have hfall :
      let n' := { net with wires := contractSockets4Op net.wires }
      OpNetFreshWF n' ∧ FanTowerConsistent n' ∧ PosFanHasDupLam n' ∧ HasOpNetContextTyping n' :=
    ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
      contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
     hT, hP,
     ⟨⟨C.Valid, C.wfCtx, C.swapClosed, contractSockets4Op_wireLaw net.wires C.Valid C.wireLaw,
       C.fanLaw, C.appLaw, C.lamLaw, C.realizable⟩⟩⟩
  unfold stepOpNet stepOpStage1
  cases hfu : findOpNode net.nodes uid with
  | none => exact hfall
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none => exact hfall
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hfall
      | some em =>
        dsimp only
        obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
        obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
        obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
        have huid : u.id = uid := beq_iff_eq.mp hbu
        have hvid : v.id = vid := beq_iff_eq.mp hbv
        have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
        have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
        have hmLaw : ∀ c, C.Valid (.node uid .p0) c ↔ C.Valid (.node vid .p0) (mapCtx em.weight c) := by
          intro c; have h := C.wireLaw em hem c; rwa [hmsrc, hmdst] at h
        let bn := removeOpNodes uid vid net.nodes
        have hbnLt : ∀ nd ∈ bn, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
        have hbnNodup : ∀ a ∈ bn, ∀ b ∈ bn, a.id = b.id → a = b :=
          fun a ha b hb heq => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 heq
        have hbnT : ∀ nd ∈ bn, isFanTag nd.tag → ∀ t, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t :=
          fun nd h ht => hT nd (List.mem_filter.mp h).1 ht
        have hbnP : ∀ nd ∈ bn, nd.tag = .posTag .dupPos → 1 ≤ nd.dl :=
          fun nd h ht => hP nd (List.mem_filter.mp h).1 ht
        -- Helper to transport old-node Cert fields when `V'` agrees with `C.Valid` on `< net.nextId`:
        have mkOldLaws : ∀ (f0 f1 f2 f3 : PortSlot → Ctx → Prop),
            let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
            (∀ nd ∈ bn, isFanTag nd.tag → FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) nd.fanIntv V') ∧
            (∀ nd ∈ bn, nd.tag = .negTag .app → (∀ c, V' (.node nd.id .p1) c ↔ V' (.node nd.id .p0) c) ∧
                                                (∀ c, V' (.node nd.id .p2) c ↔ V' (.node nd.id .p0) c)) ∧
            (∀ nd ∈ bn, nd.tag = .posTag .lam →
              (∀ c, V' (.node nd.id .p2) c ↔ ∃ c0, V' (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
              ∃ Low : Ctx → Prop,
                (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
                (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
                (∀ c, V' (.node nd.id .p1) c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ V' (.node nd.id .p0) c0)) ∧
            (∀ nd ∈ bn, ∀ sl σ, ∃ c, ConsistentWith σ c ∧ V' (.node nd.id sl) c) := by
          intro f0 f1 f2 f3; dsimp only
          have hold : ∀ nd ∈ bn, ∀ sl, updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id sl) = C.Valid (.node nd.id sl) :=
            fun nd h sl => updateCtxValid_old C.Valid uid vid net.nextId f0 f1 f2 f3 (hbnLt nd h) sl
          refine ⟨fun nd h ht c => by
                    have hite : ∀ b : Bool, updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
                        (if b then .node nd.id .p2 else .node nd.id .p1) =
                        C.Valid (if b then .node nd.id .p2 else .node nd.id .p1) :=
                      fun b => by cases b <;> exact hold nd h _
                    simp only [hold nd h .p0, hite]; exact C.fanLaw nd (List.mem_filter.mp h).1 ht c,
                  fun nd h ht => by
                    have hA := C.appLaw nd (List.mem_filter.mp h).1 ht
                    exact ⟨fun c => by rw [hold nd h .p1, hold nd h .p0]; exact hA.1 c,
                           fun c => by rw [hold nd h .p2, hold nd h .p0]; exact hA.2 c⟩,
                  fun nd h ht => by
                    obtain ⟨h2, Low, hLow⟩ := C.lamLaw nd (List.mem_filter.mp h).1 ht
                    refine ⟨fun c => by rw [hold nd h .p2, hold nd h .p0]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1,
                            fun c => by rw [hold nd h .p1, hold nd h .p0]; exact hLow.2.2.2 c⟩,
                  fun nd h sl σ => by rw [hold nd h sl]; exact C.realizable nd (List.mem_filter.mp h).1 sl σ⟩
        -- Helper for trivial 2-era-node rules (`eraPos-app`, `eraPos-dupNeg`, `lam-eraNeg`, `dupPos-eraNeg`)
        let dF : PortSlot → Ctx → Prop := fun _ => C.Valid .root
        have h2era : ∀ (tg1 tg2 : NodeTag) (hF1 : ¬ isFanTag tg1) (hF2 : ¬ isFanTag tg2)
            (hA1 : tg1 ≠ .negTag .app) (hA2 : tg2 ≠ .negTag .app)
            (hL1 : tg1 ≠ .posTag .lam) (hL2 : tg2 ≠ .posTag .lam)
            (hP1 : tg1 ≠ .posTag .dupPos) (hP2 : tg2 ≠ .posTag .dupPos)
            (ep1 ep2 : PortEndpoint) (s1 s2 : PortEndpoint)
            (hR1 : ∀ σ, ∃ c, ConsistentWith σ c ∧ C.Valid ep1 c)
            (hR2 : ∀ σ, ∃ c, ConsistentWith σ c ∧ C.Valid ep2 c)
            (hEq1 : updateCtxValid C.Valid uid vid net.nextId (fun _ => C.Valid ep1) (fun _ => C.Valid ep2) dF dF s1 = C.Valid ep1)
            (hEq2 : updateCtxValid C.Valid uid vid net.nextId (fun _ => C.Valid ep1) (fun _ => C.Valid ep2) dF dF s2 = C.Valid ep2)
            (hs1k : ∀ k, 4 ≤ k → s1 ≠ .sock k) (hs2k : ∀ k, 4 ≤ k → s2 ≠ .sock k)
            (hs1l : ∀ id sl, s1 = .node id sl → id < net.nextId + 2) (hs2l : ∀ id sl, s2 = .node id sl → id < net.nextId + 2)
            (w1_dir w2_dir : Bool),
            let e1 := net.nextId; let e2 := net.nextId + 1
            let ns := ⟨e1, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, tg2, 0, PosHomeo.id, 0, []⟩ :: bn
            let nw1 : OpWire := if w1_dir then ⟨s1, .node e1 .p0, PosHomeo.id⟩ else ⟨.node e1 .p0, s1, PosHomeo.id⟩
            let nw2 : OpWire := if w2_dir then ⟨s2, .node e2 .p0, PosHomeo.id⟩ else ⟨.node e2 .p0, s2, PosHomeo.id⟩
            let ws := nw1 :: nw2 :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
            let net' : OpNet := ⟨ns, contractSockets4Op ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩
            OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasOpNetContextTyping net' := by
          intro tg1 tg2 hF1 hF2 hA1 hA2 hL1 hL2 hP1 hP2 ep1 ep2 s1 s2 hR1 hR2 hEq1 hEq2 hs1k hs2k hs1l hs2l w1_dir w2_dir
          dsimp only
          let f0 : PortSlot → Ctx → Prop := fun _ => C.Valid ep1
          let f1 : PortSlot → Ctx → Prop := fun _ => C.Valid ep2
          let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 dF dF
          have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid f0 f1 dF dF 2
          have hws := updateCtxValid_wf_swap C uid vid f0 f1 dF dF
            (fun _ => C.wfCtx ep1) (fun _ => C.wfCtx ep2) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
            (fun _ => C.swapClosed ep1) (fun _ => C.swapClosed ep2) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
          have hold := mkOldLaws f0 f1 dF dF
          have hV1 : ∀ sl, V' (.node net.nextId sl) = C.Valid ep1 :=
            fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId f0 f1 dF dF sl
          have hV2 : ∀ sl, V' (.node (net.nextId + 1) sl) = C.Valid ep2 :=
            fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId f0 f1 dF dF sl
          refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩⟩
          · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
            · dsimp only; omega
            · rcases List.mem_cons.mp h1 with rfl | h2
              · dsimp only; omega
              · have := hbnLt nd h2; dsimp only; omega
          · intro a ha b hb heq
            rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
            · rfl
            · rcases List.mem_cons.mp hb1 with rfl | hb2
              · dsimp only at heq; exfalso; omega
              · have := hbnLt b hb2; dsimp only at heq; exfalso; omega
            · rcases List.mem_cons.mp ha1 with rfl | ha2
              · dsimp only at heq; exfalso; omega
              · have := hbnLt a ha2; dsimp only at heq; exfalso; omega
            · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
              · rfl
              · have := hbnLt b hb2; dsimp only at heq; exfalso; omega
              · have := hbnLt a ha2; dsimp only at heq; exfalso; omega
              · exact hbnNodup a ha2 b hb2 heq
          · intro e he k hk
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir
              · exact ⟨fun h => (nomatch h), hs1k k hk⟩
              · exact ⟨hs1k k hk, fun h => (nomatch h)⟩
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir
                · exact ⟨fun h => (nomatch h), hs2k k hk⟩
                · exact ⟨hs2k k hk, fun h => (nomatch h)⟩
              · exact hbw.2.1 e h2 k hk
          · intro e he
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir
              · exact ⟨fun id sl h => by cases h; dsimp only; omega, hs1l⟩
              · exact ⟨hs1l, fun id sl h => by cases h; dsimp only; omega⟩
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir
                · exact ⟨fun id sl h => by cases h; dsimp only; omega, hs2l⟩
                · exact ⟨hs2l, fun id sl h => by cases h; dsimp only; omega⟩
              · exact hbw.2.2 e h2
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hF1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hF2 ht)
              · exact hbnT nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hP1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hP2 ht)
              · exact hbnP nd h2 ht
          · intro e he c
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapCtx_id, hV1]; dsimp only [V']; rw [hEq1])
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapCtx_id, hV2]; dsimp only [V']; rw [hEq2])
              · exact hbw.1 e h2 c
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hF1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hF2 ht)
              · exact hold.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hA1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hA2 ht)
              · exact hold.2.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hL1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hL2 ht)
              · exact hold.2.2.1 nd h2 ht
          · intro nd hnd sl σ
            rcases List.mem_cons.mp hnd with rfl | h1
            · rw [hV1 sl]; exact hR1 σ
            · rcases List.mem_cons.mp h1 with rfl | h2
              · rw [hV2 sl]; exact hR2 σ
              · exact hold.2.2.2 nd h2 sl σ
        -- Now case-split on ALL 8/9 NonBeta rules!
        cases hut : u.tag with
        | negTag _ => exact hfall
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hfall
          | negTag nt =>
            cases pt with
            | lapp => exact hfall
            | nfrcPos => exact hfall
            | eraPos =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                let V' := updateCtxValid C.Valid uid vid net.nextId dF dF dF dF
                have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid dF dF dF dF 0
                have hws := updateCtxValid_wf_swap C uid vid dF dF dF dF
                  (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
                  (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
                have hold := mkOldLaws dF dF dF dF
                exact ⟨⟨hbnLt, hbnNodup, contractSockets4Op_noSock _ hbw.2.1,
                        contractSockets4Op_wireLt _ _ (by simpa using hbw.2.2)⟩,
                       hbnT, hbnP,
                       ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' hbw.1,
                         hold.1, hold.2.1, hold.2.2.1, hold.2.2.2⟩⟩⟩
              | app =>
                exact h2era (.negTag .eraNeg) (.posTag .eraPos)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p1 σ)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p2 σ)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) true false
              | dupNeg =>
                exact h2era (.posTag .eraPos) (.posTag .eraPos)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p1 σ)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p2 σ)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) false false
            | lam =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.posTag .eraPos) (.negTag .eraNeg)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p1 σ)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p2 σ)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) false true
              | app =>
                exact False.elim (hNoBeta u v hfu hfv ⟨hut, hvt⟩)
              | dupNeg =>
                -- **RULE `LN` (`lam` vs `dupNeg`)**:
                dsimp only
                obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := C.lamLaw u hu hut
                rw [huid] at hL1 hL2
                have hVGate := C.fanLaw v hv (Or.inr hvt)
                rw [hvid] at hVGate
                let I_v : FanIntv := v.fanIntv
                let I_v' : FanIntv := bwdIntv em.weight I_v
                let I_new : FanIntv := shiftUpIntv I_v'
                have hIv_wf : I_v.WF := v.fanIntv_wf
                have hIv'_wf : I_v'.WF := mapIntv_wf em.weight.inv hIv_wf
                have hInew_wf : I_new.WF := shiftUpIntv_wf hIv'_wf
                have hInew_ge1 : IntvGeOne I_new := shiftUpIntv_geOne I_v'
                let fl0 : PortSlot → Ctx → Prop := fun sl c =>
                  match sl with
                  | .p0 => C.Valid (.node vid .p1) (mapCtx em.weight c)
                  | .p2 => ∃ c0, C.Valid (.node vid .p1) (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
                  | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid (.node vid .p1) (mapCtx em.weight c0)
                let fl1 : PortSlot → Ctx → Prop := fun sl c =>
                  match sl with
                  | .p0 => C.Valid (.node vid .p2) (mapCtx em.weight c)
                  | .p2 => ∃ c0, C.Valid (.node vid .p2) (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
                  | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid (.node vid .p2) (mapCtx em.weight c0)
                let ffP : PortSlot → Ctx → Prop := fun sl =>
                  match sl with | .p0 => C.Valid (.node uid .p1) | .p1 => fl0 .p1 | .p2 => fl1 .p1
                let ffN : PortSlot → Ctx → Prop := fun sl =>
                  match sl with | .p0 => C.Valid (.node uid .p2) | .p1 => fl0 .p2 | .p2 => fl1 .p2
                let V' := updateCtxValid C.Valid uid vid net.nextId fl0 fl1 ffP ffN
                have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid fl0 fl1 ffP ffN 4
                have hold := mkOldLaws fl0 fl1 ffP ffN
                have hV0 : ∀ sl, V' (.node net.nextId sl) = fl0 sl := fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
                have hV1 : ∀ sl, V' (.node (net.nextId + 1) sl) = fl1 sl := fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
                have hV2 : ∀ sl, V' (.node (net.nextId + 2) sl) = ffP sl := fun sl => updateCtxValid_new2 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
                have hV3 : ∀ sl, V' (.node (net.nextId + 3) sl) = ffN sl := fun sl => updateCtxValid_new3 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
                -- WF & DisjSwapClosed for fl0, fl1, ffP, ffN
                have hwf_fl : ∀ (ep : PortEndpoint) (sl : PortSlot) (c : Ctx),
                    (match sl with
                     | .p0 => C.Valid ep (mapCtx em.weight c)
                     | .p2 => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
                     | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid ep (mapCtx em.weight c0)) →
                    AllIntvWF c := by
                  intro ep sl c hc
                  cases sl with
                  | p0 =>
                    have h1 := mapCtx_allIntvWF em.weight.inv (C.wfCtx ep _ hc)
                    rwa [mapCtx_bwd_fwd] at h1
                  | p1 => intro p hp; exact (hc.1 p hp).1
                  | p2 =>
                    rcases hc with ⟨c0, hc0, rfl⟩
                    have h1 := mapCtx_allIntvWF em.weight.inv (C.wfCtx ep _ hc0)
                    rw [mapCtx_bwd_fwd] at h1; exact shiftUpCtx_allIntvWF h1
                have hsw_fl : ∀ (ep : PortEndpoint) (sl : PortSlot),
                    DisjSwapClosed (fun c =>
                      match sl with
                      | .p0 => C.Valid ep (mapCtx em.weight c)
                      | .p2 => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
                      | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid ep (mapCtx em.weight c0)) := by
                  intro ep sl
                  cases sl with
                  | p0 => exact disjSwapClosed_mapCtx em.weight (C.swapClosed ep)
                  | p2 => exact disjSwapClosed_shiftUp_img (disjSwapClosed_mapCtx em.weight (C.swapClosed ep))
                  | p1 =>
                    have hH : DisjSwapClosed (fun h => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ h = shiftUpCtx c0) :=
                      disjSwapClosed_shiftUp_img (disjSwapClosed_mapCtx em.weight (C.swapClosed ep))
                    intro a d I J b1 b2 hdisj ⟨hsp, hlow, c0, hhi, hc0⟩
                    have hres := disjSwapClosed_split_pred hLowSw hH a d I J b1 b2 hdisj ⟨hsp, hlow, ⟨c0, hc0, hhi⟩⟩
                    rcases hres with ⟨hsp', hlow', ⟨c0', hc0', hhi'⟩⟩
                    exact ⟨hsp', hlow', c0', hhi', hc0'⟩
                have hws := updateCtxValid_wf_swap C uid vid fl0 fl1 ffP ffN
                  (hwf_fl (.node vid .p1)) (hwf_fl (.node vid .p2))
                  (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fl _ .p1 | p2 => exact hwf_fl _ .p1)
                  (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fl _ .p2 | p2 => exact hwf_fl _ .p2)
                  (hsw_fl (.node vid .p1)) (hsw_fl (.node vid .p2))
                  (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact hsw_fl _ .p1 | p2 => exact hsw_fl _ .p1)
                  (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact hsw_fl _ .p2 | p2 => exact hsw_fl _ .p2)
                -- Realizability for fl0, fl1
                have hreal_fl : ∀ (ep : PortEndpoint), (∀ σ, ∃ c, ConsistentWith σ c ∧ C.Valid ep c) →
                    ∀ (sl : PortSlot) (σ : CtxOracle), ∃ c, ConsistentWith σ c ∧
                      (match sl with
                       | .p0 => C.Valid ep (mapCtx em.weight c)
                       | .p2 => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
                       | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid ep (mapCtx em.weight c0)) := by
                  intro ep hR sl σ
                  cases sl with
                  | p0 =>
                    obtain ⟨c1, hcon, hval⟩ := hR (mapOracle em.weight.inv σ)
                    refine ⟨mapCtx em.weight.inv c1, ?_, by rw [mapCtx_fwd_bwd]; exact hval⟩
                    exact (consistentWith_mapCtx em.weight.inv σ c1).mp hcon
                  | p2 =>
                    obtain ⟨c1, hcon, hval⟩ := hR (mapOracle em.weight.inv (shiftUpOracle σ))
                    let c0 := mapCtx em.weight.inv c1
                    have hc0_con : ConsistentWith (shiftUpOracle σ) c0 :=
                      (consistentWith_mapCtx em.weight.inv (shiftUpOracle σ) c1).mp hcon
                    exact ⟨shiftUpCtx c0, (consistentWith_shiftUpCtx σ c0).mp hc0_con,
                           c0, by rw [mapCtx_fwd_bwd]; exact hval, rfl⟩
                  | p1 =>
                    obtain ⟨cl, hcl_con, hcl_low⟩ := hLowR σ
                    obtain ⟨c1, h1_con, h1_val⟩ := hR (mapOracle em.weight.inv (shiftUpOracle σ))
                    let c0 := mapCtx em.weight.inv c1
                    have hc0_val : C.Valid ep (mapCtx em.weight c0) := by rw [mapCtx_fwd_bwd]; exact h1_val
                    have hc0_wf : AllIntvWF c0 := by
                      have := mapCtx_allIntvWF em.weight.inv (C.wfCtx ep _ hc0_val); rwa [mapCtx_bwd_fwd] at this
                    have hc0_con : ConsistentWith σ (shiftUpCtx c0) :=
                      (consistentWith_shiftUpCtx σ c0).mp ((consistentWith_mapCtx em.weight.inv (shiftUpOracle σ) c1).mp h1_con)
                    have hclB := hLowB cl hcl_low
                    have hsc_wf : AllIntvWF (shiftUpCtx c0) := shiftUpCtx_allIntvWF hc0_wf
                    have hsc_ge : AllGeOne (shiftUpCtx c0) := shiftUpCtx_allGeOne c0
                    refine ⟨cl ++ shiftUpCtx c0, consistentWith_append_disjKeys (fun p hp q hq heq => ?_) hcl_con hc0_con, ?_, ?_, c0, ?_, hc0_val⟩
                    · exact intv_hiLeOne_not_geOne (hclB.2 p hp) (hclB.1 p hp) (heq ▸ hsc_ge q hq)
                    · intro p hp; rcases List.mem_append.mp hp with hl | hr
                      · exact ⟨hclB.2 p hl, Or.inl (hclB.1 p hl)⟩
                      · exact ⟨hsc_wf p hr, Or.inr (hsc_ge p hr)⟩
                    · rw [lowPart_append, lowPart_of_allHiLeOne hclB.1, lowPart_of_allGeOne hsc_wf hsc_ge, List.append_nil]
                      exact hcl_low
                    · rw [highPart_append, highPart_of_allHiLeOne hclB.2 hclB.1, highPart_of_allGeOne hsc_ge, List.nil_append]
                -- Exact fanIntv identity for fP and fN
                have hfanNew : (⟨barrierPt (dupLamFan v.fanWire em.weight) (dupLamCount (FanStep.dupLam em.weight :: v.tower)),
                                (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = I_new :=
                  fanIntv_dupLamFan_eq_shiftUp v.fanWire em.weight v.dl
                -- Verify `FanGate` for `fP` and `fN`
                have hfN_gate : ∀ c, ffN .p0 c ↔ ∃ b c', PopCtx I_new b c c' ∧ (if b then ffN .p2 else ffN .p1) c' := by
                  intro c; dsimp only [ffN, fl0, fl1]
                  rw [hL2 c]
                  constructor
                  · rintro ⟨c0, hc0, rfl⟩
                    obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapCtx em.weight c0)).mp ((hmLaw c0).mp hc0)
                    change PopCtx I_v b _ _ at hpopV
                    rw [show I_v = mapIntv em.weight I_v' from (mapIntv_bwdIntv em.weight I_v).symm] at hpopV
                    obtain ⟨c1, rfl, hpop0⟩ := popCtx_bwdCtx em.weight hpopV
                    have hpopS : PopCtx I_new b (shiftUpCtx c0) (shiftUpCtx c1) := popCtx_shiftUpCtx hpop0
                    refine ⟨b, shiftUpCtx c1, hpopS, ?_⟩
                    cases b <;> exact ⟨c1, hvb, rfl⟩
                  · rintro ⟨b, c', hpop, hcb⟩
                    have hpop' : ∃ c1, c' = shiftUpCtx c1 ∧ C.Valid (if b then .node vid .p2 else .node vid .p1) (mapCtx em.weight c1) := by
                      cases b <;> rcases hcb with ⟨c1, hv1, rfl⟩ <;> exact ⟨c1, rfl, hv1⟩
                    rcases hpop' with ⟨c1, rfl, hvb⟩
                    obtain ⟨c0, rfl, hpop0⟩ := popCtx_shiftUpCtx_back hpop
                    refine ⟨c0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapCtx em.weight c1, ?_, hvb⟩), rfl⟩
                    have hp := popCtx_mapCtx em.weight hpop0
                    rwa [show mapIntv em.weight I_v' = I_v from mapIntv_bwdIntv em.weight I_v] at hp
                have hfP_gate : ∀ c, ffP .p0 c ↔ ∃ b c', PopCtx I_new b c c' ∧ (if b then ffP .p2 else ffP .p1) c' := by
                  intro c; dsimp only [ffP, fl0, fl1]
                  rw [hL1 c]
                  constructor
                  · rintro ⟨hsp, hlow, c0, hhi, hc0⟩
                    obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapCtx em.weight c0)).mp ((hmLaw c0).mp hc0)
                    change PopCtx I_v b _ _ at hpopV
                    rw [show I_v = mapIntv em.weight I_v' from (mapIntv_bwdIntv em.weight I_v).symm] at hpopV
                    obtain ⟨c1, rfl, hpop0⟩ := popCtx_bwdCtx em.weight hpopV
                    have hpopH : PopCtx I_new b (highPart c) (shiftUpCtx c1) := by rw [hhi]; exact popCtx_shiftUpCtx hpop0
                    obtain ⟨c', hpopC, hsp', hlow', hhi'⟩ := popCtx_lift_from_highPart hInew_wf hInew_ge1 hsp hpopH
                    refine ⟨b, c', hpopC, ?_⟩
                    cases b <;> exact ⟨hsp', by rw [hlow']; exact hlow, c1, hhi', hvb⟩
                  · rintro ⟨b, c', hpop, hcb⟩
                    have hb_unp : SplitWF c' ∧ Low (lowPart c') ∧ ∃ c1, highPart c' = shiftUpCtx c1 ∧
                        C.Valid (if b then .node vid .p2 else .node vid .p1) (mapCtx em.weight c1) := by
                      cases b <;> exact hcb
                    rcases hb_unp with ⟨hsp', hlow', c1, hhi', hvb⟩
                    have hsp : SplitWF c := (popCtx_geOne_split hInew_wf hInew_ge1 hpop).2 hsp'
                    obtain ⟨_, hlowEq, hpopH⟩ := (popCtx_geOne_split hInew_wf hInew_ge1 hpop).1 hsp
                    rw [hhi'] at hpopH
                    obtain ⟨c0, hhi0, hpop0⟩ := popCtx_shiftUpCtx_back hpopH
                    refine ⟨hsp, by rw [← hlowEq]; exact hlow', c0, hhi0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapCtx em.weight c1, ?_, hvb⟩)⟩
                    have hp := popCtx_mapCtx em.weight hpop0
                    rwa [show mapIntv em.weight I_v' = I_v from mapIntv_bwdIntv em.weight I_v] at hp
                -- Assemble ALL 4 preserved invariants for `LN`!
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · dsimp only; omega
                        · have := hbnLt nd h4; dsimp only; omega
                · intro a ha b hb heq
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                      · rfl
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4 <;> rcases List.mem_cons.mp hb3 with rfl | hb4
                        · rfl
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                        · exact hbnNodup a ha4 b hb4 heq
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                                · exact hbw.2.1 e h8 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                                · exact hbw.2.2 e h8
                · intro nd hnd ht t
                  have hdup : (dupLamFan v.fanWire em.weight).fwd t =
                      (dupLamFan (evalFanTower (iterateHomeo genx v.baseJ) v.tower) em.weight).fwd t := by
                    change (liftHomeo (PosHomeo.comp v.fanWire em.weight.inv)).fwd (genx.fwd t) =
                           (liftHomeo (PosHomeo.comp (evalFanTower (iterateHomeo genx v.baseJ) v.tower) em.weight.inv)).fwd (genx.fwd t)
                    by_cases h1 : genx.fwd t ≤ PosRat.one
                    · rw [liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1]
                    · have hgt := PosRat.lt_iff_not_le.mpr h1
                      rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_gt_one _ hgt]
                      change PosRat.addNat 1 (em.weight.bwd (v.fanWire.fwd _)) = PosRat.addNat 1 (em.weight.bwd _)
                      rw [hT v hv (Or.inr hvt)]
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact hdup
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact hdup
                        · exact hbnT nd h4 ht t
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · change 1 ≤ dupLamCount v.tower + 1; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hbnP nd h4 ht
                · intro e he c
                  rcases List.mem_cons.mp he with rfl | h1
                  · rw [hV0 .p0]; rfl
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rw [hV1 .p0]; rfl
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · rw [hV2 .p0, mapCtx_id]; rfl
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · rw [hV3 .p0, mapCtx_id]; rfl
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · rw [hV0 .p1, hV2 .p1, mapCtx_id]
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · rw [hV1 .p1, hV2 .p2, mapCtx_id]
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · rw [hV3 .p1, hV0 .p2, mapCtx_id]
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · rw [hV3 .p2, hV1 .p2, mapCtx_id]
                                · exact hbw.1 e h8 c
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                        rw [hfanNew]
                        simpa [hV2, Bool.apply_cond] using hfP_gate c
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                          rw [hfanNew]
                          simpa [hV3, Bool.apply_cond] using hfN_gate c
                        · exact hold.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hold.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · refine ⟨fun c => by rw [hV0 .p2, hV0 .p0], Low, hLowB, hLowSw, hLowR,
                            fun c => by rw [hV0 .p1, hV0 .p0]⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · refine ⟨fun c => by rw [hV1 .p2, hV1 .p0], Low, hLowB, hLowSw, hLowR,
                              fun c => by rw [hV1 .p1, hV1 .p0]⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hold.2.2.1 nd h4 ht
                · intro nd hnd sl σ
                  have hRv1 : ∀ τ, ∃ c, ConsistentWith τ c ∧ C.Valid (.node vid .p1) c := fun τ => by
                    rw [← hvid]; exact C.realizable v hv .p1 τ
                  have hRv2 : ∀ τ, ∃ c, ConsistentWith τ c ∧ C.Valid (.node vid .p2) c := fun τ => by
                    rw [← hvid]; exact C.realizable v hv .p2 τ
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rw [hV0 sl]; exact hreal_fl (.node vid .p1) hRv1 sl σ
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rw [hV1 sl]; exact hreal_fl (.node vid .p2) hRv2 sl σ
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · rw [hV2 sl]; cases sl with
                        | p0 => dsimp only [ffP]; rw [← huid]; exact C.realizable u hu .p1 σ
                        | p1 => exact hreal_fl (.node vid .p1) hRv1 .p1 σ
                        | p2 => exact hreal_fl (.node vid .p2) hRv2 .p1 σ
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · rw [hV3 sl]; cases sl with
                          | p0 => dsimp only [ffN]; rw [← huid]; exact C.realizable u hu .p2 σ
                          | p1 => exact hreal_fl (.node vid .p1) hRv1 .p2 σ
                          | p2 => exact hreal_fl (.node vid .p2) hRv2 .p2 σ
                        · exact hold.2.2.2 nd h4 sl σ
            | dupPos =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.negTag .eraNeg) (.negTag .eraNeg)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p1 σ)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p2 σ)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) true true
              | app =>
                -- **RULE `PA` (`dupPos` vs `app`)**:
                dsimp only
                have hUGate := C.fanLaw u hu (Or.inl hut)
                rw [huid] at hUGate
                have hALaw := C.appLaw v hv hvt
                rw [hvid] at hALaw
                let fa0 : PortSlot → Ctx → Prop := fun _ c => C.Valid (.node uid .p1) (mapCtx em.weight.inv c)
                let fa1 : PortSlot → Ctx → Prop := fun _ c => C.Valid (.node uid .p2) (mapCtx em.weight.inv c)
                let ffN : PortSlot → Ctx → Prop := fun sl =>
                  match sl with | .p0 => C.Valid (.node vid .p1) | .p1 => fa0 .p1 | .p2 => fa1 .p1
                let ffP : PortSlot → Ctx → Prop := fun sl =>
                  match sl with | .p0 => C.Valid (.node vid .p2) | .p1 => fa0 .p2 | .p2 => fa1 .p2
                let V' := updateCtxValid C.Valid uid vid net.nextId fa0 fa1 ffN ffP
                have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid fa0 fa1 ffN ffP 4
                have hold := mkOldLaws fa0 fa1 ffN ffP
                have hV0 : ∀ sl, V' (.node net.nextId sl) = fa0 sl := fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
                have hV1 : ∀ sl, V' (.node (net.nextId + 1) sl) = fa1 sl := fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
                have hV2 : ∀ sl, V' (.node (net.nextId + 2) sl) = ffN sl := fun sl => updateCtxValid_new2 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
                have hV3 : ∀ sl, V' (.node (net.nextId + 3) sl) = ffP sl := fun sl => updateCtxValid_new3 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
                have hwf_fa : ∀ (ep : PortEndpoint) (c : Ctx), C.Valid ep (mapCtx em.weight.inv c) → AllIntvWF c := fun ep c hc => by
                  have h1 := mapCtx_allIntvWF em.weight (C.wfCtx ep _ hc); rwa [mapCtx_fwd_bwd] at h1
                have hws := updateCtxValid_wf_swap C uid vid fa0 fa1 ffN ffP
                  (fun _ => hwf_fa (.node uid .p1)) (fun _ => hwf_fa (.node uid .p2))
                  (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
                  (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
                  (fun _ => disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
                  (fun _ => disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
                  (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
                  (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
                have hfanNew : (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
                                (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = mapIntv em.weight u.fanIntv :=
                  fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl
                have hgate_PA : ∀ (ep : PortEndpoint), (∀ c, C.Valid ep c ↔ C.Valid (.node vid .p0) c) →
                    ∀ c, C.Valid ep c ↔ ∃ b c', PopCtx (mapIntv em.weight u.fanIntv) b c c' ∧
                      C.Valid (if b then .node uid .p2 else .node uid .p1) (mapCtx em.weight.inv c') := by
                  intro ep hep c
                  rw [hep c]
                  have h1 : C.Valid (.node vid .p0) c ↔ C.Valid (.node uid .p0) (mapCtx em.weight.inv c) := by
                    have := hmLaw (mapCtx em.weight.inv c); rw [mapCtx_fwd_bwd] at this; exact this.symm
                  rw [h1, hUGate]
                  constructor
                  · rintro ⟨b, c', hpop, hvb⟩
                    have hpop' := popCtx_mapCtx em.weight hpop
                    rw [mapCtx_fwd_bwd] at hpop'
                    exact ⟨b, mapCtx em.weight c', hpop', by rw [mapCtx_bwd_fwd]; exact hvb⟩
                  · rintro ⟨b, c', hpop, hvb⟩
                    have hpop' := popCtx_mapCtx em.weight.inv hpop
                    rw [show mapIntv em.weight.inv (mapIntv em.weight u.fanIntv) = u.fanIntv from bwdIntv_mapIntv em.weight u.fanIntv] at hpop'
                    exact ⟨b, mapCtx em.weight.inv c', hpop', hvb⟩
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                · intro nd hnd
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · dsimp only; omega
                        · have := hbnLt nd h4; dsimp only; omega
                · intro a ha b hb heq
                  rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                  · rfl
                  · rcases List.mem_cons.mp hb1 with rfl | hb2
                    · dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                  · rcases List.mem_cons.mp ha1 with rfl | ha2
                    · dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                  · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                    · rfl
                    · rcases List.mem_cons.mp hb2 with rfl | hb3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha2 with rfl | ha3
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                      · rfl
                      · rcases List.mem_cons.mp hb3 with rfl | hb4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4
                        · dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha3 with rfl | ha4 <;> rcases List.mem_cons.mp hb3 with rfl | hb4
                        · rfl
                        · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                        · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                        · exact hbnNodup a ha4 b hb4 heq
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                                · exact hbw.2.1 e h8 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                                · exact hbw.2.2 e h8
                · intro nd hnd ht t
                  have hp : (PosHomeo.comp u.fanWire em.weight).fwd t =
                      (PosHomeo.comp (evalFanTower (iterateHomeo genx u.baseJ) u.tower) em.weight).fwd t := by
                    change em.weight.fwd (u.fanWire.fwd t) = em.weight.fwd _; rw [hT u hu (Or.inl hut) t]
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact hp
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact hp
                        · exact hbnT nd h4 ht t
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact hP u hu hut
                        · exact hbnP nd h4 ht
                · intro e he c
                  rcases List.mem_cons.mp he with rfl | h1
                  · rw [hV0 .p0]; dsimp only [V', updateCtxValid, fa0]; rw [mapCtx_bwd_fwd]
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rw [hV1 .p0]; dsimp only [V', updateCtxValid, fa1]; rw [mapCtx_bwd_fwd]
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · rw [hV2 .p0, mapCtx_id]; rfl
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · rw [hV3 .p0, mapCtx_id]; rfl
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · rw [hV2 .p1, hV0 .p1, mapCtx_id]
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · rw [hV2 .p2, hV1 .p1, mapCtx_id]
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · rw [hV0 .p2, hV3 .p1, mapCtx_id]
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · rw [hV1 .p2, hV3 .p2, mapCtx_id]
                                · exact hbw.1 e h8 c
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                        rw [hfanNew]
                        simpa [hV2, ffN, fa0, fa1, Bool.apply_cond] using hgate_PA (.node vid .p1) hALaw.1 c
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                          rw [hfanNew]
                          simpa [hV3, ffP, fa0, fa1, Bool.apply_cond] using hgate_PA (.node vid .p2) hALaw.2 c
                        · exact hold.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · exact ⟨fun c => by rw [hV0 .p1, hV0 .p0], fun c => by rw [hV0 .p2, hV0 .p0]⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun c => by rw [hV1 .p1, hV1 .p0], fun c => by rw [hV1 .p2, hV1 .p0]⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hold.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hold.2.2.1 nd h4 ht
                · intro nd hnd sl σ
                  have hRu : ∀ sl', ∃ c, ConsistentWith σ c ∧ C.Valid (.node uid sl') (mapCtx em.weight.inv c) := fun sl' => by
                    obtain ⟨c0, hc0, hv0⟩ := C.realizable u hu sl' (mapOracle em.weight σ)
                    exact ⟨mapCtx em.weight c0, (consistentWith_mapCtx em.weight σ c0).mp hc0, by rw [mapCtx_bwd_fwd, ← huid]; exact hv0⟩
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rw [hV0 sl]; exact hRu .p1
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rw [hV1 sl]; exact hRu .p2
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · rw [hV2 sl]; cases sl with
                        | p0 => dsimp only [ffN]; rw [← hvid]; exact C.realizable v hv .p1 σ
                        | p1 => exact hRu .p1
                        | p2 => exact hRu .p2
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · rw [hV3 sl]; cases sl with
                          | p0 => dsimp only [ffP]; rw [← hvid]; exact C.realizable v hv .p2 σ
                          | p1 => exact hRu .p1
                          | p2 => exact hRu .p2
                        · exact hold.2.2.2 nd h4 sl σ
              | dupNeg =>
                -- **RULES `dup_ann` & `dup_comm` (`dupPos` vs `dupNeg`, ARBITRARY `dl(u), dl(v)`!)**:
                dsimp only
                have hUGate := C.fanLaw u hu (Or.inl hut)
                have hVGate := C.fanLaw v hv (Or.inr hvt)
                rw [huid] at hUGate; rw [hvid] at hVGate
                have hde := (theorem_contextTyping_implies_fanIntervalDisjoint_all_dl ⟨C⟩ hu hv hem hut hvt
                  (by rw [huid]; exact hmsrc) (by rw [hvid]; exact hmdst)).1
                by_cases hann : em.weight.fwd u.fanPt = v.fanPt
                · -- **RULE `dup_ann`**:
                  rw [if_pos hann]; dsimp only
                  have hIntvEq : mapIntv em.weight u.fanIntv = v.fanIntv := by
                    rcases hde with heq | hdisj
                    · exact heq
                    · rcases hdisj with ⟨bv, hlo, hle⟩ | ⟨bu', hlo, hle⟩
                      · have hlt := barrierPt_lt_fanPt v.fanWire v.dl hlo
                        have hlt' : (mapIntv em.weight u.fanIntv).hi < v.fanPt := PosRat.lt_of_le_of_lt hle hlt
                        change em.weight.fwd u.fanPt < v.fanPt at hlt'
                        rw [hann] at hlt'
                        exact False.elim (PosRat.lt_irrefl v.fanPt hlt')
                      · have hlt := mapIntv_wf em.weight u.fanIntv_wf bu' hlo
                        have hlt' : v.fanPt < (mapIntv em.weight u.fanIntv).hi := PosRat.lt_of_le_of_lt hle hlt
                        change v.fanPt < em.weight.fwd u.fanPt at hlt'
                        rw [hann] at hlt'
                        exact False.elim (PosRat.lt_irrefl v.fanPt hlt')
                  have hMatch : ∀ (b : Bool) (c : Ctx),
                      C.Valid (if b then .node uid .p2 else .node uid .p1) c ↔
                      C.Valid (if b then .node vid .p2 else .node vid .p1) (mapCtx em.weight c) := by
                    intro b c
                    constructor
                    · intro hcu
                      have hc0 : C.Valid (.node uid .p0) ((u.fanIntv, b) :: c) :=
                        (hUGate _).mpr ⟨b, c, PopCtx.here c, hcu⟩
                      have hcV : C.Valid (.node vid .p0) ((v.fanIntv, b) :: mapCtx em.weight c) := by
                        have h1 := (hmLaw _).mp hc0
                        simpa [mapCtx, List.map, hIntvEq] using h1
                      obtain ⟨b', c', hpop, hcb'⟩ := (hVGate _).mp hcV
                      obtain ⟨rfl, rfl⟩ := popCtx_unique v.fanIntv_wf (PopCtx.here _) hpop
                      exact hcb'
                    · intro hcv
                      have hcV : C.Valid (.node vid .p0) ((v.fanIntv, b) :: mapCtx em.weight c) :=
                        (hVGate _).mpr ⟨b, mapCtx em.weight c, PopCtx.here _, hcv⟩
                      have hc0 : C.Valid (.node uid .p0) ((u.fanIntv, b) :: c) := by
                        apply (hmLaw _).mpr; simpa [mapCtx, List.map, hIntvEq] using hcV
                      obtain ⟨b', c', hpop, hcb'⟩ := (hUGate _).mp hc0
                      obtain ⟨rfl, rfl⟩ := popCtx_unique u.fanIntv_wf (PopCtx.here _) hpop
                      exact hcb'
                  let V' := updateCtxValid C.Valid uid vid net.nextId dF dF dF dF
                  have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid dF dF dF dF 0
                  have hws := updateCtxValid_wf_swap C uid vid dF dF dF dF
                    (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
                    (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
                  have hold := mkOldLaws dF dF dF dF
                  refine ⟨⟨hbnLt, hbnNodup, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                          hbnT, hbnP, ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, hold.1, hold.2.1, hold.2.2.1, hold.2.2.2⟩⟩⟩
                  · intro e he k hk
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
                      · exact hbw.2.1 e h2 k hk
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
                      · have := hbw.2.2 e h2; simpa using this
                  · intro e he c
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact hMatch false c
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact hMatch true c
                      · exact hbw.1 e h2 c
                · -- **RULE `dup_comm` (CLOSING `obsNet1` FOR ARBITRARY `dl >= 1` vs `dl >= 1`!)**:
                  rw [if_neg hann]; dsimp only
                  let Iu := u.fanIntv
                  let Iv := v.fanIntv
                  let Iu' := mapIntv em.weight Iu
                  let Iv' := bwdIntv em.weight Iv
                  have hDisj' : IntvDisjoint Iu' Iv := by
                    rcases hde with heq | hd
                    · exact False.elim (hann (congrArg FanIntv.hi heq))
                    · exact hd
                  have hDisj : IntvDisjoint Iu Iv' := by
                    have h1 := (mapIntv_disjoint_iff em.weight.inv Iu' Iv).mpr hDisj'
                    rwa [show mapIntv em.weight.inv Iu' = Iu from bwdIntv_mapIntv em.weight Iu] at h1
                  have hIu_wf : Iu.WF := u.fanIntv_wf
                  have hIv_wf : Iv.WF := v.fanIntv_wf
                  have hIu'_wf : Iu'.WF := mapIntv_wf em.weight hIu_wf
                  have hIv'_wf : Iv'.WF := mapIntv_wf em.weight.inv hIv_wf
                  have hne_u_v' : Iu ≠ Iv' := intvDisjoint_ne hIu_wf hDisj
                  -- Define new Valid predicates for `cn0, cn1, cp0, cp1`:
                  let fcn0 : PortSlot → Ctx → Prop := fun sl c =>
                    match sl with
                    | .p0 => C.Valid (.node uid .p1) c
                    | .p1 => C.Valid (.node uid .p1) ((Iv', false) :: c)
                    | .p2 => C.Valid (.node uid .p1) ((Iv', true) :: c)
                  let fcn1 : PortSlot → Ctx → Prop := fun sl c =>
                    match sl with
                    | .p0 => C.Valid (.node uid .p2) c
                    | .p1 => C.Valid (.node uid .p2) ((Iv', false) :: c)
                    | .p2 => C.Valid (.node uid .p2) ((Iv', true) :: c)
                  let fcp0 : PortSlot → Ctx → Prop := fun sl c =>
                    match sl with
                    | .p0 => C.Valid (.node vid .p1) c
                    | .p1 => C.Valid (.node uid .p1) ((Iv', false) :: mapCtx em.weight.inv c)
                    | .p2 => C.Valid (.node uid .p2) ((Iv', false) :: mapCtx em.weight.inv c)
                  let fcp1 : PortSlot → Ctx → Prop := fun sl c =>
                    match sl with
                    | .p0 => C.Valid (.node vid .p2) c
                    | .p1 => C.Valid (.node uid .p1) ((Iv', true) :: mapCtx em.weight.inv c)
                    | .p2 => C.Valid (.node uid .p2) ((Iv', true) :: mapCtx em.weight.inv c)
                  let V' := updateCtxValid C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1
                  have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid fcn0 fcn1 fcp0 fcp1 4
                  have hold := mkOldLaws fcn0 fcn1 fcp0 fcp1
                  have hV0 : ∀ sl, V' (.node net.nextId sl) = fcn0 sl := fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
                  have hV1 : ∀ sl, V' (.node (net.nextId + 1) sl) = fcn1 sl := fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
                  have hV2 : ∀ sl, V' (.node (net.nextId + 2) sl) = fcp0 sl := fun sl => updateCtxValid_new2 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
                  have hV3 : ∀ sl, V' (.node (net.nextId + 3) sl) = fcp1 sl := fun sl => updateCtxValid_new3 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
                  -- Helper: WF & SwapClosed for `(Iv', bj) :: c` and `(Iv', bj) :: mapCtx w.inv c`
                  have hwf_cons : ∀ (ep : PortEndpoint) (bj : Bool) (c : Ctx),
                      C.Valid ep ((Iv', bj) :: c) → AllIntvWF c := fun ep bj c hc p hp =>
                    C.wfCtx ep _ hc p (List.mem_cons_of_mem _ hp)
                  have hwf_consM : ∀ (ep : PortEndpoint) (bj : Bool) (c : Ctx),
                      C.Valid ep ((Iv', bj) :: mapCtx em.weight.inv c) → AllIntvWF c := fun ep bj c hc => by
                    have h1 := mapCtx_allIntvWF em.weight (hwf_cons ep bj _ hc)
                    rwa [mapCtx_fwd_bwd] at h1
                  have hws := updateCtxValid_wf_swap C uid vid fcn0 fcn1 fcp0 fcp1
                    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
                    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
                    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_consM _ false | p2 => exact hwf_consM _ false)
                    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_consM _ true | p2 => exact hwf_consM _ true)
                    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_cons (C.swapClosed _) _ | p2 => exact disjSwapClosed_cons (C.swapClosed _) _)
                    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_cons (C.swapClosed _) _ | p2 => exact disjSwapClosed_cons (C.swapClosed _) _)
                    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _))
                    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _))
                  -- Exact `FanGate` for `cn_i` (`bi ∈ {false, true}`)!
                  have hne_v_u' : Iv ≠ Iu' := fun heq => hann (congrArg FanIntv.hi heq).symm
                  have hcn_gate : ∀ (bi : Bool) (c : Ctx),
                      C.Valid (if bi then .node uid .p2 else .node uid .p1) c ↔
                      ∃ bv c', PopCtx Iv' bv c c' ∧ C.Valid (if bi then .node uid .p2 else .node uid .p1) ((Iv', bv) :: c') := by
                    intro bi c
                    constructor
                    · intro hcu
                      have hc0 : C.Valid (.node uid .p0) ((Iu, bi) :: c) := (hUGate _).mpr ⟨bi, c, PopCtx.here c, hcu⟩
                      have hcV : C.Valid (.node vid .p0) ((Iu', bi) :: mapCtx em.weight c) := (hmLaw _).mp hc0
                      obtain ⟨bv, cv, hpopV, _⟩ := (hVGate _).mp hcV
                      obtain ⟨cv', _, hpopV'⟩ := popCtx_cons_of_ne hne_v_u' hpopV
                      rw [show Iv = mapIntv em.weight Iv' from (mapIntv_bwdIntv em.weight Iv).symm] at hpopV'
                      obtain ⟨c', _, hpop'⟩ := popCtx_bwdCtx em.weight hpopV'
                      exact ⟨bv, c', hpop', (disjSwapClosed_iff_popCtx (C.swapClosed _) hpop').mp hcu⟩
                    · rintro ⟨bv, c', hpop, hcb⟩
                      exact (disjSwapClosed_iff_popCtx (C.swapClosed _) hpop).mpr hcb
                  -- Exact `FanGate` for `cp_j` (`bj ∈ {false, true}`)!
                  have hcp_gate : ∀ (bj : Bool) (c : Ctx),
                      C.Valid (if bj then .node vid .p2 else .node vid .p1) c ↔
                      ∃ bu c', PopCtx Iu' bu c c' ∧
                        C.Valid (if bu then .node uid .p2 else .node uid .p1) ((Iv', bj) :: mapCtx em.weight.inv c') := by
                    intro bj c
                    constructor
                    · intro hcv
                      have hcV : C.Valid (.node vid .p0) ((Iv, bj) :: c) := (hVGate _).mpr ⟨bj, c, PopCtx.here c, hcv⟩
                      have hc0 : C.Valid (.node uid .p0) ((Iv', bj) :: mapCtx em.weight.inv c) := by
                        apply (hmLaw _).mpr
                        have h1 : mapCtx em.weight ((Iv', bj) :: mapCtx em.weight.inv c) = (Iv, bj) :: c := by
                          change (mapIntv em.weight Iv', bj) :: mapCtx em.weight (mapCtx em.weight.inv c) = (Iv, bj) :: c
                          rw [mapIntv_bwdIntv, mapCtx_fwd_bwd]
                        rwa [h1]
                      obtain ⟨bu, cu, hpopU, hcu⟩ := (hUGate _).mp hc0
                      obtain ⟨cu', rfl, hpopU'⟩ := popCtx_cons_of_ne hne_u_v' hpopU
                      have hpop' := popCtx_mapCtx em.weight hpopU'
                      rw [mapCtx_fwd_bwd] at hpop'
                      exact ⟨bu, mapCtx em.weight cu', hpop', by rwa [mapCtx_bwd_fwd]⟩
                    · rintro ⟨bu, c', hpop, hcu⟩
                      have hc0 : C.Valid (.node uid .p0) ((Iu, bu) :: (Iv', bj) :: mapCtx em.weight.inv c') :=
                        (hUGate _).mpr ⟨bu, _, PopCtx.here _, hcu⟩
                      have hcV1 : C.Valid (.node vid .p0) ((Iu', bu) :: (Iv, bj) :: c') := by
                        have h1 := (hmLaw _).mp hc0
                        change C.Valid (.node vid .p0) ((Iu', bu) :: (mapIntv em.weight Iv', bj) :: mapCtx em.weight (mapCtx em.weight.inv c')) at h1
                        rwa [mapIntv_bwdIntv, mapCtx_fwd_bwd] at h1
                      have hcV2 : C.Valid (.node vid .p0) ((Iv, bj) :: (Iu', bu) :: c') :=
                        C.swapClosed (.node vid .p0) [] c' Iu' Iv bu bj hDisj' hcV1
                      obtain ⟨bj', cv', hpopV, hcv'⟩ := (hVGate _).mp hcV2
                      obtain ⟨rfl, rfl⟩ := popCtx_unique hIv_wf (PopCtx.here _) hpopV
                      exact (disjSwapClosed_iff_popCtx (C.swapClosed _) hpop).mpr hcv'
                  -- Exact `OracleRealizable` for all 4 cross-wire ports `cn_i.p(j+1)`!
                  have hreal_cn_aux : ∀ (bi bj : Bool) (σ : CtxOracle),
                      ∃ c : Ctx, ConsistentWith σ c ∧
                        C.Valid (if bi then .node uid .p2 else .node uid .p1) ((Iv', bj) :: c) := by
                    intro bi bj σ
                    let σ1 : CtxOracle := shiftOracle Iu bi (shiftOracle Iv' bj σ)
                    obtain ⟨c0, hcon0, hc0⟩ := C.realizable u hu .p0 σ1
                    rw [huid] at hc0
                    obtain ⟨bu, cu, hpopU, hcu⟩ := (hUGate c0).mp hc0
                    obtain ⟨hbuEq, hconU⟩ := consistentWith_popCtx hIu_wf hpopU σ1 hcon0
                    have hbu : bu = bi := by
                      rw [hbuEq]; unfold σ1 shiftOracle; simp
                    subst hbu
                    rw [tailOracle_shiftOracle] at hconU
                    have hcV : C.Valid (.node vid .p0) (mapCtx em.weight c0) := (hmLaw c0).mp hc0
                    obtain ⟨bv, cv, hpopV, _⟩ := (hVGate _).mp hcV
                    change PopCtx Iv bv _ _ at hpopV
                    rw [show Iv = mapIntv em.weight Iv' from (mapIntv_bwdIntv em.weight Iv).symm] at hpopV
                    obtain ⟨cv0, _, hpopV0⟩ := popCtx_bwdCtx em.weight hpopV
                    obtain ⟨_, c_ij, hpopIJ, _⟩ := popCtx_diamond hne_u_v' hpopU hpopV0
                    obtain ⟨hbvEq, hconIJ⟩ := consistentWith_popCtx hIv'_wf hpopIJ (shiftOracle Iv' bj σ) hconU
                    have hbv : bv = bj := by rw [hbvEq]; unfold shiftOracle; simp
                    subst hbv
                    rw [tailOracle_shiftOracle] at hconIJ
                    exact ⟨c_ij, hconIJ, (disjSwapClosed_iff_popCtx (C.swapClosed _) hpopIJ).mp hcu⟩
                  have hfanNewN : (⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) (dupLamCount (FanStep.dupCommN em.weight :: v.tower)),
                                  (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ : FanIntv) = Iv' :=
                    fanIntv_dupCommN_eq_bwdIntv v.fanWire em.weight v.dl
                  have hfanNewP : (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
                                  (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = Iu' :=
                    fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl
                  refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩⟩
                  · intro nd hnd
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · dsimp only; omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · dsimp only; omega
                          · have := hbnLt nd h4; dsimp only; omega
                  · intro a ha b hb heq
                    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                    · rfl
                    · rcases List.mem_cons.mp hb1 with rfl | hb2
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp hb2 with rfl | hb3
                        · dsimp only at heq; exfalso; omega
                        · rcases List.mem_cons.mp hb3 with rfl | hb4
                          · dsimp only at heq; exfalso; omega
                          · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha1 with rfl | ha2
                      · dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha2 with rfl | ha3
                        · dsimp only at heq; exfalso; omega
                        · rcases List.mem_cons.mp ha3 with rfl | ha4
                          · dsimp only at heq; exfalso; omega
                          · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                    · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                      · rfl
                      · rcases List.mem_cons.mp hb2 with rfl | hb3
                        · dsimp only at heq; exfalso; omega
                        · rcases List.mem_cons.mp hb3 with rfl | hb4
                          · dsimp only at heq; exfalso; omega
                          · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha2 with rfl | ha3
                        · dsimp only at heq; exfalso; omega
                        · rcases List.mem_cons.mp ha3 with rfl | ha4
                          · dsimp only at heq; exfalso; omega
                          · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                      · rcases List.mem_cons.mp ha2 with rfl | ha3 <;> rcases List.mem_cons.mp hb2 with rfl | hb3
                        · rfl
                        · rcases List.mem_cons.mp hb3 with rfl | hb4
                          · dsimp only at heq; exfalso; omega
                          · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                        · rcases List.mem_cons.mp ha3 with rfl | ha4
                          · dsimp only at heq; exfalso; omega
                          · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                        · rcases List.mem_cons.mp ha3 with rfl | ha4 <;> rcases List.mem_cons.mp hb3 with rfl | hb4
                          · rfl
                          · have := hbnLt b hb4; dsimp only at heq; exfalso; omega
                          · have := hbnLt a ha4; dsimp only at heq; exfalso; omega
                          · exact hbnNodup a ha4 b hb4 heq
                  · intro e he k hk
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
                                  · exact hbw.2.1 e h8 k hk
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
                                  · exact hbw.2.2 e h8
                  · intro nd hnd ht t
                    have hN : (PosHomeo.comp v.fanWire em.weight.inv).fwd t =
                        (PosHomeo.comp (evalFanTower (iterateHomeo genx v.baseJ) v.tower) em.weight.inv).fwd t := by
                      change em.weight.bwd (v.fanWire.fwd t) = em.weight.bwd _; rw [hT v hv (Or.inr hvt) t]
                    have hP' : (PosHomeo.comp u.fanWire em.weight).fwd t =
                        (PosHomeo.comp (evalFanTower (iterateHomeo genx u.baseJ) u.tower) em.weight).fwd t := by
                      change em.weight.fwd (u.fanWire.fwd t) = em.weight.fwd _; rw [hT u hu (Or.inl hut) t]
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · exact hN
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact hN
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact hP'
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact hP'
                          · exact hbnT nd h4 ht t
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact hP u hu hut
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact hP u hu hut
                          · exact hbnP nd h4 ht
                  · intro e he c
                    rcases List.mem_cons.mp he with rfl | h1
                    · rw [hV0 .p0, mapCtx_id]; rfl
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · rw [hV1 .p0, mapCtx_id]; rfl
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · rw [hV2 .p0, mapCtx_id]; rfl
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · rw [hV3 .p0, mapCtx_id]; rfl
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · rw [hV0 .p1, hV2 .p1]; dsimp only [fcn0, fcp0]; rw [mapCtx_bwd_fwd]
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · rw [hV0 .p2, hV3 .p1]; dsimp only [fcn0, fcp1]; rw [mapCtx_bwd_fwd]
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · rw [hV1 .p1, hV2 .p2]; dsimp only [fcn1, fcp0]; rw [mapCtx_bwd_fwd]
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · rw [hV1 .p2, hV3 .p2]; dsimp only [fcn1, fcp1]; rw [mapCtx_bwd_fwd]
                                  · exact hbw.1 e h8 c
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                      rw [hfanNewN]; simpa [hV0, fcn0, Bool.apply_cond] using hcn_gate false c
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                        rw [hfanNewN]; simpa [hV1, fcn1, Bool.apply_cond] using hcn_gate true c
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                          rw [hfanNewP]; simpa [hV2, fcp0, Bool.apply_cond] using hcp_gate false c
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · intro c; dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]
                            rw [hfanNewP]; simpa [hV3, fcp1, Bool.apply_cond] using hcp_gate true c
                          · exact hold.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hold.2.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hold.2.2.1 nd h4 ht
                  · intro nd hnd sl σ
                    have hRcp : ∀ (bi bj : Bool), ∃ c, ConsistentWith σ c ∧
                        C.Valid (if bi then .node uid .p2 else .node uid .p1) ((Iv', bj) :: mapCtx em.weight.inv c) := by
                      intro bi bj
                      obtain ⟨c0, hcon0, hval0⟩ := hreal_cn_aux bi bj (mapOracle em.weight σ)
                      exact ⟨mapCtx em.weight c0, (consistentWith_mapCtx em.weight σ c0).mp hcon0, by rw [mapCtx_bwd_fwd]; exact hval0⟩
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · rw [hV0 sl]; cases sl with
                      | p0 => dsimp only [fcn0]; rw [← huid]; exact C.realizable u hu .p1 σ
                      | p1 => exact hreal_cn_aux false false σ
                      | p2 => exact hreal_cn_aux false true σ
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · rw [hV1 sl]; cases sl with
                        | p0 => dsimp only [fcn1]; rw [← huid]; exact C.realizable u hu .p2 σ
                        | p1 => exact hreal_cn_aux true false σ
                        | p2 => exact hreal_cn_aux true true σ
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · rw [hV2 sl]; cases sl with
                          | p0 => dsimp only [fcp0]; rw [← hvid]; exact C.realizable v hv .p1 σ
                          | p1 => exact hRcp false false
                          | p2 => exact hRcp true false
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · rw [hV3 sl]; cases sl with
                            | p0 => dsimp only [fcp1]; rw [← hvid]; exact C.realizable v hv .p2 σ
                            | p1 => exact hRcp false true
                            | p2 => exact hRcp true true
                          · exact hold.2.2.2 nd h4 sl σ

/-! ### Part 3.3: `beta` Preservation of `HasOpNetContextTyping` on the `LinearGeOneBeta` Boundary! -/

/-- Exact `beta` boundary for `OpNetContextTyping` (BOTH `betaFreeBridge` and `nativeBetaBridge`!):
    when the beta-reducing lambda `u` is linear (`u.1` and `u.2` share `shiftUpCtx (Valid u.0)`)
    and every valid context at `v.0` has all intervals in `[1, infty)` (`AllGeOne`, e.g. empty `[]`
    at top-level or post-`LN` `dl >= 1` contexts!). -/
def LinearGeOneBeta (net : OpNet) (C : CtxTypingCert net) (uid vid : Nat) : Prop :=
  (∀ c, C.Valid (.node uid .p1) c ↔ ∃ c0, C.Valid (.node uid .p0) c0 ∧ c = shiftUpCtx c0) ∧
  (∀ c, C.Valid (.node vid .p0) c → AllGeOne c)

/-- **SECTION 3 HEADLINE 3 (`theorem_stepOpNet_linearGeOneBeta_preserves_contextTyping`)**:
    ON EVERY `LinearGeOneBeta` REDEX (BOTH `betaFreeBridge` AND `nativeBetaBridge`!),
    `beta` EXACTLY PRESERVES `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasOpNetContextTyping`! -/
theorem theorem_stepOpNet_linearGeOneBeta_preserves_contextTyping
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (C : CtxTypingCert net) (uid vid : Nat) (hLin : LinearGeOneBeta net C uid vid)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasOpNetContextTyping net' := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, C.Valid (.node uid .p0) c ↔ C.Valid (.node vid .p0) (mapCtx em.weight c) := by
    intro c; have h := C.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := C.appLaw v hv hvt; rw [hvid] at hALaw
  have hL2 := (C.lamLaw u hu hut).1; rw [huid] at hL2
  let B := bridgeOf net.eventClock em.weight
  have hBrLaws := theorem_both_bridges_exact_bwd_and_shift_laws bridgeOf hBr net.eventClock em.weight
  -- Exact bridge context identity on `AllGeOne` contexts at `v.0`:
  have hBinv_gen : ∀ (cs : Ctx), AllIntvWF cs → AllGeOne cs →
      mapCtx B.inv cs = shiftUpCtx (mapCtx em.weight.inv cs) := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro hwf hge
      rcases p with ⟨I, b⟩
      have h1 : mapIntv B.inv I = shiftUpIntv (bwdIntv em.weight I) :=
        hBrLaws.2.2.2.2.1 I (hwf (I, b) (List.mem_cons_self ..)) (hge (I, b) (List.mem_cons_self ..))
      have hrec := ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hge q (List.mem_cons_of_mem _ hq))
      change (mapIntv B.inv I, b) :: mapCtx B.inv rest =
        (shiftUpIntv (bwdIntv em.weight I), b) :: shiftUpCtx (mapCtx em.weight.inv rest)
      rw [h1, hrec]
  have hBinv_eq : ∀ c, C.Valid (.node vid .p0) c →
      mapCtx B.inv c = shiftUpCtx (mapCtx em.weight.inv c) := fun c hc =>
    hBinv_gen c (C.wfCtx (.node vid .p0) c hc) (hLin.2 c hc)
  have hBfwd_eq : ∀ c0, C.Valid (.node uid .p0) c0 →
      mapCtx B (shiftUpCtx c0) = mapCtx em.weight c0 := by
    intro c0 hc0
    have hcV := (hmLaw c0).mp hc0
    have h1 := hBinv_eq (mapCtx em.weight c0) hcV
    rw [mapCtx_bwd_fwd] at h1
    have h2 := congrArg (mapCtx B) h1
    rw [mapCtx_fwd_bwd] at h2
    exact h2.symm
  -- Verify BOTH bridge wires `(.sock 2 -> .sock 0, B.inv)` and `(.sock 1 -> .sock 3, B)` satisfy `wireLaw`!
  have hW_arg : ∀ c, C.Valid (.node vid .p1) c ↔ C.Valid (.node uid .p1) (mapCtx B.inv c) := by
    intro c; rw [hALaw.1 c, hLin.1]
    constructor
    · intro hcv
      refine ⟨mapCtx em.weight.inv c, (hmLaw _).mpr (by rw [mapCtx_fwd_bwd]; exact hcv), hBinv_eq c hcv⟩
    · rintro ⟨c0, hc0, heq⟩
      have h1 := congrArg (mapCtx B) heq
      rw [mapCtx_fwd_bwd, hBfwd_eq c0 hc0] at h1
      rw [h1]; exact (hmLaw c0).mp hc0
  have hW_body : ∀ c, C.Valid (.node uid .p2) c ↔ C.Valid (.node vid .p2) (mapCtx B c) := by
    intro c; rw [hL2 c, hALaw.2]
    constructor
    · rintro ⟨c0, hc0, rfl⟩
      rw [hBfwd_eq c0 hc0]; exact (hmLaw c0).mp hc0
    · intro hcv
      refine ⟨mapCtx em.weight.inv (mapCtx B c), (hmLaw _).mpr (by rw [mapCtx_fwd_bwd]; exact hcv), ?_⟩
      have h1 := hBinv_eq (mapCtx B c) hcv
      rwa [mapCtx_bwd_fwd] at h1
  let dF : PortSlot → Ctx → Prop := fun _ => C.Valid .root
  let V' := updateCtxValid C.Valid uid vid net.nextId dF dF dF dF
  have hbw := baseWires_fresh_and_ctxLaw net hW C uid vid dF dF dF dF 0
  have hws := updateCtxValid_wf_swap C uid vid dF dF dF dF
    (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
    (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
  let bn := removeOpNodes uid vid net.nodes
  have hbnLt : ∀ nd ∈ bn, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  have hold : ∀ nd ∈ bn, ∀ sl, V' (.node nd.id sl) = C.Valid (.node nd.id sl) :=
    fun nd h sl => updateCtxValid_old C.Valid uid vid net.nextId dF dF dF dF (hbnLt nd h) sl
  have hnet' : (stepOpNet bridgeOf net uid vid).1 =
      ⟨bn, contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ ::
        remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  rw [hnet']
  refine ⟨⟨hbnLt, fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
           contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
          fun nd h => hT nd (List.mem_filter.mp h).1,
          fun nd h => hP nd (List.mem_filter.mp h).1,
          ⟨⟨V', hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_,
            fun nd h ht c => by
              have hite : ∀ b : Bool, V' (if b then .node nd.id .p2 else .node nd.id .p1) =
                  C.Valid (if b then .node nd.id .p2 else .node nd.id .p1) :=
                fun b => by cases b <;> exact hold nd h _
              simp only [hold nd h .p0, hite]; exact C.fanLaw nd (List.mem_filter.mp h).1 ht c,
            fun nd h ht => by
              have hA := C.appLaw nd (List.mem_filter.mp h).1 ht
              exact ⟨fun c => by rw [hold nd h .p1, hold nd h .p0]; exact hA.1 c,
                     fun c => by rw [hold nd h .p2, hold nd h .p0]; exact hA.2 c⟩,
            fun nd h ht => by
              obtain ⟨h2, Low, hLow⟩ := C.lamLaw nd (List.mem_filter.mp h).1 ht
              refine ⟨fun c => by rw [hold nd h .p2, hold nd h .p0]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1,
                      fun c => by rw [hold nd h .p1, hold nd h .p0]; exact hLow.2.2.2 c⟩,
            fun nd h sl σ => by rw [hold nd h sl]; exact C.realizable nd (List.mem_filter.mp h).1 sl σ⟩⟩⟩
  · intro e he k hk
    rcases List.mem_cons.mp he with rfl | h1
    · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
      · exact hbw.2.1 e h2 k hk
  · intro e he
    rcases List.mem_cons.mp he with rfl | h1
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · simpa using hbw.2.2 e h2
  · intro e he c
    rcases List.mem_cons.mp he with rfl | h1
    · exact hW_arg c
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hW_body c
      · exact hbw.1 e h2 c

/-! ### Part 3.4: Compilation `translateOpNet` Establishes `OpNetFreshWF`, `FanTowerConsistent`,
    `PosFanHasDupLam`, `HasOpNetContextTyping`, `PosFanBetaGeOne`, `PosFanWireBetaGeOne`, & `LamBinderWireGeOne`! -/

private structure CompileCtxInv (st : OpCompileState) (Valid : PortEndpoint → Ctx → Prop) : Prop where
  idLt       : ∀ nd ∈ st.nodes, nd.id < st.nextId
  nodup      : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock     : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt     : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  noPosF     : ∀ nd ∈ st.nodes, nd.tag ≠ .posTag .dupPos
  fanId      : ∀ nd ∈ st.nodes, isFanTag nd.tag → nd.fanWire = PosHomeo.id ∧ nd.baseJ = 0 ∧ nd.tower = []
  expW       : ∀ e ∈ st.wires, IsExpanding e.weight
  wfCtx      : ∀ ep c, Valid ep c → AllIntvWF c
  swapClosed : ∀ ep, DisjSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ st.wires, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)
  fanLaw     : ∀ nd ∈ st.nodes, isFanTag nd.tag →
                 FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) nd.fanIntv Valid
  appLaw     : ∀ nd ∈ st.nodes, nd.tag = .negTag .app →
                 (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧
                 (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam →
                 (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
                 ∃ Low : Ctx → Prop,
                   (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
                   (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, Valid (.node nd.id .p1) c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ st.nodes, ∀ sl, ∀ σ, ∃ c, ConsistentWith σ c ∧ Valid (.node nd.id sl) c

private def setNodeV (V : PortEndpoint → Ctx → Prop) (nid : Nat) (f : PortSlot → Ctx → Prop) :
    PortEndpoint → Ctx → Prop
  | .node id sl => if id = nid then f sl else V (.node id sl)
  | ep => V ep

private def EmptyCtx (c : Ctx) : Prop := c = []

private theorem emptyCtx_wf : ∀ c, EmptyCtx c → AllIntvWF c := fun _ hc _ h => by rw [hc] at h; cases h
private theorem emptyCtx_swap : DisjSwapClosed EmptyCtx := fun a _ _ _ _ _ _ h => by
  cases a <;> simp [EmptyCtx] at h
private theorem emptyCtx_real : ∀ σ, ∃ c, ConsistentWith σ c ∧ EmptyCtx c := fun _ => ⟨[], trivial, rfl⟩

private def UnitChainCtx : Nat → Ctx → Prop
  | 0, c => c = []
  | k + 1, c => ∃ b : Bool, ∃ c' : Ctx, c = (FanIntv.unit, b) :: c' ∧ (if b then UnitChainCtx k c' else c' = [])

private theorem unitChainCtx_allUnit (k : Nat) :
    ∀ c, UnitChainCtx k c → ∀ p ∈ c, p.1 = FanIntv.unit := by
  induction k with
  | zero => intro c hc _ h; rw [hc] at h; cases h
  | succ m ih =>
    intro c hc p hp
    rcases hc with ⟨b, c', rfl, hc'⟩
    rcases List.mem_cons.mp hp with rfl | hr
    · rfl
    · cases b with
      | false => rw [hc'] at hr; cases hr
      | true => exact ih c' hc' p hr

private theorem unitChainCtx_wf_hiLeOne (k : Nat) :
    ∀ c, UnitChainCtx k c → AllHiLeOne c ∧ AllIntvWF c := by
  intro c hc
  have hu := unitChainCtx_allUnit k c hc
  refine ⟨fun p hp => by rw [hu p hp]; exact PosRat.le_refl _,
          fun p hp b hlo => by rw [hu p hp] at hlo; cases hlo⟩

private theorem unitChainCtx_swap (k : Nat) : DisjSwapClosed (UnitChainCtx k) := by
  intro a d I J b1 b2 hdisj h
  have hu := unitChainCtx_allUnit k _ h
  have hI : I = FanIntv.unit := hu (I, b1) (List.mem_append_right _ (List.mem_cons_self ..))
  have hJ : J = FanIntv.unit := hu (J, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  subst hI; subst hJ
  exact False.elim (intvDisjoint_irrefl (fun _ h => by cases h) hdisj)

private theorem unitChainCtx_real (k : Nat) : ∀ σ : CtxOracle, ∃ c, ConsistentWith σ c ∧ UnitChainCtx k c := by
  induction k with
  | zero => intro _; exact ⟨[], trivial, rfl⟩
  | succ m ih =>
    intro σ
    cases hb : σ FanIntv.unit 0 with
    | false =>
      exact ⟨[(FanIntv.unit, false)], ⟨hb.symm, trivial⟩, false, [], rfl, rfl⟩
    | true =>
      obtain ⟨c', hcon', huc'⟩ := ih (tailOracle FanIntv.unit σ)
      exact ⟨(FanIntv.unit, true) :: c', ⟨hb.symm, hcon'⟩, true, c', rfl, huc'⟩

private theorem unitChainCtx_popGate (k : Nat) (c : Ctx) :
    UnitChainCtx (k + 1) c ↔ ∃ b c', PopCtx FanIntv.unit b c c' ∧ (if b then UnitChainCtx k c' else c' = []) := by
  constructor
  · rintro ⟨b, c', rfl, hc'⟩; exact ⟨b, c', PopCtx.here c', hc'⟩
  · rintro ⟨b, c', hpop, hc'⟩
    cases hpop with
    | here => exact ⟨b, c', rfl, hc'⟩
    | skip J b' hdisj hpop' =>
      have hJ : J = FanIntv.unit := by
        cases b with
        | false => cases hc'
        | true => exact unitChainCtx_allUnit k _ hc' (J, b') (List.mem_cons_self ..)
      subst hJ
      exact False.elim (intvDisjoint_irrefl (fun _ h => by cases h) hdisj)

private theorem setNodeV_old (V : PortEndpoint → Ctx → Prop) (nid : Nat) (f : PortSlot → Ctx → Prop)
    {ep : PortEndpoint} (h : ∀ sl, ep ≠ .node nid sl) : setNodeV V nid f ep = V ep := by
  cases ep with
  | root => rfl
  | sock _ => rfl
  | node id sl =>
    change (if id = nid then f sl else V (.node id sl)) = V (.node id sl)
    have hne : id ≠ nid := fun heq => h sl (by rw [heq])
    simp [hne]

private theorem addNode_compileCtxInv (st : OpCompileState) (V : PortEndpoint → Ctx → Prop)
    (hI : CompileCtxInv st V) (tag : NodeTag) (orig : Nat) (f : PortSlot → Ctx → Prop)
    (hwf : ∀ sl c, f sl c → AllIntvWF c) (hsw : ∀ sl, DisjSwapClosed (f sl))
    (hreal : ∀ sl σ, ∃ c, ConsistentWith σ c ∧ f sl c)
    (hF : isFanTag tag → ∀ c, f .p0 c ↔ ∃ b c', PopCtx FanIntv.unit b c c' ∧ f (if b then .p2 else .p1) c')
    (hA : tag = .negTag .app → (∀ c, f .p1 c ↔ f .p0 c) ∧ (∀ c, f .p2 c ↔ f .p0 c))
    (hL : tag = .posTag .lam →
      (∀ c, f .p2 c ↔ ∃ c0, f .p0 c0 ∧ c = shiftUpCtx c0) ∧
      ∃ Low : Ctx → Prop,
        (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
        (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
        (∀ c, f .p1 c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ f .p0 c0))
    (hNP : tag ≠ .posTag .dupPos) :
    let res := st.addNode tag orig
    let V' := setNodeV V st.nextId f
    CompileCtxInv res.1 V' ∧
    (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl)) ∧
    V' .root = V .root ∧
    st.nextId < res.1.nextId := by
  dsimp only [OpCompileState.addNode]
  have hold : ∀ id < st.nextId, ∀ sl, setNodeV V st.nextId f (.node id sl) = V (.node id sl) :=
    fun id hid sl => setNodeV_old V st.nextId f (fun _ h => by cases h; omega)
  have hne_ep : ∀ ep, (∀ id sl, ep = .node id sl → id < st.nextId) → setNodeV V st.nextId f ep = V ep :=
    fun ep hep => setNodeV_old V st.nextId f (fun sl heq => by have := hep st.nextId sl heq; omega)
  refine ⟨⟨?_, ?_, hI.noSock, ?_, ?_, ?_, hI.expW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hold, rfl, by omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only; omega
    · have := hI.idLt nd h; dsimp only; omega
  · intro a ha b hb heq
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := hI.idLt b hb'; dsimp only at heq; exfalso; omega
    · have := hI.idLt a ha'; dsimp only at heq; exfalso; omega
    · exact hI.nodup a ha' b hb' heq
  · intro e he; exact ⟨fun id sl h => by have := (hI.wireLt e he).1 id sl h; dsimp only; omega,
                       fun id sl h => by have := (hI.wireLt e he).2 id sl h; dsimp only; omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h; exact hNP; exact hI.noPosF nd h
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; exact ⟨rfl, rfl, rfl⟩; exact hI.fanId nd h ht
  · intro ep c hc; cases ep with
    | root => exact hI.wfCtx .root c hc
    | sock k => exact hI.wfCtx (.sock k) c hc
    | node id sl =>
      dsimp only [setNodeV] at hc; split at hc
      · exact hwf sl c hc
      · exact hI.wfCtx _ c hc
  · intro ep; cases ep with
    | root => exact hI.swapClosed .root
    | sock k => exact hI.swapClosed (.sock k)
    | node id sl => dsimp only [setNodeV]; split; exact hsw sl; exact hI.swapClosed _
  · intro e he c
    rw [hne_ep e.src (hI.wireLt e he).1, hne_ep e.dst (hI.wireLt e he).2]; exact hI.wireLaw e he c
  · intro nd hnd ht c; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl, dupLamCount]
      have h0 : barrierPt PosHomeo.id 0 = none := by unfold barrierPt; simp
      have hfi : (⟨barrierPt PosHomeo.id 0, PosHomeo.id.fwd PosRat.one⟩ : FanIntv) = FanIntv.unit := by rw [h0]; rfl
      rw [hfi]; simp only [setNodeV, ↓reduceIte]
      simpa [Bool.apply_cond] using hF ht c
    · have hite : ∀ b : Bool, setNodeV V st.nextId f (if b then .node nd.id .p2 else .node nd.id .p1) =
          V (if b then .node nd.id .p2 else .node nd.id .p1) :=
        fun b => by cases b <;> exact hold _ (hI.idLt nd h) _
      simp only [hold _ (hI.idLt nd h) .p0, hite]
      exact hI.fanLaw nd h ht c
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeV, ↓reduceIte]; exact hA ht
    · have hA0 := hI.appLaw nd h ht
      exact ⟨fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hA0.1 c,
             fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hA0.2 c⟩
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeV, ↓reduceIte]; exact hL ht
    · obtain ⟨h2, Low, hLow⟩ := hI.lamLaw nd h ht
      refine ⟨fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1,
              fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hLow.2.2.2 c⟩
  · intro nd hnd sl σ; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeV, ↓reduceIte]; exact hreal sl σ
    · rw [hold _ (hI.idLt nd h)]; exact hI.realizable nd h sl σ

private theorem addWire_compileCtxInv (st : OpCompileState) (V : PortEndpoint → Ctx → Prop)
    (hI : CompileCtxInv st V) (src dst : PortEndpoint) (w : PosHomeo)
    (hnsS : ∀ k, src ≠ .sock k) (hnsD : ∀ k, dst ≠ .sock k)
    (hltS : ∀ id sl, src = .node id sl → id < st.nextId)
    (hltD : ∀ id sl, dst = .node id sl → id < st.nextId)
    (hexp : IsExpanding w)
    (hwlaw : ∀ c, V src c ↔ V dst (mapCtx w c)) :
    CompileCtxInv (st.addWire src dst w) V := by
  refine ⟨hI.idLt, hI.nodup, ?_, ?_, hI.noPosF, hI.fanId, ?_, hI.wfCtx, hI.swapClosed, ?_, hI.fanLaw, hI.appLaw, hI.lamLaw, hI.realizable⟩
  · intro e he k; rcases List.mem_cons.mp he with rfl | h; exact ⟨hnsS k, hnsD k⟩; exact hI.noSock e h k
  · intro e he; rcases List.mem_cons.mp he with rfl | h; exact ⟨hltS, hltD⟩; exact hI.wireLt e h
  · intro e he; rcases List.mem_cons.mp he with rfl | h; exact hexp; exact hI.expW e h
  · intro e he c; rcases List.mem_cons.mp he with rfl | h; exact hwlaw c; exact hI.wireLaw e h c

private theorem wireVarUsesOp_compileCtxInv (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) (V : PortEndpoint → Ctx → Prop) (hI : CompileCtxInv st V)
    (hsrcS : ∀ k, srcEp ≠ .sock k) (hsrcL : ∀ id sl, srcEp = .node id sl → id < st.nextId)
    (hsrcV : V srcEp = UnitChainCtx (uses.length - 1))
    (huses : ∀ p ∈ uses, (∀ k, p.1 ≠ .sock k) ∧ (∀ id sl, p.1 = .node id sl → id < st.nextId) ∧ V p.1 = EmptyCtx) :
    ∃ V' : PortEndpoint → Ctx → Prop,
      let st' := wireVarUsesOp srcEp uses st
      CompileCtxInv st' V' ∧ st.nextId ≤ st'.nextId ∧
      (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl)) ∧
      V' .root = V .root := by
  induction uses generalizing srcEp st V with
  | nil =>
    dsimp only [wireVarUsesOp]
    have h1 := addNode_compileCtxInv st V hI (.negTag .eraNeg) 0 (fun _ => EmptyCtx)
      (fun _ => emptyCtx_wf) (fun _ => emptyCtx_swap) (fun _ => emptyCtx_real)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h) (by decide)
    let st1 := (st.addNode (.negTag .eraNeg) 0).1
    let V1 := setNodeV V st.nextId (fun _ => EmptyCtx)
    have hsrc1 : V1 srcEp = EmptyCtx := by
      dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcV]; rfl
    have h2 := addWire_compileCtxInv st1 V1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
      hsrcS (fun _ h => by cases h) (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
      (fun id sl h => by cases h; exact h1.2.2.2) isExpanding_id
      (fun c => by rw [mapCtx_id, hsrc1]; simp [V1, setNodeV])
    exact ⟨V1, h2, Nat.le_of_lt h1.2.2.2, h1.2.1, h1.2.2.1⟩
  | cons u rest ih =>
    rcases u with ⟨ep1, k1⟩
    cases rest with
    | nil =>
      dsimp only [wireVarUsesOp]
      have hu := huses (ep1, k1) (List.mem_cons_self ..)
      have hsrc0 : V srcEp = EmptyCtx := by rw [hsrcV]; rfl
      have h2 := addWire_compileCtxInv st V hI srcEp ep1 (iterateHomeo genx k1)
        hsrcS hu.1 hsrcL hu.2.1 (isExpanding_iterate isExpanding_genx k1)
        (fun c => by
          rw [hsrc0, hu.2.2]; unfold EmptyCtx
          constructor
          · rintro rfl; rfl
          · intro h; cases c with | nil => rfl | cons _ _ => simp [mapCtx] at h)
      exact ⟨V, h2, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | cons u2 rest2 =>
      dsimp only [wireVarUsesOp]
      have hu1 := huses (ep1, k1) (List.mem_cons_self ..)
      let lenR := (u2 :: rest2).length
      have hlenEq : ((ep1, k1) :: u2 :: rest2).length - 1 = (lenR - 1) + 1 := by simp [lenR]
      let fN : PortSlot → Ctx → Prop := fun sl =>
        match sl with
        | .p0 => UnitChainCtx ((lenR - 1) + 1)
        | .p1 => EmptyCtx
        | .p2 => UnitChainCtx (lenR - 1)
      have h1 := addNode_compileCtxInv st V hI (.negTag .dupNeg) st.nextOrigin fN
        (fun sl => by cases sl with | p0 => exact fun c h => (unitChainCtx_wf_hiLeOne _ c h).2 | p1 => exact emptyCtx_wf | p2 => exact fun c h => (unitChainCtx_wf_hiLeOne _ c h).2)
        (fun sl => by cases sl with | p0 => exact unitChainCtx_swap _ | p1 => exact emptyCtx_swap | p2 => exact unitChainCtx_swap _)
        (fun sl => by cases sl with | p0 => exact unitChainCtx_real _ | p1 => exact emptyCtx_real | p2 => exact unitChainCtx_real _)
        (fun _ c => by simpa [fN, Bool.apply_cond, EmptyCtx] using unitChainCtx_popGate (lenR - 1) c)
        (fun h => by cases h) (fun h => by cases h) (by decide)
      let st1 := (st.addNode (.negTag .dupNeg) st.nextOrigin).1
      let V1 := setNodeV V st.nextId fN
      have hsrc1 : V1 srcEp = UnitChainCtx ((lenR - 1) + 1) := by
        dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcV, hlenEq]
      have hep1 : V1 ep1 = EmptyCtx := by
        dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hu1.2.1 _ sl heq; omega), hu1.2.2]
      have h2 := addWire_compileCtxInv st1 V1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
        hsrcS (fun _ h => by cases h) (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
        (fun id sl h => by cases h; exact h1.2.2.2) isExpanding_id
        (fun c => by rw [mapCtx_id, hsrc1]; simp [V1, setNodeV, fN])
      have h3 := addWire_compileCtxInv _ V1 h2 (.node st.nextId .p1) ep1 (iterateHomeo genx k1)
        (fun _ h => by cases h) hu1.1 (fun id sl h => by cases h; exact h1.2.2.2)
        (fun id sl h => Nat.lt_trans (hu1.2.1 id sl h) h1.2.2.2) (isExpanding_iterate isExpanding_genx k1)
        (fun c => by
          rw [hep1]; simp only [V1, setNodeV, ↓reduceIte, fN, EmptyCtx]
          exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => simp [mapCtx] at h⟩)
      have hrec := ih (.node st.nextId .p2) _ V1 h3
        (fun _ h => by cases h) (fun id sl h => by cases h; exact h1.2.2.2)
        (by simp [V1, setNodeV, fN, lenR])
        (by
          intro p hp; have hp0 := huses p (List.mem_cons_of_mem _ hp)
          refine ⟨hp0.1, fun id sl h => Nat.lt_trans (hp0.2.1 id sl h) h1.2.2.2, ?_⟩
          dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hp0.2.1 _ sl heq; omega), hp0.2.2])
      rcases hrec with ⟨VF, hIF, hleF, holdF, hrootF⟩
      refine ⟨VF, hIF, Nat.le_trans (Nat.le_of_lt h1.2.2.2) hleF, ?_, hrootF.trans h1.2.2.1⟩
      intro id hid sl; exact (holdF id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl)

private theorem compileOpRec_compileCtxInv (t : UTLC) :
    ∀ (st : OpCompileState) (V : PortEndpoint → Ctx → Prop),
      CompileCtxInv st V →
      ∃ V' : PortEndpoint → Ctx → Prop,
        let res := compileOpRec t st
        CompileCtxInv res.2.2 V' ∧ st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl)) ∧
        V' .root = V .root ∧
        (∀ ep, res.1 = .port ep → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧ V' ep = EmptyCtx) ∧
        (∀ e ∈ res.2.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < res.2.2.nextId) ∧ V' e.2.1 = EmptyCtx) := by
  induction t with
  | var k =>
    intro st V hI
    exact ⟨V, hI, Nat.le_refl _, fun _ _ _ => rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | lam body ih =>
    intro st V hI
    dsimp only [compileOpRec, OpCompileState.addNode]
    let st1 : OpCompileState := { nodes := { id := st.nextId, tag := .posTag .lam, origin := 0, fanWire := PosHomeo.id, baseJ := 0, tower := [] } :: st.nodes, wires := st.wires, nextId := st.nextId + 1, nextOrigin := st.nextOrigin }
    let resB := compileOpRec body st1
    let p3 := match resB.1 with
      | .port ep => (resB.2.1, resB.2.2.addWire ep (.node st.nextId .p2) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p2, 0) :: resB.2.1, resB.2.2)
    let boundUses := p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let kDepth := boundUses.length - 1
    let fL : PortSlot → Ctx → Prop := fun sl => match sl with | .p0 => EmptyCtx | .p1 => UnitChainCtx kDepth | .p2 => EmptyCtx
    have hL_lam : (∀ c, fL .p2 c ↔ ∃ c0, fL .p0 c0 ∧ c = shiftUpCtx c0) ∧
        ∃ Low : Ctx → Prop,
          (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
          (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
          (∀ c, fL .p1 c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ fL .p0 c0) := by
      refine ⟨fun c => by
        simp only [fL, EmptyCtx]
        exact ⟨fun h => ⟨[], rfl, by rw [h]; rfl⟩, fun ⟨_, h1, h2⟩ => by rw [h1] at h2; exact h2⟩,
        UnitChainCtx kDepth, unitChainCtx_wf_hiLeOne kDepth, unitChainCtx_swap kDepth, unitChainCtx_real kDepth, ?_⟩
      intro c; dsimp only [fL, EmptyCtx]
      constructor
      · intro hc
        have hwh := unitChainCtx_wf_hiLeOne kDepth c hc
        refine ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩,
                by rw [lowPart_of_allHiLeOne hwh.1]; exact hc,
                [], by rw [highPart_of_allHiLeOne hwh.2 hwh.1]; rfl, rfl⟩
      · rintro ⟨hsp, hlow, c0, hhi, rfl⟩
        have hhi0 : highPart c = [] := hhi
        have hallLow : AllHiLeOne c := by
          intro p hp
          rcases (hsp p hp).2 with h1 | h2
          · exact h1
          · have hmem : p ∈ highPart c := List.mem_filter.mpr ⟨hp, (isGeOneBool_iff p.1).mpr h2⟩
            rw [hhi0] at hmem; cases hmem
        rwa [lowPart_of_allHiLeOne hallLow] at hlow
    have h1 := addNode_compileCtxInv st V hI (.posTag .lam) 0 fL
      (fun sl => by cases sl with | p0 => exact emptyCtx_wf | p1 => exact fun c h => (unitChainCtx_wf_hiLeOne kDepth c h).2 | p2 => exact emptyCtx_wf)
      (fun sl => by cases sl with | p0 => exact emptyCtx_swap | p1 => exact unitChainCtx_swap kDepth | p2 => exact emptyCtx_swap)
      (fun sl => by cases sl with | p0 => exact emptyCtx_real | p1 => exact unitChainCtx_real kDepth | p2 => exact emptyCtx_real)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => hL_lam) (by decide)
    let V1 := setNodeV V st.nextId fL
    rcases ih st1 V1 h1.1 with ⟨V2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    have hlid_lt2 : st.nextId < resB.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have hV2_lid : ∀ sl, V2 (.node st.nextId sl) = fL sl := fun sl => by
      rw [hold2 st.nextId h1.2.2.2 sl]; simp [V1, setNodeV]
    have hstep3 : CompileCtxInv p3.2 V2 ∧ p3.2.nextId = resB.2.2.nextId ∧
        (∀ e ∈ p3.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p3.2.nextId) ∧ V2 e.2.1 = EmptyCtx) := by
      dsimp only [p3]
      cases hbp : resB.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hbp
        refine ⟨addWire_compileCtxInv _ V2 hI2 ep (.node st.nextId .p2) PosHomeo.id
                  hp.1 (fun _ h => by cases h) hp.2.1 (fun id sl h => by cases h; exact hlid_lt2)
                  isExpanding_id (fun c => by rw [mapCtx_id, hp.2.2, hV2_lid .p2]),
                rfl, henv2⟩
      | var k =>
        dsimp only; refine ⟨hI2, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; exact hlid_lt2, hV2_lid .p2⟩
        · exact henv2 e hrest
    rcases hstep3 with ⟨hI3, hnid3, henv3⟩
    have hbound : ∀ u ∈ boundUses, (∀ k, u.1 ≠ .sock k) ∧ (∀ id sl, u.1 = .node id sl → id < p3.2.nextId) ∧ V2 u.1 = EmptyCtx := by
      intro u hu
      rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩
      by_cases he0 : e.1 = 0
      · rw [if_pos he0] at hfm; cases hfm; exact henv3 e he
      · rw [if_neg he0] at hfm; cases hfm
    have hwv := wireVarUsesOp_compileCtxInv (.node st.nextId .p1) boundUses p3.2 V2 hI3
      (fun _ h => by cases h) (fun id sl h => by cases h; rw [hnid3]; exact hlid_lt2)
      (hV2_lid .p1) hbound
    rcases hwv with ⟨V4, hI4, hle4, hold4, hroot4⟩
    have hle_tot : st.nextId ≤ (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId :=
      Nat.le_trans (Nat.le_of_lt hlid_lt2) (by rw [← hnid3]; exact hle4)
    refine ⟨V4, hI4, hle_tot, ?_, hroot4.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl
      exact (hold4 id (by rw [hnid3]; exact Nat.lt_trans hid hlid_lt2) sl).trans
        ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      refine ⟨fun _ h => (nomatch h), fun id sl h => by cases h; exact Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4, ?_⟩
      show V4 (.node st.nextId .p0) = EmptyCtx
      rw [hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0, hV2_lid .p0]
    · intro e he
      rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩
      by_cases h0 : e0.1 = 0
      · rw [if_pos h0] at hfm; cases hfm
      · rw [if_neg h0] at hfm; cases hfm
        have h3 := henv3 e0 he0
        refine ⟨h3.1, fun id sl h => Nat.lt_of_lt_of_le (h3.2.1 id sl h) hle4, ?_⟩
        cases hep : e0.2.1 with
        | root => rw [hroot4]; have := h3.2.2; rwa [hep] at this
        | sock sid => exact False.elim (h3.1 sid hep)
        | node id sl =>
          rw [hold4 id (h3.2.1 id sl hep) sl]; have := h3.2.2; rwa [hep] at this
  | app fn arg ihf iha =>
    intro st V hI
    dsimp only [compileOpRec]
    have h1 := addNode_compileCtxInv st V hI (.negTag .app) 0 (fun _ => EmptyCtx)
      (fun _ => emptyCtx_wf) (fun _ => emptyCtx_swap) (fun _ => emptyCtx_real)
      (fun h => by rcases h with h | h <;> cases h)
      (fun _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩) (fun h => by cases h) (by decide)
    let st1 := (st.addNode (.negTag .app) 0).1
    let V1 := setNodeV V st.nextId (fun _ => EmptyCtx)
    rcases ihf st1 V1 h1.1 with ⟨V2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    let resF := compileOpRec fn st1
    rcases iha resF.2.2 V2 hI2 with ⟨V3, hI3, hle3, hold3, hroot3, hplug3, henv3⟩
    let resA := compileOpRec arg resF.2.2
    have haid_lt2 : st.nextId < resF.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have haid_lt3 : st.nextId < resA.2.2.nextId := Nat.lt_of_lt_of_le haid_lt2 hle3
    have hV3_aid : ∀ sl, V3 (.node st.nextId sl) = EmptyCtx := fun sl => by
      rw [hold3 st.nextId haid_lt2 sl, hold2 st.nextId h1.2.2.2 sl]; simp [V1, setNodeV]
    have hV3_eq2 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < resF.2.2.nextId) → V3 ep = V2 ep := by
      intro ep hns hlt; cases ep with
      | root => exact hroot3
      | sock sid => exact False.elim (hns sid rfl)
      | node id sl => exact hold3 id (hlt id sl rfl) sl
    let p4 := match resF.1 with
      | .port ep => (resF.2.1, resA.2.2.addWire ep (.node st.nextId .p0) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p0, 0) :: resF.2.1, resA.2.2)
    have hstep4 : CompileCtxInv p4.2 V3 ∧ p4.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p4.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p4.2.nextId) ∧ V3 e.2.1 = EmptyCtx) := by
      dsimp only [p4]
      cases hfp : resF.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hfp
        refine ⟨addWire_compileCtxInv resA.2.2 V3 hI3 ep (.node st.nextId .p0) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => Nat.lt_of_lt_of_le (hp.2.1 id sl h) hle3)
                  (fun id sl h => by cases h; exact haid_lt3) isExpanding_id
                  (fun c => by rw [mapCtx_id, hV3_eq2 ep hp.1 hp.2.1, hp.2.2, hV3_aid .p0]),
                rfl, fun e he => ?_⟩
        have he2 := henv2 e he
        exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3, by rw [hV3_eq2 _ he2.1 he2.2.1, he2.2.2]⟩
      | var k =>
        dsimp only; refine ⟨hI3, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; exact haid_lt3, hV3_aid .p0⟩
        · have he2 := henv2 e hrest
          exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3, by rw [hV3_eq2 _ he2.1 he2.2.1, he2.2.2]⟩
    rcases hstep4 with ⟨hI4, hnid4, henv4⟩
    let p5 := match resA.1 with
      | .port ep => (resA.2.1, p4.2.addWire ep (.node st.nextId .p1) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p1, 0) :: resA.2.1, p4.2)
    have hstep5 : CompileCtxInv p5.2 V3 ∧ p5.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p5.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p5.2.nextId) ∧ V3 e.2.1 = EmptyCtx) := by
      dsimp only [p5]
      cases hap : resA.1 with
      | port ep =>
        dsimp only; have hp := hplug3 ep hap
        refine ⟨addWire_compileCtxInv p4.2 V3 hI4 ep (.node st.nextId .p1) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => by rw [hnid4]; exact hp.2.1 id sl h)
                  (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3) isExpanding_id
                  (fun c => by rw [mapCtx_id, hp.2.2, hV3_aid .p1]),
                hnid4, fun e he => ?_⟩
        have he3 := henv3 e he
        exact ⟨he3.1, fun id sl h => by show id < p4.2.nextId; rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
      | var k =>
        dsimp only; refine ⟨hI4, hnid4, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; rw [hnid4]; exact haid_lt3, hV3_aid .p1⟩
        · have he3 := henv3 e hrest
          exact ⟨he3.1, fun id sl h => by rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
    rcases hstep5 with ⟨hI5, hnid5, henv5⟩
    refine ⟨V3, hI5, by show st.nextId ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_of_lt haid_lt3, ?_, hroot3.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl; exact (hold3 id (Nat.lt_trans hid haid_lt2) sl).trans ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3, hV3_aid .p2⟩
    · intro e he; rcases List.mem_append.mp he with h1' | h2'
      · have h := henv4 e h1'; exact ⟨h.1, fun id sl heq => by show id < p5.2.nextId; rw [hnid5, ← hnid4]; exact h.2.1 id sl heq, h.2.2⟩
      · exact henv5 e h2'

/-- **SECTION 3 HEADLINE 4 (`theorem_translateOpNet_fullHalfBarrierInv`)**:
    EVERY closed UTLC term `ct : ClosedTerm` compiles via `translateOpNet ct` to an `OpNet`
    satisfying ALL operational invariants SIMULTANEOUSLY:
      `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasOpNetContextTyping ∧
       PosFanBetaGeOne ∧ PosFanWireBetaGeOne ∧ LamBinderWireGeOne`! -/
theorem theorem_translateOpNet_fullHalfBarrierInv (ct : ClosedTerm) :
    let net := translateOpNet ct
    OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧ HasOpNetContextTyping net ∧
    PosFanBetaGeOne net ∧ PosFanWireBetaGeOne net ∧ LamBinderWireGeOne net := by
  have hI0 : CompileCtxInv ⟨[], [], 0, 1⟩ (fun _ => EmptyCtx) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ => emptyCtx_wf), (fun _ => emptyCtx_swap),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases compileOpRec_compileCtxInv ct.term ⟨[], [], 0, 1⟩ (fun _ => EmptyCtx) hI0 with
    ⟨V, hI, _, _, hroot, hplug, _⟩
  have hfinal : CompileCtxInv
      (match (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
       | .port ep => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2.addWire ep .root PosHomeo.id
       | .var _ => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2) V := by
    cases hp : (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
    | port ep =>
      have he := hplug ep hp
      exact addWire_compileCtxInv _ V hI ep .root PosHomeo.id he.1 (fun _ h => by cases h) he.2.1
        (fun _ _ h => by cases h) isExpanding_id (fun c => by rw [mapCtx_id, he.2.2, hroot])
    | var _ => exact hI
  refine ⟨⟨hfinal.idLt, hfinal.nodup, hfinal.noSock, hfinal.wireLt⟩,
          fun nd hnd ht t => by rcases hfinal.fanId nd hnd ht with ⟨hfw, hbj, htw⟩; rw [hfw, hbj, htw]; rfl,
          fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht),
          ⟨⟨V, hfinal.wfCtx, hfinal.swapClosed, hfinal.wireLaw, hfinal.fanLaw, hfinal.appLaw, hfinal.lamLaw, hfinal.realizable⟩⟩,
          fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht),
          fun nd hnd ht _ _ _ => False.elim (hfinal.noPosF nd hnd ht),
          fun _ _ _ e he _ => hfinal.expW e he PosRat.one⟩

/-- **SECTION 3 HEADLINE 5 (`theorem_runOpSched_nonBeta8_closes_all_dl_dup_comm`)**:
    MULTI-STEP `8/9`-RULE `NonBeta` CLOSURE (ARBITRARY `dl >= 1` vs `dl >= 1` `dup_comm`!):
    Starting from ANY `OpNet` satisfying `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧
    HasOpNetContextTyping` (including EVERY `translateOpNet ct` AND EVERY state obtained after
    arbitrary `LinearGeOneBeta` steps!), EVERY `NonBeta` schedule preserves ALL invariants and
    UNCONDITIONALLY CLOSES `FanIntervalDisjoint`, `HalfBarrierScreened`, AND `1 <= d_sep_stack <= dupLamCount`
    at EVERY live `P.0 -> N.0` `dup_comm` collision — EVEN WHEN `dl(u) >= 1` AND `dl(v) >= 1`! -/
theorem theorem_runOpSched_nonBeta8_closes_all_dl_dup_comm
    (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet}
    (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (hCT : HasOpNetContextTyping net) (sched : List (Nat × Nat))
    (hNB : IsNonBetaTrace bridgeOf net sched) :
    let netF := (runOpSched bridgeOf net sched).1
    OpNetFreshWF netF ∧ FanTowerConsistent netF ∧ PosFanHasDupLam netF ∧ HasOpNetContextTyping netF ∧
    ∀ u v : OpNode, ∀ em : OpWire,
      u ∈ netF.nodes → v ∈ netF.nodes → em ∈ netF.wires →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
      em.weight.fwd u.fanPt ≠ v.fanPt →
      (em.weight.fwd u.fanPt < v.fanPt ∧
        HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧
        1 ≤ v.dl ∧
        ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
      (v.fanPt < em.weight.fwd u.fanPt ∧
        HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
        1 ≤ u.dl ∧
        ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) := by
  induction sched generalizing net with
  | nil =>
    exact ⟨hW, hT, hP, hCT, fun u v em hu hv hem hut hvt hs hd hcomm =>
      theorem_contextTyping_closes_halfBarrier_and_dSep hT hCT hu hv hem hut hvt hs hd hcomm⟩
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    rcases hNB with ⟨hstep, hrest⟩
    have h1 := theorem_stepOpNet_nonBeta8_preserves_fullInv bridgeOf hW hT hP hCT uid vid hstep
    exact ih h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 hrest

/-! ### Part 3.5: Exact Refutation of Sprint 59D's Two Minimal Obstructions `obsNet1` & `obsNet2`! -/

def obsNodeU1 : OpNode := ⟨0, .posTag .dupPos, 1, dupLamFan genx PosHomeo.id, 1, [FanStep.dupLam PosHomeo.id]⟩
def obsNodeV1 : OpNode := ⟨1, .negTag .dupNeg, 2, dupLamFan PosHomeo.id PosHomeo.id, 0, [FanStep.dupLam PosHomeo.id]⟩
def obsWire1  : OpWire := ⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩
def obsNet1   : OpNet  := ⟨[obsNodeU1, obsNodeV1], [obsWire1], 2, 3, 0⟩

def obsNodeU2 : OpNode := ⟨0, .posTag .dupPos, 1, dupLamFan PosHomeo.id genx, 0, [FanStep.dupLam genx]⟩
def obsNodeV2 : OpNode := ⟨1, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩
def obsWire2  : OpWire := ⟨.node 0 .p0, .node 1 .p0, genX⟩
def obsNet2   : OpNet  := ⟨[obsNodeU2, obsNodeV2], [obsWire2], 2, 3, 0⟩

/-- **SECTION 3 HEADLINE 6 (`theorem_obsNet1_and_obsNet2_ruled_out`)**:
    BOTH minimal 2-node obstructions from Sprint 59D are STRICTLY RULED OUT by Sprint 60D's
    strengthened invariants:
      1. `¬ HasOpNetContextTyping obsNet1` (`obsNet1`'s overlapping `(1, 3]` vs `(1, 2]` violates `PopCtx`!);
      2. `¬ PosFanWireBetaGeOne obsNet2` (`obsNet2`'s `X(beta(u)) = X(1) = 1/2 < 1` violates `PosFanWireBetaGeOne`!) -/
theorem theorem_obsNet1_and_obsNet2_ruled_out :
    ¬ HasOpNetContextTyping obsNet1 ∧ ¬ PosFanWireBetaGeOne obsNet2 := by
  constructor
  · intro hCT
    have hd := (theorem_contextTyping_implies_fanIntervalDisjoint_all_dl hCT
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..) rfl rfl rfl rfl).2
    have hu1_fp : obsNodeU1.fanPt = PosRat.three := by
      change (liftHomeo (PosHomeo.comp genx PosHomeo.id.inv)).fwd (genx.fwd PosRat.one) = PosRat.three
      rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]
      change PosRat.addNat 1 (genx.fwd PosRat.one) = PosRat.three
      rw [genx_eval_ge_one (PosRat.le_refl _), PosRat.addNat_one_one, PosRat.addNat_one_two]
    have hv1_fp : obsNodeV1.fanPt = PosRat.two := by
      change (liftHomeo (PosHomeo.comp PosHomeo.id PosHomeo.id.inv)).fwd (genx.fwd PosRat.one) = PosRat.two
      rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]
      exact PosRat.addNat_one_one
    have hu1_b : obsNodeU1.betaPt = some PosRat.one := barrierPt_dupLam_zero genx PosHomeo.id
    have hv1_b : obsNodeV1.betaPt = some PosRat.one := barrierPt_dupLam_zero PosHomeo.id PosHomeo.id
    rcases hd with heq | ⟨bv, hbv, hle⟩ | ⟨bu, hbu, hle⟩
    · change obsNodeU1.fanPt = obsNodeV1.fanPt at heq
      rw [hu1_fp, hv1_fp] at heq
      exact PosRat.lt_irrefl PosRat.two (heq ▸ PosRat.two_lt_three)
    · rw [hv1_b] at hbv; cases hbv
      change obsNodeU1.fanPt ≤ PosRat.one at hle
      rw [hu1_fp] at hle
      exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.lt_trans PosRat.one_lt_two PosRat.two_lt_three) hle)
    · rw [hu1_b] at hbu; cases hbu
      change obsNodeV1.fanPt ≤ PosRat.one at hle
      rw [hv1_fp] at hle
      exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le PosRat.one_lt_two hle)
  · intro hPW
    rcases hPW obsNodeU2 (List.mem_cons_self ..) rfl obsWire2 (List.mem_cons_self ..) rfl with ⟨b, hb, h1⟩
    have hu2_b : obsNodeU2.betaPt = some PosRat.one := barrierPt_dupLam_zero PosHomeo.id genx
    rw [hu2_b] at hb; cases hb
    change PosRat.one ≤ genX.fwd PosRat.one at h1
    rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one] at h1
    exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_le_of_lt h1 PosRat.halfOne_lt_one)


/-! ============================================================================
    SECTION 4: Assault 2 — Extended Operational `(H1)` (`RightmostLe(w_NB, id)`)
               Multi-`beta` & `COMM`-Conjugation Closure (`SingleLamOpBridgeExpr60D`)
    ============================================================================ -/

/-- `u` lies strictly below `v` immediately to the left of their rightmost disagreement `r`. -/
def RightmostLt (u v : PosHomeo) (r : PosRat) : Prop :=
  (∀ t : PosRat, r ≤ t → u.fwd t = v.fwd t) ∧
  ∃ a : PosRat, a < r ∧ ∀ t : PosRat, a < t → t < r → u.fwd t < v.fwd t

/-- `RightmostLe u v`: either `u = v` pointwise, or `u < v` on a left neighborhood of rightmost disagreement `r`. -/
def RightmostLe (u v : PosHomeo) : Prop :=
  (∀ t : PosRat, u.fwd t = v.fwd t) ∨ ∃ r : PosRat, RightmostLt u v r

theorem not_rightmostLe_of_rightmostLt_rev {u v : PosHomeo} {r : PosRat}
    (hrev : RightmostLt v u r) : ¬ RightmostLe u v := by
  intro hle
  rcases hrev with ⟨hge, a, har, hlt⟩
  rcases hle with heq | ⟨r', hge', a', ha'r', hlt'⟩
  · have hm := PosRat.lt_mid har
    have h1 := hlt (PosRat.mid a r) hm.1 hm.2
    rw [heq (PosRat.mid a r)] at h1
    exact PosRat.lt_irrefl _ h1
  · rcases PosRat.lt_trich r r' with hrr' | rfl | hr'r
    · let lo := PosRat.max r a'
      have hlo : lo < r' := PosRat.max_lt_iff.mpr ⟨hrr', ha'r'⟩
      have hm := PosRat.lt_mid hlo
      have h1 := hlt' (PosRat.mid lo r') (PosRat.lt_of_le_of_lt (PosRat.right_le_max r a') hm.1) hm.2
      have h2 := hge (PosRat.mid lo r') (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r a') hm.1))
      rw [h2] at h1; exact PosRat.lt_irrefl _ h1
    · let lo := PosRat.max a a'
      have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨har, ha'r'⟩
      have hm := PosRat.lt_mid hlo
      have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.left_le_max a a') hm.1) hm.2
      have h2 := hlt' (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max a a') hm.1) hm.2
      exact PosRat.lt_irrefl _ (PosRat.lt_trans h1 h2)
    · let lo := PosRat.max r' a
      have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨hr'r, har⟩
      have hm := PosRat.lt_mid hlo
      have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max r' a) hm.1) hm.2
      have h2 := hge' (PosRat.mid lo r) (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r' a) hm.1))
      rw [h2] at h1; exact PosRat.lt_irrefl _ h1

theorem rightmostLe_comp_id {u v : PosHomeo}
    (hu : RightmostLe u PosHomeo.id) (hv : RightmostLe v PosHomeo.id) :
    RightmostLe (PosHomeo.comp u v) PosHomeo.id := by
  rcases hu with hueq | ⟨ru, hgeu, au, hauru, hltu⟩
  · rcases hv with hveq | ⟨rv, hgev, av, havrv, hltv⟩
    · left; intro t; change v.fwd (u.fwd t) = t; rw [hueq, hveq]; rfl
    · right; refine ⟨rv, fun t ht => ?_, av, havrv, fun t h1 h2 => ?_⟩
      · change v.fwd (u.fwd t) = t; rw [hueq]; exact hgev t ht
      · change v.fwd (u.fwd t) < t; rw [hueq]; exact hltv t h1 h2
  · rcases hv with hveq | ⟨rv, hgev, av, havrv, hltv⟩
    · right; refine ⟨ru, fun t ht => ?_, au, hauru, fun t h1 h2 => ?_⟩
      · change v.fwd (u.fwd t) = t; rw [hveq]; exact hgeu t ht
      · change v.fwd (u.fwd t) < t; rw [hveq]; exact hltu t h1 h2
    · rcases PosRat.lt_trich ru rv with hr | rfl | hr
      · right
        let lo := PosRat.max ru av
        have hlo : lo < rv := PosRat.max_lt_iff.mpr ⟨hr, havrv⟩
        refine ⟨rv, fun t ht => ?_, lo, hlo, fun t h1 h2 => ?_⟩
        · change v.fwd (u.fwd t) = t
          rw [hgeu t (PosRat.le_trans (PosRat.le_of_lt hr) ht)]; exact hgev t ht
        · change v.fwd (u.fwd t) < t
          rw [hgeu t (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max ru av) h1))]
          exact hltv t (PosRat.lt_of_le_of_lt (PosRat.right_le_max ru av) h1) h2
      · right
        let lo := PosRat.max au (PosRat.max av (u.bwd av))
        have hub : u.bwd av < ru := by
          rw [← u.fwd_lt_iff, u.fwd_bwd, hgeu ru (PosRat.le_refl _)]; exact havrv
        have hlo : lo < ru := PosRat.max_lt_iff.mpr ⟨hauru, PosRat.max_lt_iff.mpr ⟨havrv, hub⟩⟩
        refine ⟨ru, fun t ht => ?_, lo, hlo, fun t h1 h2 => ?_⟩
        · change v.fwd (u.fwd t) = t; rw [hgeu t ht]; exact hgev t ht
        · change v.fwd (u.fwd t) < t
          have hut : u.fwd t < t := hltu t (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) h1) h2
          have hu_gt : av < u.fwd t := by
            have h1' := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) h1)
            have hm := u.strictMono h1'; rwa [u.fwd_bwd] at hm
          exact PosRat.lt_trans (hltv (u.fwd t) hu_gt (PosRat.lt_trans hut h2)) hut
      · right
        let lo := PosRat.max au (u.bwd rv)
        have hub : u.bwd rv < ru := by
          rw [← u.fwd_lt_iff, u.fwd_bwd, hgeu ru (PosRat.le_refl _)]; exact hr
        have hlo : lo < ru := PosRat.max_lt_iff.mpr ⟨hauru, hub⟩
        refine ⟨ru, fun t ht => ?_, lo, hlo, fun t h1 h2 => ?_⟩
        · change v.fwd (u.fwd t) = t
          rw [hgeu t ht]; exact hgev t (PosRat.le_trans (PosRat.le_of_lt hr) ht)
        · change v.fwd (u.fwd t) < t
          have hut : u.fwd t < t := hltu t (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) h1) h2
          have hu_ge : rv ≤ u.fwd t := by
            have h1' := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) h1
            have hm := u.strictMono h1'; rw [u.fwd_bwd] at hm; exact PosRat.le_of_lt hm
          rw [hgev (u.fwd t) hu_ge]; exact hut

theorem theorem_conj_preserves_rightmostLt_id (v w : PosHomeo) {r : PosRat}
    (hw : RightmostLt w PosHomeo.id r) :
    RightmostLt (PosHomeo.conj v w) PosHomeo.id (v.fwd r) := by
  rcases hw with ⟨hge, a, har, hlt⟩
  refine ⟨fun t ht => ?_, v.fwd a, v.strictMono har, fun t h1 h2 => ?_⟩
  · change v.fwd (w.fwd (v.bwd t)) = t
    have hbt : r ≤ v.bwd t := by have hm := v.bwd_mono ht; rwa [v.bwd_fwd] at hm
    rw [hge (v.bwd t) hbt]; exact v.fwd_bwd t
  · change v.fwd (w.fwd (v.bwd t)) < t
    have ha1 : a < v.bwd t := by have hm := v.bwd_strictMono h1; rwa [v.bwd_fwd] at hm
    have hr1 : v.bwd t < r := by have hm := v.bwd_strictMono h2; rwa [v.bwd_fwd] at hm
    have hstep : v.fwd (w.fwd (v.bwd t)) < v.fwd (v.bwd t) := v.strictMono (hlt (v.bwd t) ha1 hr1)
    rwa [v.fwd_bwd] at hstep

theorem theorem_conj_preserves_rightmostLe_id (v w : PosHomeo) :
    RightmostLe w PosHomeo.id → RightmostLe (PosHomeo.conj v w) PosHomeo.id := by
  intro hw
  rcases hw with heq | ⟨r, hlt⟩
  · left; intro t; change v.fwd (w.fwd (v.bwd t)) = t; rw [heq]; exact v.fwd_bwd t
  · exact Or.inr ⟨v.fwd r, theorem_conj_preserves_rightmostLt_id v w hlt⟩

theorem rightmostLe_dOp_id {w : PosHomeo} (hw : RightmostLe w PosHomeo.id) :
    RightmostLe (dOp w) PosHomeo.id :=
  theorem_conj_preserves_rightmostLe_id genX w hw

theorem rightmostLe_dOpIter_id (k : Nat) {w : PosHomeo} (hw : RightmostLe w PosHomeo.id) :
    RightmostLe (dOpIter k w) PosHomeo.id := by
  induction k with
  | zero => exact hw
  | succ _ ih => exact rightmostLe_dOp_id ih

theorem theorem_nb_bridge_upper_envelope_and_below_one (w : PosHomeo) :
    (nativeBetaBridge w).fwd PosRat.one < PosRat.one ∧
    PosRat.one < (nativeBetaBridge w).bwd PosRat.one ∧
    (∀ t : PosRat, PosRat.two ≤ t → (nativeBetaBridge w).fwd t ≤ (betaFreeBridge w).fwd t) := by
  have h1 : (nativeBetaBridge w).fwd PosRat.one < PosRat.one := by
    unfold nativeBetaBridge
    by_cases hw : w.fwd PosRat.one ≤ PosRat.one
    · rw [if_pos hw]
      change w.fwd (genX.fwd PosRat.one) < PosRat.one
      rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
      exact PosRat.lt_of_lt_of_le (w.strictMono PosRat.halfOne_lt_one) hw
    · rw [if_neg hw]
      change genX.fwd ((liftHomeo w).fwd PosRat.one) < PosRat.one
      rw [liftHomeo_eval_le_one w (PosRat.le_refl _),
          genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
      exact PosRat.halfOne_lt_one
  have h1b : PosRat.one < (nativeBetaBridge w).bwd PosRat.one := by
    have hm := (nativeBetaBridge w).bwd_strictMono h1
    rwa [(nativeBetaBridge w).bwd_fwd] at hm
  refine ⟨h1, h1b, fun t ht => ?_⟩
  unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change w.fwd (genX.fwd t) ≤ genX.fwd ((liftHomeo w).fwd t)
    have h1t : PosRat.one < t := PosRat.lt_of_lt_of_le PosRat.one_lt_two ht
    rw [genX_eval_ge_two ht, liftHomeo_eval_gt_one w h1t]
    let y := w.fwd (PosRat.subOne t)
    by_cases hy : PosRat.one ≤ y
    · rw [genX_eval_addNat_one hy]; exact PosRat.le_refl y
    · have hy1 : y < PosRat.one := PosRat.lt_iff_not_le.mpr hy
      have h1y2 : PosRat.addNat 1 y ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hy1)
      rw [genX_eval_le_two h1y2, ← PosRat.double_le_double, PosRat.double_half]
      change PosRat.double y ≤ PosRat.addNat 1 y
      refine Quotient.inductionOn y (fun a hy1 => ?_) hy1
      change decide (1 * a.den ≤ a.num * 1) = false at hy1
      rw [decide_eq_false_iff_not] at hy1
      change decide ((2 * a.num) * a.den ≤ (1 * a.den + a.num) * a.den) = true
      rw [decide_eq_true_iff]
      exact Nat.mul_le_mul_right a.den (by omega)
  · rw [if_neg hw]; exact PosRat.le_refl _

/-- Canonical nested `NB` bridge-loop operator `x_0 · nativeBetaBridge(B⁻¹) · B`. -/
def nbBridgeLoop (B : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (nativeBetaBridge B.inv)) B

/-- Canonical twisted `NB` bridge-loop operator `x_0 · nativeBetaBridge(u · B⁻¹) · B`. -/
def nbBridgeTwist (u B : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (nativeBetaBridge (PosHomeo.comp u B.inv))) B

/-- Canonical shifted `NB` bridge operator `x_0 · [x_0^m · u] · X_0^{m+1}`. -/
def nbShiftBridge (m : Nat) (u : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo (PosHomeo.comp (iterateHomeo genx m) u))) (iterateHomeo genX (m + 1))

/-- **NEW SPRINT 60D**: Double-nested multi-`beta` `NB` bridge operator
    `x_0 · nativeBetaBridge(B2⁻¹ · u · B1⁻¹) · B1 · B2`. -/
def nbDoubleBridge (u B1 B2 : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (PosHomeo.comp genx
    (nativeBetaBridge (PosHomeo.comp (PosHomeo.comp B2.inv u) B1.inv))) B1) B2

/-- **NEW SPRINT 60D**: `COMM`-conjugated twisted `NB` bridge operator `conj v (nbBridgeTwist u B)`. -/
def nbCommConjBridge (v u B : PosHomeo) : PosHomeo :=
  PosHomeo.conj v (nbBridgeTwist u B)

/-- **NEW SPRINT 60D**: `(k+1)`-fold recursively nested `NB` bridge operator. -/
def nbIterBridge : Nat → PosHomeo → PosHomeo → PosHomeo
  | 0, u, B => nbBridgeTwist u B
  | k + 1, u, B => nbBridgeTwist (nbIterBridge k u B) B

theorem theorem_nbBridgeLoop_universal_rightmostLt_id (B : PosHomeo) (hB1 : B.fwd PosRat.one < PosRat.one) :
    FixesGeOne (nbBridgeLoop B) ∧
    (∀ t : PosRat, PosRat.mid (B.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbBridgeLoop B).fwd t = PosRat.subOne (PosRat.double t)) ∧
    RightmostLt (nbBridgeLoop B) PosHomeo.id PosRat.one := by
  have hBi1 : PosRat.one < B.bwd PosRat.one := by
    have hm := B.bwd_strictMono hB1; rwa [B.bwd_fwd] at hm
  have hnot_le : ¬ (B.inv.fwd PosRat.one ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hBi1
  have hbr : nativeBetaBridge B.inv = betaFreeBridge B.inv := by
    unfold nativeBetaBridge; rw [if_neg hnot_le]
  have hfix : FixesGeOne (nbBridgeLoop B) := by
    intro t ht
    unfold nbBridgeLoop; rw [hbr]
    change B.fwd (genX.fwd ((liftHomeo B.inv).fwd (genx.fwd t))) = t
    rw [genx_eval_ge_one ht, liftHomeo_eval_addNat_one]
    have hge1 : PosRat.one ≤ B.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hBi1 (B.bwd_mono ht))
    change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd t))) = t
    rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  have hgerm : ∀ t : PosRat, PosRat.mid (B.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbBridgeLoop B).fwd t = PosRat.subOne (PosRat.double t) := by
    intro t htlo hthi
    unfold nbBridgeLoop; rw [hbr]
    change B.fwd (genX.fwd ((liftHomeo B.inv).fwd (genx.fwd t))) = PosRat.subOne (PosRat.double t)
    have hhalf : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) htlo
    have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
    rw [genx_eval_le_one (PosRat.le_of_lt hthi), liftHomeo_eval_gt_one B.inv h1dt]
    have hgtB1 : B.fwd PosRat.one < PosRat.subOne (PosRat.double t) :=
      PosRat.lt_subOne_double_of_mid_one_lt htlo
    have hge1 : PosRat.one ≤ B.bwd (PosRat.subOne (PosRat.double t)) := by
      have hm := B.bwd_strictMono hgtB1; rw [B.bwd_fwd] at hm; exact PosRat.le_of_lt hm
    change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd (PosRat.subOne (PosRat.double t))))) = _
    rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  refine ⟨hfix, hgerm, hfix, PosRat.mid (B.fwd PosRat.one) PosRat.one, (PosRat.lt_mid hB1).2, fun t h1 h2 => ?_⟩
  rw [hgerm t h1 h2]
  exact PosRat.subOne_double_lt_self (PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) h1) h2

theorem theorem_nbBridgeTwist_preserves_rightmostLe_id (u B : PosHomeo)
    (hB1 : B.fwd PosRat.one < PosRat.one) (huFix : FixesGeOne u) (huRm : RightmostLe u PosHomeo.id) :
    FixesGeOne (nbBridgeTwist u B) ∧ RightmostLt (nbBridgeTwist u B) PosHomeo.id PosRat.one := by
  have hBi1 : PosRat.one < B.bwd PosRat.one := by
    have hm := B.bwd_strictMono hB1; rwa [B.bwd_fwd] at hm
  have hu1 : u.fwd PosRat.one = PosRat.one := huFix PosRat.one (PosRat.le_refl _)
  have hnot_le : ¬ ((PosHomeo.comp u B.inv).fwd PosRat.one ≤ PosRat.one) := by
    change ¬ (B.bwd (u.fwd PosRat.one) ≤ PosRat.one)
    rw [hu1]; exact PosRat.lt_iff_not_le.mp hBi1
  have hbr : nativeBetaBridge (PosHomeo.comp u B.inv) = betaFreeBridge (PosHomeo.comp u B.inv) := by
    unfold nativeBetaBridge; rw [if_neg hnot_le]
  have hfix : FixesGeOne (nbBridgeTwist u B) := by
    intro t ht
    unfold nbBridgeTwist; rw [hbr]
    change B.fwd (genX.fwd ((liftHomeo (PosHomeo.comp u B.inv)).fwd (genx.fwd t))) = t
    rw [genx_eval_ge_one ht, liftHomeo_eval_addNat_one]
    change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd (u.fwd t)))) = t
    rw [huFix t ht]
    have hge1 : PosRat.one ≤ B.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hBi1 (B.bwd_mono ht))
    rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  have hnear : ∃ a : PosRat, a < PosRat.one ∧ ∀ s : PosRat, a < s → s < PosRat.one → u.fwd s ≤ s := by
    rcases huRm with heq | ⟨r, hge, a, har, hlt⟩
    · exact ⟨PosRat.halfOne, PosRat.halfOne_lt_one, fun s _ _ => by rw [heq]; exact PosRat.le_refl _⟩
    · rcases PosRat.lt_trich r PosRat.one with hr1 | rfl | hr1
      · exact ⟨r, hr1, fun s hrs _ => by rw [hge s (PosRat.le_of_lt hrs)]; exact PosRat.le_refl _⟩
      · exact ⟨a, har, fun s h1 h2 => PosRat.le_of_lt (hlt s h1 h2)⟩
      · have hnot : False := by
          let lo := PosRat.max PosRat.one a
          have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨hr1, har⟩
          have hm := PosRat.lt_mid hlo
          have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hm.1) hm.2
          have h2 := huFix (PosRat.mid lo r) (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hm.1))
          rw [h2] at h1; exact PosRat.lt_irrefl _ h1
        exact False.elim hnot
  rcases hnear with ⟨au, hau1, hule⟩
  have huBi1 : u.bwd (B.fwd PosRat.one) < PosRat.one := by
    rw [← u.fwd_lt_iff, u.fwd_bwd, hu1]; exact hB1
  let c := PosRat.max (PosRat.mid au PosRat.one) (PosRat.mid (u.bwd (B.fwd PosRat.one)) PosRat.one)
  have hc1 : c < PosRat.one := PosRat.max_lt_iff.mpr ⟨(PosRat.lt_mid hau1).2, (PosRat.lt_mid huBi1).2⟩
  refine ⟨hfix, hfix, c, hc1, fun t hct ht1 => ?_⟩
  unfold nbBridgeTwist; rw [hbr]
  change B.fwd (genX.fwd ((liftHomeo (PosHomeo.comp u B.inv)).fwd (genx.fwd t))) < t
  have ht_au : PosRat.mid au PosRat.one < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hct
  have ht_b1 : PosRat.mid (u.bwd (B.fwd PosRat.one)) PosRat.one < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hct
  have hhalf : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) ht_au
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
  rw [genx_eval_le_one (PosRat.le_of_lt ht1), liftHomeo_eval_gt_one _ h1dt]
  let s := PosRat.subOne (PosRat.double t)
  have hs_lt_t : s < t := PosRat.subOne_double_lt_self hhalf ht1
  have hs_lt_1 : s < PosRat.one := PosRat.lt_trans hs_lt_t ht1
  have hs_gt_au : au < s := PosRat.lt_subOne_double_of_mid_one_lt ht_au
  have hs_gt_b1 : u.bwd (B.fwd PosRat.one) < s := PosRat.lt_subOne_double_of_mid_one_lt ht_b1
  have hu_gt_B1 : B.fwd PosRat.one < u.fwd s := by
    have hm := u.strictMono hs_gt_b1; rwa [u.fwd_bwd] at hm
  have hge1 : PosRat.one ≤ B.bwd (u.fwd s) := by
    have hm := B.bwd_strictMono hu_gt_B1; rw [B.bwd_fwd] at hm; exact PosRat.le_of_lt hm
  change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd (u.fwd s)))) < t
  rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  exact PosRat.lt_of_le_of_lt (hule s hs_gt_au hs_lt_1) hs_lt_t

/-- **SECTION 4 NEW HEADLINE 1 (`theorem_nbDoubleBridge_universal_rightmostLt_id`)**:
    UNIVERSAL DOUBLE-`beta` `NB` SCREENING LAW!
    For **EVERY** two sub-`1` bridges `B1(1) < 1`, `B2(1) < 1`, and **EVERY** `FixesGeOne u`
    (EVEN ARBITRARILY EXPANDING `u` SUCH AS `genKII`!!):
      1. `FixesGeOne (nbDoubleBridge u B1 B2)`;
      2. On `(mid (B2(1)) 1, 1)`, `B2⁻¹` lifts `s = 2t - 1` strictly above `1` where `u = id`,
         so `B1` and `B2` cancel IDENTICALLY to the universal contracting germ `t ↦ 2t - 1 < t`!
      3. Hence `RightmostLt (nbDoubleBridge u B1 B2) PosHomeo.id 1` UNCONDITIONALLY! -/
theorem theorem_nbDoubleBridge_universal_rightmostLt_id (u B1 B2 : PosHomeo)
    (hB1 : B1.fwd PosRat.one < PosRat.one) (hB2 : B2.fwd PosRat.one < PosRat.one)
    (huFix : FixesGeOne u) :
    FixesGeOne (nbDoubleBridge u B1 B2) ∧
    (∀ t : PosRat, PosRat.mid (B2.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbDoubleBridge u B1 B2).fwd t = PosRat.subOne (PosRat.double t)) ∧
    RightmostLt (nbDoubleBridge u B1 B2) PosHomeo.id PosRat.one := by
  have hB1i : PosRat.one < B1.bwd PosRat.one := by
    have hm := B1.bwd_strictMono hB1; rwa [B1.bwd_fwd] at hm
  have hB2i : PosRat.one < B2.bwd PosRat.one := by
    have hm := B2.bwd_strictMono hB2; rwa [B2.bwd_fwd] at hm
  let M := PosHomeo.comp (PosHomeo.comp B2.inv u) B1.inv
  have hM1 : PosRat.one < M.fwd PosRat.one := by
    change PosRat.one < B1.bwd (u.fwd (B2.bwd PosRat.one))
    rw [huFix (B2.bwd PosRat.one) (PosRat.le_of_lt hB2i)]
    exact PosRat.lt_trans hB1i (B1.bwd_strictMono hB2i)
  have hbr : nativeBetaBridge M = betaFreeBridge M := by
    unfold nativeBetaBridge; rw [if_neg (PosRat.lt_iff_not_le.mp hM1)]
  have hfix : FixesGeOne (nbDoubleBridge u B1 B2) := by
    intro t ht
    unfold nbDoubleBridge; change B2.fwd (B1.fwd ((nativeBetaBridge M).fwd (genx.fwd t))) = t
    rw [hbr, genx_eval_ge_one ht]
    change B2.fwd (B1.fwd (genX.fwd ((liftHomeo M).fwd (PosRat.addNat 1 t)))) = t
    rw [liftHomeo_eval_addNat_one]
    have hB2t : PosRat.one ≤ B2.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hB2i (B2.bwd_mono ht))
    have hMt : M.fwd t = B1.bwd (B2.bwd t) := by
      change B1.bwd (u.fwd (B2.bwd t)) = _; rw [huFix _ hB2t]
    have hMt1 : PosRat.one ≤ M.fwd t := by
      rw [hMt]; exact PosRat.le_of_lt (PosRat.lt_of_lt_of_le hB1i (B1.bwd_mono hB2t))
    rw [genX_eval_addNat_one hMt1, hMt, B1.fwd_bwd, B2.fwd_bwd]
  have hgerm : ∀ t : PosRat, PosRat.mid (B2.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbDoubleBridge u B1 B2).fwd t = PosRat.subOne (PosRat.double t) := by
    intro t htlo hthi
    unfold nbDoubleBridge; change B2.fwd (B1.fwd ((nativeBetaBridge M).fwd (genx.fwd t))) = _
    rw [hbr]
    have hhalf : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) htlo
    have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
    rw [genx_eval_le_one (PosRat.le_of_lt hthi)]
    change B2.fwd (B1.fwd (genX.fwd ((liftHomeo M).fwd (PosRat.double t)))) = _
    rw [liftHomeo_eval_gt_one M h1dt]
    let s := PosRat.subOne (PosRat.double t)
    have hs_gt : B2.fwd PosRat.one < s := PosRat.lt_subOne_double_of_mid_one_lt htlo
    have hB2s : PosRat.one < B2.bwd s := by
      have hm := B2.bwd_strictMono hs_gt; rwa [B2.bwd_fwd] at hm
    have hMs : M.fwd s = B1.bwd (B2.bwd s) := by
      change B1.bwd (u.fwd (B2.bwd s)) = _; rw [huFix _ (PosRat.le_of_lt hB2s)]
    have hMs1 : PosRat.one ≤ M.fwd s := by
      rw [hMs]; exact PosRat.le_of_lt (PosRat.lt_trans hB1i (B1.bwd_strictMono hB2s))
    rw [genX_eval_addNat_one hMs1, hMs, B1.fwd_bwd, B2.fwd_bwd]
  refine ⟨hfix, hgerm, hfix, PosRat.mid (B2.fwd PosRat.one) PosRat.one, (PosRat.lt_mid hB2).2, fun t h1 h2 => ?_⟩
  rw [hgerm t h1 h2]
  exact PosRat.subOne_double_lt_self (PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) h1) h2

/-- **SECTION 4 NEW HEADLINE 2 (`theorem_nbCommConjBridge_universal_H1`)**:
    UNIVERSAL `COMM`-CONJUGATION OF TWISTED `NB`-BRIDGES!
    For ANY `v` with `v(1) <= 1`, ANY `B(1) < 1`, and ANY `FixesGeOne u ∧ RightmostLe u id`:
      `FixesGeOne (nbCommConjBridge v u B) ∧ RightmostLt (nbCommConjBridge v u B) id (v.fwd 1)`! -/
theorem theorem_nbCommConjBridge_universal_H1 (v u B : PosHomeo)
    (hv1 : v.fwd PosRat.one ≤ PosRat.one) (hB1 : B.fwd PosRat.one < PosRat.one)
    (huFix : FixesGeOne u) (huRm : RightmostLe u PosHomeo.id) :
    FixesGeOne (nbCommConjBridge v u B) ∧
    RightmostLt (nbCommConjBridge v u B) PosHomeo.id (v.fwd PosRat.one) := by
  have htw := theorem_nbBridgeTwist_preserves_rightmostLe_id u B hB1 huFix huRm
  refine ⟨fun t ht => ?_, theorem_conj_preserves_rightmostLt_id v _ htw.2⟩
  change v.fwd ((nbBridgeTwist u B).fwd (v.bwd t)) = t
  have hbt : PosRat.one ≤ v.bwd t := by
    have hm := v.bwd_mono (PosRat.le_trans hv1 ht); rwa [v.bwd_fwd] at hm
  rw [htw.1 (v.bwd t) hbt, v.fwd_bwd]

/-- **SECTION 4 NEW HEADLINE 3 (`theorem_nbIterBridge_universal_H1`)**:
    UNIVERSAL `k`-FOLD ITERATED NESTED `NB`-BRIDGE CLOSURE! -/
theorem theorem_nbIterBridge_universal_H1 (k : Nat) (u B : PosHomeo)
    (hB1 : B.fwd PosRat.one < PosRat.one) (huFix : FixesGeOne u) (huRm : RightmostLe u PosHomeo.id) :
    FixesGeOne (nbIterBridge k u B) ∧ RightmostLt (nbIterBridge k u B) PosHomeo.id PosRat.one := by
  induction k with
  | zero => exact theorem_nbBridgeTwist_preserves_rightmostLe_id u B hB1 huFix huRm
  | succ m ih =>
    exact theorem_nbBridgeTwist_preserves_rightmostLe_id _ B hB1 ih.1 (Or.inr ⟨PosRat.one, ih.2⟩)

theorem theorem_nbShiftBridge_universal_rightmostLt_id (m : Nat) (hm : 1 ≤ m) (u : PosHomeo) (huFix : FixesGeOne u) :
    FixesGeOne (nbShiftBridge m u) ∧ RightmostLt (nbShiftBridge m u) PosHomeo.id PosRat.one := by
  have hXiter : ∀ (k : Nat) (r : PosRat), PosRat.one ≤ r →
      (iterateHomeo genX k).fwd (PosRat.addNat k r) = r := by
    intro k
    induction k with
    | zero => intro r _; rw [PosRat.addNat_zero]; rfl
    | succ n ih =>
      intro r hr
      change genX.fwd ((iterateHomeo genX n).fwd (PosRat.addNat (n + 1) r)) = r
      have hsplit : PosRat.addNat (n + 1) r = PosRat.addNat n (PosRat.addNat 1 r) := by
        rw [PosRat.addNat_add]
      rw [hsplit, ih (PosRat.addNat 1 r) (PosRat.le_of_lt (PosRat.one_lt_addNat_one r)), genX_eval_addNat_one hr]
  have hfix : FixesGeOne (nbShiftBridge m u) := by
    intro t ht
    change (iterateHomeo genX (m + 1)).fwd ((liftHomeo (PosHomeo.comp (iterateHomeo genx m) u)).fwd (genx.fwd t)) = t
    rw [genx_eval_ge_one ht, liftHomeo_eval_addNat_one]
    change (iterateHomeo genX (m + 1)).fwd (PosRat.addNat 1 (u.fwd ((iterateHomeo genx m).fwd t))) = t
    have hx : (iterateHomeo genx m).fwd t = PosRat.addNat m t := by
      have h := iterateHomeo_genx_addNat m 0 ht; rwa [PosRat.addNat_zero, Nat.zero_add] at h
    rw [hx, huFix (PosRat.addNat m t) (PosRat.le_trans ht (PosRat.le_addNat m t)), PosRat.addNat_add]
    have hcomm : 1 + m = m + 1 := by omega
    rw [hcomm]
    exact hXiter (m + 1) t ht
  refine ⟨hfix, hfix, PosRat.threeQuarters, PosRat.threeQuarters_lt_one, fun t hqt ht1 => ?_⟩
  change (iterateHomeo genX (m + 1)).fwd ((liftHomeo (PosHomeo.comp (iterateHomeo genx m) u)).fwd (genx.fwd t)) < t
  have hhalf : PosRat.halfOne < t := PosRat.lt_trans PosRat.halfOne_lt_threeQuarters hqt
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
  rw [genx_eval_le_one (PosRat.le_of_lt ht1), liftHomeo_eval_gt_one _ h1dt]
  let s := PosRat.subOne (PosRat.double t)
  have hs_half : PosRat.halfOne < s := by
    have hmid : PosRat.mid PosRat.halfOne PosRat.one = PosRat.threeQuarters := by
      apply Quotient.sound; change (1 * 1 + 1 * 2) * 4 = 3 * (2 * (2 * 1)); decide
    rw [← hmid] at hqt
    exact PosRat.lt_subOne_double_of_mid_one_lt hqt
  have hs_lt_t : s < t := PosRat.subOne_double_lt_self hhalf ht1
  have hs_lt_1 : s < PosRat.one := PosRat.lt_trans hs_lt_t ht1
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hxm_split : ∀ (a : Nat) (x : PosRat),
      (iterateHomeo genx (a + 1)).fwd x = (iterateHomeo genx a).fwd (genx.fwd x) := by
    intro a; induction a with
    | zero => intro _; rfl
    | succ k ih => intro x; change genx.fwd ((iterateHomeo genx (k + 1)).fwd x) = genx.fwd ((iterateHomeo genx k).fwd (genx.fwd x)); rw [ih]
  have hxs : genx.fwd s = PosRat.double s := genx_eval_le_one (PosRat.le_of_lt hs_lt_1)
  have hds_gt1 : PosRat.one < PosRat.double s := PosRat.one_lt_double_of_halfOne_lt hs_half
  have hxms : (iterateHomeo genx (r + 1)).fwd s = PosRat.addNat r (PosRat.double s) := by
    rw [hxm_split, hxs]
    have h := iterateHomeo_genx_addNat r 0 (PosRat.le_of_lt hds_gt1)
    rwa [PosRat.addNat_zero, Nat.zero_add] at h
  change (iterateHomeo genX (r + 1 + 1)).fwd (PosRat.addNat 1 (u.fwd ((iterateHomeo genx (r + 1)).fwd s))) < t
  rw [hxms, huFix _ (PosRat.le_trans (PosRat.le_of_lt hds_gt1) (PosRat.le_addNat r _)), PosRat.addNat_add]
  have h1r : 1 + r = r + 1 := by omega
  rw [h1r]
  change genX.fwd ((iterateHomeo genX (r + 1)).fwd (PosRat.addNat (r + 1) (PosRat.double s))) < t
  rw [hXiter (r + 1) (PosRat.double s) (PosRat.le_of_lt hds_gt1)]
  have hds_le2 : PosRat.double s ≤ PosRat.two := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt hs_lt_1)
  rw [genX_eval_le_two hds_le2, PosRat.half_double]
  exact hs_lt_t

theorem theorem_nbDiscardLow_vs_bfDiscard_asymmetry :
    (∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id →
      (∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t) ∧
      RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id) ∧
    (∀ t : PosRat, (PosHomeo.comp (iterateHomeo genx 2) (betaFreeBridge genX)).fwd t = genKII.fwd t) ∧
    RightmostLt PosHomeo.id genKII PosRat.one ∧
    ¬ RightmostLe genKII PosHomeo.id := by
  have hnb : ∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id →
      (∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t) ∧
      RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id := by
    intro w hw1 hrm
    have heq : ∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t := by
      intro t; unfold nativeBetaBridge; rw [if_pos hw1]
      change w.fwd (genX.fwd (genx.fwd t)) = w.fwd t; rw [genX_genx]
    refine ⟨heq, ?_⟩
    rcases hrm with hid | ⟨r, hge, a, har, hlt⟩
    · left; intro t; rw [heq, hid]
    · right; refine ⟨r, fun t ht => by rw [heq]; exact hge t ht, a, har, fun t h1 h2 => by rw [heq]; exact hlt t h1 h2⟩
  have hkii_fix : FixesGeOne genKII := by
    intro t ht
    change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = t
    rw [genx_eval_ge_one ht, genx_eval_ge_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)),
        liftHomeo_eval_addNat_one, genX_eval_addNat_one ht, genX_eval_addNat_one ht]
  have hkii_gt : RightmostLt PosHomeo.id genKII PosRat.one := by
    refine ⟨fun t ht => (hkii_fix t ht).symm, PosRat.halfOne, PosRat.halfOne_lt_one, fun t hht ht1 => ?_⟩
    change t < genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t)))
    have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hht
    have hdt2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt ht1)
    rw [genx_eval_le_one (PosRat.le_of_lt ht1), genx_eval_ge_one (PosRat.le_of_lt h1dt),
        liftHomeo_eval_addNat_one, genX_eval_le_two hdt2, PosRat.half_double]
    have h1t2 : PosRat.addNat 1 t ≤ PosRat.two := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt ht1)
    rw [genX_eval_le_two h1t2, ← PosRat.double_lt_double, PosRat.double_half]
    refine Quotient.inductionOn t (fun a ht1 => ?_) ht1
    change decide (1 * a.den ≤ a.num * 1) = false at ht1
    rw [decide_eq_false_iff_not] at ht1
    change decide ((1 * a.den + a.num) * a.den ≤ (2 * a.num) * a.den) = false
    rw [decide_eq_false_iff_not]; intro hle
    have := Nat.le_of_mul_le_mul_right hle a.hden; omega
  exact ⟨hnb, fun _ => rfl, hkii_gt, not_rightmostLe_of_rightmostLt_rev hkii_gt⟩

theorem genFc_fixesGeOne : FixesGeOne genFc := by
  intro t ht
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) = t
  rw [genx_eval_ge_one ht, liftHomeo_eval_addNat_one, genx_eval_ge_one ht,
      genX_eval_addNat_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)), genX_eval_addNat_one ht]

theorem genFc_strictly_contracts_below_one {t : PosRat} (ht : t < PosRat.one) : genFc.fwd t < t := by
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) < t
  rw [genx_eval_le_one (PosRat.le_of_lt ht)]
  by_cases hd : PosRat.double t ≤ PosRat.one
  · rw [liftHomeo_eval_le_one _ hd]
    have hd2 : PosRat.double t ≤ PosRat.two := PosRat.le_trans hd (PosRat.le_of_lt PosRat.one_lt_two)
    rw [genX_eval_le_two hd2, PosRat.half_double,
        genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt ht) (PosRat.le_of_lt PosRat.one_lt_two))]
    refine Quotient.inductionOn t fun a => ?_
    change decide (a.num * (2 * a.den) ≤ a.num * a.den) = false
    rw [decide_eq_false_iff_not, Nat.mul_left_comm a.num 2 a.den]
    have := Nat.mul_pos a.hnum a.hden; omega
  · have h1dt : PosRat.one < PosRat.double t := PosRat.lt_iff_not_le.mpr hd
    rw [liftHomeo_eval_gt_one _ h1dt]
    let s := PosRat.subOne (PosRat.double t)
    have hhalf : PosRat.halfOne < t := by
      rw [← PosRat.double_lt_double, PosRat.double_halfOne]; exact h1dt
    have hs_lt_t : s < t := PosRat.subOne_double_lt_self hhalf ht
    have hs_le_1 : s ≤ PosRat.one := PosRat.le_of_lt (PosRat.lt_trans hs_lt_t ht)
    rw [genx_eval_le_one hs_le_1]
    by_cases hds1 : PosRat.one ≤ PosRat.double s
    · rw [genX_eval_addNat_one hds1, genX_eval_le_two (PosRat.double_le_two_iff.mpr hs_le_1), PosRat.half_double]
      exact hs_lt_t
    · have hds_lt1 : PosRat.double s < PosRat.one := PosRat.lt_iff_not_le.mpr hds1
      have h1ds_le2 : PosRat.addNat 1 (PosRat.double s) ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hds_lt1)
      rw [genX_eval_le_two h1ds_le2]
      have hhalf_le1 : PosRat.half (PosRat.addNat 1 (PosRat.double s)) ≤ PosRat.one :=
        PosRat.half_le_one_iff.mpr h1ds_le2
      rw [genX_eval_le_two (PosRat.le_trans hhalf_le1 (PosRat.le_of_lt PosRat.one_lt_two))]
      exact PosRat.lt_of_le_of_lt (PosRat.half_le_half.mpr hhalf_le1) (by rw [PosRat.half_one]; exact hhalf)

theorem dOp_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) : FixesGeOne (dOp w) := by
  intro t ht; change genX.fwd (w.fwd (genx.fwd t)) = t
  rw [hw (genx.fwd t) (PosRat.le_trans ht (genx_ge_id t)), genX_genx]

theorem dOp_fixesGeHalf {w : PosHomeo} (hw : FixesGeOne w) : FixesGeHalf (dOp w) := by
  intro t ht; change genX.fwd (w.fwd (genx.fwd t)) = t
  have h1 : PosRat.one ≤ genx.fwd t := by
    by_cases ht1 : t ≤ PosRat.one
    · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
    · exact PosRat.le_trans (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr ht1)) (genx_ge_id t)
  rw [hw (genx.fwd t) h1, genX_genx]

theorem dOpIter_fixesGeOne (k : Nat) {w : PosHomeo} (hw : FixesGeOne w) : FixesGeOne (dOpIter k w) := by
  induction k with | zero => exact hw | succ _ ih => exact dOp_fixesGeOne ih

theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := fun t ht => by change v.fwd (u.fwd t) = t; rw [hu t ht, hv t ht]

theorem iterateHomeo_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) (k : Nat) :
    FixesGeOne (iterateHomeo w k) := by
  induction k with | zero => intro _ _; rfl | succ _ ih => exact comp_fixesGeOne ih hw

theorem pr6UWire_fixesGeHalf_and_rightmostLt_id {dF : PosHomeo} (hdF : FixesGeHalf dF) :
    FixesGeOne (pr6UWire dF) ∧ RightmostLt (pr6UWire dF) PosHomeo.id PosRat.halfOne := by
  have hdFb : ∀ t : PosRat, PosRat.halfOne ≤ t → dF.bwd t = t := by
    intro t ht; have h := congrArg dF.bwd (hdF t ht); rw [dF.bwd_fwd] at h; exact h.symm
  have hfixHalf : FixesGeHalf (pr6UWire dF) := by
    intro t ht
    change genX.fwd (genX.fwd (genX.fwd ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd (dF.bwd t)))))) = t
    rw [hdFb t ht]
    by_cases ht1 : t ≤ PosRat.one
    · rw [genx_eval_le_one ht1]
      have h1dt : PosRat.one ≤ PosRat.double t := by rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
      rw [genx_eval_ge_one h1dt, liftHomeo_eval_addNat_one]
      change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (PosRat.double t)))))))) = t
      rw [genX_eval_le_two (PosRat.double_le_two_iff.mpr ht1), PosRat.half_double, hdF t ht,
          genx_eval_le_one ht1, genx_eval_ge_one h1dt,
          genX_eval_addNat_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one _)),
          genX_eval_addNat_one h1dt, genX_eval_le_two (PosRat.double_le_two_iff.mpr ht1), PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht1
      rw [genx_eval_ge_one (PosRat.le_of_lt h1t), genx_eval_ge_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)),
          liftHomeo_eval_addNat_one]
      change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (PosRat.addNat 1 t)))))))) = t
      rw [genX_eval_addNat_one (PosRat.le_of_lt h1t), hdF t ht,
          genx_eval_ge_one (PosRat.le_of_lt h1t), genx_eval_ge_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)),
          genX_eval_addNat_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one _)),
          genX_eval_addNat_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)),
          genX_eval_addNat_one (PosRat.le_of_lt h1t)]
  refine ⟨fun t ht => hfixHalf t (PosRat.le_trans PosRat.halfOne_le_one ht), hfixHalf,
          PosRat.quarter, PosRat.quarter_lt_halfOne, fun t hqt hth => ?_⟩
  change genX.fwd (genX.fwd (genX.fwd ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
           (genx.fwd (genx.fwd (dF.bwd t)))))) < t
  have hdFb_lt : dF.bwd t < PosRat.halfOne := by
    have hm := dF.bwd_strictMono hth; rwa [hdFb PosRat.halfOne (PosRat.le_refl _)] at hm
  have hle1 : dF.bwd t ≤ PosRat.one := PosRat.le_trans (PosRat.le_of_lt hdFb_lt) PosRat.halfOne_le_one
  rw [genx_eval_le_one hle1]
  have hd_le1 : PosRat.double (dF.bwd t) ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr (PosRat.le_of_lt hdFb_lt)
  rw [genx_eval_le_one hd_le1]
  by_cases hdd1 : PosRat.double (PosRat.double (dF.bwd t)) ≤ PosRat.one
  · rw [liftHomeo_eval_le_one _ hdd1]
    have hdd2 : PosRat.double (PosRat.double (dF.bwd t)) ≤ PosRat.two :=
      PosRat.le_trans hdd1 (PosRat.le_of_lt PosRat.one_lt_two)
    rw [genX_eval_le_two hdd2, PosRat.half_double,
        genX_eval_le_two (PosRat.le_trans hd_le1 (PosRat.le_of_lt PosRat.one_lt_two)), PosRat.half_double,
        genX_eval_le_two (PosRat.le_trans hle1 (PosRat.le_of_lt PosRat.one_lt_two))]
    exact PosRat.lt_of_le_of_lt (PosRat.half_le_half.mpr (PosRat.le_of_lt hdFb_lt)) (by rw [PosRat.half_halfOne]; exact hqt)
  · have h1dd : PosRat.one < PosRat.double (PosRat.double (dF.bwd t)) := PosRat.lt_iff_not_le.mpr hdd1
    have hdd2 : PosRat.double (PosRat.double (dF.bwd t)) ≤ PosRat.two := PosRat.double_le_two_iff.mpr hd_le1
    rw [liftHomeo_eval_gt_one _ h1dd]
    let s := PosRat.subOne (PosRat.double (PosRat.double (dF.bwd t)))
    have hs_lt_1 : s < PosRat.one := by
      rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1dd, PosRat.addNat_one_one]
      have hlt2 : PosRat.double (PosRat.double (dF.bwd t)) < PosRat.two := by
        rw [← PosRat.double_one, PosRat.double_lt_double, ← PosRat.double_halfOne, PosRat.double_lt_double]
        exact hdFb_lt
      exact hlt2
    have hXs : genX.fwd s = PosRat.half s := genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt hs_lt_1) (PosRat.le_of_lt PosRat.one_lt_two))
    have hXs_lt_half : PosRat.half s < PosRat.halfOne := by
      rw [← PosRat.half_one]; exact PosRat.half_lt_half.mpr hs_lt_1
    have hds_lt_half : dF.fwd (PosRat.half s) < PosRat.halfOne := by
      have hm := dF.strictMono hXs_lt_half; rwa [hdF PosRat.halfOne (PosRat.le_refl _)] at hm
    have hds_le1 : dF.fwd (PosRat.half s) ≤ PosRat.one := PosRat.le_trans (PosRat.le_of_lt hds_lt_half) PosRat.halfOne_le_one
    have h2ds_lt1 : PosRat.double (dF.fwd (PosRat.half s)) < PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hds_lt_half
    change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd s))))))) < t
    rw [hXs, genx_eval_le_one hds_le1, genx_eval_le_one (PosRat.le_of_lt h2ds_lt1)]
    let w0 := PosRat.double (PosRat.double (dF.fwd (PosRat.half s)))
    have hw0_lt2 : w0 < PosRat.two := by
      rw [← PosRat.double_one]; exact PosRat.double_lt_double.mpr h2ds_lt1
    by_cases hw0_1 : PosRat.one ≤ w0
    · rw [genX_eval_addNat_one hw0_1, genX_eval_le_two (PosRat.le_of_lt hw0_lt2), PosRat.half_double,
          genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt h2ds_lt1) (PosRat.le_of_lt PosRat.one_lt_two)), PosRat.half_double]
      have hhalf_lt : PosRat.half s < dF.bwd t := by
        rw [← PosRat.double_lt_double, PosRat.double_half]
        exact PosRat.subOne_double_lt_self
          (PosRat.double_lt_double.mp (by rw [PosRat.double_halfOne]; exact h1dd))
          (by rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hdFb_lt)
      have hm := dF.strictMono hhalf_lt; rwa [dF.fwd_bwd] at hm
    · have hw0_lt1 : w0 < PosRat.one := PosRat.lt_iff_not_le.mpr hw0_1
      have h1w_le2 : PosRat.addNat 1 w0 ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hw0_lt1)
      rw [genX_eval_le_two h1w_le2]
      have hhw_le1 : PosRat.half (PosRat.addNat 1 w0) ≤ PosRat.one := PosRat.half_le_one_iff.mpr h1w_le2
      rw [genX_eval_le_two (PosRat.le_trans hhw_le1 (PosRat.le_of_lt PosRat.one_lt_two))]
      have hhhw_le_half : PosRat.half (PosRat.half (PosRat.addNat 1 w0)) ≤ PosRat.halfOne := by
        rw [← PosRat.half_one]; exact PosRat.half_le_half.mpr hhw_le1
      rw [genX_eval_le_two (PosRat.le_trans hhhw_le_half (PosRat.le_trans PosRat.halfOne_le_one (PosRat.le_of_lt PosRat.one_lt_two)))]
      exact PosRat.lt_of_le_of_lt (PosRat.half_le_half.mpr hhhw_le_half) (by rw [PosRat.half_halfOne]; exact hqt)

structure SubOneHomeo where
  h : PosHomeo
  h_one_le : h.fwd PosRat.one ≤ PosRat.one

structure StrictSubOneHomeo where
  h : PosHomeo
  h_one_lt : h.fwd PosRat.one < PosRat.one

structure FixesGeOneHomeo where
  h : PosHomeo
  h_fix : FixesGeOne h

/-- **SPRINT 60D 20-CONSTRUCTOR EXTENDED OPERATIONAL ALGEBRA `SingleLamOpBridgeExpr60D`**:
    Extends Sprint 59D's 17-constructor `SingleLamNBBridgeExpr` with THREE new multi-`beta` &
    `COMM`-conjugated bridge constructors (`.nbDoubleBridge`, `.nbCommConjBridge`, `.nbIterBridge`). -/
inductive SingleLamOpBridgeExpr60D : Type
  | id               : SingleLamOpBridgeExpr60D
  | fc               : SingleLamOpBridgeExpr60D
  | expLam           : SingleLamOpBridgeExpr60D
  | liftD            : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | compC            : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | inlineComp       : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | pr6U             : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | gMiniU           : Nat → SingleLamOpBridgeExpr60D
  | iterC            : Nat → SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | kRet             : Nat → SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | hop              : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | commConj         : SubOneHomeo → SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | dupSelf          : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | nbBridgeLoop     : StrictSubOneHomeo → SingleLamOpBridgeExpr60D
  | nbBridgeTwist    : SingleLamOpBridgeExpr60D → StrictSubOneHomeo → SingleLamOpBridgeExpr60D
  | nbShiftBridge    : Nat → FixesGeOneHomeo → SingleLamOpBridgeExpr60D
  | nbDiscardLow     : SingleLamOpBridgeExpr60D → SingleLamOpBridgeExpr60D
  | nbDoubleBridge   : FixesGeOneHomeo → StrictSubOneHomeo → StrictSubOneHomeo → SingleLamOpBridgeExpr60D
  | nbCommConjBridge : SubOneHomeo → SingleLamOpBridgeExpr60D → StrictSubOneHomeo → SingleLamOpBridgeExpr60D
  | nbIterBridge     : Nat → SingleLamOpBridgeExpr60D → StrictSubOneHomeo → SingleLamOpBridgeExpr60D

def SingleLamOpBridgeExpr60D.eval60D : SingleLamOpBridgeExpr60D → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => PosHomeo.id
  | .liftD e => dOp e.eval60D
  | .compC a b => PosHomeo.comp (dOp a.eval60D) (dOp b.eval60D)
  | .inlineComp a b => PosHomeo.comp a.eval60D b.eval60D
  | .pr6U e => pr6UWire (dOp e.eval60D)
  | .gMiniU k => pr6UWire (dOp (iterateHomeo genFc (k + 1)))
  | .iterC n e => iterateHomeo (dOp e.eval60D) (n + 1)
  | .kRet k e => dOpIter (k + 2) e.eval60D
  | .hop e => dOp e.eval60D
  | .commConj v e => PosHomeo.conj v.h e.eval60D
  | .dupSelf e => PosHomeo.comp e.eval60D e.eval60D
  | .nbBridgeLoop B => S8S10.FanIntervalDisjointAndH1Operational60D.nbBridgeLoop B.h
  | .nbBridgeTwist u B => S8S10.FanIntervalDisjointAndH1Operational60D.nbBridgeTwist u.eval60D B.h
  | .nbShiftBridge m u => S8S10.FanIntervalDisjointAndH1Operational60D.nbShiftBridge (m + 1) u.h
  | .nbDiscardLow e => PosHomeo.comp genx (nativeBetaBridge e.eval60D)
  | .nbDoubleBridge u B1 B2 => S8S10.FanIntervalDisjointAndH1Operational60D.nbDoubleBridge u.h B1.h B2.h
  | .nbCommConjBridge v u B => S8S10.FanIntervalDisjointAndH1Operational60D.nbCommConjBridge v.h u.eval60D B.h
  | .nbIterBridge k u B => S8S10.FanIntervalDisjointAndH1Operational60D.nbIterBridge k u.eval60D B.h

/-- **SECTION 4 HEADLINE 4 (`theorem_singleLamOpBridge60D_universal_H1`)**:
    UNIVERSAL SURVIVING `(H1)` INVARIANT ON ALL 20 CONSTRUCTORS OF `SingleLamOpBridgeExpr60D`! -/
theorem theorem_singleLamOpBridge60D_universal_H1 (e : SingleLamOpBridgeExpr60D) :
    FixesGeOne e.eval60D ∧
    RightmostLe e.eval60D PosHomeo.id ∧
    ¬ (∀ t : PosRat, e.eval60D.fwd t = genKII.fwd t) := by
  have hconjFix : ∀ (v : SubOneHomeo) (w : PosHomeo), FixesGeOne w → FixesGeOne (PosHomeo.conj v.h w) := by
    intro v w hw t ht
    change v.h.fwd (w.fwd (v.h.bwd t)) = t
    have hbt : PosRat.one ≤ v.h.bwd t := by
      have hm := v.h.bwd_mono (PosRat.le_trans v.h_one_le ht); rwa [v.h.bwd_fwd] at hm
    rw [hw (v.h.bwd t) hbt, v.h.fwd_bwd]
  have hmain : ∀ x : SingleLamOpBridgeExpr60D, FixesGeOne x.eval60D ∧ RightmostLe x.eval60D PosHomeo.id := by
    intro x
    induction x with
    | id => exact ⟨fun _ _ => rfl, Or.inl (fun _ => rfl)⟩
    | fc =>
      exact ⟨genFc_fixesGeOne, Or.inr ⟨PosRat.one, genFc_fixesGeOne, PosRat.halfOne, PosRat.halfOne_lt_one,
             fun _ _ ht1 => genFc_strictly_contracts_below_one ht1⟩⟩
    | expLam => exact ⟨fun _ _ => rfl, Or.inl (fun _ => rfl)⟩
    | liftD a ih => exact ⟨dOp_fixesGeOne ih.1, rightmostLe_dOp_id ih.2⟩
    | compC a b iha ihb =>
      exact ⟨comp_fixesGeOne (dOp_fixesGeOne iha.1) (dOp_fixesGeOne ihb.1),
             rightmostLe_comp_id (rightmostLe_dOp_id iha.2) (rightmostLe_dOp_id ihb.2)⟩
    | inlineComp a b iha ihb => exact ⟨comp_fixesGeOne iha.1 ihb.1, rightmostLe_comp_id iha.2 ihb.2⟩
    | pr6U a iha =>
      have h := pr6UWire_fixesGeHalf_and_rightmostLt_id (dOp_fixesGeHalf iha.1)
      exact ⟨h.1, Or.inr ⟨PosRat.halfOne, h.2⟩⟩
    | gMiniU k =>
      have h := pr6UWire_fixesGeHalf_and_rightmostLt_id
        (dOp_fixesGeHalf (iterateHomeo_fixesGeOne genFc_fixesGeOne (k + 1)))
      exact ⟨h.1, Or.inr ⟨PosRat.halfOne, h.2⟩⟩
    | iterC n a ih =>
      have hf := dOp_fixesGeOne ih.1
      have hr := rightmostLe_dOp_id ih.2
      refine ⟨iterateHomeo_fixesGeOne hf (n + 1), ?_⟩
      induction n with
      | zero => exact hr
      | succ _ ihm => exact rightmostLe_comp_id ihm hr
    | kRet k a ih => exact ⟨dOpIter_fixesGeOne (k + 2) ih.1, rightmostLe_dOpIter_id (k + 2) ih.2⟩
    | hop a ih => exact ⟨dOp_fixesGeOne ih.1, rightmostLe_dOp_id ih.2⟩
    | commConj v a ih => exact ⟨hconjFix v _ ih.1, theorem_conj_preserves_rightmostLe_id v.h _ ih.2⟩
    | dupSelf a ih => exact ⟨comp_fixesGeOne ih.1 ih.1, rightmostLe_comp_id ih.2 ih.2⟩
    | nbBridgeLoop B =>
      have h := theorem_nbBridgeLoop_universal_rightmostLt_id B.h B.h_one_lt
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2.2⟩⟩
    | nbBridgeTwist u B ihu =>
      have h := theorem_nbBridgeTwist_preserves_rightmostLe_id u.eval60D B.h B.h_one_lt ihu.1 ihu.2
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2⟩⟩
    | nbShiftBridge m u =>
      have h := theorem_nbShiftBridge_universal_rightmostLt_id (m + 1) (by omega) u.h u.h_fix
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2⟩⟩
    | nbDiscardLow a ih =>
      have ha1 : a.eval60D.fwd PosRat.one ≤ PosRat.one := by
        rw [ih.1 PosRat.one (PosRat.le_refl _)]; exact PosRat.le_refl _
      have hd := theorem_nbDiscardLow_vs_bfDiscard_asymmetry.1 a.eval60D ha1 ih.2
      exact ⟨fun t ht => by change (PosHomeo.comp genx (nativeBetaBridge a.eval60D)).fwd t = t; rw [hd.1 t]; exact ih.1 t ht, hd.2⟩
    | nbDoubleBridge u B1 B2 =>
      have h := theorem_nbDoubleBridge_universal_rightmostLt_id u.h B1.h B2.h B1.h_one_lt B2.h_one_lt u.h_fix
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2.2⟩⟩
    | nbCommConjBridge v u B ihu =>
      have h := theorem_nbCommConjBridge_universal_H1 v.h u.eval60D B.h v.h_one_le B.h_one_lt ihu.1 ihu.2
      exact ⟨h.1, Or.inr ⟨v.h.fwd PosRat.one, h.2⟩⟩
    | nbIterBridge k u B ihu =>
      have h := theorem_nbIterBridge_universal_H1 k u.eval60D B.h B.h_one_lt ihu.1 ihu.2
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2⟩⟩
  have he := hmain e
  refine ⟨he.1, he.2, fun hEq => ?_⟩
  have hrev := theorem_nbDiscardLow_vs_bfDiscard_asymmetry.2.2.1
  have hrmK : RightmostLe genKII PosHomeo.id := by
    rcases he.2 with h1 | ⟨r, hge, a, har, hlt⟩
    · left; intro t; rw [← hEq t, h1 t]
    · right; refine ⟨r, fun t ht => by rw [← hEq t, hge t ht], a, har, fun t h1 h2 => by rw [← hEq t]; exact hlt t h1 h2⟩
  exact not_rightmostLe_of_rightmostLt_rev hrev hrmK


/-! ============================================================================
    SECTION 5: Direct Operational Bridge to `59B`/`60B` Interior Fixed-Germ Law
               (`(H1) + a_0(w) > 0  ==>  Interior SelfCapturingFixedGermPL`)
    ============================================================================ -/

/-- Constructive non-negative rational `num / den` (`0 < den`), ZERO `Classical.choice`. -/
structure Q0 where
  num  : Nat
  den  : Nat
  hden : 0 < den

def Q0.zero : Q0 := ⟨0, 1, by decide⟩
def Q0.one  : Q0 := ⟨1, 1, by decide⟩

def Q0.valEq (a b : Q0) : Prop := a.num * b.den = b.num * a.den
def Q0.le    (a b : Q0) : Prop := a.num * b.den ≤ b.num * a.den
def Q0.lt    (a b : Q0) : Prop := a.num * b.den < b.num * a.den

def Q0.leBool (a b : Q0) : Bool := decide (a.num * b.den ≤ b.num * a.den)

instance (a b : Q0) : Decidable (Q0.valEq a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q0) : Decidable (Q0.le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q0) : Decidable (Q0.lt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def Q0.add (a b : Q0) : Q0 :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def Q0.sub (a b : Q0) : Q0 :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def Q0.scalePow2 (a : Q0) : Int → Q0
  | Int.ofNat k   => ⟨a.num * 2 ^ k, a.den, a.hden⟩
  | Int.negSucc k => ⟨a.num, a.den * 2 ^ (k + 1), Nat.mul_pos a.hden (Nat.pow_pos (by decide))⟩

def Q0.iterFn (f : Q0 → Q0) : Nat → Q0 → Q0
  | 0, x => x
  | n + 1, x => f (Q0.iterFn f n x)

theorem Q0.valEq_refl (a : Q0) : Q0.valEq a a := rfl
theorem Q0.valEq_symm {a b : Q0} (h : Q0.valEq a b) : Q0.valEq b a := h.symm
theorem Q0.valEq_trans {a b c : Q0} (h1 : Q0.valEq a b) (h2 : Q0.valEq b c) : Q0.valEq a c := by
  unfold Q0.valEq at *
  have hm : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_right b.hden hm

theorem Q0.le_refl (a : Q0) : Q0.le a a := Nat.le_refl _
theorem Q0.le_of_valEq {a b : Q0} (h : Q0.valEq a b) : Q0.le a b := Nat.le_of_eq h
theorem Q0.le_of_lt {a b : Q0} (h : Q0.lt a b) : Q0.le a b := Nat.le_of_lt h
theorem Q0.lt_irrefl (a : Q0) : ¬ Q0.lt a a := Nat.lt_irrefl _

theorem Q0.le_trans {a b c : Q0} (h1 : Q0.le a b) (h2 : Q0.le b c) : Q0.le a c := by
  unfold Q0.le at *
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1
  rw [Nat.mul_right_comm c.num b.den a.den] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem Q0.lt_of_le_of_lt {a b c : Q0} (h1 : Q0.le a b) (h2 : Q0.lt b c) : Q0.lt a c := by
  unfold Q0.le Q0.lt at *
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have hm2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right h2 a.hden
  rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1
  rw [Nat.mul_right_comm c.num b.den a.den] at hm2
  exact nat_lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm1 hm2)

theorem Q0.lt_of_lt_of_le {a b c : Q0} (h1 : Q0.lt a b) (h2 : Q0.le b c) : Q0.lt a c := by
  unfold Q0.le Q0.lt at *
  have hm1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right h1 c.hden
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1
  rw [Nat.mul_right_comm c.num b.den a.den] at hm2
  exact nat_lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hm1 hm2)

theorem Q0.lt_trans {a b c : Q0} (h1 : Q0.lt a b) (h2 : Q0.lt b c) : Q0.lt a c :=
  Q0.lt_of_lt_of_le h1 (Q0.le_of_lt h2)

theorem Q0.lt_or_ge (a b : Q0) : Q0.lt a b ∨ Q0.le b a := Nat.lt_or_ge _ _

theorem Q0.zero_le (a : Q0) : Q0.le Q0.zero a := by unfold Q0.le Q0.zero; simp

theorem Q0.add_le_add {a b c d : Q0} (h1 : Q0.le a b) (h2 : Q0.le c d) :
    Q0.le (Q0.add a c) (Q0.add b d) := by
  unfold Q0.le Q0.add at *; dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  have hp1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    have hL : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hR : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR]; exact Nat.mul_le_mul_right _ h1
  have hp2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have hL : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hR : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR]; exact Nat.mul_le_mul_right _ h2
  exact Nat.add_le_add hp1 hp2

theorem Q0.add_lt_add_left {a b c : Q0} (h : Q0.lt a b) :
    Q0.lt (Q0.add a c) (Q0.add b c) := by
  unfold Q0.lt Q0.add at *; dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  have hp1 : a.num * c.den * (b.den * c.den) < b.num * c.den * (a.den * c.den) := by
    have hL : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hR : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR]; exact Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.hden c.hden)
  have hp2 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem Q0.sub_le_sub_right {a b c : Q0} (h : Q0.le a b) : Q0.le (Q0.sub a c) (Q0.sub b c) := by
  unfold Q0.le Q0.sub at *; dsimp only
  rw [Nat.sub_mul, Nat.sub_mul]
  have h1 : a.num * c.den * (b.den * c.den) ≤ b.num * c.den * (a.den * c.den) := by
    have hL : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := nat_mul_swap4 _ _ _ _
    have hR : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := nat_mul_swap4 _ _ _ _
    rw [hL, hR]; exact Nat.mul_le_mul_right _ h
  have h2 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := nat_mul_swap4 _ _ _ _
  omega

theorem Q0.add_sub_cancel_valEq {a b : Q0} (h : Q0.le b a) :
    Q0.valEq (Q0.add b (Q0.sub a b)) a := by
  unfold Q0.valEq Q0.add Q0.sub Q0.le at *; dsimp only
  have hmul : (b.num * (a.den * b.den) + (a.num * b.den - b.num * a.den) * b.den) * a.den
            = a.num * (b.den * (a.den * b.den)) := by
    have h1 : b.num * (a.den * b.den) = (b.num * a.den) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [h1, ← Nat.add_mul, Nat.add_sub_of_le h]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  exact hmul

theorem Q0.sub_self_valEq (a : Q0) : Q0.valEq (Q0.sub a a) Q0.zero := by
  unfold Q0.valEq Q0.sub Q0.zero; simp

theorem Q0.scalePow2_le_of_le {a b : Q0} (h : Q0.le a b) (s : Int) :
    Q0.le (Q0.scalePow2 a s) (Q0.scalePow2 b s) := by
  unfold Q0.le at *; cases s with
  | ofNat k =>
    dsimp only [Q0.scalePow2]
    rw [Nat.mul_right_comm a.num (2 ^ k) b.den, Nat.mul_right_comm b.num (2 ^ k) a.den]
    exact Nat.mul_le_mul_right (2 ^ k) h
  | negSucc k =>
    dsimp only [Q0.scalePow2]
    rw [← Nat.mul_assoc a.num b.den _, ← Nat.mul_assoc b.num a.den _]
    exact Nat.mul_le_mul_right (2 ^ (k + 1)) h

theorem Q0.scalePow2_ge_self_of_nonneg (a : Q0) (k : Nat) :
    Q0.le a (Q0.scalePow2 a (Int.ofNat k)) := by
  unfold Q0.le Q0.scalePow2; dsimp only
  have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
  rw [Nat.mul_right_comm]
  calc a.num * a.den = a.num * a.den * 1 := (Nat.mul_one _).symm
    _ ≤ a.num * a.den * 2 ^ k := Nat.mul_le_mul_left _ h1

theorem Q0.scalePow2_le_self_of_neg (a : Q0) (k : Nat) :
    Q0.le (Q0.scalePow2 a (Int.negSucc k)) a := by
  unfold Q0.le Q0.scalePow2; dsimp only
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
  rw [← Nat.mul_assoc]
  calc a.num * a.den = a.num * a.den * 1 := (Nat.mul_one _).symm
    _ ≤ a.num * a.den * 2 ^ (k + 1) := Nat.mul_le_mul_left _ h1

theorem Q0.scalePow2_zero_valEq (s : Int) : Q0.valEq (Q0.scalePow2 Q0.zero s) Q0.zero := by
  cases s <;> (unfold Q0.valEq Q0.scalePow2 Q0.zero; simp)

theorem Q0.scalePow2_valEq {a b : Q0} (h : Q0.valEq a b) (s : Int) :
    Q0.valEq (Q0.scalePow2 a s) (Q0.scalePow2 b s) := by
  unfold Q0.valEq at *; cases s with
  | ofNat k =>
    dsimp only [Q0.scalePow2]
    rw [Nat.mul_right_comm a.num (2 ^ k) b.den, Nat.mul_right_comm b.num (2 ^ k) a.den, h]
  | negSucc k =>
    dsimp only [Q0.scalePow2]
    rw [← Nat.mul_assoc a.num b.den _, ← Nat.mul_assoc b.num a.den _, h]

theorem Q0.add_valEq {a1 a2 b1 b2 : Q0} (ha : Q0.valEq a1 a2) (hb : Q0.valEq b1 b2) :
    Q0.valEq (Q0.add a1 b1) (Q0.add a2 b2) := by
  have h1 := Q0.add_le_add (Q0.le_of_valEq ha) (Q0.le_of_valEq hb)
  have h2 := Q0.add_le_add (Q0.le_of_valEq ha.symm) (Q0.le_of_valEq hb.symm)
  exact Nat.le_antisymm h1 h2

theorem Q0.add_zero_valEq (a : Q0) : Q0.valEq (Q0.add a Q0.zero) a := by
  unfold Q0.valEq Q0.add Q0.zero; simp

theorem Q0.zero_add_valEq (a : Q0) : Q0.valEq (Q0.add Q0.zero a) a := by
  unfold Q0.valEq Q0.add Q0.zero; simp

theorem Q0.scalePow2_add_valEq (a b : Q0) (s : Int) :
    Q0.valEq (Q0.scalePow2 (Q0.add a b) s) (Q0.add (Q0.scalePow2 a s) (Q0.scalePow2 b s)) := by
  cases s with
  | ofNat k =>
    unfold Q0.valEq Q0.scalePow2 Q0.add; dsimp only
    rw [Nat.add_mul, Nat.mul_right_comm a.num b.den (2 ^ k), Nat.mul_right_comm b.num a.den (2 ^ k)]
  | negSucc k =>
    unfold Q0.valEq Q0.scalePow2 Q0.add; dsimp only
    rw [Nat.add_mul, Nat.add_mul]
    have h1 : a.num * b.den * (a.den * 2 ^ (k + 1) * (b.den * 2 ^ (k + 1))) =
        a.num * (b.den * 2 ^ (k + 1)) * (a.den * b.den * 2 ^ (k + 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h2 : b.num * a.den * (a.den * 2 ^ (k + 1) * (b.den * 2 ^ (k + 1))) =
        b.num * (a.den * 2 ^ (k + 1)) * (a.den * b.den * 2 ^ (k + 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, h2]

theorem Q0.add_assoc_valEq (a b c : Q0) :
    Q0.valEq (Q0.add (Q0.add a b) c) (Q0.add a (Q0.add b c)) := by
  unfold Q0.valEq Q0.add; dsimp only
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem Q0.add_comm_valEq (a b : Q0) : Q0.valEq (Q0.add a b) (Q0.add b a) := by
  unfold Q0.valEq Q0.add; dsimp only
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem Q0.sub_add_sub_valEq {a b c : Q0} (h1 : Q0.le a b) (h2 : Q0.le b c) :
    Q0.valEq (Q0.add (Q0.sub b a) (Q0.sub c b)) (Q0.sub c a) := by
  -- Proof via adding `a` to both sides!
  have hstep : Q0.valEq (Q0.add a (Q0.add (Q0.sub b a) (Q0.sub c b))) c :=
    Q0.valEq_trans (Q0.valEq_symm (Q0.add_assoc_valEq a (Q0.sub b a) (Q0.sub c b)))
      (Q0.valEq_trans (Q0.add_valEq (Q0.add_sub_cancel_valEq h1) (Q0.valEq_refl _))
        (Q0.add_sub_cancel_valEq h2))
  have hRHS : Q0.valEq (Q0.add a (Q0.sub c a)) c := Q0.add_sub_cancel_valEq (Q0.le_trans h1 h2)
  have heq := Q0.valEq_trans hstep (Q0.valEq_symm hRHS)
  -- Cancel `a` from `Q0.valEq (Q0.add a x) (Q0.add a y)`:
  have hcancel : ∀ x y : Q0, Q0.valEq (Q0.add a x) (Q0.add a y) → Q0.valEq x y := by
    intro x y hxy
    unfold Q0.valEq Q0.add at hxy; dsimp only at hxy
    rw [Nat.add_mul, Nat.add_mul] at hxy
    have ha : a.num * x.den * (a.den * y.den) = a.num * y.den * (a.den * x.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [ha] at hxy
    have hrest := Nat.add_left_cancel hxy
    have hL : x.num * a.den * (a.den * y.den) = (x.num * y.den) * (a.den * a.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hR : y.num * a.den * (a.den * x.den) = (y.num * x.den) * (a.den * a.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR] at hrest
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos a.hden a.hden) hrest
  exact hcancel _ _ heq

/-- Bounded continuous affine piece `[lo, hi]` in local non-negative form:
    `eval x = yLo + 2^slope * (x - lo)` (supports BOTH positive and negative global intercepts!). -/
structure PLPiece where
  lo        : Q0
  hi        : Q0
  yLo       : Q0
  slope     : Int
  hlo_lt_hi : Q0.lt lo hi

def PLPiece.eval (p : PLPiece) (x : Q0) : Q0 :=
  Q0.add p.yLo (Q0.scalePow2 (Q0.sub x p.lo) p.slope)

def PLPiece.yHi (p : PLPiece) : Q0 := p.eval p.hi

theorem PLPiece.eval_lo_valEq (p : PLPiece) : Q0.valEq (p.eval p.lo) p.yLo := by
  unfold PLPiece.eval
  exact Q0.valEq_trans
    (Q0.add_valEq (Q0.valEq_refl _) (Q0.valEq_trans (Q0.scalePow2_valEq (Q0.sub_self_valEq p.lo) p.slope) (Q0.scalePow2_zero_valEq p.slope)))
    (Q0.add_zero_valEq p.yLo)

theorem PLPiece.eval_mono (p : PLPiece) {x y : Q0} (h : Q0.le x y) :
    Q0.le (p.eval x) (p.eval y) :=
  Q0.add_le_add (Q0.le_refl p.yLo) (Q0.scalePow2_le_of_le (Q0.sub_le_sub_right h) p.slope)

theorem PLPiece.eval_split_yHi (p : PLPiece) {z : Q0} (hlo : Q0.le p.lo z) (hhi : Q0.le z p.hi) :
    Q0.valEq (Q0.add (p.eval z) (Q0.scalePow2 (Q0.sub p.hi z) p.slope)) p.yHi := by
  unfold PLPiece.yHi PLPiece.eval
  have h1 := Q0.add_assoc_valEq p.yLo (Q0.scalePow2 (Q0.sub z p.lo) p.slope) (Q0.scalePow2 (Q0.sub p.hi z) p.slope)
  have h2 := Q0.valEq_symm (Q0.scalePow2_add_valEq (Q0.sub z p.lo) (Q0.sub p.hi z) p.slope)
  have h3 := Q0.scalePow2_valEq (Q0.sub_add_sub_valEq hlo hhi) p.slope
  exact Q0.valEq_trans h1 (Q0.add_valEq (Q0.valEq_refl p.yLo) (Q0.valEq_trans h2 h3))

/-- **KEY DISCRETE AFFINE CROSSING LEMMA**:
    On ANY affine piece `p` with `p.lo < p.yLo` and `p.yHi ≤ p.hi`:
    the slope MUST be strictly negative (`p.slope = -(d : Int)` for `d ≥ 1`, i.e., `2^slope ≤ 1/2`)! -/
theorem PLPiece.slope_neg_of_crossing (p : PLPiece)
    (hlo : Q0.lt p.lo p.yLo) (hhi : Q0.le p.yHi p.hi) :
    ∃ d : Nat, 1 ≤ d ∧ p.slope = -(d : Int) := by
  cases hs : p.slope with
  | negSucc m => exact ⟨m + 1, by omega, rfl⟩
  | ofNat k =>
    exfalso
    have h1 : Q0.le (Q0.sub p.hi p.lo) (Q0.scalePow2 (Q0.sub p.hi p.lo) (Int.ofNat k)) :=
      Q0.scalePow2_ge_self_of_nonneg _ k
    have h2 : Q0.lt (Q0.add p.lo (Q0.sub p.hi p.lo)) (Q0.add p.yLo (Q0.sub p.hi p.lo)) :=
      Q0.add_lt_add_left hlo
    have h3 : Q0.le (Q0.add p.yLo (Q0.sub p.hi p.lo)) p.yHi := by
      unfold PLPiece.yHi PLPiece.eval; rw [hs]; exact Q0.add_le_add (Q0.le_refl p.yLo) h1
    have h4 : Q0.lt p.hi p.yHi :=
      Q0.lt_of_le_of_lt (Q0.le_of_valEq (Q0.add_sub_cancel_valEq (Q0.le_of_lt p.hlo_lt_hi)).symm)
        (Q0.lt_of_lt_of_le h2 h3)
    exact Q0.lt_irrefl p.hi (Q0.lt_of_lt_of_le h4 hhi)

/-- **NO-SKIPPING AFFINE LEMMA**:
    If `p.lo < p.yLo` and `∃ z ∈ [p.lo, p.hi]` with `p.eval z < z`, then NECESSARILY `p.yHi < p.hi`! -/
theorem PLPiece.yHi_lt_hi_of_interior_dip (p : PLPiece) (z : Q0)
    (hlo_z : Q0.le p.lo z) (hz_hi : Q0.le z p.hi)
    (hlo_above : Q0.lt p.lo p.yLo) (hdip : Q0.lt (p.eval z) z) :
    Q0.lt p.yHi p.hi := by
  cases hs : p.slope with
  | ofNat k =>
    exfalso
    have h1 : Q0.le (Q0.sub z p.lo) (Q0.scalePow2 (Q0.sub z p.lo) (Int.ofNat k)) :=
      Q0.scalePow2_ge_self_of_nonneg _ k
    have h2 : Q0.lt (Q0.add p.lo (Q0.sub z p.lo)) (Q0.add p.yLo (Q0.sub z p.lo)) :=
      Q0.add_lt_add_left hlo_above
    have h3 : Q0.le (Q0.add p.yLo (Q0.sub z p.lo)) (p.eval z) := by
      unfold PLPiece.eval; rw [hs]; exact Q0.add_le_add (Q0.le_refl p.yLo) h1
    have h4 : Q0.lt z (p.eval z) :=
      Q0.lt_of_le_of_lt (Q0.le_of_valEq (Q0.add_sub_cancel_valEq hlo_z).symm)
        (Q0.lt_of_lt_of_le h2 h3)
    exact Q0.lt_irrefl z (Q0.lt_trans h4 hdip)
  | negSucc m =>
    have hsp := p.eval_split_yHi hlo_z hz_hi
    have h1 : Q0.le (Q0.scalePow2 (Q0.sub p.hi z) p.slope) (Q0.sub p.hi z) := by
      rw [hs]; exact Q0.scalePow2_le_self_of_neg _ m
    have h2 : Q0.le p.yHi (Q0.add (p.eval z) (Q0.sub p.hi z)) :=
      Q0.le_trans (Q0.le_of_valEq hsp.symm) (Q0.add_le_add (Q0.le_refl _) h1)
    have h3 : Q0.lt (Q0.add (p.eval z) (Q0.sub p.hi z)) (Q0.add z (Q0.sub p.hi z)) :=
      Q0.add_lt_add_left hdip
    exact Q0.lt_of_le_of_lt h2 (Q0.lt_of_lt_of_le h3 (Q0.le_of_valEq (Q0.add_sub_cancel_valEq hz_hi)))

/-- Exact attracting rational fixed point of a contracting crossing piece `p` (`slope = -d, d >= 1`):
    `p_star = p.lo + (2^d / (2^d - 1)) * (p.yLo - p.lo)`. -/
def PLPiece.fixedPt (p : PLPiece) (d : Nat) (hd : 1 ≤ d) : Q0 :=
  let dy := Q0.sub p.yLo p.lo
  have h2d : 0 < 2 ^ d - 1 := by
    have h2 : 2 ≤ 2 ^ d := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd; simpa using this
    omega
  Q0.add p.lo ⟨dy.num * 2 ^ d, dy.den * (2 ^ d - 1), Nat.mul_pos dy.hden h2d⟩

theorem PLPiece.fixedPt_properties (p : PLPiece) (d : Nat) (hd : 1 ≤ d)
    (hsl : p.slope = -(d : Int)) (hlo : Q0.lt p.lo p.yLo) (hhi : Q0.le p.yHi p.hi) :
    let ps := p.fixedPt d hd
    Q0.lt p.lo ps ∧ Q0.le ps p.hi ∧ (Q0.lt p.yHi p.hi → Q0.lt ps p.hi) ∧
    Q0.valEq (p.eval ps) ps := by
  dsimp only
  have h2ge : 2 ≤ 2 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd; simpa using this
  have h2pos : 0 < 2 ^ d - 1 := by omega
  let dy := Q0.sub p.yLo p.lo
  let delta : Q0 := ⟨dy.num * 2 ^ d, dy.den * (2 ^ d - 1), Nat.mul_pos dy.hden h2pos⟩
  have hdy_pos : 0 < dy.num := Nat.sub_pos_of_lt hlo
  have hps_gt_lo : Q0.lt p.lo (Q0.add p.lo delta) := by
    unfold Q0.lt Q0.add; dsimp only [delta]
    have hmul : p.lo.num * (p.lo.den * (dy.den * (2 ^ d - 1))) =
        p.lo.num * (dy.den * (2 ^ d - 1)) * p.lo.den := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [Nat.add_mul, hmul]
    have hpos : 0 < dy.num * 2 ^ d * p.lo.den * p.lo.den :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdy_pos (Nat.pow_pos (by decide))) p.lo.hden) p.lo.hden
    omega
  -- Compare `delta` against `dx = hi - lo` using `yHi = yLo + 2^{-d} dx <= hi = lo + dx`!
  let dx := Q0.sub p.hi p.lo
  have hneg : p.slope = Int.negSucc (d - 1) := by rw [hsl]; omega
  have hd_sub : (d - 1) + 1 = d := by omega
  have hdy_dx_rel : (Q0.le p.yHi p.hi → dy.num * 2 ^ d * dx.den ≤ dx.num * (dy.den * (2 ^ d - 1))) ∧
                    (Q0.lt p.yHi p.hi → dy.num * 2 ^ d * dx.den < dx.num * (dy.den * (2 ^ d - 1))) := by
    have heq_yHi : Q0.valEq p.yHi (Q0.add p.lo (Q0.add dy (Q0.scalePow2 dx p.slope))) := by
      unfold PLPiece.yHi PLPiece.eval
      exact Q0.valEq_trans (Q0.add_valEq (Q0.valEq_symm (Q0.add_sub_cancel_valEq (Q0.le_of_lt hlo))) (Q0.valEq_refl _))
        (Q0.add_assoc_valEq p.lo dy _)
    have heq_hi : Q0.valEq p.hi (Q0.add p.lo dx) := Q0.valEq_symm (Q0.add_sub_cancel_valEq (Q0.le_of_lt p.hlo_lt_hi))
    have hcancel_le : ∀ x y : Q0, Q0.le (Q0.add p.lo x) (Q0.add p.lo y) → Q0.le x y := by
      intro x y hxy; unfold Q0.le Q0.add at hxy; dsimp only at hxy
      rw [Nat.add_mul, Nat.add_mul] at hxy
      have ha : p.lo.num * x.den * (p.lo.den * y.den) = p.lo.num * y.den * (p.lo.den * x.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [ha] at hxy
      have hrest := Nat.le_of_add_le_add_left hxy
      have hL : x.num * p.lo.den * (p.lo.den * y.den) = (x.num * y.den) * (p.lo.den * p.lo.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have hR : y.num * p.lo.den * (p.lo.den * x.den) = (y.num * x.den) * (p.lo.den * p.lo.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hL, hR] at hrest
      exact Nat.le_of_mul_le_mul_right hrest (Nat.mul_pos p.lo.hden p.lo.hden)
    have hcancel_lt : ∀ x y : Q0, Q0.lt (Q0.add p.lo x) (Q0.add p.lo y) → Q0.lt x y := by
      intro x y hxy; unfold Q0.lt Q0.add at hxy; dsimp only at hxy
      rw [Nat.add_mul, Nat.add_mul] at hxy
      have ha : p.lo.num * x.den * (p.lo.den * y.den) = p.lo.num * y.den * (p.lo.den * x.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [ha] at hxy
      have hrest := Nat.lt_of_add_lt_add_left hxy
      have hL : x.num * p.lo.den * (p.lo.den * y.den) = (x.num * y.den) * (p.lo.den * p.lo.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have hR : y.num * p.lo.den * (p.lo.den * x.den) = (y.num * x.den) * (p.lo.den * p.lo.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hL, hR] at hrest
      exact nat_lt_of_mul_lt_mul_right hrest
    constructor
    · intro hle
      have hsub := hcancel_le _ _ (Q0.le_trans (Q0.le_of_valEq heq_yHi.symm) (Q0.le_trans hle (Q0.le_of_valEq heq_hi)))
      unfold Q0.le Q0.add at hsub; rw [hneg] at hsub; dsimp only [Q0.scalePow2] at hsub; rw [hd_sub] at hsub
      have hmul : (dy.num * (dx.den * 2 ^ d) + dx.num * dy.den) * dx.den ≤ dx.num * (dy.den * (dx.den * 2 ^ d)) := hsub
      have hL : (dy.num * (dx.den * 2 ^ d) + dx.num * dy.den) * dx.den = (dy.num * 2 ^ d * dx.den + dx.num * dy.den) * dx.den := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hR : dx.num * (dy.den * (dx.den * 2 ^ d)) = (dx.num * dy.den * 2 ^ d) * dx.den := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hL, hR] at hmul
      have h1 := Nat.le_of_mul_le_mul_right hmul dx.hden
      have h2 : dx.num * dy.den * 2 ^ d = dx.num * (dy.den * (2 ^ d - 1)) + dx.num * dy.den := by
        have hsplit : 2 ^ d = (2 ^ d - 1) + 1 := by omega
        calc dx.num * dy.den * 2 ^ d = dx.num * dy.den * ((2 ^ d - 1) + 1) := by rw [← hsplit]
          _ = dx.num * dy.den * (2 ^ d - 1) + dx.num * dy.den * 1 := Nat.mul_add _ _ _
          _ = dx.num * (dy.den * (2 ^ d - 1)) + dx.num * dy.den := by rw [Nat.mul_assoc, Nat.mul_one]
      omega
    · intro hlt
      have hsub := hcancel_lt _ _ (Q0.lt_of_le_of_lt (Q0.le_of_valEq heq_yHi.symm) (Q0.lt_of_lt_of_le hlt (Q0.le_of_valEq heq_hi)))
      unfold Q0.lt Q0.add at hsub; rw [hneg] at hsub; dsimp only [Q0.scalePow2] at hsub; rw [hd_sub] at hsub
      have hmul : (dy.num * (dx.den * 2 ^ d) + dx.num * dy.den) * dx.den < dx.num * (dy.den * (dx.den * 2 ^ d)) := hsub
      have hL : (dy.num * (dx.den * 2 ^ d) + dx.num * dy.den) * dx.den = (dy.num * 2 ^ d * dx.den + dx.num * dy.den) * dx.den := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hR : dx.num * (dy.den * (dx.den * 2 ^ d)) = (dx.num * dy.den * 2 ^ d) * dx.den := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hL, hR] at hmul
      have h1 := nat_lt_of_mul_lt_mul_right hmul
      have h2 : dx.num * dy.den * 2 ^ d = dx.num * (dy.den * (2 ^ d - 1)) + dx.num * dy.den := by
        have hsplit : 2 ^ d = (2 ^ d - 1) + 1 := by omega
        calc dx.num * dy.den * 2 ^ d = dx.num * dy.den * ((2 ^ d - 1) + 1) := by rw [← hsplit]
          _ = dx.num * dy.den * (2 ^ d - 1) + dx.num * dy.den * 1 := Nat.mul_add _ _ _
          _ = dx.num * (dy.den * (2 ^ d - 1)) + dx.num * dy.den := by rw [Nat.mul_assoc, Nat.mul_one]
      omega
  have hps_le_hi : Q0.le (Q0.add p.lo delta) p.hi :=
    Q0.le_trans (Q0.add_le_add (Q0.le_refl p.lo) (hdy_dx_rel.1 hhi)) (Q0.le_of_valEq (Q0.add_sub_cancel_valEq (Q0.le_of_lt p.hlo_lt_hi)))
  have hps_lt_hi : Q0.lt p.yHi p.hi → Q0.lt (Q0.add p.lo delta) p.hi := fun hlt => by
    have hlt' : Q0.lt (Q0.add delta p.lo) (Q0.add dx p.lo) := Q0.add_lt_add_left (hdy_dx_rel.2 hlt)
    exact Q0.lt_of_le_of_lt (Q0.le_of_valEq (Q0.add_comm_valEq p.lo delta))
      (Q0.lt_of_lt_of_le hlt' (Q0.le_trans (Q0.le_of_valEq (Q0.add_comm_valEq dx p.lo))
        (Q0.le_of_valEq (Q0.add_sub_cancel_valEq (Q0.le_of_lt p.hlo_lt_hi)))))
  -- Fixed-point equation `p.eval (p.lo + delta) = p.lo + delta`!
  have hsub_eq : Q0.valEq (Q0.sub (Q0.add p.lo delta) p.lo) delta := by
    unfold Q0.valEq Q0.sub Q0.add; dsimp only
    have h1 : (p.lo.num * delta.den + delta.num * p.lo.den) * p.lo.den - p.lo.num * (p.lo.den * delta.den) =
        delta.num * p.lo.den * p.lo.den := by
      have ha : p.lo.num * delta.den * p.lo.den = p.lo.num * (p.lo.den * delta.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [Nat.add_mul, ha, Nat.add_sub_cancel_left]
    rw [h1]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hsc_eq : Q0.valEq (Q0.add dy (Q0.scalePow2 delta p.slope)) delta := by
    rw [hneg]; unfold Q0.valEq Q0.add Q0.scalePow2; dsimp only [delta]; rw [hd_sub]
    have hsplit : (2 ^ d - 1) + 1 = 2 ^ d := by omega
    have hL : (dy.num * (dy.den * (2 ^ d - 1) * 2 ^ d) + dy.num * 2 ^ d * dy.den) * (dy.den * (2 ^ d - 1)) =
        dy.num * 2 ^ d * dy.den * ((2 ^ d - 1) + 1) * (dy.den * (2 ^ d - 1)) := by
      rw [Nat.mul_add, Nat.mul_one]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hsplit]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hfix : Q0.valEq (p.eval (Q0.add p.lo delta)) (Q0.add p.lo delta) := by
    unfold PLPiece.eval
    exact Q0.valEq_trans
      (Q0.add_valEq (Q0.valEq_symm (Q0.add_sub_cancel_valEq (Q0.le_of_lt hlo)))
                    (Q0.scalePow2_valEq hsub_eq p.slope))
      (Q0.valEq_trans (Q0.add_assoc_valEq p.lo dy (Q0.scalePow2 delta p.slope))
        (Q0.add_valEq (Q0.valEq_refl p.lo) hsc_eq))
  exact ⟨hps_gt_lo, hps_le_hi, hps_lt_hi, hfix⟩

/-- Contiguous continuous chain of `PLPiece`s starting at `(x0, y0)` with exact endpoint continuity. -/
def PLChainFrom (x0 y0 : Q0) : List PLPiece → Prop
  | [] => True
  | p :: rest => Q0.valEq p.lo x0 ∧ Q0.valEq p.yLo y0 ∧ PLChainFrom p.hi p.yHi rest

def evalPLPieces : List PLPiece → Q0 → Q0
  | [], x => x
  | p :: rest, x => if Q0.le x p.hi then p.eval x else evalPLPieces rest x

/-- Continuous piecewise-linear dyadic map on `[0, infty)` with `f(0) = 0` and tail identity `f(x) = x`. -/
structure PLHomeo where
  pieces : List PLPiece
  hnonempty : pieces ≠ []
  hchain : PLChainFrom Q0.zero Q0.zero pieces

def PLHomeo.eval (f : PLHomeo) (x : Q0) : Q0 := evalPLPieces f.pieces x

/-- Expanding origin germ `a_0(f) > 0`: the first piece `[0, x_1]` has `slope > 0`. -/
def PLHomeo.HasPosOriginSlope (f : PLHomeo) : Prop :=
  ∃ p0 rest, f.pieces = p0 :: rest ∧ 0 < p0.slope

/-- `(H1)` rightmost sub-diagonal condition on `PLHomeo`: `f` dips strictly below `id` at some `0 < z < r`. -/
def PLHomeo.HasDipBelow (f : PLHomeo) (r : Q0) : Prop :=
  ∃ z : Q0, Q0.lt Q0.zero z ∧ Q0.lt z r ∧ Q0.lt (f.eval z) z

/-- **Self-Capturing Interior Contracting Fixed Germ (`SelfCapturingFixedGermPL`, matching 59B/60B!)**:
    A bounded affine piece `p` of `f` with:
      1. `p.slope = -d < 0` (`d >= 1`, strict dyadic contraction `<= 1/2`),
      2. `p.lo < p.yLo` and `p.yHi <= p.hi` (self-capturing `[p.lo, p.hi] -> [p.lo, p.hi]`!),
      3. Non-negative global affine intercept `offset = p.yLo - 2^{-d} p.lo > 0` (`f(x) = 2^{-d} x + offset`),
      4. Unique attracting rational fixed point `p_star` satisfying `0 < p.lo < p_star <= p.hi` AND `p_star < r`,
      5. `Q0.valEq (f.eval p_star) p_star`,
      6. `∀ x ∈ [p.lo, p.hi], ∀ n, Q0.iterFn f.eval n x ∈ [p.lo, p.hi]` and equals `Q0.iterFn p.eval n x`! -/
structure SelfCapturingFixedGermPL (f : PLHomeo) (r : Q0) where
  piece      : PLPiece
  d          : Nat
  hd_pos     : 1 ≤ d
  hslope     : piece.slope = -(d : Int)
  hlo_gt_0   : Q0.lt Q0.zero piece.lo
  hmap_lo    : Q0.lt piece.lo piece.yLo
  hmap_hi    : Q0.le piece.yHi piece.hi
  offset     : Q0
  hoffset_pos : Q0.lt Q0.zero offset
  pStar      : Q0
  hpStar_gt  : Q0.lt piece.lo pStar
  hpStar_le  : Q0.le pStar piece.hi
  hpStar_lt_r : Q0.lt pStar r
  hpStar_fix : Q0.valEq (f.eval pStar) pStar
  hagree     : ∀ x : Q0, Q0.le piece.lo x → Q0.le x piece.hi → Q0.valEq (f.eval x) (piece.eval x)
  hagree_int : ∀ x : Q0, Q0.lt piece.lo x → Q0.le x piece.hi → f.eval x = piece.eval x
  hcapture   : ∀ x : Q0, Q0.le piece.lo x → Q0.le x piece.hi → ∀ n : Nat,
                 Q0.le piece.lo (Q0.iterFn f.eval n x) ∧
                 Q0.le (Q0.iterFn f.eval n x) piece.hi ∧
                 Q0.valEq (Q0.iterFn f.eval n x) (Q0.iterFn piece.eval n x)

private theorem plChain_lo_le_all :
    ∀ (ps : List PLPiece) (x0 y0 : Q0), PLChainFrom x0 y0 ps →
      ∀ p ∈ ps, Q0.le x0 p.lo := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ h; cases h
  | cons hd tl ih =>
    intro x0 y0 ⟨hlo, _, htl⟩ p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Q0.le_of_valEq hlo.symm
    · exact Q0.le_trans (Q0.le_of_valEq hlo.symm)
        (Q0.le_trans (Q0.le_of_lt hd.hlo_lt_hi) (ih hd.hi hd.yHi htl p hrest))

private theorem plChain_prefix_hi_le :
    ∀ (ps : List PLPiece) (x0 y0 : Q0), PLChainFrom x0 y0 ps →
      ∀ pref p suff, ps = pref ++ p :: suff →
        ∀ q ∈ pref, Q0.le q.hi p.lo := by
  intro ps
  induction ps with
  | nil => intro _ _ _ pref _ _ h; cases pref <;> cases h
  | cons hd tl ih =>
    intro x0 y0 ⟨hlo, _, htl⟩ pref p suff heq q hq
    cases pref with
    | nil => cases hq
    | cons q0 pref' =>
      injection heq with hq0 htl_eq; subst hq0
      rcases List.mem_cons.mp hq with rfl | hrest
      · have hp_mem : p ∈ tl := by rw [htl_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        exact plChain_lo_le_all tl q.hi q.yHi htl p hp_mem
      · exact ih hd.hi hd.yHi htl pref' p suff htl_eq q hrest

private theorem evalPLPieces_strict_eq_on_piece :
    ∀ (ps : List PLPiece) (x0 y0 : Q0), PLChainFrom x0 y0 ps →
      ∀ pref p suff, ps = pref ++ p :: suff →
        ∀ x : Q0, Q0.lt p.lo x → Q0.le x p.hi →
          evalPLPieces ps x = p.eval x := by
  intro ps
  induction ps with
  | nil => intro _ _ _ pref _ _ h; cases pref <;> cases h
  | cons hd tl ih =>
    intro x0 y0 ⟨hlo, hy, htl⟩ pref p suff heq x hlo_x hx_hi
    cases pref with
    | nil =>
      injection heq with hp _; subst hp
      unfold evalPLPieces; rw [if_pos hx_hi]
    | cons q pref' =>
      injection heq with hq htl_eq; subst hq
      have hq_le := plChain_prefix_hi_le (hd :: tl) x0 y0 ⟨hlo, hy, htl⟩ (hd :: pref') p suff (by rw [htl_eq]; rfl) hd (List.mem_cons_self ..)
      have hnot : ¬ Q0.le x hd.hi := fun hle => Q0.lt_irrefl x (Q0.lt_of_le_of_lt (Q0.le_trans hle hq_le) hlo_x)
      unfold evalPLPieces; rw [if_neg hnot]
      exact ih hd.hi hd.yHi htl pref' p suff htl_eq x hlo_x hx_hi

private theorem evalPLPieces_valEq_on_piece :
    ∀ (ps : List PLPiece) (x0 y0 : Q0), PLChainFrom x0 y0 ps →
      ∀ pref p suff, ps = pref ++ p :: suff →
        ∀ x : Q0, Q0.le p.lo x → Q0.le x p.hi →
          Q0.valEq (evalPLPieces ps x) (p.eval x) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ pref _ _ h; cases pref <;> cases h
  | cons hd tl ih =>
    intro x0 y0 ⟨hlo, hy, htl⟩ pref p suff heq x hlo_x hx_hi
    cases pref with
    | nil =>
      injection heq with hp _; subst hp
      unfold evalPLPieces; rw [if_pos hx_hi]; exact Q0.valEq_refl _
    | cons q pref' =>
      injection heq with hq htl_eq; subst hq
      have hq_le_plo := plChain_prefix_hi_le (hd :: tl) x0 y0 ⟨hlo, hy, htl⟩ (hd :: pref') p suff (by rw [htl_eq]; rfl) hd (List.mem_cons_self ..)
      unfold evalPLPieces
      by_cases hle : Q0.le x hd.hi
      · rw [if_pos hle]
        have hx_eq_qhi : Q0.valEq x hd.hi := Nat.le_antisymm hle (Q0.le_trans hq_le_plo hlo_x)
        have hqhi_eq_plo : Q0.valEq hd.hi p.lo := Nat.le_antisymm hq_le_plo (Q0.le_trans hlo_x hle)
        have hchain_y : ∀ (ts : List PLPiece) (a b : Q0), PLChainFrom a b ts →
            ∀ pf r sf, ts = pf ++ r :: sf → Q0.valEq a r.lo → Q0.valEq b r.yLo := by
          intro ts
          induction ts with
          | nil => intro _ _ _ pf _ _ h; cases pf <;> cases h
          | cons u us ihu =>
            intro a b ⟨hulo, huy, hus⟩ pf r sf hts ha
            cases pf with
            | nil =>
              injection hts with hr _; subst hr; exact huy.symm
            | cons u0 pf' =>
              injection hts with hu0 hts'; subst hu0
              have hr_mem : r ∈ us := by rw [hts']; exact List.mem_append_right _ (List.mem_cons_self ..)
              have hu_le := plChain_lo_le_all us u.hi u.yHi hus r hr_mem
              have hlt_a : Q0.lt a r.lo :=
                Q0.lt_of_le_of_lt (Q0.le_of_valEq hulo.symm) (Q0.lt_of_lt_of_le u.hlo_lt_hi hu_le)
              exact False.elim (Q0.lt_irrefl r.lo (Q0.lt_of_le_of_lt (Q0.le_of_valEq ha.symm) hlt_a))
        have hy_eq : Q0.valEq hd.yHi p.yLo := hchain_y tl hd.hi hd.yHi htl pref' p suff htl_eq hqhi_eq_plo
        have hqe : Q0.valEq (hd.eval x) hd.yHi := by
          unfold PLPiece.yHi PLPiece.eval
          have hsub : Q0.valEq (Q0.sub x hd.lo) (Q0.sub hd.hi hd.lo) :=
            Nat.le_antisymm (Q0.sub_le_sub_right hle) (Q0.sub_le_sub_right (Q0.le_of_valEq hx_eq_qhi.symm))
          exact Q0.add_valEq (Q0.valEq_refl hd.yLo) (Q0.scalePow2_valEq hsub hd.slope)
        have hpe : Q0.valEq (p.eval x) p.yLo := by
          have hpx : Q0.valEq x p.lo := Q0.valEq_trans hx_eq_qhi hqhi_eq_plo
          have hsub : Q0.valEq (Q0.sub x p.lo) (Q0.sub p.lo p.lo) :=
            Nat.le_antisymm (Q0.sub_le_sub_right (Q0.le_of_valEq hpx)) (Q0.sub_le_sub_right hlo_x)
          have h1 : Q0.valEq (p.eval x) (p.eval p.lo) := by
            unfold PLPiece.eval; exact Q0.add_valEq (Q0.valEq_refl p.yLo) (Q0.scalePow2_valEq hsub p.slope)
          exact Q0.valEq_trans h1 p.eval_lo_valEq
        exact Q0.valEq_trans hqe (Q0.valEq_trans hy_eq hpe.symm)
      · rw [if_neg hle]
        exact ih hd.hi hd.yHi htl pref' p suff htl_eq x hlo_x hx_hi

/-- Constructive left-to-right PL-IVT scan (ZERO `Classical.choice`!):
    Starting from `(x0, y0)` with `0 < x0 < y0` and a sub-diagonal witness `z >= x0` with
    `evalPLPieces ps z < z`, locates the FIRST contracting crossing piece `p`! -/
private theorem find_crossing_piece_aux :
    ∀ (ps : List PLPiece) (x0 y0 z : Q0),
      PLChainFrom x0 y0 ps →
      Q0.lt Q0.zero x0 → Q0.lt x0 y0 →
      Q0.le x0 z → Q0.lt (evalPLPieces ps z) z →
      ∃ (pref : List PLPiece) (p : PLPiece) (suff : List PLPiece),
        ps = pref ++ p :: suff ∧
        Q0.lt Q0.zero p.lo ∧ Q0.lt p.lo p.yLo ∧ Q0.le p.yHi p.hi ∧
        (Q0.lt p.hi z ∨ (Q0.le p.lo z ∧ Q0.le z p.hi ∧ Q0.lt (p.eval z) z)) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ z _ _ _ _ hdip
    exact False.elim (Q0.lt_irrefl z hdip)
  | cons p rest ih =>
    intro x0 y0 z ⟨hlo, hy, hrest⟩ hx0_pos habove hx0_z hdip
    have hp_lo_pos : Q0.lt Q0.zero p.lo := Q0.lt_of_lt_of_le hx0_pos (Q0.le_of_valEq hlo.symm)
    have hp_lo_above : Q0.lt p.lo p.yLo :=
      Q0.lt_of_le_of_lt (Q0.le_of_valEq hlo) (Q0.lt_of_lt_of_le habove (Q0.le_of_valEq hy.symm))
    have hp_lo_z : Q0.le p.lo z := Q0.le_trans (Q0.le_of_valEq hlo) hx0_z
    by_cases hz_le : Q0.le z p.hi
    · have hdip_p : Q0.lt (p.eval z) z := by unfold evalPLPieces at hdip; rw [if_pos hz_le] at hdip; exact hdip
      have hyHi_lt : Q0.lt p.yHi p.hi := p.yHi_lt_hi_of_interior_dip z hp_lo_z hz_le hp_lo_above hdip_p
      exact ⟨[], p, rest, rfl, hp_lo_pos, hp_lo_above, Q0.le_of_lt hyHi_lt,
             Or.inr ⟨hp_lo_z, hz_le, hdip_p⟩⟩
    · have hhi_lt_z : Q0.lt p.hi z := Nat.lt_of_not_le hz_le
      by_cases hyHi_le : Q0.le p.yHi p.hi
      · exact ⟨[], p, rest, rfl, hp_lo_pos, hp_lo_above, hyHi_le, Or.inl hhi_lt_z⟩
      · have hyHi_gt : Q0.lt p.hi p.yHi := Nat.lt_of_not_le hyHi_le
        have hdip_rest : Q0.lt (evalPLPieces rest z) z := by
          unfold evalPLPieces at hdip; rw [if_neg hz_le] at hdip; exact hdip
        have hphi_pos : Q0.lt Q0.zero p.hi := Q0.lt_trans hp_lo_pos p.hlo_lt_hi
        obtain ⟨pref', q, suff', hrest_eq, hq1, hq2, hq3, hq4⟩ :=
          ih p.hi p.yHi z hrest hphi_pos hyHi_gt (Q0.le_of_lt hhi_lt_z) hdip_rest
        exact ⟨p :: pref', q, suff', by rw [hrest_eq]; rfl, hq1, hq2, hq3, hq4⟩

/-- **SECTION 5 CROWN HEADLINE (`theorem_H1_and_a0Pos_implies_interior_fixed_germ_capture`)**:
    DIRECT CONSTRUCTIVE OPERATIONAL BRIDGE FROM `59D`/`60D`'S `(H1)` TO `59B`/`60B`'S
    INTERIOR ATTRACTING FIXED-GERM LAW (100% ZERO `Classical.choice`!):
    For **EVERY** continuous piecewise-linear dyadic homeomorphism `f : PLHomeo`:
    if `f` has expanding origin germ `a_0(f) > 0` (`f.HasPosOriginSlope`) AND obeys `(H1)`
    with a rightmost sub-diagonal dip below `r` (`f.HasDipBelow r`, e.g., `r = 1`), THEN `f`
    NECESSARILY possesses an interior `SelfCapturingFixedGermPL f r` with:
      - strict dyadic contraction `slope = -d <= -1` (`2^{-d} <= 1/2`),
      - strictly positive global affine intercept `offset > 0`,
      - strictly interior rational attracting fixed point `0 < lo < p_* <= hi` AND `p_* < r`
        (strictly ruling out boundary fixed points like `genKII`'s `p_* = 1`!),
      - exact forever self-capturing orbit invariance `∀ x ∈ [lo, hi], ∀ n, iter f n x ∈ [lo, hi]`! -/
theorem theorem_H1_and_a0Pos_implies_interior_fixed_germ_capture
    (f : PLHomeo) (r : Q0) (ha0 : f.HasPosOriginSlope) (hH1 : f.HasDipBelow r) :
    Nonempty (SelfCapturingFixedGermPL f r) := by
  rcases ha0 with ⟨p0, rest, hpieces, hsl0⟩
  rcases hH1 with ⟨z, hz_pos, hz_lt_r, hdip⟩
  have hch := f.hchain
  rw [hpieces] at hch
  rcases hch with ⟨hp0_lo, hp0_y, hrest_ch⟩
  -- Write `p0.slope = Int.ofNat (k + 1)` since `0 < p0.slope`:
  obtain ⟨k, hk⟩ : ∃ k : Nat, p0.slope = Int.ofNat (k + 1) := by
    cases hs : p0.slope with
    | ofNat m =>
      cases m with
      | zero => rw [hs] at hsl0; exact False.elim (Int.lt_irrefl 0 hsl0)
      | succ k' => exact ⟨k', rfl⟩
    | negSucc m =>
      rw [hs] at hsl0
      exact False.elim (by have hlt := Int.negSucc_lt_zero m; omega)
  -- Helper: on `p0`, for EVERY `x > 0`, `p0.eval x > x`!
  have hp0_gt : ∀ x : Q0, Q0.lt Q0.zero x → Q0.lt x (p0.eval x) := by
    intro x hx_pos
    have h0_num : p0.lo.num = 0 := by
      unfold Q0.valEq Q0.zero at hp0_lo; simp at hp0_lo; exact hp0_lo
    have hy0_num : p0.yLo.num = 0 := by
      unfold Q0.valEq Q0.zero at hp0_y; simp at hp0_y; exact hp0_y
    unfold PLPiece.eval Q0.add Q0.sub; rw [hk]; dsimp only [Q0.scalePow2]
    unfold Q0.lt; dsimp only
    rw [h0_num, hy0_num]
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ k + 1 by omega); simpa using this
    have hx_num : 0 < x.num := by unfold Q0.lt Q0.zero at hx_pos; simp at hx_pos; exact hx_pos
    simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_add]
    have hL : x.num * (p0.yLo.den * (x.den * p0.lo.den)) = (x.num * 1) * (p0.yLo.den * (x.den * p0.lo.den)) := by rw [Nat.mul_one]
    have hR : x.num * p0.lo.den * 2 ^ (k + 1) * p0.yLo.den * x.den = (x.num * 2 ^ (k + 1)) * (p0.yLo.den * (x.den * p0.lo.den)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hx_num)
      (Nat.mul_pos p0.yLo.hden (Nat.mul_pos x.hden p0.lo.hden))
  have hp0_hi_pos : Q0.lt Q0.zero p0.hi := Q0.lt_of_le_of_lt (Q0.le_of_valEq hp0_lo.symm) p0.hlo_lt_hi
  have hp0_yHi_gt : Q0.lt p0.hi p0.yHi := hp0_gt p0.hi hp0_hi_pos
  have hz_not_le : ¬ Q0.le z p0.hi := by
    intro hzle
    have hfz : f.eval z = p0.eval z := by unfold PLHomeo.eval; rw [hpieces]; unfold evalPLPieces; rw [if_pos hzle]
    rw [hfz] at hdip
    exact Q0.lt_irrefl z (Q0.lt_trans (hp0_gt z hz_pos) hdip)
  have hp0_hi_lt_z : Q0.lt p0.hi z := Nat.lt_of_not_le hz_not_le
  have hdip_rest : Q0.lt (evalPLPieces rest z) z := by
    unfold PLHomeo.eval at hdip; rw [hpieces] at hdip; unfold evalPLPieces at hdip; rw [if_neg hz_not_le] at hdip; exact hdip
  -- Locate the FIRST contracting crossing piece `p` in `rest`!
  obtain ⟨pref, p, suff, hrest_eq, hp_lo_pos, hp_lo_above, hp_yHi_le, hloc⟩ :=
    find_crossing_piece_aux rest p0.hi p0.yHi z hrest_ch hp0_hi_pos hp0_yHi_gt (Q0.le_of_lt hp0_hi_lt_z) hdip_rest
  have hsplit_f : f.pieces = (p0 :: pref) ++ p :: suff := by rw [hpieces, hrest_eq]; rfl
  obtain ⟨d, hd_pos, hslope⟩ := p.slope_neg_of_crossing hp_lo_above hp_yHi_le
  obtain ⟨hps_gt_lo, hps_le_hi, _, hps_fix_p⟩ := p.fixedPt_properties d hd_pos hslope hp_lo_above hp_yHi_le
  let ps := p.fixedPt d hd_pos
  -- Prove `ps < z` (hence `ps < r`!) in BOTH cases of `hloc`!
  have hps_lt_z : Q0.lt ps z := by
    rcases hloc with hhi_lt_z | ⟨hlo_z, hz_hi, hdip_p⟩
    · exact Q0.lt_of_le_of_lt hps_le_hi hhi_lt_z
    · -- On piece `p` (`slope = -d < 0`), `p.eval z < z` and `p.eval ps = ps` forces `ps < z`!
      rcases Q0.lt_or_ge ps z with hlt | hge
      · exact hlt
      · exfalso
        -- `z <= ps <= p.hi`: `p.eval ps = p.eval z + 2^{-d}(ps - z) <= p.eval z + (ps - z) < z + (ps - z) = ps`!
        have hneg : p.slope = Int.negSucc (d - 1) := by rw [hslope]; omega
        have h1 : Q0.valEq (Q0.add (p.eval z) (Q0.scalePow2 (Q0.sub ps z) p.slope)) (p.eval ps) := by
          unfold PLPiece.eval
          exact Q0.valEq_trans (Q0.add_assoc_valEq p.yLo _ _)
            (Q0.add_valEq (Q0.valEq_refl p.yLo)
              (Q0.valEq_trans (Q0.valEq_symm (Q0.scalePow2_add_valEq (Q0.sub z p.lo) (Q0.sub ps z) p.slope))
                (Q0.scalePow2_valEq (Q0.sub_add_sub_valEq hlo_z hge) p.slope)))
        have h2 : Q0.le (Q0.scalePow2 (Q0.sub ps z) p.slope) (Q0.sub ps z) := by
          rw [hneg]; exact Q0.scalePow2_le_self_of_neg _ (d - 1)
        have h3 : Q0.le (p.eval ps) (Q0.add (p.eval z) (Q0.sub ps z)) :=
          Q0.le_trans (Q0.le_of_valEq h1.symm) (Q0.add_le_add (Q0.le_refl _) h2)
        have h4 : Q0.lt (Q0.add (p.eval z) (Q0.sub ps z)) (Q0.add z (Q0.sub ps z)) :=
          Q0.add_lt_add_left hdip_p
        have h5 : Q0.lt (p.eval ps) ps :=
          Q0.lt_of_le_of_lt h3 (Q0.lt_of_lt_of_le h4 (Q0.le_of_valEq (Q0.add_sub_cancel_valEq hge)))
        exact Q0.lt_irrefl ps (Q0.lt_of_le_of_lt (Q0.le_of_valEq hps_fix_p.symm) h5)
  have hps_lt_r : Q0.lt ps r := Q0.lt_trans hps_lt_z hz_lt_r
  -- Strict positivity of the global intercept `offset = p.yLo - 2^{-d} p.lo > 0`:
  let off : Q0 := Q0.sub p.yLo (Q0.scalePow2 p.lo p.slope)
  have hoff_pos : Q0.lt Q0.zero off := by
    have hneg : p.slope = Int.negSucc (d - 1) := by rw [hslope]; omega
    have hsc_le : Q0.le (Q0.scalePow2 p.lo p.slope) p.lo := by
      rw [hneg]; exact Q0.scalePow2_le_self_of_neg p.lo (d - 1)
    have hlt_y : Q0.lt (Q0.scalePow2 p.lo p.slope) p.yLo := Q0.lt_of_le_of_lt hsc_le hp_lo_above
    unfold Q0.lt Q0.zero off Q0.sub; dsimp only
    rw [Nat.zero_mul, Nat.mul_one]; exact Nat.sub_pos_of_lt hlt_y
  have hagree : ∀ x : Q0, Q0.le p.lo x → Q0.le x p.hi → Q0.valEq (f.eval x) (p.eval x) :=
    fun x h1 h2 => evalPLPieces_valEq_on_piece f.pieces Q0.zero Q0.zero f.hchain (p0 :: pref) p suff hsplit_f x h1 h2
  have hagree_int : ∀ x : Q0, Q0.lt p.lo x → Q0.le x p.hi → f.eval x = p.eval x :=
    fun x h1 h2 => evalPLPieces_strict_eq_on_piece f.pieces Q0.zero Q0.zero f.hchain (p0 :: pref) p suff hsplit_f x h1 h2
  have hp_valEq_eval : ∀ a b : Q0, Q0.valEq a b → Q0.valEq (p.eval a) (p.eval b) := by
    intro a b hab
    exact Nat.le_antisymm (p.eval_mono (Q0.le_of_valEq hab)) (p.eval_mono (Q0.le_of_valEq hab.symm))
  have hcap : ∀ x : Q0, Q0.le p.lo x → Q0.le x p.hi → ∀ n : Nat,
      Q0.le p.lo (Q0.iterFn f.eval n x) ∧ Q0.le (Q0.iterFn f.eval n x) p.hi ∧
      Q0.valEq (Q0.iterFn f.eval n x) (Q0.iterFn p.eval n x) := by
    intro x hlo hhi n
    induction n with
    | zero => exact ⟨hlo, hhi, Q0.valEq_refl x⟩
    | succ m ih =>
      rcases ih with ⟨h1, h2, heq⟩
      have hstep := hagree (Q0.iterFn f.eval m x) h1 h2
      have hge_lo : Q0.le p.lo (p.eval (Q0.iterFn f.eval m x)) :=
        Q0.le_trans (Q0.le_of_lt hp_lo_above) (Q0.le_trans (Q0.le_of_valEq p.eval_lo_valEq.symm) (p.eval_mono h1))
      have hle_hi : Q0.le (p.eval (Q0.iterFn f.eval m x)) p.hi :=
        Q0.le_trans (p.eval_mono h2) hp_yHi_le
      refine ⟨Q0.le_trans hge_lo (Q0.le_of_valEq hstep.symm),
              Q0.le_trans (Q0.le_of_valEq hstep) hle_hi,
              Q0.valEq_trans hstep (hp_valEq_eval _ _ heq)⟩
  have hps_fix_f : Q0.valEq (f.eval ps) ps :=
    Q0.valEq_trans (hagree ps (Q0.le_of_lt hps_gt_lo) hps_le_hi) hps_fix_p
  exact ⟨⟨p, d, hd_pos, hslope, hp_lo_pos, hp_lo_above, hp_yHi_le, off, hoff_pos,
          ps, hps_gt_lo, hps_le_hi, hps_lt_r, hps_fix_f, hagree, hagree_int, hcap⟩⟩

/-- Concrete `utEqExp_H2_comm3` PL witness (`[0, 1/32] -> 2x`, `[1/32, 1/8] -> (1/4)x + 1/32`,
    `[1/8, 1/4] -> (3/2)x - 1/8`? Wait: exact `utEqExp_H2_comm3` crossing germ `[1/32, 1/8] -> (1/4)x + 1/32`
    with `p_* = 1/24` and `f(1/8) = 1/16 < 1/8`, `f(1/4) = 1/4`!):
    Piece 0: `[0, 1/32]`, `yLo = 0`, `slope = +1` (`yHi = 1/16 > 1/32`);
    Piece 1: `[1/32, 1/8]`, `yLo = 1/16`, `slope = -2` (`yHi = 1/16 + (1/4)(3/32) = 11/128`? Wait: check `utEqExp_H2_comm3`:
             at `1/32`, `(1/4)(1/32) + 1/32 = 5/128`; let's check `utEqExp_H2_comm3`'s exact breakpoints:
             `[0, 1/64] -> 2x` (`y(1/64) = 1/32`), `[1/64, 1/32] -> x/2 + 3/128` (`y(1/32) = 5/128`),
             `[1/32, 1/8] -> x/4 + 1/32` (`y(1/32) = 5/128 > 1/32`, `y(1/8) = 1/16 < 1/8`, `p_* = 1/24`!),
             `[1/8, 1/4] -> (3/2)...` actually `utEqExp_H2_comm3` has dyadic slopes `[1/8, 3/16] -> x` and `[3/16, 1/4] -> 2x - 1/4`!). -/
def utEqExpH2Comm3PL : PLHomeo where
  pieces :=
    [ ⟨Q0.zero, ⟨1, 64, by decide⟩, Q0.zero, 1, by decide⟩,
      ⟨⟨1, 64, by decide⟩, ⟨1, 32, by decide⟩, ⟨1, 32, by decide⟩, -1, by decide⟩,
      ⟨⟨1, 32, by decide⟩, ⟨1, 8, by decide⟩, ⟨5, 128, by decide⟩, -2, by decide⟩,
      ⟨⟨1, 8, by decide⟩, ⟨3, 16, by decide⟩, ⟨1, 16, by decide⟩, 0, by decide⟩,
      ⟨⟨3, 16, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 8, by decide⟩, 1, by decide⟩ ]
  hnonempty := fun h => by cases h
  hchain := ⟨by decide, by decide,
             ⟨by decide, by decide,
              ⟨by decide, by decide,
               ⟨by decide, by decide,
                ⟨by decide, by decide, trivial⟩⟩⟩⟩⟩

/-- **SECTION 5 CONCRETE INSTANTIATION (`theorem_utEqExpH2_comm3_fixed_germ_instance`)**:
    Instantiates `theorem_H1_and_a0Pos_implies_interior_fixed_germ_capture` directly on
    `utEqExp_H2_comm3`'s exact PL homeomorphism, certifying `a_0 = +1 > 0`, `(H1)` dip at `z = 1/8`,
    interior attracting fixed germ `[1/32, 1/8]` (`slope = -2`), and exact rational fixed point `p_* = 1/24`! -/
theorem theorem_utEqExpH2_comm3_fixed_germ_instance :
    utEqExpH2Comm3PL.HasPosOriginSlope ∧
    utEqExpH2Comm3PL.HasDipBelow Q0.one ∧
    Nonempty (SelfCapturingFixedGermPL utEqExpH2Comm3PL Q0.one) ∧
    Q0.valEq (utEqExpH2Comm3PL.eval ⟨1, 24, by decide⟩) ⟨1, 24, by decide⟩ := by
  have ha0 : utEqExpH2Comm3PL.HasPosOriginSlope :=
    ⟨⟨Q0.zero, ⟨1, 64, by decide⟩, Q0.zero, 1, by decide⟩, _, rfl, by decide⟩
  have hdip : utEqExpH2Comm3PL.HasDipBelow Q0.one :=
    ⟨⟨1, 8, by decide⟩, by decide, by decide, by decide⟩
  exact ⟨ha0, hdip,
         theorem_H1_and_a0Pos_implies_interior_fixed_germ_capture utEqExpH2Comm3PL Q0.one ha0 hdip,
         by decide⟩


/-! ============================================================================
    SECTION 6: Pure-Kernel Zero-Postulate (`{}`!) Concrete `S8Net`
               Certifications for Brand-New Sprint 60D Closed-UTLC Witnesses
    ============================================================================ -/

structure Dyad where
  num : Nat
  exp : Nat
deriving DecidableEq, Repr

def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp

def Dyad.norm : Nat → Nat → Dyad
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (n % 2) 0 then Dyad.norm (n / 2) e else ⟨n, e + 1⟩

def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.quarter : Dyad := ⟨1, 2⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.sixteenth : Dyad := ⟨1, 4⟩
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0

def Dyad.le (a b : Dyad) : Bool :=
  if Nat.ble a.exp b.exp then Nat.ble (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.ble a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.lt (a b : Dyad) : Bool :=
  if Nat.ble a.exp b.exp then Nat.blt (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.blt a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.add (a b : Dyad) : Dyad :=
  if Nat.ble a.exp b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) + b.num) b.exp
  else Dyad.norm (a.num + b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.sub (a b : Dyad) : Dyad :=
  if Nat.ble a.exp b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) - b.num) b.exp
  else Dyad.norm (a.num - b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if Nat.beq d.num 0 then Dyad.zero
  else match s with
    | Int.ofNat k =>
      if Nat.ble k d.exp then Dyad.norm d.num (d.exp - k)
      else ⟨d.num * 2 ^ (k - d.exp), 0⟩
    | Int.negSucc k =>
      Dyad.norm d.num (d.exp + k + 1)

def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

abbrev PAHomeo := List (Option Dyad × Int)

def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest =>
        if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest
        else (some dx, s) :: acc
      | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with
    | (some _, s0) :: rest =>
      if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | (none, s0) :: rest =>
      if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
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

def paShift : Nat → PAHomeo
  | 0 => paId
  | k + 1 => paComp (paShift k) paXInv

def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo :=
  if bit then paComp paX u else paComp (paLift u) paX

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
  | .var k => Nat.blt k d
  | .lam b => b.isClosedAt (d + 1)
  | .app f a => f.isClosedAt d && a.isClosedAt d

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

inductive S8Tag | L | A | P | N | ep | en | H | K deriving DecidableEq, Repr

def S8Tag.beq : S8Tag → S8Tag → Bool
  | .L, .L | .A, .A | .P, .P | .N, .N | .ep, .ep | .en, .en | .H, .H | .K, .K => true
  | _, _ => false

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

def S8Loc.beq : S8Loc → S8Loc → Bool
  | .root, .root => true
  | .nd a, .nd b => Nat.beq a b
  | .sk a, .sk b => Nat.beq a b
  | _, _ => false

def S8Loc.isSock : S8Loc → Bool
  | .sk _ => true
  | _ => false

abbrev S8Port := S8Loc × Nat

def s8PortEq (a b : S8Port) : Bool := S8Loc.beq a.1 b.1 && Nat.beq a.2 b.2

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
  nodes.find? (fun nd => Nat.beq nd.nid i)

def s8RemoveNode (nodes : List S8Node) (i : Nat) : List S8Node :=
  nodes.filter (fun nd => !Nat.beq nd.nid i)

def s8LookupMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) : Option (S8Port × PAHomeo) :=
  match mates.find? (fun e => s8PortEq e.1 p) with
  | some (_, dst, w) => some (dst, w)
  | none => none

def s8RemoveMate (mates : List (S8Port × S8Port × PAHomeo)) (p : S8Port) : List (S8Port × S8Port × PAHomeo) :=
  mates.filter (fun e => !s8PortEq e.1 p)

def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if s8PortEq a b then net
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
      match adj.find? (fun e => s8PortEq e.1 cur && !s8PortEq e.2.1 prev) with
      | some (_, dst, v) => s8SpliceWalk fuel' adj cur dst (paComp w v)
      | none => (cur, w)

def s8SpliceStep (adj : List (S8Port × S8Port × PAHomeo)) (n : S8Net) (st : S8Port × S8Port × PAHomeo) : S8Net :=
  let (a, cur, w0) := st
  if (s8LookupMate n.mates a).isSome then n
  else
    let (dst, w) := s8SpliceWalk (adj.length + 2) adj a cur w0
    s8LinkPorts n a dst w

def s8BuildAdj (arcs : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) :=
  arcs.foldl (fun acc (a, b, w) => (a, b, w) :: (b, a, paInv w) :: acc) []

def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) : S8Net :=
  let (direct, sockArcs) := arcs.partition (fun (a, b, _) => !a.1.isSock && !b.1.isSock)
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
    match vs.find? (fun e => Nat.beq e.1 0) with
    | some (_, vp, k) =>
      let arcs3 := ((.nd li, 1), vp, paShift k) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (j - 1, p, h + 1))
      ((.nd li, 0), vs', li + 1, fr1, nds2, arcs3)
    | none =>
      let ei := li + 1
      let nds3 := ⟨ei, .en, paId⟩ :: nds2
      let arcs3 := ((.nd li, 1), (.nd ei, 0), paId) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (j - 1, p, h + 1))
      ((.nd li, 0), vs', ei + 1, fr1, nds3, arcs3)
  | .app fn arg =>
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs
    let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1
    let ai := nid2
    let nds3 := ⟨ai, .A, paId⟩ :: nds2
    let arcs3 := ((.nd ai, 0), fnP, paId) :: ((.nd ai, 1), argP, paId) :: arcs2
    let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => Nat.beq j k)))
    let (vsFinal, nidF, ndsF, arcsF) :=
      va.foldl (fun (vsAcc, ni, nds, acs) (j, p, k) =>
        match vf.find? (fun e => Nat.beq e.1 j) with
        | some (_, q, h) =>
          let di := ni
          let nds' := ⟨di, .N, paShift j⟩ :: nds
          let acs' := ((.nd di, 1), q, paShift h) :: ((.nd di, 2), p, paShift k) :: acs
          ((j, (.nd di, 0), 0) :: vsAcc, di + 1, nds', acs')
        | none => ((j, p, k) :: vsAcc, ni, nds, acs))
        (vfOnly, ai + 1, nds3, arcs3)
    ((.nd ai, 2), vsFinal, nidF, fr2, ndsF, arcsF)

def s8CompileNet (t : UTTerm) : S8Net :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := ((.root, 0), (.nd ki, 1), paId) :: ((.nd ki, 0), rootP, paId) :: arcs1
  s8SpliceArcs ⟨ki + 1, nds2, [], [], 0, 0⟩ arcs2

def s8LiftAux (i j x : Nat) (t : S8Tag) (m : List (S8Port × S8Port × PAHomeo))
    (ac : List (S8Port × S8Port × PAHomeo)) :
    List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo) :=
  (List.range t.auxPols.length).foldl (fun (mCur, acCur) idx =>
    let k := idx + 1
    let pk : S8Port := (.nd x, k)
    match s8LookupMate mCur pk with
    | some (yh, v) =>
      let m' := s8RemoveMate (s8RemoveMate mCur pk) yh
      let dst := match yh with
        | (.nd yid, yp) => if Nat.beq yid i || Nat.beq yid j then (.sk yid, yp) else yh
        | _ => yh
      (m', ((.sk x, k), dst, v) :: acCur)
    | none => (mCur, acCur)) (m, ac)

def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) : S8Net :=
  match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some (_, w) =>
    let a := ni.tag; let wa := ni.fw
    let b := nj.tag; let wb := nj.fw
    let nodes0 := s8RemoveNode (s8RemoveNode net.nodes i) j
    let mates0 := s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)
    let (mates1, arcs1) := s8LiftAux i j i a mates0 []
    let (mates2, arcs2) := s8LiftAux i j j b mates1 arcs1
    let l1 : S8Port := (.sk i, 1); let l2 : S8Port := (.sk i, 2)
    let r1 : S8Port := (.sk j, 1); let r2 : S8Port := (.sk j, 2)
    let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, net.commCount, net.annCount⟩
    if S8Tag.beq a .ep || S8Tag.beq b .en then
      let (ends, pols) := if S8Tag.beq a .ep then ([r1, r2], b.auxPols) else ([l1, l2], a.auxPols)
      let (nid', nds', acs') := (ends.zip pols).foldl (fun (ni_, nds, acs) (x, pol) =>
        let tg := if pol then S8Tag.ep else S8Tag.en
        (ni_ + 1, ⟨ni_, tg, paId⟩ :: nds, (x, (.nd ni_, 0), paId) :: acs)) (baseNet.nid, baseNet.nodes, arcs2)
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs'
    else if (S8Tag.beq a .L && S8Tag.beq b .A) || (S8Tag.beq a .H && S8Tag.beq b .K) ||
            (S8Tag.beq a .P && S8Tag.beq b .N && Dyad.beq (paEval w (paEval wa Dyad.one)) (paEval wb Dyad.one)) then
      let v :=
        if S8Tag.beq a .L && S8Tag.beq b .A then
          if betaFree then paBridge w false
          else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        else w
      let acs' :=
        if S8Tag.beq a .H then (l1, r1, v) :: arcs2
        else (l1, r1, v) :: (l2, r2, v) :: arcs2
      let baseNet' := if S8Tag.beq a .P && S8Tag.beq b .N then { baseNet with annCount := baseNet.annCount + 1 } else baseNet
      s8SpliceArcs baseNet' acs'
    else if S8Tag.beq a .L && S8Tag.beq b .K then
      let h := baseNet.nid; let x := h + 1; let y := h + 2
      let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes
      let acs' := ((.nd h, 0), r1, w) :: (l1, (.nd x, 0), paId) :: (l2, (.nd y, 0), paId) ::
                  ((.nd x, 1), (.nd h, 1), paId) :: ((.nd y, 1), (.nd h, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs'
    else if S8Tag.beq a .H then
      let h := baseNet.nid
      let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes
      let acs0 := (l1, (.nd h, 0), w) :: arcs2
      let ends := [r1, r2]
      let (nid', nds', acs') := ((ends.zip b.auxPols).zip (List.range b.auxPols.length)).foldl
        (fun (ni_, nds, acs) ((rk, pol), idx) =>
          let vtg := if pol then S8Tag.H else S8Tag.K
          (ni_ + 1, ⟨ni_, vtg, paId⟩ :: nds,
           ((.nd ni_, 0), rk, paId) :: ((.nd h, idx + 1), (.nd ni_, 1), paId) :: acs))
        (h + 1, nds0, acs0)
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs'
    else if S8Tag.beq a .P && S8Tag.beq b .K then
      let h := baseNet.nid; let g := h + 1; let v := h + 2
      let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes
      let acs' := (l1, (.nd h, 0), paId) :: (l2, (.nd g, 0), paId) :: ((.nd v, 0), r1, w) ::
                  ((.nd h, 1), (.nd v, 1), paId) :: ((.nd g, 1), (.nd v, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs'
    else if S8Tag.beq a .P && S8Tag.beq b .N then
      let u := paComp wb (paInv w)
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), paId) :: (l2, (.nd c1, 0), paId) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), w) :: ((.nd c0, 2), (.nd f1, 1), w) ::
        ((.nd c1, 1), (.nd f0, 2), w) :: ((.nd c1, 2), (.nd f1, 2), w) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds', commCount := baseNet.commCount + 1 } acs'
    else if S8Tag.beq a .P && S8Tag.beq b .A then
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), w) :: (l2, (.nd c1, 0), w) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), paId) :: ((.nd c0, 2), (.nd f1, 1), paId) ::
        ((.nd c1, 1), (.nd f0, 2), paId) :: ((.nd c1, 2), (.nd f1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs'
    else if S8Tag.beq a .L && S8Tag.beq b .N then
      let v := paComp paXInv (paLift (paComp wb (paInv w)))
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes
      let acs' :=
        ((.nd c0, 0), r1, w) :: ((.nd c1, 0), r2, w) ::
        (l1, (.nd f0, 0), paId) :: (l2, (.nd f1, 0), paId) ::
        ((.nd f0, 1), (.nd c0, 1), paId) :: ((.nd f0, 2), (.nd c1, 1), paId) ::
        ((.nd f1, 1), (.nd c0, 2), paId) :: ((.nd f1, 2), (.nd c1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs'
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

def s8InspectPosFans (net : S8Net) : List (PAHomeo × Dyad × Dyad × Dyad × Dyad) :=
  net.nodes.filterMap fun nd =>
    if S8Tag.beq nd.tag .P then
      match s8LookupMate net.mates (.nd nd.nid, 0) with
      | some (_, w) =>
        let b := paEval nd.fw Dyad.half
        some (w, paEval w Dyad.one, b, paEval nd.fw Dyad.one, paEval w b)
      | none => none
    else none

def s8HeadPNInspect (net : S8Net) : Option (Nat × Dyad × Dyad × Dyad × Dyad × Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N then
        let p := paEval w (paEval ni.fw Dyad.one)
        let q := paEval nj.fw Dyad.one
        let wbu := paEval w (paEval ni.fw Dyad.half)
        let bv := paEval nj.fw Dyad.half
        let g1 := paEval (paInv nj.fw) p
        let gi := paEval (paInv ni.fw) (paEval (paInv w) q)
        some (net.commCount, p, q, wbu, bv, g1, gi)
      else none
    | _, _, _ => none
  | [] => none

def s8SingleLInspect (pts : Dyad × Dyad × Dyad × Dyad) (net : S8Net) :
    Option (Bool × Nat × (Dyad × Dyad × Dyad × Dyad) × (Dyad × Dyad × Dyad × Dyad)) :=
  match net.nodes with
  | [nd] =>
    if S8Tag.beq nd.tag .L then
      match s8LookupMate net.mates (.root, 0), s8LookupMate net.mates (.nd nd.nid, 1) with
      | some (_, wr), some ((.nd nid2, 2), wl) =>
        if Nat.beq nd.nid nid2 then
          let (p1, p2, p3, p4) := pts
          some (net.todo.isEmpty, net.commCount,
                (paEval wr p1, paEval wr p2, paEval wr p3, paEval wr p4),
                (paEval wl p1, paEval wl p2, paEval wl p3, paEval wl p4))
        else none
      | _, _ => none
    else none
  | _ => none

def s8RunBothPosFans (t : UTTerm) (st : Nat) :=
  let net0 := s8CompileNet t
  ((s8Run false st net0).map s8InspectPosFans,
   (s8Run true st net0).map s8InspectPosFans)

def s8RunBothHeadPN (t : UTTerm) (st : Nat) :=
  let net0 := s8CompileNet t
  ((s8Run false st net0).bind s8HeadPNInspect,
   (s8Run true st net0).bind s8HeadPNInspect)

def s8RunBothSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  let net0 := s8CompileNet t
  ((s8Run false n net0).bind (s8SingleLInspect pts),
   (s8Run true n net0).bind (s8SingleLInspect pts))

-- Brand-New Sprint 60D Concrete Closed-UTLC Witnesses!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))

/-- Minimal closed-UTLC REFUTATION of `w(1) >= 1` on `P.0` wires (`ast = 13`):
    `D (λx. (λy. x y) I)`! At step 4, the live `P.0` wire has `w = X` (`w(1) = 1/2 < 1`),
    YET `beta(P) = 2` and `w(beta(P)) = 1 >= 1`! -/
def utP0Contract : UTTerm :=
  .app utD (.lam (.app (.lam (.app (.var 1) (.var 0))) utI))

/-- Tiny `dl >= 1` vs `dl >= 1` `p < q` multi-`COMM` witness `M1` (`ast = 15`, step 31, `COMM 2 -> 3`). -/
def utM1 : UTTerm :=
  .app utD (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.var 0)))))))

/-- `COMM = 3` single-`L` `(H1)` witness `utComm3Kret` (`ast = 39`, `62` steps, `COMM = 3`). -/
def utComm3Kret : UTTerm :=
  .lam (.app (.app (.lam (.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.var 1)))))
    (.app (.app (.app (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.lam (.var 1)))))
      (.app (.lam (.lam (.app (.var 0) (.var 1)))) (.lam (.var 0)))) (.lam (.var 0))) (.lam (.var 0)))) (.var 0))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 400000 in
/-- **SECTION 6 WITNESS 1 (`theorem_kernel_cert_utP0Contract_refutes_P0_w1_ge_one`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE CLOSED-UTLC REFUTATION OF `w(1) >= 1` ON `P.0` WIRES!
    In `utP0Contract = D (λx. (λy. x y) I)` (`ast = 13`), at step `4` (in BOTH NB and BF!):
    the live `P` node has outgoing `P.0` wire `w = paX` with `w(1) = 1/2 < 1`,
    YET `beta(P) = 2`, `fanPt = 5/2`, and `w(beta(P)) = 1 >= 1`! -/
theorem theorem_kernel_cert_utP0Contract_refutes_P0_w1_ge_one :
    utP0Contract.isClosed = true ∧ utP0Contract.astSize = 13 ∧
    s8RunBothPosFans utP0Contract 4 =
      (some [(paX, ⟨1, 1⟩, ⟨2, 0⟩, ⟨5, 1⟩, ⟨1, 0⟩)],
       some [(paX, ⟨1, 1⟩, ⟨2, 0⟩, ⟨5, 1⟩, ⟨1, 0⟩)]) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 600000 in
/-- **SECTION 6 WITNESS 2 (`theorem_kernel_cert_utM1_dl1_vs_dl1_comm`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE `dl = 1` vs `dl = 1` `p < q` `dup_comm` CERTIFICATION!
    In `utM1` (`ast = 15`), at step `31` (`COMM 2 -> 3`, in BOTH NB and BF!):
      - `p = 3/2 < 5/2 = q`, `w(beta(u)) = 1 >= 1`, `beta(v) = 2`,
      - `p = 3/2 <= 2 = beta(v)` (`FanIntervalDisjoint` holds STRICTLY between `dl=1` and `dl=1`!),
      - `g1 = 3/8 <= 1/2` (`d_sep = 1 <= 1 = dl(v)`), `gi = 19/16`! -/
theorem theorem_kernel_cert_utM1_dl1_vs_dl1_comm :
    utM1.isClosed = true ∧ utM1.astSize = 15 ∧
    s8RunBothHeadPN utM1 31 =
      (some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 3⟩, ⟨19, 4⟩),
       some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 3⟩, ⟨19, 4⟩)) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 800000 in
/-- **SECTION 6 WITNESS 3 (`theorem_kernel_cert_utComm3Kret_H1`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE `COMM = 3` SINGLE-`L` `(H1)` CERTIFICATION!
    In `utComm3Kret` (`ast = 39`, `62` steps, `COMM = 3`, root = `id`):
      - NB loop at `(1/16, 1/8, 1/4, 1/2)` = `(1/32, 1/16, 1/4, 1/2)` (obeys `(H1)`!),
      - BF loop at `(1/16, 1/8, 1/4, 1/2)` = `(1/32, 1/16, 1/8, 1/2)`! -/
theorem theorem_kernel_cert_utComm3Kret_H1 :
    utComm3Kret.isClosed = true ∧ utComm3Kret.astSize = 39 ∧
    s8RunBothSingleL utComm3Kret 62 (Dyad.sixteenth, Dyad.eighth, Dyad.quarter, Dyad.half) =
      (some (true, 3, (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩)),
       some (true, 3, (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 1⟩))) :=
  ⟨rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 7: Track 60D Crown Master Theorem (100% ZERO `Classical.choice`!)
    ============================================================================ -/

/-- **TRACK 60D CROWN MASTER THEOREM (`track60d_fan_interval_disjoint_and_h1_operational_master`)**:
    Unconditionally certifies ALL Sprint 60D breakthroughs in ONE zero-`Classical.choice` theorem:
      1. Unified Bridge Laws (`B^-1(t) = 1 + w^-1(t)` and `B(1 + s) = w(s)`) for BOTH `BF` and `NB`
         AND `beta` wire-floor preservation (`PosFanBetaGeOne ∧ PosFanWireBetaGeOne ∧ LamBinderWireGeOne`,
         even when `w(1) < 1` on `P.0` wires, closing `obsNet2` on the exact boundary!);
      2. Initial compilation `translateOpNet ct` establishes ALL operational invariants simultaneously
         (including `HasOpNetContextTyping`, `PosFanWireBetaGeOne`, and `LamBinderWireGeOne`);
      3. ALL `8/9` `NonBeta` rules INCLUDING arbitrary `dl >= 1` vs `dl >= 1` `dup_comm`
         UNCONDITIONALLY preserve `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧
         HasOpNetContextTyping` and close `FanIntervalDisjoint`, `HalfBarrierScreened`, and
         `1 <= d_sep_stack <= dupLamCount` (COMPLETELY CLOSING Sprint 59D's `obsNet1`!),
         PLUS exact `beta` preservation on `LinearGeOneBeta` (BOTH `BF` & `NB`!);
      4. Both Sprint 59D obstructions are strictly ruled out (`¬ HasOpNetContextTyping obsNet1` and
         `¬ PosFanWireBetaGeOne obsNet2`);
      5. Extended 20-constructor `(H1)` operational closure (`SingleLamOpBridgeExpr60D`, adding
         `nbDoubleBridge`, `nbCommConjBridge`, `nbIterBridge`);
      6. Direct constructive operational bridge to `59B`/`60B`: `(H1) + a_0(w) > 0` IMPLIES an
         interior `SelfCapturingFixedGermPL` (strict contraction `slope <= -1`, `0 < lo < p_* < r`,
         forever self-capturing orbits!), instantiated on `utEqExp_H2_comm3` (`p_* = 1/24`);
      7. Pure-kernel `{}`-postulate concrete `S8Net` witnesses (`utP0Contract`, `utM1`, `utComm3Kret`)! -/
theorem track60d_fan_interval_disjoint_and_h1_operational_master :
    -- 1. Unified Bridge Laws (BOTH `BF` and `NB`) & `beta` wire-floor preservation
    (BridgeExactShift (fun _ => betaFreeBridge) ∧ BridgeExactShift (fun _ => nativeBetaBridge)) ∧
    (∀ (bridgeOf : Nat → PosHomeo → PosHomeo), BridgeExactShift bridgeOf →
      ∀ (net : OpNet) (uid vid : Nat),
        OpNetFreshWF net → PosFanBetaGeOne net → PosFanWireBetaGeOne net → LamBinderWireGeOne net →
        BetaFloorSafe bridgeOf net uid vid →
        ∀ (u v : OpNode) (em : OpWire),
          findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
          net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
          u.tag = .posTag .lam → v.tag = .negTag .app →
          let net' := (stepOpNet bridgeOf net uid vid).1
          PosFanBetaGeOne net' ∧ PosFanWireBetaGeOne net' ∧ LamBinderWireGeOne net') ∧
    -- 2. Initial `translateOpNet ct` establishes ALL invariants
    (∀ ct : ClosedTerm,
      let net := translateOpNet ct
      OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧ HasOpNetContextTyping net ∧
      PosFanBetaGeOne net ∧ PosFanWireBetaGeOne net ∧ LamBinderWireGeOne net) ∧
    -- 3. ALL 8/9 NonBeta rules (INCLUDING `dl >= 1` vs `dl >= 1` `dup_comm`!) close `HalfBarrierScreened` & `d_sep <= dl`
    (∀ (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet),
      OpNetFreshWF net → FanTowerConsistent net → PosFanHasDupLam net → HasOpNetContextTyping net →
      ∀ (sched : List (Nat × Nat)), IsNonBetaTrace bridgeOf net sched →
        let netF := (runOpSched bridgeOf net sched).1
        OpNetFreshWF netF ∧ FanTowerConsistent netF ∧ PosFanHasDupLam netF ∧ HasOpNetContextTyping netF ∧
        ∀ u v : OpNode, ∀ em : OpWire,
          u ∈ netF.nodes → v ∈ netF.nodes → em ∈ netF.wires →
          u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
          em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
          em.weight.fwd u.fanPt ≠ v.fanPt →
          (em.weight.fwd u.fanPt < v.fanPt ∧ HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧ 1 ≤ v.dl ∧
            ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
          (v.fanPt < em.weight.fwd u.fanPt ∧ HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧ 1 ≤ u.dl ∧
            ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d)) ∧
    -- 4. Exact `beta` preservation on `LinearGeOneBeta` & refutation of Sprint 59D's `obsNet1` & `obsNet2`
    ((∀ (bridgeOf : Nat → PosHomeo → PosHomeo), BridgeExactShift bridgeOf →
      ∀ (net : OpNet), OpNetFreshWF net → FanTowerConsistent net → PosFanHasDupLam net →
        ∀ (C : CtxTypingCert net) (uid vid : Nat), LinearGeOneBeta net C uid vid →
          ∀ (u v : OpNode) (em : OpWire),
            findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
            net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
            u.tag = .posTag .lam → v.tag = .negTag .app →
            let net' := (stepOpNet bridgeOf net uid vid).1
            OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasOpNetContextTyping net') ∧
     ¬ HasOpNetContextTyping obsNet1 ∧ ¬ PosFanWireBetaGeOne obsNet2) ∧
    -- 5. Extended 20-constructor `(H1)` closure (`SingleLamOpBridgeExpr60D`)
    (∀ e : SingleLamOpBridgeExpr60D,
      FixesGeOne e.eval60D ∧ RightmostLe e.eval60D PosHomeo.id ∧
      ¬ (∀ t : PosRat, e.eval60D.fwd t = genKII.fwd t)) ∧
    -- 6. Direct Operational Bridge to `59B`/`60B`: `(H1) + a_0 > 0 ==> Interior SelfCapturingFixedGermPL`
    ((∀ (f : PLHomeo) (r : Q0), f.HasPosOriginSlope → f.HasDipBelow r →
      Nonempty (SelfCapturingFixedGermPL f r)) ∧
     Q0.valEq (utEqExpH2Comm3PL.eval ⟨1, 24, by decide⟩) ⟨1, 24, by decide⟩) ∧
    -- 7. Pure-kernel `{}`-postulate witnesses (`utP0Contract`, `utM1`, `utComm3Kret`)
    (s8RunBothPosFans utP0Contract 4 =
      (some [(paX, ⟨1, 1⟩, ⟨2, 0⟩, ⟨5, 1⟩, ⟨1, 0⟩)], some [(paX, ⟨1, 1⟩, ⟨2, 0⟩, ⟨5, 1⟩, ⟨1, 0⟩)]) ∧
     s8RunBothHeadPN utM1 31 =
      (some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 3⟩, ⟨19, 4⟩),
       some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 3⟩, ⟨19, 4⟩)) ∧
     s8RunBothSingleL utComm3Kret 62 (Dyad.sixteenth, Dyad.eighth, Dyad.quarter, Dyad.half) =
      (some (true, 3, (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩)),
       some (true, 3, (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 1⟩)))) :=
  ⟨⟨betaFreeBridge_exactShift, nativeBetaBridge_exactShift⟩,
   fun br hBr _ uid vid hW hB hPW hL hS u v em hfu hfv hfm hut hvt =>
     theorem_stepOpNet_beta_preserves_p0_beta_floor_and_l1_floor br hBr hW hB hPW hL uid vid hS u v em hfu hfv hfm hut hvt,
   theorem_translateOpNet_fullHalfBarrierInv,
   fun br _ hW hT hP hCT sc hNB =>
     theorem_runOpSched_nonBeta8_closes_all_dl_dup_comm br hW hT hP hCT sc hNB,
   ⟨fun br hBr _ hW hT hP C uid vid hLin u v em hfu hfv hfm hut hvt =>
      theorem_stepOpNet_linearGeOneBeta_preserves_contextTyping br hBr hW hT hP C uid vid hLin u v em hfu hfv hfm hut hvt,
    theorem_obsNet1_and_obsNet2_ruled_out.1, theorem_obsNet1_and_obsNet2_ruled_out.2⟩,
   theorem_singleLamOpBridge60D_universal_H1,
   ⟨theorem_H1_and_a0Pos_implies_interior_fixed_germ_capture,
    theorem_utEqExpH2_comm3_fixed_germ_instance.2.2.2⟩,
   ⟨theorem_kernel_cert_utP0Contract_refutes_P0_w1_ge_one.2.2,
    theorem_kernel_cert_utM1_dl1_vs_dl1_comm.2.2,
    theorem_kernel_cert_utComm3Kret_H1.2.2⟩⟩

end S8S10.FanIntervalDisjointAndH1Operational60D


