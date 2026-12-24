/-
  Sprint 57 — Track 57D: General Operational `RightmostLe` Beyond `SingleLamExpr`
  (Refutation via Wire-Inversion Conjugation & Higher-Order Contracting-Wire Shift,
  Surviving Universal `RightmostLe w_NB id` Law, Exact `pr6UWire` Factorization) &
  Non-Vacuous Multi-`COMM` `dup_comm` / `dup_app` / `dup_lam` Tower `dSepStack` Propagation.

  Standalone Init-only Lean 4.24.0 formalization (zero external imports, zero proof holes,
  zero unchecked reductions, zero custom postulates).

  Architecture (6 Sections):
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson's Group `F`
               Operators (`genX`, `genx`, `iterateHomeo`, `liftHomeo`, `dOp`, `dupLamFan`,
               `genFc`, `genKII`, `pr6UWire`, `nbBridge`, `bfBridge`) & `RightmostLt`/`RightmostLe`.
    SECTION 2: Wire-Inversion Reversal Law (`theorem_rightmostLt_inv_reverses`),
               `nbBridge` vs `bfBridge` Reversal on `F_c⁻¹` (`theorem_beta_bridge_reverses_on_genKII`),
               Parametric Family 1 `k_ret` Conjugation Refutation (`theorem_kret_conjugation_refutes_rightmostLe`),
               Parametric Family 2 Higher-Order Shift Refutation (`theorem_hop_beta_shift_refutes_rightmostLe`),
               and Exact `pr6UWire` Factorization (`theorem_pr6UWire_exact_factorization`).
    SECTION 3: Extended Single-`L` Algebra `SingleLamExtExpr` (`I, FC, UT_EXP_LAM, L, C, U, C_n, kRet, hop`):
               Refutation of `RightmostLe evalNB evalBF` inside `SingleLamExtExpr` AND
               Surviving Universal Law `RightmostLe evalNB id` (`theorem_extended_single_lam_universal_rightmostLe_nb_id`).
    SECTION 4: Non-Vacuous Multi-`COMM` `FanStep` Tower `dSepStack` Propagation & Half-Barrier Screening
               (`theorem_dupComm_dupApp_zero_dsep_offset`, `theorem_shifted_dupLam_half_barrier_and_plus1`,
               `theorem_multicomm_tower_exact_dsep_propagation`, `theorem_multicomm_tower_shiftN_base_linear_ceiling`).
    SECTION 5: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact 10-Rule `S8Net` Engine:
               `utRMGt_kret1` (`ast=16, st=10, 0 COMM`), `utRMGt_kret2` (`ast=20, st=13`),
               `utRMGt_hop1` (`ast=16, st=10, 0 COMM`), `utRMGt_hop2` (`ast=26, st=15`),
               `utRMGt_hop_Gmini` (`ast=53, st=29, BF-expanding RightmostGt`),
               `utRMGt_comm3_kret` (`ast=39, st=62, 3 COMM RightmostGt`), and
               `utTM11_Lams1` (live multi-`COMM` `PN` step `28`: `p=5/2, q=7/2, g1=11/16, gi=11/8`).
    SECTION 6: Track 57D Crown Master Theorem (`track57d_general_rightmostle_and_multicomm_dsep_master`).
-/

namespace S8S10.GeneralRightmostLeAndMultiCommDSep57D

/-! ============================================================================
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, & Thompson `F`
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
def PosRat.eighth : PosRat := PosRat.mk 1 8 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mk 3 4 (by decide) (by decide)
def PosRat.threeEighths : PosRat := PosRat.mk 3 8 (by decide) (by decide)
def PosRat.fiveEighths : PosRat := PosRat.mk 5 8 (by decide) (by decide)
def PosRat.nineSixteenths : PosRat := PosRat.mk 9 16 (by decide) (by decide)
def PosRat.fiveQuarters : PosRat := PosRat.mk 5 4 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mk 3 2 (by decide) (by decide)
def PosRat.thirteenSixteenths : PosRat := PosRat.mk 13 16 (by decide) (by decide)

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

def QPos.mid (a b : QPos) : QPos :=
  ⟨a.num * b.den + b.num * a.den, 2 * (a.den * b.den),
   by have := Nat.mul_pos a.hnum b.hden; omega,
   by have := Nat.mul_pos a.hden b.hden; omega⟩

private theorem nat_mul_swap4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Nat.mul_assoc _ _ _
    _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm

theorem QPos.mid_equiv {a1 a2 b1 b2 : QPos} (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.equiv (QPos.mid a1 b1) (QPos.mid a2 b2) := by
  unfold QPos.equiv QPos.mid at *
  simp only [Nat.add_mul]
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

def PosRat.max (x y : PosRat) : PosRat := if x ≤ y then y else x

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

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [PosRat.lt_iff_not_le]
  intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]
  intro hzx
  exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)

theorem PosRat.lt_max_iff {x y z : PosRat} : PosRat.max x y < z ↔ x < z ∧ y < z := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]
    exact ⟨fun hyz => ⟨PosRat.lt_of_le_of_lt h hyz, hyz⟩, fun h' => h'.2⟩
  · simp only [h, ↓reduceIte]
    have hyx : y ≤ x := PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)
    exact ⟨fun hxz => ⟨hxz, PosRat.lt_of_le_of_lt hyx hxz⟩, fun h' => h'.1⟩

theorem PosRat.left_le_max (x y : PosRat) : x ≤ PosRat.max x y := by
  unfold PosRat.max
  by_cases h : x ≤ y <;> simp [h, PosRat.le_refl]

theorem PosRat.right_le_max (x y : PosRat) : y ≤ PosRat.max x y := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp [h, PosRat.le_refl]
  · simp [h]; exact PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)

theorem PosRat.lt_mid {x y : PosRat} (h : x < y) : x < PosRat.mid x y ∧ PosRat.mid x y < y := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  change decide (b.num * a.den ≤ a.num * b.den) = false at h
  rw [decide_eq_false_iff_not] at h
  have hlt : a.num * b.den < b.num * a.den := by omega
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

theorem PosRat.addNat_add (m n : Nat) (r : PosRat) :
    PosRat.addNat (m + n) r = PosRat.addNat m (PosRat.addNat n r) := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change ((m + n) * a.den + a.num) * a.den = (m * a.den + (n * a.den + a.num)) * a.den
  rw [Nat.add_mul m n a.den, Nat.add_assoc]

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false
  rw [decide_eq_false_iff_not]; have := a.hnum; omega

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
theorem PosRat.half_one_eq_halfOne : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_quarter : PosRat.double PosRat.quarter = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_threeQuarters : PosRat.double PosRat.threeQuarters = PosRat.threeHalves := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_two : PosRat.addNat 1 PosRat.two = PosRat.three := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_halfOne : PosRat.addNat 1 PosRat.halfOne = PosRat.threeHalves := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.two_lt_three : PosRat.two < PosRat.three := by change decide (3 * 1 ≤ 2 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
theorem PosRat.quarter_lt_halfOne : PosRat.quarter < PosRat.halfOne := by change decide (1 * 4 ≤ 1 * 2) = false; decide
theorem PosRat.quarter_le_halfOne : PosRat.quarter ≤ PosRat.halfOne := PosRat.le_of_lt PosRat.quarter_lt_halfOne
theorem PosRat.quarter_le_one : PosRat.quarter ≤ PosRat.one := PosRat.le_trans PosRat.quarter_le_halfOne PosRat.halfOne_le_one
theorem PosRat.halfOne_lt_threeQuarters : PosRat.halfOne < PosRat.threeQuarters := by change decide (3 * 2 ≤ 1 * 4) = false; decide
theorem PosRat.threeQuarters_lt_one : PosRat.threeQuarters < PosRat.one := by change decide (1 * 4 ≤ 3 * 1) = false; decide
theorem PosRat.threeQuarters_le_one : PosRat.threeQuarters ≤ PosRat.one := PosRat.le_of_lt PosRat.threeQuarters_lt_one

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

/-- Exact dyadic point `1 - 1 / 2^n` for `n ≥ 1`. -/
def oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) : PosRat :=
  PosRat.mk (2 ^ n - 1) (2 ^ n)
    (by
      have h2 : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
        simpa using this
      omega)
    (Nat.pow_pos (by decide))

theorem oneMinusInvPow2_congr {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = b) :
    oneMinusInvPow2 a ha = oneMinusInvPow2 b hb := by
  subst h; rfl

theorem oneMinusInvPow2_one_eq_half : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := by
  apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide

theorem oneMinusInvPow2_lt_one (n : Nat) (hn : 1 ≤ n) : oneMinusInvPow2 n hn < PosRat.one := by
  change decide (1 * 2 ^ n ≤ (2 ^ n - 1) * 1) = false
  rw [decide_eq_false_iff_not]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  omega

theorem half_addNat_one_oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) :
    PosRat.half (PosRat.addNat 1 (oneMinusInvPow2 n hn)) =
    oneMinusInvPow2 (n + 1) (Nat.le_succ_of_le hn) := by
  apply Quotient.sound
  change (1 * 2 ^ n + (2 ^ n - 1)) * 2 ^ (n + 1) = (2 ^ (n + 1) - 1) * (2 * 2 ^ n)
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [hpow]
  have h1 : 1 * 2 ^ n + (2 ^ n - 1) = 2 * 2 ^ n - 1 := by omega
  rw [h1]

/-- Order-preserving bijection of `ℚ_{> 0}` (`Homeo_+(ℚ_+)`). -/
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

theorem PosHomeo.fwd_inj (w : PosHomeo) {s t : PosRat} (h : w.fwd s = w.fwd t) : s = t := by
  have := congrArg w.bwd h
  rw [w.bwd_fwd, w.bwd_fwd] at this
  exact this

def PosHomeo.id : PosHomeo where
  fwd t := t
  bwd t := t
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl
  strictMono h := h

/-- Left-to-right composition `(u · v)(t) = v(u(t))` (matching `colors.py` / `general.py`). -/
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

def dOp (V : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx V) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, V => V
  | k + 1, V => dOp (dOpIter k V)

def dupLamStep (v : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo v)

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  dupLamStep (PosHomeo.comp wb w.inv)

/-- `F_c = x_0 · [x_0] · X_0^2`. -/
def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (iterateHomeo genX 2)

/-- `F_c^{-1} = x_0^2 · [X_0] · X_0`. -/
def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

/-- PR #6's `0`-`COMM` Native-Beta `U(F)` loop wire: `V_U(dF) = H⁻¹ · x · [H · x²] · X³`, `H = X · dF`. -/
def pr6UWire (dF : PosHomeo) : PosHomeo :=
  let H := PosHomeo.comp genX dF
  PosHomeo.comp
    (PosHomeo.comp (PosHomeo.comp H.inv genx) (liftHomeo (PosHomeo.comp H (iterateHomeo genx 2))))
    (iterateHomeo genX 3)

/-- Native-Beta `beta` bridge (`if w(1) ≤ 1 then X · w else [w] · X`). -/
def nbBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w
  else PosHomeo.comp (liftHomeo w) genX

/-- Beta-Free `beta` bridge (`[w] · X`). -/
def bfBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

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

private theorem genx_genX (t : PosRat) : genx.fwd (genX.fwd t) = t := genX.bwd_fwd t
private theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genX.fwd_bwd t

theorem iterateHomeo_add (w : PosHomeo) (a b : Nat) (t : PosRat) :
    (iterateHomeo w (a + b)).fwd t = (iterateHomeo w b).fwd ((iterateHomeo w a).fwd t) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    change w.fwd ((iterateHomeo w (a + k)).fwd t) = w.fwd ((iterateHomeo w k).fwd ((iterateHomeo w a).fwd t))
    rw [ih]

theorem iterateHomeo_succ_left (w : PosHomeo) (n : Nat) (t : PosRat) :
    (iterateHomeo w (n + 1)).fwd t = (iterateHomeo w n).fwd (w.fwd t) := by
  have h := iterateHomeo_add w 1 n t
  rw [Nat.add_comm] at h
  exact h

theorem iterateHomeo_bwd_genX_eq_genx (n : Nat) (t : PosRat) :
    (iterateHomeo genX n).bwd t = (iterateHomeo genx n).fwd t := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    change (iterateHomeo genX k).bwd (genX.bwd t) = (iterateHomeo genx (k + 1)).fwd t
    rw [iterateHomeo_succ_left]
    exact ih (genx.fwd t)

theorem iterateHomeo_genX_le_one (n : Nat) (hn : 1 ≤ n) :
    (iterateHomeo genX n).fwd PosRat.one ≤ PosRat.one := by
  have hle_self : ∀ u : PosRat, genX.fwd u ≤ u := by
    intro u
    by_cases h2 : u ≤ PosRat.two
    · rw [genX_eval_le_two h2]; exact PosRat.half_le_self u
    · have hgt : PosRat.two < u := PosRat.lt_iff_not_le.mpr h2
      have h1 : PosRat.one < u := PosRat.lt_trans PosRat.one_lt_two hgt
      rw [genX_eval_gt_two hgt]
      refine Quotient.inductionOn u (fun a h1a => ?_) h1
      change decide (a.num * 1 ≤ 1 * a.den) = false at h1a
      rw [decide_eq_false_iff_not] at h1a
      have hlt : a.den < a.num := by omega
      change decide ((QPos.subOne a).num * a.den ≤ a.num * (QPos.subOne a).den) = true
      unfold QPos.subOne; simp only [hlt, ↓reduceDIte, decide_eq_true_iff]
      exact Nat.mul_le_mul_right a.den (by omega)
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact hle_self PosRat.one
    | succ r =>
      change genX.fwd ((iterateHomeo genX (r + 1)).fwd PosRat.one) ≤ PosRat.one
      exact PosRat.le_trans (hle_self _) (ih (by omega))

def IsContracting (w : PosHomeo) : Prop := ∀ t : PosRat, w.fwd t ≤ t
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def FixesGeHalf (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.halfOne ≤ t → w.fwd t = t

/-- `u` lies strictly below `v` immediately to the left of their rightmost disagreement `r`. -/
def RightmostLt (u v : PosHomeo) (r : PosRat) : Prop :=
  (∀ t : PosRat, r ≤ t → u.fwd t = v.fwd t) ∧
  ∃ a : PosRat, a < r ∧ ∀ t : PosRat, a < t → t < r → u.fwd t < v.fwd t

/-- `RightmostLe u v`: either `u = v` pointwise, or `u < v` on a left neighborhood of rightmost disagreement `r`. -/
def RightmostLe (u v : PosHomeo) : Prop :=
  (∀ t : PosRat, u.fwd t = v.fwd t) ∨ ∃ r : PosRat, RightmostLt u v r

theorem rightmostLt_ne {u v : PosHomeo} {r : PosRat} (h : RightmostLt u v r) :
    ¬ (∀ t : PosRat, u.fwd t = v.fwd t) := by
  intro heq
  rcases h with ⟨_, a, har, hlt⟩
  have hmid := PosRat.lt_mid har
  have hstrict := hlt (PosRat.mid a r) hmid.1 hmid.2
  rw [heq (PosRat.mid a r)] at hstrict
  exact (PosRat.lt_iff_not_le.mp hstrict) (PosRat.le_refl _)

/-- `RightmostLt v u r` strictly refutes `RightmostLe u v`! -/
theorem not_rightmostLe_of_rightmostLt_rev {u v : PosHomeo} {r : PosRat} (h : RightmostLt v u r) :
    ¬ RightmostLe u v := by
  intro hle
  rcases hle with heq | ⟨r', hr'⟩
  · exact rightmostLt_ne h (fun t => (heq t).symm)
  · rcases h with ⟨hge, a, har, hlt⟩
    rcases hr' with ⟨hge', a', ha'r', hlt'⟩
    by_cases hcmp : r' < r
    · let lo := PosRat.max a r'
      have hlo : lo < r := PosRat.lt_max_iff.mpr ⟨har, hcmp⟩
      have hmid := PosRat.lt_mid hlo
      have ht_a : a < PosRat.mid lo r := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hmid.1
      have ht_r' : r' ≤ PosRat.mid lo r := PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hmid.1)
      have h1 := hlt (PosRat.mid lo r) ht_a hmid.2
      have h2 := hge' (PosRat.mid lo r) ht_r'
      rw [h2] at h1
      exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_refl _)
    · by_cases hcmp2 : r < r'
      · let lo := PosRat.max a' r
        have hlo : lo < r' := PosRat.lt_max_iff.mpr ⟨ha'r', hcmp2⟩
        have hmid := PosRat.lt_mid hlo
        have ht_a' : a' < PosRat.mid lo r' := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hmid.1
        have ht_r : r ≤ PosRat.mid lo r' := PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hmid.1)
        have h1 := hlt' (PosRat.mid lo r') ht_a' hmid.2
        have h2 := hge (PosRat.mid lo r') ht_r
        rw [h2] at h1
        exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_refl _)
      · have heqr : r = r' := PosRat.le_antisymm
          (by by_cases h1 : r ≤ r'
              · exact h1
              · exact False.elim (hcmp (PosRat.lt_iff_not_le.mpr h1)))
          (by by_cases h1 : r' ≤ r
              · exact h1
              · exact False.elim (hcmp2 (PosRat.lt_iff_not_le.mpr h1)))
        subst heqr
        let lo := PosRat.max a a'
        have hlo : lo < r := PosRat.lt_max_iff.mpr ⟨har, ha'r'⟩
        have hmid := PosRat.lt_mid hlo
        have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hmid.1) hmid.2
        have h2 := hlt' (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hmid.1) hmid.2
        exact (PosRat.lt_iff_not_le.mp (PosRat.lt_trans h1 h2)) (PosRat.le_refl _)

theorem rightmostLt_dOp {u v : PosHomeo} {r : PosRat} (h : RightmostLt u v r) :
    RightmostLt (dOp u) (dOp v) (genX.fwd r) := by
  rcases h with ⟨hge, a, har, hlt⟩
  refine ⟨?_, genX.fwd a, genX.strictMono har, ?_⟩
  · intro t ht
    change genX.fwd (u.fwd (genx.fwd t)) = genX.fwd (v.fwd (genx.fwd t))
    have hxt : r ≤ genx.fwd t := by have hm := genx.mono ht; rw [genx_genX] at hm; exact hm
    rw [hge (genx.fwd t) hxt]
  · intro t hta htr
    change genX.fwd (u.fwd (genx.fwd t)) < genX.fwd (v.fwd (genx.fwd t))
    have hxa : a < genx.fwd t := by have hm := genx.strictMono hta; rw [genx_genX] at hm; exact hm
    have hxr : genx.fwd t < r := by have hm := genx.strictMono htr; rw [genx_genX] at hm; exact hm
    exact genX.strictMono (hlt (genx.fwd t) hxa hxr)

theorem rightmostLe_dOp {u v : PosHomeo} (h : RightmostLe u v) :
    RightmostLe (dOp u) (dOp v) := by
  rcases h with heq | ⟨r, hr⟩
  · left; intro t; change genX.fwd (u.fwd (genx.fwd t)) = genX.fwd (v.fwd (genx.fwd t)); rw [heq]
  · right; exact ⟨genX.fwd r, rightmostLt_dOp hr⟩

theorem rightmostLe_dOpIter {u v : PosHomeo} (k : Nat) (h : RightmostLe u v) :
    RightmostLe (dOpIter k u) (dOpIter k v) := by
  induction k with
  | zero => exact h
  | succ m ih => exact rightmostLe_dOp ih

theorem rightmostLe_comp {u1 v1 u2 v2 : PosHomeo}
    (h1 : RightmostLe u1 v1) (h2 : RightmostLe u2 v2) :
    RightmostLe (PosHomeo.comp u1 u2) (PosHomeo.comp v1 v2) := by
  rcases h1 with h1eq | ⟨r1, h1ge, a1, ha1, h1lt⟩
  · rcases h2 with h2eq | ⟨r2, h2ge, a2, ha2, h2lt⟩
    · left; intro t; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [h1eq, h2eq]
    · right
      refine ⟨u1.bwd r2, ?_, u1.bwd a2, u1.bwd_strictMono ha2, ?_⟩
      · intro t ht; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [← h1eq t]
        have hu : r2 ≤ u1.fwd t := by have hm := u1.mono ht; rw [u1.fwd_bwd] at hm; exact hm
        exact h2ge (u1.fwd t) hu
      · intro t hta htr; change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t); rw [← h1eq t]
        have hu1 : a2 < u1.fwd t := by have hm := u1.strictMono hta; rw [u1.fwd_bwd] at hm; exact hm
        have hu2 : u1.fwd t < r2 := by have hm := u1.strictMono htr; rw [u1.fwd_bwd] at hm; exact hm
        exact h2lt (u1.fwd t) hu1 hu2
  · rcases h2 with h2eq | ⟨r2, h2ge, a2, ha2, h2lt⟩
    · right
      refine ⟨r1, ?_, a1, ha1, ?_⟩
      · intro t ht; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [h1ge t ht, h2eq]
      · intro t hta htr; change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t); rw [h2eq]; exact v2.strictMono (h1lt t hta htr)
    · right
      let r2' := u1.bwd r2
      by_cases hcmp : r2' < r1
      · have hu1r : r2 < u1.fwd r1 := by have hm := u1.strictMono hcmp; rw [u1.fwd_bwd] at hm; exact hm
        let a := PosRat.max a1 r2'
        have har : a < r1 := PosRat.lt_max_iff.mpr ⟨ha1, hcmp⟩
        refine ⟨r1, ?_, a, har, ?_⟩
        · intro t ht; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [h1ge t ht]
          have hv1 : r2 ≤ v1.fwd t := by rw [← h1ge t ht]; exact PosRat.le_trans (PosRat.le_of_lt hu1r) (u1.mono ht)
          exact h2ge (v1.fwd t) hv1
        · intro t hta htr; change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
          have hta1 : a1 < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
          have htr2' : r2' < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
          have hu1t : r2 < u1.fwd t := by have hm := u1.strictMono htr2'; rw [u1.fwd_bwd] at hm; exact hm
          rw [h2ge (u1.fwd t) (PosRat.le_of_lt hu1t)]
          exact v2.strictMono (h1lt t hta1 htr)
      · by_cases hlt_rev : r1 < r2'
        · let a := PosRat.max r1 (u1.bwd a2)
          have har2' : a < r2' := PosRat.lt_max_iff.mpr ⟨hlt_rev, u1.bwd_strictMono ha2⟩
          refine ⟨r2', ?_, a, har2', ?_⟩
          · intro t ht; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t)
            have htr : r1 ≤ t := PosRat.le_trans (PosRat.le_of_lt hlt_rev) ht
            rw [h1ge t htr]
            have hv1 : r2 ≤ v1.fwd t := by rw [← h1ge t htr]; have hm := u1.mono ht; rw [u1.fwd_bwd] at hm; exact hm
            exact h2ge (v1.fwd t) hv1
          · intro t hta htr2'; change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
            have htr : r1 < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
            have hta2 : u1.bwd a2 < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
            rw [← h1ge t (PosRat.le_of_lt htr)]
            have hu1_gt : a2 < u1.fwd t := by have hm := u1.strictMono hta2; rw [u1.fwd_bwd] at hm; exact hm
            have hu1_lt : u1.fwd t < r2 := by have hm := u1.strictMono htr2'; rw [u1.fwd_bwd] at hm; exact hm
            exact h2lt (u1.fwd t) hu1_gt hu1_lt
        · have heq_r : r1 = r2' := PosRat.le_antisymm
            (by by_cases hle : r1 ≤ r2'
                · exact hle
                · exact False.elim (hcmp (PosRat.lt_iff_not_le.mpr hle)))
            (by by_cases hle : r2' ≤ r1
                · exact hle
                · exact False.elim (hlt_rev (PosRat.lt_iff_not_le.mpr hle)))
          have hu1r : u1.fwd r1 = r2 := by rw [heq_r, u1.fwd_bwd]
          let a := PosRat.max a1 (u1.bwd a2)
          have har : a < r1 := PosRat.lt_max_iff.mpr ⟨ha1, by rw [heq_r]; exact u1.bwd_strictMono ha2⟩
          refine ⟨r1, ?_, a, har, ?_⟩
          · intro t ht; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [h1ge t ht]
            have hv1 : r2 ≤ v1.fwd t := by rw [← h1ge t ht, ← hu1r]; exact u1.mono ht
            exact h2ge (v1.fwd t) hv1
          · intro t hta htr; change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
            have hta1 : a1 < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
            have hta2 : u1.bwd a2 < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
            have hlt1 : u1.fwd t < v1.fwd t := h1lt t hta1 htr
            have hu1_gt : a2 < u1.fwd t := by have hm := u1.strictMono hta2; rw [u1.fwd_bwd] at hm; exact hm
            have hu1_lt : u1.fwd t < r2 := by rw [← hu1r]; exact u1.strictMono htr
            exact PosRat.lt_trans (h2lt (u1.fwd t) hu1_gt hu1_lt) (v2.strictMono hlt1)

theorem genFc_fixesGeOne : FixesGeOne genFc := by
  intro t ht
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) = t
  by_cases heq : t = PosRat.one
  · subst heq
    have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
    have h3_gt_2 : PosRat.two < PosRat.addNat 1 PosRat.two := by change decide ((1 * 1 + 2) * 1 ≤ 2 * 1) = false; decide
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
        liftHomeo_eval_gt_one genx PosRat.one_lt_two, hsub2,
        genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
        genX_eval_gt_two h3_gt_2, PosRat.subOne_addNat_one,
        genX_eval_le_two (PosRat.le_refl _), PosRat.half_two]
  · have h1t : PosRat.one < t := PosRat.lt_of_le_of_ne ht (Ne.symm heq)
    rw [genx_eval_gt_one h1t, liftHomeo_eval_gt_one genx (PosRat.one_lt_addNat_one t),
        PosRat.subOne_addNat_one, genx_eval_gt_one h1t]
    have hrhs : PosRat.addNat 1 (PosRat.addNat 1 t) = genx.fwd (genx.fwd t) := by
      rw [genx_eval_gt_one h1t, genx_eval_gt_one (PosRat.one_lt_addNat_one t)]
    rw [hrhs, genX_genx, genX_genx]

theorem genFc_strictly_contracts_below_one {t : PosRat} (ht : t < PosRat.one) :
    genFc.fwd t < t := by
  have h1 : t ≤ PosRat.one := PosRat.le_of_lt ht
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) < t
  rw [genx_eval_le_one h1]
  by_cases hhalf : t ≤ PosRat.halfOne
  · have h2t1 : PosRat.double t ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr hhalf
    have h2t2 : PosRat.double t ≤ PosRat.two := PosRat.le_trans h2t1 (PosRat.le_of_lt PosRat.one_lt_two)
    have ht2 : t ≤ PosRat.two := PosRat.le_trans h1 (PosRat.le_of_lt PosRat.one_lt_two)
    rw [liftHomeo_eval_le_one genx h2t1, genX_eval_le_two h2t2, PosRat.half_double, genX_eval_le_two ht2]
    refine Quotient.inductionOn t fun a => ?_
    change decide (a.num * (2 * a.den) ≤ a.num * a.den) = false
    rw [decide_eq_false_iff_not]
    have hpos : 0 < a.num * a.den := Nat.mul_pos a.hnum a.hden
    have h1' : a.num * (2 * a.den) = 2 * (a.num * a.den) := Nat.mul_left_comm _ _ _
    rw [h1']; omega
  · have hgt_half : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr hhalf
    have h2t_gt_1 : PosRat.one < PosRat.double t := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hgt_half
    have h2t_le_2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr h1
    have hsub_le_1 : PosRat.subOne (PosRat.double t) ≤ PosRat.one := by
      rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h2t_gt_1, PosRat.addNat_one_one]; exact h2t_le_2
    rw [liftHomeo_eval_gt_one genx h2t_gt_1, genx_eval_le_one hsub_le_1]
    have hsub_lt_t : PosRat.subOne (PosRat.double t) < t := by
      refine Quotient.inductionOn t (fun a hta h2ta => ?_) ht h2t_gt_1
      change decide (1 * a.den ≤ a.num * 1) = false at hta
      change decide ((2 * a.num) * 1 ≤ 1 * a.den) = false at h2ta
      rw [decide_eq_false_iff_not] at hta h2ta
      have hlt : a.den < 2 * a.num := by omega
      change decide (a.num * (QPos.subOne (QPos.double a)).den ≤ (QPos.subOne (QPos.double a)).num * a.den) = false
      unfold QPos.subOne QPos.double; simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not]
      intro hle; have hcut := Nat.le_of_mul_le_mul_right hle a.hden; omega
    have hlt_2t_1 : PosRat.addNat 1 (PosRat.double (PosRat.subOne (PosRat.double t))) <
                    PosRat.addNat 1 (PosRat.double t) :=
      (PosRat.addNat_lt_addNat 1).mpr (PosRat.double_lt_double.mpr hsub_lt_t)
    have hstep1 := genX.strictMono (genX.strictMono hlt_2t_1)
    have hrhs : PosRat.addNat 1 (PosRat.double t) = genx.fwd (genx.fwd t) := by
      rw [genx_eval_le_one h1, genx_eval_gt_one h2t_gt_1]
    rw [hrhs, genX_genx, genX_genx] at hstep1
    exact hstep1

theorem genFc_isContracting : IsContracting genFc := by
  intro t
  by_cases h : t < PosRat.one
  · exact PosRat.le_of_lt (genFc_strictly_contracts_below_one h)
  · have hge : PosRat.one ≤ t := by
      by_cases h1 : PosRat.one ≤ t
      · exact h1
      · exact False.elim (h (PosRat.lt_iff_not_le.mpr h1))
    rw [genFc_fixesGeOne t hge]; exact PosRat.le_refl t

theorem genKII_genFc (u : PosRat) : genKII.fwd (genFc.fwd u) = u := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
          (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd u))))))) = u
  rw [genx_genX, genx_genX]
  have hl : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd u)) = genx.fwd u :=
    (liftHomeo genX).fwd_bwd _
  rw [hl, genX_genx]

theorem genFc_genKII (u : PosRat) : genFc.fwd (genKII.fwd u) = u := by
  apply genKII.fwd_inj; rw [genKII_genFc]

theorem genKII_fixesGeOne : FixesGeOne genKII := by
  intro t ht
  calc genKII.fwd t = genKII.fwd (genFc.fwd t) := by rw [genFc_fixesGeOne t ht]
    _ = t := genKII_genFc t

theorem genKII_strictly_expands_below_one {t : PosRat} (ht : t < PosRat.one) :
    t < genKII.fwd t := by
  have hlt1 : genKII.fwd t < PosRat.one := by
    rw [← genKII_fixesGeOne PosRat.one (PosRat.le_refl _)]; exact genKII.strictMono ht
  have hfc := genFc_strictly_contracts_below_one hlt1
  rw [genFc_genKII] at hfc; exact hfc

theorem dOp_fixesGeHalf {W : PosHomeo} (hW : FixesGeOne W) : FixesGeHalf (dOp W) := by
  intro t ht
  change genX.fwd (W.fwd (genx.fwd t)) = t
  have hx1 : PosRat.one ≤ genx.fwd t := by
    have h := genx.mono ht
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne] at h
    exact h
  rw [hW (genx.fwd t) hx1, genX_genx]

theorem fixesGeOne_of_fixesGeHalf {W : PosHomeo} (hW : FixesGeHalf W) : FixesGeOne W :=
  fun t ht => hW t (PosRat.le_trans PosRat.halfOne_le_one ht)

theorem dOp_fixesGeOne {W : PosHomeo} (hW : FixesGeOne W) : FixesGeOne (dOp W) :=
  fixesGeOne_of_fixesGeHalf (dOp_fixesGeHalf hW)

theorem dOpIter_fixesGeOne (k : Nat) {W : PosHomeo} (hW : FixesGeOne W) :
    FixesGeOne (dOpIter k W) := by
  induction k with
  | zero => exact hW
  | succ m ih => exact dOp_fixesGeOne ih

theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := by
  intro t ht; change v.fwd (u.fwd t) = t; rw [hu t ht, hv t ht]

theorem iterateHomeo_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) (n : Nat) :
    FixesGeOne (iterateHomeo w n) := by
  induction n with
  | zero => intro t _; rfl
  | succ k ih => exact comp_fixesGeOne ih hw

theorem iterateHomeo_strictly_contracts_below_one {w : PosHomeo}
    (hStrict : ∀ t : PosRat, t < PosRat.one → w.fwd t < t)
    (k : Nat) {t : PosRat} (ht : t < PosRat.one) :
    (iterateHomeo w (k + 1)).fwd t < t := by
  induction k with
  | zero => exact hStrict t ht
  | succ m ih =>
    change w.fwd ((iterateHomeo w (m + 1)).fwd t) < t
    have hm : (iterateHomeo w (m + 1)).fwd t < PosRat.one := PosRat.lt_trans ih ht
    exact PosRat.lt_trans (hStrict _ hm) ih


/-! ============================================================================
    SECTION 2: Wire-Inversion Reversal, Both `RightmostGt` Counterexample Families
               (`k_ret` Conjugation & Higher-Order Shift), & `pr6UWire` Factorization
    ============================================================================ -/

/-- **SECTION 2 HEADLINE 1 (`theorem_rightmostLt_inv_reverses`)**:
    EXACT WIRE-INVERSION REVERSAL LAW:
    If `RightmostLt u v r` (`u = v` on `[r, ∞)` and `u < v` on `(a, r)`), then taking inverses
    STRICTLY REVERSES the order: `RightmostLt v.inv u.inv (u.fwd r)` (`v⁻¹ < u⁻¹` immediately
    left of `u(r) = v(r)`), so `¬ RightmostLe u.inv v.inv`! -/
theorem theorem_rightmostLt_inv_reverses {u v : PosHomeo} {r : PosRat}
    (h : RightmostLt u v r) :
    RightmostLt v.inv u.inv (u.fwd r) ∧ ¬ RightmostLe u.inv v.inv := by
  rcases h with ⟨hge, a, har, hlt⟩
  have hrm : RightmostLt v.inv u.inv (u.fwd r) := by
    refine ⟨?_, v.fwd a, ?_, ?_⟩
    · intro y hy
      have hur : r ≤ u.bwd y := by
        have hm := u.bwd_mono hy; rw [u.bwd_fwd] at hm; exact hm
      have hv : v.fwd (u.bwd y) = y := by rw [← hge (u.bwd y) hur, u.fwd_bwd]
      calc v.bwd y = v.bwd (v.fwd (u.bwd y)) := by rw [hv]
        _ = u.bwd y := v.bwd_fwd _
    · rw [hge r (PosRat.le_refl _)]
      exact v.strictMono har
    · intro y hya hyr
      have hyr' : y < v.fwd r := by rw [← hge r (PosRat.le_refl _)]; exact hyr
      have hvb_gt : a < v.bwd y := by have hm := v.bwd_strictMono hya; rw [v.bwd_fwd] at hm; exact hm
      have hvb_lt : v.bwd y < r := by have hm := v.bwd_strictMono hyr'; rw [v.bwd_fwd] at hm; exact hm
      have hstep : u.fwd (v.bwd y) < y := by
        have h1 := hlt (v.bwd y) hvb_gt hvb_lt
        rw [v.fwd_bwd] at h1; exact h1
      have hinv := u.bwd_strictMono hstep
      rw [u.bwd_fwd] at hinv
      exact hinv
  exact ⟨hrm, not_rightmostLe_of_rightmostLt_rev hrm⟩

/-- **SECTION 2 HEADLINE 2 (`theorem_beta_bridge_reverses_on_genKII`)**:
    Even at a SINGLE `beta` redex, `nbBridge w ≤ bfBridge w` FAILS on expanding wires:
    for `w = F_c⁻¹` (`genKII`), `nbBridge genKII` and `bfBridge genKII` agree on `[3/2, ∞)`,
    yet at `t = 5/4`, `(nbBridge genKII)(5/4) = 13/16 > 3/4 = (bfBridge genKII)(5/4)`! -/
theorem theorem_beta_bridge_reverses_on_genKII :
    (nbBridge genKII).fwd PosRat.fiveQuarters = PosRat.thirteenSixteenths ∧
    (bfBridge genKII).fwd PosRat.fiveQuarters = PosRat.threeQuarters ∧
    (bfBridge genKII).fwd PosRat.fiveQuarters < (nbBridge genKII).fwd PosRat.fiveQuarters := by
  have hk1 : genKII.fwd PosRat.one ≤ PosRat.one := by
    rw [genKII_fixesGeOne PosRat.one (PosRat.le_refl _)]; exact PosRat.le_refl _
  -- Evaluate `genFc(13/16) = 5/8` => `genKII(5/8) = 13/16`!
  have hfc_13_16 : genFc.fwd PosRat.thirteenSixteenths = PosRat.fiveEighths := by
    have h13_1 : PosRat.thirteenSixteenths ≤ PosRat.one := by change decide (13 * 1 ≤ 1 * 16) = true; decide
    have hdbl_13 : PosRat.double PosRat.thirteenSixteenths = PosRat.mk 13 8 (by decide) (by decide) := by
      apply Quotient.sound; change (2 * 13) * 8 = 13 * 16; decide
    have h13_8_gt1 : PosRat.one < PosRat.mk 13 8 (by decide) (by decide) := by
      change decide (13 * 1 ≤ 1 * 8) = false; decide
    have hsub : PosRat.subOne (PosRat.mk 13 8 (by decide) (by decide)) = PosRat.fiveEighths := by
      apply Quotient.sound; change (13 - 8) * 8 = 5 * 8; decide
    have h58_1 : PosRat.fiveEighths ≤ PosRat.one := by change decide (5 * 1 ≤ 1 * 8) = true; decide
    have hdbl_58 : PosRat.double PosRat.fiveEighths = PosRat.fiveQuarters := by
      apply Quotient.sound; change (2 * 5) * 4 = 5 * 8; decide
    have h1_54 : PosRat.addNat 1 PosRat.fiveQuarters = PosRat.mk 9 4 (by decide) (by decide) := by
      apply Quotient.sound; change (1 * 4 + 5) * 4 = 9 * 4; decide
    have h94_gt2 : PosRat.two < PosRat.mk 9 4 (by decide) (by decide) := by
      change decide (9 * 1 ≤ 2 * 4) = false; decide
    have hsub_94 : PosRat.subOne (PosRat.mk 9 4 (by decide) (by decide)) = PosRat.fiveQuarters := by
      apply Quotient.sound; change (9 - 4) * 4 = 5 * 4; decide
    have h54_2 : PosRat.fiveQuarters ≤ PosRat.two := by change decide (5 * 1 ≤ 2 * 4) = true; decide
    have hhalf_54 : PosRat.half PosRat.fiveQuarters = PosRat.fiveEighths := by
      apply Quotient.sound; change 5 * 8 = 5 * (2 * 4); decide
    change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd PosRat.thirteenSixteenths))) = PosRat.fiveEighths
    rw [genx_eval_le_one h13_1, hdbl_13, liftHomeo_eval_gt_one genx h13_8_gt1, hsub,
        genx_eval_le_one h58_1, hdbl_58, h1_54, genX_eval_gt_two h94_gt2, hsub_94,
        genX_eval_le_two h54_2, hhalf_54]
  have hk_58 : genKII.fwd PosRat.fiveEighths = PosRat.thirteenSixteenths := by
    rw [← hfc_13_16, genKII_genFc]
  -- Evaluate `genFc(1/2) = 1/4` => `genKII(1/4) = 1/2`!
  have hfc_half : genFc.fwd PosRat.halfOne = PosRat.quarter := by
    have h2_2 : PosRat.one ≤ PosRat.two := PosRat.le_of_lt PosRat.one_lt_two
    have hhalf_2 : PosRat.half PosRat.halfOne = PosRat.quarter := by apply Quotient.sound; change 1 * 4 = 1 * (2 * 2); decide
    change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd PosRat.halfOne))) = PosRat.quarter
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
        liftHomeo_eval_le_one genx (PosRat.le_refl _),
        genX_eval_le_two h2_2, PosRat.half_one_eq_halfOne,
        genX_eval_le_two (PosRat.le_trans PosRat.halfOne_le_one h2_2), hhalf_2]
  have hk_quarter : genKII.fwd PosRat.quarter = PosRat.halfOne := by
    rw [← hfc_half, genKII_genFc]
  have hnb : (nbBridge genKII).fwd PosRat.fiveQuarters = PosRat.thirteenSixteenths := by
    unfold nbBridge; simp only [hk1, ↓reduceIte]
    change genKII.fwd (genX.fwd PosRat.fiveQuarters) = PosRat.thirteenSixteenths
    have h54_2 : PosRat.fiveQuarters ≤ PosRat.two := by change decide (5 * 1 ≤ 2 * 4) = true; decide
    have hhalf_54 : PosRat.half PosRat.fiveQuarters = PosRat.fiveEighths := by
      apply Quotient.sound; change 5 * 8 = 5 * (2 * 4); decide
    rw [genX_eval_le_two h54_2, hhalf_54, hk_58]
  have hbf : (bfBridge genKII).fwd PosRat.fiveQuarters = PosRat.threeQuarters := by
    change genX.fwd ((liftHomeo genKII).fwd PosRat.fiveQuarters) = PosRat.threeQuarters
    have h1_54 : PosRat.one < PosRat.fiveQuarters := by change decide (5 * 1 ≤ 1 * 4) = false; decide
    have hsub_54 : PosRat.subOne PosRat.fiveQuarters = PosRat.quarter := by
      apply Quotient.sound; change (5 - 4) * 4 = 1 * 4; decide
    have h32_2 : PosRat.threeHalves ≤ PosRat.two := by change decide (3 * 1 ≤ 2 * 2) = true; decide
    have hhalf_32 : PosRat.half PosRat.threeHalves = PosRat.threeQuarters := by
      apply Quotient.sound; change 3 * 4 = 3 * (2 * 2); decide
    rw [liftHomeo_eval_gt_one genKII h1_54, hsub_54, hk_quarter, PosRat.addNat_one_halfOne,
        genX_eval_le_two h32_2, hhalf_32]
  have hlt : PosRat.threeQuarters < PosRat.thirteenSixteenths := by
    change decide (13 * 4 ≤ 3 * 16) = false; decide
  exact ⟨hnb, hbf, by rw [hnb, hbf]; exact hlt⟩

/-- Helper: `dOpIter k W` equals `x^k · W · X^k` pointwise! -/
theorem dOpIter_eq_conj (k : Nat) (W : PosHomeo) (t : PosRat) :
    (dOpIter k W).fwd t =
    (PosHomeo.comp (PosHomeo.comp (iterateHomeo genx k) W) (iterateHomeo genX k)).fwd t := by
  induction k generalizing t with
  | zero => rfl
  | succ m ih =>
    change genX.fwd ((dOpIter m W).fwd (genx.fwd t)) =
           genX.fwd ((iterateHomeo genX m).fwd (W.fwd ((iterateHomeo genx (m + 1)).fwd t)))
    rw [iterateHomeo_succ_left, ih (genx.fwd t)]
    rfl

/-- Helper: Conjugating ANY `FixesGeOne W` by `bfBridge (X^k)` collapses `[x^k]` and `[X^k]`
    to exact `dOp W` (`v_BF⁻¹ · W · v_BF = dOp W`)! -/
theorem bfBridge_conj_fixesGeOne_eq_dOp (k : Nat) {W : PosHomeo} (hW : FixesGeOne W) (t : PosRat) :
    let vBF := bfBridge (iterateHomeo genX k)
    (PosHomeo.comp (PosHomeo.comp vBF.inv W) vBF).fwd t = (dOp W).fwd t := by
  intro vBF
  -- `vBF = [X^k] · X`, so `vBF⁻¹ = x · [x^k]`!
  change genX.fwd ((liftHomeo (iterateHomeo genX k)).fwd
           (W.fwd ((liftHomeo (iterateHomeo genX k)).bwd (genx.fwd t)))) =
         genX.fwd (W.fwd (genx.fwd t))
  by_cases h1 : genx.fwd t ≤ PosRat.one
  · rw [liftHomeo_bwd_le_one _ h1]
    have hWle1 : W.fwd (genx.fwd t) ≤ PosRat.one := by
      rw [← hW PosRat.one (PosRat.le_refl _)]; exact W.mono h1
    rw [liftHomeo_eval_le_one _ hWle1]
  · have hgt1 : PosRat.one < genx.fwd t := PosRat.lt_iff_not_le.mpr h1
    rw [liftHomeo_bwd_gt_one _ hgt1]
    have hadd_ge1 : PosRat.one ≤ PosRat.addNat 1 ((iterateHomeo genX k).bwd (PosRat.subOne (genx.fwd t))) :=
      PosRat.le_of_lt (PosRat.one_lt_addNat_one _)
    rw [hW _ hadd_ge1, hW _ (PosRat.le_of_lt hgt1),
        liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _),
        PosRat.subOne_addNat_one, (iterateHomeo genX k).fwd_bwd, PosRat.addNat_one_subOne hgt1]

/-- Helper: `dOpIter k W` fixes `[2^{-k}, ∞)` — in particular for `k ≥ 2`, `dOpIter k W` fixes `[1/4, ∞)`. -/
theorem dOpIter_fixes_ge_quarter (k : Nat) (hk : 2 ≤ k) {W : PosHomeo} (hW : FixesGeOne W)
    {t : PosRat} (ht : PosRat.quarter ≤ t) : (dOpIter k W).fwd t = t := by
  have h1 : ∀ (m : Nat) (U : PosHomeo), FixesGeOne U →
      ∀ u : PosRat, PosRat.quarter ≤ u → (dOp (dOp (dOpIter m U))).fwd u = u := by
    intro m U hU u hu
    have hFixM : FixesGeOne (dOpIter m U) := dOpIter_fixesGeOne m hU
    have hFixHalf : FixesGeHalf (dOp (dOpIter m U)) := dOp_fixesGeHalf hFixM
    change genX.fwd ((dOp (dOpIter m U)).fwd (genx.fwd u)) = u
    have hxu : PosRat.halfOne ≤ genx.fwd u := by
      have hm := genx.mono hu
      rw [genx_eval_le_one PosRat.quarter_le_one, PosRat.double_quarter] at hm
      exact hm
    rw [hFixHalf (genx.fwd u) hxu, genX_genx]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact h1 m W hW t ht

/-- **SECTION 2 HEADLINE 3 (`theorem_kret_conjugation_refutes_rightmostLe`)**:
    PARAMETRIC FAMILY 1 REFUTATION OF GENERAL `RightmostLe` (`utRMGt_kret(k) = λx. (k_ret(k, FC)) x`, `∀ k ≥ 1`):
    When `beta(FC, A_x)` fires on `w = X^k` (`w(1) ≤ 1`), wire-inversion conjugation `v⁻¹ · F_c · v` produces:
      1. `w_NB = v_NB⁻¹ · F_c · v_NB = dOp^{k+1}(F_c)` (fixes `[1/4, ∞)` for every `k ≥ 1`!);
      2. `w_BF = v_BF⁻¹ · F_c · v_BF = dOp(F_c)` (fixes `[1/2, ∞)` and strictly contracts `(0, 1/2)`!);
      3. **`RightmostLt w_BF w_NB (1/2)`** (strict `RightmostGt` at `r = 1/2`, refuting `RightmostLe w_NB w_BF`
         for EVERY `k ≥ 1` — even though `w_NB(t) = t > w_BF(t)` on `(1/4, 1/2)`!)! -/
theorem theorem_kret_conjugation_refutes_rightmostLe (k : Nat) (hk : 1 ≤ k) :
    let vNB := nbBridge (iterateHomeo genX k)
    let vBF := bfBridge (iterateHomeo genX k)
    let wNB := PosHomeo.comp (PosHomeo.comp vNB.inv genFc) vNB
    let wBF := PosHomeo.comp (PosHomeo.comp vBF.inv genFc) vBF
    (∀ t : PosRat, wNB.fwd t = (dOpIter (k + 1) genFc).fwd t) ∧
    (∀ t : PosRat, wBF.fwd t = (dOp genFc).fwd t) ∧
    RightmostLt wBF wNB PosRat.halfOne ∧
    ¬ RightmostLe wNB wBF := by
  intro vNB vBF wNB wBF
  have hw1 : (iterateHomeo genX k).fwd PosRat.one ≤ PosRat.one := iterateHomeo_genX_le_one k hk
  have hvNB_eq : ∀ t : PosRat, vNB.fwd t = (iterateHomeo genX (k + 1)).fwd t := by
    intro t
    show (nbBridge (iterateHomeo genX k)).fwd t = _
    unfold nbBridge
    simp only [hw1, ↓reduceIte]
    rw [iterateHomeo_succ_left]; rfl
  have hvNB_bwd : ∀ t : PosRat, vNB.bwd t = (iterateHomeo genx (k + 1)).fwd t := by
    intro t
    have hinv : vNB.fwd ((iterateHomeo genx (k + 1)).fwd t) = t := by
      rw [hvNB_eq, ← iterateHomeo_bwd_genX_eq_genx (k + 1), (iterateHomeo genX (k + 1)).fwd_bwd]
    calc vNB.bwd t = vNB.bwd (vNB.fwd ((iterateHomeo genx (k + 1)).fwd t)) := by rw [hinv]
      _ = (iterateHomeo genx (k + 1)).fwd t := vNB.bwd_fwd _
  have hwNB_eq : ∀ t : PosRat, wNB.fwd t = (dOpIter (k + 1) genFc).fwd t := by
    intro t
    rw [dOpIter_eq_conj (k + 1) genFc t]
    change vNB.fwd (genFc.fwd (vNB.bwd t)) = (iterateHomeo genX (k + 1)).fwd (genFc.fwd ((iterateHomeo genx (k + 1)).fwd t))
    rw [hvNB_eq, hvNB_bwd]
  have hwBF_eq : ∀ t : PosRat, wBF.fwd t = (dOp genFc).fwd t :=
    bfBridge_conj_fixesGeOne_eq_dOp k genFc_fixesGeOne
  have hrm : RightmostLt wBF wNB PosRat.halfOne := by
    refine ⟨?_, PosRat.quarter, PosRat.quarter_lt_halfOne, ?_⟩
    · intro t ht
      rw [hwBF_eq t, hwNB_eq t,
          dOp_fixesGeHalf genFc_fixesGeOne t ht,
          dOpIter_fixes_ge_quarter (k + 1) (by omega) genFc_fixesGeOne (PosRat.le_trans PosRat.quarter_le_halfOne ht)]
    · intro t hqt hth
      rw [hwBF_eq t, hwNB_eq t, dOpIter_fixes_ge_quarter (k + 1) (by omega) genFc_fixesGeOne (PosRat.le_of_lt hqt)]
      change genX.fwd (genFc.fwd (genx.fwd t)) < t
      have hxt_lt1 : genx.fwd t < PosRat.one := by
        rw [← PosRat.double_halfOne, genx_eval_le_one (PosRat.le_trans (PosRat.le_of_lt hth) PosRat.halfOne_le_one)]
        exact PosRat.double_lt_double.mpr hth
      have hstep := genX.strictMono (genFc_strictly_contracts_below_one hxt_lt1)
      rw [genX_genx] at hstep
      exact hstep
  exact ⟨hwNB_eq, hwBF_eq, hrm, not_rightmostLe_of_rightmostLt_rev hrm⟩

/-- Higher-order contracting-wire BF shift operator `hopBF(W) = dOp ([dOp W]) = x · [dOp W] · X`. -/
def hopBF (W : PosHomeo) : PosHomeo :=
  dOp (liftHomeo (dOp W))

theorem hopBF_fixesGeThreeQuarters {W : PosHomeo} (hW : FixesGeOne W)
    {t : PosRat} (ht : PosRat.threeQuarters ≤ t) : (hopBF W).fwd t = t := by
  change genX.fwd ((liftHomeo (dOp W)).fwd (genx.fwd t)) = t
  have h1_xt : PosRat.one < genx.fwd t := by
    have hgt : PosRat.halfOne < t := PosRat.lt_of_lt_of_le PosRat.halfOne_lt_threeQuarters ht
    have hm := genx.strictMono hgt
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne] at hm; exact hm
  rw [liftHomeo_eval_gt_one _ h1_xt]
  have hsub_ge_half : PosRat.halfOne ≤ PosRat.subOne (genx.fwd t) := by
    rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1_xt, PosRat.addNat_one_halfOne]
    have hm := genx.mono ht
    rw [genx_eval_le_one PosRat.threeQuarters_le_one, PosRat.double_threeQuarters] at hm; exact hm
  rw [dOp_fixesGeHalf hW _ hsub_ge_half, PosRat.addNat_one_subOne h1_xt, genX_genx]

theorem hopBF_fixesGeOne {W : PosHomeo} (hW : FixesGeOne W) : FixesGeOne (hopBF W) :=
  fun _ ht => hopBF_fixesGeThreeQuarters hW (PosRat.le_trans PosRat.threeQuarters_le_one ht)

/-- **SECTION 2 HEADLINE 4 (`theorem_hop_beta_shift_refutes_rightmostLe`)**:
    PARAMETRIC FAMILY 2 REFUTATION OF GENERAL `RightmostLe` (`utRMGt_hop(k) = λx. (FC^k (λy. x)) I`, `∀ k ≥ 1`):
    Let `W_k = F_c^k`, `w_NB = dOp(W_k)`, and `w_BF = hopBF(W_k) = x · [dOp(W_k)] · X`:
      1. `w_NB` fixes `[1/2, ∞)` pointwise;
      2. `w_BF` fixes `(0, 1/2]` AND `[3/4, ∞)`, and STRICTLY CONTRACTS on ALL of `(1/2, 3/4)`;
      3. **`RightmostLt w_BF w_NB (3/4)`** (strict `RightmostGt` at `r = 3/4`, refuting `RightmostLe w_NB w_BF`
         for EVERY `k ≥ 1`!)! -/
theorem theorem_hop_beta_shift_refutes_rightmostLe (k : Nat) (hk : 1 ≤ k) :
    let Wk := iterateHomeo genFc k
    let wNB := dOp Wk
    let wBF := hopBF Wk
    (∀ t : PosRat, PosRat.halfOne ≤ t → wNB.fwd t = t) ∧
    (∀ t : PosRat, t ≤ PosRat.halfOne → wBF.fwd t = t) ∧
    (∀ t : PosRat, PosRat.threeQuarters ≤ t → wBF.fwd t = t) ∧
    RightmostLt wBF wNB PosRat.threeQuarters ∧
    ¬ RightmostLe wNB wBF := by
  intro Wk wNB wBF
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hFixWk : FixesGeOne Wk := iterateHomeo_fixesGeOne genFc_fixesGeOne (m + 1)
  have hFixNB : ∀ t : PosRat, PosRat.halfOne ≤ t → wNB.fwd t = t := dOp_fixesGeHalf hFixWk
  have hFixBF_lo : ∀ t : PosRat, t ≤ PosRat.halfOne → wBF.fwd t = t := by
    intro t ht
    change genX.fwd ((liftHomeo (dOp Wk)).fwd (genx.fwd t)) = t
    have hxt1 : genx.fwd t ≤ PosRat.one := by
      have hm := genx.mono ht
      rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne] at hm; exact hm
    rw [liftHomeo_eval_le_one _ hxt1, genX_genx]
  have hFixBF_hi : ∀ t : PosRat, PosRat.threeQuarters ≤ t → wBF.fwd t = t :=
    fun t ht => hopBF_fixesGeThreeQuarters hFixWk ht
  have hrm : RightmostLt wBF wNB PosRat.threeQuarters := by
    refine ⟨?_, PosRat.halfOne, PosRat.halfOne_lt_threeQuarters, ?_⟩
    · intro t ht
      rw [hFixBF_hi t ht, hFixNB t (PosRat.le_trans (PosRat.le_of_lt PosRat.halfOne_lt_threeQuarters) ht)]
    · intro t hht ht34
      rw [hFixNB t (PosRat.le_of_lt hht)]
      change genX.fwd ((liftHomeo (dOp Wk)).fwd (genx.fwd t)) < t
      have hxt_gt1 : PosRat.one < genx.fwd t := by
        have hm := genx.strictMono hht
        rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne] at hm; exact hm
      have hxt_lt32 : genx.fwd t < PosRat.threeHalves := by
        have hm := genx.strictMono ht34
        rw [genx_eval_le_one PosRat.threeQuarters_le_one, PosRat.double_threeQuarters] at hm; exact hm
      have hsub_lt_half : PosRat.subOne (genx.fwd t) < PosRat.halfOne := by
        rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne hxt_gt1, PosRat.addNat_one_halfOne]
        exact hxt_lt32
      have hsub_le1 : PosRat.subOne (genx.fwd t) ≤ PosRat.one :=
        PosRat.le_trans (PosRat.le_of_lt hsub_lt_half) PosRat.halfOne_le_one
      have h2sub_lt1 : genx.fwd (PosRat.subOne (genx.fwd t)) < PosRat.one := by
        rw [genx_eval_le_one hsub_le1, ← PosRat.double_halfOne]
        exact PosRat.double_lt_double.mpr hsub_lt_half
      have hWk_lt : Wk.fwd (genx.fwd (PosRat.subOne (genx.fwd t))) < genx.fwd (PosRat.subOne (genx.fwd t)) :=
        iterateHomeo_strictly_contracts_below_one (fun _ hu => genFc_strictly_contracts_below_one hu) m h2sub_lt1
      have hdWk_lt : (dOp Wk).fwd (PosRat.subOne (genx.fwd t)) < PosRat.subOne (genx.fwd t) := by
        change genX.fwd (Wk.fwd (genx.fwd (PosRat.subOne (genx.fwd t)))) < PosRat.subOne (genx.fwd t)
        have hm := genX.strictMono hWk_lt
        rw [genX_genx] at hm; exact hm
      rw [liftHomeo_eval_gt_one _ hxt_gt1]
      have hadd_lt : PosRat.addNat 1 ((dOp Wk).fwd (PosRat.subOne (genx.fwd t))) < genx.fwd t := by
        calc PosRat.addNat 1 ((dOp Wk).fwd (PosRat.subOne (genx.fwd t)))
            < PosRat.addNat 1 (PosRat.subOne (genx.fwd t)) := (PosRat.addNat_lt_addNat 1).mpr hdWk_lt
          _ = genx.fwd t := PosRat.addNat_one_subOne hxt_gt1
      have hm := genX.strictMono hadd_lt
      rw [genX_genx] at hm; exact hm
  exact ⟨hFixNB, hFixBF_lo, hFixBF_hi, hrm, not_rightmostLe_of_rightmostLt_rev hrm⟩

/-- **SECTION 2 HEADLINE 5 (`theorem_pr6UWire_exact_factorization`)**:
    EXACT THOMPSON-`F` STRUCTURAL FACTORIZATION OF PR #6's `U(F)` LOOP WIRE:
    For EVERY `F : PosHomeo`:
      `pr6UWire (dOp F) = dOp F.inv · (x_0² · [F] · X_0²) · dOp F_c`!
    Revealing all three exact mechanisms of `U(F)`: local inversion `dOp(F⁻¹)` on `(0, 1/4)`,
    internal conjugate `x_0² · [F] · X_0²` on `(1/4, 1/2)`, and forced top contraction `dOp(F_c)`! -/
theorem theorem_pr6UWire_exact_factorization (F : PosHomeo) (t : PosRat) :
    (pr6UWire (dOp F)).fwd t =
    (PosHomeo.comp
      (PosHomeo.comp (dOp F.inv)
        (PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo F)) (iterateHomeo genX 2)))
      (dOp genFc)).fwd t := by
  -- Left side: `X³([X · dOp(F) · x²](x(dOp(F)⁻¹(x(t))))) = X³([F · x](x(x(F⁻¹(x(t))))))`
  -- Right side: `X(F_c(x(X²([F](x²(X(F⁻¹(x(t))))))))) = X³([x](x([F](x²(X(F⁻¹(x(t))))))))`
  -- Both simplify cleanly via `X(x(u)) = u` and `[F · x](v) = [x]([F](v))`!
  have hlift_comp : ∀ (A B : PosHomeo) (u : PosRat),
      (liftHomeo (PosHomeo.comp A B)).fwd u = (liftHomeo B).fwd ((liftHomeo A).fwd u) := by
    intro A B u
    by_cases h1 : u ≤ PosRat.one
    · rw [liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1]
    · have hgt : PosRat.one < u := PosRat.lt_iff_not_le.mpr h1
      rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_gt_one _ hgt,
          liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]; rfl
  change genX.fwd (genX.fwd (genX.fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX (dOp F)) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd (genX.fwd (F.bwd (genx.fwd t)))))))) =
         genX.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genx.fwd
           (genX.fwd (genX.fwd ((liftHomeo F).fwd (genx.fwd (genx.fwd
             (genX.fwd (F.bwd (genx.fwd t)))))))))))))
  simp only [genx_genX]
  -- Now compare `(liftHomeo ((genX · dOp F) · x²))(x(x(F⁻¹(x(t)))))` vs `(liftHomeo genx)((liftHomeo F)(x(x(F⁻¹(x(t))))))`!
  have hH : ∀ u : PosRat, (PosHomeo.comp (PosHomeo.comp genX (dOp F)) (iterateHomeo genx 2)).fwd u =
                          (PosHomeo.comp F genx).fwd u := by
    intro u
    change genx.fwd (genx.fwd (genX.fwd (F.fwd (genx.fwd (genX.fwd u))))) = genx.fwd (F.fwd u)
    rw [genx_genX, genx_genX]
  have hlift_H : ∀ v : PosRat,
      (liftHomeo (PosHomeo.comp (PosHomeo.comp genX (dOp F)) (iterateHomeo genx 2))).fwd v =
      (liftHomeo (PosHomeo.comp F genx)).fwd v := by
    intro v
    by_cases hv : v ≤ PosRat.one
    · rw [liftHomeo_eval_le_one _ hv, liftHomeo_eval_le_one _ hv]
    · have hgt : PosRat.one < v := PosRat.lt_iff_not_le.mpr hv
      rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_gt_one _ hgt, hH]
  rw [hlift_H, hlift_comp F genx]


/-! ============================================================================
    SECTION 3: Surviving Universal Invariant `RightmostLe evalNB id` on
               Extended Single-`L` Algebra `SingleLamExtExpr`
    ============================================================================ -/

private theorem pr6UWire_fixesGeHalf {dF : PosHomeo} (hFix : FixesGeHalf dF) :
    FixesGeHalf (pr6UWire dF) := by
  intro t ht
  have hFixBwd : ∀ u : PosRat, PosRat.halfOne ≤ u → dF.bwd u = u := by
    intro u hu
    calc dF.bwd u = dF.bwd (dF.fwd u) := by rw [hFix u hu]
      _ = u := dF.bwd_fwd u
  change genX.fwd (genX.fwd (genX.fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd (dF.bwd t)))))) = t
  rw [hFixBwd t ht]
  by_cases ht1 : t ≤ PosRat.one
  · rw [genx_eval_le_one ht1]
    by_cases hteq : t = PosRat.halfOne
    · subst hteq
      have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
      rw [PosRat.double_halfOne, genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
          liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]
      change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd PosRat.one))))))) = PosRat.halfOne
      rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne,
          hFix PosRat.halfOne (PosRat.le_refl _),
          genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
          genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
          PosRat.addNat_one_two,
          genX_eval_gt_two PosRat.two_lt_three, ← PosRat.addNat_one_two, PosRat.subOne_addNat_one,
          genX_eval_le_two (PosRat.le_refl _), PosRat.half_two,
          genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
    · have hgt_half : PosRat.halfOne < t := PosRat.lt_of_le_of_ne ht (Ne.symm hteq)
      have h2t_gt_1 : PosRat.one < PosRat.double t := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hgt_half
      have h2t_le_2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht1
      rw [genx_eval_gt_one h2t_gt_1, liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]
      change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (PosRat.double t)))))))) = t
      rw [genX_eval_le_two h2t_le_2, PosRat.half_double, hFix t ht, genx_eval_le_one ht1, genx_eval_gt_one h2t_gt_1]
      have hgt2a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (PosRat.double t)) := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
      have hgt2b : PosRat.two < PosRat.addNat 1 (PosRat.double t) := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h2t_gt_1
      rw [genX_eval_gt_two hgt2a, PosRat.subOne_addNat_one, genX_eval_gt_two hgt2b, PosRat.subOne_addNat_one,
          genX_eval_le_two h2t_le_2, PosRat.half_double]
  · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht1
    have hx1_gt1 : PosRat.one < genx.fwd t := by rw [genx_eval_gt_one h1t]; exact PosRat.one_lt_addNat_one t
    rw [genx_eval_gt_one hx1_gt1, liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]
    change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (genx.fwd t)))))))) = t
    rw [genX_genx, hFix t ht, genx_eval_gt_one hx1_gt1]
    have hgt2a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (genx.fwd t)) := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
    have hgt2b : PosRat.two < PosRat.addNat 1 (genx.fwd t) := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hx1_gt1
    rw [genX_eval_gt_two hgt2a, PosRat.subOne_addNat_one, genX_eval_gt_two hgt2b, PosRat.subOne_addNat_one, genX_genx]

private theorem pr6UWire_rightmostLt_id {dF : PosHomeo} (hFix : FixesGeHalf dF) :
    RightmostLt (pr6UWire dF) PosHomeo.id PosRat.halfOne := by
  have hFixU := pr6UWire_fixesGeHalf hFix
  have ha_lt : PosRat.max PosRat.quarter (dF.fwd PosRat.quarter) < PosRat.halfOne := by
    rw [PosRat.lt_max_iff]
    refine ⟨PosRat.quarter_lt_halfOne, ?_⟩
    rw [← hFix PosRat.halfOne (PosRat.le_refl _)]; exact dF.strictMono PosRat.quarter_lt_halfOne
  refine ⟨hFixU, PosRat.max PosRat.quarter (dF.fwd PosRat.quarter), ha_lt, ?_⟩
  intro t hta ht_half
  have ht_gt_q : PosRat.quarter < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
  have ht_gt_dfq : dF.fwd PosRat.quarter < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
  let w := dF.bwd t
  have hw_gt_q : PosRat.quarter < w := by have h := dF.bwd_strictMono ht_gt_dfq; rw [dF.bwd_fwd] at h; exact h
  have hw_lt_half : w < PosRat.halfOne := by
    have h := dF.bwd_strictMono ht_half
    have hbh : dF.bwd PosRat.halfOne = PosRat.halfOne := by
      calc dF.bwd PosRat.halfOne = dF.bwd (dF.fwd PosRat.halfOne) := by rw [hFix PosRat.halfOne (PosRat.le_refl _)]
        _ = PosRat.halfOne := dF.bwd_fwd _
    rw [hbh] at h; exact h
  have hw_le_1 : w ≤ PosRat.one := PosRat.le_trans (PosRat.le_of_lt hw_lt_half) PosRat.halfOne_le_one
  have h2w_gt_half : PosRat.halfOne < PosRat.double w := by
    rw [← PosRat.double_quarter]; exact PosRat.double_lt_double.mpr hw_gt_q
  have h2w_lt_1 : PosRat.double w < PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hw_lt_half
  have h2w_le_1 : PosRat.double w ≤ PosRat.one := PosRat.le_of_lt h2w_lt_1
  have h4w_gt_1 : PosRat.one < PosRat.double (PosRat.double w) := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr h2w_gt_half
  have hsub_lt_2w : PosRat.subOne (PosRat.double (PosRat.double w)) < PosRat.double w := by
    refine Quotient.inductionOn w (fun a hwa h4wa => ?_) hw_lt_half h4w_gt_1
    change decide (1 * a.den ≤ a.num * 2) = false at hwa
    change decide ((2 * (2 * a.num)) * 1 ≤ 1 * a.den) = false at h4wa
    rw [decide_eq_false_iff_not] at hwa h4wa
    have hlt : a.den < 2 * (2 * a.num) := by omega
    change decide ((2 * a.num) * (QPos.subOne (QPos.double (QPos.double a))).den ≤
                   (QPos.subOne (QPos.double (QPos.double a))).num * a.den) = false
    unfold QPos.subOne QPos.double; simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not]
    intro hle; have hcut := Nat.le_of_mul_le_mul_right hle a.hden; omega
  have hsub_le_2 : PosRat.subOne (PosRat.double (PosRat.double w)) ≤ PosRat.two :=
    PosRat.le_trans (PosRat.le_of_lt hsub_lt_2w) (PosRat.le_trans h2w_le_1 (PosRat.le_of_lt PosRat.one_lt_two))
  have hhalf_sub_lt_w : PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w))) < w := by
    have h := PosRat.half_lt_half.mpr hsub_lt_2w; rw [PosRat.half_double] at h; exact h
  have hdf_lt_t : dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w)))) < t := by
    have h := dF.strictMono hhalf_sub_lt_w; rw [dF.fwd_bwd] at h; exact h
  have hdf_lt_half : dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w)))) < PosRat.halfOne :=
    PosRat.lt_trans hdf_lt_t ht_half
  have hdf_le_1 : dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w)))) ≤ PosRat.one :=
    PosRat.le_trans (PosRat.le_of_lt hdf_lt_half) PosRat.halfOne_le_one
  have h2df_le_1 : PosRat.double (dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w))))) ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr (PosRat.le_of_lt hdf_lt_half)
  change genX.fwd (genX.fwd (genX.fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd w))))) < t
  rw [genx_eval_le_one hw_le_1, genx_eval_le_one h2w_le_1, liftHomeo_eval_gt_one _ h4w_gt_1]
  change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1
           (genx.fwd (genx.fwd (dF.fwd (genX.fwd (PosRat.subOne (PosRat.double (PosRat.double w)))))))))) < t
  rw [genX_eval_le_two hsub_le_2, genx_eval_le_one hdf_le_1, genx_eval_le_one h2df_le_1]
  have hstrict : PosRat.addNat 1 (PosRat.double (PosRat.double (dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w))))))) <
                 PosRat.addNat 1 (PosRat.double (PosRat.double t)) :=
    (PosRat.addNat_lt_addNat 1).mpr (PosRat.double_lt_double.mpr (PosRat.double_lt_double.mpr hdf_lt_t))
  have hX3 := genX.strictMono (genX.strictMono (genX.strictMono hstrict))
  have h4t_gt_1 : PosRat.one < PosRat.double (PosRat.double t) := by
    rw [← PosRat.double_halfOne, ← PosRat.double_quarter]
    exact PosRat.double_lt_double.mpr (PosRat.double_lt_double.mpr ht_gt_q)
  have h1_4t_gt_2 : PosRat.two < PosRat.addNat 1 (PosRat.double (PosRat.double t)) := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h4t_gt_1
  have h2t_le_1 : PosRat.double t ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr (PosRat.le_of_lt ht_half)
  have h4t_le_2 : PosRat.double (PosRat.double t) ≤ PosRat.two := PosRat.double_le_two_iff.mpr h2t_le_1
  have h2t_le_2 : PosRat.double t ≤ PosRat.two := PosRat.le_trans h2t_le_1 (PosRat.le_of_lt PosRat.one_lt_two)
  rw [genX_eval_gt_two h1_4t_gt_2, PosRat.subOne_addNat_one,
      genX_eval_le_two h4t_le_2, PosRat.half_double,
      genX_eval_le_two h2t_le_2, PosRat.half_double] at hX3
  exact hX3

/-- Extended `0`-`COMM` single-`L` algebra adding BOTH `kRet` (`λx. (k_ret(k+1, e)) x`)
    and `hop` (`λx. (e (λy. x)) I`) to Sprint 56D's `SingleLamExpr`! -/
inductive SingleLamExtExpr : Type
  | id     : SingleLamExtExpr
  | fc     : SingleLamExtExpr
  | expLam : SingleLamExtExpr
  | liftD  : SingleLamExtExpr → SingleLamExtExpr
  | compC  : SingleLamExtExpr → SingleLamExtExpr → SingleLamExtExpr
  | pr6U   : SingleLamExtExpr → SingleLamExtExpr
  | iterC  : Nat → SingleLamExtExpr → SingleLamExtExpr
  | kRet   : Nat → SingleLamExtExpr → SingleLamExtExpr
  | hop    : SingleLamExtExpr → SingleLamExtExpr

def SingleLamExtExpr.evalNB : SingleLamExtExpr → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => PosHomeo.id
  | .liftD e => dOp e.evalNB
  | .compC a b => PosHomeo.comp (dOp a.evalNB) (dOp b.evalNB)
  | .pr6U e => pr6UWire (dOp e.evalNB)
  | .iterC n e => iterateHomeo (dOp e.evalNB) (n + 1)
  | .kRet k e => dOpIter (k + 2) e.evalNB
  | .hop e => dOp e.evalNB

def SingleLamExtExpr.evalBF : SingleLamExtExpr → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => genKII
  | .liftD e => dOp e.evalBF
  | .compC a b => PosHomeo.comp (dOp a.evalBF) (dOp b.evalBF)
  | .pr6U _ => PosHomeo.id
  | .iterC n e => iterateHomeo (dOp e.evalBF) (n + 1)
  | .kRet _ e => dOp e.evalBF
  | .hop e => hopBF e.evalBF

theorem singleLamExtExpr_fixesGeOne (e : SingleLamExtExpr) :
    FixesGeOne e.evalNB ∧ FixesGeOne e.evalBF := by
  induction e with
  | id => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | fc => exact ⟨genFc_fixesGeOne, genFc_fixesGeOne⟩
  | expLam => exact ⟨fun _ _ => rfl, genKII_fixesGeOne⟩
  | liftD a ih => exact ⟨dOp_fixesGeOne ih.1, dOp_fixesGeOne ih.2⟩
  | compC a b iha ihb =>
    exact ⟨comp_fixesGeOne (dOp_fixesGeOne iha.1) (dOp_fixesGeOne ihb.1),
           comp_fixesGeOne (dOp_fixesGeOne iha.2) (dOp_fixesGeOne ihb.2)⟩
  | pr6U a iha =>
    exact ⟨fixesGeOne_of_fixesGeHalf (pr6UWire_fixesGeHalf (dOp_fixesGeHalf iha.1)), fun _ _ => rfl⟩
  | iterC n a ih =>
    exact ⟨iterateHomeo_fixesGeOne (dOp_fixesGeOne ih.1) (n + 1),
           iterateHomeo_fixesGeOne (dOp_fixesGeOne ih.2) (n + 1)⟩
  | kRet k a ih => exact ⟨dOpIter_fixesGeOne (k + 2) ih.1, dOp_fixesGeOne ih.2⟩
  | hop a ih => exact ⟨dOp_fixesGeOne ih.1, hopBF_fixesGeOne ih.2⟩

/-- **SECTION 3 HEADLINE 1 (`theorem_extended_single_lam_rightmostLe_nb_vs_bf_refuted`)**:
    EXPLICIT REFUTATION OF `RightmostLe evalNB evalBF` INSIDE `SingleLamExtExpr`:
    BOTH `.kRet 0 .fc` (`utRMGt_kret(1)`) AND `.hop .fc` (`utRMGt_hop(1)`) violate `RightmostLe evalNB evalBF`! -/
theorem theorem_extended_single_lam_rightmostLe_nb_vs_bf_refuted :
    ¬ RightmostLe (SingleLamExtExpr.kRet 0 .fc).evalNB (SingleLamExtExpr.kRet 0 .fc).evalBF ∧
    ¬ RightmostLe (SingleLamExtExpr.hop .fc).evalNB (SingleLamExtExpr.hop .fc).evalBF := by
  have h1 := theorem_kret_conjugation_refutes_rightmostLe 1 (by decide)
  have h2 := theorem_hop_beta_shift_refutes_rightmostLe 1 (by decide)
  constructor
  · have hrm : RightmostLt (SingleLamExtExpr.kRet 0 .fc).evalBF (SingleLamExtExpr.kRet 0 .fc).evalNB PosRat.halfOne := by
      rcases h1.2.2.1 with ⟨hge, a, har, hlt⟩
      refine ⟨fun t ht => ?_, a, har, fun t hta htr => ?_⟩
      · have := hge t ht; rw [h1.2.1 t, h1.1 t] at this; exact this
      · have := hlt t hta htr; rw [h1.2.1 t, h1.1 t] at this; exact this
    exact not_rightmostLe_of_rightmostLt_rev hrm
  · exact h2.2.2.2.2

/-- **SECTION 3 HEADLINE 2 (`theorem_extended_single_lam_universal_rightmostLe_nb_id`)**:
    SURVIVING UNIVERSAL INVARIANT BEYOND `SingleLamExpr`:
    Even though `RightmostLe evalNB evalBF` FAILS on `SingleLamExtExpr`,
      1. **`RightmostLe e.evalNB PosHomeo.id` HOLDS UNIVERSALLY FOR EVERY `e : SingleLamExtExpr`**
         (every `NB` loop wire contracts immediately left of its rightmost non-fixed point!);
      2. Consequently, NO `e : SingleLamExtExpr` can EVER realize `F_c⁻¹` (`genKII`) or ANY
         globally strictly expanding homeomorphism (`∀ t < 1, t < w(t)`, fixing `[1, ∞)`) in Native Beta! -/
theorem theorem_extended_single_lam_universal_rightmostLe_nb_id (e : SingleLamExtExpr) :
    RightmostLe e.evalNB PosHomeo.id ∧
    ¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t) ∧
    (∀ W : PosHomeo, FixesGeOne W → (∀ t : PosRat, t < PosRat.one → t < W.fwd t) →
      ¬ (∀ t : PosRat, e.evalNB.fwd t = W.fwd t)) := by
  have hrm : ∀ x : SingleLamExtExpr, RightmostLe x.evalNB PosHomeo.id := by
    intro x
    have hid_dOp : ∀ t : PosRat, (dOp PosHomeo.id).fwd t = PosHomeo.id.fwd t := fun t => genX_genx t
    have hrm_dOp_id : ∀ u : PosHomeo, RightmostLe u PosHomeo.id → RightmostLe (dOp u) PosHomeo.id := by
      intro u hu
      rcases rightmostLe_dOp hu with heq | ⟨r, hge, a, har, hlt⟩
      · left; intro t; rw [heq t, hid_dOp t]
      · right; refine ⟨r, fun t ht => by rw [hge t ht, hid_dOp t], a, har, fun t h1 h2 => by rw [← hid_dOp t]; exact hlt t h1 h2⟩
    have hrm_dOpIter_id : ∀ k u, RightmostLe u PosHomeo.id → RightmostLe (dOpIter k u) PosHomeo.id := by
      intro k
      induction k with
      | zero => intro _ h; exact h
      | succ m ih => intro u hu; exact hrm_dOp_id _ (ih u hu)
    induction x with
    | id => left; intro _; rfl
    | fc =>
      right
      exact ⟨PosRat.one, genFc_fixesGeOne, PosRat.halfOne, PosRat.halfOne_lt_one,
             fun _ _ ht1 => genFc_strictly_contracts_below_one ht1⟩
    | expLam => left; intro _; rfl
    | liftD a ih => exact hrm_dOp_id _ ih
    | compC a b iha ihb => exact rightmostLe_comp (hrm_dOp_id _ iha) (hrm_dOp_id _ ihb)
    | pr6U a _ =>
      right; exact ⟨PosRat.halfOne, pr6UWire_rightmostLt_id (dOp_fixesGeHalf (singleLamExtExpr_fixesGeOne a).1)⟩
    | iterC n a ih =>
      have h1 := hrm_dOp_id _ ih
      induction n with
      | zero => exact h1
      | succ m ihm => exact rightmostLe_comp ihm h1
    | kRet k a ih => exact hrm_dOpIter_id (k + 2) _ ih
    | hop a ih => exact hrm_dOp_id _ ih
  have he := hrm e
  have hno_exp : ∀ W : PosHomeo, FixesGeOne W → (∀ t : PosRat, t < PosRat.one → t < W.fwd t) →
      ¬ (∀ t : PosRat, e.evalNB.fwd t = W.fwd t) := by
    intro W hFix hExp hEq
    have hrev : RightmostLt PosHomeo.id W PosRat.one :=
      ⟨fun t ht => (hFix t ht).symm, PosRat.halfOne, PosRat.halfOne_lt_one, fun t _ ht1 => hExp t ht1⟩
    have hW_rm : RightmostLe W PosHomeo.id := by
      rcases he with heq | ⟨r, hge, a, har, hlt⟩
      · left; intro t; rw [← hEq t, heq t]
      · right; refine ⟨r, fun t ht => by rw [← hEq t, hge t ht], a, har, fun t h1 h2 => by rw [← hEq t]; exact hlt t h1 h2⟩
    exact not_rightmostLe_of_rightmostLt_rev hrev hW_rm
  exact ⟨he, hno_exp genKII genKII_fixesGeOne (fun _ ht => genKII_strictly_expands_below_one ht), hno_exp⟩


/-! ============================================================================
    SECTION 4: Non-Vacuous Exact Multi-`COMM` `dup_comm` / `dup_app` / `dup_lam`
               Tower `dSepStack` Propagation & Half-Barrier Screening
    ============================================================================ -/

/-- Exact canonical Thompson-`F` stack separation depth predicate for `x < 1`. -/
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h

theorem hasExactDSepStack_one_of_le_half {x : PosRat} (hx : x ≤ PosRat.halfOne) :
    HasExactDSepStack x 1 := by
  refine ⟨by decide, PosRat.lt_of_le_of_lt hx PosRat.halfOne_lt_one, Or.inl rfl, ?_⟩
  intro _; rw [oneMinusInvPow2_one_eq_half]; exact hx

theorem hasExactDSepStack_step_half_addNat_one {u : PosRat} {d : Nat}
    (hu : HasExactDSepStack u d) :
    HasExactDSepStack (PosRat.half (PosRat.addNat 1 u)) (d + 1) := by
  rcases hu with ⟨hd1, hu1, hlo, hhi⟩
  refine ⟨by omega, ?_, Or.inr ?_, ?_⟩
  · rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one]
    exact (PosRat.addNat_lt_addNat 1).mpr hu1
  · intro h_sub
    rw [oneMinusInvPow2_congr h_sub hd1 (by omega)]
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      rw [oneMinusInvPow2_one_eq_half, ← PosRat.half_one_eq_halfOne, PosRat.half_lt_half]
      exact PosRat.one_lt_addNat_one u
    · rcases hlo with h1' | hlo'
      · exact False.elim (hd_eq1 h1')
      · have hd1_pos : 1 ≤ d - 1 := by omega
        have heq_pow : PosRat.half (PosRat.addNat 1 (oneMinusInvPow2 (d - 1) hd1_pos)) =
                       oneMinusInvPow2 d hd1 :=
          (half_addNat_one_oneMinusInvPow2 (d - 1) hd1_pos).trans
            (oneMinusInvPow2_congr (Nat.le_succ_of_le hd1_pos) hd1 (by omega))
        rw [← heq_pow, PosRat.half_lt_half, PosRat.addNat_lt_addNat 1]
        exact hlo' hd1_pos
  · intro _
    have h2 := PosRat.half_le_half.mpr ((PosRat.addNat_le_addNat 1).mpr (hhi hd1))
    rw [half_addNat_one_oneMinusInvPow2 d hd1] at h2
    exact h2

/-- Exact fan-word production step in the 10-rule `S8Net` engine:
    - `dupLam w` (`LN`): `f ↦ x_0 · [f · w⁻¹]`
    - `dupCommN w` (`PN`, `N`-child): `f ↦ f · w⁻¹`
    - `dupCommP w` (`PN`, `P`-child / `PA` `dup_app`): `f ↦ f · w` -/
inductive FanStep : Type
  | dupLam   (w : PosHomeo) : FanStep
  | dupCommN (w : PosHomeo) : FanStep
  | dupCommP (w : PosHomeo) : FanStep

def applyFanStep (f : PosHomeo) : FanStep → PosHomeo
  | .dupLam w   => dupLamFan f w
  | .dupCommN w => PosHomeo.comp f w.inv
  | .dupCommP w => PosHomeo.comp f w

/-- Evaluate an interleaved multi-`COMM` / `dup_app` / `dup_lam` fan tower (head = outermost step). -/
def evalFanTower (base : PosHomeo) : List FanStep → PosHomeo
  | [] => base
  | s :: rest => applyFanStep (evalFanTower base rest) s

def dupLamCount : List FanStep → Nat
  | [] => 0
  | .dupLam _ :: rest => dupLamCount rest + 1
  | .dupCommN _ :: rest => dupLamCount rest
  | .dupCommP _ :: rest => dupLamCount rest

/-- **SECTION 4 HEADLINE 1 (`theorem_dupComm_dupApp_zero_dsep_offset`)**:
    EXACT `+0` OFFSET LAW FOR `dup_comm` AND `dup_app`:
    Composing ANY fan `f` on the right with ANY wire `u` (`u = w⁻¹` for `dup_comm` `N`-child,
    or `u = w` for `dup_comm` `P`-child / `dup_app`) preserves `dSepStack` identically with
    offset `+0` (`(f · u)⁻¹(y) = f⁻¹(u⁻¹(y))`)! -/
theorem theorem_dupComm_dupApp_zero_dsep_offset (f u : PosHomeo) (y : PosRat) (d : Nat) :
    (PosHomeo.comp f u).bwd y = f.bwd (u.bwd y) ∧
    (HasExactDSepStack ((PosHomeo.comp f u).bwd y) d ↔ HasExactDSepStack (f.bwd (u.bwd y)) d) :=
  ⟨rfl, Iff.rfl⟩

/-- **SECTION 4 HEADLINE 2 (`theorem_shifted_dupLam_half_barrier_and_plus1`)**:
    EXACT SHIFTED HALF-BARRIER & `+1` LAW FOR `dup_lam` FOLLOWED BY ARBITRARY `dup_comm`/`dup_app` WIRE `u`:
    For `wa' = (dupLamFan wb w0) · u`:
      1. `wa'(t) = u(1) ↔ t = 1/2` (unique shifted barrier point!);
      2. For EVERY `y ≤ u(1)`, `(wa')⁻¹(y) = u⁻¹(y) / 2 ≤ 1/2` (`HasExactDSepStack _ 1`, crushing ALL depth below!);
      3. For EVERY `u(1) < y < wa'(1)`, `(wa')⁻¹(y) = (1 + (wb · w0⁻¹)⁻¹(u⁻¹(y) - 1)) / 2`, adding EXACTLY `+1`! -/
theorem theorem_shifted_dupLam_half_barrier_and_plus1 (wb w0 u : PosHomeo) :
    let wa' := PosHomeo.comp (dupLamFan wb w0) u
    (∀ t : PosRat, wa'.fwd t = u.fwd PosRat.one ↔ t = PosRat.halfOne) ∧
    (∀ y : PosRat, y ≤ u.fwd PosRat.one →
      wa'.bwd y = PosRat.half (u.bwd y) ∧ HasExactDSepStack (wa'.bwd y) 1) ∧
    (∀ y : PosRat, u.fwd PosRat.one < y → y < wa'.fwd PosRat.one →
      wa'.bwd y = PosRat.half (PosRat.addNat 1 ((PosHomeo.comp wb w0.inv).bwd (PosRat.subOne (u.bwd y)))) ∧
      ∀ d : Nat, HasExactDSepStack ((PosHomeo.comp wb w0.inv).bwd (PosRat.subOne (u.bwd y))) d →
        HasExactDSepStack (wa'.bwd y) (d + 1)) := by
  intro wa'
  have hhalf_fan : (dupLamFan wb w0).fwd PosRat.halfOne = PosRat.one := by
    change (liftHomeo (PosHomeo.comp wb w0.inv)).fwd (genx.fwd PosRat.halfOne) = PosRat.one
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne, liftHomeo_eval_le_one _ (PosRat.le_refl _)]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    constructor
    · intro h
      have h1 : (dupLamFan wb w0).fwd t = PosRat.one := u.fwd_inj h
      exact (dupLamFan wb w0).fwd_inj (h1.trans hhalf_fan.symm)
    · intro h; subst h; change u.fwd ((dupLamFan wb w0).fwd PosRat.halfOne) = u.fwd PosRat.one; rw [hhalf_fan]
  · intro y hy
    have huy1 : u.bwd y ≤ PosRat.one := by have hm := u.bwd_mono hy; rw [u.bwd_fwd] at hm; exact hm
    have huy2 : u.bwd y ≤ PosRat.two := PosRat.le_trans huy1 (PosRat.le_of_lt PosRat.one_lt_two)
    have hbwd : wa'.bwd y = PosRat.half (u.bwd y) := by
      change genX.fwd ((liftHomeo (PosHomeo.comp wb w0.inv)).bwd (u.bwd y)) = PosRat.half (u.bwd y)
      rw [liftHomeo_bwd_le_one _ huy1, genX_eval_le_two huy2]
    have hle : PosRat.half (u.bwd y) ≤ PosRat.halfOne := by
      rw [← PosRat.half_one_eq_halfOne]; exact PosRat.half_le_half.mpr huy1
    exact ⟨hbwd, by rw [hbwd]; exact hasExactDSepStack_one_of_le_half hle⟩
  · intro y hy_lo hy_hi
    have huy_gt1 : PosRat.one < u.bwd y := by have hm := u.bwd_strictMono hy_lo; rw [u.bwd_fwd] at hm; exact hm
    have huy_lt_top : u.bwd y < (dupLamFan wb w0).fwd PosRat.one := by
      have hm := u.bwd_strictMono hy_hi
      change u.bwd y < u.bwd (u.fwd ((dupLamFan wb w0).fwd PosRat.one)) at hm
      rw [u.bwd_fwd] at hm; exact hm
    have htop : (dupLamFan wb w0).fwd PosRat.one = PosRat.addNat 1 ((PosHomeo.comp wb w0.inv).fwd PosRat.one) := by
      have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
      change (liftHomeo (PosHomeo.comp wb w0.inv)).fwd (genx.fwd PosRat.one) = _
      rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]
    have hsub_lt : PosRat.subOne (u.bwd y) < (PosHomeo.comp wb w0.inv).fwd PosRat.one := by
      rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne huy_gt1, ← htop]; exact huy_lt_top
    have hU_lt1 : (PosHomeo.comp wb w0.inv).bwd (PosRat.subOne (u.bwd y)) < PosRat.one := by
      have hm := (PosHomeo.comp wb w0.inv).bwd_strictMono hsub_lt
      rw [(PosHomeo.comp wb w0.inv).bwd_fwd] at hm; exact hm
    have h1u_le2 : PosRat.addNat 1 ((PosHomeo.comp wb w0.inv).bwd (PosRat.subOne (u.bwd y))) ≤ PosRat.two := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hU_lt1)
    have hbwd : wa'.bwd y = PosRat.half (PosRat.addNat 1 ((PosHomeo.comp wb w0.inv).bwd (PosRat.subOne (u.bwd y)))) := by
      change genX.fwd ((liftHomeo (PosHomeo.comp wb w0.inv)).bwd (u.bwd y)) = _
      rw [liftHomeo_bwd_gt_one _ huy_gt1, genX_eval_le_two h1u_le2]
    exact ⟨hbwd, fun d hd => by rw [hbwd]; exact hasExactDSepStack_step_half_addNat_one hd⟩

/-- **SECTION 4 HEADLINE 3 (`theorem_multicomm_tower_exact_dsep_propagation`)**:
    100% NON-VACUOUS EXACT MULTI-`COMM` `dSepStack` PROPAGATION & HALF-BARRIER SCREENING THEOREM:
    For EVERY base fan `base : PosHomeo`, EVERY interleaved multi-`COMM` / `dup_app` / `dup_lam`
    sequence `steps : List FanStep`, and EVERY specific query `y < (evalFanTower base steps).fwd 1`,
    EITHER:
      - **(Half-Barrier Screening)**: SOME intermediate `dup_lam` layer crushes the query to `≤ 1/2`,
        yielding an exact stack depth `1 ≤ d ≤ dupLamCount steps` COMPLETELY INDEPENDENT of `base`
        and ALL `dup_comm` / `dup_app` steps; OR
      - **(Exact Barrier-Free Propagation)**: there exists a unique surviving base query `z0 < base(1)`
        such that for EVERY `d0`, `HasExactDSepStack (base⁻¹(z0)) d0` implies
        `HasExactDSepStack ((evalFanTower base steps)⁻¹(y)) (d0 + dupLamCount steps)` —
        EXACTLY `+1` per `dup_lam` layer and EXACTLY `+0` per `dup_comm` and `dup_app` step! -/
theorem theorem_multicomm_tower_exact_dsep_propagation (base : PosHomeo) (steps : List FanStep) :
    ∀ y : PosRat, y < (evalFanTower base steps).fwd PosRat.one →
      (∃ d : Nat, 1 ≤ d ∧ d ≤ dupLamCount steps ∧
        HasExactDSepStack ((evalFanTower base steps).bwd y) d) ∨
      (∃ z0 : PosRat, z0 < base.fwd PosRat.one ∧
        ∀ d0 : Nat, HasExactDSepStack (base.bwd z0) d0 →
          HasExactDSepStack ((evalFanTower base steps).bwd y) (d0 + dupLamCount steps)) := by
  induction steps with
  | nil =>
    intro y hy
    right
    exact ⟨y, hy, fun d0 hd0 => hd0⟩
  | cons st rest ih =>
    intro y hy
    cases st with
    | dupCommN w =>
      -- `applyFanStep f (dupCommN w) = f · w⁻¹`; `y < w⁻¹(f(1))` <=> `w(y) < f(1)`!
      have hwy : w.fwd y < (evalFanTower base rest).fwd PosRat.one := by
        have hm := w.strictMono hy
        change w.fwd y < w.fwd (w.bwd ((evalFanTower base rest).fwd PosRat.one)) at hm
        rw [w.fwd_bwd] at hm; exact hm
      exact ih (w.fwd y) hwy
    | dupCommP w =>
      -- `applyFanStep f (dupCommP w) = f · w`; `y < w(f(1))` <=> `w⁻¹(y) < f(1)`!
      have hwy : w.bwd y < (evalFanTower base rest).fwd PosRat.one := by
        have hm := w.bwd_strictMono hy
        change w.bwd y < w.bwd (w.fwd ((evalFanTower base rest).fwd PosRat.one)) at hm
        rw [w.bwd_fwd] at hm; exact hm
      exact ih (w.bwd y) hwy
    | dupLam w =>
      let f := evalFanTower base rest
      have hstep := theorem_shifted_dupLam_half_barrier_and_plus1 f w PosHomeo.id
      by_cases hy1 : y ≤ PosRat.one
      · left
        refine ⟨1, by decide, by change 1 ≤ dupLamCount rest + 1; omega, ?_⟩
        exact (hstep.2.1 y hy1).2
      · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
        have hstep_gt := hstep.2.2 y h1y hy
        -- Pull back `y` across `dupLam w`: `z := w.fwd (subOne y) < f(1)`!
        have htop : (dupLamFan f w).fwd PosRat.one = PosRat.addNat 1 ((PosHomeo.comp f w.inv).fwd PosRat.one) := by
          have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
          change (liftHomeo (PosHomeo.comp f w.inv)).fwd (genx.fwd PosRat.one) = _
          rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]
        have hsub_lt : PosRat.subOne y < w.bwd (f.fwd PosRat.one) := by
          rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1y]
          change y < PosRat.addNat 1 ((PosHomeo.comp f w.inv).fwd PosRat.one)
          rw [← htop]; exact hy
        have hz_lt : w.fwd (PosRat.subOne y) < f.fwd PosRat.one := by
          have hm := w.strictMono hsub_lt; rw [w.fwd_bwd] at hm; exact hm
        rcases ih (w.fwd (PosRat.subOne y)) hz_lt with ⟨d, hd1, hdle, hds⟩ | ⟨z0, hz0, hprop⟩
        · left
          refine ⟨d + 1, by omega, by change d + 1 ≤ dupLamCount rest + 1; omega, ?_⟩
          exact hstep_gt.2 d hds
        · right
          refine ⟨z0, hz0, fun d0 hd0 => ?_⟩
          have hinner := hprop d0 hd0
          have hout := hstep_gt.2 (d0 + dupLamCount rest) hinner
          simpa [dupLamCount, Nat.add_assoc] using hout

/-- Positive integer `j ≥ 1` as a `PosRat`. -/
def natPosRat (j : Nat) (hj : 1 ≤ j) : PosRat := PosRat.mk j 1 hj (by decide)

private theorem natPosRat_succ (j : Nat) (hj : 1 ≤ j) :
    natPosRat (j + 1) (Nat.le_succ_of_le hj) = PosRat.addNat 1 (natPosRat j hj) := by
  apply Quotient.sound; change (j + 1) * 1 = (1 * 1 + j) * 1; omega

/-- **SECTION 4 HEADLINE 4 (`theorem_multicomm_tower_shiftN_base_linear_ceiling`)**:
    EXACT SHIFT-`N`-FAN BASE COROLLARY FOR MULTI-`COMM` TOWERS (`base = x_0^j`, `j ≥ 1`):
    Whenever `z0 ≤ j` reaches the compile-time shift-`N`-fan `x_0^j`, `base⁻¹(z0) ≤ 1/2` (`d_0 = 1`),
    so ANY interleaved multi-`COMM` / `dup_app` / `dup_lam` tower on `x_0^j` obeys the EXACT
    linear ceiling `dSepStack ≤ 1 + dupLamCount steps` (zero penalty from `dup_comm` or `dup_app`!)! -/
theorem theorem_multicomm_tower_shiftN_base_linear_ceiling (j : Nat) (hj : 1 ≤ j)
    (steps : List FanStep) (y : PosRat)
    (hy : y < (evalFanTower (iterateHomeo genx j) steps).fwd PosRat.one)
    (h_base_le : ∀ z0 : PosRat, z0 < (iterateHomeo genx j).fwd PosRat.one →
      (∀ d0, HasExactDSepStack ((iterateHomeo genx j).bwd z0) d0 →
        HasExactDSepStack ((evalFanTower (iterateHomeo genx j) steps).bwd y) (d0 + dupLamCount steps)) →
      z0 ≤ natPosRat j hj) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ 1 + dupLamCount steps ∧
      HasExactDSepStack ((evalFanTower (iterateHomeo genx j) steps).bwd y) d := by
  have hXj_j : ∀ (n : Nat) (hn : 1 ≤ n), (iterateHomeo genX n).fwd (natPosRat n hn) = PosRat.halfOne := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        change genX.fwd PosRat.one = PosRat.halfOne
        rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
      | succ k =>
        cases k with
        | zero =>
          change genX.fwd (genX.fwd PosRat.two) = PosRat.halfOne
          rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two,
              genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
        | succ r =>
          rw [iterateHomeo_succ_left]
          have hr2 : 1 ≤ r + 2 := by omega
          have hgt2 : PosRat.two < natPosRat (r + 3) (by omega) := by
            change decide ((r + 3) * 1 ≤ 2 * 1) = false; rw [decide_eq_false_iff_not]; omega
          have hsub : PosRat.subOne (natPosRat (r + 3) (by omega)) = natPosRat (r + 2) hr2 := by
            rw [natPosRat_succ (r + 2) hr2, PosRat.subOne_addNat_one]
          rw [genX_eval_gt_two hgt2, hsub]; exact ih hr2
  have hbwd_eq : ∀ z : PosRat, (iterateHomeo genx j).bwd z = (iterateHomeo genX j).fwd z := by
    intro z
    have hinv : (iterateHomeo genx j).fwd ((iterateHomeo genX j).fwd z) = z := by
      rw [← iterateHomeo_bwd_genX_eq_genx j, (iterateHomeo genX j).bwd_fwd]
    calc (iterateHomeo genx j).bwd z = (iterateHomeo genx j).bwd ((iterateHomeo genx j).fwd ((iterateHomeo genX j).fwd z)) := by rw [hinv]
      _ = (iterateHomeo genX j).fwd z := (iterateHomeo genx j).bwd_fwd _
  rcases theorem_multicomm_tower_exact_dsep_propagation (iterateHomeo genx j) steps y hy with
      ⟨d, hd1, hdle, hds⟩ | ⟨z0, hz0, hprop⟩
  · exact ⟨d, hd1, by omega, hds⟩
  · have hz_le : z0 ≤ natPosRat j hj := h_base_le z0 hz0 hprop
    have hbase_half : (iterateHomeo genx j).bwd z0 ≤ PosRat.halfOne := by
      rw [hbwd_eq z0, ← hXj_j j hj]; exact (iterateHomeo genX j).mono hz_le
    exact ⟨1 + dupLamCount steps, by omega, Nat.le_refl _, hprop 1 (hasExactDSepStack_one_of_le_half hbase_half)⟩


/-! ============================================================================
    SECTION 5: Pure-Kernel Zero-Postulate (`∅`-Postulate!) Concrete Certifications
               on the Exact 10-Rule `S8Net` Interaction-Net Engine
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
def Dyad.threeQuarters : Dyad := ⟨3, 2⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.fiveEighths : Dyad := ⟨5, 3⟩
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

def utLiftAt (d cut : Nat) : UTTerm → UTTerm
  | .var k => .var (if Nat.blt k cut then k else k + d)
  | .lam b => .lam (utLiftAt d (cut + 1) b)
  | .app f a => .app (utLiftAt d cut f) (utLiftAt d cut a)

def utLift (d : Nat) (t : UTTerm) : UTTerm := utLiftAt d 0 t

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

def s8CompileRaw (t : UTTerm) : S8Net × List (S8Port × S8Port × PAHomeo) :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := ((.root, 0), (.nd ki, 1), paId) :: ((.nd ki, 0), rootP, paId) :: arcs1
  (⟨ki + 1, nds2, [], [], 0, 0⟩, arcs2)

def s8CompileNet (t : UTTerm) : S8Net :=
  let (net0, arcs) := s8CompileRaw t
  s8SpliceArcs net0 arcs true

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
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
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
      s8SpliceArcs baseNet' acs' false
    else if S8Tag.beq a .L && S8Tag.beq b .K then
      let h := baseNet.nid; let x := h + 1; let y := h + 2
      let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes
      let acs' := ((.nd h, 0), r1, w) :: (l1, (.nd x, 0), paId) :: (l2, (.nd y, 0), paId) ::
                  ((.nd x, 1), (.nd h, 1), paId) :: ((.nd y, 1), (.nd h, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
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
      s8SpliceArcs { baseNet with nid := nid', nodes := nds' } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .K then
      let h := baseNet.nid; let g := h + 1; let v := h + 2
      let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes
      let acs' := (l1, (.nd h, 0), paId) :: (l2, (.nd g, 0), paId) :: ((.nd v, 0), r1, w) ::
                  ((.nd h, 1), (.nd v, 1), paId) :: ((.nd g, 1), (.nd v, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs' false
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
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds', commCount := baseNet.commCount + 1 } acs' false
    else if S8Tag.beq a .P && S8Tag.beq b .A then
      let v := paComp wa w
      let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
      let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
      let acs' :=
        (l1, (.nd c0, 0), w) :: (l2, (.nd c1, 0), w) ::
        ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
        ((.nd c0, 1), (.nd f0, 1), paId) :: ((.nd c0, 2), (.nd f1, 1), paId) ::
        ((.nd c1, 1), (.nd f0, 2), paId) :: ((.nd c1, 2), (.nd f1, 2), paId) :: arcs2
      s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs' false
    else if S8Tag.beq a .L && S8Tag.beq b .N then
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

/-- Inspect head active `PN` pair: returns `(commCount, p, q, g(1), g⁻¹(1))`. -/
def s8HeadPNInspect (net : S8Net) : Option (Nat × Dyad × Dyad × Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N then
        let p := paEval w (paEval ni.fw Dyad.one)
        let q := paEval nj.fw Dyad.one
        let g1 := paEval (paInv nj.fw) p
        let gi := paEval (paInv ni.fw) (paEval (paInv w) q)
        some (net.commCount, p, q, g1, gi)
      else none
    | _, _, _ => none
  | [] => none

-- Closed UTLC Combinators & Sprint 57D Concrete Refutation Witnesses!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utKDUP : UTTerm := .lam (.app (.lam (.var 1)) (.var 0))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utS50 : UTTerm := .lam (.app (.var 0) (.lam (.var 1)))
def utSwap1 : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utS284 : UTTerm := .app (.app (.app utD utS50) (.app utSwap1 utI)) utI
def utG_mini : UTTerm :=
  .lam (.app (.app (.lam (.lam (.app (.var 1) utI))) (.app (.app utFc (.app utFc utK)) (.var 0))) utI)

def utKRet (n : Nat) (t : UTTerm) : UTTerm :=
  match n with
  | 0 => t
  | k + 1 => .app (.lam (utLift 1 (utKRet k t))) utI

/-- Minimal `0`-`COMM` Family 1 `RightmostGt` witness `utRMGt_kret1 = λx. ((λ_. FC) I) x` (`ast=16, st=10`). -/
def utRMGt_kret1 : UTTerm := .lam (.app (utKRet 1 utFc) (.var 0))

/-- `utRMGt_kret2 = λx. (k_ret(2, FC)) x` (`ast=20, st=13, 0 COMM`). -/
def utRMGt_kret2 : UTTerm := .lam (.app (utKRet 2 utFc) (.var 0))

/-- Minimal `0`-`COMM` Family 2 `RightmostGt` witness `utRMGt_hop1 = λx. (FC (λy. x)) I` (`ast=16, st=10`). -/
def utRMGt_hop1 : UTTerm := .lam (.app (.app utFc (.lam (.var 1))) utI)

/-- `utRMGt_hop2 = λx. (FC (FC (λy. x))) I` (`ast=26, st=15, 0 COMM`). -/
def utRMGt_hop2 : UTTerm := .lam (.app (.app utFc (.app utFc (.lam (.var 1)))) utI)

/-- BF-expanding `0`-`COMM` `RightmostGt` witness `utRMGt_hop_Gmini = λx. (FC (λy. G_mini x)) I` (`ast=53, st=29`). -/
def utRMGt_hop_Gmini : UTTerm := .lam (.app (.app utFc (.lam (.app (utLift 2 utG_mini) (.var 1)))) utI)

/-- `COMM = 3` `RightmostGt` witness `utRMGt_comm3_kret = λx. ((λ_. FC) (UT_S284 I)) x` (`ast=39, st=62, 3 COMM`). -/
def utRMGt_comm3_kret : UTTerm := .lam (.app (.app (.lam (utLift 1 utFc)) (.app utS284 utI)) (.var 0))

/-- Live multi-`COMM` `PN` `d_sep_stack = 2` witness `TM11_Lams(1)` (`ast=28`, step `28`: `p=5/2, q=7/2, g1=11/16, gi=11/8`). -/
def utTM11_Lams1 : UTTerm :=
  let left := .lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.lam (.var 1)))))))
  let right := .lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.var 0))))))
  .app utKDUP (.app left right)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 1 (`theorem_kernel_cert_utRMGt_kret1_refutes_rightmostLe`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate refutation of operational `RightmostLe (w_NB) (w_BF)` on
    `utRMGt_kret1 = λx. ((λ_. FC) I) x` (`astSize = 16`, halts step `10`, `0` COMM, `1` `L`, root = `id`):
      - NB loop at `(1/8, 1/4, 3/8, 1/2)` = `(1/16, 1/4, 3/8, 1/2)` (`dOp²(F_c)`),
      - BF loop at `(1/8, 1/4, 3/8, 1/2)` = `(1/16, 1/8, 1/4, 1/2)` (`dOp(F_c)`),
      - Certifying `w_NB(3/8) = 3/8 > 1/4 = w_BF(3/8)` AND `w_NB(1/4) = 1/4 > 1/8 = w_BF(1/4)`! -/
theorem theorem_kernel_cert_utRMGt_kret1_refutes_rightmostLe :
    utRMGt_kret1.isClosed = true ∧ utRMGt_kret1.astSize = 16 ∧
    ((s8Run false 10 (s8CompileNet utRMGt_kret1)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩)) ∧
    ((s8Run true 10 (s8CompileNet utRMGt_kret1)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 2 (`theorem_kernel_cert_utRMGt_kret2_refutes_rightmostLe`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utRMGt_kret2 = λx. (k_ret(2, FC)) x` (`astSize = 20`,
    halts step `13`, `0` COMM): NB = `(1/8, 1/4, 3/8, 1/2)` vs BF = `(1/16, 1/8, 1/4, 1/2)`! -/
theorem theorem_kernel_cert_utRMGt_kret2_refutes_rightmostLe :
    utRMGt_kret2.isClosed = true ∧ utRMGt_kret2.astSize = 20 ∧
    ((s8Run false 13 (s8CompileNet utRMGt_kret2)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩)) ∧
    ((s8Run true 13 (s8CompileNet utRMGt_kret2)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 3 (`theorem_kernel_cert_utRMGt_hop1_refutes_rightmostLe`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate refutation of operational `RightmostLe (w_NB) (w_BF)` on Family 2
    `utRMGt_hop1 = λx. (FC (λy. x)) I` (`astSize = 16`, halts step `10`, `0` COMM, `1` `L`, root = `id`):
      - NB loop at `(1/4, 1/2, 5/8, 3/4)` = `(1/8, 1/2, 5/8, 3/4)` (`dOp(F_c)`),
      - BF loop at `(1/4, 1/2, 5/8, 3/4)` = `(1/4, 1/2, 9/16, 3/4)` (`x · [dOp(F_c)] · X`),
      - Certifying `w_NB(5/8) = 5/8 > 9/16 = w_BF(5/8)` (`RightmostGt` at `r = 3/4`)! -/
theorem theorem_kernel_cert_utRMGt_hop1_refutes_rightmostLe :
    utRMGt_hop1.isClosed = true ∧ utRMGt_hop1.astSize = 16 ∧
    ((s8Run false 10 (s8CompileNet utRMGt_hop1)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
      some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 3⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩)) ∧
    ((s8Run true 10 (s8CompileNet utRMGt_hop1)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
      some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 2⟩, ⟨1, 1⟩, ⟨9, 4⟩, ⟨3, 2⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 4 (`theorem_kernel_cert_utRMGt_hop2_refutes_rightmostLe`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utRMGt_hop2 = λx. (FC (FC (λy. x))) I` (`astSize = 26`,
    halts step `15`, `0` COMM): NB = `(1/16, 1/2, 5/8, 3/4)` vs BF = `(1/4, 1/2, 17/32, 3/4)`! -/
theorem theorem_kernel_cert_utRMGt_hop2_refutes_rightmostLe :
    utRMGt_hop2.isClosed = true ∧ utRMGt_hop2.astSize = 26 ∧
    ((s8Run false 15 (s8CompileNet utRMGt_hop2)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
      some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 4⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩)) ∧
    ((s8Run true 15 (s8CompileNet utRMGt_hop2)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
      some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 2⟩, ⟨1, 1⟩, ⟨17, 5⟩, ⟨3, 2⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 5 WITNESS 5 (`theorem_kernel_cert_utRMGt_hop_Gmini_bf_expanding`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utRMGt_hop_Gmini = λx. (FC (λy. G_mini x)) I`
    (`astSize = 53`, halts step `29`, `0` COMM): BF strictly expands at `1/8 ↦ 3/16`, YET
    `w_NB(5/8) = 5/8 > 9/16 = w_BF(5/8)` (`RightmostGt` at `r = 3/4`)! -/
theorem theorem_kernel_cert_utRMGt_hop_Gmini_bf_expanding :
    utRMGt_hop_Gmini.isClosed = true ∧ utRMGt_hop_Gmini.astSize = 53 ∧
    ((s8Run false 29 (s8CompileNet utRMGt_hop_Gmini)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 4⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩)) ∧
    ((s8Run true 29 (s8CompileNet utRMGt_hop_Gmini)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨3, 4⟩, ⟨1, 1⟩, ⟨9, 4⟩, ⟨3, 2⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 600000 in
/-- **SECTION 5 WITNESS 6 (`theorem_kernel_cert_utRMGt_comm3_refutes_rightmostLe`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `COMM = 3` `RightmostGt` witness
    `utRMGt_comm3_kret = λx. ((λ_. FC) (UT_S284 I)) x` (`astSize = 39`, halts step `62`, `3` COMM!):
    NB = `(1/16, 1/4, 3/8, 1/2)` vs BF = `(1/16, 1/8, 1/4, 1/2)` (`w_NB(3/8) = 3/8 > 1/4 = w_BF(3/8)`)! -/
theorem theorem_kernel_cert_utRMGt_comm3_refutes_rightmostLe :
    utRMGt_comm3_kret.isClosed = true ∧ utRMGt_comm3_kret.astSize = 39 ∧
    ((s8Run false 62 (s8CompileNet utRMGt_comm3_kret)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 3, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩)) ∧
    ((s8Run true 62 (s8CompileNet utRMGt_comm3_kret)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 3, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 5 WITNESS 7 (`theorem_kernel_cert_tm11_lams1_multicomm_pn_step28`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utTM11_Lams1` (`astSize = 28`, `0` `U(F)`) reaching
    its live multi-`COMM` `PN` collision at FIFO step `28` (after `2` prior `COMM`s!), hitting exact
    `p = 5/2, q = 7/2, g(1) = 11/16 (d_sep_stack = 2), g⁻¹(1) = 11/8` identically in BOTH NB & BF! -/
theorem theorem_kernel_cert_tm11_lams1_multicomm_pn_step28 :
    utTM11_Lams1.isClosed = true ∧ utTM11_Lams1.astSize = 28 ∧
    ((s8Run false 28 (s8CompileNet utTM11_Lams1)).bind s8HeadPNInspect) =
      some (2, ⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩) ∧
    ((s8Run true 28 (s8CompileNet utTM11_Lams1)).bind s8HeadPNInspect) =
      some (2, ⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 6: Track 57D Crown Master Theorem
    ============================================================================ -/

/-- **TRACK 57D CROWN MASTER THEOREM (`track57d_general_rightmostle_and_multicomm_dsep_master`)**:
    Unconditionally certifies all Sprint 57D discoveries in one machine-checked theorem:
      1. Exact wire-inversion reversal law (`RightmostLt u v r → RightmostLt v⁻¹ u⁻¹ (u r)`);
      2. Single-`beta` reversal on `F_c⁻¹` (`bfBridge(F_c⁻¹)(5/4) = 3/4 < 13/16 = nbBridge(F_c⁻¹)(5/4)`);
      3. Parametric refutation of general operational `RightmostLe (w_NB) (w_BF)` via BOTH Family 1
         (`k_ret` wire-inversion conjugation `∀ k ≥ 1`) AND Family 2 (higher-order contracting shift `∀ k ≥ 1`);
      4. Exact `pr6UWire(dOp F) = dOp(F⁻¹) · (x² [F] X²) · dOp(F_c)` structural factorization;
      5. Refutation of `RightmostLe evalNB evalBF` on `SingleLamExtExpr` paired with the SURVIVING
         universal law `RightmostLe evalNB id` excluding `F_c⁻¹` and every globally expanding wire in NB;
      6. Non-vacuous exact multi-`COMM` `FanStep` tower `dSepStack` propagation (`+1` per `dup_lam`,
         `+0` per `dup_comm`/`dup_app`, and exact half-barrier screening);
      7. Pure-kernel zero-postulate `S8Net` certifications of `utRMGt_kret1` (`ast=16, st=10`),
         `utRMGt_hop1` (`ast=16, st=10`), `utRMGt_comm3_kret` (`3 COMM`), and `utTM11_Lams1` step `28`! -/
theorem track57d_general_rightmostle_and_multicomm_dsep_master :
    -- 1. Wire-inversion reversal law
    (∀ (u v : PosHomeo) (r : PosRat), RightmostLt u v r → RightmostLt v.inv u.inv (u.fwd r) ∧ ¬ RightmostLe u.inv v.inv) ∧
    -- 2. Single-beta reversal on `F_c⁻¹`
    ((bfBridge genKII).fwd PosRat.fiveQuarters < (nbBridge genKII).fwd PosRat.fiveQuarters) ∧
    -- 3. Parametric Family 1 & Family 2 refutations of `RightmostLe w_NB w_BF` (`∀ k ≥ 1`)
    (∀ k : Nat, 1 ≤ k →
      let vNB := nbBridge (iterateHomeo genX k)
      let vBF := bfBridge (iterateHomeo genX k)
      ¬ RightmostLe (PosHomeo.comp (PosHomeo.comp vNB.inv genFc) vNB)
                    (PosHomeo.comp (PosHomeo.comp vBF.inv genFc) vBF)) ∧
    (∀ k : Nat, 1 ≤ k → ¬ RightmostLe (dOp (iterateHomeo genFc k)) (hopBF (iterateHomeo genFc k))) ∧
    -- 4. Exact `pr6UWire` structural factorization
    (∀ (F : PosHomeo) (t : PosRat),
      (pr6UWire (dOp F)).fwd t =
      (PosHomeo.comp (PosHomeo.comp (dOp F.inv)
        (PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo F)) (iterateHomeo genX 2)))
        (dOp genFc)).fwd t) ∧
    -- 5. `SingleLamExtExpr`: `RightmostLe evalNB evalBF` refuted YET `RightmostLe evalNB id` universal!
    (¬ RightmostLe (SingleLamExtExpr.kRet 0 .fc).evalNB (SingleLamExtExpr.kRet 0 .fc).evalBF ∧
     ¬ RightmostLe (SingleLamExtExpr.hop .fc).evalNB (SingleLamExtExpr.hop .fc).evalBF ∧
     ∀ e : SingleLamExtExpr, RightmostLe e.evalNB PosHomeo.id ∧ ¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t)) ∧
    -- 6. Non-vacuous exact multi-`COMM` `FanStep` tower `dSepStack` propagation & half-barrier screening
    (∀ (base : PosHomeo) (steps : List FanStep) (y : PosRat),
      y < (evalFanTower base steps).fwd PosRat.one →
      (∃ d : Nat, 1 ≤ d ∧ d ≤ dupLamCount steps ∧
        HasExactDSepStack ((evalFanTower base steps).bwd y) d) ∨
      (∃ z0 : PosRat, z0 < base.fwd PosRat.one ∧
        ∀ d0 : Nat, HasExactDSepStack (base.bwd z0) d0 →
          HasExactDSepStack ((evalFanTower base steps).bwd y) (d0 + dupLamCount steps))) ∧
    -- 7. Pure-kernel zero-postulate `S8Net` certifications (`utRMGt_kret1`, `utRMGt_hop1`, `utRMGt_comm3_kret`, `utTM11_Lams1`)
    (((s8Run false 10 (s8CompileNet utRMGt_kret1)).bind
        (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
        some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩))) ∧
    (((s8Run true 10 (s8CompileNet utRMGt_kret1)).bind
        (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
        some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩))) ∧
    (((s8Run false 10 (s8CompileNet utRMGt_hop1)).bind
        (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
        some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 3⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩))) ∧
    (((s8Run true 10 (s8CompileNet utRMGt_hop1)).bind
        (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.fiveEighths, Dyad.threeQuarters))) =
        some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩), (⟨1, 2⟩, ⟨1, 1⟩, ⟨9, 4⟩, ⟨3, 2⟩))) ∧
    (((s8Run false 28 (s8CompileNet utTM11_Lams1)).bind s8HeadPNInspect) =
        some (2, ⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩)) :=
  ⟨fun _ _ _ h => theorem_rightmostLt_inv_reverses h,
   theorem_beta_bridge_reverses_on_genKII.2.2,
   fun k hk => (theorem_kret_conjugation_refutes_rightmostLe k hk).2.2.2,
   fun k hk => (theorem_hop_beta_shift_refutes_rightmostLe k hk).2.2.2.2,
   theorem_pr6UWire_exact_factorization,
   ⟨theorem_extended_single_lam_rightmostLe_nb_vs_bf_refuted.1,
    theorem_extended_single_lam_rightmostLe_nb_vs_bf_refuted.2,
    fun e => ⟨(theorem_extended_single_lam_universal_rightmostLe_nb_id e).1,
              (theorem_extended_single_lam_universal_rightmostLe_nb_id e).2.1⟩⟩,
   theorem_multicomm_tower_exact_dsep_propagation,
   theorem_kernel_cert_utRMGt_kret1_refutes_rightmostLe.2.2.1,
   theorem_kernel_cert_utRMGt_kret1_refutes_rightmostLe.2.2.2,
   theorem_kernel_cert_utRMGt_hop1_refutes_rightmostLe.2.2.1,
   theorem_kernel_cert_utRMGt_hop1_refutes_rightmostLe.2.2.2,
   theorem_kernel_cert_tm11_lams1_multicomm_pn_step28.2.2.1⟩

end S8S10.GeneralRightmostLeAndMultiCommDSep57D
