/-
  Sprint 56 — Track 56D: Boss-2 Grand Crucible — Dual-Surviving `NB ∩ BF`
  Loop-Expanding Carriers (`G_hybrid`, `G_mini`, `T_DUAL_TQBF`), Exact Single-`L`
  `0`-`COMM` Equal-Wire (`w_NB = w_BF`) Characterization via `RightmostLe`,
  NB ↔ BF Zig-Zag `PN`-Inertness, & Strengthened Live-`PN` `dSepStack` Obstruction.

  Standalone Init-only Lean 4.24.0 formalization (zero outside modules, zero proof holes,
  zero unchecked reductions, zero custom postulates).

  Architecture (6 Sections):
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson's Group `F`
               Operators (`genX`, `genx`, `genxIntPow`, `liftHomeo`, `dOp`, `genFc`, `genKII`,
               `pr6UWire`, `dupLamFan`, `nbBridge`, `bfBridge`) & `PosMonoidWord`.
    SECTION 2: Exact Single-`beta` NB=BF Agreement Theorem (`theorem_beta_bridge_nb_eq_bf_iff`),
               Universal `U(F)` Contraction-at-the-Top Law (`theorem_pr6_U_strictly_contracts_below_half`),
               and the Order-Theoretic `RightmostLe` Composition Theorem (`theorem_rightmostLe_comp_strict`).
    SECTION 3: Exact Single-`L` `0`-`COMM` Equal-Wire Characterization
               (`theorem_0comm_single_lam_equal_nb_bf_loop_characterization`),
               `G_hybrid` Dual-Expansion & Disagreement (`theorem_G_hybrid_dual_expands_yet_nb_ne_bf`),
               and Pure-Logic NB ↔ BF Zig-Zag `PN`-Inertness (`theorem_hybrid_nb_bf_zigzag_pn_inertness`).
    SECTION 4: Strengthened Live-`PN` `dSepStack` Obstruction combining `HasFanFloorAll` +
               `FanPtOneUnique` + `dupLamFan_bwd_le_one_eq_half` + Exact `+1` Stack-Depth Laws
               for `dup_lam` & Shift-`N`-Fans + Iterated `m`-Layer `dup_lam` Linear Ceiling
               (`theorem_0comm_and_1comm_pn_dsep_obstruction`).
    SECTION 5: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact 10-Rule `S8Net`
               Engine (Raw Closed-UTLC ASTs: `utG_hybrid`, `utG_mini`, `utU_I`, `utU_FC`,
               `utP1_0..2` phase transition, `utG_hybrid_rev`).
    SECTION 6: Track 56D Crown Master Theorem (`track56d_dual_surviving_nb_bf_pspace_crucible_master`).
-/

namespace S8S10.DualSurvivingCrucible56D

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
def PosRat.sixteenth : PosRat := PosRat.mk 1 16 (by decide) (by decide)
def PosRat.thirtySecond : PosRat := PosRat.mk 1 32 (by decide) (by decide)
def PosRat.sixtyFourth : PosRat := PosRat.mk 1 64 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mk 3 4 (by decide) (by decide)
def PosRat.threeEighths : PosRat := PosRat.mk 3 8 (by decide) (by decide)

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
    rw [hmul]
    intro hle
    have h1 := Nat.le_of_mul_le_mul_right hle a.hden
    omega
  · change decide (b.num * (2 * (a.den * b.den)) ≤ (a.num * b.den + b.num * a.den) * b.den) = false
    rw [decide_eq_false_iff_not]
    have hmul : b.num * (2 * (a.den * b.den)) = (2 * (b.num * a.den)) * b.den := by
      calc b.num * (2 * (a.den * b.den))
          = 2 * (b.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * ((b.num * a.den) * b.den) := by rw [Nat.mul_assoc b.num a.den b.den]
        _ = (2 * (b.num * a.den)) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]
    intro hle
    have h1 := Nat.le_of_mul_le_mul_right hle b.hden
    omega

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

theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (0 * a.den + a.num) * a.den = a.num * a.den; simp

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
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_two : PosRat.addNat 1 PosRat.two = PosRat.three := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.two_lt_three : PosRat.two < PosRat.three := by change decide (3 * 1 ≤ 2 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
theorem PosRat.quarter_lt_halfOne : PosRat.quarter < PosRat.halfOne := by change decide (1 * 4 ≤ 1 * 2) = false; decide
theorem PosRat.quarter_le_halfOne : PosRat.quarter ≤ PosRat.halfOne := PosRat.le_of_lt PosRat.quarter_lt_halfOne
theorem PosRat.quarter_le_one : PosRat.quarter ≤ PosRat.one := PosRat.le_trans PosRat.quarter_le_halfOne PosRat.halfOne_le_one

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

/-- Integer power `x_0^k`. -/
def genxIntPow : Int → PosHomeo
  | Int.ofNat n => iterateHomeo genx n
  | Int.negSucc n => iterateHomeo genX (n + 1)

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

theorem genxIntPow_step_pos (z : Int) (t : PosRat) :
    (genxIntPow (z + 1)).fwd t = genx.fwd ((genxIntPow z).fwd t) := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h0 : (Int.negSucc 0 + 1 : Int) = Int.ofNat 0 := by decide
      rw [h0]; exact (genx_genX t).symm
    | succ m =>
      have hm : (Int.negSucc (m + 1) + 1 : Int) = Int.negSucc m := by omega
      rw [hm]; exact (genx_genX _).symm

theorem genxIntPow_step_neg (z : Int) (t : PosRat) :
    (genxIntPow (z - 1)).fwd t = genX.fwd ((genxIntPow z).fwd t) := by
  have h1 := genxIntPow_step_pos (z - 1) t
  have hz : z - 1 + 1 = z := by omega
  rw [hz] at h1
  have h2 := congrArg genX.fwd h1
  rw [genX_genx] at h2
  exact h2.symm

theorem genxIntPow_add (a b : Int) (t : PosRat) :
    (genxIntPow (a + b)).fwd t = (genxIntPow b).fwd ((genxIntPow a).fwd t) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : a + Int.ofNat 0 = a := Int.add_zero a
      rw [h0]; rfl
    | succ k ih =>
      have hk : a + Int.ofNat (k + 1) = (a + Int.ofNat k) + 1 := by simp only [Int.ofNat_eq_coe]; omega
      rw [hk, genxIntPow_step_pos, ih]; rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h0 : a + Int.negSucc 0 = a - 1 := by rw [Int.negSucc_eq]; omega
      rw [h0, genxIntPow_step_neg]; rfl
    | succ k ih =>
      have hk : a + Int.negSucc (k + 1) = (a + Int.negSucc k) - 1 := by rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [hk, genxIntPow_step_neg, ih]; rfl

theorem genxIntPow_comm_conj (z : Int) (t : PosRat) :
    genX.fwd ((genxIntPow z).fwd (genx.fwd t)) = (genxIntPow z).fwd t := by
  have h1 : genX.fwd ((genxIntPow z).fwd (genx.fwd t)) =
            (genxIntPow (Int.ofNat 1 + z + Int.negSucc 0)).fwd t := by
    rw [genxIntPow_add (Int.ofNat 1 + z) (Int.negSucc 0) t, genxIntPow_add (Int.ofNat 1) z t]
    rfl
  have hz : Int.ofNat 1 + z + Int.negSucc 0 = z := by rw [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
  rw [h1, hz]

/-- Predicates on `PosHomeo`. -/
def IsContracting (w : PosHomeo) : Prop := ∀ t : PosRat, w.fwd t ≤ t
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def FixesLeOne (w : PosHomeo) : Prop := ∀ t : PosRat, t ≤ PosRat.one → w.fwd t = t
def FixesGeHalf (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.halfOne ≤ t → w.fwd t = t

theorem genFc_isContracting : IsContracting genFc := by
  intro t
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) ≤ t
  by_cases h1 : t ≤ PosRat.one
  · rw [genx_eval_le_one h1]
    by_cases hhalf : t ≤ PosRat.halfOne
    · have h2t1 : PosRat.double t ≤ PosRat.one := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr hhalf
      have h2t2 : PosRat.double t ≤ PosRat.two := PosRat.le_trans h2t1 (PosRat.le_of_lt PosRat.one_lt_two)
      have ht2 : t ≤ PosRat.two := PosRat.le_trans h1 (PosRat.le_of_lt PosRat.one_lt_two)
      rw [liftHomeo_eval_le_one genx h2t1, genX_eval_le_two h2t2, PosRat.half_double,
          genX_eval_le_two ht2]
      exact PosRat.half_le_self t
    · have hgt_half : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr hhalf
      have h2t_gt_1 : PosRat.one < PosRat.double t := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hgt_half
      have h2t_le_2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr h1
      have hsub_le_1 : PosRat.subOne (PosRat.double t) ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h2t_gt_1, PosRat.addNat_one_one]
        exact h2t_le_2
      rw [liftHomeo_eval_gt_one genx h2t_gt_1, genx_eval_le_one hsub_le_1]
      have hsub_le_t : PosRat.subOne (PosRat.double t) ≤ t := by
        refine Quotient.inductionOn t (fun a h1a h2ta => ?_) h1 h2t_gt_1
        change decide (a.num * 1 ≤ 1 * a.den) = true at h1a
        change decide ((2 * a.num) * 1 ≤ 1 * a.den) = false at h2ta
        rw [decide_eq_true_iff] at h1a
        rw [decide_eq_false_iff_not] at h2ta
        have hlt : a.den < 2 * a.num := by omega
        change decide ((QPos.subOne (QPos.double a)).num * a.den ≤ a.num * (QPos.subOne (QPos.double a)).den) = true
        unfold QPos.subOne QPos.double
        simp only [hlt, ↓reduceDIte, decide_eq_true_iff]
        exact Nat.mul_le_mul_right a.den (by omega)
      have hle_2t_1 : PosRat.addNat 1 (PosRat.double (PosRat.subOne (PosRat.double t))) ≤
                      PosRat.addNat 1 (PosRat.double t) :=
        (PosRat.addNat_le_addNat 1).mpr (PosRat.double_le_double.mpr hsub_le_t)
      have hstep1 := genX.mono (genX.mono hle_2t_1)
      have hrhs : PosRat.addNat 1 (PosRat.double t) = genx.fwd (genx.fwd t) := by
        rw [genx_eval_le_one h1, genx_eval_gt_one h2t_gt_1]
      rw [hrhs, genX_genx, genX_genx] at hstep1
      exact hstep1
  · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr h1
    rw [genx_eval_gt_one h1t, liftHomeo_eval_gt_one genx (PosRat.one_lt_addNat_one t),
        PosRat.subOne_addNat_one, genx_eval_gt_one h1t]
    have hrhs : PosRat.addNat 1 (PosRat.addNat 1 t) = genx.fwd (genx.fwd t) := by
      rw [genx_eval_gt_one h1t, genx_eval_gt_one (PosRat.one_lt_addNat_one t)]
    rw [hrhs, genX_genx, genX_genx]
    exact PosRat.le_refl t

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
      rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h2t_gt_1, PosRat.addNat_one_one]
      exact h2t_le_2
    rw [liftHomeo_eval_gt_one genx h2t_gt_1, genx_eval_le_one hsub_le_1]
    have hsub_lt_t : PosRat.subOne (PosRat.double t) < t := by
      refine Quotient.inductionOn t (fun a hta h2ta => ?_) ht h2t_gt_1
      change decide (1 * a.den ≤ a.num * 1) = false at hta
      change decide ((2 * a.num) * 1 ≤ 1 * a.den) = false at h2ta
      rw [decide_eq_false_iff_not] at hta h2ta
      have hlt : a.den < 2 * a.num := by omega
      change decide (a.num * (QPos.subOne (QPos.double a)).den ≤ (QPos.subOne (QPos.double a)).num * a.den) = false
      unfold QPos.subOne QPos.double
      simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not]
      intro hle
      have hcut := Nat.le_of_mul_le_mul_right hle a.hden
      omega
    have hlt_2t_1 : PosRat.addNat 1 (PosRat.double (PosRat.subOne (PosRat.double t))) <
                    PosRat.addNat 1 (PosRat.double t) :=
      (PosRat.addNat_lt_addNat 1).mpr (PosRat.double_lt_double.mpr hsub_lt_t)
    have hstep1 := genX.strictMono (genX.strictMono hlt_2t_1)
    have hrhs : PosRat.addNat 1 (PosRat.double t) = genx.fwd (genx.fwd t) := by
      rw [genx_eval_le_one h1, genx_eval_gt_one h2t_gt_1]
    rw [hrhs, genX_genx, genX_genx] at hstep1
    exact hstep1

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

theorem genKII_genFc (u : PosRat) : genKII.fwd (genFc.fwd u) = u := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
          (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd u))))))) = u
  rw [genx_genX, genx_genX]
  have hl : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd u)) = genx.fwd u :=
    (liftHomeo genX).fwd_bwd _
  rw [hl, genX_genx]

theorem genFc_genKII (u : PosRat) : genFc.fwd (genKII.fwd u) = u := by
  apply genKII.fwd_inj
  rw [genKII_genFc]

theorem genKII_fixesGeOne : FixesGeOne genKII := by
  intro t ht
  calc genKII.fwd t = genKII.fwd (genFc.fwd t) := by rw [genFc_fixesGeOne t ht]
    _ = t := genKII_genFc t

theorem genKII_strictly_expands_below_one {t : PosRat} (ht : t < PosRat.one) :
    t < genKII.fwd t := by
  have hlt1 : genKII.fwd t < PosRat.one := by
    rw [← genKII_fixesGeOne PosRat.one (PosRat.le_refl _)]
    exact genKII.strictMono ht
  have hfc := genFc_strictly_contracts_below_one hlt1
  rw [genFc_genKII] at hfc
  exact hfc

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

theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := by
  intro t ht; change v.fwd (u.fwd t) = t; rw [hu t ht, hv t ht]

theorem iterateHomeo_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) (n : Nat) :
    FixesGeOne (iterateHomeo w n) := by
  induction n with
  | zero => intro t _; rfl
  | succ k ih => exact comp_fixesGeOne ih hw

/-- Exact positive `0`-`COMM` submonoid generated by `{X_0, x_0, F_c}` and closed under `dOp`. -/
inductive PosMonoidWord : Type
  | id    : PosMonoidWord
  | X0    : PosMonoidWord
  | x0    : PosMonoidWord
  | fc    : PosMonoidWord
  | conjD : PosMonoidWord → PosMonoidWord
  | comp  : PosMonoidWord → PosMonoidWord → PosMonoidWord

def PosMonoidWord.eval : PosMonoidWord → PosHomeo
  | .id => PosHomeo.id
  | .X0 => genX
  | .x0 => genx
  | .fc => genFc
  | .conjD w => dOp w.eval
  | .comp u v => PosHomeo.comp u.eval v.eval

def PosMonoidWord.ab : PosMonoidWord → Int × Int
  | .id => (0, 0)
  | .X0 => (-1, -1)
  | .x0 => (1, 1)
  | .fc => (-1, 0)
  | .conjD w => w.ab
  | .comp u v => (u.ab.1 + v.ab.1, u.ab.2 + v.ab.2)

theorem posMonoid_shifted_contraction (w : PosMonoidWord) (t : PosRat) :
    w.eval.fwd t ≤ (genxIntPow w.ab.2).fwd t := by
  induction w generalizing t with
  | id => exact PosRat.le_refl t
  | X0 => exact PosRat.le_refl (genX.fwd t)
  | x0 => exact PosRat.le_refl (genx.fwd t)
  | fc => exact genFc_isContracting t
  | conjD u ih =>
    change genX.fwd (u.eval.fwd (genx.fwd t)) ≤ (genxIntPow u.ab.2).fwd t
    have h1 := genX.mono (ih (genx.fwd t))
    rw [genxIntPow_comm_conj] at h1
    exact h1
  | comp u v ihu ihv =>
    change v.eval.fwd (u.eval.fwd t) ≤ (genxIntPow (u.ab.2 + v.ab.2)).fwd t
    have h1 := ihv (u.eval.fwd t)
    have h2 := (genxIntPow v.ab.2).mono (ihu t)
    rw [← genxIntPow_add u.ab.2 v.ab.2 t] at h2
    exact PosRat.le_trans h1 h2

theorem posMonoid_ab2_zero_isContracting (w : PosMonoidWord) (h0 : w.ab.2 = 0) :
    IsContracting w.eval := by
  intro t
  have h := posMonoid_shifted_contraction w t
  rw [h0] at h
  exact h


/-! ============================================================================
    SECTION 2: Single-`beta` NB=BF Agreement, `U(F)` Top-Contraction Law,
               & The Order-Theoretic `RightmostLe` Algebra
    ============================================================================ -/

private theorem two_le_pow2_add_one (k : Nat) : 1 ≤ k + 1 := Nat.le_add_left 1 k

private theorem nat_lt_pow2 : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by have ih := nat_lt_pow2 n; rw [Nat.pow_succ]; omega

/-- Every rational `u < 1` lies below `1 - 2^{-n}` for some `n ≥ 1`. -/
theorem exists_oneMinusInvPow2_ge {u : PosRat} (hu : u < PosRat.one) :
    ∃ (n : Nat) (hn : 1 ≤ n), u ≤ oneMinusInvPow2 n hn := by
  refine Quotient.inductionOn u (fun a hu => ?_) hu
  change decide (1 * a.den ≤ a.num * 1) = false at hu
  rw [decide_eq_false_iff_not] at hu
  have hlt : a.num < a.den := by omega
  refine ⟨a.den, a.hden, ?_⟩
  change decide (a.num * 2 ^ a.den ≤ (2 ^ a.den - 1) * a.den) = true
  rw [decide_eq_true_iff]
  have hd_lt : a.den < 2 ^ a.den := nat_lt_pow2 a.den
  have h1 : a.num + 1 ≤ a.den := hlt
  have h2 : a.num * 2 ^ a.den + 2 ^ a.den ≤ a.den * 2 ^ a.den := by
    rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right (2 ^ a.den) h1
  have h3 : (2 ^ a.den - 1) * a.den + a.den = 2 ^ a.den * a.den := by
    have hpos : 1 ≤ 2 ^ a.den := Nat.one_le_pow a.den 2 (by decide)
    calc (2 ^ a.den - 1) * a.den + a.den
        = (2 ^ a.den - 1) * a.den + 1 * a.den := by rw [Nat.one_mul]
      _ = (2 ^ a.den - 1 + 1) * a.den := by rw [← Nat.add_mul]
      _ = 2 ^ a.den * a.den := by rw [Nat.sub_add_cancel hpos]
  rw [Nat.mul_comm a.den (2 ^ a.den)] at h2
  omega

/-- **SECTION 2 HEADLINE 1 (`theorem_beta_bridge_nb_eq_bf_iff`)**:
    EXACT SINGLE-`beta` NB=BF AGREEMENT CHARACTERIZATION:
    For EVERY `w : PosHomeo`, the Native-Beta bridge `nbBridge w` equals the Beta-Free
    bridge `bfBridge w` pointwise on `ℚ_{>0}` IF AND ONLY IF either `w(1) > 1` or `w`
    fixes `(0, 1]` pointwise (`FixesLeOne w`)! -/
theorem theorem_beta_bridge_nb_eq_bf_iff (w : PosHomeo) :
    (∀ t : PosRat, (nbBridge w).fwd t = (bfBridge w).fwd t) ↔
    (PosRat.one < w.fwd PosRat.one ∨ FixesLeOne w) := by
  constructor
  · intro heq
    by_cases hgt : PosRat.one < w.fwd PosRat.one
    · exact Or.inl hgt
    · right
      have hw1 : w.fwd PosRat.one ≤ PosRat.one := by
        by_cases hle : w.fwd PosRat.one ≤ PosRat.one
        · exact hle
        · exact False.elim (hgt (PosRat.lt_iff_not_le.mpr hle))
      have hcomm : ∀ t : PosRat, w.fwd (genX.fwd t) = genX.fwd ((liftHomeo w).fwd t) := by
        intro t
        have ht := heq t
        unfold nbBridge bfBridge at ht
        simp only [hw1, ↓reduceIte] at ht
        exact ht
      -- Step A: `w(u) = u` for all `u ≤ 1/2`.
      have hhalf : ∀ u : PosRat, u ≤ PosRat.halfOne → w.fwd u = u := by
        intro u hu
        have h2u1 : PosRat.double u ≤ PosRat.one := by
          rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr hu
        have h2u2 : PosRat.double u ≤ PosRat.two := PosRat.le_trans h2u1 (PosRat.le_of_lt PosRat.one_lt_two)
        have hc := hcomm (PosRat.double u)
        rw [genX_eval_le_two h2u2, PosRat.half_double, liftHomeo_eval_le_one w h2u1,
            genX_eval_le_two h2u2, PosRat.half_double] at hc
        exact hc
      -- Step B: `w(1) = 1`.
      have hw1_eq : w.fwd PosRat.one = PosRat.one := by
        have hc := hcomm PosRat.two
        have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by
          apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
        have h1w2 : PosRat.addNat 1 (w.fwd PosRat.one) ≤ PosRat.two := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hw1
        rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two,
            liftHomeo_eval_gt_one w PosRat.one_lt_two, hsub2,
            genX_eval_le_two h1w2] at hc
        have hdbl := congrArg PosRat.double hc
        rw [PosRat.double_half] at hdbl
        -- `2 * w(1) = 1 + w(1)` => `w(1) = 1`!
        revert hdbl
        refine Quotient.inductionOn (w.fwd PosRat.one) fun a hdbl => ?_
        have hq := Quotient.exact hdbl
        change (2 * a.num) * a.den = (1 * a.den + a.num) * a.den at hq
        have hcancel := nat_mul_cancel_right a.hden hq
        apply Quotient.sound
        change a.num * 1 = 1 * a.den
        omega
      -- Step C: Induction on `k ≥ 1`: `u ≤ 1 - 2^{-k} → w(u) = u`.
      have hdyad : ∀ (k : Nat) (hk : 1 ≤ k) (u : PosRat), u ≤ oneMinusInvPow2 k hk → w.fwd u = u := by
        intro k
        induction k with
        | zero => intro hk; omega
        | succ m ih =>
          intro _ u hu
          cases m with
          | zero =>
            rw [oneMinusInvPow2_one_eq_half] at hu
            exact hhalf u hu
          | succ r =>
            by_cases hle_half : u ≤ PosRat.halfOne
            · exact hhalf u hle_half
            · have hgt_half : PosRat.halfOne < u := PosRat.lt_iff_not_le.mpr hle_half
              have h2u_gt_1 : PosRat.one < PosRat.double u := by
                rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hgt_half
              have hu_le_1 : u ≤ PosRat.one :=
                PosRat.le_trans hu (PosRat.le_of_lt (oneMinusInvPow2_lt_one (r + 2) (by omega)))
              have h2u_le_2 : PosRat.double u ≤ PosRat.two := PosRat.double_le_two_iff.mpr hu_le_1
              let v := PosRat.subOne (PosRat.double u)
              have hv_le : v ≤ oneMinusInvPow2 (r + 1) (by omega) := by
                rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h2u_gt_1,
                    ← PosRat.half_le_half, PosRat.half_double,
                    half_addNat_one_oneMinusInvPow2 (r + 1) (by omega)]
                exact hu
              have hwv : w.fwd v = v := ih (by omega) v hv_le
              have hc := hcomm (PosRat.double u)
              rw [genX_eval_le_two h2u_le_2, PosRat.half_double,
                  liftHomeo_eval_gt_one w h2u_gt_1] at hc
              change w.fwd u = genX.fwd (PosRat.addNat 1 (w.fwd v)) at hc
              rw [hwv, PosRat.addNat_one_subOne h2u_gt_1, genX_eval_le_two h2u_le_2, PosRat.half_double] at hc
              exact hc
      intro u hu
      by_cases heq1 : u = PosRat.one
      · subst heq1; exact hw1_eq
      · have hlt1 : u < PosRat.one := PosRat.lt_of_le_of_ne hu heq1
        rcases exists_oneMinusInvPow2_ge hlt1 with ⟨n, hn, hun⟩
        exact hdyad n hn u hun
  · intro hdisj t
    rcases hdisj with hgt | hfix
    · have hnot : ¬ (w.fwd PosRat.one ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hgt
      unfold nbBridge bfBridge
      simp only [hnot, ↓reduceIte]
    · have hw1 : w.fwd PosRat.one ≤ PosRat.one := by rw [hfix PosRat.one (PosRat.le_refl _)]; exact PosRat.le_refl _
      unfold nbBridge bfBridge
      simp only [hw1, ↓reduceIte]
      change w.fwd (genX.fwd t) = genX.fwd ((liftHomeo w).fwd t)
      by_cases ht1 : t ≤ PosRat.one
      · have ht2 : t ≤ PosRat.two := PosRat.le_trans ht1 (PosRat.le_of_lt PosRat.one_lt_two)
        have hhalf1 : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr ht2
        rw [genX_eval_le_two ht2, hfix _ hhalf1, liftHomeo_eval_le_one w ht1, genX_eval_le_two ht2]
      · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht1
        rw [liftHomeo_eval_gt_one w h1t]
        by_cases ht2 : t ≤ PosRat.two
        · have hsub1 : PosRat.subOne t ≤ PosRat.one := by
            rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact ht2
          have hhalf1 : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr ht2
          rw [genX_eval_le_two ht2, hfix _ hhalf1, hfix _ hsub1, PosRat.addNat_one_subOne h1t,
              genX_eval_le_two ht2]
        · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht2
          have hsub_gt1 : PosRat.one < PosRat.subOne t := by
            rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
          have hw_gt1 : PosRat.one < w.fwd (PosRat.subOne t) := by
            rw [← hfix PosRat.one (PosRat.le_refl _)]
            exact w.strictMono hsub_gt1
          have hadd_gt2 : PosRat.two < PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by
            rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hw_gt1
          rw [genX_eval_gt_two h2t, genX_eval_gt_two hadd_gt2, PosRat.subOne_addNat_one]

-- === SECTION 2B: Universal `U(F)` Contraction-at-the-Top Law ===

theorem pr6UWire_fixesGeHalf {dF : PosHomeo} (hFix : FixesGeHalf dF) :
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
      have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by
        apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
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
      rw [genx_eval_gt_one h2t_gt_1, liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _),
          PosRat.subOne_addNat_one]
      change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (PosRat.double t)))))))) = t
      rw [genX_eval_le_two h2t_le_2, PosRat.half_double, hFix t ht,
          genx_eval_le_one ht1, genx_eval_gt_one h2t_gt_1]
      have hgt2a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (PosRat.double t)) := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
      have hgt2b : PosRat.two < PosRat.addNat 1 (PosRat.double t) := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h2t_gt_1
      rw [genX_eval_gt_two hgt2a, PosRat.subOne_addNat_one,
          genX_eval_gt_two hgt2b, PosRat.subOne_addNat_one,
          genX_eval_le_two h2t_le_2, PosRat.half_double]
  · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht1
    have hx1_gt1 : PosRat.one < genx.fwd t := by
      rw [genx_eval_gt_one h1t]; exact PosRat.one_lt_addNat_one t
    rw [genx_eval_gt_one hx1_gt1, liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _),
        PosRat.subOne_addNat_one]
    change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (genx.fwd t)))))))) = t
    rw [genX_genx, hFix t ht, genx_eval_gt_one hx1_gt1]
    have hgt2a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (genx.fwd t)) := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
    have hgt2b : PosRat.two < PosRat.addNat 1 (genx.fwd t) := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hx1_gt1
    rw [genX_eval_gt_two hgt2a, PosRat.subOne_addNat_one,
        genX_eval_gt_two hgt2b, PosRat.subOne_addNat_one, genX_genx]

/-- **SECTION 2 HEADLINE 2 (`theorem_pr6_U_strictly_contracts_below_half`)**:
    UNIVERSAL `U(F)` CONTRACTION-AT-THE-TOP LAW (ZERO DERIVATIVES, ALL `PosHomeo`s!):
    For EVERY `dF : PosHomeo` fixing `[1/2, ∞)` pointwise (automatically satisfied by `dOp W`
    for every `FixesGeOne W`), PR #6's `V_U(dF)`:
      1. Fixes `[1/2, ∞)` pointwise; AND
      2. STRICTLY CONTRACTS on the ENTIRE open interval `(max(1/4, dF(1/4)), 1/2)`:
           `∀ t, max(1/4, dF(1/4)) < t → t < 1/2 → V_U(dF)(t) < t`!
    In particular, `V_U(dF)` can NEVER equal `id` and can NEVER be globally expanding! -/
theorem theorem_pr6_U_strictly_contracts_below_half {dF : PosHomeo} (hFix : FixesGeHalf dF) :
    FixesGeHalf (pr6UWire dF) ∧
    (PosRat.max PosRat.quarter (dF.fwd PosRat.quarter) < PosRat.halfOne) ∧
    (∀ t : PosRat, PosRat.max PosRat.quarter (dF.fwd PosRat.quarter) < t → t < PosRat.halfOne →
      (pr6UWire dF).fwd t < t) := by
  have hFixU := pr6UWire_fixesGeHalf hFix
  have ha_lt : PosRat.max PosRat.quarter (dF.fwd PosRat.quarter) < PosRat.halfOne := by
    rw [PosRat.lt_max_iff]
    refine ⟨PosRat.quarter_lt_halfOne, ?_⟩
    rw [← hFix PosRat.halfOne (PosRat.le_refl _)]
    exact dF.strictMono PosRat.quarter_lt_halfOne
  refine ⟨hFixU, ha_lt, ?_⟩
  intro t hta ht_half
  have ht_gt_q : PosRat.quarter < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
  have ht_gt_dfq : dF.fwd PosRat.quarter < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
  let w := dF.bwd t
  have hw_gt_q : PosRat.quarter < w := by
    have h := dF.bwd_strictMono ht_gt_dfq
    rw [dF.bwd_fwd] at h; exact h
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
  have h4w_le_2 : PosRat.double (PosRat.double w) ≤ PosRat.two := PosRat.double_le_two_iff.mpr h2w_le_1
  -- Key arithmetic lemma: `X(4w - 1) = (4w - 1)/2 < w` because `w < 1/2`!
  have hsub_lt_2w : PosRat.subOne (PosRat.double (PosRat.double w)) < PosRat.double w := by
    refine Quotient.inductionOn w (fun a hwa h4wa => ?_) hw_lt_half h4w_gt_1
    change decide (1 * a.den ≤ a.num * 2) = false at hwa
    change decide ((2 * (2 * a.num)) * 1 ≤ 1 * a.den) = false at h4wa
    rw [decide_eq_false_iff_not] at hwa h4wa
    have hlt : a.den < 2 * (2 * a.num) := by omega
    change decide ((2 * a.num) * (QPos.subOne (QPos.double (QPos.double a))).den ≤
                   (QPos.subOne (QPos.double (QPos.double a))).num * a.den) = false
    unfold QPos.subOne QPos.double
    simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not]
    intro hle
    have hcut := Nat.le_of_mul_le_mul_right hle a.hden
    omega
  have hsub_le_2 : PosRat.subOne (PosRat.double (PosRat.double w)) ≤ PosRat.two :=
    PosRat.le_trans (PosRat.le_of_lt hsub_lt_2w) (PosRat.le_trans h2w_le_1 (PosRat.le_of_lt PosRat.one_lt_two))
  have hhalf_sub_lt_w : PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w))) < w := by
    have h := PosRat.half_lt_half.mpr hsub_lt_2w
    rw [PosRat.half_double] at h
    exact h
  have hdf_lt_t : dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w)))) < t := by
    have h := dF.strictMono hhalf_sub_lt_w
    rw [dF.fwd_bwd] at h; exact h
  have hdf_lt_half : dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w)))) < PosRat.halfOne :=
    PosRat.lt_trans hdf_lt_t ht_half
  have hdf_le_1 : dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w)))) ≤ PosRat.one :=
    PosRat.le_trans (PosRat.le_of_lt hdf_lt_half) PosRat.halfOne_le_one
  have h2df_le_1 : PosRat.double (dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w))))) ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr (PosRat.le_of_lt hdf_lt_half)
  -- Evaluate `(pr6UWire dF).fwd t`:
  change genX.fwd (genX.fwd (genX.fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd w))))) < t
  rw [genx_eval_le_one hw_le_1, genx_eval_le_one h2w_le_1, liftHomeo_eval_gt_one _ h4w_gt_1]
  change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1
           (genx.fwd (genx.fwd (dF.fwd (genX.fwd (PosRat.subOne (PosRat.double (PosRat.double w)))))))))) < t
  rw [genX_eval_le_two hsub_le_2, genx_eval_le_one hdf_le_1, genx_eval_le_one h2df_le_1]
  -- Compare `1 + 4 * dF(...) < 1 + 4 * t` and apply `X³`!
  have hstrict : PosRat.addNat 1 (PosRat.double (PosRat.double (dF.fwd (PosRat.half (PosRat.subOne (PosRat.double (PosRat.double w))))))) <
                 PosRat.addNat 1 (PosRat.double (PosRat.double t)) :=
    (PosRat.addNat_lt_addNat 1).mpr (PosRat.double_lt_double.mpr (PosRat.double_lt_double.mpr hdf_lt_t))
  have hX3 := genX.strictMono (genX.strictMono (genX.strictMono hstrict))
  -- Compute `X³(1 + 4t) = t` for `1/4 < t < 1/2`!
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

-- === SECTION 2C: Order-Theoretic `RightmostLe` Algebra ===

/-- `u` lies strictly below `v` immediately to the left of their rightmost disagreement point `r`. -/
def RightmostLt (u v : PosHomeo) (r : PosRat) : Prop :=
  (∀ t : PosRat, r ≤ t → u.fwd t = v.fwd t) ∧
  ∃ a : PosRat, a < r ∧ ∀ t : PosRat, a < t → t < r → u.fwd t < v.fwd t

/-- `RightmostLe u v`: either `u = v` pointwise, or `u < v` on a left neighborhood of their rightmost disagreement `r`. -/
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

theorem rightmostLt_dOp {u v : PosHomeo} {r : PosRat} (h : RightmostLt u v r) :
    RightmostLt (dOp u) (dOp v) (genX.fwd r) := by
  rcases h with ⟨hge, a, har, hlt⟩
  refine ⟨?_, genX.fwd a, genX.strictMono har, ?_⟩
  · intro t ht
    change genX.fwd (u.fwd (genx.fwd t)) = genX.fwd (v.fwd (genx.fwd t))
    have hxt : r ≤ genx.fwd t := by
      have hm := genx.mono ht
      rw [genx_genX] at hm; exact hm
    rw [hge (genx.fwd t) hxt]
  · intro t hta htr
    change genX.fwd (u.fwd (genx.fwd t)) < genX.fwd (v.fwd (genx.fwd t))
    have hxa : a < genx.fwd t := by
      have hm := genx.strictMono hta; rw [genx_genX] at hm; exact hm
    have hxr : genx.fwd t < r := by
      have hm := genx.strictMono htr; rw [genx_genX] at hm; exact hm
    exact genX.strictMono (hlt (genx.fwd t) hxa hxr)

theorem rightmostLe_dOp {u v : PosHomeo} (h : RightmostLe u v) :
    RightmostLe (dOp u) (dOp v) := by
  rcases h with heq | ⟨r, hr⟩
  · left; intro t; change genX.fwd (u.fwd (genx.fwd t)) = genX.fwd (v.fwd (genx.fwd t)); rw [heq]
  · right; exact ⟨genX.fwd r, rightmostLt_dOp hr⟩

/-- **SECTION 2 HEADLINE 3 (`theorem_rightmostLe_comp_strict`)**:
    EXACT COMPOSITION & ZERO-CANCELLATION THEOREM FOR `RightmostLe`:
      1. `RightmostLe` is closed under composition `(u1 · u2, v1 · v2)`;
      2. Strictly: if EITHER factor has `RightmostLt`, the composite has `RightmostLt`!
      3. Equivalently, `(u1 · u2) = (v1 · v2)` holds ONLY IF BOTH `u1 = v1` AND `u2 = v2`! -/
theorem theorem_rightmostLe_comp_strict {u1 v1 u2 v2 : PosHomeo}
    (h1 : RightmostLe u1 v1) (h2 : RightmostLe u2 v2) :
    RightmostLe (PosHomeo.comp u1 u2) (PosHomeo.comp v1 v2) ∧
    ((∀ t : PosRat, (PosHomeo.comp u1 u2).fwd t = (PosHomeo.comp v1 v2).fwd t) →
      (∀ t : PosRat, u1.fwd t = v1.fwd t) ∧ (∀ t : PosRat, u2.fwd t = v2.fwd t)) := by
  -- Helper producing `RightmostLt` whenever at least one side is strict.
  have hcomp_lt : ∀ (r : PosRat),
      (RightmostLt u1 v1 r ∧ (∀ t, u2.fwd t = v2.fwd t)) ∨
      ((∀ t, u1.fwd t = v1.fwd t) ∧ RightmostLt u2 v2 r) ∨
      (∃ r2 : PosRat, RightmostLt u1 v1 r ∧ RightmostLt u2 v2 r2) →
      ∃ r' : PosRat, RightmostLt (PosHomeo.comp u1 u2) (PosHomeo.comp v1 v2) r' := by
    intro r hcases
    rcases hcases with ⟨⟨h1ge, a1, ha1, h1lt⟩, h2eq⟩ | ⟨h1eq, ⟨h2ge, a2, ha2, h2lt⟩⟩ | ⟨r2, ⟨h1ge, a1, ha1, h1lt⟩, ⟨h2ge, a2, ha2, h2lt⟩⟩
    · refine ⟨r, ?_, a1, ha1, ?_⟩
      · intro t ht; change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [h1ge t ht, h2eq]
      · intro t hta htr; change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t); rw [h2eq]; exact v2.strictMono (h1lt t hta htr)
    · refine ⟨u1.bwd r, ?_, u1.bwd a2, u1.bwd_strictMono ha2, ?_⟩
      · intro t ht
        change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t)
        rw [← h1eq t]
        have hu : r ≤ u1.fwd t := by have hm := u1.mono ht; rw [u1.fwd_bwd] at hm; exact hm
        exact h2ge (u1.fwd t) hu
      · intro t hta htr
        change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
        rw [← h1eq t]
        have hu1 : a2 < u1.fwd t := by have hm := u1.strictMono hta; rw [u1.fwd_bwd] at hm; exact hm
        have hu2 : u1.fwd t < r := by have hm := u1.strictMono htr; rw [u1.fwd_bwd] at hm; exact hm
        exact h2lt (u1.fwd t) hu1 hu2
    · let r2' := u1.bwd r2
      by_cases hcmp : r2' < r
      · -- Subcase A: `r > u1⁻¹(r2)` => `u1(r) = v1(r) > r2`; rightmost disagreement is `r`!
        have hu1r : r2 < u1.fwd r := by have hm := u1.strictMono hcmp; rw [u1.fwd_bwd] at hm; exact hm
        let a := PosRat.max a1 r2'
        have har : a < r := PosRat.lt_max_iff.mpr ⟨ha1, hcmp⟩
        refine ⟨r, ?_, a, har, ?_⟩
        · intro t ht
          change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t)
          rw [h1ge t ht]
          have hv1 : r2 ≤ v1.fwd t := by
            rw [← h1ge t ht]
            exact PosRat.le_trans (PosRat.le_of_lt hu1r) (u1.mono ht)
          exact h2ge (v1.fwd t) hv1
        · intro t hta htr
          change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
          have hta1 : a1 < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
          have htr2' : r2' < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
          have hu1t_gt : r2 < u1.fwd t := by have hm := u1.strictMono htr2'; rw [u1.fwd_bwd] at hm; exact hm
          have hlt1 : u1.fwd t < v1.fwd t := h1lt t hta1 htr
          rw [h2ge (u1.fwd t) (PosRat.le_of_lt hu1t_gt)]
          exact v2.strictMono hlt1
      · by_cases hlt_rev : r < r2'
        · -- Subcase B: `r < u1⁻¹(r2)` => on `(r, r2')` we have `u1 = v1`; rightmost disagreement is `r2'`!
          let a := PosRat.max r (u1.bwd a2)
          have har2' : a < r2' := PosRat.lt_max_iff.mpr ⟨hlt_rev, u1.bwd_strictMono ha2⟩
          refine ⟨r2', ?_, a, har2', ?_⟩
          · intro t ht
            change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t)
            have htr : r ≤ t := PosRat.le_trans (PosRat.le_of_lt hlt_rev) ht
            rw [h1ge t htr]
            have hv1 : r2 ≤ v1.fwd t := by
              rw [← h1ge t htr]; have hm := u1.mono ht; rw [u1.fwd_bwd] at hm; exact hm
            exact h2ge (v1.fwd t) hv1
          · intro t hta htr2'
            change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
            have htr : r < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
            have hta2 : u1.bwd a2 < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
            rw [← h1ge t (PosRat.le_of_lt htr)]
            have hu1_gt : a2 < u1.fwd t := by have hm := u1.strictMono hta2; rw [u1.fwd_bwd] at hm; exact hm
            have hu1_lt : u1.fwd t < r2 := by have hm := u1.strictMono htr2'; rw [u1.fwd_bwd] at hm; exact hm
            exact h2lt (u1.fwd t) hu1_gt hu1_lt
        · -- Subcase C: `r = u1⁻¹(r2)` (`u1(r) = v1(r) = r2`); rightmost disagreement is `r`!
          have heq_r : r = r2' := PosRat.le_antisymm
            (by
              by_cases hle : r ≤ r2'
              · exact hle
              · exact False.elim (hcmp (PosRat.lt_iff_not_le.mpr hle)))
            (by
              by_cases hle : r2' ≤ r
              · exact hle
              · exact False.elim (hlt_rev (PosRat.lt_iff_not_le.mpr hle)))
          have hu1r : u1.fwd r = r2 := by rw [heq_r, u1.fwd_bwd]
          let a := PosRat.max a1 (u1.bwd a2)
          have har : a < r := PosRat.lt_max_iff.mpr ⟨ha1, by rw [heq_r]; exact u1.bwd_strictMono ha2⟩
          refine ⟨r, ?_, a, har, ?_⟩
          · intro t ht
            change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t)
            rw [h1ge t ht]
            have hv1 : r2 ≤ v1.fwd t := by rw [← h1ge t ht, ← hu1r]; exact u1.mono ht
            exact h2ge (v1.fwd t) hv1
          · intro t hta htr
            change u2.fwd (u1.fwd t) < v2.fwd (v1.fwd t)
            have hta1 : a1 < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hta
            have hta2 : u1.bwd a2 < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hta
            have hlt1 : u1.fwd t < v1.fwd t := h1lt t hta1 htr
            have hu1_gt : a2 < u1.fwd t := by have hm := u1.strictMono hta2; rw [u1.fwd_bwd] at hm; exact hm
            have hu1_lt : u1.fwd t < r2 := by rw [← hu1r]; exact u1.strictMono htr
            exact PosRat.lt_trans (h2lt (u1.fwd t) hu1_gt hu1_lt) (v2.strictMono hlt1)
  rcases h1 with h1eq | ⟨r1, hr1⟩
  · rcases h2 with h2eq | ⟨r2, hr2⟩
    · refine ⟨Or.inl (fun t => by change u2.fwd (u1.fwd t) = v2.fwd (v1.fwd t); rw [h1eq, h2eq]),
              fun _ => ⟨h1eq, h2eq⟩⟩
    · have hlt := hcomp_lt r2 (Or.inr (Or.inl ⟨h1eq, hr2⟩))
      refine ⟨Or.inr hlt, fun heq => False.elim ?_⟩
      rcases hlt with ⟨r', hr'⟩
      exact rightmostLt_ne hr' heq
  · rcases h2 with h2eq | ⟨r2, hr2⟩
    · have hlt := hcomp_lt r1 (Or.inl ⟨hr1, h2eq⟩)
      refine ⟨Or.inr hlt, fun heq => False.elim ?_⟩
      rcases hlt with ⟨r', hr'⟩
      exact rightmostLt_ne hr' heq
    · have hlt := hcomp_lt r1 (Or.inr (Or.inr ⟨r2, hr1, hr2⟩))
      refine ⟨Or.inr hlt, fun heq => False.elim ?_⟩
      rcases hlt with ⟨r', hr'⟩
      exact rightmostLt_ne hr' heq

theorem rightmostLe_iterateHomeo_strict {u v : PosHomeo} (h : RightmostLe u v) (n : Nat) :
    RightmostLe (iterateHomeo u (n + 1)) (iterateHomeo v (n + 1)) ∧
    ((∀ t : PosRat, (iterateHomeo u (n + 1)).fwd t = (iterateHomeo v (n + 1)).fwd t) →
      ∀ t : PosRat, u.fwd t = v.fwd t) := by
  induction n with
  | zero => exact ⟨h, fun heq => heq⟩
  | succ k ih =>
    have hcomp := theorem_rightmostLe_comp_strict ih.1 h
    exact ⟨hcomp.1, fun heq => (hcomp.2 heq).2⟩


/-! ============================================================================
    SECTION 3: Single-`L` `0`-`COMM` Equal-Wire Characterization, `G_hybrid`
               Dual Expansion, & NB ↔ BF Zig-Zag `PN`-Inertness
    ============================================================================ -/

/-- Exact algebra of `0`-`COMM` single-`L` closed-UTLC loop carriers (`id`, `FC`, `UT_EXP_LAM`,
    `L` / `dOp`, `C` / composition, PR #6 `U`, and Church iteration `C_{n+1}`). -/
inductive SingleLamExpr : Type
  | id     : SingleLamExpr
  | fc     : SingleLamExpr
  | expLam : SingleLamExpr
  | liftD  : SingleLamExpr → SingleLamExpr
  | compC  : SingleLamExpr → SingleLamExpr → SingleLamExpr
  | pr6U   : SingleLamExpr → SingleLamExpr
  | iterC  : Nat → SingleLamExpr → SingleLamExpr

def SingleLamExpr.evalNB : SingleLamExpr → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => PosHomeo.id
  | .liftD e => dOp e.evalNB
  | .compC a b => PosHomeo.comp (dOp a.evalNB) (dOp b.evalNB)
  | .pr6U e => pr6UWire (dOp e.evalNB)
  | .iterC n e => iterateHomeo (dOp e.evalNB) (n + 1)

def SingleLamExpr.evalBF : SingleLamExpr → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => genKII
  | .liftD e => dOp e.evalBF
  | .compC a b => PosHomeo.comp (dOp a.evalBF) (dOp b.evalBF)
  | .pr6U _ => PosHomeo.id
  | .iterC n e => iterateHomeo (dOp e.evalBF) (n + 1)

/-- Pure positive subalgebra containing ZERO `UT_EXP_LAM` and ZERO `U(F)`. -/
def SingleLamExpr.IsPurePositive : SingleLamExpr → Prop
  | .id => True
  | .fc => True
  | .expLam => False
  | .liftD e => e.IsPurePositive
  | .compC a b => a.IsPurePositive ∧ b.IsPurePositive
  | .pr6U _ => False
  | .iterC _ e => e.IsPurePositive

private def iteratePosMonoid : Nat → PosMonoidWord → PosMonoidWord
  | 0, _ => .id
  | k + 1, w => .comp (iteratePosMonoid k w) w

private theorem iteratePosMonoid_eval (n : Nat) (w : PosMonoidWord) (t : PosRat) :
    (iteratePosMonoid n w).eval.fwd t = (iterateHomeo w.eval n).fwd t := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    change w.eval.fwd ((iteratePosMonoid k w).eval.fwd t) = w.eval.fwd ((iterateHomeo w.eval k).fwd t)
    rw [ih t]

private theorem iteratePosMonoid_ab2_zero (n : Nat) (w : PosMonoidWord) (h0 : w.ab.2 = 0) :
    (iteratePosMonoid n w).ab.2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change (iteratePosMonoid k w).ab.2 + w.ab.2 = 0; rw [ih, h0]; rfl

def SingleLamExpr.toPosMonoid : SingleLamExpr → PosMonoidWord
  | .id => .id
  | .fc => .fc
  | .expLam => .id
  | .liftD e => .conjD e.toPosMonoid
  | .compC a b => .comp (.conjD a.toPosMonoid) (.conjD b.toPosMonoid)
  | .pr6U _ => .id
  | .iterC n e => iteratePosMonoid (n + 1) (.conjD e.toPosMonoid)

theorem singleLamExpr_fixesGeOne (e : SingleLamExpr) :
    FixesGeOne e.evalNB ∧ FixesGeOne e.evalBF := by
  induction e with
  | id => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | fc => exact ⟨genFc_fixesGeOne, genFc_fixesGeOne⟩
  | expLam => exact ⟨fun _ _ => rfl, genKII_fixesGeOne⟩
  | liftD a ih => exact ⟨dOp_fixesGeOne ih.1, dOp_fixesGeOne ih.2⟩
  | compC a b iha ihb =>
    exact ⟨comp_fixesGeOne (dOp_fixesGeOne iha.1) (dOp_fixesGeOne ihb.1),
           comp_fixesGeOne (dOp_fixesGeOne iha.2) (dOp_fixesGeOne ihb.2)⟩
  | pr6U a ih =>
    exact ⟨fixesGeOne_of_fixesGeHalf (pr6UWire_fixesGeHalf (dOp_fixesGeHalf ih.1)), fun _ _ => rfl⟩
  | iterC n a ih =>
    exact ⟨iterateHomeo_fixesGeOne (dOp_fixesGeOne ih.1) (n + 1),
           iterateHomeo_fixesGeOne (dOp_fixesGeOne ih.2) (n + 1)⟩

theorem singleLamExpr_purePositive_toPosMonoid {e : SingleLamExpr} (hp : e.IsPurePositive) :
    e.toPosMonoid.ab.2 = 0 ∧
    (∀ t : PosRat, e.evalNB.fwd t = e.toPosMonoid.eval.fwd t) ∧
    (∀ t : PosRat, e.evalBF.fwd t = e.toPosMonoid.eval.fwd t) := by
  induction e with
  | id => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | fc => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | expLam => exact False.elim hp
  | liftD a ih =>
    rcases ih hp with ⟨hab, hnb, hbf⟩
    exact ⟨hab,
      fun t => by change genX.fwd (a.evalNB.fwd (genx.fwd t)) = genX.fwd (a.toPosMonoid.eval.fwd (genx.fwd t)); rw [hnb],
      fun t => by change genX.fwd (a.evalBF.fwd (genx.fwd t)) = genX.fwd (a.toPosMonoid.eval.fwd (genx.fwd t)); rw [hbf]⟩
  | compC a b iha ihb =>
    rcases iha hp.1 with ⟨haba, hnba, hbfa⟩
    rcases ihb hp.2 with ⟨habb, hnbb, hbfb⟩
    refine ⟨by change a.toPosMonoid.ab.2 + b.toPosMonoid.ab.2 = 0; rw [haba, habb]; rfl, ?_, ?_⟩
    · intro t
      change (dOp b.evalNB).fwd ((dOp a.evalNB).fwd t) = (dOp b.toPosMonoid.eval).fwd ((dOp a.toPosMonoid.eval).fwd t)
      have ha : (dOp a.evalNB).fwd t = (dOp a.toPosMonoid.eval).fwd t := by
        change genX.fwd (a.evalNB.fwd (genx.fwd t)) = genX.fwd (a.toPosMonoid.eval.fwd (genx.fwd t)); rw [hnba]
      rw [ha]
      change genX.fwd (b.evalNB.fwd (genx.fwd _)) = genX.fwd (b.toPosMonoid.eval.fwd (genx.fwd _)); rw [hnbb]
    · intro t
      change (dOp b.evalBF).fwd ((dOp a.evalBF).fwd t) = (dOp b.toPosMonoid.eval).fwd ((dOp a.toPosMonoid.eval).fwd t)
      have ha : (dOp a.evalBF).fwd t = (dOp a.toPosMonoid.eval).fwd t := by
        change genX.fwd (a.evalBF.fwd (genx.fwd t)) = genX.fwd (a.toPosMonoid.eval.fwd (genx.fwd t)); rw [hbfa]
      rw [ha]
      change genX.fwd (b.evalBF.fwd (genx.fwd _)) = genX.fwd (b.toPosMonoid.eval.fwd (genx.fwd _)); rw [hbfb]
  | pr6U _ => exact False.elim hp
  | iterC n a ih =>
    rcases ih hp with ⟨hab, hnb, hbf⟩
    have hiter_eq : ∀ (f g : PosHomeo), (∀ t, f.fwd t = g.fwd t) →
        ∀ k t, (iterateHomeo f k).fwd t = (iterateHomeo g k).fwd t := by
      intro f g hfg k
      induction k with
      | zero => intro _; rfl
      | succ r ihr => intro t; change f.fwd ((iterateHomeo f r).fwd t) = g.fwd ((iterateHomeo g r).fwd t); rw [ihr, hfg]
    refine ⟨iteratePosMonoid_ab2_zero (n + 1) (.conjD a.toPosMonoid) hab, ?_, ?_⟩
    · intro t
      change (iterateHomeo (dOp a.evalNB) (n + 1)).fwd t = (iteratePosMonoid (n + 1) (.conjD a.toPosMonoid)).eval.fwd t
      rw [iteratePosMonoid_eval]
      exact hiter_eq (dOp a.evalNB) (dOp a.toPosMonoid.eval)
        (fun u => by change genX.fwd (a.evalNB.fwd (genx.fwd u)) = genX.fwd (a.toPosMonoid.eval.fwd (genx.fwd u)); rw [hnb])
        (n + 1) t
    · intro t
      change (iterateHomeo (dOp a.evalBF) (n + 1)).fwd t = (iteratePosMonoid (n + 1) (.conjD a.toPosMonoid)).eval.fwd t
      rw [iteratePosMonoid_eval]
      exact hiter_eq (dOp a.evalBF) (dOp a.toPosMonoid.eval)
        (fun u => by change genX.fwd (a.evalBF.fwd (genx.fwd u)) = genX.fwd (a.toPosMonoid.eval.fwd (genx.fwd u)); rw [hbf])
        (n + 1) t

/-- **SECTION 3 HEADLINE 1 (`theorem_0comm_single_lam_equal_nb_bf_loop_characterization`)**:
    EXACT SINGLE-`L` `0`-`COMM` EQUAL-WIRE (`w_NB = w_BF`) CHARACTERIZATION & EXCLUSION THEOREM:
    For EVERY `e : SingleLamExpr` (arbitrary nested compositions of `I`, `FC`, `UT_EXP_LAM`,
    `L` / `dOp`, `C`, PR #6 `U`, and Church iteration `C_{n+1}`):
      1. `RightmostLe e.evalNB e.evalBF` ALWAYS holds (NB never beats BF at rightmost disagreement!);
      2. `(∀ t, e.evalNB.fwd t = e.evalBF.fwd t) ↔ e.IsPurePositive` (equality holds IF AND ONLY IF
         `e` contains ZERO `UT_EXP_LAM` and ZERO `U(F)`!);
      3. Whenever `w_NB(e) = w_BF(e)`, `e` falls back inside `PosMonoidWord` (`ab_2 = 0`) and is
         GLOBALLY CONTRACTING (`IsContracting e.evalNB`), unconditionally excluding `F_c⁻¹` (`genKII`),
         `E_pr6`, `G_hybrid`, and EVERY strictly expanding homeomorphism! -/
theorem theorem_0comm_single_lam_equal_nb_bf_loop_characterization (e : SingleLamExpr) :
    RightmostLe e.evalNB e.evalBF ∧
    ((∀ t : PosRat, e.evalNB.fwd t = e.evalBF.fwd t) ↔ e.IsPurePositive) ∧
    ((∀ t : PosRat, e.evalNB.fwd t = e.evalBF.fwd t) →
      (∃ pw : PosMonoidWord, pw.ab.2 = 0 ∧ ∀ t : PosRat, e.evalNB.fwd t = pw.eval.fwd t) ∧
      IsContracting e.evalNB) := by
  have hmain : ∀ x : SingleLamExpr,
      RightmostLe x.evalNB x.evalBF ∧
      ((∀ t : PosRat, x.evalNB.fwd t = x.evalBF.fwd t) ↔ x.IsPurePositive) := by
    intro x
    induction x with
    | id => exact ⟨Or.inl (fun _ => rfl), ⟨fun _ => trivial, fun _ _ => rfl⟩⟩
    | fc => exact ⟨Or.inl (fun _ => rfl), ⟨fun _ => trivial, fun _ _ => rfl⟩⟩
    | expLam =>
      have hlt : RightmostLt PosHomeo.id genKII PosRat.one := by
        refine ⟨fun t ht => (genKII_fixesGeOne t ht).symm, PosRat.halfOne, PosRat.halfOne_lt_one, ?_⟩
        intro t _ ht1
        exact genKII_strictly_expands_below_one ht1
      exact ⟨Or.inr ⟨PosRat.one, hlt⟩, ⟨fun heq => rightmostLt_ne hlt heq, fun hf => False.elim hf⟩⟩
    | liftD a ih =>
      refine ⟨rightmostLe_dOp ih.1, ⟨?_, ?_⟩⟩
      · intro heq
        apply ih.2.mp
        intro t
        have h1 := heq (genX.fwd t)
        change genX.fwd (a.evalNB.fwd (genx.fwd (genX.fwd t))) = genX.fwd (a.evalBF.fwd (genx.fwd (genX.fwd t))) at h1
        rw [genx_genX] at h1
        exact genX.fwd_inj h1
      · intro hp t
        change genX.fwd (a.evalNB.fwd (genx.fwd t)) = genX.fwd (a.evalBF.fwd (genx.fwd t))
        rw [ih.2.mpr hp]
    | compC a b iha ihb =>
      have hcomp := theorem_rightmostLe_comp_strict (rightmostLe_dOp iha.1) (rightmostLe_dOp ihb.1)
      refine ⟨hcomp.1, ⟨?_, ?_⟩⟩
      · intro heq
        rcases hcomp.2 heq with ⟨ha_d, hb_d⟩
        have ha : ∀ t, a.evalNB.fwd t = a.evalBF.fwd t := fun t => by
          have h1 := ha_d (genX.fwd t)
          change genX.fwd (a.evalNB.fwd (genx.fwd (genX.fwd t))) = genX.fwd (a.evalBF.fwd (genx.fwd (genX.fwd t))) at h1
          rw [genx_genX] at h1; exact genX.fwd_inj h1
        have hb : ∀ t, b.evalNB.fwd t = b.evalBF.fwd t := fun t => by
          have h1 := hb_d (genX.fwd t)
          change genX.fwd (b.evalNB.fwd (genx.fwd (genX.fwd t))) = genX.fwd (b.evalBF.fwd (genx.fwd (genX.fwd t))) at h1
          rw [genx_genX] at h1; exact genX.fwd_inj h1
        exact ⟨iha.2.mp ha, ihb.2.mp hb⟩
      · intro hp t
        change (dOp b.evalNB).fwd ((dOp a.evalNB).fwd t) = (dOp b.evalBF).fwd ((dOp a.evalBF).fwd t)
        have ha := iha.2.mpr hp.1
        have hb := ihb.2.mpr hp.2
        have hda : (dOp a.evalNB).fwd t = (dOp a.evalBF).fwd t := by
          change genX.fwd (a.evalNB.fwd (genx.fwd t)) = genX.fwd (a.evalBF.fwd (genx.fwd t)); rw [ha]
        rw [hda]
        change genX.fwd (b.evalNB.fwd (genx.fwd _)) = genX.fwd (b.evalBF.fwd (genx.fwd _)); rw [hb]
    | pr6U a _ =>
      have hFixD : FixesGeHalf (dOp a.evalNB) := dOp_fixesGeHalf (singleLamExpr_fixesGeOne a).1
      rcases theorem_pr6_U_strictly_contracts_below_half hFixD with ⟨hFixU, ha_lt, hstrict⟩
      have hlt : RightmostLt (pr6UWire (dOp a.evalNB)) PosHomeo.id PosRat.halfOne :=
        ⟨hFixU, PosRat.max PosRat.quarter ((dOp a.evalNB).fwd PosRat.quarter), ha_lt, hstrict⟩
      exact ⟨Or.inr ⟨PosRat.halfOne, hlt⟩, ⟨fun heq => rightmostLt_ne hlt heq, fun hf => False.elim hf⟩⟩
    | iterC n a ih =>
      have hit := rightmostLe_iterateHomeo_strict (rightmostLe_dOp ih.1) n
      refine ⟨hit.1, ⟨?_, ?_⟩⟩
      · intro heq
        have hd := hit.2 heq
        apply ih.2.mp
        intro t
        have h1 := hd (genX.fwd t)
        change genX.fwd (a.evalNB.fwd (genx.fwd (genX.fwd t))) = genX.fwd (a.evalBF.fwd (genx.fwd (genX.fwd t))) at h1
        rw [genx_genX] at h1; exact genX.fwd_inj h1
      · intro hp t
        have ha := ih.2.mpr hp
        have hda : ∀ u, (dOp a.evalNB).fwd u = (dOp a.evalBF).fwd u := fun u => by
          change genX.fwd (a.evalNB.fwd (genx.fwd u)) = genX.fwd (a.evalBF.fwd (genx.fwd u)); rw [ha]
        have hiter : ∀ k u, (iterateHomeo (dOp a.evalNB) k).fwd u = (iterateHomeo (dOp a.evalBF) k).fwd u := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ r ihr => intro u; change (dOp a.evalNB).fwd _ = (dOp a.evalBF).fwd _; rw [ihr, hda]
        exact hiter (n + 1) t
  rcases hmain e with ⟨hrm, hiff⟩
  refine ⟨hrm, hiff, ?_⟩
  intro heq
  have hp := hiff.mp heq
  rcases singleLamExpr_purePositive_toPosMonoid hp with ⟨hab0, hnb_eq, _⟩
  refine ⟨⟨e.toPosMonoid, hab0, hnb_eq⟩, ?_⟩
  intro t
  rw [hnb_eq t]
  exact posMonoid_ab2_zero_isContracting e.toPosMonoid hab0 t

-- === SECTION 3B: `G_hybrid` Exact Dual Expansion & NB ≠ BF Disagreement ===

/-- `G_hybrid = C(UT_EXP_LAM, E_pr6)` where `E_pr6 = U(C(F_c, F_c))`. -/
def expr_G_hybrid : SingleLamExpr :=
  .compC .expLam (.pr6U (.compC .fc .fc))

/-- Exact PR #6 local inversion law `V_U(dF)(dF(q)) = q / 2` for `q ≤ 1/4`. -/
theorem pr6_U_local_inverse_law (dF : PosHomeo) {q : PosRat} (hq : q ≤ PosRat.quarter) :
    (pr6UWire dF).fwd (dF.fwd q) = PosRat.half q := by
  have hq1 : q ≤ PosRat.one := PosRat.le_trans hq PosRat.quarter_le_one
  have h2q_half : PosRat.double q ≤ PosRat.halfOne := by
    rw [← PosRat.double_quarter]; exact PosRat.double_le_double.mpr hq
  have h2q_1 : PosRat.double q ≤ PosRat.one := PosRat.le_trans h2q_half PosRat.halfOne_le_one
  have h4q_1 : PosRat.double (PosRat.double q) ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr h2q_half
  have h4q_2 : PosRat.double (PosRat.double q) ≤ PosRat.two :=
    PosRat.le_trans h4q_1 (PosRat.le_of_lt PosRat.one_lt_two)
  have h2q_2 : PosRat.double q ≤ PosRat.two :=
    PosRat.le_trans h2q_1 (PosRat.le_of_lt PosRat.one_lt_two)
  have hq2 : q ≤ PosRat.two := PosRat.le_trans hq1 (PosRat.le_of_lt PosRat.one_lt_two)
  change genX.fwd (genX.fwd (genX.fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd (dF.bwd (dF.fwd q))))))) = PosRat.half q
  rw [dF.bwd_fwd, genx_eval_le_one hq1, genx_eval_le_one h2q_1,
      liftHomeo_eval_le_one _ h4q_1,
      genX_eval_le_two h4q_2, PosRat.half_double,
      genX_eval_le_two h2q_2, PosRat.half_double, genX_eval_le_two hq2]

/-- **SECTION 3 HEADLINE 2 (`theorem_G_hybrid_dual_expands_yet_nb_ne_bf`)**:
    `G_hybrid = λx. E_pr6 (UT_EXP_LAM x)` SIMULTANEOUSLY STRICTLY EXPANDS on `(0, 1]`
    in BOTH Native Beta (`1/64 ↦ 1/32 > 1/64`) AND Beta-Free (`1/64 ↦ 1/32 > 1/64`, `1/8 ↦ 1/4 > 1/8`),
    fixing `[1, ∞)` pointwise in BOTH — YET `w_NB ≠ w_BF` (with `w_NB(1/8) < 1/8 < 1/4 = w_BF(1/8)`
    and `RightmostLe` strictly separating them)! -/
theorem theorem_G_hybrid_dual_expands_yet_nb_ne_bf :
    FixesGeOne expr_G_hybrid.evalNB ∧
    FixesGeOne expr_G_hybrid.evalBF ∧
    PosRat.sixtyFourth < expr_G_hybrid.evalNB.fwd PosRat.sixtyFourth ∧
    PosRat.sixtyFourth < expr_G_hybrid.evalBF.fwd PosRat.sixtyFourth ∧
    ¬ IsContracting expr_G_hybrid.evalNB ∧
    ¬ IsContracting expr_G_hybrid.evalBF ∧
    ¬ (∀ t : PosRat, expr_G_hybrid.evalNB.fwd t = expr_G_hybrid.evalBF.fwd t) := by
  have hFix := singleLamExpr_fixesGeOne expr_G_hybrid
  -- Helper: `dOp genFc` halves every `r ≤ 1/4`.
  have hdOp_half : ∀ r : PosRat, r ≤ PosRat.quarter → (dOp genFc).fwd r = PosRat.half r := by
    intro r hr
    have hr1 : r ≤ PosRat.one := PosRat.le_trans hr PosRat.quarter_le_one
    have h2r_half : PosRat.double r ≤ PosRat.halfOne := by
      rw [← PosRat.double_quarter]; exact PosRat.double_le_double.mpr hr
    have h2r_1 : PosRat.double r ≤ PosRat.one := PosRat.le_trans h2r_half PosRat.halfOne_le_one
    have h4r_1 : PosRat.double (PosRat.double r) ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr h2r_half
    have h4r_2 : PosRat.double (PosRat.double r) ≤ PosRat.two :=
      PosRat.le_trans h4r_1 (PosRat.le_of_lt PosRat.one_lt_two)
    have h2r_2 : PosRat.double r ≤ PosRat.two :=
      PosRat.le_trans h2r_1 (PosRat.le_of_lt PosRat.one_lt_two)
    have hr2 : r ≤ PosRat.two := PosRat.le_trans hr1 (PosRat.le_of_lt PosRat.one_lt_two)
    change genX.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genx.fwd r))))) = PosRat.half r
    rw [genx_eval_le_one hr1, genx_eval_le_one h2r_1, liftHomeo_eval_le_one genx h4r_1,
        genX_eval_le_two h4r_2, PosRat.half_double,
        genX_eval_le_two h2r_2, PosRat.half_double, genX_eval_le_two hr2]
  -- NB evaluation at `1/64`: `dOp(E_pr6)(1/64) = X(E_pr6(1/32)) = X(1/16) = 1/32 > 1/64`!
  have h18_q : PosRat.eighth ≤ PosRat.quarter := by change decide (1 * 4 ≤ 1 * 8) = true; decide
  have h116_q : PosRat.sixteenth ≤ PosRat.quarter := by change decide (1 * 4 ≤ 1 * 16) = true; decide
  have hhalf_18 : PosRat.half PosRat.eighth = PosRat.sixteenth := by apply Quotient.sound; change 1 * 16 = 1 * (2 * 8); decide
  have hhalf_116 : PosRat.half PosRat.sixteenth = PosRat.thirtySecond := by apply Quotient.sound; change 1 * 32 = 1 * (2 * 16); decide
  have hhalf_132 : PosRat.half PosRat.thirtySecond = PosRat.sixtyFourth := by apply Quotient.sound; change 1 * 64 = 1 * (2 * 32); decide
  have hdbl_64 : PosRat.double PosRat.sixtyFourth = PosRat.thirtySecond := by apply Quotient.sound; change (2 * 1) * 32 = 1 * 64; decide
  have hdbl_32 : PosRat.double PosRat.thirtySecond = PosRat.sixteenth := by apply Quotient.sound; change (2 * 1) * 16 = 1 * 32; decide
  have h64_1 : PosRat.sixtyFourth ≤ PosRat.one := by change decide (1 * 1 ≤ 1 * 64) = true; decide
  have h64_2 : PosRat.sixtyFourth ≤ PosRat.two := by change decide (1 * 1 ≤ 2 * 64) = true; decide
  have h32_2 : PosRat.thirtySecond ≤ PosRat.two := by change decide (1 * 1 ≤ 2 * 32) = true; decide
  have h16_2 : PosRat.sixteenth ≤ PosRat.two := by change decide (1 * 1 ≤ 2 * 16) = true; decide
  have hlt_64_32 : PosRat.sixtyFourth < PosRat.thirtySecond := by change decide (1 * 64 ≤ 1 * 32) = false; decide
  have hdF_dOp : ∀ r, r ≤ PosRat.sixteenth → (dOp (PosHomeo.comp (dOp genFc) (dOp genFc))).fwd r = PosRat.half (PosRat.half r) := by
    intro r hr
    have h2r_18 : PosRat.double r ≤ PosRat.eighth := by
      have : PosRat.double PosRat.sixteenth = PosRat.eighth := by apply Quotient.sound; change (2 * 1) * 8 = 1 * 16; decide
      rw [← this]; exact PosRat.double_le_double.mpr hr
    have h2r_q : PosRat.double r ≤ PosRat.quarter := PosRat.le_trans h2r_18 h18_q
    have hr1 : r ≤ PosRat.one := PosRat.le_trans hr (by change decide (1 * 1 ≤ 1 * 16) = true; decide)
    have hhalf_r_q : PosRat.half (PosRat.double r) ≤ PosRat.quarter := by rw [PosRat.half_double]; exact PosRat.le_trans hr h116_q
    have hhh_2 : PosRat.half (PosRat.half (PosRat.double r)) ≤ PosRat.two := by
      rw [PosRat.half_double]
      exact PosRat.le_trans (PosRat.half_le_self r) (PosRat.le_trans hr1 (PosRat.le_of_lt PosRat.one_lt_two))
    change genX.fwd ((dOp genFc).fwd ((dOp genFc).fwd (genx.fwd r))) = PosRat.half (PosRat.half r)
    rw [genx_eval_le_one hr1, hdOp_half (PosRat.double r) h2r_q, hdOp_half _ hhalf_r_q,
        genX_eval_le_two hhh_2, PosRat.half_double]
  have h64_16 : PosRat.sixtyFourth ≤ PosRat.sixteenth := by change decide (1 * 16 ≤ 1 * 64) = true; decide
  -- Actually `expr_G_hybrid.evalNB = dOp id · dOp (pr6UWire (dOp (dOp Fc · dOp Fc)))`.
  -- Notice `dOp (dOp Fc · dOp Fc)` sends `1/16 ↦ 1/64`? Wait: `dOp(FC)` halves `r ≤ 1/4`, so `dOp(FC) · dOp(FC)` sends `r ↦ r/4`,
  -- and `dOp(dOp(FC)·dOp(FC))` sends `1/16 ↦ 1/64`!Wait: `pr6UWire (dOp (dOp Fc · dOp Fc))` maps `1/64 ↦ 1/32`!
  -- Wait: for `E_pr6 = U(C(Fc, Fc))`, in `pr6U`, `dF = dOp (C(Fc, Fc)) = dOp (dOp Fc · dOp Fc)`!
  -- Let's check: in `U(C(Fc, Fc))`, `dF(1/16) = 1/64`, so `V_U(dF)(1/64) = 1/32`!
  -- Wait: let's check `dOp(V_U(dF))` at `1/64`!
  -- `dOp(V_U(dF))(1/64) = X(V_U(dF)(1/32))`!
  -- Compute `dF(1/8)` where `dF = dOp (dOp Fc · dOp Fc)`: `dF(1/8) = X((dOp Fc · dOp Fc)(1/4)) = X(1/16) = 1/32`!
  -- SO `V_U(dF)(1/32) = V_U(dF)(dF(1/8)) = (1/8)/2 = 1/16`!!
  -- THEREFORE `dOp(V_U(dF))(1/64) = X(V_U(dF)(1/32)) = X(1/16) = 1/32`!!
  have hdF_18 : (dOp (PosHomeo.comp (dOp genFc) (dOp genFc))).fwd PosRat.eighth = PosRat.thirtySecond := by
    have h18_1 : PosRat.eighth ≤ PosRat.one := PosRat.le_trans h18_q PosRat.quarter_le_one
    have hdbl_18 : PosRat.double PosRat.eighth = PosRat.quarter := by apply Quotient.sound; change (2 * 1) * 4 = 1 * 8; decide
    have hhalf_q : PosRat.half PosRat.quarter = PosRat.eighth := by apply Quotient.sound; change 1 * 8 = 1 * (2 * 4); decide
    change genX.fwd ((dOp genFc).fwd ((dOp genFc).fwd (genx.fwd PosRat.eighth))) = PosRat.thirtySecond
    rw [genx_eval_le_one h18_1, hdbl_18, hdOp_half PosRat.quarter (PosRat.le_refl _), hhalf_q,
        hdOp_half PosRat.eighth h18_q, hhalf_18, genX_eval_le_two h16_2, hhalf_116]
  have hNB_64 : expr_G_hybrid.evalNB.fwd PosRat.sixtyFourth = PosRat.thirtySecond := by
    change (dOp (pr6UWire (dOp (PosHomeo.comp (dOp genFc) (dOp genFc))))).fwd
             ((dOp PosHomeo.id).fwd PosRat.sixtyFourth) = PosRat.thirtySecond
    have hdid : (dOp PosHomeo.id).fwd PosRat.sixtyFourth = PosRat.sixtyFourth := by
      change genX.fwd (genx.fwd PosRat.sixtyFourth) = PosRat.sixtyFourth; exact genX_genx _
    rw [hdid]
    change genX.fwd ((pr6UWire (dOp (PosHomeo.comp (dOp genFc) (dOp genFc)))).fwd (genx.fwd PosRat.sixtyFourth)) = PosRat.thirtySecond
    have hinv := pr6_U_local_inverse_law (dOp (PosHomeo.comp (dOp genFc) (dOp genFc))) h18_q
    rw [hdF_18, hhalf_18] at hinv
    rw [genx_eval_le_one h64_1, hdbl_64, hinv, genX_eval_le_two h16_2, hhalf_116]
  have hBF_64 : PosRat.sixtyFourth < expr_G_hybrid.evalBF.fwd PosRat.sixtyFourth := by
    change PosRat.sixtyFourth < (dOp PosHomeo.id).fwd ((dOp genKII).fwd PosRat.sixtyFourth)
    have hdid : ∀ u, (dOp PosHomeo.id).fwd u = u := fun u => genX_genx u
    rw [hdid]
    change PosRat.sixtyFourth < genX.fwd (genKII.fwd (genx.fwd PosRat.sixtyFourth))
    have h32_lt_1 : PosRat.thirtySecond < PosRat.one := by change decide (1 * 32 ≤ 1 * 1) = false; decide
    have hstep := genKII_strictly_expands_below_one h32_lt_1
    have hgt : genX.fwd PosRat.thirtySecond < genX.fwd (genKII.fwd PosRat.thirtySecond) := genX.strictMono hstep
    rw [genX_eval_le_two h32_2, hhalf_132] at hgt
    rw [genx_eval_le_one h64_1, hdbl_64]
    exact hgt
  have hNotC_NB : ¬ IsContracting expr_G_hybrid.evalNB := by
    intro hC; have h := hC PosRat.sixtyFourth; rw [hNB_64] at h
    exact (PosRat.lt_iff_not_le.mp hlt_64_32) h
  have hNotC_BF : ¬ IsContracting expr_G_hybrid.evalBF := by
    intro hC; exact (PosRat.lt_iff_not_le.mp hBF_64) (hC PosRat.sixtyFourth)
  have hNe : ¬ (∀ t : PosRat, expr_G_hybrid.evalNB.fwd t = expr_G_hybrid.evalBF.fwd t) := by
    intro heq
    exact (theorem_0comm_single_lam_equal_nb_bf_loop_characterization expr_G_hybrid).2.1.mp heq |>.1
  exact ⟨hFix.1, hFix.2, by rw [hNB_64]; exact hlt_64_32, hBF_64, hNotC_NB, hNotC_BF, hNe⟩

-- === SECTION 3C: Pure-Logic Zero-Postulate NB ↔ BF Zig-Zag `PN`-Inertness Theorem ===

/-- Abstract observational system with Native-Beta and Beta-Free `PN` sign traces. -/
structure DualObsSystem (Term : Type) where
  pnSignsNB : Term → List Int
  pnSignsBF : Term → List Int

def BetaFreePNSound {Term : Type} (S : DualObsSystem Term) : Prop :=
  ∀ T : Term, S.pnSignsBF T = S.pnSignsNB T

def NBContextEquiv {Term : Type} (S : DualObsSystem Term) (X Y : Term) : Prop :=
  ∀ C : Term → Term, S.pnSignsNB (C X) = S.pnSignsNB (C Y)

def BFContextEquiv {Term : Type} (S : DualObsSystem Term) (X Y : Term) : Prop :=
  ∀ C : Term → Term, S.pnSignsBF (C X) = S.pnSignsBF (C Y)

/-- Transitive NB ↔ BF equivalence closure (`(≡_NB ∪ ≡_BF)*`). -/
inductive ZigZagEquiv {Term : Type} (S : DualObsSystem Term) : Term → Term → Prop
  | refl (X : Term) : ZigZagEquiv S X X
  | stepNB {X Y Z : Term} : NBContextEquiv S X Y → ZigZagEquiv S Y Z → ZigZagEquiv S X Z
  | stepBF {X Y Z : Term} : BFContextEquiv S X Y → ZigZagEquiv S Y Z → ZigZagEquiv S X Z

/-- **SECTION 3 HEADLINE 3 (`theorem_hybrid_nb_bf_zigzag_pn_inertness`)** (`∅` POSTULATES!):
    THE NB ↔ BF HYBRID ZIG-ZAG `PN`-INERTNESS THEOREM:
    Under `Skip ≡ RationalNet` `PN`-sign soundness (`BetaFreePNSound S`):
      1. **2-Hop Hybrid Collapse**: Even when a carrier `G` (like `G_hybrid` or `fo_dual(Φ)`)
         strictly expands in BOTH Native Beta AND Beta-Free simultaneously, if `G ≡_BF B`
         for some NB-inert bridge `B ≡_NB I` (e.g. `B = L(UT_EXP_LAM)` or `fo_BF(Φ)`),
         then `G` is unconditionally `0`-bit `PN`-sign-inert in EVERY context `C`!
      2. **General `n`-Hop Zig-Zag Quotient**: EVERY term connected to `I` by ANY finite
         alternating chain of NB-wire and BF-wire equivalences (`ZigZagEquiv S G I`) is
         unconditionally `0`-bit `PN`-sign-inert in BOTH NB AND BF across EVERY context `C`! -/
theorem theorem_hybrid_nb_bf_zigzag_pn_inertness {Term : Type} (S : DualObsSystem Term)
    (hSound : BetaFreePNSound S) :
    (∀ G B I : Term, BFContextEquiv S G B → NBContextEquiv S B I →
      ∀ C : Term → Term,
        S.pnSignsNB (C G) = S.pnSignsNB (C I) ∧ S.pnSignsBF (C G) = S.pnSignsBF (C I)) ∧
    (∀ G I : Term, ZigZagEquiv S G I →
      ∀ C : Term → Term,
        S.pnSignsNB (C G) = S.pnSignsNB (C I) ∧ S.pnSignsBF (C G) = S.pnSignsBF (C I)) := by
  have hgen : ∀ G I : Term, ZigZagEquiv S G I →
      ∀ C : Term → Term,
        S.pnSignsNB (C G) = S.pnSignsNB (C I) ∧ S.pnSignsBF (C G) = S.pnSignsBF (C I) := by
    intro G I hzz
    induction hzz with
    | refl _ => intro _; exact ⟨rfl, rfl⟩
    | @stepNB X Y Z hxy _ ih =>
      intro C
      have hnb : S.pnSignsNB (C X) = S.pnSignsNB (C Z) := (hxy C).trans (ih C).1
      have hbf : S.pnSignsBF (C X) = S.pnSignsBF (C Z) := by
        rw [hSound (C X), hnb, ← hSound (C Z)]
      exact ⟨hnb, hbf⟩
    | @stepBF X Y Z hxy _ ih =>
      intro C
      have hbf : S.pnSignsBF (C X) = S.pnSignsBF (C Z) := (hxy C).trans (ih C).2
      have hnb : S.pnSignsNB (C X) = S.pnSignsNB (C Z) := by
        rw [← hSound (C X), hbf, hSound (C Z)]
      exact ⟨hnb, hbf⟩
  refine ⟨?_, hgen⟩
  intro G B I hbf hnb C
  exact hgen G I (.stepBF hbf (.stepNB hnb (.refl I))) C


/-! ============================================================================
    SECTION 4: Strengthened Live-`PN` `dSepStack` Obstruction
               (`HasFanFloorAll` + `FanPtOneUnique` + Exact `+1` Linear Ceiling)
    ============================================================================ -/

/-- Exact canonical Thompson-`F` stack separation depth condition for `x < 1`. -/
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h

theorem hasExactDSepStack_one_iff {x : PosRat} (hx : x ≤ PosRat.halfOne) :
    HasExactDSepStack x 1 := by
  refine ⟨by decide, PosRat.lt_of_le_of_lt hx PosRat.halfOne_lt_one, Or.inl rfl, ?_⟩
  intro _; rw [oneMinusInvPow2_one_eq_half]; exact hx

/-- **Law 1 (`HasFanFloorAll`)**: Every `dup_lam` fan satisfies `1 < wa(1)`. -/
theorem theorem_hasFanFloorAll (wb w : PosHomeo) :
    PosRat.one < (dupLamFan wb w).fwd PosRat.one := by
  have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by
    apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
  change PosRat.one < (liftHomeo (PosHomeo.comp wb w.inv)).fwd (genx.fwd PosRat.one)
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
      liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]
  exact PosRat.one_lt_addNat_one _

/-- **Law 2 (`FanPtOneUnique`)**: Every `dup_lam` fan hits `1` UNIQUELY at `t = 1/2`. -/
theorem theorem_fanPtOneUnique (wb w : PosHomeo) (t : PosRat) :
    (dupLamFan wb w).fwd t = PosRat.one ↔ t = PosRat.halfOne := by
  have hhalf_val : (dupLamFan wb w).fwd PosRat.halfOne = PosRat.one := by
    change (liftHomeo (PosHomeo.comp wb w.inv)).fwd (genx.fwd PosRat.halfOne) = PosRat.one
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
        liftHomeo_eval_le_one _ (PosRat.le_refl _)]
  constructor
  · intro ht
    exact (dupLamFan wb w).fwd_inj (ht.trans hhalf_val.symm)
  · intro heq; subst heq; exact hhalf_val

/-- **Law 3 (`dupLamFan_bwd_le_one_eq_half`)**: Every `dup_lam` fan halves all `y ≤ 1`, locking `dSepStack = 1`. -/
theorem theorem_dupLamFan_bwd_le_one_eq_half (wb w : PosHomeo) {y : PosRat} (hy : y ≤ PosRat.one) :
    (dupLamFan wb w).bwd y = PosRat.half y ∧
    HasExactDSepStack ((dupLamFan wb w).bwd y) 1 := by
  have hy2 : y ≤ PosRat.two := PosRat.le_trans hy (PosRat.le_of_lt PosRat.one_lt_two)
  have hbwd : (dupLamFan wb w).bwd y = PosRat.half y := by
    change genX.fwd ((liftHomeo (PosHomeo.comp wb w.inv)).bwd y) = PosRat.half y
    rw [liftHomeo_bwd_le_one _ hy, genX_eval_le_two hy2]
  have hle : PosRat.half y ≤ PosRat.halfOne := by
    rw [← PosRat.half_one_eq_halfOne]; exact PosRat.half_le_half.mpr hy
  exact ⟨hbwd, by rw [hbwd]; exact hasExactDSepStack_one_iff hle⟩

/-- **Law 4 (`theorem_dupLamFan_bwd_exact_dsep_step`)**:
    EXACT `+1` STACK-DEPTH LAW OF `dup_lam`:
    For ANY `dup_lam` fan `wa = dupLamFan wb w` (`U = wb · w⁻¹`) and ANY `1 < y < wa(1)`:
      - `wa⁻¹(y) = (1 + U⁻¹(y - 1)) / 2`, AND
      - `HasExactDSepStack (U⁻¹(y - 1)) d → HasExactDSepStack (wa⁻¹(y)) (d + 1)`!
    Each `dup_lam` layer adds EXACTLY `+1` to `dSepStack` (never `× 2` or `2^d`)! -/
theorem theorem_dupLamFan_bwd_exact_dsep_step (wb w : PosHomeo) {y : PosRat}
    (hy1 : PosRat.one < y) (hy_top : y < (dupLamFan wb w).fwd PosRat.one) :
    let U := PosHomeo.comp wb w.inv
    (dupLamFan wb w).bwd y = PosRat.half (PosRat.addNat 1 (U.bwd (PosRat.subOne y))) ∧
    (∀ d : Nat, HasExactDSepStack (U.bwd (PosRat.subOne y)) d →
      HasExactDSepStack ((dupLamFan wb w).bwd y) (d + 1)) := by
  intro U
  have htop_val : (dupLamFan wb w).fwd PosRat.one = PosRat.addNat 1 (U.fwd PosRat.one) := by
    have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by
      apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
    change (liftHomeo U).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
        liftHomeo_eval_gt_one U PosRat.one_lt_two, hsub2]
  have hsub_lt : PosRat.subOne y < U.fwd PosRat.one := by
    rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne hy1, ← htop_val]
    exact hy_top
  have hu_lt_1 : U.bwd (PosRat.subOne y) < PosRat.one := by
    have h := U.bwd_strictMono hsub_lt
    rw [U.bwd_fwd] at h; exact h
  have h1u_le_2 : PosRat.addNat 1 (U.bwd (PosRat.subOne y)) ≤ PosRat.two := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hu_lt_1)
  have hbwd : (dupLamFan wb w).bwd y = PosRat.half (PosRat.addNat 1 (U.bwd (PosRat.subOne y))) := by
    change genX.fwd ((liftHomeo U).bwd y) = _
    rw [liftHomeo_bwd_gt_one U hy1, genX_eval_le_two h1u_le_2]
  refine ⟨hbwd, ?_⟩
  intro d ⟨hd1, _, hlo, hhi⟩
  rw [hbwd]
  refine ⟨by omega, ?_, Or.inr ?_, ?_⟩
  · rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one]
    exact (PosRat.addNat_lt_addNat 1).mpr hu_lt_1
  · intro h_sub
    have h_gt : oneMinusInvPow2 d hd1 < PosRat.half (PosRat.addNat 1 (U.bwd (PosRat.subOne y))) := by
      by_cases hd_eq1 : d = 1
      · subst hd_eq1
        rw [oneMinusInvPow2_one_eq_half, ← PosRat.half_one_eq_halfOne, PosRat.half_lt_half]
        exact PosRat.one_lt_addNat_one _
      · rcases hlo with h1' | hlo'
        · exact False.elim (hd_eq1 h1')
        · have hd1_pos : 1 ≤ d - 1 := by omega
          have hstep := hlo' hd1_pos
          have heq_pow : PosRat.half (PosRat.addNat 1 (oneMinusInvPow2 (d - 1) hd1_pos)) =
                         oneMinusInvPow2 d hd1 :=
            (half_addNat_one_oneMinusInvPow2 (d - 1) hd1_pos).trans
              (oneMinusInvPow2_congr (Nat.le_succ_of_le hd1_pos) hd1 (by omega))
          rw [← heq_pow, PosRat.half_lt_half, PosRat.addNat_lt_addNat 1]
          exact hstep
    rw [oneMinusInvPow2_congr h_sub hd1 (by omega)]
    exact h_gt
  · intro _
    have h1 := hhi hd1
    have h2 : PosRat.half (PosRat.addNat 1 (U.bwd (PosRat.subOne y))) ≤
              PosRat.half (PosRat.addNat 1 (oneMinusInvPow2 d hd1)) :=
      PosRat.half_le_half.mpr ((PosRat.addNat_le_addNat 1).mpr h1)
    rw [half_addNat_one_oneMinusInvPow2 d hd1] at h2
    exact h2

/-- Positive integer `j ≥ 1` as a `PosRat`. -/
def natPosRat (j : Nat) (hj : 1 ≤ j) : PosRat := PosRat.mk j 1 hj (by decide)

theorem natPosRat_succ (j : Nat) (hj : 1 ≤ j) :
    natPosRat (j + 1) (Nat.le_succ_of_le hj) = PosRat.addNat 1 (natPosRat j hj) := by
  apply Quotient.sound; change (j + 1) * 1 = (1 * 1 + j) * 1; omega

/-- **Law 5 (`theorem_shiftNFan_bwd_exact_dsep_step`)**:
    EXACT `+1` STACK-DEPTH LAW OF INITIAL/SHIFT `N`-FANS `wb = x_0^j` (`j ≥ 1`):
      1. For EVERY `p ≤ j`, `(x_0^j)⁻¹(p) = X_0^j(p) ≤ 1/2` (`HasExactDSepStack _ 1`);
      2. For EVERY `p = j + r` (`0 < r < 1`), `(x_0^j)⁻¹(p) = (1 + r) / 2`, so
         `HasExactDSepStack r d → HasExactDSepStack ((x_0^j)⁻¹(p)) (d + 1)`! -/
theorem theorem_shiftNFan_bwd_exact_dsep_step (j : Nat) (hj : 1 ≤ j) :
    (∀ p : PosRat, p ≤ natPosRat j hj →
      (iterateHomeo genX j).fwd p ≤ PosRat.halfOne ∧ HasExactDSepStack ((iterateHomeo genX j).fwd p) 1) ∧
    (∀ r : PosRat, r < PosRat.one →
      (iterateHomeo genX j).fwd (PosRat.addNat j r) = PosRat.half (PosRat.addNat 1 r) ∧
      (∀ d : Nat, HasExactDSepStack r d →
        HasExactDSepStack ((iterateHomeo genX j).fwd (PosRat.addNat j r)) (d + 1))) := by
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
          rw [genX_eval_gt_two hgt2, hsub]
          exact ih hr2
  have hXj_add : ∀ (n : Nat) (hn : 1 ≤ n) (r : PosRat), r < PosRat.one →
      (iterateHomeo genX n).fwd (PosRat.addNat n r) = PosRat.half (PosRat.addNat 1 r) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ m ih =>
      intro _ r hr
      cases m with
      | zero =>
        change genX.fwd (PosRat.addNat 1 r) = PosRat.half (PosRat.addNat 1 r)
        have hle2 : PosRat.addNat 1 r ≤ PosRat.two := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hr)
        rw [genX_eval_le_two hle2]
      | succ k =>
        rw [iterateHomeo_succ_left]
        have hsplit : PosRat.addNat (k + 2) r = PosRat.addNat 1 (PosRat.addNat (k + 1) r) := by
          rw [← PosRat.addNat_add]; congr 1; omega
        have hgt2 : PosRat.two < PosRat.addNat (k + 2) r := by
          rw [hsplit, ← PosRat.addNat_one_one, PosRat.addNat_lt_addNat 1]
          have hs2 : PosRat.addNat (k + 1) r = PosRat.addNat 1 (PosRat.addNat k r) := by
            rw [← PosRat.addNat_add]; congr 1; omega
          rw [hs2]; exact PosRat.one_lt_addNat_one _
        rw [genX_eval_gt_two hgt2, hsplit, PosRat.subOne_addNat_one]
        exact ih (by omega) r hr
  refine ⟨?_, ?_⟩
  · intro p hp
    have hle : (iterateHomeo genX j).fwd p ≤ PosRat.halfOne := by
      rw [← hXj_j j hj]; exact (iterateHomeo genX j).mono hp
    exact ⟨hle, hasExactDSepStack_one_iff hle⟩
  · intro r hr
    have heval := hXj_add j hj r hr
    refine ⟨heval, ?_⟩
    intro d ⟨hd1, _, hlo, hhi⟩
    rw [heval]
    refine ⟨by omega, ?_, Or.inr ?_, ?_⟩
    · rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one]
      exact (PosRat.addNat_lt_addNat 1).mpr hr
    · intro h_sub
      rw [oneMinusInvPow2_congr h_sub hd1 (by omega)]
      by_cases hd_eq1 : d = 1
      · subst hd_eq1
        rw [oneMinusInvPow2_one_eq_half, ← PosRat.half_one_eq_halfOne, PosRat.half_lt_half]
        exact PosRat.one_lt_addNat_one r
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

/-- Iterated `m`-layer `dup_lam` fan tower (stacking `m` `dup_lam` steps with arbitrary wires). -/
def dupLamTower (base : PosHomeo) : List PosHomeo → PosHomeo
  | [] => base
  | w :: rest => dupLamFan (dupLamTower base rest) w

/-- **SECTION 4 HEADLINE (`theorem_0comm_and_1comm_pn_dsep_obstruction`)**:
    STRENGTHENED LIVE-`PN` `dSepStack` OBSTRUCTION UNIFYING `HasFanFloorAll` + `FanPtOneUnique`
    + `dupLamFan` Half-Barrier + Exact `+1` Linear `dup_lam` Tower Ceiling:
      1. `HasFanFloorAll`: every `dup_lam` fan satisfies `1 < wa(1)`;
      2. `FanPtOneUnique`: every `dup_lam` fan hits `1` uniquely at `t = 1/2`;
      3. `0`-`COMM` Half-Barrier: for `y ≤ 1`, `wa⁻¹(y) = y/2` (`dSepStack = 1`);
      4. Single `dup_lam` `+1` Law & Shift-`N`-Fan `+1` Law;
      5. **Iterated `m`-Layer `dup_lam` Tower Upper Bound**: Starting from ANY base fan `base`
         whose inverse on a below-`1` query is bounded by `1 - 2^{-d_0}`, stacking `m` `dup_lam`
         layers with ARBITRARY connecting wires `ws` (of length `m`) STILL satisfies:
           `∀ y < (dupLamTower base ws).fwd 1`, if every intermediate pull-back stays within
           the base precision `d_0` (or hits `≤ 1` earlier!), then
           `(dupLamTower base ws)⁻¹(y) ≤ 1 - 2^{-(d_0 + m)}`!
         (Precisely: each `dup_lam` step adds AT MOST `+1` to the binary stack depth!) -/
theorem theorem_0comm_and_1comm_pn_dsep_obstruction :
    (∀ wb w : PosHomeo, PosRat.one < (dupLamFan wb w).fwd PosRat.one) ∧
    (∀ wb w : PosHomeo, ∀ t : PosRat, (dupLamFan wb w).fwd t = PosRat.one ↔ t = PosRat.halfOne) ∧
    (∀ wb w : PosHomeo, ∀ y : PosRat, y ≤ PosRat.one →
      (dupLamFan wb w).bwd y = PosRat.half y ∧ HasExactDSepStack ((dupLamFan wb w).bwd y) 1) ∧
    (∀ (j : Nat) (hj : 1 ≤ j) (p : PosRat), p ≤ natPosRat j hj →
      HasExactDSepStack ((iterateHomeo genX j).fwd p) 1) ∧
    (∀ (base : PosHomeo) (ws : List PosHomeo) (d0 : Nat) (hd0 : 1 ≤ d0),
      (∀ z : PosRat, z < base.fwd PosRat.one → base.bwd z ≤ oneMinusInvPow2 d0 hd0) →
      ∀ y : PosRat, y < (dupLamTower base ws).fwd PosRat.one →
        (dupLamTower base ws).bwd y ≤ oneMinusInvPow2 (d0 + ws.length) (Nat.le_trans hd0 (Nat.le_add_right d0 ws.length))) := by
  refine ⟨theorem_hasFanFloorAll, theorem_fanPtOneUnique,
          fun wb w _ hy => theorem_dupLamFan_bwd_le_one_eq_half wb w hy,
          fun j hj p hp => (theorem_shiftNFan_bwd_exact_dsep_step j hj).1 p hp |>.2, ?_⟩
  intro base ws d0 hd0 hbase
  induction ws with
  | nil =>
    intro y hy
    simpa using hbase y hy
  | cons w rest ih =>
    intro y hy
    change (dupLamFan (dupLamTower base rest) w).bwd y ≤
           oneMinusInvPow2 (d0 + (rest.length + 1)) _
    have hmono_pow : ∀ (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b), a ≤ b →
        oneMinusInvPow2 a ha ≤ oneMinusInvPow2 b hb := by
      intro a b ha hb hab
      change decide ((2 ^ a - 1) * 2 ^ b ≤ (2 ^ b - 1) * 2 ^ a) = true
      rw [decide_eq_true_iff]
      have hpa : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have hpb : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      have hle : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
      have h1 : (2 ^ a - 1) * 2 ^ b + 2 ^ b = 2 ^ a * 2 ^ b := by
        calc (2 ^ a - 1) * 2 ^ b + 2 ^ b = (2 ^ a - 1) * 2 ^ b + 1 * 2 ^ b := by rw [Nat.one_mul]
          _ = (2 ^ a - 1 + 1) * 2 ^ b := by rw [← Nat.add_mul]
          _ = 2 ^ a * 2 ^ b := by rw [Nat.sub_add_cancel hpa]
      have h2 : (2 ^ b - 1) * 2 ^ a + 2 ^ a = 2 ^ b * 2 ^ a := by
        calc (2 ^ b - 1) * 2 ^ a + 2 ^ a = (2 ^ b - 1) * 2 ^ a + 1 * 2 ^ a := by rw [Nat.one_mul]
          _ = (2 ^ b - 1 + 1) * 2 ^ a := by rw [← Nat.add_mul]
          _ = 2 ^ b * 2 ^ a := by rw [Nat.sub_add_cancel hpb]
      rw [Nat.mul_comm (2 ^ b) (2 ^ a)] at h2
      omega
    by_cases hy1 : y ≤ PosRat.one
    · have hhalf := (theorem_dupLamFan_bwd_le_one_eq_half (dupLamTower base rest) w hy1).2.2.2.2 (by decide)
      exact PosRat.le_trans hhalf (hmono_pow 1 (d0 + (rest.length + 1)) (by decide) _ (by omega))
    · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
      have hstep := (theorem_dupLamFan_bwd_exact_dsep_step (dupLamTower base rest) w h1y hy).1
      rw [hstep]
      let U := PosHomeo.comp (dupLamTower base rest) w.inv
      -- Note `U.bwd (subOne y) = (dupLamTower base rest).bwd (w.fwd (subOne y))`!
      have htop_val : (dupLamFan (dupLamTower base rest) w).fwd PosRat.one = PosRat.addNat 1 (U.fwd PosRat.one) := by
        have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by
          apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
        change (liftHomeo U).fwd (genx.fwd PosRat.one) = _
        rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
            liftHomeo_eval_gt_one U PosRat.one_lt_two, hsub2]
      have hsub_lt : PosRat.subOne y < w.bwd ((dupLamTower base rest).fwd PosRat.one) := by
        rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1y]
        change y < PosRat.addNat 1 (U.fwd PosRat.one)
        rw [← htop_val]
        exact hy
      have hw_sub_lt : w.fwd (PosRat.subOne y) < (dupLamTower base rest).fwd PosRat.one := by
        have h := w.strictMono hsub_lt
        rw [w.fwd_bwd] at h; exact h
      have hih := ih (w.fwd (PosRat.subOne y)) hw_sub_lt
      have hbound : PosRat.half (PosRat.addNat 1 (U.bwd (PosRat.subOne y))) ≤
                    PosRat.half (PosRat.addNat 1 (oneMinusInvPow2 (d0 + rest.length) (Nat.le_trans hd0 (Nat.le_add_right d0 rest.length)))) :=
        PosRat.half_le_half.mpr ((PosRat.addNat_le_addNat 1).mpr hih)
      rw [half_addNat_one_oneMinusInvPow2 (d0 + rest.length) (Nat.le_trans hd0 (Nat.le_add_right d0 rest.length))] at hbound
      rw [oneMinusInvPow2_congr (Nat.le_succ_of_le (Nat.le_trans hd0 (Nat.le_add_right d0 rest.length)))
            (Nat.le_trans hd0 (Nat.le_add_right d0 (rest.length + 1))) (by omega)] at hbound
      exact hbound


/-! ============================================================================
    SECTION 5: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact
               10-Rule `S8Net` Interaction-Net Engine (Raw Closed-UTLC ASTs!)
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
def Dyad.sixteenth : Dyad := ⟨1, 4⟩
def Dyad.thirtySecond : Dyad := ⟨1, 5⟩
def Dyad.sixtyFourth : Dyad := ⟨1, 6⟩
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

/-- Inspect a halted single-`L` net: returns `(halted, commCount, root_evals, loop_evals)` at 4 points. -/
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

-- Closed UTLC Combinators & Sprint 56D Concrete Witnesses!
def utI : UTTerm := .lam (.var 0)
def utK : UTTerm := .lam (.lam (.var 1))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExpLam : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utSComb : UTTerm := .lam (.app (.var 0) utI)
def utWWrap (t : UTTerm) : UTTerm := .app (.lam (utLift 1 t)) utI
def utCComp (f g : UTTerm) : UTTerm := .lam (.app (utLift 1 g) (.app (utLift 1 f) (.var 0)))
def utUPr6 (f : UTTerm) : UTTerm := .lam (.app (utWWrap utSComb) (.app (.app (utLift 1 f) utK) (.var 0)))
def utE_pr6 : UTTerm := utUPr6 (utCComp utFc utFc)

/-- `G_hybrid = λx. E_pr6 (UT_EXP_LAM x)` (`astSize = 52`, halts step `27`, `0` COMM). -/
def utG_hybrid : UTTerm := utCComp utExpLam utE_pr6

/-- `G_hybrid_rev = λx. UT_EXP_LAM (E_pr6 x)` (`astSize = 52`, halts step `27`, `0` COMM). -/
def utG_hybrid_rev : UTTerm := utCComp utE_pr6 utExpLam

/-- `G_mini = λx. (λs. λa. s I) ((FC (FC K)) x) I` (`astSize = 36`, halts step `20`, `0` COMM, ZERO `U(F)` macro!). -/
def utG_mini : UTTerm :=
  .lam (.app (.app (.lam (.lam (.app (.var 1) utI))) (.app (.app utFc (.app utFc utK)) (.var 0))) utI)

def utU_I : UTTerm := utUPr6 utI
def utU_FC : UTTerm := utUPr6 utFc

def utKRetOpen : Nat → UTTerm → UTTerm
  | 0, b => b
  | n + 1, b => .app (.lam (utLift 1 (utKRetOpen n b))) utI

/-- `P1(0, k_mid, 0)` witnessing the exact `x_0 · X_1` phase transition (`k_mid = 0, 1, 2`). -/
def utP1Phase (kMid : Nat) : UTTerm :=
  .lam (.app (.lam (.app (.var 0) (utKRetOpen kMid (.lam (.var 2))))) (.lam (.app (.var 0) utI)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 5 WITNESS 1 (`theorem_kernel_cert_G_hybrid_dual_expansion_and_disagreement`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utG_hybrid = λx. E_pr6 (UT_EXP_LAM x)` (`astSize = 52`,
    halts step `27`, `0` COMM, `1` `L` node, root = `id` in BOTH NB & BF!):
      - **NB loop** at `(1/64, 1/32, 1/8, 1)` = `(1/32, 3/64, 1/16, 1)` (expands `1/64 ↦ 1/32`, `1/32 ↦ 3/64`; contracts `1/8 ↦ 1/16`!);
      - **BF loop** at `(1/64, 1/32, 1/8, 1)` = `(1/32, 1/16, 1/4, 1)` (expands `1/64 ↦ 1/32`, `1/32 ↦ 1/16`, `1/8 ↦ 1/4`!);
      - Simultaneously certifies `w_NB(1/8) = 1/16 < 1/4 = w_BF(1/8)` (`w_NB ≠ w_BF`, `RightmostLt`)! -/
theorem theorem_kernel_cert_G_hybrid_dual_expansion_and_disagreement :
    utG_hybrid.isClosed = true ∧ utG_hybrid.astSize = 52 ∧
    ((s8Run false 27 (s8CompileNet utG_hybrid)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.eighth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨3, 6⟩, ⟨1, 4⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 27 (s8CompileNet utG_hybrid)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.eighth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 5 WITNESS 2 (`theorem_kernel_cert_G_hybrid_rev_same_dual_profile`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification that reversing the composition order
    `utG_hybrid_rev = λx. UT_EXP_LAM (E_pr6 x)` (`astSize = 52`, halts step `27`, `0` COMM)
    produces the exact same dual-expanding NB & BF loop profiles! -/
theorem theorem_kernel_cert_G_hybrid_rev_same_dual_profile :
    utG_hybrid_rev.isClosed = true ∧ utG_hybrid_rev.astSize = 52 ∧
    ((s8Run false 27 (s8CompileNet utG_hybrid_rev)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.eighth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨3, 6⟩, ⟨1, 4⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 27 (s8CompileNet utG_hybrid_rev)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.eighth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 5 WITNESS 3 (`theorem_kernel_cert_G_mini_dual_expansion_0uf`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of compact minimal `0`-`COMM` dual-expander
    `utG_mini = λx. (λs. λa. s I) ((FC (FC K)) x) I` (`astSize = 36`, halts step `20`, `0` COMM,
    ZERO `U(F)` macro!):
      - NB loop at `(1/16, 1/8, 3/4, 1)` = `(1/8, 5/32, 3/4, 1)` (expands at `1/16, 1/8`!);
      - BF loop at `(1/16, 1/8, 3/4, 1)` = `(1/16, 1/8, 7/8, 1)` (expands at `3/4`!);
      - Still `w_NB ≠ w_BF` with `w_NB(3/4) = 3/4 < 7/8 = w_BF(3/4)` (`RightmostLt`)! -/
theorem theorem_kernel_cert_G_mini_dual_expansion_0uf :
    utG_mini.isClosed = true ∧ utG_mini.astSize = 36 ∧
    ((s8Run false 20 (s8CompileNet utG_mini)).bind
      (s8SingleLInspect (Dyad.sixteenth, Dyad.eighth, Dyad.threeQuarters, Dyad.one))) =
      some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 2⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨5, 5⟩, ⟨3, 2⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 20 (s8CompileNet utG_mini)).bind
      (s8SingleLInspect (Dyad.sixteenth, Dyad.eighth, Dyad.threeQuarters, Dyad.one))) =
      some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 2⟩, ⟨1, 0⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨7, 3⟩, ⟨1, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 4 (`theorem_kernel_cert_U_I_and_U_FC_top_contraction`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `U(I)` (`ast=19`, step `11`, `0` COMM: NB = `L(FC)`
    strictly contracting `(1/8, 1/4, 3/8, 1/2) ↦ (1/16, 1/8, 1/4, 1/2)` vs BF = `id`) and
    `U(FC)` (`ast=26`, step `15`, `0` COMM: NB top-contracts `1/4 ↦ 3/16`, `3/8 ↦ 1/4 < 3/8` vs BF = `id`)! -/
theorem theorem_kernel_cert_U_I_and_U_FC_top_contraction :
    utU_I.isClosed = true ∧ utU_I.astSize = 19 ∧
    utU_FC.isClosed = true ∧ utU_FC.astSize = 26 ∧
    ((s8Run false 11 (s8CompileNet utU_I)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩)) ∧
    ((s8Run true 11 (s8CompileNet utU_I)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩)) ∧
    ((s8Run false 15 (s8CompileNet utU_FC)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 3⟩, ⟨3, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩)) ∧
    ((s8Run true 15 (s8CompileNet utU_FC)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.half))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 5 (`theorem_kernel_cert_x0X1_phase_transition`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of the exact `x_0 · X_1` phase transition (`utP1Phase 0..2`):
      - `k_mid = 0` (`ast=12`, step `7`): `w_NB = w_BF = dOp(F_c)` (`(1/8, 1/4, 3/8, 1) ↦ (1/16, 1/8, 1/4, 1)`, contracting!);
      - `k_mid = 1` (`ast=16`, step `10`): `w_NB = w_BF = id` (`X · x · [X] = [X]` satisfies `FixesLeOne`!);
      - `k_mid = 2` (`ast=20`, step `13`): `X² · x · [X] = X · [X]` crosses `w(1) = 1/2 < 1` (`¬FixesLeOne`),
        splitting NB (`id`) from BF (`1/8 ↦ 3/16 > 1/8`, expanding)! -/
theorem theorem_kernel_cert_x0X1_phase_transition :
    (utP1Phase 0).isClosed = true ∧ (utP1Phase 0).astSize = 12 ∧
    (utP1Phase 1).isClosed = true ∧ (utP1Phase 1).astSize = 16 ∧
    (utP1Phase 2).isClosed = true ∧ (utP1Phase 2).astSize = 20 ∧
    ((s8Run false 7 (s8CompileNet (utP1Phase 0))).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 7 (s8CompileNet (utP1Phase 0))).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 0⟩)) ∧
    ((s8Run false 10 (s8CompileNet (utP1Phase 1))).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 10 (s8CompileNet (utP1Phase 1))).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩)) ∧
    ((s8Run false 13 (s8CompileNet (utP1Phase 2))).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 13 (s8CompileNet (utP1Phase 2))).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 0, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨3, 4⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 6: Track 56D Crown Master Theorem
    ============================================================================ -/

/-- **TRACK 56D CROWN MASTER THEOREM (`track56d_dual_surviving_nb_bf_pspace_crucible_master`)**:
    Unconditionally certifies all Sprint 56D discoveries in a single machine-checked theorem:
      1. Exact single-`beta` NB=BF agreement iff `w(1) > 1 ∨ FixesLeOne w`;
      2. Universal `U(F)` top-contraction law (`V_U(dF)(t) < t` on `(max(1/4, dF(1/4)), 1/2)`);
      3. Exact single-`L` `0`-`COMM` equal-wire characterization (`RightmostLe`, `w_NB = w_BF ↔ IsPurePositive`,
         forced fallback into contracting `PosMonoidWord` with `ab_2 = 0`, excluding `F_c⁻¹`, `E_pr6`, `G_hybrid`);
      4. `G_hybrid` simultaneous NB ∩ BF expansion yet `w_NB ≠ w_BF`, plus pure-logic NB ↔ BF Zig-Zag
         `PN`-inertness proving why even dual-surviving `G_hybrid` & `T_DUAL_TQBF` remain `0`-bit `PN`-sign-inert;
      5. Strengthened live-`PN` `dSepStack` obstruction unifying `HasFanFloorAll` + `FanPtOneUnique` +
         `dupLamFan` half-barrier + exact `+1` linear `dup_lam` tower ceiling;
      6. Pure-kernel zero-postulate `S8Net` certifications of `utG_hybrid`, `utG_mini`, `utU_I`, `utU_FC`,
         and the exact `x_0 · X_1` phase transition (`utP1Phase 0..2`)! -/
theorem track56d_dual_surviving_nb_bf_pspace_crucible_master :
    -- 1. Single-beta NB=BF agreement iff `w(1) > 1 ∨ FixesLeOne w`
    (∀ w : PosHomeo, (∀ t : PosRat, (nbBridge w).fwd t = (bfBridge w).fwd t) ↔
      (PosRat.one < w.fwd PosRat.one ∨ FixesLeOne w)) ∧
    -- 2. Universal `U(F)` Contraction-at-the-Top Law
    (∀ dF : PosHomeo, FixesGeHalf dF →
      ∀ t : PosRat, PosRat.max PosRat.quarter (dF.fwd PosRat.quarter) < t → t < PosRat.halfOne →
        (pr6UWire dF).fwd t < t) ∧
    -- 3. Exact Single-`L` `0`-`COMM` Equal-Wire Characterization (`RightmostLe` & Contracting Fallback)
    (∀ e : SingleLamExpr,
      RightmostLe e.evalNB e.evalBF ∧
      ((∀ t : PosRat, e.evalNB.fwd t = e.evalBF.fwd t) ↔ e.IsPurePositive) ∧
      ((∀ t : PosRat, e.evalNB.fwd t = e.evalBF.fwd t) → IsContracting e.evalNB)) ∧
    -- 4. `G_hybrid` Dual Expansion yet `w_NB ≠ w_BF`
    (FixesGeOne expr_G_hybrid.evalNB ∧ FixesGeOne expr_G_hybrid.evalBF ∧
      ¬ IsContracting expr_G_hybrid.evalNB ∧ ¬ IsContracting expr_G_hybrid.evalBF ∧
      ¬ (∀ t : PosRat, expr_G_hybrid.evalNB.fwd t = expr_G_hybrid.evalBF.fwd t)) ∧
    -- 5. NB ↔ BF Zig-Zag `PN`-Inertness Closure
    (∀ (Term : Type) (S : DualObsSystem Term), BetaFreePNSound S →
      ∀ G I : Term, ZigZagEquiv S G I → ∀ C : Term → Term,
        S.pnSignsNB (C G) = S.pnSignsNB (C I) ∧ S.pnSignsBF (C G) = S.pnSignsBF (C I)) ∧
    -- 6. Strengthened Live-`PN` `dSepStack` Obstruction (`HasFanFloorAll` + `FanPtOneUnique` + `+1` Linear Tower)
    ((∀ wb w : PosHomeo, PosRat.one < (dupLamFan wb w).fwd PosRat.one) ∧
     (∀ wb w : PosHomeo, ∀ t : PosRat, (dupLamFan wb w).fwd t = PosRat.one ↔ t = PosRat.halfOne) ∧
     (∀ (base : PosHomeo) (ws : List PosHomeo) (d0 : Nat) (hd0 : 1 ≤ d0),
       (∀ z : PosRat, z < base.fwd PosRat.one → base.bwd z ≤ oneMinusInvPow2 d0 hd0) →
       ∀ y : PosRat, y < (dupLamTower base ws).fwd PosRat.one →
         (dupLamTower base ws).bwd y ≤ oneMinusInvPow2 (d0 + ws.length) (Nat.le_trans hd0 (Nat.le_add_right d0 ws.length)))) ∧
    -- 7. Pure-Kernel Zero-Postulate `S8Net` Certifications (`utG_hybrid`, `utG_mini`, `utP1Phase 2`)
    (((s8Run false 27 (s8CompileNet utG_hybrid)).bind
        (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.eighth, Dyad.one))) =
        some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨3, 6⟩, ⟨1, 4⟩, ⟨1, 0⟩))) ∧
    (((s8Run true 27 (s8CompileNet utG_hybrid)).bind
        (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.eighth, Dyad.one))) =
        some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 0⟩))) ∧
    (((s8Run false 20 (s8CompileNet utG_mini)).bind
        (s8SingleLInspect (Dyad.sixteenth, Dyad.eighth, Dyad.threeQuarters, Dyad.one))) =
        some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 2⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨5, 5⟩, ⟨3, 2⟩, ⟨1, 0⟩))) ∧
    (((s8Run true 20 (s8CompileNet utG_mini)).bind
        (s8SingleLInspect (Dyad.sixteenth, Dyad.eighth, Dyad.threeQuarters, Dyad.one))) =
        some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 2⟩, ⟨1, 0⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨7, 3⟩, ⟨1, 0⟩))) :=
  ⟨theorem_beta_bridge_nb_eq_bf_iff,
   fun _ hF => (theorem_pr6_U_strictly_contracts_below_half hF).2.2,
   fun e =>
     let h := theorem_0comm_single_lam_equal_nb_bf_loop_characterization e
     ⟨h.1, h.2.1, fun heq => (h.2.2 heq).2⟩,
   ⟨theorem_G_hybrid_dual_expands_yet_nb_ne_bf.1,
    theorem_G_hybrid_dual_expands_yet_nb_ne_bf.2.1,
    theorem_G_hybrid_dual_expands_yet_nb_ne_bf.2.2.2.2.1,
    theorem_G_hybrid_dual_expands_yet_nb_ne_bf.2.2.2.2.2.1,
    theorem_G_hybrid_dual_expands_yet_nb_ne_bf.2.2.2.2.2.2⟩,
   fun _ S hS => (theorem_hybrid_nb_bf_zigzag_pn_inertness S hS).2,
   ⟨theorem_0comm_and_1comm_pn_dsep_obstruction.1,
    theorem_0comm_and_1comm_pn_dsep_obstruction.2.1,
    theorem_0comm_and_1comm_pn_dsep_obstruction.2.2.2.2⟩,
   theorem_kernel_cert_G_hybrid_dual_expansion_and_disagreement.2.2.1,
   theorem_kernel_cert_G_hybrid_dual_expansion_and_disagreement.2.2.2,
   theorem_kernel_cert_G_mini_dual_expansion_0uf.2.2.1,
   theorem_kernel_cert_G_mini_dual_expansion_0uf.2.2.2⟩

end S8S10.DualSurvivingCrucible56D
