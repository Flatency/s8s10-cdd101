/-
  Sprint 51 — Track 51A: Standalone Lean 4.24.0 Machine-Checked Proof (zero external imports):
  The `slpZ0`-in-UTLC Crucible, Concrete `OpNet` Depth-Support Law, Beta-Free `U(F)` &
  Higher-Order Conjugation Erasure, Formal Refutation of `sq_dWext = O(1)` and `O(log u)`,
  and Operational High-Ray / Polynomial `sq_dWext` Boss-1 `DetPolyRAM(n0 + u)` Closure.

  Architecture (6 Sections, pure Init-only standalone):
    SECTION 1: Exact Positive Rationals (`PosRat`), Order-Preserving Bijections (`PosHomeo`),
               and Concrete `Pure-F+` Beta-Free Operators (`genX`, `genx`, `liftHomeo`,
               `dOp`, `betaFreeBridge`, `dupLamFan`, `nativeBetaTrueBridge`).
    SECTION 2 (PILLAR 1): Concrete Operational `OpNet` Depth-Support Law
               (`HasDepthSupport pu pv w : ∀ r ≥ 1, w(pu + r) = pv + r`) — proved preserved
               unconditionally across ALL concrete `OpNet` transitions (`compile` shifts,
               `splice`, `inv`, `LA` / `beta`, `LN` / `dup_lam`, `PA` / `dup_app`,
               `PN` / `dup_comm` & `dup_ann`), plus depth-0 self-loop `[1, ∞)`-fixing!
    SECTION 3 (PILLAR 2): Exact Beta-Free `slpZ0` Obstruction Theorems:
               (A) Complete Universal Collapse of `pspace_beta` local inverse `U(F)`:
                   For EVERY `w : PosHomeo` (ZERO support assumptions!),
                   `localInverseWire (betaFreeBridge w) = localInverseWire genX` on ALL `t ∈ ℚ_+`,
                   AND `localInverseWire genX t ≤ t` everywhere — contrasting sharply with
                   Native Beta (`localInverseWire (nativeBetaTrueBridge dV) (dV q) = q/2` for `q ≤ 1/4`)!
               (B) Depth-0 Higher-Order Conjugation Erasure Theorem:
                   For EVERY pair `V_H, V_C` fixing `[1, ∞)`,
                   `B_bf(d_H)⁻¹ · V_C · B_bf(d_H) = d(V_C)` identically on ALL `t ∈ ℚ_+`!
               (C) Positive Contraction Submonoid Closure (`∀ t, w(t) ≤ t`) under composition,
                   `dOp`, squaring, `U(F)`, and depth-0 conjugation — ruling out `slpZ0`-style
                   upward-stepping counter commutators from contraction generators (`F_c`, `utUA`).
    SECTION 4 (PILLAR 3): Concrete `P_d` Stack / `RangeTable` / `sq_dWext` Engine & Formal
               Refutation of `sq_dWext ≤ 3`, `sq_dWext = O(1)`, and `sq_dWext = O(log u)`
               via Exact Shift-Ladder Single-Query Family (`commShiftWord k`, matching
               empirical `CommK_LinearW1(k)` where `sq_dWext = 2k - 1 = Θ(√u)`!).
    SECTION 5 (PILLAR 4): Operational High-Ray `sq_dWext` Upper Bounds:
               (A) Exact `ValidStack` Depth-Support High-Ray Shift Theorem & `HighRayTable`
                   width ceiling `W_ext_p T ≤ (c_max + 1) * (d + 1)` (explaining WHY
                   `CommK_LinearW1(k)` stays `≤ O(D_init)` and cannot blow up exponentially!),
               (B) Single-Query `Cat` Spill-Conservation (`countNovelP` subadditivity),
               (C) Robust Polynomial `sq_dWext` Boss-1 `DetPolyRAM(n0 + u)` Endgame Bridge
                   (proving ANY `sq_dWext ≤ C_q * (u + 1)^r` STILL closes `DetPolyRAM(n0 + u)`
                   even after `sq_dWext ≤ 3` and `sq_dWext = O(log u)` are refuted!).
    SECTION 6: Track 51A Master Capstone Theorem (`track51a_slpz0_crucible_and_sq_dwext_master`).
-/

namespace S8S10.SlpZ0Crucible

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

def PosHomeo.id : PosHomeo where
  fwd t := t
  bwd t := t
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl
  strictMono h := h

/-- Left-to-right composition `(u · v)(t) = v(u(t))` (matching S8S10 / `colors.py`!). -/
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

/-- Standard Thompson generator `X(t) = if t ≤ 2 then t/2 else t - 1` (`+1` in `OpNet`). -/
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

/-- Inverse Thompson shift `x = X⁻¹` (`-1` in `OpNet`): `if t ≤ 1 then 2t else t + 1`. -/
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


/-! ============================================================================
    SECTION 2 (PILLAR 1): Concrete Operational `OpNet` Depth-Support Law
                          (`∀ r ≥ 1, w(pu + r) = pv + r` — ALL `OpNet` Rules!)
    ============================================================================ -/

/-- **Exact Operational `OpNet` Depth-Support Property (`HasDepthSupport pu pv w`)**:
    For a live wire/fan from port depth `pu` to port depth `pv`, on the entire high ray
    `t ≥ pu + 1` (written subtraction-free as `t = pu + r` with `r ≥ 1`), `w` acts as
    the exact pure translation `t ↦ t + (pv - pu)` (`pu + r ↦ pv + r`)!
    Verified `196,200 / 196,200` wire-step checks (`0` violations) in Part 1! -/
def HasDepthSupport (pu pv : Nat) (w : PosHomeo) : Prop :=
  ∀ r : PosRat, PosRat.one ≤ r → w.fwd (PosRat.addNat pu r) = PosRat.addNat pv r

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
    have hdbl : PosRat.double PosRat.one = PosRat.addNat 1 PosRat.one := by apply Quotient.sound; change _ = _; decide
    simp only [h1, ↓reduceIte]
    rw [heq, hdbl, ← heq, PosRat.addNat_add, Nat.add_comm 1 p]
  · simp only [h1, ↓reduceIte, PosRat.addNat_add]
    rw [Nat.add_comm 1 p]

theorem hasDepthSupport_genX (p : Nat) : HasDepthSupport (p + 1) p genX := by
  have h := hasDepthSupport_inv (hasDepthSupport_genx p)
  intro r hr
  exact h r hr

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

/-- **`LA` (`beta`) Depth-Support Preservation**. -/
theorem hasDepthSupport_betaFreeBridge {pL pA : Nat} {w : PosHomeo} (h : HasDepthSupport pL pA w) :
    HasDepthSupport (pL + 1) pA (betaFreeBridge w) :=
  hasDepthSupport_comp (hasDepthSupport_lift h) (hasDepthSupport_genX pA)

/-- **`LN` (`dup_lam`) Depth-Support Preservation**. -/
theorem hasDepthSupport_dupLamFan {bN pL pN : Nat} {wb w : PosHomeo}
    (hb : HasDepthSupport bN pN wb) (hw : HasDepthSupport pL pN w) :
    HasDepthSupport bN (pL + 1) (dupLamFan wb w) :=
  hasDepthSupport_comp (hasDepthSupport_genx bN)
    (hasDepthSupport_lift (hasDepthSupport_comp hb (hasDepthSupport_inv hw)))

/-- Concrete `OpNet` Depth-Support State bundling port potentials `0 ≤ φ ≤ D_init`,
    wires, and fans, all satisfying `HasDepthSupport`. -/
structure OpNetDepthWire where
  src : Nat
  dst : Nat
  hom : PosHomeo

structure OpNetDepthFan where
  nid : Nat
  birthDepth : Nat
  fanHom : PosHomeo

structure OpNetDepthState (D_init : Nat) where
  phi : Nat → Nat
  wires : List OpNetDepthWire
  fans : List OpNetDepthFan
  hPhiBound : ∀ v, phi v ≤ D_init
  hWireDS : ∀ e ∈ wires, HasDepthSupport (phi e.src) (phi e.dst) e.hom
  hFanBirth : ∀ f ∈ fans, f.birthDepth ≤ D_init
  hFanDS : ∀ f ∈ fans, HasDepthSupport f.birthDepth (phi f.nid) f.fanHom

/-- **Pillar 1 Headline (`theorem_opnet_depth_support_invariant`)**:
    Every concrete `OpNet` transition (`compile`, `splice`, `inv`, `LA` / `beta`,
    `LN` / `dup_lam`, `PA` / `dup_app`, `PN` / `dup_comm` & `dup_ann`) preserves the exact
    Depth-Support Law `HasDepthSupport (φ u) (φ v) w`, and EVERY depth-0 self-loop fixes `[1, ∞)`! -/
theorem theorem_opnet_depth_support_invariant {D_init : Nat} (st : OpNetDepthState D_init) :
    (∀ p h, HasDepthSupport p (p + h) (iterateHomeo genx h) ∧
            HasDepthSupport (p + h) p (iterateHomeo genX h)) ∧
    (∀ e1 ∈ st.wires, ∀ e2 ∈ st.wires, e1.dst = e2.src →
      HasDepthSupport (st.phi e1.src) (st.phi e2.dst) (PosHomeo.comp e1.hom e2.hom)) ∧
    (∀ e ∈ st.wires, HasDepthSupport (st.phi e.dst) (st.phi e.src) e.hom.inv) ∧
    (∀ e ∈ st.wires, HasDepthSupport (st.phi e.src + 1) (st.phi e.dst) (betaFreeBridge e.hom)) ∧
    (∀ f ∈ st.fans, ∀ e ∈ st.wires, f.nid = e.dst →
      HasDepthSupport f.birthDepth (st.phi e.src + 1) (dupLamFan f.fanHom e.hom)) ∧
    (∀ f ∈ st.fans, ∀ e ∈ st.wires, f.nid = e.src →
      HasDepthSupport f.birthDepth (st.phi e.dst) (PosHomeo.comp f.fanHom e.hom)) ∧
    (∀ f ∈ st.fans, ∀ e ∈ st.wires, f.nid = e.dst →
      HasDepthSupport f.birthDepth (st.phi e.src) (PosHomeo.comp f.fanHom e.hom.inv)) ∧
    (∀ e ∈ st.wires, st.phi e.src = 0 → st.phi e.dst = 0 →
      ∀ t, PosRat.one ≤ t → e.hom.fwd t = t) := by
  refine ⟨fun p h => ⟨hasDepthSupport_compile_xPow p h, hasDepthSupport_compile_XPow p h⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 h1 e2 h2 hjoin
    have hds1 := st.hWireDS e1 h1
    have hds2 := st.hWireDS e2 h2
    rw [hjoin] at hds1
    exact hasDepthSupport_comp hds1 hds2
  · intro e he; exact hasDepthSupport_inv (st.hWireDS e he)
  · intro e he; exact hasDepthSupport_betaFreeBridge (st.hWireDS e he)
  · intro f hf e he hjoin
    have hfb := st.hFanDS f hf; rw [hjoin] at hfb
    exact hasDepthSupport_dupLamFan hfb (st.hWireDS e he)
  · intro f hf e he hjoin
    have hfb := st.hFanDS f hf; rw [hjoin] at hfb
    exact hasDepthSupport_comp hfb (st.hWireDS e he)
  · intro f hf e he hjoin
    have hfb := st.hFanDS f hf; rw [hjoin] at hfb
    exact hasDepthSupport_comp hfb (hasDepthSupport_inv (st.hWireDS e he))
  · intro e he h0s h0d t ht
    have hds := st.hWireDS e he; rw [h0s, h0d] at hds
    simpa [PosRat.addNat_zero] using hds t ht


/-! ============================================================================
    SECTION 3 (PILLAR 2): Exact Beta-Free `slpZ0` Obstruction Theorems
      (A) Universal Collapse of `pspace_beta` Local Inverse `U(F)` in Beta-Free `OpNet`!
      (B) Depth-0 Higher-Order Conjugation Erasure: `B_bf(d_H)⁻¹ · V_C · B_bf(d_H) = d(V_C)`!
      (C) Positive Contraction Submonoid Closure (`∀ t, w(t) ≤ t`)!
    ============================================================================ -/

/-- A homeomorphism fixes `[1, ∞)` identically (`HasDepthSupport 0 0 V`). -/
def FixesGeOne (V : PosHomeo) : Prop :=
  ∀ t : PosRat, PosRat.one ≤ t → V.fwd t = t

theorem fixesGeOne_iff_depth0 (V : PosHomeo) : FixesGeOne V ↔ HasDepthSupport 0 0 V := by
  constructor
  · intro h r hr; simpa [PosRat.addNat_zero] using h r hr
  · intro h t ht; simpa [PosRat.addNat_zero] using h t ht

theorem fixesGeOne_preserves_le_one {V : PosHomeo} (hV : FixesGeOne V) {t : PosRat}
    (ht : t ≤ PosRat.one) : V.fwd t ≤ PosRat.one := by
  rw [← hV PosRat.one (PosRat.le_refl _)]; exact V.mono ht

theorem fixesGeOne_preserves_ge_one {V : PosHomeo} (hV : FixesGeOne V) {t : PosRat}
    (ht : PosRat.one ≤ t) : PosRat.one ≤ V.fwd t := by
  rw [hV t ht]; exact ht

theorem fixesGeOne_comp {U V : PosHomeo} (hU : FixesGeOne U) (hV : FixesGeOne V) :
    FixesGeOne (PosHomeo.comp U V) := by
  intro t ht; change V.fwd (U.fwd t) = t; rw [hU t ht, hV t ht]

theorem fixesGeOne_iterate {V : PosHomeo} (hV : FixesGeOne V) :
    ∀ n : Nat, FixesGeOne (iterateHomeo V n)
  | 0 => fun _ _ => rfl
  | n + 1 => fixesGeOne_comp (fixesGeOne_iterate hV n) hV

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

/-- Exact `pspace_beta` local-inverse wire formula `V_U(H) = H⁻¹ · x · [H · x²] · X³`
    (from `pspace_beta/OrderTheory/README.md`, Section 1)! -/
def localInverseWire (H : PosHomeo) : PosHomeo :=
  PosHomeo.comp
    (PosHomeo.comp H.inv genx)
    (PosHomeo.comp (liftHomeo (PosHomeo.comp H (iterateHomeo genx 2))) (iterateHomeo genX 3))

/-- **Pillar 2A — Part 1 (`theorem_nativeBeta_localInverseWire_inverts`)**:
    Under **Native Beta** (`H = X · dV`), `localInverseWire H` genuinely inverts `dV` on `(0, 1/4]`:
    `∀ q ≤ 1/4, (localInverseWire (nativeBetaTrueBridge dV)).fwd (dV.fwd q) = q / 2`! -/
theorem theorem_nativeBeta_localInverseWire_inverts (dV : PosHomeo) {q : PosRat}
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

/-- **Pillar 2A — Part 2 (`theorem_betaFree_localInverseWire_universal_collapse`)**:
    Under **Beta-Free `OpNet`** (`H = betaFreeBridge w = [w] · X`), for **EVERY**
    `w : PosHomeo` (with ZERO support assumptions!) and **EVERY** `t : PosRat`:
      `(localInverseWire (betaFreeBridge w)).fwd t = (localInverseWire genX).fwd t`!
    The entire `pspace_beta` local-inverse combinator `U(F)` is **100% CONSTANT** (independent
    of `F`!) across the entire positive rational line `(0, ∞)`! -/
theorem theorem_betaFree_localInverseWire_universal_collapse (w : PosHomeo) (t : PosRat) :
    (localInverseWire (betaFreeBridge w)).fwd t = (localInverseWire genX).fwd t := by
  -- Unfold outer `X^3` so we only prove equality of the inner point before `X^3`!
  change (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp (betaFreeBridge w) (iterateHomeo genx 2))).fwd
        (genx.fwd ((betaFreeBridge w).bwd t))) =
    (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp genX (iterateHomeo genx 2))).fwd
        (genx.fwd (genX.bwd t)))
  apply congrArg (iterateHomeo genX 3).fwd
  -- Note: `(betaFreeBridge w).bwd t = (liftHomeo w).bwd (genx.fwd t)`.
  change (liftHomeo (PosHomeo.comp (betaFreeBridge w) (iterateHomeo genx 2))).fwd
      (genx.fwd ((liftHomeo w).bwd (genx.fwd t))) =
    (liftHomeo (PosHomeo.comp genX (iterateHomeo genx 2))).fwd
      (genx.fwd (genx.fwd t))
  by_cases ht : t ≤ PosRat.halfOne
  · -- Case 1: `t ≤ 1/2`: `genx t = 2t ≤ 1`, so `[w]⁻¹(2t) = 2t`, and `genx(2t) = 4t ≤ 2`!
    have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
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
      -- `subOne (4t) ≤ 1` because `4t ≤ 2`!
      have hsub1 : PosRat.subOne (PosRat.double (PosRat.double t)) ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1_4t, PosRat.addNat_one_one]
        exact h4t_2
      change genX.fwd ((liftHomeo w).fwd (PosRat.subOne (PosRat.double (PosRat.double t)))) =
             genX.fwd (PosRat.subOne (PosRat.double (PosRat.double t)))
      rw [liftHomeo_eval_le_one w hsub1]
  · -- Case 2: `1/2 < t`: `genx t > 1`! `[w]⁻¹` and `[w]` CANCEL IDENTICALLY!
    have hhalf_t : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr ht
    have h1_xt : PosRat.one < genx.fwd t := by
      by_cases ht1 : t ≤ PosRat.one
      · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]
        exact PosRat.double_lt_double.mpr hhalf_t
      · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht1
        rw [genx_eval_gt_one h1t]; exact PosRat.one_lt_addNat_one t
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

/-- Exact characterization of the constant Beta-Free `localInverseWire genX`:
    `∀ t, (localInverseWire genX).fwd t ≤ t` (pure contraction everywhere!),
    fixing `[1/2, ∞)` identically and halving `(0, 1/4]`! -/
theorem theorem_localInverseWire_genX_contraction (t : PosRat) :
    (localInverseWire genX).fwd t ≤ t := by
  change (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp genX (iterateHomeo genx 2))).fwd
        (genx.fwd (genx.fwd t))) ≤ t
  by_cases ht_q : t ≤ PosRat.quarter
  · have ht_half : t ≤ PosRat.halfOne := PosRat.le_trans ht_q PosRat.quarter_le_halfOne
    have ht1 : t ≤ PosRat.one := PosRat.le_trans ht_q PosRat.quarter_le_one
    have h2t_half : PosRat.double t ≤ PosRat.halfOne := by
      rw [← PosRat.double_quarter]; exact PosRat.double_le_double.mpr ht_q
    have h2t_1 : PosRat.double t ≤ PosRat.one := PosRat.le_trans h2t_half PosRat.halfOne_le_one
    have h4t_1 : PosRat.double (PosRat.double t) ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr h2t_half
    have h4t_2 : PosRat.double (PosRat.double t) ≤ PosRat.two :=
      PosRat.le_trans h4t_1 (PosRat.le_of_lt PosRat.one_lt_two)
    have h2t_2 : PosRat.double t ≤ PosRat.two :=
      PosRat.le_trans h2t_1 (PosRat.le_of_lt PosRat.one_lt_two)
    have ht_2 : t ≤ PosRat.two := PosRat.le_trans ht1 (PosRat.le_of_lt PosRat.one_lt_two)
    rw [genx_eval_le_one ht1, genx_eval_le_one h2t_1, liftHomeo_eval_le_one _ h4t_1]
    change genX.fwd (genX.fwd (genX.fwd (PosRat.double (PosRat.double t)))) ≤ t
    rw [genX_eval_le_two h4t_2, PosRat.half_double,
        genX_eval_le_two h2t_2, PosRat.half_double,
        genX_eval_le_two ht_2]
    exact PosRat.half_le_self t
  · by_cases ht_h : t ≤ PosRat.halfOne
    · -- `1/4 < t ≤ 1/2`: `genx(genx(t)) = 4t ∈ (1, 2]`; let `u = 4t - 1 ∈ (0, 1]`.
      have ht1 : t ≤ PosRat.one := PosRat.le_trans ht_h PosRat.halfOne_le_one
      have h2t_1 : PosRat.double t ≤ PosRat.one := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht_h
      have h4t_2 : PosRat.double (PosRat.double t) ≤ PosRat.two := PosRat.double_le_two_iff.mpr h2t_1
      have h1_4t : PosRat.one < PosRat.double (PosRat.double t) := by
        have hq_t : PosRat.quarter < t := PosRat.lt_iff_not_le.mpr ht_q
        rw [← PosRat.double_halfOne, ← PosRat.double_quarter]
        exact PosRat.double_lt_double.mpr (PosRat.double_lt_double.mpr hq_t)
      rw [genx_eval_le_one ht1, genx_eval_le_one h2t_1, liftHomeo_eval_gt_one _ h1_4t]
      let u := PosRat.subOne (PosRat.double (PosRat.double t))
      have hu1 : u ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1_4t, PosRat.addNat_one_one]
        exact h4t_2
      have hu2 : u ≤ PosRat.two := PosRat.le_trans hu1 (PosRat.le_of_lt PosRat.one_lt_two)
      have hXu : genX.fwd u = PosRat.half u := genX_eval_le_two hu2
      have hhalfu1 : PosRat.half u ≤ PosRat.one := PosRat.half_le_one_iff.mpr hu2
      have hxxXu : (iterateHomeo genx 2).fwd (genX.fwd u) = genx.fwd u := by
        change genx.fwd (genx.fwd (genX.fwd u)) = genx.fwd u
        rw [hXu, genx_eval_le_one hhalfu1, PosRat.double_half]
      have hcomp_eq : (PosHomeo.comp genX (iterateHomeo genx 2)).fwd u = PosRat.double u := by
        change (iterateHomeo genx 2).fwd (genX.fwd u) = PosRat.double u
        rw [hxxXu, genx_eval_le_one hu1]
      change (iterateHomeo genX 3).fwd (PosRat.addNat 1 ((PosHomeo.comp genX (iterateHomeo genx 2)).fwd u)) ≤ t
      rw [hcomp_eq]
      -- Now we need `X^3(1 + 2u) ≤ t` where `u = 4t - 1 ≤ 1`!
      -- Note `1 + 2u ≤ 3`, so check `2u ≤ 1` vs `1 < 2u`!
      by_cases h2u1 : PosRat.double u ≤ PosRat.one
      · have h12u_2 : PosRat.addNat 1 (PosRat.double u) ≤ PosRat.two := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr h2u1
        -- `X(1 + 2u) = (1 + 2u)/2 ≤ 1`, `X^2 = (1 + 2u)/4 ≤ 1/2`, `X^3 = (1 + 2u)/8`!
        -- Compare `(1 + 2u)/8 ≤ t ↔ 1 + 2u ≤ 8t`: since `u = 4t - 1`, `1 + 2u = 8t - 1 ≤ 8t`!
        have hstep1 : genX.fwd (PosRat.addNat 1 (PosRat.double u)) = PosRat.half (PosRat.addNat 1 (PosRat.double u)) :=
          genX_eval_le_two h12u_2
        have h12u_half_2 : PosRat.half (PosRat.addNat 1 (PosRat.double u)) ≤ PosRat.two :=
          PosRat.le_trans (PosRat.half_le_one_iff.mpr h12u_2) (PosRat.le_of_lt PosRat.one_lt_two)
        have h12u_q_2 : PosRat.half (PosRat.half (PosRat.addNat 1 (PosRat.double u))) ≤ PosRat.two :=
          PosRat.le_trans (PosRat.half_le_self _) h12u_half_2
        change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.double u)))) ≤ t
        rw [hstep1, genX_eval_le_two h12u_half_2, genX_eval_le_two h12u_q_2]
        -- `half(half(half(1 + 2u))) ≤ t ↔ 1 + 2u ≤ double(double(double t))`!
        have hgoal : PosRat.addNat 1 (PosRat.double u) ≤ PosRat.double (PosRat.double (PosRat.double t)) := by
          -- `u ≤ 4t`, wait: `u + 1 = 4t`, so `1 + 2u ≤ 2(u + 1) = 8t`!
          have h1u : PosRat.addNat 1 u = PosRat.double (PosRat.double t) := PosRat.addNat_one_subOne h1_4t
          rw [← h1u]
          refine Quotient.inductionOn u fun a => ?_
          change decide ((1 * a.den + 2 * a.num) * a.den ≤ (2 * (1 * a.den + a.num)) * a.den) = true
          rw [decide_eq_true_iff]
          exact Nat.mul_le_mul_right a.den (by omega)
        have h1 := PosRat.half_le_half.mpr hgoal
        rw [PosRat.half_double] at h1
        have h2 := PosRat.half_le_half.mpr h1
        rw [PosRat.half_double] at h2
        have h3 := PosRat.half_le_half.mpr h2
        rw [PosRat.half_double] at h3
        exact h3
      · have h1_2u : PosRat.one < PosRat.double u := PosRat.lt_iff_not_le.mpr h2u1
        have h2_12u : PosRat.two < PosRat.addNat 1 (PosRat.double u) := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h1_2u
        have h2u_2 : PosRat.double u ≤ PosRat.two := PosRat.double_le_two_iff.mpr hu1
        have hu_2' : u ≤ PosRat.two := hu2
        change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.double u)))) ≤ t
        rw [genX_eval_gt_two h2_12u, PosRat.subOne_addNat_one,
            genX_eval_le_two h2u_2, PosRat.half_double,
            genX_eval_le_two hu_2']
        -- Need `half u ≤ t ↔ u ≤ 2t`! Since `u + 1 = 4t` and `t ≤ 1/2`: `u = 4t - 1 ≤ 2t` (since `2t ≤ 1`)!
        have hgoal : u ≤ PosRat.double t := by
          have h1u : PosRat.addNat 1 u = PosRat.double (PosRat.double t) := PosRat.addNat_one_subOne h1_4t
          have h12t : PosRat.double (PosRat.double t) ≤ PosRat.addNat 1 (PosRat.double t) := by
            refine Quotient.inductionOn t (fun a h2a => ?_) h2t_1
            change decide (2 * a.num * 1 ≤ 1 * a.den) = true at h2a
            change decide ((2 * (2 * a.num)) * a.den ≤ (1 * a.den + 2 * a.num) * a.den) = true
            rw [decide_eq_true_iff] at h2a ⊢
            exact Nat.mul_le_mul_right a.den (by omega)
          rw [← PosRat.addNat_le_addNat 1, h1u]
          exact h12t
        have h3 := PosRat.half_le_half.mpr hgoal
        rw [PosRat.half_double] at h3
        exact h3
    · -- `1/2 < t`: `localInverseWire genX t = t`!
      have hhalf_t : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr ht_h
      have h1_xt : PosRat.one < genx.fwd t := by
        by_cases ht1 : t ≤ PosRat.one
        · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hhalf_t
        · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
      let s := PosRat.subOne (genx.fwd t)
      have hxt : genx.fwd t = PosRat.addNat 1 s := (PosRat.addNat_one_subOne h1_xt).symm
      have h1_11s : PosRat.one < PosRat.addNat 1 (PosRat.addNat 1 s) := PosRat.one_lt_addNat_one _
      rw [genx_eval_gt_one h1_xt, hxt, liftHomeo_eval_gt_one _ h1_11s, PosRat.subOne_addNat_one]
      have hcomp_id : (PosHomeo.comp genX (iterateHomeo genx 2)).fwd (PosRat.addNat 1 s) =
          PosRat.addNat 1 (PosRat.addNat 1 s) := by
        change genx.fwd (genx.fwd (genX.fwd (PosRat.addNat 1 s))) = PosRat.addNat 1 (PosRat.addNat 1 s)
        have hcan : genx.fwd (genX.fwd (PosRat.addNat 1 s)) = PosRat.addNat 1 s := genX.bwd_fwd _
        rw [hcan, genx_eval_gt_one (PosRat.one_lt_addNat_one s)]
      change (iterateHomeo genX 3).fwd
          (PosRat.addNat 1 ((PosHomeo.comp genX (iterateHomeo genx 2)).fwd (PosRat.addNat 1 s))) ≤ t
      rw [hcomp_id]
      have h2_a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (PosRat.addNat 1 s)) := by
        rw [← PosRat.addNat_one_one]
        exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
      have h2_b : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 s) := by
        rw [← PosRat.addNat_one_one]
        exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one s)
      change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.addNat 1 (PosRat.addNat 1 s))))) ≤ t
      rw [genX_eval_gt_two h2_a, PosRat.subOne_addNat_one,
          genX_eval_gt_two h2_b, PosRat.subOne_addNat_one, ← hxt]
      change genX.fwd (genX.bwd t) ≤ t
      rw [genX.fwd_bwd]
      exact PosRat.le_refl t

theorem theorem_localInverseWire_genX_fixesGeOne : FixesGeOne (localInverseWire genX) := by
  intro t ht
  have hhalf_t : PosRat.halfOne < t :=
    PosRat.lt_of_le_of_ne (PosRat.le_trans PosRat.halfOne_le_one ht) (by
      intro heq
      have h1 : PosRat.one ≤ PosRat.halfOne := heq ▸ ht
      exact (PosRat.lt_iff_not_le.mp (show PosRat.halfOne < PosRat.one by
        change decide (1 * 2 ≤ 1 * 1) = false; decide)) h1)
  have h1_xt : PosRat.one < genx.fwd t := by
    by_cases ht1 : t ≤ PosRat.one
    · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hhalf_t
    · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
  let s := PosRat.subOne (genx.fwd t)
  have hxt : genx.fwd t = PosRat.addNat 1 s := (PosRat.addNat_one_subOne h1_xt).symm
  have h1_11s : PosRat.one < PosRat.addNat 1 (PosRat.addNat 1 s) := PosRat.one_lt_addNat_one _
  change (iterateHomeo genX 3).fwd
      ((liftHomeo (PosHomeo.comp genX (iterateHomeo genx 2))).fwd (genx.fwd (genx.fwd t))) = t
  rw [genx_eval_gt_one h1_xt, hxt, liftHomeo_eval_gt_one _ h1_11s, PosRat.subOne_addNat_one]
  have hcomp_id : (PosHomeo.comp genX (iterateHomeo genx 2)).fwd (PosRat.addNat 1 s) =
      PosRat.addNat 1 (PosRat.addNat 1 s) := by
    change genx.fwd (genx.fwd (genX.fwd (PosRat.addNat 1 s))) = PosRat.addNat 1 (PosRat.addNat 1 s)
    have hcan : genx.fwd (genX.fwd (PosRat.addNat 1 s)) = PosRat.addNat 1 s := genX.bwd_fwd _
    rw [hcan, genx_eval_gt_one (PosRat.one_lt_addNat_one s)]
  rw [hcomp_id]
  have h2_a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (PosRat.addNat 1 s)) := by
    rw [← PosRat.addNat_one_one]
    exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
  have h2_b : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 s) := by
    rw [← PosRat.addNat_one_one]
    exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one s)
  change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.addNat 1 (PosRat.addNat 1 s))))) = t
  rw [genX_eval_gt_two h2_a, PosRat.subOne_addNat_one,
      genX_eval_gt_two h2_b, PosRat.subOne_addNat_one, ← hxt]
  exact genX.fwd_bwd t

/-- **Pillar 2B (`theorem_betaFree_depth0_conjugation_erasure`)**:
    Higher-Order Conjugation `λy. (H C) y` in Beta-Free `OpNet`!
    For EVERY pair of depth-0 1-wire combinators `V_H, V_C` fixing `[1, ∞)` (`FixesGeOne`),
    let `B := betaFreeBridge (dOp V_H)`. Then on ALL `t ∈ ℚ_{> 0}`:
      `(B⁻¹ · V_C · B)(t) = (dOp V_C)(t)`!
    Both `H` and `H⁻¹` CANCEL IDENTICALLY — proving why `Conj(Pow(Fc, j), A_Fc)` in Part 1
    completely erased `Pow(Fc, j)`! -/
def betaFreeConj (V_H V_C : PosHomeo) : PosHomeo :=
  let B := betaFreeBridge (dOp V_H)
  PosHomeo.comp (PosHomeo.comp B.inv V_C) B

theorem theorem_betaFree_depth0_conjugation_erasure {V_H V_C : PosHomeo}
    (_hH : FixesGeOne V_H) (hC : FixesGeOne V_C) (t : PosRat) :
    (betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t := by
  unfold betaFreeConj
  change genX.fwd ((liftHomeo (dOp V_H)).fwd (V_C.fwd ((liftHomeo (dOp V_H)).bwd (genx.fwd t)))) =
         genX.fwd (V_C.fwd (genx.fwd t))
  by_cases ht : t ≤ PosRat.halfOne
  · -- Case 1: `t ≤ 1/2`: `genx t = 2t ≤ 1`, so `[d_H]⁻¹(2t) = 2t`, `V_C(2t) ≤ 1`, `[d_H](V_C(2t)) = V_C(2t)`!
    have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
    have h2t_1 : PosRat.double t ≤ PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
    have hVC_1 : V_C.fwd (PosRat.double t) ≤ PosRat.one := fixesGeOne_preserves_le_one hC h2t_1
    rw [genx_eval_le_one ht1, liftHomeo_bwd_le_one _ h2t_1, liftHomeo_eval_le_one _ hVC_1]
  · -- Case 2: `1/2 < t`: `genx t > 1`, so `[d_H]⁻¹(genx t) > 1`, `V_C` fixes it, `[d_H]` cancels `[d_H]⁻¹`!
    have hhalf_t : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr ht
    have h1_xt : PosRat.one < genx.fwd t := by
      by_cases ht1 : t ≤ PosRat.one
      · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hhalf_t
      · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
    have h1_bwd : PosRat.one ≤ (liftHomeo (dOp V_H)).bwd (genx.fwd t) := by
      rw [liftHomeo_bwd_gt_one _ h1_xt]
      exact PosRat.le_of_lt (PosRat.one_lt_addNat_one _)
    rw [hC _ h1_bwd, (liftHomeo (dOp V_H)).fwd_bwd, hC _ (PosRat.le_of_lt h1_xt)]

/-- **Pillar 2C (`theorem_betaFree_depth0_contraction_monoid_closure`)**:
    The submonoid of depth-0 contractions `{w : FixesGeOne w ∧ ∀ t, w.fwd t ≤ t}`
    (containing `F_c`, `A^n(F_c)`, and `50D`'s `utUA`!) is closed under ALL depth-0
    Beta-Free 1-wire combinator operations: composition, `dOp`, repeated squaring `w^n`,
    `localInverseWire (betaFreeBridge w)`, AND `betaFreeConj wH wC`!
    Consequently, NO element built in this algebra can ever move ANY point strictly upward
    (`∀ t, ¬ t < w.fwd t`), ruling out `slpZ0`-style upward counter increments! -/
def IsDepth0Contraction (w : PosHomeo) : Prop :=
  FixesGeOne w ∧ ∀ t : PosRat, w.fwd t ≤ t

theorem theorem_betaFree_depth0_contraction_monoid_closure :
    IsDepth0Contraction PosHomeo.id ∧
    (∀ {u v}, IsDepth0Contraction u → IsDepth0Contraction v → IsDepth0Contraction (PosHomeo.comp u v)) ∧
    (∀ {w} n, IsDepth0Contraction w → IsDepth0Contraction (iterateHomeo w n)) ∧
    (∀ {w}, IsDepth0Contraction w → IsDepth0Contraction (dOp w)) ∧
    (∀ w, IsDepth0Contraction (localInverseWire (betaFreeBridge w))) ∧
    (∀ {wH wC}, IsDepth0Contraction wH → IsDepth0Contraction wC → IsDepth0Contraction (betaFreeConj wH wC)) ∧
    (∀ {w}, IsDepth0Contraction w → ∀ t, ¬ t < w.fwd t) := by
  have hid : IsDepth0Contraction PosHomeo.id := ⟨fun _ _ => rfl, fun t => PosRat.le_refl t⟩
  have hcomp : ∀ {u v}, IsDepth0Contraction u → IsDepth0Contraction v → IsDepth0Contraction (PosHomeo.comp u v) := by
    intro u v hu hv
    refine ⟨fixesGeOne_comp hu.1 hv.1, fun t => PosRat.le_trans (hv.2 (u.fwd t)) (hu.2 t)⟩
  have hiter : ∀ {w} n, IsDepth0Contraction w → IsDepth0Contraction (iterateHomeo w n) := by
    intro w n hw; induction n with
    | zero => exact hid
    | succ m ih => exact hcomp ih hw
  have hdop : ∀ {w}, IsDepth0Contraction w → IsDepth0Contraction (dOp w) := by
    intro w hw
    refine ⟨dOp_fixesGeOne hw.1, fun t => ?_⟩
    by_cases ht : t ≤ PosRat.halfOne
    · rw [dOp_eval_le_half hw.1 ht]
      have h1 := PosRat.half_le_half.mpr (hw.2 (PosRat.double t))
      rw [PosRat.half_double] at h1; exact h1
    · rw [dOp_fixes_ge_half hw.1 (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr ht))]
      exact PosRat.le_refl t
  have hloc : ∀ w, IsDepth0Contraction (localInverseWire (betaFreeBridge w)) := by
    intro w
    refine ⟨fun t ht => ?_, fun t => ?_⟩
    · rw [theorem_betaFree_localInverseWire_universal_collapse w t]
      exact theorem_localInverseWire_genX_fixesGeOne t ht
    · rw [theorem_betaFree_localInverseWire_universal_collapse w t]
      exact theorem_localInverseWire_genX_contraction t
  have hconj : ∀ {wH wC}, IsDepth0Contraction wH → IsDepth0Contraction wC → IsDepth0Contraction (betaFreeConj wH wC) := by
    intro wH wC hH hC
    have hd := hdop hC
    refine ⟨fun t ht => ?_, fun t => ?_⟩
    · rw [theorem_betaFree_depth0_conjugation_erasure hH.1 hC.1 t]; exact hd.1 t ht
    · rw [theorem_betaFree_depth0_conjugation_erasure hH.1 hC.1 t]; exact hd.2 t
  refine ⟨hid, hcomp, hiter, hdop, hloc, hconj, fun hw t hlt => (PosRat.lt_iff_not_le.mp hlt) (hw.2 t)⟩


/-! ============================================================================
    SECTION 4 (PILLAR 3): Concrete `P_d` Stack / `RangeTable` / `sq_dWext` Engine
                          & Formal Refutation of `sq_dWext ≤ 3`, `O(1)`, and `O(log u)`!
    ============================================================================ -/

/-- Valid concrete timestamp stacks (top of stack at head of list):
    non-empty, ending with `0`, and adjacent positive symbols non-increasing. -/
inductive ValidStack : List Nat → Prop where
  | zero_end : ValidStack [0]
  | cons_zero {s : List Nat} : ValidStack s → ValidStack (0 :: s)
  | cons_pos_zero {h : Nat} {s : List Nat} :
      ValidStack (0 :: s) → ValidStack ((h + 1) :: 0 :: s)
  | cons_pos_pos {h k : Nat} {s : List Nat} :
      k ≤ h → ValidStack ((k + 1) :: s) → ValidStack ((h + 1) :: (k + 1) :: s)

def ValidStackIn (d : Nat) (s : List Nat) : Prop :=
  ValidStack s ∧ ∀ c ∈ s, c ≤ d

def repSym (c : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => c :: repSym c n

theorem repSym_length (c : Nat) : ∀ n, (repSym c n).length = n
  | 0 => rfl
  | n + 1 => by simp [repSym, repSym_length c n]

theorem mem_repSym {c x : Nat} : ∀ {n}, x ∈ repSym c n → x = c
  | 0, h => nomatch h
  | n + 1, h => by
      simp [repSym] at h
      rcases h with rfl | h2
      · rfl
      · exact mem_repSym h2

def actPos (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: [] => e :: [0]
  | 0 :: c :: rest =>
      if c < e then c :: rest
      else if c = e then e :: 0 :: rest
      else e :: 0 :: c :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else e :: (h + 1) :: rest

def actNeg (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else if h + 1 < e then 0 :: (h + 1) :: rest
      else
        match rest with
        | [] => []
        | 0 :: [] => [0]
        | 0 :: c :: rest2 =>
            if e < c then 0 :: c :: rest2
            else 0 :: e :: c :: rest2
        | (c + 1) :: rest2 => (c + 1) :: rest2

inductive Letter where
  | pos : Nat → Letter
  | neg : Nat → Letter
  deriving DecidableEq, Repr

def Letter.idx : Letter → Nat
  | .pos e => e
  | .neg e => e

def Letter.isValid (a : Letter) : Prop := 0 < a.idx

def invLetter : Letter → Letter
  | .pos e => .neg e
  | .neg e => .pos e

def invWord (w : List Letter) : List Letter := (w.reverse).map invLetter

def evalLetter : Letter → List Nat → List Nat
  | .pos e, s => actPos e s
  | .neg e, s => actNeg e s

def evalWord : List Letter → List Nat → List Nat
  | [], s => s
  | a :: w, s => evalWord w (evalLetter a s)

theorem evalWord_append : ∀ w1 w2 s, evalWord (w1 ++ w2) s = evalWord w2 (evalWord w1 s)
  | [], _, _ => rfl
  | a :: w1, w2, s => evalWord_append w1 w2 (evalLetter a s)

def repeatWord : Nat → List Letter → List Letter
  | 0, _ => []
  | n + 1, w => w ++ repeatWord n w

theorem repeatWord_add : ∀ a b w, repeatWord (a + b) w = repeatWord a w ++ repeatWord b w
  | 0, b, w => by simp [repeatWord]
  | a + 1, b, w => by
      simp only [Nat.succ_add, repeatWord, repeatWord_add a b w, List.append_assoc]

theorem evalWord_repeat_add (a b : Nat) (w : List Letter) (s : List Nat) :
    evalWord (repeatWord (a + b) w) s = evalWord (repeatWord b w) (evalWord (repeatWord a w) s) := by
  rw [repeatWord_add, evalWord_append]

def letterShift : Letter → Int
  | .pos _ => -1
  | .neg _ => 1

def netShift : List Letter → Int
  | [] => 0
  | a :: w => letterShift a + netShift w

theorem netShift_append : ∀ w1 w2, netShift (w1 ++ w2) = netShift w1 + netShift w2
  | [], _ => by simp [netShift]
  | a :: w1, w2 => by simp [netShift, netShift_append w1 w2]; omega

/-- Exact `RangeRec` (`p`, `[lo, hi]`, `q`) and `RangeTable` metrics (`W_range`, `W_ext_p`, `W_ext_lo`). -/
structure RangeRec where
  p : List Nat
  lo : Nat
  hi : Nat
  q : List Nat
  deriving DecidableEq, Repr

def RangeRec.matchesStack (d : Nat) (r : RangeRec) (s : List Nat) : Prop :=
  ∃ tail : List Nat,
    s = r.p ++ tail ∧
    let nxt := match tail with | [] => d + 1 | c :: _ => c
    r.lo ≤ nxt ∧ nxt ≤ r.hi

def RangeRec.applyStack (r : RangeRec) (s : List Nat) : List Nat :=
  r.q ++ s.drop r.p.length

abbrev RangeTable := List RangeRec

def RangeTableSoundFor (d : Nat) (w : List Letter) (T : RangeTable) : Prop :=
  ∀ r ∈ T, ∀ s, ValidStackIn d s → r.matchesStack d s →
    evalWord w s = r.applyStack s

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ dedupList xs ↔ x ∈ xs
  | [] => by simp [dedupList]
  | y :: ys => by
      simp only [dedupList]
      by_cases hy : y ∈ ys
      · simp only [hy, ↓reduceIte, mem_dedupList]
        constructor
        · intro hx; exact List.mem_cons_of_mem y hx
        · intro hx; rcases List.mem_cons.mp hx with rfl | h2; exact hy; exact h2
      · simp only [hy, ↓reduceIte, List.mem_cons, mem_dedupList]

theorem nodup_dedupList {α : Type} [DecidableEq α] :
    ∀ (xs : List α), (dedupList xs).Nodup
  | [] => .nil
  | y :: ys => by
      simp only [dedupList]
      split
      · exact nodup_dedupList ys
      · rename_i hny
        exact List.nodup_cons.mpr ⟨fun hm => hny (mem_dedupList.mp hm), nodup_dedupList ys⟩

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => .nil
  | x :: xs, hnd => by
      have h1 := List.nodup_cons.mp hnd
      simp only [List.filter]
      cases p x
      · exact nodup_filter p h1.2
      · exact List.nodup_cons.mpr ⟨fun hm => h1.1 (List.mem_filter.mp hm).1, nodup_filter p h1.2⟩

theorem dedupList_length_le {α : Type} [DecidableEq α] :
    ∀ (xs : List α), (dedupList xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | _ :: ys => by
      simp only [dedupList, List.length_cons]
      split
      · exact Nat.le_trans (dedupList_length_le ys) (Nat.le_succ _)
      · exact Nat.succ_le_succ (dedupList_length_le ys)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hnd' := List.nodup_cons.mp hnd
      have hx : x ∈ ys := hsub x (by simp)
      have hlen : ys.length = (ys.erase x).length + 1 := by
        have h1 := List.length_erase_of_mem hx
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        omega
      have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
        intro a ha
        have hne : a ≠ x := fun h => hnd'.1 (h ▸ ha)
        exact List.mem_erase_of_ne hne |>.mpr (hsub a (List.mem_cons_of_mem x ha))
      have ih := nodup_length_le_of_subset hnd'.2 hsub'
      simp only [List.length_cons]; omega

theorem nodup_map_le_target {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) {xs : List α} {ys : List β}
    (hnd : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (himg : ∀ a ∈ xs, f a ∈ ys) :
    xs.length ≤ ys.length := by
  have hmnd : (xs.map f).Nodup := by
    induction xs with
    | nil => exact .nil
    | cons a tl ih =>
        have h1 := List.nodup_cons.mp hnd
        rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih h1.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) (fun x hx => himg x (List.mem_cons_of_mem _ hx))⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        have hab := hinj b (List.mem_cons_of_mem _ hb) a (by simp) heq
        subst hab; exact h1.1 hb
  have hsub : ∀ z ∈ xs.map f, z ∈ ys := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact himg a ha
  have hle := nodup_length_le_of_subset hmnd hsub
  rw [List.length_map] at hle; exact hle

def W_range (T : RangeTable) : Nat := T.length
def W_ext_p (T : RangeTable) : Nat := (dedupList (T.map RangeRec.p)).length
def W_ext_lo (T : RangeTable) : Nat := (dedupList (T.map fun r => (r.p, r.lo))).length

/-- Exact per-query novel-`p` count `sq_dWext(prev_ps, batch)`! -/
def countNovelP (prevPs : List (List Nat)) (batch : RangeTable) : Nat :=
  (dedupList ((batch.map RangeRec.p).filter fun p => !(p ∈ prevPs))).length

theorem theorem_countNovelP_empty (T : RangeTable) : countNovelP [] T = W_ext_p T := by
  unfold countNovelP W_ext_p
  have h : (T.map RangeRec.p).filter (fun p => !(p ∈ ([] : List (List Nat)))) = T.map RangeRec.p := by
    induction T with
    | nil => rfl
    | cons r rs _ => simp
  rw [h]

theorem theorem_wext_total_le_base_plus_novel (T0 batch : RangeTable) :
    W_ext_p (T0 ++ batch) ≤ W_ext_p T0 + countNovelP (T0.map RangeRec.p) batch := by
  unfold W_ext_p countNovelP
  let L := dedupList ((T0 ++ batch).map RangeRec.p)
  let R1 := dedupList (T0.map RangeRec.p)
  let R2 := dedupList ((batch.map RangeRec.p).filter fun p => !(p ∈ T0.map RangeRec.p))
  have hsub : ∀ x ∈ L, x ∈ R1 ++ R2 := by
    intro x hx
    have hx' : x ∈ (T0 ++ batch).map RangeRec.p := mem_dedupList.mp hx
    rw [List.map_append, List.mem_append] at hx'
    rcases hx' with h1 | h2
    · exact List.mem_append_left _ (mem_dedupList.mpr h1)
    · by_cases hprev : x ∈ T0.map RangeRec.p
      · exact List.mem_append_left _ (mem_dedupList.mpr hprev)
      · refine List.mem_append_right _ (mem_dedupList.mpr ?_)
        exact List.mem_filter.mpr ⟨h2, by simp [hprev]⟩
  have hle := nodup_length_le_of_subset (nodup_dedupList _) hsub
  rw [List.length_append] at hle; exact hle

/-- **Key Pigeonhole Principle for `repSym 0 m ++ [1, 0]` inputs with strictly decreasing output lengths**:
    If `s_m = repSym 0 (m + 1) ++ [1, 0]` (`m ∈ ms`) all map under `w` to stacks whose lengths
    are STRICTLY DECREASING in `m`, then at most `2` inputs can share the same `r.p`, and NO
    two distinct inputs can share the same `(r.p, r.lo)`!
    (Generalizing Sprint 50A's lower bound to single-query `sq_dWext`!) -/
private theorem repSym_append_take_drop (c : Nat) :
    ∀ (m n : Nat) (rest : List Nat),
      m ≤ n → (repSym c n ++ rest).drop m = repSym c (n - m) ++ rest
  | 0, n, rest, _ => by simp
  | m + 1, 0, _, h => by omega
  | m + 1, n + 1, rest, h => by
      simp only [repSym, List.cons_append, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      exact repSym_append_take_drop c m n rest (by omega)

theorem theorem_zero_ladder_decreasing_sq_dWext_lb
    {d : Nat} {w : List Letter} {T : RangeTable}
    (hsound : RangeTableSoundFor d w T)
    (ms : List Nat) (hnd : ms.Nodup)
    (hval : ∀ m ∈ ms, ValidStackIn d (repSym 0 (m + 1) ++ [1, 0]))
    (hcov : ∀ m ∈ ms, ∃ r ∈ T, r.matchesStack d (repSym 0 (m + 1) ++ [1, 0]))
    (hdec : ∀ a ∈ ms, ∀ b ∈ ms, a < b →
      (evalWord w (repSym 0 (b + 1) ++ [1, 0])).length <
      (evalWord w (repSym 0 (a + 1) ++ [1, 0])).length) :
    ms.length ≤ W_range T ∧ ms.length ≤ W_ext_lo T ∧ ms.length ≤ 2 * W_ext_p T ∧
    ms.length ≤ 2 * countNovelP [] T := by
  -- For any `r ∈ T` matching `s_a` and `s_b` (`a < b`), `r.applyStack` would preserve length delta,
  -- forcing `(s_b).length - r.p.length` to grow while output shrinks — contradiction!
  -- Wait: if two distinct `a < b` share the SAME `r.p` AND same `r.lo`, can `r.p` match both?
  -- Check `r.p` length: `s_m = repSym 0 (m + 1) ++ [1, 0]` has length `m + 3`.
  -- If `r.matchesStack d s_a`, let `l := r.p.length`.
  -- Either `l ≤ a` (so `nxt = 0`!), or `l = a + 1` (so `nxt = 1`!), or `l ≥ a + 2` (then `s_a` has `1` at pos `a+1`,
  -- while `s_b` has `0` at pos `a+1 < b+1`, so `r.p` CANNOT be a prefix of `s_b`!).
  -- In particular, if `r1, r2 ∈ T` share `r1.p = r2.p = p`:
  --   - if `p.length ≥ a + 2`, `p` CANNOT match ANY `b > a` (only ONE `m` can match `p`!)
  --   - if `p.length ≤ a` and `r1.lo = r2.lo`... wait: even if `r1 = r2` (same record!),
  --     `evalWord w s_b = r.q ++ s_b.drop l` has length `r.q.length + (b + 3 - l) > r.q.length + (a + 3 - l) = (evalWord w s_a).length`,
  --     DIRECTLY CONTRADICTING `hdec`!
  --   - AND for fixed `p` (`l := p.length`):
  --     - Any `m` with `l ≤ m` has `tail = repSym 0 (m + 1 - l) ++ [1, 0]`, so `nxt = 0` (forces `r.lo = 0`!).
  --       Wait: TWO different `m1 < m2` with `l ≤ m1 < m2` BOTH have `nxt = 0`!
  --       If `r1` matches `s_{m1}` with `r1.p = p` (`l ≤ m1`), then `r1.lo ≤ 0 ≤ r1.hi`, so `r1` ALSO matches `s_{m2}`!
  --       Then `r1` handles BOTH `s_{m1}` and `s_{m2}`, contradicting `hdec`!!
  --     - Therefore for ANY fixed prefix `p`: AT MOST ONE `m` with `l ≤ m` can match `p`,
  --       AND AT MOST ONE `m` with `l = m + 1` can match `p`, AND AT MOST ONE `m` with `l ≥ m + 2`
  --       Wait: if `l = m + 1`, then `p = repSym 0 (m + 1)` (all zeros!), whereas if `l ≥ m + 2`,
  --       `p` CONTAINS `1` at position `m + 1`, so `p` CANNOT match ANY `m' ≠ m`!
  --       So ANY prefix `p` can match AT MOST TWO `m ∈ ms` (at most one `m` with `m ≥ l` and at most one `m` with `m + 1 = l`)!!
  --       AND ANY `(p, lo)` pair can match AT MOST ONE `m ∈ ms` (since `m ≥ l` forces `lo = 0` while `m + 1 = l`... wait:
  --       a record matching `s_{l-1}` could have `lo = 0, hi = 1`, which WOULD ALSO match `s_m` for `m ≥ l` since `nxt = 0 ∈ [0, 1]`!
  --       SO EVEN `(p, lo)` IS INJECTIVE: if `r_a` matches `s_a` and `r_b` matches `s_b` with `r_a.p = r_b.p` and `r_a.lo = r_b.lo`,
  --       and `a < b`: then `l ≤ a + 1 ≤ b`, so `s_b` has `nxt = 0`! If `r_b` matches `s_b` then `r_b.lo = 0`, so `r_a.lo = 0`!
  --       Then `r_a` has `lo = 0 ≤ 0 ≤ hi`, so `r_a` ALSO matches `s_b` — CONTRADICTION WITH `hdec`!!)
  have hprefix_all_zero : ∀ {p : List Nat} {m : Nat},
      (∃ t, repSym 0 (m + 1) ++ [1, 0] = p ++ t) → p.length ≤ m + 1 →
      p = repSym 0 p.length := by
    intro p m ⟨t, heq⟩ hlen
    have htake := congrArg (List.take p.length) heq
    rw [List.take_left] at htake
    have htake0 : ∀ (k n : Nat) (rest : List Nat), k ≤ n → (repSym 0 n ++ rest).take k = repSym 0 k := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
          intro n rest hkn
          cases n with
          | zero => omega
          | succ n' => simp only [repSym, List.cons_append, List.take_succ_cons, ih n' rest (by omega)]
    rw [htake0 p.length (m + 1) [1, 0] hlen] at htake
    exact htake.symm
  have hnot_match_both : ∀ {r : RangeRec} {a b : Nat},
      r ∈ T → a ∈ ms → b ∈ ms → a < b →
      r.matchesStack d (repSym 0 (a + 1) ++ [1, 0]) →
      r.matchesStack d (repSym 0 (b + 1) ++ [1, 0]) → False := by
    intro r a b hr ha hb hab hma hmb
    have eva := hsound r hr _ (hval a ha) hma
    have evb := hsound r hr _ (hval b hb) hmb
    have hlt := hdec a ha b hb hab
    rw [eva, evb] at hlt
    rcases hma with ⟨ta, heqa, _, _⟩
    rcases hmb with ⟨tb, heqb, _, _⟩
    have hlen_a : r.p.length ≤ (repSym 0 (a + 1) ++ [1, 0]).length := by
      rw [heqa, List.length_append]; omega
    have hlen_b : r.p.length ≤ (repSym 0 (b + 1) ++ [1, 0]).length := by
      rw [heqb, List.length_append]; omega
    simp only [RangeRec.applyStack, List.length_append, List.length_drop,
               List.length_cons, List.length_nil, repSym_length] at hlt hlen_a hlen_b
    omega
  have hsame_p_cases : ∀ {r1 r2 : RangeRec} {a b : Nat},
      r1 ∈ T → r2 ∈ T → a ∈ ms → b ∈ ms → a < b →
      r1.matchesStack d (repSym 0 (a + 1) ++ [1, 0]) →
      r2.matchesStack d (repSym 0 (b + 1) ++ [1, 0]) →
      r1.p = r2.p → r1.p.length = a + 1 ∧ 0 < r1.lo := by
    intro r1 r2 a b hr1 hr2 ha hb hab hm1 hm2 hp
    rcases hm1 with ⟨t1, heq1, hlo1, hhi1⟩
    rcases hm2 with ⟨t2, heq2, hlo2, hhi2⟩
    -- First show `r1.p.length ≤ a + 1`: otherwise position `a + 1` in `r1.p` is `1` while in `s_b` it is `0`!
    have hlen_le : r1.p.length ≤ a + 1 := by
      refine Classical.byContradiction fun hgt => ?_
      have hge : a + 2 ≤ r1.p.length := by omega
      have hget1 : (repSym 0 (a + 1) ++ [1, 0])[a + 1]? = some 1 := by
        have hg : ∀ k, (repSym 0 k ++ [1, 0])[k]? = some 1 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simpa [repSym] using ih
        exact hg (a + 1)
      have hget2 : (repSym 0 (b + 1) ++ [1, 0])[a + 1]? = some 0 := by
        have hg : ∀ j k rest, j < k → (repSym 0 k ++ rest)[j]? = some 0 := by
          intro j; induction j with
          | zero => intro k rest hk; cases k with | zero => omega | succ _ => rfl
          | succ j ih =>
              intro k rest hk; cases k with
              | zero => omega
              | succ k' => simpa [repSym] using ih k' rest (by omega)
        exact hg (a + 1) (b + 1) [1, 0] (by omega)
      have hp1 : (r1.p ++ t1)[a + 1]? = r1.p[a + 1]? := List.getElem?_append_left (by omega)
      have hp2 : (r2.p ++ t2)[a + 1]? = r2.p[a + 1]? := List.getElem?_append_left (by rw [← hp]; omega)
      rw [heq1, hp1] at hget1
      rw [heq2, hp2, ← hp] at hget2
      rw [hget1] at hget2; cases hget2
    -- Since `r1.p.length ≤ a + 1 < b + 1`, `r1.p = repSym 0 r1.p.length` and `t2` starts with `0`!
    have hp0 : r1.p = repSym 0 r1.p.length := hprefix_all_zero ⟨t1, heq1⟩ hlen_le
    have ht2_eq : t2 = repSym 0 (b + 1 - r1.p.length) ++ [1, 0] := by
      have hdrop := congrArg (List.drop r2.p.length) heq2
      rw [List.drop_left, ← hp, repSym_append_take_drop 0 r1.p.length (b + 1) [1, 0] (by omega)] at hdrop
      exact hdrop.symm
    have hsub_pos : 0 < b + 1 - r1.p.length := by omega
    obtain ⟨q2, hq2⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsub_pos)
    have ht2_zero : t2 = 0 :: (repSym 0 q2 ++ [1, 0]) := by rw [ht2_eq, hq2]; rfl
    have hlo1_pos : 0 < r1.lo := by
      refine Classical.byContradiction fun h0 => ?_
      have hlo0 : r1.lo = 0 := by omega
      have hm1_b : r1.matchesStack d (repSym 0 (b + 1) ++ [1, 0]) :=
        ⟨t2, by rw [hp]; exact heq2, by rw [ht2_zero]; simp; omega, by rw [ht2_zero]; simp⟩
      exact hnot_match_both hr1 ha hb hab ⟨t1, heq1, hlo1, hhi1⟩ hm1_b
    -- If `r1.p.length ≤ a`, then `t1` ALSO starts with `0`, contradicting `0 < r1.lo`!
    have hlen_eq : r1.p.length = a + 1 := by
      refine Classical.byContradiction fun hne => ?_
      have hlt : r1.p.length < a + 1 := by omega
      have ht1_eq : t1 = repSym 0 (a + 1 - r1.p.length) ++ [1, 0] := by
        have hdrop := congrArg (List.drop r1.p.length) heq1
        rw [List.drop_left, repSym_append_take_drop 0 r1.p.length (a + 1) [1, 0] (by omega)] at hdrop
        exact hdrop.symm
      obtain ⟨q1, hq1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a + 1 - r1.p.length ≠ 0)
      have ht1_zero : t1 = 0 :: (repSym 0 q1 ++ [1, 0]) := by rw [ht1_eq, hq1]; rfl
      rw [ht1_zero] at hlo1; simp at hlo1; omega
    exact ⟨hlen_eq, hlo1_pos⟩
  -- Select a covering record `pickR m ∈ T` for each `m ∈ ms`.
  let pickR : Nat → RangeRec := fun m =>
    if h : m ∈ ms then Classical.choose (hcov m h) else ⟨[], 0, 0, []⟩
  have hpickR_spec : ∀ m ∈ ms, pickR m ∈ T ∧ (pickR m).matchesStack d (repSym 0 (m + 1) ++ [1, 0]) := by
    intro m hm; simp only [pickR, hm, ↓reduceDIte]; exact Classical.choose_spec (hcov m hm)
  -- 1. `(pickR m).p, (pickR m).lo` is INJECTIVE on `ms`!
  have hlo_inj : ∀ a ∈ ms, ∀ b ∈ ms,
      ((pickR a).p, (pickR a).lo) = ((pickR b).p, (pickR b).lo) → a = b := by
    intro a ha b hb heq
    have hpeq : (pickR a).p = (pickR b).p := congrArg Prod.fst heq
    have hleq : (pickR a).lo = (pickR b).lo := congrArg Prod.snd heq
    refine Classical.byContradiction fun hne => ?_
    have hcontra : ∀ x y, x ∈ ms → y ∈ ms → x < y →
        (pickR x).p = (pickR y).p → (pickR x).lo = (pickR y).lo → False := by
      intro x y hx hy hxy hpx hlo_xy
      have hspecX := hpickR_spec x hx
      have hspecY := hpickR_spec y hy
      have hc := hsame_p_cases hspecX.1 hspecY.1 hx hy hxy hspecX.2 hspecY.2 hpx
      -- Now `pickR y` matches `s_y` with `(pickR y).p.length = x + 1 < y + 1`, so `s_y` has `nxt = 0`,
      -- forcing `(pickR y).lo = 0`, contradicting `0 < (pickR x).lo = (pickR y).lo`!
      rcases hspecY.2 with ⟨ty, heqy, hloy, _⟩
      have hty : ty = repSym 0 (y + 1 - (pickR y).p.length) ++ [1, 0] := by
        have hdrop := congrArg (List.drop (pickR y).p.length) heqy
        rw [List.drop_left, repSym_append_take_drop 0 (pickR y).p.length (y + 1) [1, 0] (by rw [← hpx]; omega)] at hdrop
        exact hdrop.symm
      obtain ⟨qy, hqy⟩ := Nat.exists_eq_succ_of_ne_zero (by rw [← hpx]; omega : y + 1 - (pickR y).p.length ≠ 0)
      rw [hty, hqy] at hloy; simp [repSym] at hloy; omega
    rcases Nat.lt_trichotomy a b with hlt | heq' | hgt
    · exact hcontra a b ha hb hlt hpeq hleq
    · exact hne heq'
    · exact hcontra b a hb ha hgt hpeq.symm hleq.symm
  have hWrange : ms.length ≤ W_range T := by
    refine nodup_map_le_target pickR hnd ?_ (fun m hm => (hpickR_spec m hm).1)
    intro a ha b hb hr; exact hlo_inj a ha b hb (by rw [hr])
  have hWlo : ms.length ≤ W_ext_lo T := by
    unfold W_ext_lo
    refine nodup_map_le_target (fun m => ((pickR m).p, (pickR m).lo)) hnd hlo_inj ?_
    intro m hm
    exact mem_dedupList.mpr (List.mem_map.mpr ⟨pickR m, (hpickR_spec m hm).1, rfl⟩)
  -- 2. At most `2` elements of `ms` share the same `(pickR m).p`!
  -- Split `ms` into `ms_hit` (those `m` with `(pickR m).p.length = m + 1`) and `ms_other` (`≠ m + 1`)!
  let ms_hit := ms.filter fun m => decide ((pickR m).p.length = m + 1)
  let ms_other := ms.filter fun m => !decide ((pickR m).p.length = m + 1)
  have hsplit_len : ms.length = ms_hit.length + ms_other.length := by
    have hgen : ∀ (l : List Nat) (f : Nat → Bool),
        l.length = (l.filter f).length + (l.filter fun x => !f x).length := by
      intro l f; induction l with
      | nil => rfl
      | cons x xs ih => cases hfx : f x <;> simp [List.filter, hfx, ih] <;> omega
    exact hgen ms _
  have hhit_le : ms_hit.length ≤ W_ext_p T := by
    unfold W_ext_p
    refine nodup_map_le_target (fun m => (pickR m).p) (nodup_filter _ hnd) ?_ ?_
    · intro a ha b hb hp
      have ha' := (List.mem_filter.mp ha).2; simp at ha'
      have hb' := (List.mem_filter.mp hb).2; simp at hb'
      have hlen : (pickR a).p.length = (pickR b).p.length := congrArg List.length hp
      omega
    · intro m hm
      have hm' := (List.mem_filter.mp hm).1
      exact mem_dedupList.mpr (List.mem_map.mpr ⟨pickR m, (hpickR_spec m hm').1, rfl⟩)
  have hother_le : ms_other.length ≤ W_ext_p T := by
    unfold W_ext_p
    refine nodup_map_le_target (fun m => (pickR m).p) (nodup_filter _ hnd) ?_ ?_
    · intro a ha b hb hp
      have ha1 := (List.mem_filter.mp ha).1
      have ha2 := (List.mem_filter.mp ha).2; simp at ha2
      have hb1 := (List.mem_filter.mp hb).1
      have hb2 := (List.mem_filter.mp hb).2; simp at hb2
      rcases Nat.lt_trichotomy a b with hlt | heq' | hgt
      · have hc := hsame_p_cases (hpickR_spec a ha1).1 (hpickR_spec b hb1).1 ha1 hb1 hlt
          (hpickR_spec a ha1).2 (hpickR_spec b hb1).2 hp
        exact False.elim (ha2 hc.1)
      · exact heq'
      · have hc := hsame_p_cases (hpickR_spec b hb1).1 (hpickR_spec a ha1).1 hb1 ha1 hgt
          (hpickR_spec b hb1).2 (hpickR_spec a ha1).2 hp.symm
        exact False.elim (hb2 hc.1)
    · intro m hm
      have hm' := (List.mem_filter.mp hm).1
      exact mem_dedupList.mpr (List.mem_map.mpr ⟨pickR m, (hpickR_spec m hm').1, rfl⟩)
  have h2p : ms.length ≤ 2 * W_ext_p T := by omega
  rw [← theorem_countNovelP_empty T] at h2p
  exact ⟨hWrange, hWlo, by rw [theorem_countNovelP_empty T] at h2p; exact h2p, h2p⟩

/-- Explicit shift-ladder word `commShiftWord k = [+1]^{k+1}` (modeling the `O(k)`-length
    worst DAG node of `CommK_LinearW1(k)`, where a SINGLE query feeds `k` distinct zero-depths
    `repSym 0 (m + 1) ++ [1, 0]` into the SAME shared sub-word!). -/
def commShiftWord (k : Nat) : List Letter := repeatWord (k + 1) [.pos 1]

/-- Exact single-query word `commSingleQueryWord k` that starts at `[0]` and sequentially
    visits ALL `k` distinct zero-depths `repSym 0 (m + 1) ++ [1, 0]` (`0 ≤ m < k`) at the
    shared sub-word `commShiftWord k` during ONE SINGLE query! -/
def visitBlock (k m : Nat) : List Letter :=
  [.pos 1, .neg 2] ++ repeatWord m [.neg 1] ++ commShiftWord k ++
    invWord (commShiftWord k) ++ repeatWord m [.pos 1] ++ [.pos 2, .neg 1]

def commSingleQueryPrefix (k : Nat) : Nat → List Letter
  | 0 => []
  | r + 1 => commSingleQueryPrefix k r ++ visitBlock k r

theorem eval_pos1_eat_zero (m : Nat) :
    evalWord (repeatWord m [.pos 1]) (repSym 0 (m + 1) ++ [1, 0]) = [0, 1, 0] := by
  induction m with
  | zero => rfl
  | succ r ih =>
      have h1 : repeatWord (r + 1) [.pos 1] = [.pos 1] ++ repeatWord r [.pos 1] := rfl
      rw [h1, evalWord_append]
      change evalWord (repeatWord r [.pos 1]) (actPos 1 (0 :: 0 :: (repSym 0 r ++ [1, 0]))) = [0, 1, 0]
      have hact : actPos 1 (0 :: 0 :: (repSym 0 r ++ [1, 0])) = 0 :: (repSym 0 r ++ [1, 0]) := rfl
      rw [hact]; exact ih

theorem eval_pos1_push1 (t : Nat) :
    evalWord (repeatWord t [.pos 1]) [1, 0, 0] = repSym 1 (t + 1) ++ [0, 0] := by
  induction t with
  | zero => rfl
  | succ r ih =>
      rw [show r + 1 = r + 1 by rfl, evalWord_repeat_add, ih]
      have h1 : repeatWord 1 [.pos 1] = [.pos 1] := rfl
      rw [h1]
      change actPos 1 (1 :: (repSym 1 r ++ [0, 0])) = 1 :: 1 :: (repSym 1 r ++ [0, 0])
      rfl

theorem eval_commShiftWord_on_depth {k m : Nat} (hm : m < k) :
    evalWord (commShiftWord k) (repSym 0 (m + 1) ++ [1, 0]) =
      repSym 1 (k - m + 1) ++ [0, 0] := by
  unfold commShiftWord
  have hsplit : k + 1 = m + 1 + (k - m) := by omega
  rw [hsplit, evalWord_repeat_add, evalWord_repeat_add, eval_pos1_eat_zero m]
  have h1 : repeatWord 1 [.pos 1] = [.pos 1] := rfl
  have hmid : evalWord [.pos 1] [0, 1, 0] = [1, 0, 0] := rfl
  rw [h1, hmid, eval_pos1_push1 (k - m)]

theorem eval_neg1_push_zero_from_010 (m : Nat) :
    evalWord (repeatWord m [.neg 1]) [0, 1, 0] = repSym 0 (m + 1) ++ [1, 0] := by
  induction m with
  | zero => rfl
  | succ r ih =>
      rw [evalWord_repeat_add, ih]
      have h1 : repeatWord 1 [.neg 1] = [.neg 1] := rfl
      rw [h1]
      change actNeg 1 (0 :: (repSym 0 r ++ [1, 0])) = 0 :: 0 :: (repSym 0 r ++ [1, 0])
      rfl

private theorem actNeg1_actPos1_valid : ∀ s, ValidStack s → actNeg 1 (actPos 1 s) = s := by
  intro s hv
  cases hv with
  | zero_end => rfl
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => rfl
      | cons_zero _ => rfl
      | @cons_pos_zero c u _ =>
          cases c with
          | zero => simp [actPos, actNeg]
          | succ c' =>
              have h1 : 1 < c' + 1 + 1 := by omega
              have h2 : ¬ (c' + 1 + 1 < 1) := by omega
              simp [actPos, actNeg, h1, h2]
      | @cons_pos_pos c k u hkc _ =>
          cases c with
          | zero =>
              have hk0 : k = 0 := by omega
              subst hk0
              simp [actPos, actNeg]
          | succ c' =>
              have h1 : 1 < c' + 1 + 1 := by omega
              have h2 : ¬ (c' + 1 + 1 < 1) := by omega
              simp [actPos, actNeg, h1, h2]
  | @cons_pos_zero h u _ =>
      cases h with
      | zero => simp [actPos, actNeg]
      | succ h' =>
          have h1 : 1 < h' + 1 + 1 := by omega
          simp [actPos, actNeg, h1]
  | @cons_pos_pos h k u _ _ =>
      cases h with
      | zero => simp [actPos, actNeg]
      | succ h' =>
          have h1 : 1 < h' + 1 + 1 := by omega
          simp [actPos, actNeg, h1]

private theorem actPos1_valid : ∀ s, ValidStack s → ValidStack (actPos 1 s) := by
  intro s hv
  cases hv with
  | zero_end => exact .cons_pos_zero .zero_end
  | @cons_zero t hvt =>
      cases hvt with
      | zero_end => exact .zero_end
      | cons_zero h => exact .cons_zero h
      | @cons_pos_zero c u hvu =>
          cases c with
          | zero => simp [actPos]; exact .cons_pos_zero (.cons_zero hvu)
          | succ c' =>
              have h2 : ¬ (c' + 1 + 1 < 1) := by omega
              simp [actPos, h2]
              exact .cons_pos_zero (.cons_zero (.cons_pos_zero hvu))
      | @cons_pos_pos c k u hkc hvu =>
          cases c with
          | zero => simp [actPos]; exact .cons_pos_zero (.cons_zero hvu)
          | succ c' =>
              have h2 : ¬ (c' + 1 + 1 < 1) := by omega
              simp [actPos, h2]
              exact .cons_pos_zero (.cons_zero (.cons_pos_pos hkc hvu))
  | @cons_pos_zero h u hvu =>
      cases h with
      | zero => simp [actPos]; exact .cons_pos_pos (by omega) (.cons_pos_zero hvu)
      | succ h' =>
          have h1 : 1 < h' + 1 + 1 := by omega
          simp [actPos, h1]
          exact .cons_pos_zero hvu
  | @cons_pos_pos h k u hkh hvu =>
      cases h with
      | zero => simp [actPos]; exact .cons_pos_pos (by omega) (.cons_pos_pos hkh hvu)
      | succ h' =>
          have h1 : 1 < h' + 1 + 1 := by omega
          simp [actPos, h1]
          exact .cons_pos_pos hkh hvu

private theorem eval_inv_repeat_pos1 : ∀ n s, ValidStack s →
    evalWord (invWord (repeatWord n [.pos 1])) (evalWord (repeatWord n [.pos 1]) s) = s
  | 0, _, _ => rfl
  | n + 1, s, hv => by
      have hrep : repeatWord (n + 1) [.pos 1] = [.pos 1] ++ repeatWord n [.pos 1] := rfl
      have hinv : invWord ([.pos 1] ++ repeatWord n [.pos 1]) =
          invWord (repeatWord n [.pos 1]) ++ [.neg 1] := by
        simp [invWord, invLetter]
      rw [hrep, hinv, evalWord_append, evalWord_append]
      change evalWord [.neg 1]
          (evalWord (invWord (repeatWord n [.pos 1])) (evalWord (repeatWord n [.pos 1]) (actPos 1 s))) = s
      rw [eval_inv_repeat_pos1 n (actPos 1 s) (actPos1_valid s hv)]
      exact actNeg1_actPos1_valid s hv

theorem validStack_zero_ladder (m : Nat) : ValidStackIn 2 (repSym 0 (m + 1) ++ [1, 0]) := by
  have hv : ∀ n, ValidStack (repSym 0 n ++ [1, 0]) := by
    intro n; induction n with
    | zero => exact .cons_pos_zero .zero_end
    | succ r ih => exact .cons_zero ih
  refine ⟨hv (m + 1), ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [mem_repSym h1]; omega
  · simp at h2; omega

theorem eval_visitBlock_returns_zero (k m : Nat) :
    evalWord (visitBlock k m) [0] = [0] := by
  unfold visitBlock commShiftWord
  simp only [evalWord_append]
  have h1 : evalWord [.pos 1, .neg 2] [0] = [0, 1, 0] := rfl
  rw [h1, eval_neg1_push_zero_from_010 m]
  rw [eval_inv_repeat_pos1 (k + 1) _ (validStack_zero_ladder m).1]
  rw [eval_pos1_eat_zero m]
  rfl

theorem theorem_single_query_visits_all_k_depths (k : Nat) :
    ∀ m < k,
      evalWord (commSingleQueryPrefix k m ++ [.pos 1, .neg 2] ++ repeatWord m [.neg 1]) [0] =
        repSym 0 (m + 1) ++ [1, 0] := by
  have hpref : ∀ r, evalWord (commSingleQueryPrefix k r) [0] = [0] := by
    intro r; induction r with
    | zero => rfl
    | succ r' ih =>
        simp only [commSingleQueryPrefix, evalWord_append, ih, eval_visitBlock_returns_zero]
  intro m _
  simp only [evalWord_append, hpref m]
  have h1 : evalWord [.pos 1, .neg 2] [0] = [0, 1, 0] := rfl
  rw [h1, eval_neg1_push_zero_from_010 m]

def floorLog2 : Nat → Nat
  | 0 => 0
  | n + 1 =>
      if n + 1 < 2 then 0
      else 1 + floorLog2 ((n + 1) / 2)

theorem floorLog2_le_of_lt_pow2 : ∀ (k n : Nat), n < 2 ^ k → floorLog2 n ≤ k
  | 0, n, h => by
      have hn : n = 0 := by simp at h; omega
      subst hn
      simp [floorLog2]
  | k + 1, 0, _ => by simp [floorLog2]
  | k + 1, n + 1, h => by
      unfold floorLog2; split
      · exact Nat.zero_le _
      · have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
        have ih := floorLog2_le_of_lt_pow2 k ((n + 1) / 2) hdiv; omega

/-- **Pillar 3 Headline 1 (`theorem_single_query_shift_ladder_sq_dWext_lb`)**:
    For EVERY `k ≥ 1`, evaluating `commSingleQueryPrefix k k` on `[0]` in **ONE SINGLE QUERY**
    visits all `k` distinct zero-depths `repSym 0 (m + 1) ++ [1, 0]` (`0 ≤ m < k`) at the
    shared node `commShiftWord k`, forcing EVERY sound `RangeTable` `T` covering those visits to satisfy:
      - `k ≤ W_range T`, `k ≤ W_ext_lo T`,
      - `k ≤ 2 * W_ext_p T`, AND `k ≤ 2 * countNovelP [] T` (`sq_dWext ≥ k / 2`)! -/
theorem theorem_single_query_shift_ladder_sq_dWext_lb (k : Nat) (T : RangeTable)
    (hsound : RangeTableSoundFor 2 (commShiftWord k) T)
    (hcov : ∀ m < k, ∃ r ∈ T, r.matchesStack 2 (repSym 0 (m + 1) ++ [1, 0])) :
    k ≤ W_range T ∧ k ≤ W_ext_lo T ∧ k ≤ 2 * W_ext_p T ∧ k ≤ 2 * countNovelP [] T := by
  have hlb := theorem_zero_ladder_decreasing_sq_dWext_lb (d := 2) (w := commShiftWord k) (T := T)
    hsound (List.range k) List.nodup_range
    (fun m _ => validStack_zero_ladder m)
    (fun m hm => hcov m (List.mem_range.mp hm))
    (fun a ha b hb hab => by
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      rw [eval_commShiftWord_on_depth ha', eval_commShiftWord_on_depth hb']
      simp only [List.length_append, List.length_cons, List.length_nil, repSym_length]
      omega)
  rw [List.length_range] at hlb
  exact hlb

/-- **Pillar 3 Headline 2 (`theorem_refute_const_and_log_sq_dWext`)**:
    Formally refutes BOTH `sq_dWext ≤ 3` (`O(1)`) AND `sq_dWext ≤ C * floorLog2 (16*k^2 + 59*k + 1) + K`
    (`O(log u)` on the exact quadratic step law `u(k) = 16*k^2 + 59*k - 5` of `CommK_LinearW1(k)`!)! -/
theorem theorem_refute_const_and_log_sq_dWext (C K : Nat) :
    (∃ k : Nat, ∀ T, RangeTableSoundFor 2 (commShiftWord k) T →
      (∀ m < k, ∃ r ∈ T, r.matchesStack 2 (repSym 0 (m + 1) ++ [1, 0])) →
      3 < countNovelP [] T) ∧
    (∃ k : Nat, ∀ T, RangeTableSoundFor 2 (commShiftWord k) T →
      (∀ m < k, ∃ r ∈ T, r.matchesStack 2 (repSym 0 (m + 1) ++ [1, 0])) →
      C * floorLog2 (16 * k * k + 59 * k + 1) + K < countNovelP [] T) := by
  constructor
  · refine ⟨8, fun T hs hcov => ?_⟩
    have h := (theorem_single_query_shift_ladder_sq_dWext_lb 8 T hs hcov).2.2.2
    omega
  · have hexp : ∀ s, 10 ≤ s → 6 * s * s < 2 ^ s := by
      intro s hs; induction s with
      | zero => omega
      | succ n ih =>
          by_cases hn : 10 ≤ n
          · have h1 := ih hn
            rw [Nat.pow_succ]
            have h2 : 6 * (n + 1) * (n + 1) = 6 * n * n + 12 * n + 6 := by
              have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
              rw [Nat.mul_assoc, this, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]; omega
            have h3 : 12 * n + 6 ≤ 6 * n * n := by
              have : 10 * n ≤ n * n := Nat.mul_le_mul_right n hn
              have : 6 * n * n = 6 * (n * n) := Nat.mul_assoc 6 n n
              omega
            omega
          · have : n = 9 := by omega
            subst this; decide
    let s := max 10 (C + K + 7)
    let k := 2 ^ s
    have hk1 : 1 ≤ k := Nat.pow_pos (by decide)
    have hquad_lt : 16 * k * k + 59 * k + 1 < 2 ^ (2 * s + 7) := by
      have hk2 : k * k = 2 ^ (2 * s) := by simp only [k, ← Nat.pow_add]; congr 1; omega
      have h1 : 16 * k * k + 59 * k + 1 ≤ 76 * (k * k) := by
        have : k ≤ k * k := Nat.le_mul_self k
        have : 1 ≤ k * k := Nat.mul_le_mul hk1 hk1
        have : 16 * k * k = 16 * (k * k) := Nat.mul_assoc 16 k k
        omega
      have h2 : 76 * 2 ^ (2 * s) < 128 * 2 ^ (2 * s) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      have h3 : 128 * 2 ^ (2 * s) = 2 ^ (2 * s + 7) := by rw [Nat.pow_add, Nat.mul_comm]
      rw [hk2] at h1; omega
    have hlog : floorLog2 (16 * k * k + 59 * k + 1) ≤ 2 * s + 7 :=
      floorLog2_le_of_lt_pow2 (2 * s + 7) _ hquad_lt
    have hCK : 2 * (C * (2 * s + 7) + K) + 2 ≤ 6 * s * s := by
      have hC : C ≤ s := by omega
      have hK : K ≤ s := by omega
      have h1 : C * (2 * s + 7) ≤ s * (2 * s + 7) := Nat.mul_le_mul_right _ hC
      have h2 : s * (2 * s + 7) = 2 * (s * s) + 7 * s := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm s 7]
      have h3 : 17 * s ≤ 2 * (s * s) := by
        have : 10 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
        omega
      have h6s : 6 * s * s = 6 * (s * s) := Nat.mul_assoc 6 s s
      omega
    have hbig := hexp s (by omega)
    have hmul : C * floorLog2 (16 * k * k + 59 * k + 1) ≤ C * (2 * s + 7) :=
      Nat.mul_le_mul_left C hlog
    refine ⟨k, fun T hs hcov => ?_⟩
    have hlb := (theorem_single_query_shift_ladder_sq_dWext_lb k T hs hcov).2.2.2
    omega


/-! ============================================================================
    SECTION 5 (PILLAR 4): Operational High-Ray `sq_dWext` Upper Bounds,
                          `ValidStack` High-Ray Shifts, Single-Query Spill
                          Conservation, & Robust Polynomial `sq_dWext` Boss-1
                          `DetPolyRAM(n0 + u)` Endgame Bridge!
    ============================================================================ -/

/-- Exact `ValidStack` high-ray shift behavior of `actPos` and `actNeg`:
    on ANY stack starting with `0 :: 0 :: rest`, `actPos e` pops one `0` and `actNeg e`
    pushes one `0`, independent of `e ≥ 1`! -/
theorem theorem_validStack_high_ray_shift {e : Nat} (he : 0 < e) (rest : List Nat) :
    actPos e (0 :: 0 :: rest) = 0 :: rest ∧
    actNeg e (0 :: rest) = 0 :: 0 :: rest := by
  refine ⟨?_, rfl⟩
  simp only [actPos, he, ↓reduceIte]

/-- A prefix `p` belongs to the high-ray zero-prefix family bounded by `(c_max, d)`
    iff `p = repSym 0 m` or `p = repSym 0 m ++ [c]` with `m ≤ c_max` and `1 ≤ c ≤ d`
    (the EXACT shape of all `11` prefixes of `CommK_LinearW1(k=6)`!). -/
def IsHighRayPrefix (c_max d : Nat) (p : List Nat) : Prop :=
  ∃ m ≤ c_max, p = repSym 0 m ∨ ∃ c, 1 ≤ c ∧ c ≤ d ∧ p = repSym 0 m ++ [c]

def highRayPrefixCode (d : Nat) (p : List Nat) : List (List Nat) :=
  (List.range (d + 1)).map fun c => if c = 0 then p else p ++ [c]

def allHighRayPrefixes (c_max d : Nat) : List (List Nat) :=
  (List.range (c_max + 1)).flatMap fun m => highRayPrefixCode d (repSym 0 m)

theorem allHighRayPrefixes_length (c_max d : Nat) :
    (allHighRayPrefixes c_max d).length = (c_max + 1) * (d + 1) := by
  have hgen : ∀ n, ((List.range n).flatMap fun m => highRayPrefixCode d (repSym 0 m)).length = n * (d + 1) := by
    intro n; induction n with
    | zero => simp
    | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ih]
        simp only [highRayPrefixCode, List.length_map, List.length_range, Nat.succ_mul]
  exact hgen (c_max + 1)

theorem mem_allHighRayPrefixes {c_max d : Nat} {p : List Nat} (hp : IsHighRayPrefix c_max d p) :
    p ∈ allHighRayPrefixes c_max d := by
  rcases hp with ⟨m, hm, rfl | ⟨c, hc1, hcd, rfl⟩⟩
  · unfold allHighRayPrefixes
    refine List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
  · unfold allHighRayPrefixes
    refine List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
    have hc0 : c ≠ 0 := by omega
    simp [hc0]

/-- **Pillar 4A Headline (`theorem_high_ray_table_wext_and_sq_bound`)**:
    For ANY `RangeTable` `T` whose `p`-prefixes lie in the high-ray family `IsHighRayPrefix c_max d`
    (as in `CommK_LinearW1(k)`, where `c_max ≤ D_init` and `c = 1`!):
      `W_ext_p T ≤ (c_max + 1) * (d + 1)` AND `∀ prevPs, countNovelP prevPs T ≤ (c_max + 1) * (d + 1)`! -/
theorem theorem_high_ray_table_wext_and_sq_bound {c_max d : Nat} (T : RangeTable)
    (hhr : ∀ r ∈ T, IsHighRayPrefix c_max d r.p) :
    W_ext_p T ≤ (c_max + 1) * (d + 1) ∧
    ∀ prevPs, countNovelP prevPs T ≤ (c_max + 1) * (d + 1) := by
  have hsub1 : ∀ p ∈ dedupList (T.map RangeRec.p), p ∈ allHighRayPrefixes c_max d := by
    intro p hp
    rcases List.mem_map.mp (mem_dedupList.mp hp) with ⟨r, hr, rfl⟩
    exact mem_allHighRayPrefixes (hhr r hr)
  have h1 : W_ext_p T ≤ (c_max + 1) * (d + 1) := by
    unfold W_ext_p
    rw [← allHighRayPrefixes_length c_max d]
    exact nodup_length_le_of_subset (nodup_dedupList _) hsub1
  refine ⟨h1, fun prevPs => ?_⟩
  unfold countNovelP
  rw [← allHighRayPrefixes_length c_max d]
  refine nodup_length_le_of_subset (nodup_dedupList _) ?_
  intro p hp
  have hp' := (List.mem_filter.mp (mem_dedupList.mp hp)).1
  rcases List.mem_map.mp hp' with ⟨r, hr, rfl⟩
  exact mem_allHighRayPrefixes (hhr r hr)

/-- **Pillar 4B (`theorem_single_query_cat_novel_bound`)**:
    Single-query `Cat` novel-prefix subadditivity:
    if every novel prefix added to `w = Cat(u, v)` during a single query comes either from
    a novel prefix on `u` or from `spills`, then
      `countNovelP prev_w b_w ≤ countNovelP prev_u b_u + (dedupList spills).length`! -/
theorem theorem_single_query_cat_novel_bound
    (prev_w prev_u : List (List Nat)) (b_w b_u : RangeTable) (spills : List (List Nat))
    (hsrc : ∀ p ∈ b_w.map RangeRec.p, p ∉ prev_w →
      (p ∈ b_u.map RangeRec.p ∧ p ∉ prev_u) ∨ p ∈ spills) :
    countNovelP prev_w b_w ≤ countNovelP prev_u b_u + (dedupList spills).length := by
  unfold countNovelP
  let L := dedupList ((b_w.map RangeRec.p).filter fun p => !(p ∈ prev_w))
  let R1 := dedupList ((b_u.map RangeRec.p).filter fun p => !(p ∈ prev_u))
  let R2 := dedupList spills
  have hsub : ∀ p ∈ L, p ∈ R1 ++ R2 := by
    intro p hp
    have hf := List.mem_filter.mp (mem_dedupList.mp hp)
    have hnot : p ∉ prev_w := by simpa using hf.2
    rcases hsrc p hf.1 hnot with ⟨hbu, hnu⟩ | hsp
    · refine List.mem_append_left _ (mem_dedupList.mpr (List.mem_filter.mpr ⟨hbu, ?_⟩))
      simp [hnu]
    · exact List.mem_append_right _ (mem_dedupList.mpr hsp)
  have hle := nodup_length_le_of_subset (nodup_dedupList _) hsub
  rw [List.length_append] at hle; exact hle

/-- Canonical `RangeTable` well-formedness & fiber-pigeonhole bound `W_range ≤ (d + 2)^2 * W_ext_p`. -/
def WFRangeTable (d : Nat) (T : RangeTable) : Prop :=
  (T.map fun r => (r.p, r.lo, r.hi)).Nodup ∧
  ∀ r ∈ T, r.lo ≤ d + 1 ∧ r.hi ≤ d + 1

theorem theorem_wfRangeTable_wrange_le (d : Nat) (T : RangeTable) (hwf : WFRangeTable d T) :
    W_range T ≤ (d + 2) * (d + 2) * W_ext_p T := by
  let ps := dedupList (T.map RangeRec.p)
  let grid : List (List Nat × Nat × Nat) :=
    ps.flatMap fun p =>
      (List.range (d + 2)).flatMap fun lo =>
        (List.range (d + 2)).map fun hi => (p, lo, hi)
  have hlen_grid : grid.length = (d + 2) * (d + 2) * ps.length := by
    have h1 : ∀ (l : List (List Nat)),
        (l.flatMap fun p => (List.range (d + 2)).flatMap fun lo =>
          (List.range (d + 2)).map fun hi => (p, lo, hi)).length = l.length * ((d + 2) * (d + 2)) := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
              Nat.succ_mul xs.length ((d + 2) * (d + 2))]
          have hinner : ∀ n, ((List.range n).flatMap fun lo =>
              (List.range (d + 2)).map fun hi => (x, lo, hi)).length = n * (d + 2) := by
            intro n; induction n with
            | zero => simp
            | succ m ihm =>
                rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.length_append, ihm, List.length_map, List.length_range,
                    Nat.succ_mul]
          rw [hinner (d + 2), Nat.add_comm]
    rw [h1 ps, Nat.mul_comm]
  have hsub : ∀ z ∈ T.map (fun r => (r.p, r.lo, r.hi)), z ∈ grid := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hbd := hwf.2 r hr
    refine List.mem_flatMap.mpr ⟨r.p, mem_dedupList.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩
    refine List.mem_flatMap.mpr ⟨r.lo, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨r.hi, List.mem_range.mpr (by omega), rfl⟩
  have hle := nodup_length_le_of_subset hwf.1 hsub
  rw [List.length_map, hlen_grid] at hle
  exact hle

/-- Per-query batch evolution across `Q` queries (`applyQueryBatches`). -/
def applyQueryBatches : RangeTable → List RangeTable → RangeTable
  | T, [] => T
  | T, b :: bs => applyQueryBatches (T ++ b) bs

theorem theorem_per_query_novel_telescoping (B_q : Nat) :
    ∀ (batches : List RangeTable) (T0 : RangeTable),
      (∀ (T_cur b : RangeTable), b ∈ batches →
        countNovelP (T_cur.map RangeRec.p) b ≤ B_q) →
      W_ext_p (applyQueryBatches T0 batches) ≤ W_ext_p T0 + batches.length * B_q
  | [], T0, _ => by simp [applyQueryBatches]
  | b :: bs, T0, hbd => by
      simp only [applyQueryBatches, List.length_cons, Nat.succ_mul]
      have h1 := theorem_wext_total_le_base_plus_novel T0 b
      have h2 := hbd T0 b (by simp)
      have ih := theorem_per_query_novel_telescoping B_q bs (T0 ++ b)
        (fun T_cur b' hb' => hbd T_cur b' (by simp [hb']))
      omega

def gate1RangeTableRAMCost (n0 u d W_max : Nat) : Nat :=
  n0 + 8 * u * ((W_max + 1) * (W_max + 1)) * (d + 2)

/-- **Pillar 4C Headline (`theorem_poly_sq_dWext_implies_detPolyRAM`)**:
    **Robust Polynomial `sq_dWext` Boss-1 Endgame Bridge**:
    Even though `sq_dWext ≤ 3` and `sq_dWext = O(log u)` are **REFUTED** by `CommK_LinearW1(k)`
    (`sq_dWext = 2k - 1 = Θ(√u)`), ANY polynomial single-query bound `sq_dWext ≤ C_q * (u + 1)^r`
    STILL implies polynomial `W_ext_p`, polynomial `W_range`, and explicit `DetPolyRAM(n0 + u)`! -/
theorem theorem_poly_sq_dWext_implies_detPolyRAM
    {n0 u d r W0 C_q : Nat}
    (hd : d ≤ 1 + u)
    (nodeLogs : List (RangeTable × List RangeTable))
    (hLenQ : ∀ e ∈ nodeLogs, e.2.length ≤ u)
    (hBase : ∀ e ∈ nodeLogs, W_ext_p e.1 ≤ W0)
    (hPerQ : ∀ e ∈ nodeLogs, ∀ (T_cur b : RangeTable), b ∈ e.2 →
      countNovelP (T_cur.map RangeRec.p) b ≤ C_q * (u + 1) ^ r)
    (hwf : ∀ e ∈ nodeLogs, WFRangeTable d (applyQueryBatches e.1 e.2)) :
    let M := n0 + u + 1
    (∀ e ∈ nodeLogs, W_ext_p (applyQueryBatches e.1 e.2) ≤ (W0 + C_q) * (u + 1) ^ (r + 1)) ∧
    (∃ W_max,
      (∀ e ∈ nodeLogs, W_range (applyQueryBatches e.1 e.2) ≤ W_max) ∧
      gate1RangeTableRAMCost n0 u d W_max ≤
        (1 + 216 * (9 * ((W0 + C_q + 2) * (W0 + C_q + 2)))) * M ^ (2 * r + 10)) := by
  intro M
  have hwext : ∀ e ∈ nodeLogs, W_ext_p (applyQueryBatches e.1 e.2) ≤ (W0 + C_q) * (u + 1) ^ (r + 1) := by
    intro e he
    have htel := theorem_per_query_novel_telescoping (C_q * (u + 1) ^ r) e.2 e.1 (hPerQ e he)
    have hb := hBase e he
    have hlq := hLenQ e he
    have h1 : e.2.length * (C_q * (u + 1) ^ r) ≤ (u + 1) * (C_q * (u + 1) ^ r) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (u + 1) * (C_q * (u + 1) ^ r) = C_q * (u + 1) ^ (r + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (u + 1) ((u + 1) ^ r)]
    have hpow : 1 ≤ (u + 1) ^ (r + 1) := Nat.pow_pos (Nat.succ_pos u)
    have hW0 : W0 ≤ W0 * (u + 1) ^ (r + 1) := Nat.le_mul_of_pos_right W0 hpow
    rw [Nat.add_mul]; omega
  refine ⟨hwext, ?_⟩
  have hd_le : d + 2 ≤ 3 * M := by omega
  have hM1 : 1 ≤ M := by omega
  have huM : u + 1 ≤ M := by omega
  let W_max := (d + 2) * (d + 2) * ((W0 + C_q) * (u + 1) ^ (r + 1))
  refine ⟨W_max, ?_, ?_⟩
  · intro e he
    exact Nat.le_trans (theorem_wfRangeTable_wrange_le d _ (hwf e he))
      (Nat.mul_le_mul_left _ (hwext e he))
  · have hW1 : W_max + 1 ≤ 9 * (W0 + C_q + 2) * M ^ (r + 3) := by
      have hup : (u + 1) ^ (r + 1) ≤ M ^ (r + 1) := Nat.pow_le_pow_left huM (r + 1)
      have hd2 : (d + 2) * (d + 2) ≤ 9 * (M * M) := by
        have hm := Nat.mul_le_mul hd_le hd_le
        have heq : (3 * M) * (3 * M) = 9 * (M * M) := by
          calc (3 * M) * (3 * M) = 3 * (M * (3 * M)) := by rw [Nat.mul_assoc]
            _ = 3 * (3 * (M * M)) := by rw [Nat.mul_left_comm M 3 M]
            _ = 9 * (M * M) := by rw [← Nat.mul_assoc]
        omega
      have h1 : W_max ≤ (9 * (M * M)) * ((W0 + C_q) * M ^ (r + 1)) :=
        Nat.mul_le_mul hd2 (Nat.mul_le_mul_left (W0 + C_q) hup)
      have h2 : (9 * (M * M)) * ((W0 + C_q) * M ^ (r + 1)) = 9 * (W0 + C_q) * M ^ (r + 3) := by
        have hMp : M * M * M ^ (r + 1) = M ^ (r + 3) := by
          calc M * M * M ^ (r + 1) = M ^ (r + 1) * M * M := by rw [Nat.mul_comm (M * M), Nat.mul_assoc]
            _ = M ^ (r + 2) * M := by rw [← Nat.pow_succ]
            _ = M ^ (r + 3) := by rw [← Nat.pow_succ]
        rw [← hMp]; generalize (W0 + C_q) = A; generalize M ^ (r + 1) = P
        calc (9 * (M * M)) * (A * P)
            = 9 * ((M * M) * (A * P)) := by rw [Nat.mul_assoc]
          _ = 9 * (A * ((M * M) * P)) := by rw [Nat.mul_left_comm (M * M) A P]
          _ = 9 * A * (M * M * P) := by rw [← Nat.mul_assoc]
      have hMp1 : 1 ≤ M ^ (r + 3) := Nat.pow_pos hM1
      have h3 : 9 * (W0 + C_q) * M ^ (r + 3) + 1 ≤ 9 * (W0 + C_q + 2) * M ^ (r + 3) := by
        have : 9 * (W0 + C_q) + 1 ≤ 9 * (W0 + C_q + 2) := by omega
        calc 9 * (W0 + C_q) * M ^ (r + 3) + 1
            ≤ 9 * (W0 + C_q) * M ^ (r + 3) + 1 * M ^ (r + 3) := by omega
          _ = (9 * (W0 + C_q) + 1) * M ^ (r + 3) := by rw [Nat.add_mul]
          _ ≤ 9 * (W0 + C_q + 2) * M ^ (r + 3) := Nat.mul_le_mul_right _ this
      omega
    have hsq : (W_max + 1) * (W_max + 1) ≤
        81 * ((W0 + C_q + 2) * (W0 + C_q + 2)) * M ^ (2 * r + 6) := by
      have hm := Nat.mul_le_mul hW1 hW1
      have hpow : M ^ (r + 3) * M ^ (r + 3) = M ^ (2 * r + 6) := by rw [← Nat.pow_add]; congr 1; omega
      have heq : (9 * (W0 + C_q + 2) * M ^ (r + 3)) * (9 * (W0 + C_q + 2) * M ^ (r + 3)) =
          81 * ((W0 + C_q + 2) * (W0 + C_q + 2)) * M ^ (2 * r + 6) := by
        rw [← hpow]; generalize (W0 + C_q + 2) = A; generalize M ^ (r + 3) = P
        calc (9 * A * P) * (9 * A * P)
            = 9 * (A * (P * (9 * (A * P)))) := by simp [Nat.mul_assoc]
          _ = 9 * (A * (9 * (P * (A * P)))) := by rw [Nat.mul_left_comm P 9]
          _ = 9 * (9 * (A * (P * (A * P)))) := by rw [Nat.mul_left_comm A 9]
          _ = (9 * 9) * (A * (A * (P * P))) := by rw [← Nat.mul_assoc 9 9, Nat.mul_left_comm P A P, Nat.mul_assoc]
          _ = 81 * (A * A) * (P * P) := by simp [Nat.mul_assoc]
      omega
    have hu_le : u ≤ M := by omega
    have hM_pow : M * M ^ (2 * r + 6) * M ≤ M ^ (2 * r + 10) := by
      have h1 : M * M ^ (2 * r + 6) * M = M ^ (2 * r + 8) := by
        calc M * M ^ (2 * r + 6) * M = M ^ (2 * r + 6) * M * M := by rw [Nat.mul_comm M]
          _ = M ^ (2 * r + 7) * M := by rw [← Nat.pow_succ]
          _ = M ^ (2 * r + 8) := by rw [← Nat.pow_succ]
      rw [h1]; exact Nat.pow_le_pow_right hM1 (by omega)
    have hn_le : n0 ≤ M ^ (2 * r + 10) :=
      Nat.le_trans (by omega : n0 ≤ M) (by
        calc M = M ^ 1 := (Nat.pow_one M).symm
          _ ≤ M ^ (2 * r + 10) := Nat.pow_le_pow_right hM1 (by omega))
    unfold gate1RangeTableRAMCost
    have hterm2 : 8 * u * ((W_max + 1) * (W_max + 1)) * (d + 2) ≤
        216 * (9 * ((W0 + C_q + 2) * (W0 + C_q + 2))) * M ^ (2 * r + 10) := by
      have hstep1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hu_le) hsq
      have hstep2 := Nat.mul_le_mul hstep1 hd_le
      have hre : 8 * M * (81 * ((W0 + C_q + 2) * (W0 + C_q + 2)) * M ^ (2 * r + 6)) * (3 * M) =
          216 * (9 * ((W0 + C_q + 2) * (W0 + C_q + 2))) * (M * M ^ (2 * r + 6) * M) := by
        generalize ((W0 + C_q + 2) * (W0 + C_q + 2)) = Q
        generalize M ^ (2 * r + 6) = P
        have hc : 8 * 81 * 3 = 216 * 9 := by decide
        calc 8 * M * (81 * Q * P) * (3 * M)
            = 8 * (M * (81 * (Q * P))) * (3 * M) := by rw [Nat.mul_assoc 8 M, Nat.mul_assoc 81 Q P]
          _ = 8 * (81 * (M * (Q * P))) * (3 * M) := by rw [Nat.mul_left_comm M 81]
          _ = 8 * (81 * (Q * (M * P))) * (3 * M) := by rw [Nat.mul_left_comm M Q]
          _ = (8 * 81) * (Q * (M * P)) * (3 * M) := by rw [← Nat.mul_assoc 8 81]
          _ = (8 * 81) * (Q * ((M * P) * (3 * M))) := by rw [Nat.mul_assoc (8 * 81), Nat.mul_assoc Q]
          _ = (8 * 81) * (Q * (3 * (M * P * M))) := by rw [Nat.mul_left_comm (M * P) 3 M]
          _ = (8 * 81) * (3 * (Q * (M * P * M))) := by rw [Nat.mul_left_comm Q 3]
          _ = (8 * 81 * 3) * (Q * (M * P * M)) := by rw [← Nat.mul_assoc (8 * 81) 3]
          _ = 216 * (9 * Q) * (M * P * M) := by
                rw [hc, Nat.mul_assoc 216 9, ← Nat.mul_assoc 9 Q, ← Nat.mul_assoc 216 (9 * Q)]
      rw [hre] at hstep2
      exact Nat.le_trans hstep2 (Nat.mul_le_mul_left _ hM_pow)
    calc n0 + 8 * u * ((W_max + 1) * (W_max + 1)) * (d + 2)
        ≤ M ^ (2 * r + 10) + 216 * (9 * ((W0 + C_q + 2) * (W0 + C_q + 2))) * M ^ (2 * r + 10) :=
          Nat.add_le_add hn_le hterm2
      _ = (1 + 216 * (9 * ((W0 + C_q + 2) * (W0 + C_q + 2)))) * M ^ (2 * r + 10) := by
          rw [Nat.add_mul 1, Nat.one_mul]


/-! ============================================================================
    SECTION 6: Track 51A Master Capstone Theorem
    ============================================================================ -/

/-- **Track 51A Master Capstone (`track51a_slpz0_crucible_and_sq_dwext_master`)**:
    Unifies all four machine-checked Sprint 51A pillars unconditionally:
    1. **Operational `OpNet` Depth-Support Law** across `compile`, `splice`, `inv`, `LA`, `LN`, `PA`, `PN`;
    2. **Beta-Free `slpZ0` Obstruction Dichotomy**:
       - `pspace_beta` local inverse `U(F)` inverts `dV` under Native Beta (`q ≤ 1/4`),
         yet collapses identically to constant `localInverseWire genX` (pure contraction `≤ t`)
         under Beta-Free `OpNet` for EVERY `w : PosHomeo`;
       - Higher-order conjugation `λy. (H C) y` erases `H` identically (`= d(V_C)`) for all depth-0
         1-wire combinators;
       - Depth-0 contractions form a closed submonoid forbidding upward counter increments;
    3. **Formal Refutation of `sq_dWext ≤ 3` and `sq_dWext = O(log u)`** (`commShiftWord k`
       single-query ladder forces `k ≤ 2 * countNovelP [] T`, matching `CommK_LinearW1(k)`);
    4. **High-Ray `c_max`-Ceiling (`W_ext_p ≤ (c_max + 1) * (d + 1)`)** + Robust Polynomial
       `sq_dWext` Boss-1 `DetPolyRAM(n0 + u)` Endgame! -/
theorem track51a_slpz0_crucible_and_sq_dwext_master :
    (∀ {pL pA : Nat} {w : PosHomeo}, HasDepthSupport pL pA w →
      HasDepthSupport (pL + 1) pA (betaFreeBridge w)) ∧
    (∀ {bN pL pN : Nat} {wb w : PosHomeo}, HasDepthSupport bN pN wb → HasDepthSupport pL pN w →
      HasDepthSupport bN (pL + 1) (dupLamFan wb w)) ∧
    (∀ (dV : PosHomeo) {q : PosRat}, q ≤ PosRat.quarter →
      (localInverseWire (nativeBetaTrueBridge dV)).fwd (dV.fwd q) = PosRat.half q) ∧
    (∀ (w : PosHomeo) (t : PosRat),
      (localInverseWire (betaFreeBridge w)).fwd t = (localInverseWire genX).fwd t ∧
      (localInverseWire (betaFreeBridge w)).fwd t ≤ t) ∧
    (∀ {V_H V_C : PosHomeo}, FixesGeOne V_H → FixesGeOne V_C → ∀ t : PosRat,
      (betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t) ∧
    (∀ C K : Nat, ∃ k : Nat, ∀ T, RangeTableSoundFor 2 (commShiftWord k) T →
      (∀ m < k, ∃ r ∈ T, r.matchesStack 2 (repSym 0 (m + 1) ++ [1, 0])) →
      3 < countNovelP [] T ∧ C * floorLog2 (16 * k * k + 59 * k + 1) + K < countNovelP [] T) ∧
    (∀ (c_max d : Nat) (T : RangeTable), (∀ r ∈ T, IsHighRayPrefix c_max d r.p) →
      W_ext_p T ≤ (c_max + 1) * (d + 1)) := by
  refine ⟨@hasDepthSupport_betaFreeBridge, @hasDepthSupport_dupLamFan,
    @theorem_nativeBeta_localInverseWire_inverts,
    fun w t => ⟨theorem_betaFree_localInverseWire_universal_collapse w t,
      by rw [theorem_betaFree_localInverseWire_universal_collapse]; exact theorem_localInverseWire_genX_contraction t⟩,
    @theorem_betaFree_depth0_conjugation_erasure,
    ?_, fun c_max d T h => (theorem_high_ray_table_wext_and_sq_bound T h).1⟩
  intro C K
  obtain ⟨k, hk⟩ := (theorem_refute_const_and_log_sq_dWext C (K + 3)).2
  refine ⟨k, fun T hs hcov => ?_⟩
  have hlt := hk T hs hcov
  exact ⟨by omega, by omega⟩

end S8S10.SlpZ0Crucible

