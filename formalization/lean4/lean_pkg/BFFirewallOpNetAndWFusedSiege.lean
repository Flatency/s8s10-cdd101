/-!
# Sprint 62 — Track 62B (`s8s10-cdd101`):
# Operational `BF` Firewall Preservation Theorem on Concrete S8S10 `OpNet`,
# Exact Post-`COMM` `X_0`-Unwrapping Characterization, `ExpRocket` `BF`-Shielding (`≥ 2^k → 1`),
# & Distinct-Slope `W_fused(BF)` Breach Analysis (`(x_0 ; X_1)^M`)

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide` witnesses depend on zero foundational postulates).
-/

namespace S8S10.BFFirewallOpNetAndWFusedSiege

-- =============================================================================
-- SECTION 0: Constructive `PosRat`, `PosHomeo`, Power-of-2 Scaling, & `WireSem`
-- =============================================================================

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
  have hm : (a.num * b.den) * c.den = (b.num * a.den) * c.den := congrArg (· * c.den) h1
  have h1' : (a.num * c.den) * b.den = (b.num * c.den) * a.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := hm
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  rw [h2] at h1'
  have h2' : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (c.num * b.den) * a.den := h1'
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_right b.hden h2'

instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨QPos.equiv_refl, QPos.equiv_symm, QPos.equiv_trans⟩

def PosRat : Type := Quotient QPos.setoid

def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat :=
  Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩

def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mkQ 3 2 (by decide) (by decide)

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
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := by rw [Nat.mul_left_comm]
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = b.num * (2 * a.den) := by rw [Nat.mul_left_comm]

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
  if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩ else a

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hge))

private theorem QPos.subOne_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h
  unfold QPos.subOne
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
    rw [dif_pos ha, dif_pos hb]
    unfold QPos.equiv
    have hmul1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    have hmul2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
    have hcomm : a.den * b.den = b.den * a.den := Nat.mul_comm _ _
    have hsum : (a.num - a.den) * b.den + a.den * b.den = (b.num - b.den) * a.den + a.den * b.den := by
      rw [hmul1, h, ← hmul2, hcomm]
    exact Nat.add_right_cancel hsum
  · have hb : ¬ b.den < b.num := fun h' => ha (hiff.mpr h')
    rw [dif_neg ha, dif_neg hb]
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
  have heq1 : (a.num * b.den) * c.den = (a.num * c.den) * b.den := Nat.mul_right_comm _ _ _
  have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  rw [heq1, heq2] at hm1; rw [heq3] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * b.den ≤ b.num * a.den) = true ∨ decide (b.num * a.den ≤ a.num * b.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]
  by_cases h : a.num * b.den ≤ b.num * a.den
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  rw [PosRat.lt_iff_not_le]; intro hyx; exact hne (PosRat.le_antisymm hle hyx)

theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)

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

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; exact Nat.add_le_add_iff_left

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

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

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]
  constructor
  · exact fun h => Nat.le_of_mul_le_mul_left h (by decide)
  · exact Nat.mul_le_mul_left 2

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]

theorem PosRat.le_double (x : PosRat) : x ≤ PosRat.double x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ 2 * a.num * a.den) = true
  rw [decide_eq_true_iff]; rw [Nat.mul_assoc]; omega

theorem PosRat.half_le_self (x : PosRat) : PosRat.half x ≤ x := by
  rw [← PosRat.double_le_double, PosRat.double_half]; exact PosRat.le_double x

theorem PosRat.le_addNat (k : Nat) (x : PosRat) : x ≤ PosRat.addNat k x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ (k * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff, Nat.add_mul]; omega

theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by
  change decide (2 * 1 ≤ 1 * 1) = false; decide

theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by
  change decide (1 * 2 ≤ 1 * 1) = false; decide

theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by
  apply Quotient.sound; change _ = _; decide

theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by
  apply Quotient.sound; change _ = _; decide

theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by
  rw [← PosRat.half_one, PosRat.double_half]

theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by
  apply Quotient.sound; change _ = _; decide

theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]

theorem PosRat.double_le_one_iff {x : PosRat} : PosRat.double x ≤ PosRat.one ↔ x ≤ PosRat.halfOne := by
  rw [← PosRat.double_halfOne, PosRat.double_le_double]

theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
  exact PosRat.lt_iff_not_le.mp h

/-- Iterated doubling and halving on `PosRat` (constructive `2^z * x` and `2^{-r}`). -/
def PosRat.dblPow : Nat → PosRat → PosRat
  | 0, x => x
  | k + 1, x => PosRat.double (PosRat.dblPow k x)

def PosRat.halfPow : Nat → PosRat → PosRat
  | 0, x => x
  | k + 1, x => PosRat.half (PosRat.halfPow k x)

def PosRat.invPow2 (r : Nat) : PosRat := PosRat.halfPow r PosRat.one

def PosRat.pow2Scale (z : Int) (x : PosRat) : PosRat :=
  if 0 ≤ z then PosRat.dblPow z.toNat x else PosRat.halfPow (-z).toNat x

def PosRat.ofNatPos (n : Nat) : PosRat := PosRat.addNat n PosRat.one

theorem PosRat.dblPow_add (a b : Nat) (x : PosRat) :
    PosRat.dblPow (a + b) x = PosRat.dblPow a (PosRat.dblPow b x) := by
  induction a with
  | zero => simp [PosRat.dblPow]
  | succ m ih => rw [Nat.succ_add]; simp only [PosRat.dblPow, ih]

theorem PosRat.halfPow_add (a b : Nat) (x : PosRat) :
    PosRat.halfPow (a + b) x = PosRat.halfPow a (PosRat.halfPow b x) := by
  induction a with
  | zero => simp [PosRat.halfPow]
  | succ m ih => rw [Nat.succ_add]; simp only [PosRat.halfPow, ih]

theorem PosRat.dblPow_comm_half (k : Nat) (x : PosRat) :
    PosRat.half (PosRat.dblPow (k + 1) x) = PosRat.dblPow k x := by
  simp only [PosRat.dblPow, PosRat.half_double]

theorem PosRat.halfPow_comm_double (k : Nat) (x : PosRat) :
    PosRat.double (PosRat.halfPow (k + 1) x) = PosRat.halfPow k x := by
  simp only [PosRat.halfPow, PosRat.double_half]

theorem PosRat.halfPow_dblPow_cancel (k : Nat) (x : PosRat) :
    PosRat.halfPow k (PosRat.dblPow k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    change PosRat.half (PosRat.halfPow m (PosRat.double (PosRat.dblPow m x))) = x
    have hcomm : ∀ n y, PosRat.halfPow n (PosRat.double y) = PosRat.double (PosRat.halfPow n y) := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ j ihj =>
        intro y
        change PosRat.half (PosRat.halfPow j (PosRat.double y)) = PosRat.double (PosRat.half (PosRat.halfPow j y))
        rw [ihj y, PosRat.half_double, PosRat.double_half]
    rw [hcomm m (PosRat.dblPow m x), PosRat.half_double, ih x]

theorem PosRat.dblPow_halfPow_cancel (k : Nat) (x : PosRat) :
    PosRat.dblPow k (PosRat.halfPow k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    change PosRat.double (PosRat.dblPow m (PosRat.half (PosRat.halfPow m x))) = x
    have hcomm : ∀ n y, PosRat.dblPow n (PosRat.half y) = PosRat.half (PosRat.dblPow n y) := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ j ihj =>
        intro y
        change PosRat.double (PosRat.dblPow j (PosRat.half y)) = PosRat.half (PosRat.double (PosRat.dblPow j y))
        rw [ihj y, PosRat.double_half, PosRat.half_double]
    rw [hcomm m (PosRat.halfPow m x), PosRat.double_half, ih x]

theorem PosRat.dblPow_le_dblPow (k : Nat) {x y : PosRat} :
    PosRat.dblPow k x ≤ PosRat.dblPow k y ↔ x ≤ y := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [PosRat.dblPow, PosRat.double_le_double, ih]

theorem PosRat.halfPow_le_halfPow (k : Nat) {x y : PosRat} :
    PosRat.halfPow k x ≤ PosRat.halfPow k y ↔ x ≤ y := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [PosRat.halfPow, PosRat.half_le_half, ih]

theorem PosRat.halfPow_le_of_ge {a b : Nat} (h : a ≤ b) (x : PosRat) :
    PosRat.halfPow b x ≤ PosRat.halfPow a x := by
  have heq : b = (b - a) + a := by omega
  rw [heq, PosRat.halfPow_add]
  induction (b - a) with
  | zero => exact PosRat.le_refl _
  | succ m ih => exact PosRat.le_trans (PosRat.half_le_self _) ih

theorem PosRat.invPow2_anti {a b : Nat} (h : a ≤ b) :
    PosRat.invPow2 b ≤ PosRat.invPow2 a :=
  PosRat.halfPow_le_of_ge h PosRat.one

theorem PosRat.invPow2_le_one (r : Nat) : PosRat.invPow2 r ≤ PosRat.one :=
  PosRat.invPow2_anti (Nat.zero_le r)

theorem PosRat.pow2Scale_zero (x : PosRat) : PosRat.pow2Scale 0 x = x := rfl

theorem PosRat.pow2Scale_one (x : PosRat) : PosRat.pow2Scale 1 x = PosRat.double x := rfl

theorem PosRat.pow2Scale_neg_one (x : PosRat) : PosRat.pow2Scale (-1) x = PosRat.half x := rfl

theorem PosRat.pow2Scale_ofNat (n : Nat) (x : PosRat) :
    PosRat.pow2Scale (n : Int) x = PosRat.dblPow n x := by
  unfold PosRat.pow2Scale
  rw [if_pos (Int.natCast_nonneg n)]
  rfl

theorem PosRat.pow2Scale_neg_ofNat (n : Nat) (x : PosRat) :
    PosRat.pow2Scale (-(n : Int)) x = PosRat.halfPow n x := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold PosRat.pow2Scale
    have hlt : ¬ (0 : Int) ≤ -((m + 1 : Nat) : Int) := by omega
    rw [if_neg hlt]
    have heq : (-(-((m + 1 : Nat) : Int))).toNat = m + 1 := by omega
    rw [heq]

theorem PosRat.pow2Scale_le_pow2Scale (z : Int) {x y : PosRat} :
    PosRat.pow2Scale z x ≤ PosRat.pow2Scale z y ↔ x ≤ y := by
  unfold PosRat.pow2Scale
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, if_pos hz, PosRat.dblPow_le_dblPow]
  · rw [if_neg hz, if_neg hz, PosRat.halfPow_le_halfPow]

theorem PosRat.pow2Scale_add (a b : Int) (x : PosRat) :
    PosRat.pow2Scale b (PosRat.pow2Scale a x) = PosRat.pow2Scale (a + b) x := by
  have aux_dbl_half : ∀ (m n : Nat) (y : PosRat),
      PosRat.dblPow m (PosRat.halfPow n y) = PosRat.pow2Scale ((m : Int) - (n : Int)) y := by
    intro m n y
    by_cases h : n ≤ m
    · have h1 : m = (m - n) + n := by omega
      have h2 : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [h2, PosRat.pow2Scale_ofNat]
      conv => lhs; rw [h1]
      rw [PosRat.dblPow_add, PosRat.dblPow_halfPow_cancel]
    · have h1 : n = (n - m) + m := by omega
      have h2 : (m : Int) - (n : Int) = -((n - m : Nat) : Int) := by omega
      rw [h2, PosRat.pow2Scale_neg_ofNat]
      conv => lhs; rw [h1, Nat.add_comm (n - m) m]
      rw [PosRat.halfPow_add, PosRat.dblPow_halfPow_cancel]
  have aux_half_dbl : ∀ (m n : Nat) (y : PosRat),
      PosRat.halfPow m (PosRat.dblPow n y) = PosRat.pow2Scale ((n : Int) - (m : Int)) y := by
    intro m n y
    by_cases h : m ≤ n
    · have h1 : n = (n - m) + m := by omega
      have h2 : (n : Int) - (m : Int) = ((n - m : Nat) : Int) := by omega
      rw [h2, PosRat.pow2Scale_ofNat]
      conv => lhs; rw [h1, Nat.add_comm (n - m) m]
      rw [PosRat.dblPow_add, PosRat.halfPow_dblPow_cancel]
    · have h1 : m = (m - n) + n := by omega
      have h2 : (n : Int) - (m : Int) = -((m - n : Nat) : Int) := by omega
      rw [h2, PosRat.pow2Scale_neg_ofNat]
      conv => lhs; rw [h1]
      rw [PosRat.halfPow_add, PosRat.halfPow_dblPow_cancel]
  by_cases ha : 0 ≤ a
  · have ha' : a = (a.toNat : Int) := by omega
    rw [ha', PosRat.pow2Scale_ofNat]
    by_cases hb : 0 ≤ b
    · have hb' : b = (b.toNat : Int) := by omega
      rw [hb', PosRat.pow2Scale_ofNat]
      have hsum : ((a.toNat : Int) + (b.toNat : Int)) = ((b.toNat + a.toNat : Nat) : Int) := by omega
      rw [hsum, PosRat.pow2Scale_ofNat, PosRat.dblPow_add]
    · have hb' : b = -((-b).toNat : Int) := by omega
      rw [hb', PosRat.pow2Scale_neg_ofNat, aux_half_dbl]
      have hsum : (a.toNat : Int) + -((-b).toNat : Int) = (a.toNat : Int) - ((-b).toNat : Int) := by omega
      rw [hsum]
  · have ha' : a = -((-a).toNat : Int) := by omega
    rw [ha', PosRat.pow2Scale_neg_ofNat]
    by_cases hb : 0 ≤ b
    · have hb' : b = (b.toNat : Int) := by omega
      rw [hb', PosRat.pow2Scale_ofNat, aux_dbl_half]
      have hsum : -((-a).toNat : Int) + (b.toNat : Int) = (b.toNat : Int) - ((-a).toNat : Int) := by omega
      rw [hsum]
    · have hb' : b = -((-b).toNat : Int) := by omega
      rw [hb', PosRat.pow2Scale_neg_ofNat]
      have hsum : -((-a).toNat : Int) + -((-b).toNat : Int) = -(((-b).toNat + (-a).toNat : Nat) : Int) := by omega
      rw [hsum, PosRat.pow2Scale_neg_ofNat, PosRat.halfPow_add]

theorem PosRat.pow2Scale_invPow2 (s : Int) (r : Nat) :
    PosRat.pow2Scale s (PosRat.invPow2 r) = PosRat.pow2Scale (s - (r : Int)) PosRat.one := by
  unfold PosRat.invPow2
  rw [← PosRat.pow2Scale_neg_ofNat r PosRat.one, PosRat.pow2Scale_add]
  have heq : -(r : Int) + s = s - (r : Int) := by omega
  rw [heq]

theorem PosRat.pow2Scale_mono_exp {e1 e2 : Int} (h : e1 ≤ e2) (x : PosRat) :
    PosRat.pow2Scale e1 x ≤ PosRat.pow2Scale e2 x := by
  have hd : e2 = e1 + ((e2 - e1).toNat : Int) := by omega
  rw [hd, ← PosRat.pow2Scale_add, PosRat.pow2Scale_ofNat]
  induction (e2 - e1).toNat with
  | zero => exact PosRat.le_refl _
  | succ m ih => exact PosRat.le_trans ih (PosRat.le_double _)

/-- Constructive order-preserving homeomorphism of positive rationals (Thompson's `F` semantics). -/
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
    have heq : x = y := PosRat.le_antisymm h hfy
    rw [heq]; exact PosRat.le_refl _

theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩

theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]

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

def PosHomeo.comp (f g : PosHomeo) : PosHomeo where
  fwd x := g.fwd (f.fwd x)
  bwd x := f.bwd (g.bwd x)
  fwd_bwd x := by rw [f.fwd_bwd, g.fwd_bwd]
  bwd_fwd x := by rw [g.bwd_fwd, f.bwd_fwd]
  mono h := g.mono (f.mono h)

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · have hhalf : PosRat.half t ≤ PosRat.one := by
        rw [← PosRat.double_le_two_iff, PosRat.double_half]; exact ht
      simp only [ht, ↓reduceIte, hhalf, PosRat.double_half]
    · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht
      have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t
      have h1sub : PosRat.one < PosRat.subOne t := by
        rw [PosRat.lt_iff_not_le]; intro hle
        have hadd := (PosRat.addNat_le_addNat 1).mpr hle
        rw [PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one] at hadd
        exact ht hadd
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
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr hab

def genX : PosHomeo := genx.inv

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
      have hsub : PosRat.subOne a ≤ PosRat.subOne b := (PosRat.subOne_le_subOne h1a h1b).mpr hab
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono hsub)

def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

-- =============================================================================
-- SECTION 1: Operational `BF` `(0, 1]` Firewall Calculus, `DyadicSpine` Invariance,
--            & Exact Post-`COMM` `X_0`-Unwrapping Characterization
-- =============================================================================

/-- Generalized linear firewall around `0`: on `(0, 2^{-r}]`, `w` acts as ONE single
    pure-linear scaling piece `x ↦ 2^s * x` (exact mirror of `FusedDetLCRangeTable`'s `zero_ray r s`). -/
def HasLinearFirewall (w : PosHomeo) (r : Nat) (s : Int) : Prop :=
  ∀ x : PosRat, x ≤ PosRat.invPow2 r → w.fwd x = PosRat.pow2Scale s x

/-- Unit `BF` firewall: `w` acts as `x ↦ x / 2` across the entire unit interval `(0, 1]`. -/
def HasBFFirewall (w : PosHomeo) : Prop := HasLinearFirewall w 0 (-1)

/-- Existential linear firewall around `0` (preserving `zero_ray` coverage in `OpNet`). -/
def HasAnyLinearFirewall (w : PosHomeo) : Prop := ∃ r s, HasLinearFirewall w r s

/-- Homeomorphisms fixing `[1, ∞)` pointwise (satisfied by every closed-UTLC single-`L` wire,
    including `ExpRocket(k)` and `TM_ExpRocket(k)`). -/
def FixesGeOne (w : PosHomeo) : Prop :=
  ∀ x : PosRat, PosRat.one ≤ x → w.fwd x = x

theorem fixesGeOne_bwd {w : PosHomeo} (hw : FixesGeOne w) {x : PosRat} (hx : PosRat.one ≤ x) :
    w.bwd x = x := by
  have h1 := hw x hx
  have h2 := congrArg w.bwd h1
  rw [w.bwd_fwd] at h2
  exact h2.symm

/-- The dyadic spine `{2^{-m} | m : Nat} ∪ {n + 1 | n : Nat}`: invariant under `id`, `genx`,
    `genX`, `liftHomeo w`, `betaFreeBridge w`, and `(betaFreeBridge w).inv` for every `FixesGeOne w`. -/
def DyadicSpine (x : PosRat) : Prop :=
  (∃ m : Nat, x = PosRat.invPow2 m) ∨ (∃ n : Nat, x = PosRat.ofNatPos n)

theorem hasLinearFirewall_id : HasLinearFirewall PosHomeo.id 0 0 := by
  intro x _; rfl

theorem hasLinearFirewall_genx : HasLinearFirewall genx 0 1 := by
  intro x hx
  have hx1 : x ≤ PosRat.one := hx
  change (if x ≤ PosRat.one then PosRat.double x else PosRat.addNat 1 x) = PosRat.double x
  rw [if_pos hx1]

theorem hasLinearFirewall_genX : HasBFFirewall genX := by
  intro x hx
  have hx1 : x ≤ PosRat.one := hx
  change (if x ≤ PosRat.two then PosRat.half x else PosRat.subOne x) = PosRat.half x
  rw [if_pos (PosRat.le_trans hx1 (PosRat.le_of_lt PosRat.one_lt_two))]

theorem hasLinearFirewall_lift (w : PosHomeo) : HasLinearFirewall (liftHomeo w) 0 0 := by
  intro x hx
  have hx1 : x ≤ PosRat.one := hx
  change (if x ≤ PosRat.one then x else PosRat.addNat 1 (w.fwd (PosRat.subOne x))) = x
  rw [if_pos hx1]

/-- **Headline Theorem 1 (`theorem_bfBridge_always_installs_unit_firewall` — choice-free)**:
    For EVERY `w : PosHomeo` (even with `≥ 2^k` pieces inside `(0, 1]`):
    1. `betaFreeBridge w = lift(w) ; X_0` ALWAYS installs a complete `(0, 1]` unit firewall
       `∀ x ≤ 1, (betaFreeBridge w).fwd x = x / 2` (ZERO dependence on `w`!),
    2. `(betaFreeBridge w).inv = x_0 ; lift(w⁻¹)` ALWAYS installs a `(0, 1/2]` half-unit firewall
       `∀ x ≤ 1/2, (betaFreeBridge w).bwd x = 2 * x`,
    3. `liftHomeo w` installs a `(0, 1]` identity firewall, and
    4. `dupLamFan wb w = x_0 ; lift(wb ; w⁻¹)` ALWAYS installs a `(0, 1/2]` half-unit firewall! -/
theorem theorem_bfBridge_always_installs_unit_firewall (w : PosHomeo) :
    HasBFFirewall (betaFreeBridge w) ∧
    (∀ x : PosRat, x ≤ PosRat.one → (betaFreeBridge w).fwd x = PosRat.half x) ∧
    HasLinearFirewall (betaFreeBridge w).inv 1 1 ∧
    HasLinearFirewall (liftHomeo w) 0 0 ∧
    (∀ wb : PosHomeo, HasLinearFirewall (dupLamFan wb w) 1 1) := by
  have hbf : HasBFFirewall (betaFreeBridge w) := by
    intro x hx
    unfold betaFreeBridge PosHomeo.comp; dsimp only
    rw [hasLinearFirewall_lift w x hx]
    exact hasLinearFirewall_genX x hx
  have hbf_inv : HasLinearFirewall (betaFreeBridge w).inv 1 1 := by
    intro x hx
    unfold betaFreeBridge PosHomeo.inv PosHomeo.comp; dsimp only
    have hx_half : x ≤ PosRat.halfOne := by simpa [PosRat.invPow2, PosRat.halfPow, PosRat.half_one] using hx
    have hx1 : x ≤ PosRat.one := PosRat.le_trans hx_half (PosRat.le_of_lt PosRat.halfOne_lt_one)
    have hgx : genX.bwd x = PosRat.double x := by
      change (if x ≤ PosRat.one then PosRat.double x else PosRat.addNat 1 x) = PosRat.double x
      rw [if_pos hx1]
    rw [hgx]
    have h2x1 : PosRat.double x ≤ PosRat.one := PosRat.double_le_one_iff.mpr hx_half
    change (if PosRat.double x ≤ PosRat.one then PosRat.double x else PosRat.addNat 1 (w.bwd (PosRat.subOne (PosRat.double x)))) = PosRat.double x
    rw [if_pos h2x1]
  have hdl : ∀ wb : PosHomeo, HasLinearFirewall (dupLamFan wb w) 1 1 := by
    intro wb x hx
    unfold dupLamFan PosHomeo.comp; dsimp only
    have hx_half : x ≤ PosRat.halfOne := by simpa [PosRat.invPow2, PosRat.halfPow, PosRat.half_one] using hx
    have hx1 : x ≤ PosRat.one := PosRat.le_trans hx_half (PosRat.le_of_lt PosRat.halfOne_lt_one)
    rw [hasLinearFirewall_genx x hx1]
    have h2x1 : PosRat.double x ≤ PosRat.one := PosRat.double_le_one_iff.mpr hx_half
    exact hasLinearFirewall_lift (PosHomeo.comp wb w.inv) (PosRat.double x) h2x1
  exact ⟨hbf, fun x hx => hbf x hx, hbf_inv, hasLinearFirewall_lift w, hdl⟩

theorem hasLinearFirewall_weaken {w : PosHomeo} {r1 r2 : Nat} {s : Int}
    (hw : HasLinearFirewall w r1 s) (hr : r1 ≤ r2) : HasLinearFirewall w r2 s :=
  fun x hx => hw x (PosRat.le_trans hx (PosRat.invPow2_anti hr))

/-- Composition law matching `FusedDetLCRangeTable`'s `zero_ray` composition `k_need = max(k1, k2 + d1)`. -/
theorem hasLinearFirewall_comp {u v : PosHomeo} {r1 r2 : Nat} {s1 s2 : Int}
    (hu : HasLinearFirewall u r1 s1) (hv : HasLinearFirewall v r2 s2) :
    HasLinearFirewall (PosHomeo.comp u v) (max r1 ((r2 : Int) + s1).toNat) (s1 + s2) := by
  intro x hx
  have hr1 : r1 ≤ max r1 ((r2 : Int) + s1).toNat := Nat.le_max_left _ _
  have hr2 : ((r2 : Int) + s1).toNat ≤ max r1 ((r2 : Int) + s1).toNat := Nat.le_max_right _ _
  have hx1 : x ≤ PosRat.invPow2 r1 := PosRat.le_trans hx (PosRat.invPow2_anti hr1)
  unfold PosHomeo.comp; dsimp only
  rw [hu x hx1]
  have hux : PosRat.pow2Scale s1 x ≤ PosRat.invPow2 r2 := by
    let rNew : Nat := max r1 ((r2 : Int) + s1).toNat
    have h1 : PosRat.pow2Scale s1 x ≤ PosRat.pow2Scale s1 (PosRat.invPow2 rNew) :=
      (PosRat.pow2Scale_le_pow2Scale s1).mpr hx
    rw [PosRat.pow2Scale_invPow2] at h1
    have hexp : s1 - (rNew : Int) ≤ -(r2 : Int) := by dsimp only [rNew]; omega
    have h2 : PosRat.pow2Scale (s1 - (rNew : Int)) PosRat.one ≤
              PosRat.pow2Scale (-(r2 : Int)) PosRat.one :=
      PosRat.pow2Scale_mono_exp hexp PosRat.one
    rw [PosRat.pow2Scale_neg_ofNat] at h2
    have h2' : PosRat.pow2Scale (s1 - (rNew : Int)) PosRat.one ≤ PosRat.invPow2 r2 := h2
    exact PosRat.le_trans h1 h2'
  rw [hv (PosRat.pow2Scale s1 x) hux, PosRat.pow2Scale_add]

/-- Inverse law for generalized linear firewalls. -/
theorem hasLinearFirewall_inv {u : PosHomeo} {r : Nat} {s : Int}
    (hu : HasLinearFirewall u r s) :
    HasLinearFirewall u.inv (if (r : Int) ≤ s then 0 else ((r : Int) - s).toNat) (-s) := by
  intro y hy
  let r' : Nat := if (r : Int) ≤ s then 0 else ((r : Int) - s).toNat
  have hy_le : y ≤ PosRat.invPow2 r' := hy
  have hsc_le : PosRat.pow2Scale (-s) y ≤ PosRat.invPow2 r := by
    have h1 := (PosRat.pow2Scale_le_pow2Scale (-s)).mpr hy_le
    rw [PosRat.pow2Scale_invPow2] at h1
    have hexp : -s - (r' : Int) ≤ -(r : Int) := by
      dsimp only [r']
      by_cases h : (r : Int) ≤ s
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega
    have h2 := PosRat.pow2Scale_mono_exp hexp PosRat.one
    rw [PosRat.pow2Scale_neg_ofNat] at h2
    exact PosRat.le_trans h1 h2
  have hfwd : u.fwd (PosRat.pow2Scale (-s) y) = y := by
    rw [hu _ hsc_le, PosRat.pow2Scale_add]
    have h0 : -s + s = 0 := by omega
    rw [h0, PosRat.pow2Scale_zero]
  have hinv := congrArg u.bwd hfwd
  rw [u.bwd_fwd] at hinv
  exact hinv.symm

theorem hasLinearFirewall_shift_left_genx {u : PosHomeo} {r : Nat} {s : Int}
    (hu : HasLinearFirewall u r s) :
    HasLinearFirewall (PosHomeo.comp genx u) (r + 1) (1 + s) := by
  have hc := hasLinearFirewall_comp hasLinearFirewall_genx hu
  have heq : max 0 ((r : Int) + 1).toNat = r + 1 := by omega
  rwa [heq] at hc

theorem hasLinearFirewall_shift_right_genX {u : PosHomeo} {r : Nat} {s : Int}
    (hu : HasLinearFirewall u r s) (hs : s ≤ (r : Int) + 1) :
    HasLinearFirewall (PosHomeo.comp u genX) r (s - 1) := by
  intro x hx
  unfold PosHomeo.comp; dsimp only
  rw [hu x hx]
  have hle2 : PosRat.pow2Scale s x ≤ PosRat.two := by
    have h1 := (PosRat.pow2Scale_le_pow2Scale s).mpr hx
    rw [PosRat.pow2Scale_invPow2] at h1
    have h2 : PosRat.pow2Scale (s - (r : Int)) PosRat.one ≤ PosRat.pow2Scale 1 PosRat.one :=
      PosRat.pow2Scale_mono_exp (by omega) PosRat.one
    rw [PosRat.pow2Scale_one, PosRat.double_one] at h2
    exact PosRat.le_trans h1 h2
  change (if PosRat.pow2Scale s x ≤ PosRat.two then PosRat.half (PosRat.pow2Scale s x) else PosRat.subOne (PosRat.pow2Scale s x)) =
         PosRat.pow2Scale (s - 1) x
  rw [if_pos hle2, ← PosRat.pow2Scale_neg_one, PosRat.pow2Scale_add]
  have heq : s + -1 = s - 1 := by omega
  rw [heq]

theorem hasLinearFirewall_conj_scaleDown {u : PosHomeo} {r : Nat} {s : Int}
    (hu : HasLinearFirewall u r s) (hs : s ≤ (r : Int) + 1) :
    HasLinearFirewall (PosHomeo.comp (PosHomeo.comp genx u) genX) (r + 1) s := by
  have h1 := hasLinearFirewall_shift_left_genx hu
  have h2 := hasLinearFirewall_shift_right_genX h1 (by omega)
  have heq : 1 + s - 1 = s := by omega
  rwa [heq] at h2

theorem hasLinearFirewall_conj_scaleUp {u : PosHomeo} {r : Nat} {s : Int}
    (hu : HasLinearFirewall u (r + 1) s) (hs : s ≤ (r : Int) + 1) :
    HasLinearFirewall (PosHomeo.comp (PosHomeo.comp genX u) genx) r s := by
  have h1 := hasLinearFirewall_comp hasLinearFirewall_genX hu
  have hm : max 0 (((r + 1 : Nat) : Int) + -1).toNat = r := by omega
  rw [hm] at h1
  have h2 := hasLinearFirewall_comp h1 hasLinearFirewall_genx
  have hm2 : max r (((0 : Nat) : Int) + (-1 + s)).toNat = r := by omega
  have hs2 : -1 + s + 1 = s := by omega
  rwa [hm2, hs2] at h2

/-- Exact `FixesGeOne` reduction of `betaFreeBridge`, `(betaFreeBridge).inv`, and `liftHomeo`. -/
theorem bfBridge_eq_genX_of_le_one_or_ge_two {w : PosHomeo} (hw : FixesGeOne w) {x : PosRat}
    (hx : x ≤ PosRat.one ∨ PosRat.two ≤ x) :
    (betaFreeBridge w).fwd x = genX.fwd x := by
  cases hx with
  | inl hx1 =>
    rw [(theorem_bfBridge_always_installs_unit_firewall w).2.1 x hx1]
    exact (hasLinearFirewall_genX x hx1).symm
  | inr hx2 =>
    have hx_gt1 : PosRat.one < x := PosRat.lt_of_lt_of_le PosRat.one_lt_two hx2
    have hnot1 : ¬ (x ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hx_gt1
    have hsub_ge1 : PosRat.one ≤ PosRat.subOne x := by
      rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_one, PosRat.addNat_one_subOne hx_gt1]
      exact hx2
    unfold betaFreeBridge PosHomeo.comp; dsimp only
    change genX.fwd (if x ≤ PosRat.one then x else PosRat.addNat 1 (w.fwd (PosRat.subOne x))) = genX.fwd x
    rw [if_neg hnot1, hw _ hsub_ge1, PosRat.addNat_one_subOne hx_gt1]

theorem bfBridgeInv_eq_genx_of_le_half_or_ge_one {w : PosHomeo} (hw : FixesGeOne w) {y : PosRat}
    (hy : y ≤ PosRat.halfOne ∨ PosRat.one ≤ y) :
    (betaFreeBridge w).bwd y = genx.fwd y := by
  cases hy with
  | inl hyh =>
    have hy1 : y ≤ PosRat.one := PosRat.le_trans hyh (PosRat.le_of_lt PosRat.halfOne_lt_one)
    have h1 := (theorem_bfBridge_always_installs_unit_firewall w).2.2.1 y
      (by simpa [PosRat.invPow2, PosRat.halfPow, PosRat.half_one] using hyh)
    have h2 := hasLinearFirewall_genx y hy1
    exact h1.trans h2.symm
  | inr hy1 =>
    unfold betaFreeBridge PosHomeo.comp; dsimp only
    change (liftHomeo w).bwd (genx.fwd y) = genx.fwd y
    have hgx_ge2 : PosRat.two ≤ genx.fwd y := by
      have h1 := genx.mono hy1
      have hgx1 : genx.fwd PosRat.one = PosRat.two := by
        rw [hasLinearFirewall_genx PosRat.one (PosRat.le_refl _), PosRat.pow2Scale_one, PosRat.double_one]
      rwa [hgx1] at h1
    have hgx_gt1 : PosRat.one < genx.fwd y := PosRat.lt_of_lt_of_le PosRat.one_lt_two hgx_ge2
    have hnot1 : ¬ (genx.fwd y ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hgx_gt1
    have hsub_ge1 : PosRat.one ≤ PosRat.subOne (genx.fwd y) := by
      rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_one, PosRat.addNat_one_subOne hgx_gt1]
      exact hgx_ge2
    change (if genx.fwd y ≤ PosRat.one then genx.fwd y else PosRat.addNat 1 (w.bwd (PosRat.subOne (genx.fwd y)))) = genx.fwd y
    rw [if_neg hnot1, fixesGeOne_bwd hw hsub_ge1, PosRat.addNat_one_subOne hgx_gt1]

theorem liftHomeo_eq_id_of_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) {x : PosRat}
    (hx : x ≤ PosRat.one ∨ PosRat.two ≤ x) :
    (liftHomeo w).fwd x = x := by
  cases hx with
  | inl hx1 => exact hasLinearFirewall_lift w x hx1
  | inr hx2 =>
    have hx_gt1 : PosRat.one < x := PosRat.lt_of_lt_of_le PosRat.one_lt_two hx2
    have hnot1 : ¬ (x ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hx_gt1
    have hsub_ge1 : PosRat.one ≤ PosRat.subOne x := by
      rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_one, PosRat.addNat_one_subOne hx_gt1]
      exact hx2
    change (if x ≤ PosRat.one then x else PosRat.addNat 1 (w.fwd (PosRat.subOne x))) = x
    rw [if_neg hnot1, hw _ hsub_ge1, PosRat.addNat_one_subOne hx_gt1]

theorem dyadicSpine_dichotomy {x : PosRat} (hx : DyadicSpine x) :
    (x ≤ PosRat.one ∨ PosRat.two ≤ x) ∧ (x ≤ PosRat.halfOne ∨ PosRat.one ≤ x) := by
  rcases hx with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · constructor
    · exact Or.inl (PosRat.invPow2_le_one m)
    · cases m with
      | zero => exact Or.inr (PosRat.le_refl _)
      | succ k =>
        exact Or.inl (by
          have h := PosRat.invPow2_anti (a := 1) (b := k + 1) (by omega)
          simpa [PosRat.invPow2, PosRat.halfPow, PosRat.half_one] using h)
  · cases n with
    | zero =>
      have h1 : PosRat.ofNatPos 0 = PosRat.one := PosRat.addNat_zero _
      rw [h1]
      exact ⟨Or.inl (PosRat.le_refl _), Or.inr (PosRat.le_refl _)⟩
    | succ k =>
      have hge2 : PosRat.two ≤ PosRat.ofNatPos (k + 1) := by
        unfold PosRat.ofNatPos
        have h2 : PosRat.two = PosRat.addNat 1 PosRat.one := PosRat.addNat_one_one.symm
        rw [h2, show k + 1 = 1 + k by omega, ← PosRat.addNat_add, PosRat.addNat_le_addNat]
        exact PosRat.le_addNat k PosRat.one
      exact ⟨Or.inr hge2, Or.inr (PosRat.le_trans (PosRat.le_of_lt PosRat.one_lt_two) hge2)⟩

theorem genX_preserves_dyadicSpine {x : PosRat} (hx : DyadicSpine x) : DyadicSpine (genX.fwd x) := by
  rcases hx with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · left; refine ⟨m + 1, ?_⟩
    rw [hasLinearFirewall_genX _ (PosRat.invPow2_le_one m)]; rfl
  · cases n with
    | zero =>
      left; refine ⟨1, ?_⟩
      have h1 : PosRat.ofNatPos 0 = PosRat.invPow2 0 := PosRat.addNat_zero _
      rw [h1, hasLinearFirewall_genX _ (PosRat.le_refl _)]; rfl
    | succ k =>
      cases k with
      | zero =>
        right; refine ⟨0, ?_⟩
        have h2 : PosRat.ofNatPos 1 = PosRat.two := PosRat.addNat_one_one
        rw [h2]
        change (if PosRat.two ≤ PosRat.two then PosRat.half PosRat.two else PosRat.subOne PosRat.two) = PosRat.addNat 0 PosRat.one
        rw [if_pos (PosRat.le_refl _), ← PosRat.double_one, PosRat.half_double, PosRat.addNat_zero]
      | succ j =>
        right; refine ⟨j + 1, ?_⟩
        have hgt2 : PosRat.two < PosRat.ofNatPos (j + 2) := by
          unfold PosRat.ofNatPos
          have h2 : PosRat.two = PosRat.addNat 1 PosRat.one := PosRat.addNat_one_one.symm
          rw [h2, show j + 2 = 1 + (j + 1) by omega, ← PosRat.addNat_add, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
          rw [← PosRat.lt_iff_not_le, show j + 1 = 1 + j by omega, ← PosRat.addNat_add]
          exact PosRat.one_lt_addNat_one _
        change (if PosRat.ofNatPos (j + 2) ≤ PosRat.two then PosRat.half (PosRat.ofNatPos (j + 2)) else PosRat.subOne (PosRat.ofNatPos (j + 2))) = PosRat.ofNatPos (j + 1)
        rw [if_neg (PosRat.lt_iff_not_le.mp hgt2)]
        unfold PosRat.ofNatPos
        rw [show j + 2 = 1 + (j + 1) by omega, ← PosRat.addNat_add, PosRat.subOne_addNat_one]

theorem genx_preserves_dyadicSpine {x : PosRat} (hx : DyadicSpine x) : DyadicSpine (genx.fwd x) := by
  rcases hx with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · cases m with
    | zero =>
      right; refine ⟨1, ?_⟩
      change genx.fwd (PosRat.invPow2 0) = PosRat.addNat 1 PosRat.one
      rw [hasLinearFirewall_genx _ (PosRat.le_refl _), PosRat.pow2Scale_one]
      exact PosRat.double_one.trans PosRat.addNat_one_one.symm
    | succ k =>
      left; refine ⟨k, ?_⟩
      rw [hasLinearFirewall_genx _ (PosRat.invPow2_le_one (k + 1))]
      exact PosRat.halfPow_comm_double k PosRat.one
  · right; refine ⟨n + 1, ?_⟩
    cases n with
    | zero =>
      have h1 : PosRat.ofNatPos 0 = PosRat.invPow2 0 := PosRat.addNat_zero _
      rw [h1, hasLinearFirewall_genx _ (PosRat.le_refl _), PosRat.pow2Scale_one]
      exact PosRat.double_one.trans PosRat.addNat_one_one.symm
    | succ k =>
      have hgt1 : PosRat.one < PosRat.ofNatPos (k + 1) := by
        unfold PosRat.ofNatPos
        rw [show k + 1 = 1 + k by omega, ← PosRat.addNat_add]
        exact PosRat.one_lt_addNat_one _
      change (if PosRat.ofNatPos (k + 1) ≤ PosRat.one then PosRat.double (PosRat.ofNatPos (k + 1)) else PosRat.addNat 1 (PosRat.ofNatPos (k + 1))) = PosRat.ofNatPos (k + 2)
      rw [if_neg (PosRat.lt_iff_not_le.mp hgt1)]
      unfold PosRat.ofNatPos
      rw [PosRat.addNat_add, show 1 + (k + 1) = k + 2 by omega]

/-- **Headline Theorem 2 (`theorem_bf_firewall_preservation_under_shift_and_lift` — choice-free)**:
    Exact `BF` firewall composition, inverse, shift (`genx`/`genX`), conjugation, lift, and
    `DyadicSpine` invariance calculus. -/
theorem theorem_bf_firewall_preservation_under_shift_and_lift :
    -- (1) Composition law (`zero_ray` radius merge)
    (∀ (u v : PosHomeo) (r1 r2 : Nat) (s1 s2 : Int),
      HasLinearFirewall u r1 s1 → HasLinearFirewall v r2 s2 →
      HasLinearFirewall (PosHomeo.comp u v) (max r1 ((r2 : Int) + s1).toNat) (s1 + s2)) ∧
    -- (2) Inverse law
    (∀ (u : PosHomeo) (r : Nat) (s : Int),
      HasLinearFirewall u r s →
      HasLinearFirewall u.inv (if (r : Int) ≤ s then 0 else ((r : Int) - s).toNat) (-s)) ∧
    -- (3) Shift & conjugation laws (`genx ; u`, `u ; genX`, `scaleDown`, `scaleUp`, `lift` reset)
    (∀ (u : PosHomeo) (r : Nat) (s : Int),
      HasLinearFirewall u r s → HasLinearFirewall (PosHomeo.comp genx u) (r + 1) (1 + s)) ∧
    (∀ (u : PosHomeo) (r : Nat) (s : Int),
      HasLinearFirewall u r s → s ≤ (r : Int) + 1 →
      HasLinearFirewall (PosHomeo.comp (PosHomeo.comp genx u) genX) (r + 1) s) ∧
    (∀ (u : PosHomeo) (r : Nat) (s : Int),
      HasLinearFirewall u (r + 1) s → s ≤ (r : Int) + 1 →
      HasLinearFirewall (PosHomeo.comp (PosHomeo.comp genX u) genx) r s) ∧
    (∀ (u : PosHomeo), HasLinearFirewall (liftHomeo u) 0 0) ∧
    -- (4) `DyadicSpine` invariance for every `FixesGeOne w` (shielding `C_2^s(ExpRocket)`!)
    (∀ (w : PosHomeo), FixesGeOne w → ∀ (x : PosRat), DyadicSpine x →
      ((betaFreeBridge w).fwd x = genX.fwd x ∧ DyadicSpine ((betaFreeBridge w).fwd x)) ∧
      ((betaFreeBridge w).bwd x = genx.fwd x ∧ DyadicSpine ((betaFreeBridge w).bwd x)) ∧
      ((liftHomeo w).fwd x = x)) := by
  refine ⟨fun u v r1 r2 s1 s2 hu hv => hasLinearFirewall_comp hu hv,
          fun u r s hu => hasLinearFirewall_inv hu,
          fun u r s hu => hasLinearFirewall_shift_left_genx hu,
          fun u r s hu hs => hasLinearFirewall_conj_scaleDown hu hs,
          fun u r s hu hs => hasLinearFirewall_conj_scaleUp hu hs,
          fun u => hasLinearFirewall_lift u,
          fun w hw x hx => ?_⟩
  have hd := dyadicSpine_dichotomy hx
  have h1 := bfBridge_eq_genX_of_le_one_or_ge_two hw hd.1
  have h2 := bfBridgeInv_eq_genx_of_le_half_or_ge_one hw hd.2
  have h3 := liftHomeo_eq_id_of_fixesGeOne hw hd.1
  exact ⟨⟨h1, h1 ▸ genX_preserves_dyadicSpine hx⟩, ⟨h2, h2 ▸ genx_preserves_dyadicSpine hx⟩, h3⟩

/-- **Headline Theorem 3 (`theorem_bf_unwrapping_exact_characterization` — choice-free)**:
    Exact necessary and sufficient `X_0`-unwrapping characterization for exposing a `FixesGeOne`
    sub-wire `w`'s `(0, 1)` pieces through `betaFreeBridge w` or `(betaFreeBridge w).inv`:
    - Forward `betaFreeBridge w` can differ from `genX` ONLY on the open interval `1 < x < 2`.
    - Backward `(betaFreeBridge w).inv` can differ from `genx` ONLY on `1/2 < y < 1` (requiring `y < 1`!).
    - In particular, `e ; (betaFreeBridge w).inv` evaluated at `x = 1` can expose `w`'s interior
      ONLY when **`1/2 < e(1) < 1`** (strictly **`e(1) < 1`**), which is impossible whenever `1 ≤ e(1)`! -/
theorem theorem_bf_unwrapping_exact_characterization (w : PosHomeo) (hw : FixesGeOne w) :
    (∀ x : PosRat, (betaFreeBridge w).fwd x ≠ genX.fwd x → PosRat.one < x ∧ x < PosRat.two) ∧
    (∀ y : PosRat, (betaFreeBridge w).bwd y ≠ genx.fwd y → PosRat.halfOne < y ∧ y < PosRat.one) ∧
    (∀ e : PosHomeo,
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one ≠ (PosHomeo.comp e genx).fwd PosRat.one →
      PosRat.halfOne < e.fwd PosRat.one ∧ e.fwd PosRat.one < PosRat.one) ∧
    (∀ e : PosHomeo, PosRat.one ≤ e.fwd PosRat.one →
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one = (PosHomeo.comp e genx).fwd PosRat.one) ∧
    (∀ e : PosHomeo, PosRat.halfOne < e.fwd PosRat.one → e.fwd PosRat.one < PosRat.one →
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one =
        PosRat.addNat 1 (w.bwd (PosRat.subOne (PosRat.double (e.fwd PosRat.one))))) := by
  have hfwd_ne : ∀ x : PosRat, (betaFreeBridge w).fwd x ≠ genX.fwd x → PosRat.one < x ∧ x < PosRat.two := by
    intro x hne
    constructor
    · rw [PosRat.lt_iff_not_le]; intro hle
      exact hne (bfBridge_eq_genX_of_le_one_or_ge_two hw (Or.inl hle))
    · rw [PosRat.lt_iff_not_le]; intro hge
      exact hne (bfBridge_eq_genX_of_le_one_or_ge_two hw (Or.inr hge))
  have hbwd_ne : ∀ y : PosRat, (betaFreeBridge w).bwd y ≠ genx.fwd y → PosRat.halfOne < y ∧ y < PosRat.one := by
    intro y hne
    constructor
    · rw [PosRat.lt_iff_not_le]; intro hle
      exact hne (bfBridgeInv_eq_genx_of_le_half_or_ge_one hw (Or.inl hle))
    · rw [PosRat.lt_iff_not_le]; intro hge
      exact hne (bfBridgeInv_eq_genx_of_le_half_or_ge_one hw (Or.inr hge))
  have hcomp_ne : ∀ e : PosHomeo,
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one ≠ (PosHomeo.comp e genx).fwd PosRat.one →
      PosRat.halfOne < e.fwd PosRat.one ∧ e.fwd PosRat.one < PosRat.one :=
    fun e hne => hbwd_ne (e.fwd PosRat.one) hne
  have hcomp_ge1 : ∀ e : PosHomeo, PosRat.one ≤ e.fwd PosRat.one →
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one = (PosHomeo.comp e genx).fwd PosRat.one :=
    fun e hge => bfBridgeInv_eq_genx_of_le_half_or_ge_one hw (Or.inr hge)
  have hcomp_unwrap : ∀ e : PosHomeo, PosRat.halfOne < e.fwd PosRat.one → e.fwd PosRat.one < PosRat.one →
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one =
        PosRat.addNat 1 (w.bwd (PosRat.subOne (PosRat.double (e.fwd PosRat.one)))) := by
    intro e hlo hhi
    change (liftHomeo w).bwd (genX.bwd (e.fwd PosRat.one)) =
      PosRat.addNat 1 (w.bwd (PosRat.subOne (PosRat.double (e.fwd PosRat.one))))
    have hgx : genX.bwd (e.fwd PosRat.one) = PosRat.double (e.fwd PosRat.one) := by
      change (if e.fwd PosRat.one ≤ PosRat.one then PosRat.double (e.fwd PosRat.one) else _) = _
      rw [if_pos (PosRat.le_of_lt hhi)]
    rw [hgx]
    have h2_gt1 : PosRat.one < PosRat.double (e.fwd PosRat.one) := by
      rw [PosRat.lt_iff_not_le, PosRat.double_le_one_iff]
      exact PosRat.lt_iff_not_le.mp hlo
    change (if PosRat.double (e.fwd PosRat.one) ≤ PosRat.one then _ else PosRat.addNat 1 (w.bwd (PosRat.subOne (PosRat.double (e.fwd PosRat.one))))) = _
    rw [if_neg (PosRat.lt_iff_not_le.mp h2_gt1)]
  exact ⟨hfwd_ne, hbwd_ne, hcomp_ne, hcomp_ge1, hcomp_unwrap⟩

/-- Syntax of spine-generated `BF` wire expressions around a `FixesGeOne` sub-wire `w`
    (capturing `C_2^s(ExpRocket)` and all `0`-`COMM` spine compositions). -/
inductive SpineBFExpr where
  | sId
  | sGenx
  | sGenX
  | sLiftW
  | sBFBridgeW
  | sBFBridgeInvW
  | sComp (a b : SpineBFExpr)
  deriving DecidableEq, Repr

def SpineBFExpr.eval (w : PosHomeo) : SpineBFExpr → PosHomeo
  | .sId => PosHomeo.id
  | .sGenx => genx
  | .sGenX => genX
  | .sLiftW => liftHomeo w
  | .sBFBridgeW => betaFreeBridge w
  | .sBFBridgeInvW => (betaFreeBridge w).inv
  | .sComp a b => PosHomeo.comp (a.eval w) (b.eval w)

theorem spineBFExpr_invariant_to_w (e : SpineBFExpr) (w : PosHomeo) (hw : FixesGeOne w) :
    ∀ x : PosRat, DyadicSpine x →
      (e.eval w).fwd x = (e.eval PosHomeo.id).fwd x ∧ DyadicSpine ((e.eval w).fwd x) := by
  induction e with
  | sId => intro x hx; exact ⟨rfl, hx⟩
  | sGenx => intro x hx; exact ⟨rfl, genx_preserves_dyadicSpine hx⟩
  | sGenX => intro x hx; exact ⟨rfl, genX_preserves_dyadicSpine hx⟩
  | sLiftW =>
    intro x hx
    have h1 := (theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 w hw x hx).2.2
    have h2 := (theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 PosHomeo.id (fun _ _ => rfl) x hx).2.2
    refine ⟨h1.trans h2.symm, ?_⟩
    change DyadicSpine ((liftHomeo w).fwd x)
    rw [h1]; exact hx
  | sBFBridgeW =>
    intro x hx
    have h1 := (theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 w hw x hx).1
    have h2 := (theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 PosHomeo.id (fun _ _ => rfl) x hx).1
    exact ⟨h1.1.trans h2.1.symm, h1.2⟩
  | sBFBridgeInvW =>
    intro x hx
    have h1 := (theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 w hw x hx).2.1
    have h2 := (theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 PosHomeo.id (fun _ _ => rfl) x hx).2.1
    exact ⟨h1.1.trans h2.1.symm, h1.2⟩
  | sComp a b iha ihb =>
    intro x hx
    have ha := iha x hx
    have hb := ihb ((a.eval w).fwd x) ha.2
    unfold SpineBFExpr.eval PosHomeo.comp; dsimp only
    exact ⟨hb.1.trans (congrArg (b.eval PosHomeo.id).fwd ha.1), hb.2⟩

-- =============================================================================
-- SECTION 2: Operational `BF` Firewall Preservation on Concrete 9-Rule S8S10 `OpNet`
-- =============================================================================

structure WireSem where
  h    : PosHomeo
  aInf : Int

def WireSem.id : WireSem := ⟨PosHomeo.id, 0⟩
def WireSem.inv (w : WireSem) : WireSem := ⟨w.h.inv, -w.aInf⟩
def WireSem.comp (u v : WireSem) : WireSem := ⟨PosHomeo.comp u.h v.h, u.aInf + v.aInf⟩
def WireSem.genx : WireSem := ⟨S8S10.BFFirewallOpNetAndWFusedSiege.genx, 1⟩
def WireSem.genX : WireSem := ⟨S8S10.BFFirewallOpNetAndWFusedSiege.genX, -1⟩
def WireSem.betaFreeBridge (w : WireSem) : WireSem :=
  ⟨S8S10.BFFirewallOpNetAndWFusedSiege.betaFreeBridge w.h, w.aInf - 1⟩
def WireSem.dupLamFan (wb w : WireSem) : WireSem :=
  ⟨S8S10.BFFirewallOpNetAndWFusedSiege.dupLamFan wb.h w.h, wb.aInf - w.aInf + 1⟩

def iterateWireSem (w : WireSem) : Nat → WireSem
  | 0 => WireSem.id
  | k + 1 => WireSem.comp (iterateWireSem w k) w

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

inductive PosTag where
  | lam | lapp | nfrcPos | eraPos | dupPos
  deriving DecidableEq, Repr

inductive NegTag where
  | app | frc | nfrcNeg | eraNeg | dupNeg
  deriving DecidableEq, Repr

inductive NodeTag where
  | posTag (t : PosTag)
  | negTag (t : NegTag)
  deriving DecidableEq, Repr

def isFanTag (tg : NodeTag) : Prop :=
  tg = .posTag .dupPos ∨ tg = .negTag .dupNeg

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
  fanWire : WireSem

def OpNode.fanPt (nd : OpNode) : PosRat := nd.fanWire.h.fwd PosRat.one

structure OpWire where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : WireSem

structure OpNet where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode :=
  nodes.find? (fun nd => nd.id == nid)

inductive OpPlug where
  | port (ep : PortEndpoint) (w : WireSem)
  | var  (dbIdx : Nat)

structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) :
    OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, orig, WireSem.id⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)

def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : WireSem) :
    OpCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesOp (X : WireSem) (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) WireSem.id
  | [(ep, k)] =>
    st.addWire srcEp ep (iterateWireSem X.inv k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    let st2 := st1.addWire srcEp (.node dupId .p0) WireSem.id
    let st3 := st2.addWire (.node dupId .p1) ep1 (iterateWireSem X.inv k1)
    wireVarUsesOp X (.node dupId .p2) rest st3

def compileOpRec (X : WireSem) (t : UTLC) (st : OpCompileState) :
    OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileOpRec X body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep w => (bodyEnv, st2.addWire ep (.node lid .p2) w)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesOp X (.node lid .p1) boundUses st3
    (.port (.node lid .p0) WireSem.id, freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileOpRec X fn st1
    let (argPlug, argEnv, st3) := compileOpRec X arg st2
    let (env1, st4) := match fnPlug with
      | .port ep w => (fnEnv, st3.addWire ep (.node aid .p0) w)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep w => (argEnv, st4.addWire ep (.node aid .p1) w)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2) WireSem.id, env1 ++ env2, st5)

def translateOpNet (X : WireSem) (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  let res := compileOpRec X ct.term st0
  let stFinal := match res.1 with
    | .port ep w => res.2.2.addWire ep .root w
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
    else ⟨e1.src, e2.dst, WireSem.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest

def contractSockets4Op (ws : List OpWire) : List OpWire :=
  contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))

/-- Concrete operational `BF` S8S10 `OpNet` stage-1 transition covering ALL 9 core rules. -/
def stepOpStage1BF (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind :=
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
      let ns := ⟨e1, .negTag .eraNeg, 0, WireSem.id⟩ :: ⟨e2, .posTag .eraPos, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, WireSem.id⟩ :: ⟨.node e2 .p0, .sock 3, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, WireSem.id⟩ :: ⟨e2, .posTag .eraPos, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, WireSem.id⟩ :: ⟨.node e2 .p0, .sock 3, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, WireSem.id⟩ :: ⟨e2, .negTag .eraNeg, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, WireSem.id⟩ :: ⟨.sock 1, .node e2 .p0, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, WireSem.id⟩ :: ⟨e2, .negTag .eraNeg, 0, WireSem.id⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, WireSem.id⟩ :: ⟨.sock 1, .node e2 .p0, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := WireSem.betaFreeBridge w
      let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if w.h.fwd u.fanPt = v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := WireSem.comp v.fanWire w.inv
        let wP := WireSem.comp u.fanWire w
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, wP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, wP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, WireSem.id⟩ :: ⟨.sock 1, .node cn1 .p0, WireSem.id⟩ ::
          ⟨.node cp0 .p0, .sock 2, WireSem.id⟩ :: ⟨.node cp1 .p0, .sock 3, WireSem.id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := WireSem.comp u.fanWire w
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, WireSem.id⟩ :: ⟨a1, .negTag .app, 0, WireSem.id⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, WireSem.id⟩ :: ⟨.node fP .p0, .sock 3, WireSem.id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, WireSem.id⟩ :: ⟨.node fN .p2, .node a1 .p1, WireSem.id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, WireSem.id⟩ :: ⟨.node a1 .p2, .node fP .p2, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := WireSem.dupLamFan v.fanWire w
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, WireSem.id⟩ :: ⟨l1, .posTag .lam, 0, WireSem.id⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, WireSem.id⟩ :: ⟨.sock 1, .node fN .p0, WireSem.id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, WireSem.id⟩ :: ⟨.node l1 .p1, .node fP .p2, WireSem.id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, WireSem.id⟩ :: ⟨.node fN .p2, .node l1 .p2, WireSem.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepOpNetBF (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind :=
  let (st1, pn) := stepOpStage1BF net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, pn)

def runOpSchedBF : OpNet → List (Nat × Nat) → OpNet × List (Option PNKind)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, pn) := stepOpNetBF net uid vid
    let (netF, pns) := runOpSchedBF net1 rest
    (netF, pn :: pns)

/-- Operational `BF` Linear-Firewall Invariant on concrete S8S10 `OpNet`:
    every wire and every node fanWire carries a linear firewall around `0`. -/
def OpNetHasLinearFirewalls (net : OpNet) : Prop :=
  (∀ e ∈ net.wires, HasAnyLinearFirewall e.weight.h) ∧
  (∀ nd ∈ net.nodes, HasAnyLinearFirewall nd.fanWire.h)

def HasFanFloor (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, isFanTag nd.tag → PosRat.one ≤ nd.fanPt

private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self, hpx⟩
    | false =>
      rw [hpx] at h
      obtain ⟨hmem, hpa⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hpa⟩

theorem hasAnyLinearFirewall_id : HasAnyLinearFirewall PosHomeo.id :=
  ⟨0, 0, hasLinearFirewall_id⟩

theorem hasAnyLinearFirewall_comp {u v : PosHomeo}
    (hu : HasAnyLinearFirewall u) (hv : HasAnyLinearFirewall v) :
    HasAnyLinearFirewall (PosHomeo.comp u v) := by
  rcases hu with ⟨r1, s1, h1⟩
  rcases hv with ⟨r2, s2, h2⟩
  exact ⟨_, _, hasLinearFirewall_comp h1 h2⟩

theorem hasAnyLinearFirewall_inv {u : PosHomeo} (hu : HasAnyLinearFirewall u) :
    HasAnyLinearFirewall u.inv := by
  rcases hu with ⟨r, s, h⟩
  exact ⟨_, _, hasLinearFirewall_inv h⟩

theorem hasAnyLinearFirewall_iterate {w : WireSem} (hw : HasAnyLinearFirewall w.h) (k : Nat) :
    HasAnyLinearFirewall (iterateWireSem w k).h := by
  induction k with
  | zero => exact hasAnyLinearFirewall_id
  | succ m ih => exact hasAnyLinearFirewall_comp ih hw

private theorem wireVarUsesOp_preserves_fw (X : WireSem) (hX : HasAnyLinearFirewall X.h)
    (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState)
    (hw : ∀ e ∈ st.wires, HasAnyLinearFirewall e.weight.h)
    (hn : ∀ nd ∈ st.nodes, HasAnyLinearFirewall nd.fanWire.h) :
    (∀ e ∈ (wireVarUsesOp X srcEp uses st).wires, HasAnyLinearFirewall e.weight.h) ∧
    (∀ nd ∈ (wireVarUsesOp X srcEp uses st).nodes, HasAnyLinearFirewall nd.fanWire.h) := by
  induction uses generalizing srcEp st with
  | nil =>
    unfold wireVarUsesOp OpCompileState.addNode OpCompileState.addWire; dsimp only
    refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
    · cases he with
      | head => exact hasAnyLinearFirewall_id
      | tail _ h => exact hw e h
    · cases hnd with
      | head => exact hasAnyLinearFirewall_id
      | tail _ h => exact hn nd h
  | cons u rest ih =>
    cases rest with
    | nil =>
      unfold wireVarUsesOp OpCompileState.addWire; dsimp only
      refine ⟨fun e he => ?_, hn⟩
      cases he with
      | head => exact hasAnyLinearFirewall_iterate (hasAnyLinearFirewall_inv hX) u.2
      | tail _ h => exact hw e h
    | cons u2 rest2 =>
      unfold wireVarUsesOp OpCompileState.addNode OpCompileState.addWire; dsimp only
      apply ih
      · intro e he
        cases he with
        | head => exact hasAnyLinearFirewall_iterate (hasAnyLinearFirewall_inv hX) u.2
        | tail _ he2 =>
          cases he2 with
          | head => exact hasAnyLinearFirewall_id
          | tail _ h => exact hw e h
      · intro nd hnd
        cases hnd with
        | head => exact hasAnyLinearFirewall_id
        | tail _ h => exact hn nd h

private theorem compileOpRec_preserves_fw (X : WireSem) (hX : HasAnyLinearFirewall X.h)
    (t : UTLC) (st : OpCompileState)
    (hw : ∀ e ∈ st.wires, HasAnyLinearFirewall e.weight.h)
    (hn : ∀ nd ∈ st.nodes, HasAnyLinearFirewall nd.fanWire.h) :
    let res := compileOpRec X t st
    (match res.1 with | .port _ w => HasAnyLinearFirewall w.h | .var _ => True) ∧
    (∀ e ∈ res.2.2.wires, HasAnyLinearFirewall e.weight.h) ∧
    (∀ nd ∈ res.2.2.nodes, HasAnyLinearFirewall nd.fanWire.h) := by
  induction t generalizing st with
  | var k => exact ⟨trivial, hw, hn⟩
  | lam body ih =>
    unfold compileOpRec OpCompileState.addNode; dsimp only; simp only [ite_true]
    let st1 : OpCompileState :=
      { st with nodes := ⟨st.nextId, .posTag .lam, 0, WireSem.id⟩ :: st.nodes, nextId := st.nextId + 1 }
    have hst1_n : ∀ nd ∈ st1.nodes, HasAnyLinearFirewall nd.fanWire.h := by
      intro nd hnd; cases hnd with | head => exact hasAnyLinearFirewall_id | tail _ h => exact hn nd h
    have hrec := ih st1 hw hst1_n
    cases hrec_eq : compileOpRec X body st1 with
    | mk bodyPlug rest =>
      cases rest with
      | mk bodyEnv st2 =>
        rw [hrec_eq] at hrec
        rcases hrec with ⟨hplug, hw2, hn2⟩
        dsimp only at hplug hw2 hn2 ⊢
        cases bodyPlug with
        | var k =>
          have hst4 := wireVarUsesOp_preserves_fw X hX (.node st.nextId .p1)
            (((k, PortEndpoint.node st.nextId PortSlot.p2, 0) :: bodyEnv).filterMap
              (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none))
            st2 hw2 hn2
          exact ⟨hasAnyLinearFirewall_id, hst4.1, hst4.2⟩
        | port ep w =>
          have hw3 : ∀ e ∈ (st2.addWire ep (.node st.nextId .p2) w).wires, HasAnyLinearFirewall e.weight.h := by
            intro e he; cases he with | head => exact hplug | tail _ h => exact hw2 e h
          have hst4 := wireVarUsesOp_preserves_fw X hX (.node st.nextId .p1)
            (bodyEnv.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none))
            (st2.addWire ep (.node st.nextId .p2) w) hw3 hn2
          exact ⟨hasAnyLinearFirewall_id, hst4.1, hst4.2⟩
  | app fn arg ihf iha =>
    unfold compileOpRec OpCompileState.addNode; dsimp only; simp only [ite_true]
    let st1 : OpCompileState :=
      { st with nodes := ⟨st.nextId, .negTag .app, 0, WireSem.id⟩ :: st.nodes, nextId := st.nextId + 1 }
    have hst1_n : ∀ nd ∈ st1.nodes, HasAnyLinearFirewall nd.fanWire.h := by
      intro nd hnd; cases hnd with | head => exact hasAnyLinearFirewall_id | tail _ h => exact hn nd h
    have hf := ihf st1 hw hst1_n
    cases hf_eq : compileOpRec X fn st1 with
    | mk fnPlug fnRest =>
      cases fnRest with
      | mk fnEnv st2 =>
        rw [hf_eq] at hf
        rcases hf with ⟨hpf, hw2, hn2⟩
        dsimp only at hpf hw2 hn2 ⊢
        have ha := iha st2 hw2 hn2
        cases ha_eq : compileOpRec X arg st2 with
        | mk argPlug argRest =>
          cases argRest with
          | mk argEnv st3 =>
            rw [ha_eq] at ha
            rcases ha with ⟨hpa, hw3, hn3⟩
            dsimp only at hpa hw3 hn3 ⊢
            cases fnPlug with
            | var k1 =>
              cases argPlug with
              | var k2 => exact ⟨hasAnyLinearFirewall_id, hw3, hn3⟩
              | port ep2 w2 =>
                refine ⟨hasAnyLinearFirewall_id, fun e he => ?_, hn3⟩
                cases he with | head => exact hpa | tail _ h => exact hw3 e h
            | port ep1 w1 =>
              have hw4 : ∀ e ∈ (st3.addWire ep1 (.node st.nextId .p0) w1).wires, HasAnyLinearFirewall e.weight.h := by
                intro e he; cases he with | head => exact hpf | tail _ h => exact hw3 e h
              cases argPlug with
              | var k2 => exact ⟨hasAnyLinearFirewall_id, hw4, hn3⟩
              | port ep2 w2 =>
                refine ⟨hasAnyLinearFirewall_id, fun e he => ?_, hn3⟩
                cases he with | head => exact hpa | tail _ h => exact hw4 e h

/-- **Unconditional Base Case (`theorem_translateOpNet_hasLinearFirewalls`)**:
    EVERY closed UTLC term compiles to an `OpNet` satisfying `OpNetHasLinearFirewalls`. -/
theorem theorem_translateOpNet_hasLinearFirewalls (ct : ClosedTerm) :
    OpNetHasLinearFirewalls (translateOpNet WireSem.genX ct) := by
  have hX : HasAnyLinearFirewall WireSem.genX.h := ⟨0, -1, hasLinearFirewall_genX⟩
  have hcomp := compileOpRec_preserves_fw WireSem.genX hX ct.term ⟨[], [], 0, 1⟩
    (fun _ h => nomatch h) (fun _ h => nomatch h)
  rcases hcomp with ⟨hplug, hw, hn⟩
  unfold translateOpNet; dsimp only
  cases hp : (compileOpRec WireSem.genX ct.term ⟨[], [], 0, 1⟩).1 with
  | var _ => exact ⟨hw, hn⟩
  | port ep w =>
    rw [hp] at hplug
    refine ⟨fun e he => ?_, hn⟩
    cases he with | head => exact hplug | tail _ h => exact hw e h

private theorem contractOneSocketOp_preserves_fw (sid : Nat) (ws : List OpWire)
    (hw : ∀ e ∈ ws, HasAnyLinearFirewall e.weight.h) :
    ∀ e ∈ contractOneSocketOp sid ws, HasAnyLinearFirewall e.weight.h := by
  unfold contractOneSocketOp; dsimp only
  have hrest : ∀ e ∈ ws.filter (fun e => e.src != .sock sid && e.dst != .sock sid),
      HasAnyLinearFirewall e.weight.h := fun e he => hw e (List.mem_filter.mp he).1
  cases hinc : ws.find? (fun e => e.dst == .sock sid) with
  | none => exact hrest
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == .sock sid) with
    | none => exact hrest
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == .sock sid || e2.dst == .sock sid) = true
      · rw [if_pos hloop]; exact hrest
      · rw [if_neg hloop]
        intro e he
        cases he with
        | head =>
          exact hasAnyLinearFirewall_comp
            (hw e1 (mem_of_find?_eq_some hinc).1)
            (hw e2 (mem_of_find?_eq_some hout).1)
        | tail _ h => exact hrest e h

private theorem contractSockets4Op_preserves_fw (ws : List OpWire)
    (hw : ∀ e ∈ ws, HasAnyLinearFirewall e.weight.h) :
    ∀ e ∈ contractSockets4Op ws, HasAnyLinearFirewall e.weight.h :=
  contractOneSocketOp_preserves_fw 3 _
    (contractOneSocketOp_preserves_fw 2 _
      (contractOneSocketOp_preserves_fw 1 _
        (contractOneSocketOp_preserves_fw 0 ws hw)))

private theorem baseWires_preserves_fw (uid vid : Nat) (ws : List OpWire)
    (hw : ∀ e ∈ ws, HasAnyLinearFirewall e.weight.h) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid ws),
      HasAnyLinearFirewall e.weight.h := by
  intro e he
  unfold remapOpWires removeMainOpWire at he
  rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
  exact hw e0 (List.mem_filter.mp he0).1

private theorem baseNodes_preserves_fw (uid vid : Nat) (ns : List OpNode)
    (hn : ∀ nd ∈ ns, HasAnyLinearFirewall nd.fanWire.h) :
    ∀ nd ∈ removeOpNodes uid vid ns, HasAnyLinearFirewall nd.fanWire.h :=
  fun nd hnd => hn nd (List.mem_filter.mp hnd).1

/-- **Headline Theorem 4 (`theorem_stepOpNet_bf_preserves_firewalls` — choice-free)**:
    ALL 9 core S8S10 `OpNet` rules under `betaFreeBridge` (`era`×5, `beta`, `PA`, `LN`,
    `dup_ann`, `dup_comm`) + 4-socket contraction preserve `OpNetHasLinearFirewalls`,
    with `beta` installing a fresh `(0, 1]` unit firewall `HasBFFirewall` and `LN`
    installing a fresh `(0, 1/2]` half-unit firewall! -/
theorem theorem_stepOpNet_bf_preserves_firewalls (net : OpNet) (uid vid : Nat)
    (hfw : OpNetHasLinearFirewalls net) :
    OpNetHasLinearFirewalls (stepOpNetBF net uid vid).1 := by
  unfold stepOpNetBF
  have hst1 : OpNetHasLinearFirewalls (stepOpStage1BF net uid vid).1 := by
    unfold stepOpStage1BF
    cases hu : findOpNode net.nodes uid with
    | none => exact hfw
    | some u =>
      cases hv : findOpNode net.nodes vid with
      | none => exact hfw
      | some v =>
        cases hem : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
        | none => exact hfw
        | some em =>
          have hu_fw : HasAnyLinearFirewall u.fanWire.h := hfw.2 u (mem_of_find?_eq_some hu).1
          have hv_fw : HasAnyLinearFirewall v.fanWire.h := hfw.2 v (mem_of_find?_eq_some hv).1
          have hem_fw : HasAnyLinearFirewall em.weight.h := hfw.1 em (mem_of_find?_eq_some hem).1
          have hbw := baseWires_preserves_fw uid vid net.wires hfw.1
          have hbn := baseNodes_preserves_fw uid vid net.nodes hfw.2
          dsimp only
          cases htu : u.tag with
          | negTag _ => exact hfw
          | posTag pt =>
            cases htv : v.tag with
            | posTag _ => cases pt <;> exact hfw
            | negTag nt =>
              cases pt <;> cases nt <;> dsimp only
              · -- lam, app (`beta` with `betaFreeBridge`!)
                have hB : HasAnyLinearFirewall (WireSem.betaFreeBridge em.weight).h :=
                  ⟨0, -1, (theorem_bfBridge_always_installs_unit_firewall em.weight.h).1⟩
                have hBi : HasAnyLinearFirewall (WireSem.betaFreeBridge em.weight).inv.h :=
                  ⟨1, 1, (theorem_bfBridge_always_installs_unit_firewall em.weight.h).2.2.1⟩
                refine ⟨fun e he => ?_, hbn⟩
                simp only [List.mem_cons] at he
                rcases he with rfl | rfl | h
                · exact hBi
                · exact hB
                · exact hbw e h
              · exact hfw
              · exact hfw
              · -- lam, eraNeg
                refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbw e h
                · simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbn nd h
              · -- lam, dupNeg (`LN`!)
                have hdl : HasAnyLinearFirewall (WireSem.dupLamFan v.fanWire em.weight).h :=
                  ⟨1, 1, (theorem_bfBridge_always_installs_unit_firewall em.weight.h).2.2.2.2 v.fanWire.h⟩
                refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
                  · exact hem_fw
                  · exact hem_fw
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbw e h
                · simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hdl
                  · exact hdl
                  · exact hbn nd h
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · exact hfw
              · -- eraPos, app
                refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbw e h
                · simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbn nd h
              · exact hfw
              · exact hfw
              · -- eraPos, eraNeg
                exact ⟨hbw, hbn⟩
              · -- eraPos, dupNeg
                refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbw e h
                · simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbn nd h
              · -- dupPos, app (`PA`!)
                have hwNew : HasAnyLinearFirewall (WireSem.comp u.fanWire em.weight).h :=
                  hasAnyLinearFirewall_comp hu_fw hem_fw
                refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
                  · exact hem_fw
                  · exact hem_fw
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbw e h
                · simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hwNew
                  · exact hwNew
                  · exact hbn nd h
              · exact hfw
              · exact hfw
              · -- dupPos, eraNeg
                refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                · simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbw e h
                · simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | h
                  · exact hasAnyLinearFirewall_id
                  · exact hasAnyLinearFirewall_id
                  · exact hbn nd h
              · -- dupPos, dupNeg (`dup_ann` vs `dup_comm`!)
                by_cases hann : em.weight.h.fwd u.fanPt = v.fanPt
                · rw [if_pos hann]
                  refine ⟨fun e he => ?_, hbn⟩
                  simp only [List.mem_cons] at he
                  rcases he with rfl | rfl | h
                  · exact hem_fw
                  · exact hem_fw
                  · exact hbw e h
                · rw [if_neg hann]
                  have hwN : HasAnyLinearFirewall (WireSem.comp v.fanWire em.weight.inv).h :=
                    hasAnyLinearFirewall_comp hv_fw (hasAnyLinearFirewall_inv hem_fw)
                  have hwP : HasAnyLinearFirewall (WireSem.comp u.fanWire em.weight).h :=
                    hasAnyLinearFirewall_comp hu_fw hem_fw
                  refine ⟨fun e he => ?_, fun nd hnd => ?_⟩
                  · simp only [List.mem_cons] at he
                    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
                    · exact hasAnyLinearFirewall_id
                    · exact hasAnyLinearFirewall_id
                    · exact hasAnyLinearFirewall_id
                    · exact hasAnyLinearFirewall_id
                    · exact hem_fw
                    · exact hem_fw
                    · exact hem_fw
                    · exact hem_fw
                    · exact hbw e h
                  · simp only [List.mem_cons] at hnd
                    rcases hnd with rfl | rfl | rfl | rfl | h
                    · exact hwN
                    · exact hwN
                    · exact hwP
                    · exact hwP
                    · exact hbn nd h
  exact ⟨contractSockets4Op_preserves_fw _ hst1.1, hst1.2⟩

theorem theorem_runOpSched_bf_preserves_firewalls (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    OpNetHasLinearFirewalls (runOpSchedBF (translateOpNet WireSem.genX ct) sched).1 := by
  suffices h : ∀ (net : OpNet) (sc : List (Nat × Nat)),
      OpNetHasLinearFirewalls net → OpNetHasLinearFirewalls (runOpSchedBF net sc).1 from
    h _ sched (theorem_translateOpNet_hasLinearFirewalls ct)
  intro net sc
  induction sc generalizing net with
  | nil => intro h; exact h
  | cons p rest ih =>
    intro h
    exact ih (stepOpNetBF net p.1 p.2).1 (theorem_stepOpNet_bf_preserves_firewalls net p.1 p.2 h)

/-- Combining `0`-`COMM` fan floor (`HasFanFloor net`) with `theorem_bf_unwrapping_exact_characterization`:
    NO fan node with `1 ≤ fanPt` can unwrap `(betaFreeBridge w).inv` into `w`'s `(0, 1)` interior! -/
theorem theorem_zeroComm_floor_blocks_bf_unwrap (net : OpNet) (hfl : HasFanFloor net)
    (w : PosHomeo) (hw : FixesGeOne w) :
    (∀ nd ∈ net.nodes, isFanTag nd.tag →
      (PosHomeo.comp nd.fanWire.h (betaFreeBridge w).inv).fwd PosRat.one =
      (PosHomeo.comp nd.fanWire.h genx).fwd PosRat.one) ∧
    (∀ e : SpineBFExpr,
      (e.eval w).fwd PosRat.one = (e.eval PosHomeo.id).fwd PosRat.one ∧
      DyadicSpine ((e.eval w).fwd PosRat.one)) := by
  refine ⟨fun nd hmem hfan =>
    (theorem_bf_unwrapping_exact_characterization w hw).2.2.2.1 nd.fanWire.h (hfl nd hmem hfan),
    fun e => spineBFExpr_invariant_to_w e w hw PosRat.one (Or.inl ⟨0, rfl⟩)⟩

-- =============================================================================
-- SECTION 3: Constructive Dyadic Range-Table Theory, `BF` Shielding of `ExpRocket`,
--            & Exact Pillar-1 `(x_0 ; X_1)^M` Staircase Analysis (100% Choice-Free)
-- =============================================================================

section ConstructivePigeonhole

variable {α : Type}

def removeAll [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then removeAll a xs else x :: removeAll a xs

theorem mem_removeAll [DecidableEq α] {a x : α} {xs : List α} :
    x ∈ removeAll a xs ↔ x ∈ xs ∧ x ≠ a := by
  induction xs with
  | nil => simp [removeAll]
  | cons y ys ih =>
    unfold removeAll
    by_cases hya : y = a
    · simp only [hya, ite_true, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact False.elim (h2 h)
        | inr h => exact ⟨h, h2⟩
    · simp only [hya, ite_false, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => subst h; exact ⟨Or.inl rfl, hya⟩
        | inr h => exact ⟨Or.inr h.1, h.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ⟨h, h2⟩

theorem length_removeAll_le [DecidableEq α] (a : α) (xs : List α) :
    (removeAll a xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [removeAll]
  | cons y ys ih =>
    unfold removeAll
    by_cases h : y = a
    · simp only [h, ite_true, List.length_cons]; omega
    · simp only [h, ite_false, List.length_cons]; omega

theorem length_removeAll_lt_of_mem [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    (removeAll a xs).length < xs.length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold removeAll
    cases h with
    | head =>
      simp only [ite_true, List.length_cons]
      have hle := length_removeAll_le a ys
      omega
    | tail _ hmem =>
      by_cases hya : y = a
      · simp only [hya, ite_true, List.length_cons]
        have hle := length_removeAll_le a ys
        omega
      · simp only [hya, ite_false, List.length_cons]
        have hlt := ih hmem
        omega

/-- Constructive choice-free pigeonhole principle:
    if `f` maps `0, 1, ..., m - 1` injectively into `xs`, then `m ≤ xs.length`. -/
theorem length_ge_of_inj_into [DecidableEq α] :
    ∀ (m : Nat) (xs : List α) (f : Nat → α),
      (∀ i, i < m → f i ∈ xs) →
      (∀ i j, i < m → j < m → i ≠ j → f i ≠ f j) →
      m ≤ xs.length
  | 0, _, _, _, _ => Nat.zero_le _
  | m + 1, xs, f, hmem, hinj => by
    have hm_in : f m ∈ xs := hmem m (Nat.lt_succ_self m)
    have hlt : (removeAll (f m) xs).length < xs.length := length_removeAll_lt_of_mem hm_in
    have hsub : m ≤ (removeAll (f m) xs).length :=
      length_ge_of_inj_into m (removeAll (f m) xs) f
        (fun i hi =>
          mem_removeAll.mpr ⟨hmem i (Nat.lt_succ_of_lt hi),
            hinj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) (by omega)⟩)
        (fun i j hi hj hne => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hne)
    omega

end ConstructivePigeonhole

-- Exact signed dyadic rationals `num / 2^exp`
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

def eqb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))

def leb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))

def ltb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))

theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by
  unfold eqb Eqv; exact decide_eq_true_iff

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb Le; exact decide_eq_true_iff

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb Lt; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]

theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by
  unfold ltb Le; rw [decide_eq_false_iff_not, Int.not_lt]

theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem int_ofNat_pow2 (k : Nat) : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by
  induction k with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl

theorem zero_lt_unitPow (n : Nat) : Lt zero ⟨1, n⟩ := by
  unfold Lt zero; dsimp only; simp

theorem unitPow_le_unitPow {a b : Nat} (h : a ≤ b) : Le ⟨1, b⟩ ⟨1, a⟩ := by
  unfold Le; dsimp only
  have hsub : b = a + (b - a) := by omega
  rw [hsub, Int.pow_add, Int.one_mul, Int.one_mul]
  have hp1 := pow2_pos_int a
  have h1 : (1 : Int) ≤ (2 ^ (b - a) : Int) := by have := pow2_pos_int (b - a); omega
  simpa [Int.mul_one] using Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hp1)

theorem unitPow_lt_succ (n : Nat) : Lt ⟨1, n + 1⟩ ⟨1, n⟩ := by
  unfold Lt; dsimp only; rw [Int.pow_succ]; have := pow2_pos_int n; omega

theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl _ => omega
  | inr _ => omega

theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega

theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega

theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := by rw [h1]
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by rw [h2]
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega

theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ ≤ b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := h1'
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ ≤ c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := h2'
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega

theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega

theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem not_eqv_of_lt {a b : Dyad} (h : Lt a b) : ¬ Eqv a b := by unfold Lt at h; unfold Eqv; omega

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩

def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k => ⟨a.num * (2 ^ k : Int), a.exp⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  simp only [Eqv, add] at ha hb ⊢
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  simp only [Eqv, sub] at ha hb ⊢
  rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]

theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by
  unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]

theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc]; congr 1
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, Int.add_assoc]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]

theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp

theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.sub_add_cancel]; simp only [Int.mul_assoc]; congr 1
  rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]

theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.add_sub_cancel]; simp only [Int.mul_assoc]; congr 1
  rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]

theorem sub_add_cancel_right (a b c : Dyad) : Eqv (sub (add a c) (add b c)) (sub a b) := by
  have h1 := add_sub_cancel (add a c) (add b c)
  have h2 : Eqv (add (sub a b) (add b c)) (add a c) :=
    eqv_trans (eqv_symm (add_assoc (sub a b) b c)) (add_congr (add_sub_cancel a b) (eqv_refl c))
  have h3 := sub_congr (eqv_trans h1 (eqv_symm h2)) (eqv_refl (add b c))
  exact eqv_trans (eqv_symm (sub_add_cancel _ (add b c))) (eqv_trans h3 (sub_add_cancel (sub a b) (add b c)))

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  simp only [Eqv, dbl] at h ⊢; rw [Int.mul_assoc, Int.mul_assoc, h]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by
  unfold Eqv addOne add one; dsimp only; simp

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_comm (2 : Int) a.num, Int.mul_assoc, Int.mul_comm (2 : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; rw [Int.add_sub_cancel]

theorem half_add_half (a b : Dyad) : Eqv (half (add a b)) (add (half a) (half b)) := by
  unfold Eqv half add; dsimp only
  have hexp : a.exp + 1 + (b.exp + 1) = (a.exp + b.exp + 1) + 1 := by omega
  rw [hexp, Int.pow_succ, Int.mul_comm (2 ^ (a.exp + b.exp + 1) : Int) 2, ← Int.mul_assoc]
  congr 1; rw [Int.add_mul, Int.pow_succ, Int.pow_succ]; simp only [Int.mul_assoc]

theorem half_sub_half (a b : Dyad) : Eqv (half (sub a b)) (sub (half a) (half b)) := by
  unfold Eqv half sub; dsimp only
  have hexp : a.exp + 1 + (b.exp + 1) = (a.exp + b.exp + 1) + 1 := by omega
  rw [hexp, Int.pow_succ, Int.mul_comm (2 ^ (a.exp + b.exp + 1) : Int) 2, ← Int.mul_assoc]
  congr 1; rw [Int.sub_mul, Int.pow_succ, Int.pow_succ]; simp only [Int.mul_assoc]

theorem scale2_congr {a b : Dyad} (s : Int) (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [scale2, Eqv] at h ⊢
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, h]
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    simp only [scale2, Eqv] at h ⊢
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]; simp only [← Int.mul_assoc]; rw [h]

theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold scale2 Eqv; dsimp only; simp
theorem scale2_neg_one (a : Dyad) : Eqv (scale2 a (-1)) (half a) := by unfold scale2 half Eqv; dsimp only; rfl

theorem scale2_add_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 add Eqv; dsimp only; congr 1; rw [Int.add_mul]; congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    unfold scale2 add Eqv; dsimp only
    have hexp : a.exp + k + 1 + (b.exp + k + 1) = (k + 1) + (a.exp + b.exp + k + 1) := by omega
    rw [hexp, Int.pow_add, ← Int.mul_assoc]; congr 1
    rw [Int.add_mul, Nat.add_assoc b.exp k 1, Nat.add_assoc a.exp k 1, Int.pow_add, Int.pow_add]
    simp only [Int.mul_assoc]; rw [← Int.pow_add (2 : Int) k 1, Int.pow_add (2 : Int) a.exp (k + 1)]

theorem scale2_sub_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 sub Eqv; dsimp only; congr 1; rw [Int.sub_mul]; congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    unfold scale2 sub Eqv; dsimp only
    have hexp : a.exp + k + 1 + (b.exp + k + 1) = (k + 1) + (a.exp + b.exp + k + 1) := by omega
    rw [hexp, Int.pow_add, ← Int.mul_assoc]; congr 1
    rw [Int.sub_mul, Nat.add_assoc b.exp k 1, Nat.add_assoc a.exp k 1, Int.pow_add, Int.pow_add]
    simp only [Int.mul_assoc]; rw [← Int.pow_add (2 : Int) k 1, Int.pow_add (2 : Int) a.exp (k + 1)]

theorem scale2_scale2_nat_neg (a : Dyad) (p q : Nat) :
    Eqv (scale2 (scale2 a (p : Int)) (-(q : Int))) (scale2 a ((p : Int) - (q : Int))) := by
  cases q with
  | zero =>
    change Eqv (scale2 (scale2 a (p : Int)) 0) (scale2 a ((p : Int) - 0))
    rw [Int.sub_zero]; exact scale2_zero _
  | succ q' =>
    have hneg : -((q' + 1 : Nat) : Int) = Int.negSucc q' := rfl
    rw [hneg]
    by_cases hle : q' + 1 ≤ p
    · have hsub' : (p : Int) - ((q' + 1 : Nat) : Int) = Int.ofNat (p - (q' + 1)) := by
        change (p : Int) - ((q' + 1 : Nat) : Int) = ((p - (q' + 1) : Nat) : Int); omega
      rw [hsub']; unfold scale2 Eqv; dsimp only
      have hp : p = (p - (q' + 1)) + (q' + 1) := by omega
      have hexp : a.exp + q' + 1 = a.exp + (q' + 1) := by omega
      rw [hexp]; conv => lhs; rw [hp, Int.pow_add]
      rw [Int.pow_add]; simp only [Int.mul_assoc]; congr 1; congr 1
      rw [← Int.mul_assoc (2 ^ q' : Int), ← Int.pow_add (2 : Int) q' 1, Int.mul_comm, ← Int.pow_add]
    · have hsub' : (p : Int) - ((q' + 1 : Nat) : Int) = Int.negSucc (q' - p) := by omega
      rw [hsub']; unfold scale2 Eqv; dsimp only
      have hexp1 : a.exp + (q' - p) + 1 = a.exp + (q' - p + 1) := by omega
      have hexp2 : a.exp + q' + 1 = a.exp + (p + (q' - p + 1)) := by omega
      rw [hexp1, hexp2, Int.pow_add, Int.pow_add, Int.pow_add]; simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_left_comm (2 ^ p : Int), ← Int.pow_add (2 : Int) (q' - p) 1, ← Int.pow_add]

theorem scale2_neg_nat_shift (a : Dyad) (n : Nat) :
    Eqv (scale2 a (-(n : Int))) ⟨a.num, a.exp + n⟩ := by
  cases n with
  | zero =>
    change Eqv (scale2 a 0) ⟨a.num, a.exp + 0⟩; rw [Nat.add_zero]; exact scale2_zero a
  | succ k =>
    have hneg : -((k + 1 : Nat) : Int) = Int.negSucc k := rfl; rw [hneg]; unfold scale2 Eqv; dsimp only; rfl

theorem half_scale2_neg_nat (a : Dyad) (n : Nat) :
    Eqv (half (scale2 a (-(n : Int)))) (scale2 a (-((n + 1 : Nat) : Int))) := by
  have h1 := half_congr (scale2_neg_nat_shift a n)
  have h2 := scale2_neg_nat_shift a (n + 1)
  have h3 : Eqv (half ⟨a.num, a.exp + n⟩) ⟨a.num, a.exp + (n + 1)⟩ := by
    unfold Eqv half; dsimp only; rw [Nat.add_assoc]
  exact eqv_trans h1 (eqv_trans h3 (eqv_symm h2))

theorem dbl_scale2_nat (a : Dyad) (n : Nat) :
    Eqv (dbl (scale2 a (n : Int))) (scale2 a ((n + 1 : Nat) : Int)) := by
  unfold Eqv dbl scale2; dsimp only
  rw [Int.pow_succ, Int.mul_comm (2 : Int) (a.num * (2 ^ n : Int)), Int.mul_assoc a.num (2 ^ n : Int) 2]

theorem add_le_add_left {a b : Dyad} (c : Dyad) (h : Le a b) : Le (add c a) (add c b) := by
  simp only [Le, add] at h ⊢; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have heq : c.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
             c.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1
    rw [Int.mul_left_comm (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int), Int.mul_comm (2 ^ a.exp : Int)]
  have hp : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) := Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
  have l1 : a.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
            a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
  have l2 : b.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) =
            b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
  omega

theorem add_lt_add_left {a b : Dyad} (c : Dyad) (h : Lt a b) : Lt (add c a) (add c b) := by
  simp only [Lt, add] at h ⊢; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have heq : c.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
             c.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1
    rw [Int.mul_left_comm (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int), Int.mul_comm (2 ^ a.exp : Int)]
  have hp : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) := Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  have h' := Int.mul_lt_mul_of_pos_right h hp
  have l1 : a.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) =
            a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
  have l2 : b.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ a.exp : Int)) =
            b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ c.exp : Int)]
  omega

theorem half_lt_half {a b : Dyad} (h : Lt a b) : Lt (half a) (half b) := by
  simp only [Lt, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right h (by decide)

theorem half_le_half {a b : Dyad} (h : Le a b) : Le (half a) (half b) := by
  simp only [Le, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right h (by decide)

theorem scale2_lt_scale2 {a b : Dyad} (s : Int) (h : Lt a b) : Lt (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [scale2, Lt] at h ⊢
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    rw [Int.mul_assoc b.num, Int.mul_comm (2 ^ k : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)
  | negSucc k =>
    simp only [scale2, Lt] at h ⊢
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]; simp only [← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)) (by decide)

theorem scale2_le_scale2 {a b : Dyad} (s : Int) (h : Le a b) : Le (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [scale2, Le] at h ⊢
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    rw [Int.mul_assoc b.num, Int.mul_comm (2 ^ k : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))
  | negSucc k =>
    simp only [scale2, Le] at h ⊢
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]; simp only [← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))) (by decide)

theorem add_same_exp (a b : Int) (e : Nat) : Eqv (add ⟨a, e⟩ ⟨b, e⟩) ⟨a + b, e⟩ := by
  unfold Eqv add; dsimp only; rw [Int.pow_add, ← Int.add_mul, Int.mul_assoc]

theorem sub_same_exp (a b : Int) (e : Nat) : Eqv (sub ⟨a, e⟩ ⟨b, e⟩) ⟨a - b, e⟩ := by
  unfold Eqv sub; dsimp only; rw [Int.pow_add, ← Int.sub_mul, Int.mul_assoc]

/-- General strict monotonicity of `scale2 a s` in exponent `s` for positive `a`,
    yielding universal slope uniqueness `scale2 a s1 ≈ scale2 a s2 → s1 = s2`! -/
theorem scale2_lt_succ {a : Dyad} (ha : 0 < a.num) (s : Int) :
    Lt (scale2 a s) (scale2 a (s + 1)) := by
  have hp := pow2_pos_int a.exp
  cases s with
  | ofNat n =>
    have hsucc : (Int.ofNat n) + 1 = Int.ofNat (n + 1) := rfl
    rw [hsucc]; unfold scale2 Lt; dsimp only
    rw [Int.pow_succ]
    have h1 : a.num * (2 ^ n : Int) < a.num * ((2 ^ n : Int) * 2) := by
      have hpn := pow2_pos_int n
      have h2 : (2 ^ n : Int) < (2 ^ n : Int) * 2 := by omega
      exact Int.mul_lt_mul_of_pos_left h2 ha
    exact Int.mul_lt_mul_of_pos_right h1 hp
  | negSucc n =>
    cases n with
    | zero =>
      have hsucc : (Int.negSucc 0) + 1 = Int.ofNat 0 := rfl
      rw [hsucc]; unfold scale2 Lt; dsimp only
      rw [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.pow_succ]
      have h1 : (2 ^ a.exp : Int) < (2 ^ a.exp : Int) * 2 := by omega
      exact Int.mul_lt_mul_of_pos_left h1 ha
    | succ m =>
      have hsucc : (Int.negSucc (m + 1)) + 1 = Int.negSucc m := by omega
      rw [hsucc]; unfold scale2 Lt; dsimp only
      have hexp : a.exp + (m + 1) + 1 = (a.exp + m + 1) + 1 := by omega
      rw [hexp, Int.pow_succ]
      have hpm := pow2_pos_int (a.exp + m + 1)
      exact Int.mul_lt_mul_of_pos_left (by omega : (2 ^ (a.exp + m + 1) : Int) < (2 ^ (a.exp + m + 1) : Int) * 2) ha

theorem scale2_lt_of_lt_exp {a : Dyad} (ha : 0 < a.num) {s1 s2 : Int} (h : s1 < s2) :
    Lt (scale2 a s1) (scale2 a s2) := by
  suffices aux : ∀ (d : Nat) (s : Int), Lt (scale2 a s) (scale2 a (s + (d + 1 : Nat))) by
    have hd : s2 = s1 + (((s2 - s1 - 1).toNat + 1 : Nat) : Int) := by omega
    rw [hd]; exact aux (s2 - s1 - 1).toNat s1
  intro d
  induction d with
  | zero => intro s; exact scale2_lt_succ ha s
  | succ m ih =>
    intro s
    have h1 := ih s
    have h2 := scale2_lt_succ ha (s + (m + 1 : Nat))
    have heq : s + (m + 1 : Nat) + 1 = s + (m + 1 + 1 : Nat) := by omega
    rw [heq] at h2
    exact lt_trans h1 h2

theorem scale2_inj_slope {a : Dyad} (ha : 0 < a.num) {s1 s2 : Int}
    (h : Eqv (scale2 a s1) (scale2 a s2)) : s1 = s2 := by
  by_cases heq : s1 = s2
  · exact heq
  · cases Int.lt_or_gt_of_ne heq with
    | inl hlt => exact False.elim (not_eqv_of_lt (scale2_lt_of_lt_exp ha hlt) h)
    | inr hgt => exact False.elim (not_eqv_of_lt (scale2_lt_of_lt_exp ha hgt) (eqv_symm h))

theorem scale2_unit_eqv_shift {e d : Nat} {s : Int}
    (h : Eqv (scale2 ⟨1, e⟩ s) ⟨1, e + d⟩) : s = -(d : Int) :=
  scale2_inj_slope (a := ⟨1, e⟩) Int.zero_lt_one (eqv_trans h (eqv_symm (scale2_neg_nat_shift ⟨1, e⟩ d)))

end Dyad

-- =============================================================================
-- Dyadic Thompson-`F` Homeomorphisms, `MergedBitPiece`, & `BridgeFSLP`
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

namespace DyadHomeo

def id : DyadHomeo where
  fwd x := x
  congr h := h

def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)

def iter (h : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iter h n) h

def genx : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.one with
    | true => exact Dyad.dbl_congr hxy
    | false => exact Dyad.addOne_congr hxy

def genX : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.two = Dyad.leb y Dyad.two := by
      cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.two with
    | true => exact Dyad.half_congr hxy
    | false => exact Dyad.subOne_congr hxy

def lift (h : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (h.fwd (Dyad.subOne x))
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.one with
    | true => exact hxy
    | false => exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))

def betaFreeBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX
def nativeBetaBridge (w : DyadHomeo) : DyadHomeo := comp genX w
def genFc : DyadHomeo := comp (comp (comp genx genx) (lift genX)) genX

theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift h).fwd x) x := by
  unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _

theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _

theorem betaFreeBridge_of_le_one (w : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((betaFreeBridge w).fwd x) (Dyad.half x) := by
  unfold betaFreeBridge comp; dsimp only
  have h1 := lift_of_le_one w hx
  have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (genX.congr h1) (genX_of_le_two hx2)

theorem nativeBetaBridge_of_le_two (w : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.two) :
    Dyad.Eqv ((nativeBetaBridge w).fwd x) (w.fwd (Dyad.half x)) := by
  unfold nativeBetaBridge comp; dsimp only
  exact w.congr (genX_of_le_two hx)

theorem genFc_piece1 {x : Dyad} (h : Dyad.Le x ⟨1, 2⟩) : Dyad.Eqv (genFc.fwd x) (Dyad.dbl x) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans h (by unfold Dyad.Le Dyad.one; decide)
  have h1 := genx_of_le_one hx1
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_le_one h2x1)
  have h4x1 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h ⊢; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_le_one genX h4x1)
  have h4x2 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.two := Dyad.le_trans h4x1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (Dyad.eqv_trans (genX.congr h3) (genX_of_le_two h4x2)) (Dyad.half_dbl (Dyad.dbl x))

theorem genFc_piece2 {x : Dyad} (hlo : Dyad.Lt ⟨1, 2⟩ x) (hhi : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv (genFc.fwd x) (Dyad.add x ⟨1, 2⟩) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; decide)
  have h1 := genx_of_le_one hx1
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hhi ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_le_one h2x1)
  have h4x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl (Dyad.dbl x)) := by simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have h4x_le2 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.two := by simp only [Dyad.Le, Dyad.dbl, Dyad.two] at hhi ⊢; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_gt_one genX h4x_gt1)
  have hs_le2 : Dyad.Le (Dyad.subOne (Dyad.dbl (Dyad.dbl x))) Dyad.two := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.two] at h4x_le2 ⊢; omega
  have h3' := Dyad.eqv_trans h3 (Dyad.addOne_congr (genX_of_le_two hs_le2))
  have hmid_le2 : Dyad.Le (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.dbl (Dyad.dbl x))))) Dyad.two := by
    simp only [Dyad.Le, Dyad.addOne, Dyad.half, Dyad.subOne, Dyad.dbl, Dyad.two] at hhi ⊢
    rw [Int.pow_succ]; omega
  refine Dyad.eqv_trans (Dyad.eqv_trans (genX.congr h3') (genX_of_le_two hmid_le2)) ?_
  unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.subOne Dyad.dbl Dyad.add; dsimp only
  have hexp : x.exp + 1 + 1 = x.exp + 2 := by omega
  rw [hexp]; congr 1; rw [Int.pow_succ]; have h4' : (2 ^ 2 : Int) = 4 := rfl; rw [h4']; omega

theorem genFc_piece3 {x : Dyad} (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Eqv (genFc.fwd x) (Dyad.add (Dyad.half x) ⟨1, 1⟩) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have h1 := genx_of_le_one hhi
  have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_gt_one h2x_gt1)
  have h2xp1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.dbl x)) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.dbl, Dyad.one] at h2x_gt1 ⊢; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_gt_one genX h2xp1_gt1)
  have hsub_le2 : Dyad.Le (Dyad.subOne (Dyad.addOne (Dyad.dbl x))) Dyad.two := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.addOne, Dyad.dbl, Dyad.one, Dyad.two] at hhi ⊢; omega
  have h3' := Dyad.eqv_trans h3 (Dyad.addOne_congr (genX_of_le_two hsub_le2))
  have hmid_le2 : Dyad.Le (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.addOne (Dyad.dbl x))))) Dyad.two := by
    simp only [Dyad.Le, Dyad.addOne, Dyad.half, Dyad.subOne, Dyad.dbl, Dyad.one, Dyad.two] at hhi ⊢
    rw [Int.pow_succ]; omega
  refine Dyad.eqv_trans (Dyad.eqv_trans (genX.congr h3') (genX_of_le_two hmid_le2)) ?_
  unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.subOne Dyad.dbl Dyad.add; dsimp only; congr 1
  rw [Int.pow_succ]; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2']; omega

theorem genFc_piece4 {x : Dyad} (hlo : Dyad.Lt Dyad.one x) : Dyad.Eqv (genFc.fwd x) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  have h1 := genx_of_gt_one hlo
  have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans (genx.congr h1) (genx_of_gt_one hx1_gt1)
  have hx2_gt1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.addOne x)) := by
    simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hx1_gt1 ⊢; have := Dyad.pow2_pos_int x.exp; omega
  have h3 := Dyad.eqv_trans ((lift genX).congr h2) (lift_of_gt_one genX hx2_gt1)
  have hsub_gt2 : Dyad.Lt Dyad.two (Dyad.subOne (Dyad.addOne (Dyad.addOne x))) := by
    simp only [Dyad.Lt, Dyad.subOne, Dyad.addOne, Dyad.one, Dyad.two] at hlo ⊢; omega
  have h3' := Dyad.eqv_trans h3 (Dyad.addOne_congr (genX_of_gt_two hsub_gt2))
  have hmid_gt2 : Dyad.Lt Dyad.two (Dyad.addOne (Dyad.subOne (Dyad.subOne (Dyad.addOne (Dyad.addOne x))))) := by
    simp only [Dyad.Lt, Dyad.subOne, Dyad.addOne, Dyad.one, Dyad.two] at hlo ⊢; omega
  refine Dyad.eqv_trans (Dyad.eqv_trans (genX.congr h3') (genX_of_gt_two hmid_gt2)) ?_
  simp only [Dyad.Eqv, Dyad.subOne, Dyad.addOne]; congr 1; omega

end DyadHomeo

/-- Coalesced dyadic-interval piece representing `x ↦ 2^slope * x + offset` on `(lo, hi]`. -/
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr

namespace MergedBitPiece

def InDom (pc : MergedBitPiece) (x : Dyad) : Prop :=
  Dyad.Lt pc.lo x ∧ match pc.hi with | none => True | some u => Dyad.Le x u

def inDomBool (pc : MergedBitPiece) (x : Dyad) : Bool :=
  Dyad.ltb pc.lo x && match pc.hi with | none => true | some u => Dyad.leb x u

theorem inDomBool_true_iff (pc : MergedBitPiece) (x : Dyad) :
    pc.inDomBool x = true ↔ pc.InDom x := by
  unfold inDomBool InDom; rw [Bool.and_eq_true, Dyad.ltb_true_iff]
  cases pc.hi with | none => simp | some u => simp [Dyad.leb_true_iff]

def apply (pc : MergedBitPiece) (x : Dyad) : Dyad :=
  Dyad.add (Dyad.scale2 x pc.slope) pc.offset

def applyOpt (pc : MergedBitPiece) (x : Dyad) : Option Dyad :=
  if pc.inDomBool x then some (pc.apply x) else none

def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)

end MergedBitPiece

def evalMergedTable : List MergedBitPiece → Dyad → Option Dyad
  | [], _ => none
  | pc :: rest, x => match pc.applyOpt x with | some y => some y | none => evalMergedTable rest x

def TableSound (tbl : List MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ pc ∈ tbl, pc.Sound h

theorem mergedBitPiece_diff_eqv (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply x)) (Dyad.scale2 (Dyad.sub y x) pc.slope) := by
  unfold MergedBitPiece.apply
  exact Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ pc.offset) (Dyad.eqv_symm (Dyad.scale2_sub_dyad y x pc.slope))

theorem mergedBitPiece_inDom_between {pc : MergedBitPiece} {a b c : Dyad}
    (ha : pc.InDom a) (hc : pc.InDom c) (h1 : Dyad.Lt a b) (h2 : Dyad.Le b c) :
    pc.InDom b := by
  refine ⟨Dyad.lt_trans ha.1 h1, ?_⟩
  cases hhi : pc.hi with
  | none => trivial
  | some u =>
    have hcu : Dyad.Le c u := by have h := hc.2; rw [hhi] at h; exact h
    exact Dyad.le_trans h2 hcu

def findCoveringPiece : List MergedBitPiece → Dyad → Option MergedBitPiece
  | [], _ => none
  | pc :: rest, x => if pc.inDomBool x then some pc else findCoveringPiece rest x

def pickPiece (tbl : List MergedBitPiece) (x : Dyad) : MergedBitPiece :=
  (findCoveringPiece tbl x).getD ⟨Dyad.zero, none, 0, Dyad.zero⟩

theorem findCoveringPiece_some_of_eval {tbl : List MergedBitPiece} {x : Dyad}
    (he : (evalMergedTable tbl x).isSome = true) :
    ∃ pc, findCoveringPiece tbl x = some pc ∧ pc ∈ tbl ∧ pc.InDom x := by
  induction tbl with
  | nil => simp [evalMergedTable] at he
  | cons pc rest ih =>
    unfold evalMergedTable MergedBitPiece.applyOpt at he
    unfold findCoveringPiece
    cases hb : pc.inDomBool x with
    | true => exact ⟨pc, rfl, List.mem_cons_self, (pc.inDomBool_true_iff x).mp hb⟩
    | false =>
      rw [hb] at he; rcases ih he with ⟨q, hfq, hqm, hqd⟩
      exact ⟨q, hfq, List.mem_cons_of_mem pc hqm, hqd⟩

theorem pickPiece_spec {tbl : List MergedBitPiece} {x : Dyad}
    (he : (evalMergedTable tbl x).isSome = true) :
    pickPiece tbl x ∈ tbl ∧ (pickPiece tbl x).InDom x := by
  rcases findCoveringPiece_some_of_eval he with ⟨pc, hfp, hmem, hdom⟩
  unfold pickPiece; rw [hfp]; exact ⟨hmem, hdom⟩

inductive BridgeFSLPGate where
  | id
  | genx
  | genX
  | genFc
  | lift (g : Nat)
  | cat (u v : Nat)
  | bfBridge (g : Nat)
  | nbBridge (g : Nat)
  deriving DecidableEq, Repr

def evalBridgeFSLPAux (S : List BridgeFSLPGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, gid =>
    match S.getD gid .id with
    | .id => DyadHomeo.id
    | .genx => DyadHomeo.genx
    | .genX => DyadHomeo.genX
    | .genFc => DyadHomeo.genFc
    | .lift g => if g < gid then DyadHomeo.lift (evalBridgeFSLPAux S fuel g) else DyadHomeo.id
    | .cat u v =>
      if u < gid ∧ v < gid then
        DyadHomeo.comp (evalBridgeFSLPAux S fuel u) (evalBridgeFSLPAux S fuel v)
      else DyadHomeo.id
    | .bfBridge g => if g < gid then DyadHomeo.betaFreeBridge (evalBridgeFSLPAux S fuel g) else DyadHomeo.id
    | .nbBridge g => if g < gid then DyadHomeo.nativeBetaBridge (evalBridgeFSLPAux S fuel g) else DyadHomeo.id

def evalBridgeFSLP (S : List BridgeFSLPGate) (gid : Nat) : DyadHomeo :=
  evalBridgeFSLPAux S (gid + 1) gid

theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem evalBridgeFSLPAux_prefix_irrel (S1 S2 : List BridgeFSLPGate) (fuel gid : Nat)
    (hg : gid < S1.length) :
    evalBridgeFSLPAux (S1 ++ S2) fuel gid = evalBridgeFSLPAux S1 fuel gid := by
  induction fuel generalizing gid with
  | zero => rfl
  | succ f ih =>
    unfold evalBridgeFSLPAux; rw [getD_append_left S1 S2 gid .id hg]
    cases S1.getD gid .id with
    | id | genx | genX | genFc => rfl
    | lift g =>
      dsimp only; by_cases hlt : g < gid
      · rw [if_pos hlt, if_pos hlt, ih g (Nat.lt_trans hlt hg)]
      · rw [if_neg hlt, if_neg hlt]
    | cat u v =>
      dsimp only; by_cases hlt : u < gid ∧ v < gid
      · rw [if_pos hlt, if_pos hlt, ih u (Nat.lt_trans hlt.1 hg), ih v (Nat.lt_trans hlt.2 hg)]
      · rw [if_neg hlt, if_neg hlt]
    | bfBridge g =>
      dsimp only; by_cases hlt : g < gid
      · rw [if_pos hlt, if_pos hlt, ih g (Nat.lt_trans hlt hg)]
      · rw [if_neg hlt, if_neg hlt]
    | nbBridge g =>
      dsimp only; by_cases hlt : g < gid
      · rw [if_pos hlt, if_pos hlt, ih g (Nat.lt_trans hlt hg)]
      · rw [if_neg hlt, if_neg hlt]

theorem evalBridgeFSLPAux_fuel_irrel (S : List BridgeFSLPGate) :
    ∀ (gid f1 f2 : Nat), gid < f1 → gid < f2 →
      evalBridgeFSLPAux S f1 gid = evalBridgeFSLPAux S f2 gid := by
  intro gid
  induction gid using Nat.strongRecOn with
  | ind n ih =>
    intro f1 f2 h1 h2
    cases f1 with | zero => exact False.elim (Nat.not_lt_zero n h1) | succ k1 =>
    cases f2 with | zero => exact False.elim (Nat.not_lt_zero n h2) | succ k2 =>
    unfold evalBridgeFSLPAux
    cases S.getD n .id with
    | id | genx | genX | genFc => rfl
    | lift g =>
      dsimp only; by_cases hlt : g < n
      · rw [if_pos hlt, if_pos hlt, ih g hlt k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]
    | cat u v =>
      dsimp only; by_cases hlt : u < n ∧ v < n
      · rw [if_pos hlt, if_pos hlt, ih u hlt.1 k1 k2 (by omega) (by omega), ih v hlt.2 k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]
    | bfBridge g =>
      dsimp only; by_cases hlt : g < n
      · rw [if_pos hlt, if_pos hlt, ih g hlt k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]
    | nbBridge g =>
      dsimp only; by_cases hlt : g < n
      · rw [if_pos hlt, if_pos hlt, ih g hlt k1 k2 (by omega) (by omega)]
      · rw [if_neg hlt, if_neg hlt]

def HomeoEqv (u v : DyadHomeo) : Prop := ∀ x : Dyad, Dyad.Eqv (u.fwd x) (v.fwd x)

theorem homeoEqv_refl (u : DyadHomeo) : HomeoEqv u u := fun _ => Dyad.eqv_refl _
theorem homeoEqv_symm {u v : DyadHomeo} (h : HomeoEqv u v) : HomeoEqv v u := fun x => Dyad.eqv_symm (h x)
theorem homeoEqv_trans {u v w : DyadHomeo} (h1 : HomeoEqv u v) (h2 : HomeoEqv v w) : HomeoEqv u w :=
  fun x => Dyad.eqv_trans (h1 x) (h2 x)
theorem homeoEqv_comp {u1 u2 v1 v2 : DyadHomeo} (hu : HomeoEqv u1 u2) (hv : HomeoEqv v1 v2) :
    HomeoEqv (DyadHomeo.comp u1 v1) (DyadHomeo.comp u2 v2) :=
  fun x => Dyad.eqv_trans (v1.congr (hu x)) (hv (u2.fwd x))
theorem homeoEqv_comp_assoc (a b c : DyadHomeo) :
    HomeoEqv (DyadHomeo.comp (DyadHomeo.comp a b) c) (DyadHomeo.comp a (DyadHomeo.comp b c)) :=
  fun x => Dyad.eqv_refl (c.fwd (b.fwd (a.fwd x)))
theorem homeoEqv_lift {u v : DyadHomeo} (h : HomeoEqv u v) :
    HomeoEqv (DyadHomeo.lift u) (DyadHomeo.lift v) := by
  intro x; unfold DyadHomeo.lift; dsimp only
  cases Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false => exact Dyad.addOne_congr (h (Dyad.subOne x))
theorem homeoEqv_bfBridge {u v : DyadHomeo} (h : HomeoEqv u v) :
    HomeoEqv (DyadHomeo.betaFreeBridge u) (DyadHomeo.betaFreeBridge v) :=
  homeoEqv_comp (homeoEqv_lift h) (homeoEqv_refl _)
theorem homeoEqv_nbBridge {u v : DyadHomeo} (h : HomeoEqv u v) :
    HomeoEqv (DyadHomeo.nativeBetaBridge u) (DyadHomeo.nativeBetaBridge v) :=
  homeoEqv_comp (homeoEqv_refl _) h
theorem homeoEqv_iter {u v : DyadHomeo} (h : HomeoEqv u v) (n : Nat) :
    HomeoEqv (DyadHomeo.iter u n) (DyadHomeo.iter v n) := by
  induction n with | zero => exact homeoEqv_refl _ | succ m ih => exact homeoEqv_comp ih h

theorem iter_comp_add (h : DyadHomeo) (a b : Nat) :
    HomeoEqv (DyadHomeo.comp (DyadHomeo.iter h a) (DyadHomeo.iter h b)) (DyadHomeo.iter h (a + b)) := by
  induction b with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    change Dyad.Eqv (h.fwd ((DyadHomeo.iter h m).fwd ((DyadHomeo.iter h a).fwd x)))
                    (h.fwd ((DyadHomeo.iter h (a + m)).fwd x))
    exact h.congr (ih x)

theorem iter_succ_comm (h : DyadHomeo) (n : Nat) :
    HomeoEqv (DyadHomeo.comp h (DyadHomeo.iter h n)) (DyadHomeo.iter h (n + 1)) := by
  induction n with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    change Dyad.Eqv (h.fwd ((DyadHomeo.iter h m).fwd (h.fwd x))) (h.fwd ((DyadHomeo.iter h (m + 1)).fwd x))
    exact h.congr (ih x)

-- =============================================================================
-- SECTION 3A: `theorem_bf_firewall_shields_expRocket_in_opNet`
--             (5k+13-Gate `shieldedExpBFSLP k`: `BF` = 1 Piece / `B(1)=0` vs `NB` ≥ 2^k!)
-- =============================================================================

def leftHalf (h : DyadHomeo) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx h) DyadHomeo.genX

def rightHalf (h : DyadHomeo) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift h)) DyadHomeo.genX

def UnitSupport (h : DyadHomeo) : Prop :=
  (∀ x : Dyad, Dyad.Lt Dyad.one x → Dyad.Eqv (h.fwd x) x) ∧
  (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
    Dyad.Lt Dyad.zero (h.fwd x) ∧ Dyad.Le (h.fwd x) Dyad.one)

theorem unitSupport_genFc : UnitSupport DyadHomeo.genFc := by
  refine ⟨fun x hx => DyadHomeo.genFc_piece4 hx, fun x h0 h1 => ?_⟩
  have hpos := Dyad.pow2_pos_int x.exp
  cases hq : Dyad.leb x ⟨1, 2⟩ with
  | true =>
    have hx := Dyad.leb_true_iff.mp hq; have hf := DyadHomeo.genFc_piece1 hx
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hf)).mp
             (by simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega),
           (Dyad.le_congr (Dyad.eqv_symm hf) (Dyad.eqv_refl _)).mp
             (by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hx ⊢; omega)⟩
  | false =>
    have hx_gt := Dyad.leb_false_iff.mp hq
    cases hh : Dyad.leb x ⟨1, 1⟩ with
    | true =>
      have hx_le := Dyad.leb_true_iff.mp hh; have hf := DyadHomeo.genFc_piece2 hx_gt hx_le
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hf)).mp
               (by simp only [Dyad.Lt, Dyad.zero, Dyad.add] at h0 ⊢; omega),
             (Dyad.le_congr (Dyad.eqv_symm hf) (Dyad.eqv_refl _)).mp
               (by simp only [Dyad.Le, Dyad.add, Dyad.one] at hx_le ⊢; rw [Int.pow_add]; omega)⟩
    | false =>
      have hx_gt2 := Dyad.leb_false_iff.mp hh; have hf := DyadHomeo.genFc_piece3 hx_gt2 h1
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hf)).mp
               (by simp only [Dyad.Lt, Dyad.zero, Dyad.add, Dyad.half] at h0 ⊢
                   have := Dyad.pow2_pos_int (x.exp + 1); omega),
             (Dyad.le_congr (Dyad.eqv_symm hf) (Dyad.eqv_refl _)).mp
               (by simp only [Dyad.Le, Dyad.add, Dyad.half, Dyad.one] at h1 ⊢; rw [Int.pow_add, Int.pow_succ]; omega)⟩

theorem leftHalf_of_gt_half {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad} (hx : Dyad.Lt ⟨1, 1⟩ x) :
    Dyad.Eqv ((leftHalf h).fwd x) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  unfold leftHalf DyadHomeo.comp; dsimp only
  cases hc : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.leb_true_iff.mp hc; have h1 := DyadHomeo.genx_of_le_one hx1
    have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hx ⊢; omega
    have h2x_le2 : Dyad.Le (Dyad.dbl x) Dyad.two := by simp only [Dyad.Le, Dyad.dbl, Dyad.one, Dyad.two] at hx1 ⊢; omega
    have h2 := Dyad.eqv_trans (h.congr h1) (hs.1 (Dyad.dbl x) h2x_gt1)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two h2x_le2) (Dyad.half_dbl x))
  | false =>
    have hx1 := Dyad.leb_false_iff.mp hc; have h1 := DyadHomeo.genx_of_gt_one hx1
    have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hx1 ⊢; omega
    have hx1_gt2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by simp only [Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two] at hx1 ⊢; omega
    have h2 := Dyad.eqv_trans (h.congr h1) (hs.1 (Dyad.addOne x) hx1_gt1)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx1_gt2) (Dyad.subOne_addOne x))

theorem leftHalf_of_pos_le_half {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (h0 : Dyad.Lt Dyad.zero x) (h1 : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv ((leftHalf h).fwd x) (Dyad.half (h.fwd (Dyad.dbl x))) := by
  unfold leftHalf DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans h1 (by unfold Dyad.Le Dyad.one; decide)
  have hgx := DyadHomeo.genx_of_le_one hx1
  have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h1 ⊢; omega
  have hbd := hs.2 (Dyad.dbl x) h2x0 h2x1
  have hle2 : Dyad.Le (h.fwd (Dyad.dbl x)) Dyad.two := Dyad.le_trans hbd.2 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (DyadHomeo.genX.congr (h.congr hgx)) (DyadHomeo.genX_of_le_two hle2)

theorem unitSupport_leftHalf {h : DyadHomeo} (hs : UnitSupport h) : UnitSupport (leftHalf h) := by
  refine ⟨fun x hx => leftHalf_of_gt_half hs (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hx), fun x h0 h1 => ?_⟩
  cases hc : Dyad.leb x ⟨1, 1⟩ with
  | true =>
    have hxh := Dyad.leb_true_iff.mp hc; have hl := leftHalf_of_pos_le_half hs h0 hxh
    have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
    have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hxh ⊢; omega
    have hbd := hs.2 (Dyad.dbl x) h2x0 h2x1
    have h0h : Dyad.Lt Dyad.zero (Dyad.half (h.fwd (Dyad.dbl x))) := by
      have hz : Dyad.Eqv Dyad.zero (Dyad.half Dyad.zero) := by unfold Dyad.Eqv Dyad.zero Dyad.half; decide
      exact (Dyad.lt_congr (Dyad.eqv_symm hz) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half hbd.1)
    have h1h : Dyad.Le (Dyad.half (h.fwd (Dyad.dbl x))) Dyad.one :=
      Dyad.le_trans (Dyad.half_le_half hbd.2) (by unfold Dyad.Le Dyad.half Dyad.one; decide)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp h0h,
           (Dyad.le_congr (Dyad.eqv_symm hl) (Dyad.eqv_refl _)).mp h1h⟩
  | false =>
    have hl := leftHalf_of_gt_half hs (Dyad.leb_false_iff.mp hc)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp h0,
           (Dyad.le_congr (Dyad.eqv_symm hl) (Dyad.eqv_refl _)).mp h1⟩

theorem rightHalf_of_le_half (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x ⟨1, 1⟩) :
    Dyad.Eqv ((rightHalf h).fwd x) x := by
  unfold rightHalf DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one; decide)
  have h1 := DyadHomeo.genx_of_le_one hx1
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at hx ⊢; omega
  have h2x2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.le_trans h2x1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift h).congr h1) (DyadHomeo.lift_of_le_one h h2x1)
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two h2x2) (Dyad.half_dbl x))

theorem rightHalf_of_gt_half_le_one {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((rightHalf h).fwd x) (Dyad.half (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x))))) := by
  unfold rightHalf DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genx_of_le_one hhi
  have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift h).congr h1) (DyadHomeo.lift_of_gt_one h h2x_gt1)
  have hs0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl x)) := by simp only [Dyad.Lt, Dyad.zero, Dyad.subOne, Dyad.dbl, Dyad.one] at h2x_gt1 ⊢; omega
  have hs1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := by simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one] at hhi ⊢; omega
  have hbd := hs.2 _ hs0 hs1
  have ha_le2 : Dyad.Le (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x)))) Dyad.two := by
    simp only [Dyad.Le, Dyad.addOne, Dyad.one, Dyad.two] at hbd ⊢; omega
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h2) (DyadHomeo.genX_of_le_two ha_le2)

theorem rightHalf_of_gt_one {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((rightHalf h).fwd x) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  unfold rightHalf DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genx_of_gt_one hx
  have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hx ⊢; omega
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift h).congr h1) (DyadHomeo.lift_of_gt_one h hx1_gt1)
  have h3 := Dyad.eqv_trans h2 (Dyad.addOne_congr (Dyad.eqv_trans (h.congr (Dyad.subOne_addOne x)) (hs.1 x hx)))
  have hx1_gt2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by simp only [Dyad.Lt, Dyad.addOne, Dyad.one, Dyad.two] at hx ⊢; omega
  exact Dyad.eqv_trans (DyadHomeo.genX.congr h3) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx1_gt2) (Dyad.subOne_addOne x))

theorem unitSupport_rightHalf {h : DyadHomeo} (hs : UnitSupport h) : UnitSupport (rightHalf h) := by
  refine ⟨fun x hx => rightHalf_of_gt_one hs hx, fun x h0 h1 => ?_⟩
  cases hc : Dyad.leb x ⟨1, 1⟩ with
  | true =>
    have hr := rightHalf_of_le_half h (Dyad.leb_true_iff.mp hc)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr)).mp h0,
           (Dyad.le_congr (Dyad.eqv_symm hr) (Dyad.eqv_refl _)).mp h1⟩
  | false =>
    have hgt := Dyad.leb_false_iff.mp hc; have hr := rightHalf_of_gt_half_le_one hs hgt h1
    have hs0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl x)) := by simp only [Dyad.Lt, Dyad.zero, Dyad.subOne, Dyad.dbl] at hgt ⊢; omega
    have hs1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := by simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one] at h1 ⊢; omega
    have hbd := hs.2 _ hs0 hs1
    have h0' : Dyad.Lt Dyad.zero (Dyad.half (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x))))) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.half, Dyad.addOne] at hbd ⊢
      have := Dyad.pow2_pos_int (h.fwd (Dyad.subOne (Dyad.dbl x))).exp; omega
    have h1' : Dyad.Le (Dyad.half (Dyad.addOne (h.fwd (Dyad.subOne (Dyad.dbl x))))) Dyad.one := by
      simp only [Dyad.Le, Dyad.half, Dyad.addOne, Dyad.one] at hbd ⊢; rw [Int.pow_succ]; omega
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr)).mp h0',
           (Dyad.le_congr (Dyad.eqv_symm hr) (Dyad.eqv_refl _)).mp h1'⟩

theorem unitSupport_comp {u v : DyadHomeo} (hu : UnitSupport u) (hv : UnitSupport v) :
    UnitSupport (DyadHomeo.comp u v) :=
  ⟨fun x hx => Dyad.eqv_trans (v.congr (hu.1 x hx)) (hv.1 x hx),
   fun x h0 h1 => let hu_bd := hu.2 x h0 h1; hv.2 (u.fwd x) hu_bd.1 hu_bd.2⟩

def scaleDown : Nat → DyadHomeo → DyadHomeo
  | 0, h => h
  | n + 1, h => leftHalf (scaleDown n h)

theorem unitSupport_scaleDown (n : Nat) {h : DyadHomeo} (hs : UnitSupport h) :
    UnitSupport (scaleDown n h) := by
  induction n with | zero => exact hs | succ m ih => exact unitSupport_leftHalf ih

theorem scaleDown_add (a b : Nat) (h : DyadHomeo) :
    scaleDown (a + b) h = scaleDown a (scaleDown b h) := by
  induction a with | zero => simp [scaleDown] | succ m ih => rw [Nat.succ_add]; unfold scaleDown; rw [ih]

theorem scaleDown_of_gt_pow (n : Nat) {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (hx : Dyad.Lt ⟨1, n⟩ x) : Dyad.Eqv ((scaleDown n h).fwd x) x := by
  induction n generalizing x with
  | zero => exact hs.1 x hx
  | succ m ih =>
    unfold scaleDown
    cases hc : Dyad.leb x ⟨1, 1⟩ with
    | false => exact leftHalf_of_gt_half (unitSupport_scaleDown m hs) (Dyad.leb_false_iff.mp hc)
    | true =>
      have hxh := Dyad.leb_true_iff.mp hc
      have h0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.zero_lt_unitPow (m + 1)) hx
      have hl := leftHalf_of_pos_le_half (unitSupport_scaleDown m hs) h0 hxh
      have h2x : Dyad.Lt ⟨1, m⟩ (Dyad.dbl x) := by
        simp only [Dyad.Lt, Dyad.dbl] at hx ⊢; rw [Int.pow_succ] at hx
        have heq : 2 * x.num * (2 ^ m : Int) = x.num * ((2 ^ m : Int) * 2) := by
          rw [Int.mul_comm 2 x.num, Int.mul_assoc, Int.mul_comm 2 (2 ^ m : Int)]
        rw [heq]; exact hx
      exact Dyad.eqv_trans hl (Dyad.eqv_trans (Dyad.half_congr (ih h2x)) (Dyad.half_dbl x))

theorem scaleDown_of_pos_le_pow (n : Nat) {h : DyadHomeo} (hs : UnitSupport h) {x : Dyad}
    (h0 : Dyad.Lt Dyad.zero x) (h1 : Dyad.Le x ⟨1, n⟩) :
    Dyad.Eqv ((scaleDown n h).fwd x) (Dyad.scale2 (h.fwd (Dyad.scale2 x (n : Int))) (-(n : Int))) ∧
    Dyad.Lt Dyad.zero ((scaleDown n h).fwd x) ∧
    Dyad.Le ((scaleDown n h).fwd x) ⟨1, n⟩ := by
  induction n generalizing x with
  | zero =>
    have hbd := hs.2 x h0 h1
    exact ⟨Dyad.eqv_symm (Dyad.eqv_trans (Dyad.scale2_zero _) (h.congr (Dyad.scale2_zero x))), hbd.1, hbd.2⟩
  | succ m ih =>
    have hxh : Dyad.Le x ⟨1, 1⟩ := Dyad.le_trans h1 (by unfold Dyad.Le; dsimp only; rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega)
    have hl := leftHalf_of_pos_le_half (unitSupport_scaleDown m hs) h0 hxh
    have h2x0 : Dyad.Lt Dyad.zero (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.dbl] at h0 ⊢; omega
    have h2x1 : Dyad.Le (Dyad.dbl x) ⟨1, m⟩ := by
      simp only [Dyad.Le, Dyad.dbl] at h1 ⊢; rw [Int.pow_succ] at h1
      have heq : 2 * x.num * (2 ^ m : Int) = x.num * ((2 ^ m : Int) * 2) := by
        rw [Int.mul_comm 2 x.num, Int.mul_assoc, Int.mul_comm 2 (2 ^ m : Int)]
      rw [heq]; exact h1
    have hrec := ih h2x0 h2x1
    have hsc_in : Dyad.Eqv (Dyad.scale2 (Dyad.dbl x) (m : Int)) (Dyad.scale2 x ((m + 1 : Nat) : Int)) := by
      unfold Dyad.Eqv Dyad.scale2 Dyad.dbl; dsimp only
      rw [Int.pow_succ, Int.mul_comm (2 : Int) x.num]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (2 : Int) (2 ^ m : Int), ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc x.num (2 ^ m : Int) 2]
    have hsc_out : Dyad.Eqv (Dyad.half (Dyad.scale2 (h.fwd (Dyad.scale2 (Dyad.dbl x) (m : Int))) (-(m : Int))))
                            (Dyad.scale2 (h.fwd (Dyad.scale2 x ((m + 1 : Nat) : Int))) (-((m + 1 : Nat) : Int))) := by
      exact Dyad.eqv_trans (Dyad.half_scale2_neg_nat _ m) (Dyad.scale2_congr _ (h.congr hsc_in))
    have hval := Dyad.eqv_trans hl (Dyad.eqv_trans (Dyad.half_congr hrec.1) hsc_out)
    have hpos : Dyad.Lt Dyad.zero (Dyad.half ((scaleDown m h).fwd (Dyad.dbl x))) := by
      have hz : Dyad.Eqv Dyad.zero (Dyad.half Dyad.zero) := by unfold Dyad.Eqv Dyad.zero Dyad.half; decide
      exact (Dyad.lt_congr (Dyad.eqv_symm hz) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half hrec.2.1)
    exact ⟨hval,
           (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp hpos,
           (Dyad.le_congr (Dyad.eqv_symm hl) (Dyad.eqv_refl _)).mp (Dyad.half_le_half hrec.2.2)⟩

theorem scaleDown_eqv_iter_conj (n : Nat) (h : DyadHomeo) :
    HomeoEqv (scaleDown n h) (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx n) (DyadHomeo.comp h (DyadHomeo.iter DyadHomeo.genX n))) := by
  induction n with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x; unfold scaleDown leftHalf DyadHomeo.comp; dsimp only
    have h1 := DyadHomeo.genX.congr (ih (DyadHomeo.genx.fwd x))
    exact Dyad.eqv_trans h1 (DyadHomeo.genX.congr ((DyadHomeo.iter DyadHomeo.genX m).congr (h.congr (iter_succ_comm DyadHomeo.genx m x))))

def shellBumps : Nat → DyadHomeo
  | 0 => rightHalf DyadHomeo.genFc
  | k + 1 => DyadHomeo.comp (shellBumps k) (scaleDown (2 ^ k) (shellBumps k))

def expBHomeo (k : Nat) : DyadHomeo :=
  DyadHomeo.comp (shellBumps k)
    (DyadHomeo.comp (scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) DyadHomeo.genX)

def expBIdxP : Nat → Nat | 0 => 0 | i + 1 => 5 * i + 7
def expBIdxQ : Nat → Nat | 0 => 1 | i + 1 => 5 * i + 8
def expBIdxB : Nat → Nat | 0 => 5 | i + 1 => 5 * i + 11

def expBFSLPLevels : Nat → List BridgeFSLPGate
  | 0 => [.genx, .genX, .genFc, .lift 2, .cat 0 3, .cat 4 1, .cat 2 2]
  | i + 1 =>
    expBFSLPLevels i ++ [
      .cat (expBIdxP i) (expBIdxP i),
      .cat (expBIdxQ i) (expBIdxQ i),
      .cat (expBIdxP i) (expBIdxB i),
      .cat (5 * i + 9) (expBIdxQ i),
      .cat (expBIdxB i) (5 * i + 10)
    ]

def expBFSLP (k : Nat) : List BridgeFSLPGate :=
  expBFSLPLevels k ++ [
    .cat (expBIdxP k) 6,
    .cat (5 * k + 7) (expBIdxQ k),
    .cat (5 * k + 8) 1,
    .cat (expBIdxB k) (5 * k + 9)
  ]

/-- `5k + 13`-gate `BridgeFSLP` comparing raw `expBFSLP k` (gate `5k + 10`) against
    `BF`-wrapped `betaFreeBridge (expBFSLP k)` (gate `5k + 11`) and
    `NB`-wrapped `nativeBetaBridge (expBFSLP k)` (gate `5k + 12`). -/
def shieldedExpBFSLP (k : Nat) : List BridgeFSLPGate :=
  expBFSLP k ++ [.bfBridge (5 * k + 10), .nbBridge (5 * k + 10)]

theorem expBFSLPLevels_length (k : Nat) : (expBFSLPLevels k).length = 5 * k + 7 := by
  induction k with | zero => rfl | succ m ih => simp [expBFSLPLevels, ih]; omega

theorem expBFSLP_length (k : Nat) : (expBFSLP k).length = 5 * k + 11 := by
  simp [expBFSLP, expBFSLPLevels_length]

theorem shieldedExpBFSLP_length (k : Nat) : (shieldedExpBFSLP k).length = 5 * k + 13 := by
  simp [shieldedExpBFSLP, expBFSLP_length]

theorem expBIdxP_lt (k : Nat) : expBIdxP k < 5 * k + 7 := by cases k <;> dsimp only [expBIdxP] <;> omega
theorem expBIdxQ_lt (k : Nat) : expBIdxQ k < 5 * k + 7 := by cases k <;> dsimp only [expBIdxQ] <;> omega
theorem expBIdxB_lt (k : Nat) : expBIdxB k < 5 * k + 7 := by cases k <;> dsimp only [expBIdxB] <;> omega

theorem expBFSLPLevels_get1 (k : Nat) : (expBFSLPLevels k).getD 1 .id = .genX := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold expBFSLPLevels
    rw [getD_append_left _ _ 1 BridgeFSLPGate.id (by rw [expBFSLPLevels_length]; omega)]; exact ih

theorem evalBridgeFSLP_expB_levels (k : Nat) :
    HomeoEqv (evalBridgeFSLP (expBFSLPLevels k) (expBIdxP k)) (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) ∧
    HomeoEqv (evalBridgeFSLP (expBFSLPLevels k) (expBIdxQ k)) (DyadHomeo.iter DyadHomeo.genX (2 ^ k)) ∧
    HomeoEqv (evalBridgeFSLP (expBFSLPLevels k) (expBIdxB k)) (shellBumps k) := by
  induction k with
  | zero => exact ⟨homeoEqv_refl _, homeoEqv_refl _, homeoEqv_refl _⟩
  | succ m ih =>
    let S := expBFSLPLevels (m + 1)
    have hlen := expBFSLPLevels_length m
    have hp_lt := expBIdxP_lt m; have hq_lt := expBIdxQ_lt m; have hb_lt := expBIdxB_lt m
    have hget_ext : ∀ j,
        S.getD (5 * m + 7 + j) BridgeFSLPGate.id =
          ([BridgeFSLPGate.cat (expBIdxP m) (expBIdxP m), .cat (expBIdxQ m) (expBIdxQ m),
            .cat (expBIdxP m) (expBIdxB m), .cat (5 * m + 9) (expBIdxQ m),
            .cat (expBIdxB m) (5 * m + 10)]).getD j BridgeFSLPGate.id := by
      intro j; unfold S expBFSLPLevels
      rw [getD_append_right _ _ (5 * m + 7 + j) BridgeFSLPGate.id (by rw [hlen]; omega), hlen]
      simp [Nat.add_sub_cancel_left]
    have hg7 : S.getD (5 * m + 7) .id = .cat (expBIdxP m) (expBIdxP m) := by rw [show 5 * m + 7 = 5 * m + 7 + 0 by omega, hget_ext 0]; rfl
    have hg8 : S.getD (5 * m + 8) .id = .cat (expBIdxQ m) (expBIdxQ m) := by rw [show 5 * m + 8 = 5 * m + 7 + 1 by omega, hget_ext 1]; rfl
    have hg9 : S.getD (5 * m + 9) .id = .cat (expBIdxP m) (expBIdxB m) := by rw [show 5 * m + 9 = 5 * m + 7 + 2 by omega, hget_ext 2]; rfl
    have hg10 : S.getD (5 * m + 10) .id = .cat (5 * m + 9) (expBIdxQ m) := by rw [show 5 * m + 10 = 5 * m + 7 + 3 by omega, hget_ext 3]; rfl
    have hg11 : S.getD (5 * m + 11) .id = .cat (expBIdxB m) (5 * m + 10) := by rw [show 5 * m + 11 = 5 * m + 7 + 4 by omega, hget_ext 4]; rfl
    have lift_prev : ∀ g f, g < 5 * m + 7 → g < f → evalBridgeFSLPAux S f g = evalBridgeFSLP (expBFSLPLevels m) g := by
      intro g f hgl hgf
      change evalBridgeFSLPAux (expBFSLPLevels m ++ _) f g = evalBridgeFSLPAux (expBFSLPLevels m) (g + 1) g
      rw [evalBridgeFSLPAux_prefix_irrel (expBFSLPLevels m) _ f g (by rw [hlen]; exact hgl)]
      exact evalBridgeFSLPAux_fuel_irrel (expBFSLPLevels m) g f (g + 1) hgf (by omega)
    have h2s : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hP : HomeoEqv (evalBridgeFSLP S (5 * m + 7)) (DyadHomeo.iter DyadHomeo.genx (2 ^ (m + 1))) := by
      unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg7]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxP m) (5 * m + 7) hp_lt (by omega), h2s]
      exact homeoEqv_trans (homeoEqv_comp ih.1 ih.1) (iter_comp_add DyadHomeo.genx (2 ^ m) (2 ^ m))
    have hQ : HomeoEqv (evalBridgeFSLP S (5 * m + 8)) (DyadHomeo.iter DyadHomeo.genX (2 ^ (m + 1))) := by
      unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg8]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxQ m) (5 * m + 8) hq_lt (by omega), h2s]
      exact homeoEqv_trans (homeoEqv_comp ih.2.1 ih.2.1) (iter_comp_add DyadHomeo.genX (2 ^ m) (2 ^ m))
    have h9 : HomeoEqv (evalBridgeFSLPAux S (5 * m + 10) (5 * m + 9))
                       (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ m)) (shellBumps m)) := by
      unfold evalBridgeFSLPAux; rw [hg9]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxP m) (5 * m + 9) hp_lt (by omega),
          lift_prev (expBIdxB m) (5 * m + 9) hb_lt (by omega)]
      exact homeoEqv_comp ih.1 ih.2.2
    have h10 : HomeoEqv (evalBridgeFSLPAux S (5 * m + 11) (5 * m + 10)) (scaleDown (2 ^ m) (shellBumps m)) := by
      unfold evalBridgeFSLPAux; rw [hg10]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxQ m) (5 * m + 10) hq_lt (by omega)]
      exact homeoEqv_trans (homeoEqv_comp h9 ih.2.1)
        (homeoEqv_trans (homeoEqv_comp_assoc _ _ _) (homeoEqv_symm (scaleDown_eqv_iter_conj (2 ^ m) (shellBumps m))))
    have hB : HomeoEqv (evalBridgeFSLP S (5 * m + 11)) (shellBumps (m + 1)) := by
      unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg11]; dsimp only
      rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxB m) (5 * m + 11) hb_lt (by omega)]
      exact homeoEqv_comp ih.2.2 h10
    exact ⟨hP, hQ, hB⟩

theorem evalBridgeFSLP_expB_get6 (k : Nat) :
    evalBridgeFSLP (expBFSLPLevels k) 6 = DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    change evalBridgeFSLPAux (expBFSLPLevels m ++ _) 7 6 = _
    rw [evalBridgeFSLPAux_prefix_irrel (expBFSLPLevels m) _ 7 6 (by rw [expBFSLPLevels_length]; omega)]; exact ihm

theorem evalBridgeFSLP_expB_top (k : Nat) :
    HomeoEqv (evalBridgeFSLP (expBFSLP k) (5 * k + 10)) (expBHomeo k) := by
  let S := expBFSLP k
  have hlen := expBFSLPLevels_length k
  have hp_lt := expBIdxP_lt k; have hq_lt := expBIdxQ_lt k; have hb_lt := expBIdxB_lt k
  have hlev := evalBridgeFSLP_expB_levels k
  have hget_ext : ∀ j,
      S.getD (5 * k + 7 + j) BridgeFSLPGate.id =
        ([BridgeFSLPGate.cat (expBIdxP k) 6, .cat (5 * k + 7) (expBIdxQ k),
          .cat (5 * k + 8) 1, .cat (expBIdxB k) (5 * k + 9)]).getD j BridgeFSLPGate.id := by
    intro j; unfold S expBFSLP
    rw [getD_append_right _ _ (5 * k + 7 + j) BridgeFSLPGate.id (by rw [hlen]; omega), hlen]; simp [Nat.add_sub_cancel_left]
  have hg7 : S.getD (5 * k + 7) .id = .cat (expBIdxP k) 6 := by rw [show 5 * k + 7 = 5 * k + 7 + 0 by omega, hget_ext 0]; rfl
  have hg8 : S.getD (5 * k + 8) .id = .cat (5 * k + 7) (expBIdxQ k) := by rw [show 5 * k + 8 = 5 * k + 7 + 1 by omega, hget_ext 1]; rfl
  have hg9 : S.getD (5 * k + 9) .id = .cat (5 * k + 8) 1 := by rw [show 5 * k + 9 = 5 * k + 7 + 2 by omega, hget_ext 2]; rfl
  have hg10 : S.getD (5 * k + 10) .id = .cat (expBIdxB k) (5 * k + 9) := by rw [show 5 * k + 10 = 5 * k + 7 + 3 by omega, hget_ext 3]; rfl
  have lift_prev : ∀ g f, g < 5 * k + 7 → g < f → evalBridgeFSLPAux S f g = evalBridgeFSLP (expBFSLPLevels k) g := by
    intro g f hgl hgf
    change evalBridgeFSLPAux (expBFSLPLevels k ++ _) f g = evalBridgeFSLPAux (expBFSLPLevels k) (g + 1) g
    rw [evalBridgeFSLPAux_prefix_irrel (expBFSLPLevels k) _ f g (by rw [hlen]; exact hgl)]
    exact evalBridgeFSLPAux_fuel_irrel (expBFSLPLevels k) g f (g + 1) hgf (by omega)
  have h1 : evalBridgeFSLP (expBFSLPLevels k) 1 = DyadHomeo.genX := by
    unfold evalBridgeFSLP evalBridgeFSLPAux; rw [expBFSLPLevels_get1]
  have ht7 : HomeoEqv (evalBridgeFSLPAux S (5 * k + 8) (5 * k + 7))
                      (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genx (2 ^ k)) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) := by
    unfold evalBridgeFSLPAux; rw [hg7]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxP k) (5 * k + 7) hp_lt (by omega),
        lift_prev 6 (5 * k + 7) (by omega) (by omega), evalBridgeFSLP_expB_get6 k]
    exact homeoEqv_comp hlev.1 (homeoEqv_refl _)
  have ht8 : HomeoEqv (evalBridgeFSLPAux S (5 * k + 9) (5 * k + 8))
                      (scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) := by
    unfold evalBridgeFSLPAux; rw [hg8]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxQ k) (5 * k + 8) hq_lt (by omega)]
    exact homeoEqv_trans (homeoEqv_comp ht7 hlev.2.1)
      (homeoEqv_trans (homeoEqv_comp_assoc _ _ _) (homeoEqv_symm (scaleDown_eqv_iter_conj (2 ^ k) _)))
  have ht9 : HomeoEqv (evalBridgeFSLPAux S (5 * k + 10) (5 * k + 9))
                      (DyadHomeo.comp (scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)) DyadHomeo.genX) := by
    unfold evalBridgeFSLPAux; rw [hg9]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩, lift_prev 1 (5 * k + 9) (by omega) (by omega), h1]
    exact homeoEqv_comp ht8 (homeoEqv_refl _)
  unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg10]; dsimp only
  rw [if_pos ⟨by omega, by omega⟩, lift_prev (expBIdxB k) (5 * k + 10) hb_lt (by omega)]
  exact homeoEqv_comp hlev.2.2 ht9

theorem evalBridgeFSLP_shieldedExp_gates (k : Nat) :
    HomeoEqv (evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 10)) (expBHomeo k) ∧
    HomeoEqv (evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 11)) (DyadHomeo.betaFreeBridge (expBHomeo k)) ∧
    HomeoEqv (evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 12)) (DyadHomeo.nativeBetaBridge (expBHomeo k)) := by
  have hlen := expBFSLP_length k
  have hbase : evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 10) = evalBridgeFSLP (expBFSLP k) (5 * k + 10) :=
    evalBridgeFSLPAux_prefix_irrel (expBFSLP k) _ (5 * k + 11) (5 * k + 10) (by rw [hlen]; omega)
  have h10 : HomeoEqv (evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 10)) (expBHomeo k) := by
    rw [hbase]; exact evalBridgeFSLP_expB_top k
  have hg11 : (shieldedExpBFSLP k).getD (5 * k + 11) BridgeFSLPGate.id = .bfBridge (5 * k + 10) := by
    unfold shieldedExpBFSLP; rw [getD_append_right _ _ (5 * k + 11) BridgeFSLPGate.id (by rw [hlen]; omega), hlen, Nat.sub_self]; rfl
  have hg12 : (shieldedExpBFSLP k).getD (5 * k + 12) BridgeFSLPGate.id = .nbBridge (5 * k + 10) := by
    unfold shieldedExpBFSLP
    rw [getD_append_right _ _ (5 * k + 12) BridgeFSLPGate.id (by rw [hlen]; omega), hlen, show 5 * k + 12 - (5 * k + 11) = 1 by omega]; rfl
  have h11 : HomeoEqv (evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 11)) (DyadHomeo.betaFreeBridge (expBHomeo k)) := by
    unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg11]; dsimp only; rw [if_pos (by omega)]
    unfold shieldedExpBFSLP
    rw [evalBridgeFSLPAux_prefix_irrel (expBFSLP k) _ (5 * k + 11) (5 * k + 10) (by rw [hlen]; omega)]
    exact homeoEqv_bfBridge (evalBridgeFSLP_expB_top k)
  have h12 : HomeoEqv (evalBridgeFSLP (shieldedExpBFSLP k) (5 * k + 12)) (DyadHomeo.nativeBetaBridge (expBHomeo k)) := by
    unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg12]; dsimp only; rw [if_pos (by omega)]
    unfold shieldedExpBFSLP
    rw [evalBridgeFSLPAux_prefix_irrel (expBFSLP k) _ (5 * k + 12) (5 * k + 10) (by rw [hlen]; omega)]
    rw [evalBridgeFSLPAux_fuel_irrel (expBFSLP k) (5 * k + 10) (5 * k + 12) (5 * k + 11) (by omega) (by omega)]
    exact homeoEqv_nbBridge (evalBridgeFSLP_expB_top k)
  exact ⟨h10, h11, h12⟩

theorem rightHalf_genFc_preserves_upper_half {x : Dyad} (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Lt ⟨1, 1⟩ ((rightHalf DyadHomeo.genFc).fwd x) ∧ Dyad.Le ((rightHalf DyadHomeo.genFc).fwd x) Dyad.one := by
  have hr := rightHalf_of_gt_half_le_one unitSupport_genFc hlo hhi
  have hs0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl x)) := by simp only [Dyad.Lt, Dyad.zero, Dyad.subOne, Dyad.dbl] at hlo ⊢; omega
  have hs1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := by simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one] at hhi ⊢; omega
  have hbd := unitSupport_genFc.2 _ hs0 hs1
  have hgt : Dyad.Lt ⟨1, 1⟩ (Dyad.half (Dyad.addOne (DyadHomeo.genFc.fwd (Dyad.subOne (Dyad.dbl x))))) := by
    simp only [Dyad.Lt, Dyad.half, Dyad.addOne, Dyad.zero] at hbd ⊢; rw [Int.pow_succ]; omega
  have hle : Dyad.Le (Dyad.half (Dyad.addOne (DyadHomeo.genFc.fwd (Dyad.subOne (Dyad.dbl x))))) Dyad.one := by
    simp only [Dyad.Le, Dyad.half, Dyad.addOne, Dyad.one] at hbd ⊢; rw [Int.pow_succ]; omega
  exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr)).mp hgt,
         (Dyad.le_congr (Dyad.eqv_symm hr) (Dyad.eqv_refl _)).mp hle⟩

theorem shellBumps_spec (k : Nat) :
    UnitSupport (shellBumps k) ∧
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x ⟨1, 2 ^ k⟩ → Dyad.Eqv ((shellBumps k).fwd x) x) ∧
    (∀ x : Dyad, Dyad.Lt ⟨1, 2 ^ k⟩ x → Dyad.Le x Dyad.one →
      Dyad.Lt ⟨1, 2 ^ k⟩ ((shellBumps k).fwd x) ∧ Dyad.Le ((shellBumps k).fwd x) Dyad.one) ∧
    (∀ j : Nat, j < 2 ^ k → ∀ x : Dyad, Dyad.Lt ⟨1, j + 1⟩ x → Dyad.Le x ⟨1, j⟩ →
      Dyad.Eqv ((shellBumps k).fwd x) ((scaleDown j (rightHalf DyadHomeo.genFc)).fwd x)) := by
  induction k with
  | zero =>
    refine ⟨unitSupport_rightHalf unitSupport_genFc,
            fun x _ hx => rightHalf_of_le_half DyadHomeo.genFc hx,
            fun x hlo hhi => rightHalf_genFc_preserves_upper_half hlo hhi,
            fun j hj x _ _ => by
              have hj0 : j = 0 := by omega
              subst hj0
              exact Dyad.eqv_refl _⟩
  | succ m ih =>
    rcases ih with ⟨hs_m, hfix_m, hpres_m, hsh_m⟩
    have h2s : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpow_le : Dyad.Le ⟨1, 2 ^ (m + 1)⟩ ⟨1, 2 ^ m⟩ :=
      Dyad.unitPow_le_unitPow (by rw [h2s]; exact Nat.le_add_right _ _)
    have hscale_pow_le : ∀ {x : Dyad} {n : Nat}, Dyad.Le x ⟨1, 2 ^ m + n⟩ →
        Dyad.Le (Dyad.scale2 x ((2 ^ m : Nat) : Int)) ⟨1, n⟩ := by
      intro x n hx; simp only [Dyad.Le, Dyad.scale2] at hx ⊢; rw [Int.pow_add] at hx
      have : x.num * (2 ^ (2 ^ m) : Int) * (2 ^ n : Int) = x.num * ((2 ^ (2 ^ m) : Int) * (2 ^ n : Int)) := Int.mul_assoc _ _ _
      rw [this]; exact hx
    have hscale_pow_lt : ∀ {x : Dyad} {n : Nat}, Dyad.Lt ⟨1, 2 ^ m + n⟩ x →
        Dyad.Lt ⟨1, n⟩ (Dyad.scale2 x ((2 ^ m : Nat) : Int)) := by
      intro x n hx; simp only [Dyad.Lt, Dyad.scale2] at hx ⊢; rw [Int.pow_add] at hx
      have : x.num * (2 ^ (2 ^ m) : Int) * (2 ^ n : Int) = x.num * ((2 ^ (2 ^ m) : Int) * (2 ^ n : Int)) := Int.mul_assoc _ _ _
      rw [this]; exact hx
    have hscale_pos : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (Dyad.scale2 x ((2 ^ m : Nat) : Int)) := by
      intro x h0; simp only [Dyad.Lt, Dyad.zero, Dyad.scale2] at h0 ⊢; rw [Int.zero_mul] at h0 ⊢
      simpa [Int.mul_one] using Int.mul_pos (by omega : (0 : Int) < x.num) (Dyad.pow2_pos_int (2 ^ m))
    have hs_next : UnitSupport (shellBumps (m + 1)) := unitSupport_comp hs_m (unitSupport_scaleDown (2 ^ m) hs_m)
    have hfix_next : ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x ⟨1, 2 ^ (m + 1)⟩ →
        Dyad.Eqv ((shellBumps (m + 1)).fwd x) x := by
      intro x hx0 hx; have hxm := Dyad.le_trans hx hpow_le
      unfold shellBumps DyadHomeo.comp; dsimp only
      refine Dyad.eqv_trans ((scaleDown (2 ^ m) (shellBumps m)).congr (hfix_m x hx0 hxm)) ?_
      have hsd := scaleDown_of_pos_le_pow (2 ^ m) hs_m hx0 hxm
      have hf := hfix_m _ (hscale_pos hx0) (hscale_pow_le (by rwa [← h2s]))
      have hback := Dyad.scale2_scale2_nat_neg x (2 ^ m) (2 ^ m); rw [Int.sub_self] at hback
      exact Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr _ hf) (Dyad.eqv_trans hback (Dyad.scale2_zero x)))
    have hpres_next : ∀ x : Dyad, Dyad.Lt ⟨1, 2 ^ (m + 1)⟩ x → Dyad.Le x Dyad.one →
        Dyad.Lt ⟨1, 2 ^ (m + 1)⟩ ((shellBumps (m + 1)).fwd x) ∧ Dyad.Le ((shellBumps (m + 1)).fwd x) Dyad.one := by
      intro x hlo hhi; have hx0 := Dyad.lt_trans (Dyad.zero_lt_unitPow (2 ^ (m + 1))) hlo
      unfold shellBumps DyadHomeo.comp; dsimp only
      cases hc : Dyad.leb x ⟨1, 2 ^ m⟩ with
      | true =>
        have hxm := Dyad.leb_true_iff.mp hc; have hfx := hfix_m x hx0 hxm
        have hsd := scaleDown_of_pos_le_pow (2 ^ m) hs_m hx0 hxm
        have hpr := hpres_m _ (hscale_pow_lt (by rwa [← h2s])) (hscale_pow_le (n := 0) (by simpa [Nat.add_zero] using hxm))
        have hlt_sc := Dyad.scale2_lt_scale2 (-((2 ^ m : Nat) : Int)) hpr.1
        have hpow_sc : Dyad.Eqv (Dyad.scale2 ⟨1, 2 ^ m⟩ (-((2 ^ m : Nat) : Int))) ⟨1, 2 ^ (m + 1)⟩ := by
          have h := Dyad.scale2_neg_nat_shift ⟨1, 2 ^ m⟩ (2 ^ m); rwa [← h2s] at h
        have hres_eq := Dyad.eqv_trans ((scaleDown (2 ^ m) (shellBumps m)).congr hfx) hsd.1
        exact ⟨(Dyad.lt_congr hpow_sc (Dyad.eqv_symm hres_eq)).mp hlt_sc,
               Dyad.le_trans ((Dyad.le_congr ((scaleDown (2 ^ m) (shellBumps m)).congr hfx) (Dyad.eqv_refl _)).mpr hsd.2.2)
                 (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int (2 ^ m); omega)⟩
      | false =>
        have hpr := hpres_m x (Dyad.leb_false_iff.mp hc) hhi
        have hsd_fix := scaleDown_of_gt_pow (2 ^ m) hs_m hpr.1
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsd_fix)).mp (Dyad.lt_of_le_of_lt hpow_le hpr.1),
               (Dyad.le_congr (Dyad.eqv_symm hsd_fix) (Dyad.eqv_refl _)).mp hpr.2⟩
    have hsh_next : ∀ j : Nat, j < 2 ^ (m + 1) → ∀ x : Dyad, Dyad.Lt ⟨1, j + 1⟩ x → Dyad.Le x ⟨1, j⟩ →
        Dyad.Eqv ((shellBumps (m + 1)).fwd x) ((scaleDown j (rightHalf DyadHomeo.genFc)).fwd x) := by
      intro j hj x hlo hhi; have hx0 := Dyad.lt_trans (Dyad.zero_lt_unitPow (j + 1)) hlo
      unfold shellBumps DyadHomeo.comp; dsimp only
      by_cases hlt : j < 2 ^ m
      · have hx_gt := Dyad.lt_of_le_of_lt (Dyad.unitPow_le_unitPow (show j + 1 ≤ 2 ^ m by omega)) hlo
        have hx_le1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int j; omega)
        have hpr := hpres_m x hx_gt hx_le1
        exact Dyad.eqv_trans (scaleDown_of_gt_pow (2 ^ m) hs_m hpr.1) (hsh_m j hlt x hlo hhi)
      · let j' := j - 2 ^ m
        have hj'_lt : j' < 2 ^ m := by omega
        have hj_eq : j = 2 ^ m + j' := by omega
        have hxm : Dyad.Le x ⟨1, 2 ^ m⟩ := Dyad.le_trans hhi (Dyad.unitPow_le_unitPow (show 2 ^ m ≤ j by omega))
        have hfx := hfix_m x hx0 hxm; have hsd := scaleDown_of_pos_le_pow (2 ^ m) hs_m hx0 hxm
        have hsh_y := hsh_m j' hj'_lt _
          (hscale_pow_lt (by rw [show 2 ^ m + (j' + 1) = j + 1 by omega]; exact hlo))
          (hscale_pow_le (by rw [← hj_eq]; exact hhi))
        have hsd_rh := scaleDown_of_pos_le_pow (2 ^ m) (unitSupport_scaleDown j' (unitSupport_rightHalf unitSupport_genFc)) hx0 hxm
        refine Dyad.eqv_trans ((scaleDown (2 ^ m) (shellBumps m)).congr hfx) ?_
        refine Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr _ hsh_y) ?_)
        rw [hj_eq, scaleDown_add (2 ^ m) j' (rightHalf DyadHomeo.genFc)]; exact Dyad.eqv_symm hsd_rh.1
    exact ⟨hs_next, hfix_next, hpres_next, hsh_next⟩

theorem genFc_one : Dyad.Eqv (DyadHomeo.genFc.fwd Dyad.one) Dyad.one := by
  refine Dyad.eqv_trans (DyadHomeo.genFc_piece3 (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl Dyad.one)) ?_
  unfold Dyad.Eqv Dyad.add Dyad.half Dyad.one; decide

theorem rightHalf_genFc_one : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd Dyad.one) Dyad.one := by
  have h1 := rightHalf_of_gt_half_le_one unitSupport_genFc (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl Dyad.one)
  have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl Dyad.one)) Dyad.one := by unfold Dyad.Eqv Dyad.subOne Dyad.dbl Dyad.one; decide
  have h2 := Dyad.half_congr (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genFc.congr hsd) genFc_one))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (by unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.one; decide))

theorem rightHalf_genFc_five_eighths : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd ⟨5, 3⟩) ⟨3, 2⟩ := by
  have h1 := rightHalf_of_gt_half_le_one (x := ⟨5, 3⟩) unitSupport_genFc (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide)
  have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl ⟨5, 3⟩)) ⟨1, 2⟩ := by unfold Dyad.Eqv Dyad.subOne Dyad.dbl; decide
  have hfc := Dyad.eqv_trans (DyadHomeo.genFc.congr hsd) (DyadHomeo.genFc_piece1 (Dyad.le_refl ⟨1, 2⟩))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr (Dyad.addOne_congr hfc)) (by unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.dbl; decide))

theorem rightHalf_genFc_seven_eighths : Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd ⟨7, 3⟩) ⟨15, 4⟩ := by
  have h1 := rightHalf_of_gt_half_le_one (x := ⟨7, 3⟩) unitSupport_genFc (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide)
  have hsd : Dyad.Eqv (Dyad.subOne (Dyad.dbl ⟨7, 3⟩)) ⟨3, 2⟩ := by unfold Dyad.Eqv Dyad.subOne Dyad.dbl; decide
  have hfc := Dyad.eqv_trans (DyadHomeo.genFc.congr hsd) (DyadHomeo.genFc_piece3 (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.one; decide))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr (Dyad.addOne_congr hfc)) (by unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.add; decide))

theorem F2_germ_eval {t : Dyad} (hlo : Dyad.Lt ⟨1, 2⟩ t) (hhi : Dyad.Le t ⟨1, 1⟩) :
    Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).fwd t) (Dyad.add (Dyad.half t) ⟨5, 3⟩) := by
  have hpos := Dyad.pow2_pos_int t.exp
  unfold DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genFc_piece2 hlo hhi
  have hm_lo : Dyad.Lt ⟨1, 1⟩ (Dyad.add t ⟨1, 2⟩) := by simp only [Dyad.Lt, Dyad.add] at hlo ⊢; rw [Int.pow_add]; omega
  have hm_hi : Dyad.Le (Dyad.add t ⟨1, 2⟩) Dyad.one := by
    simp only [Dyad.Le, Dyad.add, Dyad.one] at hhi ⊢; rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; omega
  have h2 := Dyad.eqv_trans (DyadHomeo.genFc.congr h1) (DyadHomeo.genFc_piece3 hm_lo hm_hi)
  have h3 := Dyad.add_congr (Dyad.half_add_half t ⟨1, 2⟩) (Dyad.eqv_refl ⟨1, 1⟩)
  have h4 := Dyad.add_assoc (Dyad.half t) (Dyad.half ⟨1, 2⟩) ⟨1, 1⟩
  have h5 : Dyad.Eqv (Dyad.add (Dyad.half ⟨1, 2⟩) ⟨1, 1⟩) ⟨5, 3⟩ := by unfold Dyad.Eqv Dyad.add Dyad.half; decide
  exact Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.eqv_trans h4 (Dyad.add_congr (Dyad.eqv_refl _) h5)))

theorem expBHomeo_H1 (k : Nat) (x : Dyad) (hx : Dyad.Le Dyad.one x) :
    Dyad.Lt ((expBHomeo k).fwd x) x := by
  have hs_sb := (shellBumps_spec k).1
  have hs_f2 := unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hfix_all : Dyad.Eqv ((expBHomeo k).fwd x) (DyadHomeo.genX.fwd x) := by
    unfold expBHomeo DyadHomeo.comp; dsimp only
    cases hc : Dyad.ltb Dyad.one x with
    | true =>
      have hgt := Dyad.ltb_true_iff.mp hc
      exact DyadHomeo.genX.congr (Dyad.eqv_trans ((scaleDown (2 ^ k) _).congr (hs_sb.1 x hgt)) ((unitSupport_scaleDown (2 ^ k) hs_f2).1 x hgt))
    | false =>
      have heq1 := Dyad.le_antisymm_eqv (Dyad.ltb_false_iff.mp hc) hx
      have hpos : 0 < 2 ^ k := by have := Dyad.pow2_pos_int k; have := Dyad.int_ofNat_pow2 k; omega
      have hsb1 := Dyad.eqv_trans ((shellBumps_spec k).2.2.2 0 hpos Dyad.one (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl _)) rightHalf_genFc_one
      have hgt_pow : Dyad.Lt ⟨1, 2 ^ k⟩ Dyad.one := by
        unfold Dyad.Lt Dyad.one; dsimp only
        have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have hsub : 2 ^ k = (2 ^ k - 1) + 1 := by omega
        rw [hsub, Int.pow_succ]; have := Dyad.pow2_pos_int (2 ^ k - 1); omega
      exact DyadHomeo.genX.congr (Dyad.eqv_trans ((scaleDown (2 ^ k) _).congr (Dyad.eqv_trans ((shellBumps k).congr heq1) hsb1))
        (Dyad.eqv_trans (scaleDown_of_gt_pow (2 ^ k) hs_f2 hgt_pow) (Dyad.eqv_symm heq1)))
  cases hc2 : Dyad.leb x Dyad.two with
  | true =>
    have hgx := DyadHomeo.genX_of_le_two (Dyad.leb_true_iff.mp hc2)
    have hlt : Dyad.Lt (Dyad.half x) x := by
      simp only [Dyad.Lt, Dyad.half, Dyad.Le, Dyad.one] at hx ⊢
      have hp := Dyad.pow2_pos_int x.exp; rw [Int.pow_succ]
      exact Int.mul_lt_mul_of_pos_left (by omega) (by omega : (0 : Int) < x.num)
    exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans hfix_all hgx)) (Dyad.eqv_refl _)).mp hlt
  | false =>
    have hgx := DyadHomeo.genX_of_gt_two (Dyad.leb_false_iff.mp hc2)
    have hlt : Dyad.Lt (Dyad.subOne x) x := by
      unfold Dyad.Lt Dyad.subOne; dsimp only
      exact Int.mul_lt_mul_of_pos_right (by have := Dyad.pow2_pos_int x.exp; omega) (Dyad.pow2_pos_int x.exp)
    exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans hfix_all hgx)) (Dyad.eqv_refl _)).mp hlt

theorem expBHomeo_pow_step (k j : Nat) (hj : j ≤ 2 ^ k) :
    Dyad.Eqv ((expBHomeo k).fwd ⟨1, j⟩) ⟨1, j + 1⟩ := by
  have hs_f2 := unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hle2 : Dyad.Le ⟨1, j⟩ Dyad.two := by unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int j; omega
  have hsb_fix : Dyad.Eqv ((shellBumps k).fwd ⟨1, j⟩) ⟨1, j⟩ := by
    by_cases hlt : j < 2 ^ k
    · have hsh := (shellBumps_spec k).2.2.2 j hlt ⟨1, j⟩ (Dyad.unitPow_lt_succ j) (Dyad.le_refl _)
      have hsd := scaleDown_of_pos_le_pow j (unitSupport_rightHalf unitSupport_genFc) (Dyad.zero_lt_unitPow j) (Dyad.le_refl _)
      have hsc1 : Dyad.Eqv (Dyad.scale2 ⟨1, j⟩ (j : Int)) Dyad.one := by unfold Dyad.Eqv Dyad.scale2 Dyad.one; dsimp only; simp
      have hback : Dyad.Eqv (Dyad.scale2 Dyad.one (-(j : Int))) ⟨1, j⟩ := by
        simpa [Dyad.one, Nat.zero_add] using Dyad.scale2_neg_nat_shift Dyad.one j
      exact Dyad.eqv_trans hsh (Dyad.eqv_trans hsd.1
        (Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.eqv_trans ((rightHalf DyadHomeo.genFc).congr hsc1) rightHalf_genFc_one)) hback))
    · have hjeq : j = 2 ^ k := by omega
      subst hjeq
      exact (shellBumps_spec k).2.1 ⟨1, 2 ^ k⟩ (Dyad.zero_lt_unitPow (2 ^ k)) (Dyad.le_refl _)
  have hf2_fix : Dyad.Eqv ((scaleDown (2 ^ k) (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd ⟨1, j⟩) ⟨1, j⟩ := by
    by_cases hlt : j < 2 ^ k
    · apply scaleDown_of_gt_pow (2 ^ k) hs_f2
      unfold Dyad.Lt; dsimp only
      have hsub : 2 ^ k = j + (2 ^ k - j) := by omega
      rw [hsub, Int.pow_add]
      have hs' : 2 ^ k - j = (2 ^ k - j - 1) + 1 := by omega
      have h2 : (1 : Int) < (2 ^ (2 ^ k - j) : Int) := by rw [hs', Int.pow_succ]; have := Dyad.pow2_pos_int (2 ^ k - j - 1); omega
      simpa [Int.mul_one] using Int.mul_lt_mul_of_pos_left h2 (Dyad.pow2_pos_int j)
    · have hjeq : j = 2 ^ k := by omega
      subst hjeq
      have hsd := scaleDown_of_pos_le_pow (2 ^ k) hs_f2 (Dyad.zero_lt_unitPow (2 ^ k)) (Dyad.le_refl _)
      have hsc1 : Dyad.Eqv (Dyad.scale2 ⟨1, 2 ^ k⟩ ((2 ^ k : Nat) : Int)) Dyad.one := by unfold Dyad.Eqv Dyad.scale2 Dyad.one; dsimp only; simp
      have hf1 : Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).fwd Dyad.one) Dyad.one := by
        unfold DyadHomeo.comp; dsimp only
        exact Dyad.eqv_trans (DyadHomeo.genFc.congr genFc_one) genFc_one
      have hback : Dyad.Eqv (Dyad.scale2 Dyad.one (-((2 ^ k : Nat) : Int))) ⟨1, 2 ^ k⟩ := by
        simpa [Dyad.one, Nat.zero_add] using Dyad.scale2_neg_nat_shift Dyad.one (2 ^ k)
      exact Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.eqv_trans ((DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc).congr hsc1) hf1)) hback)
  unfold expBHomeo DyadHomeo.comp; dsimp only
  exact Dyad.eqv_trans (DyadHomeo.genX.congr (Dyad.eqv_trans ((scaleDown (2 ^ k) _).congr hsb_fix) hf2_fix)) (DyadHomeo.genX_of_le_two hle2)

theorem expBHomeo_orbit_transient (k j : Nat) (hj : j ≤ 2 ^ k + 1) :
    Dyad.Eqv ((DyadHomeo.iter (expBHomeo k) j).fwd Dyad.one) ⟨1, j⟩ := by
  induction j with
  | zero => exact Dyad.eqv_refl _
  | succ m ih => exact Dyad.eqv_trans ((expBHomeo k).congr (ih (by omega))) (expBHomeo_pow_step k m (by omega))

theorem expBHomeo_germ_step (k : Nat) {x : Dyad}
    (hlo : Dyad.Lt ⟨1, 2 ^ k + 2⟩ x) (hhi : Dyad.Le x ⟨1, 2 ^ k + 1⟩) :
    Dyad.Eqv ((expBHomeo k).fwd x) (Dyad.add (Dyad.scale2 x (-2)) ⟨5, 2 ^ k + 4⟩) ∧
    Dyad.Lt ⟨1, 2 ^ k + 2⟩ ((expBHomeo k).fwd x) ∧
    Dyad.Le ((expBHomeo k).fwd x) ⟨1, 2 ^ k + 1⟩ := by
  let N := 2 ^ k
  have hx0 := Dyad.lt_trans (Dyad.zero_lt_unitPow (N + 2)) hlo
  have hleN : Dyad.Le x ⟨1, N⟩ := Dyad.le_trans hhi (Dyad.unitPow_le_unitPow (show N ≤ N + 1 by omega))
  have hsb := (shellBumps_spec k).2.1 x hx0 hleN
  have hs_f2 := unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hsd := scaleDown_of_pos_le_pow N hs_f2 hx0 hleN
  have ht_lo : Dyad.Lt ⟨1, 2⟩ (Dyad.scale2 x (N : Int)) := by
    simp only [Dyad.Lt, Dyad.scale2] at hlo ⊢; rw [Int.pow_add] at hlo
    have : x.num * (2 ^ N : Int) * (2 ^ 2 : Int) = x.num * ((2 ^ N : Int) * (2 ^ 2 : Int)) := Int.mul_assoc _ _ _
    rw [this]; exact hlo
  have ht_hi : Dyad.Le (Dyad.scale2 x (N : Int)) ⟨1, 1⟩ := by
    simp only [Dyad.Le, Dyad.scale2] at hhi ⊢; rw [Int.pow_add] at hhi
    have : x.num * (2 ^ N : Int) * (2 ^ 1 : Int) = x.num * ((2 ^ N : Int) * (2 ^ 1 : Int)) := Int.mul_assoc _ _ _
    rw [this]; exact hhi
  have hsd_val : Dyad.Eqv ((scaleDown N (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd x)
                          (Dyad.add (Dyad.half x) ⟨5, N + 3⟩) := by
    refine Dyad.eqv_trans hsd.1 (Dyad.eqv_trans (Dyad.scale2_congr (-(N : Int)) (F2_germ_eval ht_lo ht_hi)) ?_)
    refine Dyad.eqv_trans (Dyad.scale2_add_dyad _ _ (-(N : Int))) (Dyad.add_congr ?_ ?_)
    · refine Dyad.eqv_trans (Dyad.scale2_neg_nat_shift (Dyad.half (Dyad.scale2 x (N : Int))) N) ?_
      unfold Dyad.Eqv Dyad.half Dyad.scale2; dsimp only
      rw [Int.pow_add (2 : Int) (x.exp + 1) N, Int.mul_assoc, Int.mul_comm (2 ^ N : Int) (2 ^ (x.exp + 1) : Int), ← Int.mul_assoc]
    · refine Dyad.eqv_trans (Dyad.scale2_neg_nat_shift ⟨5, 3⟩ N) ?_
      unfold Dyad.Eqv; dsimp only; rw [Nat.add_comm]
  have hle2 : Dyad.Le ((scaleDown N (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).fwd x) Dyad.two :=
    Dyad.le_trans hsd.2.2 (by unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int N; omega)
  have hmain : Dyad.Eqv ((expBHomeo k).fwd x) (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) := by
    unfold expBHomeo DyadHomeo.comp; dsimp only
    have h1 := DyadHomeo.genX.congr ((scaleDown N (DyadHomeo.comp DyadHomeo.genFc DyadHomeo.genFc)).congr hsb)
    exact Dyad.eqv_trans (Dyad.eqv_trans h1 (DyadHomeo.genX_of_le_two hle2))
      (Dyad.eqv_trans (Dyad.half_congr hsd_val) (Dyad.half_add_half _ _))
  have hgt_rhs : Dyad.Lt ⟨1, N + 2⟩ (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) := by
    have h3 : Dyad.Lt (Dyad.add (Dyad.scale2 ⟨1, N + 2⟩ (-2)) ⟨5, N + 4⟩) (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) :=
      (Dyad.lt_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp (Dyad.add_lt_add_left ⟨5, N + 4⟩ (Dyad.scale2_lt_scale2 (-2) hlo))
    have hsum := Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl ⟨1, N + 4⟩) (Dyad.eqv_refl ⟨5, N + 4⟩)) (Dyad.add_same_exp 1 5 (N + 4))
    have h4 : Dyad.Lt ⟨1, N + 2⟩ ⟨6, N + 4⟩ := by
      unfold Dyad.Lt; dsimp only; rw [show N + 4 = (N + 2) + 2 by omega, Int.pow_add]
      have h4' : (2 ^ 2 : Int) = 4 := rfl; rw [h4']; have := Dyad.pow2_pos_int (N + 2); omega
    exact Dyad.lt_trans ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsum)).mp h4) h3
  have hle_rhs : Dyad.Le (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) ⟨1, N + 1⟩ := by
    have h3 : Dyad.Le (Dyad.add (Dyad.scale2 x (-2)) ⟨5, N + 4⟩) (Dyad.add (Dyad.scale2 ⟨1, N + 1⟩ (-2)) ⟨5, N + 4⟩) :=
      (Dyad.le_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp (Dyad.add_le_add_left ⟨5, N + 4⟩ (Dyad.scale2_le_scale2 (-2) hhi))
    have hsc : Dyad.Eqv (Dyad.scale2 ⟨1, N + 1⟩ (-2)) ⟨2, N + 4⟩ := by
      change Dyad.Eqv ⟨1, N + 1 + 1 + 1⟩ ⟨2, N + 4⟩; unfold Dyad.Eqv; dsimp only
      rw [show N + 4 = (N + 1 + 1 + 1) + 1 by omega, Int.pow_succ, Int.one_mul, Int.mul_comm]
    have hsum := Dyad.eqv_trans (Dyad.add_congr hsc (Dyad.eqv_refl ⟨5, N + 4⟩)) (Dyad.add_same_exp 2 5 (N + 4))
    have h4 : Dyad.Le ⟨7, N + 4⟩ ⟨1, N + 1⟩ := by
      unfold Dyad.Le; dsimp only; rw [show N + 4 = (N + 1) + 3 by omega, Int.pow_add (2 : Int) (N + 1) 3]
      have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]; have := Dyad.pow2_pos_int (N + 1); omega
    exact Dyad.le_trans h3 ((Dyad.le_congr (Dyad.eqv_symm hsum) (Dyad.eqv_refl _)).mp h4)
  exact ⟨hmain, (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hmain)).mp hgt_rhs,
                (Dyad.le_congr (Dyad.eqv_symm hmain) (Dyad.eqv_refl _)).mp hle_rhs⟩

theorem expBHomeo_shell_triples (k j : Nat) (hj : j < 2 ^ k) :
    Dyad.Eqv ((expBHomeo k).fwd ⟨5, j + 3⟩) ⟨12, j + 5⟩ ∧
    Dyad.Eqv ((expBHomeo k).fwd ⟨7, j + 3⟩) ⟨15, j + 5⟩ ∧
    Dyad.Eqv ((expBHomeo k).fwd ⟨1, j⟩) ⟨16, j + 5⟩ := by
  have hs_f2 := unitSupport_comp unitSupport_genFc unitSupport_genFc
  have hpow_j := Dyad.unitPow_le_unitPow (show j + 1 ≤ 2 ^ k by omega)
  have eval_in_shell : ∀ (r outN : Int) (outE : Nat),
      4 < r → r ≤ 8 →
      Dyad.Eqv ((rightHalf DyadHomeo.genFc).fwd ⟨r, 3⟩) ⟨outN, outE⟩ →
      Dyad.Eqv ((expBHomeo k).fwd ⟨r, j + 3⟩) ⟨outN, j + outE + 1⟩ := by
    intro r outN outE hr4 hr8 hrh
    have hlo : Dyad.Lt ⟨1, j + 1⟩ ⟨r, j + 3⟩ := by
      unfold Dyad.Lt; dsimp only; rw [show j + 3 = (j + 1) + 2 by omega, Int.pow_add]
      have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4, Int.one_mul, Int.mul_comm r]
      exact Int.mul_lt_mul_of_pos_left (by omega : (4 : Int) < r) (Dyad.pow2_pos_int (j + 1))
    have hhi : Dyad.Le ⟨r, j + 3⟩ ⟨1, j⟩ := by
      unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h8 : (2 ^ 3 : Int) = 8 := rfl
      rw [h8, Int.one_mul, Int.mul_comm r]
      exact Int.mul_le_mul_of_nonneg_left (by omega : r ≤ 8) (Int.le_of_lt (Dyad.pow2_pos_int j))
    have hsh := (shellBumps_spec k).2.2.2 j hj ⟨r, j + 3⟩ hlo hhi
    have hsd := scaleDown_of_pos_le_pow j (unitSupport_rightHalf unitSupport_genFc) (by unfold Dyad.Lt Dyad.zero; dsimp only; omega) hhi
    have hsc_in : Dyad.Eqv (Dyad.scale2 ⟨r, j + 3⟩ (j : Int)) ⟨r, 3⟩ := by
      unfold Dyad.Eqv Dyad.scale2; dsimp only; rw [Int.pow_add, Int.mul_assoc, Int.mul_comm (2 ^ j : Int) (2 ^ 3 : Int), ← Int.mul_assoc]
    have hsb_val : Dyad.Eqv ((shellBumps k).fwd ⟨r, j + 3⟩) ⟨outN, j + outE⟩ := by
      have h1 := Dyad.eqv_trans hsh hsd.1
      have h2 := Dyad.scale2_congr (-(j : Int)) (Dyad.eqv_trans ((rightHalf DyadHomeo.genFc).congr hsc_in) hrh)
      have h3 := Dyad.scale2_neg_nat_shift ⟨outN, outE⟩ j
      have h4 : Dyad.Eqv ⟨outN, outE + j⟩ ⟨outN, j + outE⟩ := by unfold Dyad.Eqv; dsimp only; rw [Nat.add_comm]
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4))
    have hsb_le1 : Dyad.Le ⟨r, j + 3⟩ Dyad.one := Dyad.le_trans hhi (by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int j; omega)
    have hf2_fix := scaleDown_of_gt_pow (2 ^ k) hs_f2 (((shellBumps_spec k).2.2.1 ⟨r, j + 3⟩ (Dyad.lt_of_le_of_lt hpow_j hlo) hsb_le1).1)
    have hsb_le2 : Dyad.Le ((shellBumps k).fwd ⟨r, j + 3⟩) Dyad.two :=
      Dyad.le_trans ((shellBumps_spec k).1.2 ⟨r, j + 3⟩ (by unfold Dyad.Lt Dyad.zero; dsimp only; omega) hsb_le1).2
        (by unfold Dyad.Le Dyad.one Dyad.two; decide)
    unfold expBHomeo DyadHomeo.comp; dsimp only
    exact Dyad.eqv_trans (Dyad.eqv_trans (DyadHomeo.genX.congr hf2_fix) (DyadHomeo.genX_of_le_two hsb_le2)) (Dyad.half_congr hsb_val)
  refine ⟨?_, ?_, ?_⟩
  · refine Dyad.eqv_trans (eval_in_shell 5 3 2 (by omega) (by omega) rightHalf_genFc_five_eighths) ?_
    unfold Dyad.Eqv; dsimp only; rw [show j + 5 = (j + 2 + 1) + 2 by omega, Int.pow_add]
    have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; omega
  · exact eval_in_shell 7 15 4 (by omega) (by omega) rightHalf_genFc_seven_eighths
  · refine Dyad.eqv_trans (expBHomeo_pow_step k j (Nat.le_of_lt hj)) ?_
    unfold Dyad.Eqv; dsimp only; rw [show j + 5 = (j + 1) + 4 by omega, Int.pow_add]
    have h16 : (2 ^ 4 : Int) = 16 := rfl; rw [h16]; omega

theorem expBHomeo_no_piece_covers_two_transient (k j1 j2 : Nat)
    (hj1 : j1 < j2) (hj2 : j2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (expBHomeo k)) (h1 : pc.InDom ⟨1, j1⟩) (h2 : pc.InDom ⟨1, j2⟩) : False := by
  have hpow_j2 := Dyad.unitPow_le_unitPow (show j1 + 1 ≤ j2 by omega)
  have hu1_gt : Dyad.Lt ⟨1, j2⟩ ⟨5, j1 + 3⟩ := by
    refine Dyad.lt_of_le_of_lt hpow_j2 ?_; unfold Dyad.Lt; dsimp only
    rw [show j1 + 3 = (j1 + 1) + 2 by omega, Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
    have := Dyad.pow2_pos_int (j1 + 1); omega
  have hu1_le : Dyad.Le ⟨5, j1 + 3⟩ ⟨1, j1⟩ := by
    unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
    have := Dyad.pow2_pos_int j1; omega
  have hu2_gt : Dyad.Lt ⟨1, j2⟩ ⟨7, j1 + 3⟩ :=
    Dyad.lt_trans hu1_gt (by unfold Dyad.Lt; dsimp only; have := Dyad.pow2_pos_int (j1 + 3); omega)
  have hu2_le : Dyad.Le ⟨7, j1 + 3⟩ ⟨1, j1⟩ := by
    unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
    have := Dyad.pow2_pos_int j1; omega
  have htr := expBHomeo_shell_triples k j1 (Nat.lt_trans hj1 hj2)
  have hv1 := Dyad.eqv_trans (Dyad.eqv_symm (hs _ (mergedBitPiece_inDom_between h2 h1 hu1_gt hu1_le))) htr.1
  have hv2 := Dyad.eqv_trans (Dyad.eqv_symm (hs _ (mergedBitPiece_inDom_between h2 h1 hu2_gt hu2_le))) htr.2.1
  have hv3 := Dyad.eqv_trans (Dyad.eqv_symm (hs _ h1)) htr.2.2
  have h8 : Dyad.Eqv ⟨1, j1⟩ ⟨8, j1 + 3⟩ := by
    unfold Dyad.Eqv; dsimp only; rw [Int.pow_add, Int.one_mul, Int.mul_comm (8 : Int)]; rfl
  have hdx32 := Dyad.eqv_trans (Dyad.sub_congr h8 (Dyad.eqv_refl _)) (Dyad.sub_same_exp 8 7 (j1 + 3))
  have hsl_eq : Dyad.Eqv (Dyad.scale2 ⟨1, j1 + 3⟩ pc.slope) ⟨1, j1 + 3 + 2⟩ :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx32))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hv3 hv2) (Dyad.sub_same_exp 16 15 (j1 + 5))))
  have hsl_neg2 : pc.slope = -2 := Dyad.scale2_unit_eqv_shift hsl_eq
  have hdx31 := Dyad.eqv_trans (Dyad.sub_congr h8 (Dyad.eqv_refl _)) (Dyad.sub_same_exp 8 5 (j1 + 3))
  have hcontra : Dyad.Eqv (Dyad.scale2 ⟨3, j1 + 3⟩ (-2)) ⟨4, j1 + 5⟩ :=
    Dyad.eqv_trans (by rw [← hsl_neg2]; exact Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx31))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hv3 hv1) (Dyad.sub_same_exp 16 12 (j1 + 5))))
  have hsc3 : Dyad.scale2 ⟨3, j1 + 3⟩ (-2) = ⟨3, j1 + 5⟩ := rfl
  rw [hsc3] at hcontra; unfold Dyad.Eqv at hcontra; dsimp only at hcontra
  have := Dyad.pow2_pos_int (j1 + 5); omega

/-- Core `NB` leakage lemma for `expBHomeo k`: wrapping `expBHomeo k` in `nativeBetaBridge`
    leaks ALL `2^k` transient shells onto `{⟨2, j⟩ | j < 2^k} ⊂ (0, 2]` (forcing slope `-3` on
    each shell's right sub-segment and contradicting the left sub-segment)! -/
theorem nb_expBHomeo_no_piece_covers_two_shells (k j1 j2 : Nat)
    (hj1 : j1 < j2) (hj2 : j2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (DyadHomeo.nativeBetaBridge (expBHomeo k)))
    (h1 : pc.InDom ⟨2, j1⟩) (h2 : pc.InDom ⟨2, j2⟩) : False := by
  have hle2_j : ∀ j, Dyad.Le ⟨2, j⟩ Dyad.two := by
    intro j; unfold Dyad.Le Dyad.two; dsimp only; have := Dyad.pow2_pos_int j; omega
  have hle2_5 : Dyad.Le ⟨5, j1 + 2⟩ Dyad.two := by
    unfold Dyad.Le Dyad.two; dsimp only; rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
    have := Dyad.pow2_pos_int j1; omega
  have hle2_7 : Dyad.Le ⟨7, j1 + 2⟩ Dyad.two := by
    unfold Dyad.Le Dyad.two; dsimp only; rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
    have := Dyad.pow2_pos_int j1; omega
  have hpow_j2 : Dyad.Le ⟨2, j2⟩ ⟨2, j1 + 1⟩ := by
    have h1' := Dyad.unitPow_le_unitPow (show j1 + 1 ≤ j2 by omega)
    unfold Dyad.Le at h1' ⊢; dsimp only at h1' ⊢; omega
  have hu1_gt : Dyad.Lt ⟨2, j2⟩ ⟨5, j1 + 2⟩ := by
    refine Dyad.lt_of_le_of_lt hpow_j2 ?_; unfold Dyad.Lt; dsimp only
    rw [show j1 + 2 = (j1 + 1) + 1 by omega, Int.pow_succ]; have := Dyad.pow2_pos_int (j1 + 1); omega
  have hu1_le : Dyad.Le ⟨5, j1 + 2⟩ ⟨2, j1⟩ := by
    unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
    have := Dyad.pow2_pos_int j1; omega
  have hu2_gt : Dyad.Lt ⟨2, j2⟩ ⟨7, j1 + 2⟩ :=
    Dyad.lt_trans hu1_gt (by unfold Dyad.Lt; dsimp only; have := Dyad.pow2_pos_int (j1 + 2); omega)
  have hu2_le : Dyad.Le ⟨7, j1 + 2⟩ ⟨2, j1⟩ := by
    unfold Dyad.Le; dsimp only; rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
    have := Dyad.pow2_pos_int j1; omega
  have htr := expBHomeo_shell_triples k j1 (Nat.lt_trans hj1 hj2)
  have hhalf_2 : Dyad.Eqv (Dyad.half ⟨2, j1⟩) ⟨1, j1⟩ := by
    unfold Dyad.Eqv Dyad.half; dsimp only; rw [Int.pow_succ, Int.one_mul, Int.mul_comm]
  have hv1 : Dyad.Eqv (pc.apply ⟨5, j1 + 2⟩) ⟨12, j1 + 5⟩ :=
    Dyad.eqv_trans (Dyad.eqv_symm (hs _ (mergedBitPiece_inDom_between h2 h1 hu1_gt hu1_le)))
      (Dyad.eqv_trans (DyadHomeo.nativeBetaBridge_of_le_two (expBHomeo k) hle2_5) htr.1)
  have hv2 : Dyad.Eqv (pc.apply ⟨7, j1 + 2⟩) ⟨15, j1 + 5⟩ :=
    Dyad.eqv_trans (Dyad.eqv_symm (hs _ (mergedBitPiece_inDom_between h2 h1 hu2_gt hu2_le)))
      (Dyad.eqv_trans (DyadHomeo.nativeBetaBridge_of_le_two (expBHomeo k) hle2_7) htr.2.1)
  have hv3 : Dyad.Eqv (pc.apply ⟨2, j1⟩) ⟨16, j1 + 5⟩ :=
    Dyad.eqv_trans (Dyad.eqv_symm (hs _ h1))
      (Dyad.eqv_trans (DyadHomeo.nativeBetaBridge_of_le_two (expBHomeo k) (hle2_j j1))
        (Dyad.eqv_trans ((expBHomeo k).congr hhalf_2) htr.2.2))
  have h8 : Dyad.Eqv ⟨2, j1⟩ ⟨8, j1 + 2⟩ := by
    unfold Dyad.Eqv; dsimp only; rw [Int.pow_add]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; omega
  have hdx32 := Dyad.eqv_trans (Dyad.sub_congr h8 (Dyad.eqv_refl _)) (Dyad.sub_same_exp 8 7 (j1 + 2))
  have hsl_eq : Dyad.Eqv (Dyad.scale2 ⟨1, j1 + 2⟩ pc.slope) ⟨1, j1 + 2 + 3⟩ :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx32))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hv3 hv2) (Dyad.sub_same_exp 16 15 (j1 + 5))))
  have hsl_neg3 : pc.slope = -3 := Dyad.scale2_unit_eqv_shift hsl_eq
  have hdx31 := Dyad.eqv_trans (Dyad.sub_congr h8 (Dyad.eqv_refl _)) (Dyad.sub_same_exp 8 5 (j1 + 2))
  have hcontra : Dyad.Eqv (Dyad.scale2 ⟨3, j1 + 2⟩ (-3)) ⟨4, j1 + 5⟩ :=
    Dyad.eqv_trans (by rw [← hsl_neg3]; exact Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx31))
      (Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc _ _))
        (Dyad.eqv_trans (Dyad.sub_congr hv3 hv1) (Dyad.sub_same_exp 16 12 (j1 + 5))))
  have hsc3 : Dyad.scale2 ⟨3, j1 + 2⟩ (-3) = ⟨3, j1 + 5⟩ := rfl
  rw [hsc3] at hcontra; unfold Dyad.Eqv at hcontra; dsimp only at hcontra
  have := Dyad.pow2_pos_int (j1 + 5); omega

theorem bfBridge_iter_one (w : DyadHomeo) (m : Nat) :
    Dyad.Eqv ((DyadHomeo.iter (DyadHomeo.betaFreeBridge w) m).fwd Dyad.one) ⟨1, m⟩ := by
  induction m with
  | zero => exact Dyad.eqv_refl _
  | succ t ih =>
    have hle1 : Dyad.Le ⟨1, t⟩ Dyad.one := by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int t; omega
    exact Dyad.eqv_trans ((DyadHomeo.betaFreeBridge w).congr ih) (DyadHomeo.betaFreeBridge_of_le_one w hle1)

/-- **Headline Theorem 5 (`theorem_bf_firewall_shields_expRocket_in_opNet` — choice-free)**:
    On the `5k + 13`-gate `BridgeFSLP` `shieldedExpBFSLP k`:
    1. Raw `expBFSLP k` (gate `5k + 10`) satisfies `(H1)`, marches `2^k` distinct transient pieces
       (`≥ 2^k` entries in EVERY sound `MergedBitPiece` table covering `{2^{-j} | j < 2^k}`), and
       captures forever inside `(2^{-(2^k+2)}, 2^{-(2^k+1)}]`;
    2. Wrapping inside `betaFreeBridge` (`BF`, gate `5k + 11`) COLLAPSES `(0, 1]` to **`1` piece**
       (`W_fused = 1`, `x ↦ x/2`), capturing the live `x = 1` orbit from step `0` (`B(1) = 0`);
    3. Wrapping inside `nativeBetaBridge` (`NB`, gate `5k + 12`) LEAKS ALL **`2^k` pieces** on `(0, 2]`
       (and **`≥ 2^k - 1` pieces** strictly inside `(0, 1]`)! -/
theorem theorem_bf_firewall_shields_expRocket_in_opNet (k : Nat) :
    let S := shieldedExpBFSLP k
    let g := evalBridgeFSLP S (5 * k + 10)
    let gBF := evalBridgeFSLP S (5 * k + 11)
    let gNB := evalBridgeFSLP S (5 * k + 12)
    let bfTbl : List MergedBitPiece := [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩]
    S.length = 5 * k + 13 ∧
    -- (1) Raw `expBFSLP k`: `(H1)` + `≥ 2^k` transient pieces
    (∀ x : Dyad, Dyad.Le Dyad.one x → Dyad.Lt (g.fwd x) x) ∧
    (∀ j : Nat, j ≤ 2 ^ k + 1 → Dyad.Eqv ((DyadHomeo.iter g j).fwd Dyad.one) ⟨1, j⟩) ∧
    (∀ tbl : List MergedBitPiece,
      TableSound tbl g →
      (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨1, j⟩).isSome = true) →
      2 ^ k ≤ tbl.length) ∧
    -- (2) `BF` (`betaFreeBridge (expBFSLP k)`): `W_fused = 1`, `B(1) = 0`!
    (bfTbl.length = 1 ∧
     TableSound bfTbl gBF ∧
     (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
       ∃ y, evalMergedTable bfTbl x = some y ∧ Dyad.Eqv y (Dyad.half x)) ∧
     (∀ m : Nat,
       let xm := (DyadHomeo.iter gBF m).fwd Dyad.one
       Dyad.Eqv xm ⟨1, m⟩ ∧ (⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩ : MergedBitPiece).InDom xm)) ∧
    -- (3) `NB` (`nativeBetaBridge (expBFSLP k)`): leaks `≥ 2^k` pieces on `(0, 2]` and `≥ 2^k - 1` on `(0, 1]`!
    (∀ tbl : List MergedBitPiece,
      TableSound tbl gNB →
      (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨2, j⟩).isSome = true) →
      2 ^ k ≤ tbl.length) ∧
    (∀ tbl : List MergedBitPiece,
      TableSound tbl gNB →
      (∀ j : Nat, j < 2 ^ k - 1 → (evalMergedTable tbl ⟨1, j⟩).isSome = true) →
      2 ^ k - 1 ≤ tbl.length) := by
  dsimp only
  rcases evalBridgeFSLP_shieldedExp_gates k with ⟨hg, hBF, hNB⟩
  refine ⟨shieldedExpBFSLP_length k, ?_, ?_, ?_, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact (Dyad.lt_congr (Dyad.eqv_symm (hg x)) (Dyad.eqv_refl _)).mp (expBHomeo_H1 k x hx)
  · intro j hj
    exact Dyad.eqv_trans (homeoEqv_iter hg j Dyad.one) (expBHomeo_orbit_transient k j hj)
  · intro tbl hsound hcov
    have hsound' : TableSound tbl (expBHomeo k) := fun pc hpc x hx =>
      Dyad.eqv_trans (Dyad.eqv_symm (hg x)) (hsound pc hpc x hx)
    exact length_ge_of_inj_into (2 ^ k) tbl (fun j => pickPiece tbl ⟨1, j⟩)
      (fun j hj => (pickPiece_spec (hcov j hj)).1)
      (fun i j hi hj hne heq => by
        have spi := pickPiece_spec (hcov i hi); have spj := pickPiece_spec (hcov j hj)
        have hdom_j : (pickPiece tbl ⟨1, i⟩).InDom ⟨1, j⟩ := by dsimp only at heq; rw [heq]; exact spj.2
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact expBHomeo_no_piece_covers_two_transient k i j hlt hj (hsound' _ spi.1) spi.2 hdom_j
        | inr hgt => exact expBHomeo_no_piece_covers_two_transient k j i hgt hi (hsound' _ spi.1) hdom_j spi.2)
  · intro pc hmem x hx
    cases hmem with
    | head =>
      have h1 := Dyad.eqv_trans (hBF x) (DyadHomeo.betaFreeBridge_of_le_one (expBHomeo k) hx.2)
      refine Dyad.eqv_trans h1 ?_
      unfold MergedBitPiece.apply; dsimp only
      exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))
    | tail _ hm => cases hm
  · intro x h0 h1
    have hb : (⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩ : MergedBitPiece).inDomBool x = true :=
      (MergedBitPiece.inDomBool_true_iff _ x).mpr ⟨h0, h1⟩
    refine ⟨(⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩ : MergedBitPiece).apply x, ?_, ?_⟩
    · unfold evalMergedTable MergedBitPiece.applyOpt; rw [hb]; rfl
    · unfold MergedBitPiece.apply; dsimp only; exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x)
  · intro m
    have heq := Dyad.eqv_trans (homeoEqv_iter hBF m Dyad.one) (bfBridge_iter_one (expBHomeo k) m)
    have hle1 : Dyad.Le ⟨1, m⟩ Dyad.one := by unfold Dyad.Le Dyad.one; dsimp only; have := Dyad.pow2_pos_int m; omega
    exact ⟨heq,
           (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (Dyad.zero_lt_unitPow m),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hle1⟩
  · intro tbl hsound hcov
    have hsound' : TableSound tbl (DyadHomeo.nativeBetaBridge (expBHomeo k)) := fun pc hpc x hx =>
      Dyad.eqv_trans (Dyad.eqv_symm (hNB x)) (hsound pc hpc x hx)
    exact length_ge_of_inj_into (2 ^ k) tbl (fun j => pickPiece tbl ⟨2, j⟩)
      (fun j hj => (pickPiece_spec (hcov j hj)).1)
      (fun i j hi hj hne heq => by
        have spi := pickPiece_spec (hcov i hi); have spj := pickPiece_spec (hcov j hj)
        have hdom_j : (pickPiece tbl ⟨2, i⟩).InDom ⟨2, j⟩ := by dsimp only at heq; rw [heq]; exact spj.2
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact nb_expBHomeo_no_piece_covers_two_shells k i j hlt hj (hsound' _ spi.1) spi.2 hdom_j
        | inr hgt => exact nb_expBHomeo_no_piece_covers_two_shells k j i hgt hi (hsound' _ spi.1) hdom_j spi.2)
  · intro tbl hsound hcov
    have hsound' : TableSound tbl (DyadHomeo.nativeBetaBridge (expBHomeo k)) := fun pc hpc x hx =>
      Dyad.eqv_trans (Dyad.eqv_symm (hNB x)) (hsound pc hpc x hx)
    have h2_eq_1 : ∀ j : Nat, Dyad.Eqv ⟨2, j + 1⟩ ⟨1, j⟩ := by
      intro j; unfold Dyad.Eqv; dsimp only; rw [Int.pow_succ, Int.one_mul, Int.mul_comm]
    exact length_ge_of_inj_into (2 ^ k - 1) tbl (fun j => pickPiece tbl ⟨1, j⟩)
      (fun j hj => (pickPiece_spec (hcov j hj)).1)
      (fun i j hi hj hne heq => by
        have spi := pickPiece_spec (hcov i hi); have spj := pickPiece_spec (hcov j hj)
        have hdom_j : (pickPiece tbl ⟨1, i⟩).InDom ⟨1, j⟩ := by dsimp only at heq; rw [heq]; exact spj.2
        have hdom2_i : (pickPiece tbl ⟨1, i⟩).InDom ⟨2, i + 1⟩ := by
          refine ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (h2_eq_1 i))).mp spi.2.1, ?_⟩
          cases hhi : (pickPiece tbl ⟨1, i⟩).hi with
          | none => trivial
          | some u =>
            have h := spi.2.2; rw [hhi] at h
            exact (Dyad.le_congr (Dyad.eqv_symm (h2_eq_1 i)) (Dyad.eqv_refl _)).mp h
        have hdom2_j : (pickPiece tbl ⟨1, i⟩).InDom ⟨2, j + 1⟩ := by
          refine ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (h2_eq_1 j))).mp hdom_j.1, ?_⟩
          cases hhi : (pickPiece tbl ⟨1, i⟩).hi with
          | none => trivial
          | some u =>
            have h := hdom_j.2; rw [hhi] at h
            exact (Dyad.le_congr (Dyad.eqv_symm (h2_eq_1 j)) (Dyad.eqv_refl _)).mp h
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact nb_expBHomeo_no_piece_covers_two_shells k (i + 1) (j + 1) (by omega) (by omega) (hsound' _ spi.1) hdom2_i hdom2_j
        | inr hgt => exact nb_expBHomeo_no_piece_covers_two_shells k (j + 1) (i + 1) (by omega) (by omega) (hsound' _ spi.1) hdom2_j hdom2_i)

-- =============================================================================
-- SECTION 3B: Exact Pillar-1 Breach Operator `U_M = (x_0 ; X_1)^M` (`M` Distinct Slopes!),
--             `BF` Re-Shielding, & Lazy `FusedDetLCRangeTable` Polynomial-Width Bound
-- =============================================================================

/-- Pillar 1's `dupLamFan(X_0, id)` step operator `x_0 ; lift(X_0) = x_0 ; X_1`. -/
def uStep : DyadHomeo := DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)

/-- `M`-fold distinct-slope staircase `U_M = (x_0 ; X_1)^M` underlying Pillar 1's `W_fused(BF) = 20` breach. -/
def uPow (M : Nat) : DyadHomeo := DyadHomeo.iter uStep M

/-- `k + 5`-gate `BridgeFSLP` realizing `U_{2^k}` at gate `k + 3` and `betaFreeBridge(U_{2^k})` at gate `k + 4`. -/
def uPowFSLPLevels : Nat → List BridgeFSLPGate
  | 0 => [.genx, .genX, .lift 1, .cat 0 2]
  | k + 1 => uPowFSLPLevels k ++ [.cat (k + 3) (k + 3)]

def uPowFSLP (k : Nat) : List BridgeFSLPGate :=
  uPowFSLPLevels k ++ [.bfBridge (k + 3)]

theorem uPowFSLPLevels_length (k : Nat) : (uPowFSLPLevels k).length = k + 4 := by
  induction k with | zero => rfl | succ m ih => simp [uPowFSLPLevels, ih]

theorem uPowFSLP_length (k : Nat) : (uPowFSLP k).length = k + 5 := by
  simp [uPowFSLP, uPowFSLPLevels_length]

theorem evalBridgeFSLP_uPow_levels (k : Nat) :
    HomeoEqv (evalBridgeFSLP (uPowFSLPLevels k) (k + 3)) (uPow (2 ^ k)) := by
  induction k with
  | zero => exact homeoEqv_refl _
  | succ m ih =>
    have hlen := uPowFSLPLevels_length m
    have hg : (uPowFSLPLevels (m + 1)).getD (m + 4) BridgeFSLPGate.id = .cat (m + 3) (m + 3) := by
      unfold uPowFSLPLevels; rw [getD_append_right _ _ (m + 4) BridgeFSLPGate.id (by rw [hlen]; omega), hlen, Nat.sub_self]; rfl
    unfold evalBridgeFSLP evalBridgeFSLPAux
    rw [show m + 1 + 3 = m + 4 by omega, hg]; dsimp only
    rw [if_pos ⟨by omega, by omega⟩]
    unfold uPowFSLPLevels
    rw [evalBridgeFSLPAux_prefix_irrel (uPowFSLPLevels m) _ (m + 4) (m + 3) (by rw [hlen]; omega)]
    have h2s : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold uPow; rw [h2s]
    exact homeoEqv_trans (homeoEqv_comp ih ih) (iter_comp_add uStep (2 ^ m) (2 ^ m))

theorem evalBridgeFSLP_uPow_gates (k : Nat) :
    HomeoEqv (evalBridgeFSLP (uPowFSLP k) (k + 3)) (uPow (2 ^ k)) ∧
    HomeoEqv (evalBridgeFSLP (uPowFSLP k) (k + 4)) (DyadHomeo.betaFreeBridge (uPow (2 ^ k))) := by
  have hlen := uPowFSLPLevels_length k
  have hbase : evalBridgeFSLP (uPowFSLP k) (k + 3) = evalBridgeFSLP (uPowFSLPLevels k) (k + 3) :=
    evalBridgeFSLPAux_prefix_irrel (uPowFSLPLevels k) _ (k + 4) (k + 3) (by rw [hlen]; omega)
  have hg : (uPowFSLP k).getD (k + 4) BridgeFSLPGate.id = .bfBridge (k + 3) := by
    unfold uPowFSLP; rw [getD_append_right _ _ (k + 4) BridgeFSLPGate.id (by rw [hlen]; omega), hlen, Nat.sub_self]; rfl
  refine ⟨by rw [hbase]; exact evalBridgeFSLP_uPow_levels k, ?_⟩
  unfold evalBridgeFSLP evalBridgeFSLPAux; rw [hg]; dsimp only; rw [if_pos (by omega)]
  unfold uPowFSLP
  rw [evalBridgeFSLPAux_prefix_irrel (uPowFSLPLevels k) _ (k + 4) (k + 3) (by rw [hlen]; omega)]
  exact homeoEqv_bfBridge (evalBridgeFSLP_uPow_levels k)

theorem uStep_of_le_half {x : Dyad} (h : Dyad.Le x ⟨1, 1⟩) : Dyad.Eqv (uStep.fwd x) (Dyad.dbl x) := by
  unfold uStep DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans h (by unfold Dyad.Le Dyad.one; decide)
  have h2x1 : Dyad.Le (Dyad.dbl x) Dyad.one := by simp only [Dyad.Le, Dyad.dbl, Dyad.one] at h ⊢; omega
  exact Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr (DyadHomeo.genx_of_le_one hx1))
    (DyadHomeo.lift_of_le_one DyadHomeo.genX h2x1)

theorem uStep_of_gt_half_le_one {x : Dyad} (hlo : Dyad.Lt ⟨1, 1⟩ x) (hhi : Dyad.Le x Dyad.one) :
    Dyad.Eqv (uStep.fwd x) (Dyad.add x ⟨1, 1⟩) := by
  have hpos := Dyad.pow2_pos_int x.exp
  unfold uStep DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genx_of_le_one hhi
  have h2x_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by simp only [Dyad.Lt, Dyad.dbl, Dyad.one] at hlo ⊢; omega
  have hsub_le2 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.two := by
    simp only [Dyad.Le, Dyad.subOne, Dyad.dbl, Dyad.one, Dyad.two] at hhi ⊢; omega
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr h1) (DyadHomeo.lift_of_gt_one DyadHomeo.genX h2x_gt1)
  have h3 := Dyad.eqv_trans h2 (Dyad.addOne_congr (DyadHomeo.genX_of_le_two hsub_le2))
  refine Dyad.eqv_trans h3 ?_
  unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.dbl Dyad.add; dsimp only
  congr 1; rw [Int.pow_succ]; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2']; omega

theorem uStep_of_gt_one_le_two {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv (uStep.fwd x) (Dyad.addOne (Dyad.half x)) := by
  have hpos := Dyad.pow2_pos_int x.exp
  unfold uStep DyadHomeo.comp; dsimp only
  have h1 := DyadHomeo.genx_of_gt_one hlo
  have hx1_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by simp only [Dyad.Lt, Dyad.addOne, Dyad.one] at hlo ⊢; omega
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr h1) (DyadHomeo.lift_of_gt_one DyadHomeo.genX hx1_gt1)
  exact Dyad.eqv_trans h2 (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX.congr (Dyad.subOne_addOne x)) (DyadHomeo.genX_of_le_two hhi)))

theorem uPow_of_le_invPow (m : Nat) {x : Dyad} (h : Dyad.Le x ⟨1, m⟩) :
    Dyad.Eqv ((uPow m).fwd x) (Dyad.scale2 x (m : Int)) := by
  induction m with
  | zero => exact Dyad.eqv_symm (Dyad.scale2_zero x)
  | succ k ih =>
    have hle_k : Dyad.Le x ⟨1, k⟩ := Dyad.le_trans h (Dyad.unitPow_le_unitPow (by omega))
    have hprev := ih hle_k
    have hsc_half : Dyad.Le (Dyad.scale2 x (k : Int)) ⟨1, 1⟩ := by
      simp only [Dyad.Le, Dyad.scale2] at h ⊢
      rw [Int.pow_succ] at h; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2']
      have : x.num * (2 ^ k : Int) * 2 = x.num * ((2 ^ k : Int) * 2) := Int.mul_assoc _ _ _
      rw [this]; exact h
    exact Dyad.eqv_trans (uStep.congr hprev) (Dyad.eqv_trans (uStep_of_le_half hsc_half) (Dyad.dbl_scale2_nat x k))

theorem uPow_on_gt_one_le_two (r : Nat) {a b : Dyad}
    (ha1 : Dyad.Lt Dyad.one a) (ha2 : Dyad.Le a Dyad.two)
    (hb1 : Dyad.Lt Dyad.one b) (hb2 : Dyad.Le b Dyad.two) :
    Dyad.Lt Dyad.one ((uPow r).fwd a) ∧ Dyad.Le ((uPow r).fwd a) Dyad.two ∧
    Dyad.Lt Dyad.one ((uPow r).fwd b) ∧ Dyad.Le ((uPow r).fwd b) Dyad.two ∧
    Dyad.Eqv (Dyad.sub ((uPow r).fwd b) ((uPow r).fwd a)) (Dyad.scale2 (Dyad.sub b a) (-(r : Int))) := by
  induction r with
  | zero => exact ⟨ha1, ha2, hb1, hb2, Dyad.eqv_symm (Dyad.scale2_zero _)⟩
  | succ t ih =>
    rcases ih with ⟨ha1', ha2', hb1', hb2', hdiff⟩
    have hstep_a := uStep_of_gt_one_le_two ha1' ha2'
    have hstep_b := uStep_of_gt_one_le_two hb1' hb2'
    have hgt1_of : ∀ y, Dyad.Lt Dyad.one y → Dyad.Lt Dyad.one (Dyad.addOne (Dyad.half y)) := by
      intro y hy; simp only [Dyad.Lt, Dyad.one, Dyad.addOne, Dyad.half] at hy ⊢; have := Dyad.pow2_pos_int y.exp; omega
    have hle2_of : ∀ y, Dyad.Le y Dyad.two → Dyad.Le (Dyad.addOne (Dyad.half y)) Dyad.two := by
      intro y hy; simp only [Dyad.Le, Dyad.two, Dyad.addOne, Dyad.half] at hy ⊢; rw [Int.pow_succ]; omega
    have hsub_add1 : ∀ p q : Dyad, Dyad.Eqv (Dyad.sub (Dyad.addOne p) (Dyad.addOne q)) (Dyad.sub p q) := fun p q =>
      Dyad.eqv_trans (Dyad.sub_congr (Dyad.addOne_eqv_add_one p) (Dyad.addOne_eqv_add_one q)) (Dyad.sub_add_cancel_right p q Dyad.one)
    have hd1 := Dyad.eqv_trans (Dyad.sub_congr hstep_b hstep_a) (hsub_add1 _ _)
    have hd2 := Dyad.eqv_trans hd1 (Dyad.eqv_symm (Dyad.half_sub_half ((uPow t).fwd b) ((uPow t).fwd a)))
    have hd3 := Dyad.eqv_trans hd2 (Dyad.eqv_trans (Dyad.half_congr hdiff) (Dyad.half_scale2_neg_nat (Dyad.sub b a) t))
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hstep_a)).mp (hgt1_of _ ha1'),
           (Dyad.le_congr (Dyad.eqv_symm hstep_a) (Dyad.eqv_refl _)).mp (hle2_of _ ha2'),
           (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hstep_b)).mp (hgt1_of _ hb1'),
           (Dyad.le_congr (Dyad.eqv_symm hstep_b) (Dyad.eqv_refl _)).mp (hle2_of _ hb2'),
           hd3⟩

theorem uPow_shell_diff (M j : Nat) (hj : j < M) {a b : Dyad}
    (ha_lo : Dyad.Lt ⟨1, j + 1⟩ a) (ha_hi : Dyad.Le a ⟨1, j⟩)
    (hb_lo : Dyad.Lt ⟨1, j + 1⟩ b) (hb_hi : Dyad.Le b ⟨1, j⟩) :
    Dyad.Eqv (Dyad.sub ((uPow M).fwd b) ((uPow M).fwd a))
             (Dyad.scale2 (Dyad.sub b a) (2 * (j : Int) + 1 - (M : Int))) := by
  let r := M - 1 - j
  have hM : M = (j + 1) + r := by omega
  have hsplit : HomeoEqv (uPow M) (DyadHomeo.comp (uPow (j + 1)) (uPow r)) := by
    unfold uPow; rw [hM]; exact homeoEqv_symm (iter_comp_add uStep (j + 1) r)
  have hsc_lo : ∀ x, Dyad.Lt ⟨1, j + 1⟩ x → Dyad.Lt ⟨1, 1⟩ (Dyad.scale2 x (j : Int)) := by
    intro x hx; simp only [Dyad.Lt, Dyad.scale2] at hx ⊢
    rw [Int.pow_succ] at hx; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2']
    have : x.num * (2 ^ j : Int) * 2 = x.num * ((2 ^ j : Int) * 2) := Int.mul_assoc _ _ _
    rw [this]; exact hx
  have hsc_hi : ∀ x, Dyad.Le x ⟨1, j⟩ → Dyad.Le (Dyad.scale2 x (j : Int)) Dyad.one := by
    intro x hx; simp only [Dyad.Le, Dyad.scale2, Dyad.one] at hx ⊢; simpa [Int.mul_one] using hx
  have hja := uPow_of_le_invPow j ha_hi
  have hjb := uPow_of_le_invPow j hb_hi
  have hza : Dyad.Eqv ((uPow (j + 1)).fwd a) (Dyad.add (Dyad.scale2 a (j : Int)) ⟨1, 1⟩) :=
    Dyad.eqv_trans (uStep.congr hja) (uStep_of_gt_half_le_one (hsc_lo a ha_lo) (hsc_hi a ha_hi))
  have hzb : Dyad.Eqv ((uPow (j + 1)).fwd b) (Dyad.add (Dyad.scale2 b (j : Int)) ⟨1, 1⟩) :=
    Dyad.eqv_trans (uStep.congr hjb) (uStep_of_gt_half_le_one (hsc_lo b hb_lo) (hsc_hi b hb_hi))
  have hgt1_half : ∀ y, Dyad.Lt ⟨1, 1⟩ y → Dyad.Lt Dyad.one (Dyad.add y ⟨1, 1⟩) := by
    intro y hy; have := Dyad.pow2_pos_int y.exp; simp only [Dyad.Lt, Dyad.one, Dyad.add] at hy ⊢
    rw [Int.pow_succ (2 : Int) y.exp]; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2'] at hy ⊢; omega
  have hle2_half : ∀ y, Dyad.Le y Dyad.one → Dyad.Le (Dyad.add y ⟨1, 1⟩) Dyad.two := by
    intro y hy; have := Dyad.pow2_pos_int y.exp; simp only [Dyad.Le, Dyad.one, Dyad.two, Dyad.add] at hy ⊢
    rw [Int.pow_succ (2 : Int) y.exp]; have h2' : (2 ^ 1 : Int) = 2 := rfl; rw [h2']; omega
  have hza1 : Dyad.Lt Dyad.one ((uPow (j + 1)).fwd a) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hza)).mp (hgt1_half _ (hsc_lo a ha_lo))
  have hza2 : Dyad.Le ((uPow (j + 1)).fwd a) Dyad.two :=
    (Dyad.le_congr (Dyad.eqv_symm hza) (Dyad.eqv_refl _)).mp (hle2_half _ (hsc_hi a ha_hi))
  have hzb1 : Dyad.Lt Dyad.one ((uPow (j + 1)).fwd b) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hzb)).mp (hgt1_half _ (hsc_lo b hb_lo))
  have hzb2 : Dyad.Le ((uPow (j + 1)).fwd b) Dyad.two :=
    (Dyad.le_congr (Dyad.eqv_symm hzb) (Dyad.eqv_refl _)).mp (hle2_half _ (hsc_hi b hb_hi))
  have hrem := (uPow_on_gt_one_le_two r hza1 hza2 hzb1 hzb2).2.2.2.2
  have hzdiff : Dyad.Eqv (Dyad.sub ((uPow (j + 1)).fwd b) ((uPow (j + 1)).fwd a)) (Dyad.scale2 (Dyad.sub b a) (j : Int)) :=
    Dyad.eqv_trans (Dyad.sub_congr hzb hza)
      (Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ ⟨1, 1⟩) (Dyad.eqv_symm (Dyad.scale2_sub_dyad b a (j : Int))))
  have hcomb := Dyad.eqv_trans (Dyad.sub_congr (hsplit b) (hsplit a))
    (Dyad.eqv_trans hrem (Dyad.eqv_trans (Dyad.scale2_congr (-(r : Int)) hzdiff) (Dyad.scale2_scale2_nat_neg (Dyad.sub b a) j r)))
  have hexp : (j : Int) - (r : Int) = 2 * (j : Int) + 1 - (M : Int) := by dsimp only [r]; omega
  rwa [hexp] at hcomb

theorem uPow_no_piece_covers_two_shells (M j1 j2 : Nat)
    (hj1 : j1 < j2) (hj2 : j2 < M) {pc : MergedBitPiece}
    (hs : pc.Sound (uPow M)) (h1 : pc.InDom ⟨3, j1 + 2⟩) (h2 : pc.InDom ⟨3, j2 + 2⟩) : False := by
  have hp_j2_le_j1s := Dyad.unitPow_le_unitPow (show j1 + 1 ≤ j2 by omega)
  -- Midpoint `a1 = 5 / 2^{j1+3}` lies in `(3 / 2^{j2+2}, 3 / 2^{j1+2}]` and in shell `j1`
  have ha1_gt_q2 : Dyad.Lt ⟨3, j2 + 2⟩ ⟨5, j1 + 3⟩ := by
    have h1' : Dyad.Lt ⟨3, j2 + 2⟩ ⟨1, j2⟩ := by
      unfold Dyad.Lt; dsimp only; rw [Int.pow_add (2 : Int) j2 2]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
      have := Dyad.pow2_pos_int j2; omega
    have h2' : Dyad.Lt ⟨1, j1 + 1⟩ ⟨5, j1 + 3⟩ := by
      unfold Dyad.Lt; dsimp only; rw [show j1 + 3 = (j1 + 1) + 2 by omega, Int.pow_add (2 : Int) (j1 + 1) 2]
      have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; have := Dyad.pow2_pos_int (j1 + 1); omega
    exact Dyad.lt_trans (Dyad.lt_of_lt_of_le h1' hp_j2_le_j1s) h2'
  have ha1_le_q1 : Dyad.Le ⟨5, j1 + 3⟩ ⟨3, j1 + 2⟩ := by
    unfold Dyad.Le; dsimp only; rw [show j1 + 3 = (j1 + 2) + 1 by omega, Int.pow_succ (2 : Int) (j1 + 2)]
    have := Dyad.pow2_pos_int (j1 + 2); omega
  -- Midpoint `b2 = 7 / 2^{j2+3}` lies in `(3 / 2^{j2+2}, 3 / 2^{j1+2}]` and in shell `j2`
  have hb2_gt_q2 : Dyad.Lt ⟨3, j2 + 2⟩ ⟨7, j2 + 3⟩ := by
    unfold Dyad.Lt; dsimp only; rw [show j2 + 3 = (j2 + 2) + 1 by omega, Int.pow_succ (2 : Int) (j2 + 2)]
    have := Dyad.pow2_pos_int (j2 + 2); omega
  have hb2_le_q1 : Dyad.Le ⟨7, j2 + 3⟩ ⟨3, j1 + 2⟩ := by
    have h1' : Dyad.Le ⟨7, j2 + 3⟩ ⟨1, j2⟩ := by
      unfold Dyad.Le; dsimp only; rw [Int.pow_add (2 : Int) j2 3]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
      have := Dyad.pow2_pos_int j2; omega
    have h2' : Dyad.Le ⟨1, j1 + 1⟩ ⟨3, j1 + 2⟩ := by
      unfold Dyad.Le; dsimp only; rw [show j1 + 2 = (j1 + 1) + 1 by omega, Int.pow_succ (2 : Int) (j1 + 1)]
      have := Dyad.pow2_pos_int (j1 + 1); omega
    exact Dyad.le_trans h1' (Dyad.le_trans hp_j2_le_j1s h2')
  have hdom_a1 := mergedBitPiece_inDom_between h2 h1 ha1_gt_q2 ha1_le_q1
  have hdom_b2 := mergedBitPiece_inDom_between h2 h1 hb2_gt_q2 hb2_le_q1
  -- Extract `pc.slope = 2 * j1 + 1 - M` from shell `j1`
  have hs1 : pc.slope = 2 * (j1 : Int) + 1 - (M : Int) := by
    have hdiff_u := uPow_shell_diff M j1 (Nat.lt_trans hj1 hj2) (a := ⟨5, j1 + 3⟩) (b := ⟨3, j1 + 2⟩)
      (by unfold Dyad.Lt; dsimp only; rw [show j1 + 3 = (j1 + 1) + 2 by omega, Int.pow_add (2 : Int) (j1 + 1) 2]
          have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; have := Dyad.pow2_pos_int (j1 + 1); omega)
      (by unfold Dyad.Le; dsimp only; rw [Int.pow_add (2 : Int) j1 3]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
          have := Dyad.pow2_pos_int j1; omega)
      (by unfold Dyad.Lt; dsimp only; rw [show j1 + 2 = (j1 + 1) + 1 by omega, Int.pow_succ (2 : Int) (j1 + 1)]
          have := Dyad.pow2_pos_int (j1 + 1); omega)
      (by unfold Dyad.Le; dsimp only; rw [Int.pow_add (2 : Int) j1 2]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
          have := Dyad.pow2_pos_int j1; omega)
    have hdiff_pc := Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc ⟨5, j1 + 3⟩ ⟨3, j1 + 2⟩))
      (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_symm (hs _ h1)) (Dyad.eqv_symm (hs _ hdom_a1))) hdiff_u)
    have hdx_pos : 0 < (Dyad.sub ⟨3, j1 + 2⟩ ⟨5, j1 + 3⟩).num := by
      unfold Dyad.sub; dsimp only; rw [show j1 + 3 = (j1 + 2) + 1 by omega, Int.pow_succ (2 : Int) (j1 + 2)]
      have := Dyad.pow2_pos_int (j1 + 2); omega
    exact Dyad.scale2_inj_slope hdx_pos hdiff_pc
  -- Extract `pc.slope = 2 * j2 + 1 - M` from shell `j2`
  have hs2 : pc.slope = 2 * (j2 : Int) + 1 - (M : Int) := by
    have hdiff_u := uPow_shell_diff M j2 hj2 (a := ⟨3, j2 + 2⟩) (b := ⟨7, j2 + 3⟩)
      (by unfold Dyad.Lt; dsimp only; rw [show j2 + 2 = (j2 + 1) + 1 by omega, Int.pow_succ (2 : Int) (j2 + 1)]
          have := Dyad.pow2_pos_int (j2 + 1); omega)
      (by unfold Dyad.Le; dsimp only; rw [Int.pow_add (2 : Int) j2 2]; have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]
          have := Dyad.pow2_pos_int j2; omega)
      (by unfold Dyad.Lt; dsimp only; rw [show j2 + 3 = (j2 + 1) + 2 by omega, Int.pow_add (2 : Int) (j2 + 1) 2]
          have h4 : (2 ^ 2 : Int) = 4 := rfl; rw [h4]; have := Dyad.pow2_pos_int (j2 + 1); omega)
      (by unfold Dyad.Le; dsimp only; rw [Int.pow_add (2 : Int) j2 3]; have h8 : (2 ^ 3 : Int) = 8 := rfl; rw [h8]
          have := Dyad.pow2_pos_int j2; omega)
    have hdiff_pc := Dyad.eqv_trans (Dyad.eqv_symm (mergedBitPiece_diff_eqv pc ⟨3, j2 + 2⟩ ⟨7, j2 + 3⟩))
      (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_symm (hs _ hdom_b2)) (Dyad.eqv_symm (hs _ h2))) hdiff_u)
    have hdx_pos : 0 < (Dyad.sub ⟨7, j2 + 3⟩ ⟨3, j2 + 2⟩).num := by
      unfold Dyad.sub; dsimp only; rw [show j2 + 3 = (j2 + 2) + 1 by omega, Int.pow_succ (2 : Int) (j2 + 2)]
      have := Dyad.pow2_pos_int (j2 + 2); omega
    exact Dyad.scale2_inj_slope hdx_pos hdiff_pc
  omega

/-- Lazy `FusedDetLCRangeTable` query loop: on cache hit leaves `tbl` unchanged; on miss inserts
    at most one new piece and applies an optional non-expanding coalescer `coalesce`. -/
def runLazyQueries (insertPiece : List MergedBitPiece → Dyad → MergedBitPiece)
    (coalesce : List MergedBitPiece → List MergedBitPiece) :
    List MergedBitPiece → List Dyad → List MergedBitPiece
  | tbl, [] => tbl
  | tbl, q :: rest =>
    let tbl' := match evalMergedTable tbl q with
      | some _ => tbl
      | none => coalesce (insertPiece tbl q :: tbl)
    runLazyQueries insertPiece coalesce tbl' rest

theorem theorem_lazy_table_width_le_queries
    (insertPiece : List MergedBitPiece → Dyad → MergedBitPiece)
    (coalesce : List MergedBitPiece → List MergedBitPiece)
    (hcoal : ∀ xs, (coalesce xs).length ≤ xs.length) :
    ∀ (tbl0 : List MergedBitPiece) (qs : List Dyad),
      (runLazyQueries insertPiece coalesce tbl0 qs).length ≤ tbl0.length + qs.length := by
  intro tbl0 qs
  induction qs generalizing tbl0 with
  | nil => simp [runLazyQueries]
  | cons q rest ih =>
    unfold runLazyQueries; dsimp only
    cases evalMergedTable tbl0 q with
    | some _ =>
      have h1 := ih tbl0; simp only [List.length_cons]; omega
    | none =>
      have h1 := ih (coalesce (insertPiece tbl0 q :: tbl0))
      have h2 := hcoal (insertPiece tbl0 q :: tbl0)
      simp only [List.length_cons] at h2 ⊢; omega

/-- **Headline Theorem 6 (`theorem_staircase_uM_distinct_slopes` — choice-free)**:
    Exact mathematical characterization of Pillar 1's `W_fused(BF) > 11` breach (`W_fused(BF) = 20`,
    `17` distinct slopes on `Cpl3way(L^{16}(N4)_Sk, B3)`) via `U_M = (x_0 ; X_1)^M` (`uPowFSLP k`, `k+5` gates):
    1. On each shell `(2^{-(j+1)}, 2^{-j}]` (`j < M`), `U_M` has exact slope `2j + 1 - M` (`M` pairwise-distinct slopes!),
       forcing EVERY sound `MergedBitPiece` table covering `{3 / 2^{j+2} | j < M} ⊂ (0, 1]` to have **`≥ M` entries**
       (and `≥ 2^k` entries from ONLY `k + 5` gates on `uPowFSLP k`!);
    2. `U_M` STILL preserves a linear zero-ray firewall `(0, 2^{-M}] ↦ 2^M x`, AND `betaFreeBridge (U_M)` STILL
       collapses ALL of `(0, 1]` to **`1` piece (`x ↦ x/2`)**;
    3. Lazy `FusedDetLCRangeTable` over ANY `Q`-query live `OpNet` trace STILL opens **`≤ tbl0.length + Q` pieces**
       (strictly polynomial in `u`, matching Pillar 1's `ops/u ≈ 5.85–6.31`!). -/
theorem theorem_staircase_uM_distinct_slopes (k : Nat) :
    let M := 2 ^ k
    let S := uPowFSLP k
    let gU := evalBridgeFSLP S (k + 3)
    let gBF := evalBridgeFSLP S (k + 4)
    let bfTbl : List MergedBitPiece := [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩]
    S.length = k + 5 ∧
    -- (1) Exact `2^k` distinct unmergeable slopes on `(0, 1]`
    (∀ tbl : List MergedBitPiece,
      TableSound tbl gU →
      (∀ j : Nat, j < M → (evalMergedTable tbl ⟨3, j + 2⟩).isSome = true) →
      M ≤ tbl.length) ∧
    -- (2) Linear zero-ray firewall `(0, 2^{-M}] ↦ 2^M x` still holds on `gU`
    (∀ x : Dyad, Dyad.Le x ⟨1, M⟩ → Dyad.Eqv (gU.fwd x) (Dyad.scale2 x (M : Int))) ∧
    -- (3) `BF` re-shielding: `betaFreeBridge (U_{2^k})` collapses `(0, 1]` back to `1` piece (`x ↦ x/2`)
    (bfTbl.length = 1 ∧ TableSound bfTbl gBF) ∧
    -- (4) Lazy table polynomial width bound across `Q` queries
    (∀ (insertPiece : List MergedBitPiece → Dyad → MergedBitPiece)
       (coalesce : List MergedBitPiece → List MergedBitPiece),
      (∀ xs, (coalesce xs).length ≤ xs.length) →
      ∀ (tbl0 : List MergedBitPiece) (qs : List Dyad),
        (runLazyQueries insertPiece coalesce tbl0 qs).length ≤ tbl0.length + qs.length) := by
  dsimp only
  rcases evalBridgeFSLP_uPow_gates k with ⟨hU, hBF⟩
  refine ⟨uPowFSLP_length k, ?_, ?_, ⟨rfl, ?_⟩, fun ins coal hc => theorem_lazy_table_width_le_queries ins coal hc⟩
  · intro tbl hsound hcov
    have hsound' : TableSound tbl (uPow (2 ^ k)) := fun pc hpc x hx =>
      Dyad.eqv_trans (Dyad.eqv_symm (hU x)) (hsound pc hpc x hx)
    exact length_ge_of_inj_into (2 ^ k) tbl (fun j => pickPiece tbl ⟨3, j + 2⟩)
      (fun j hj => (pickPiece_spec (hcov j hj)).1)
      (fun i j hi hj hne heq => by
        have spi := pickPiece_spec (hcov i hi); have spj := pickPiece_spec (hcov j hj)
        have hdom_j : (pickPiece tbl ⟨3, i + 2⟩).InDom ⟨3, j + 2⟩ := by dsimp only at heq; rw [heq]; exact spj.2
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt => exact uPow_no_piece_covers_two_shells (2 ^ k) i j hlt hj (hsound' _ spi.1) spi.2 hdom_j
        | inr hgt => exact uPow_no_piece_covers_two_shells (2 ^ k) j i hgt hi (hsound' _ spi.1) hdom_j spi.2)
  · intro x hx
    exact Dyad.eqv_trans (hU x) (uPow_of_le_invPow (2 ^ k) hx)
  · intro pc hmem x hx
    cases hmem with
    | head =>
      have h1 := Dyad.eqv_trans (hBF x) (DyadHomeo.betaFreeBridge_of_le_one (uPow (2 ^ k)) hx.2)
      refine Dyad.eqv_trans h1 ?_
      unfold MergedBitPiece.apply; dsimp only
      exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))
    | tail _ hm => cases hm

-- =============================================================================
-- SECTION 4: Pure-Kernel `by decide` Witnesses (ZERO Postulates!) & Grand Master Capstone
-- =============================================================================

def genxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def genXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))
def genFcFwd (x : Dyad) : Dyad := genXFwd (liftFwd genXFwd (genxFwd (genxFwd x)))
def leftHalfFwd (f : Dyad → Dyad) (x : Dyad) : Dyad := genXFwd (f (genxFwd x))
def rightHalfFwd (f : Dyad → Dyad) (x : Dyad) : Dyad := genXFwd (liftFwd f (genxFwd x))

def genxFwdFast (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then
    match x.exp with
    | 0 => ⟨2 * x.num, 0⟩
    | e + 1 => ⟨x.num, e⟩
  else Dyad.addOne x

def uStepFwdFast (x : Dyad) : Dyad := liftFwd genXFwd (genxFwdFast x)

def uPowFwdFast : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => uStepFwdFast (uPowFwdFast n x)

def subFast (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) - b.num, b.exp⟩
  else ⟨a.num - b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩

def genFcInvFwd (x : Dyad) : Dyad :=
  if Dyad.leb x ⟨1, 1⟩ then Dyad.half x
  else if Dyad.leb x ⟨3, 2⟩ then Dyad.sub x ⟨1, 2⟩
  else if Dyad.leb x Dyad.one then Dyad.dbl (Dyad.sub x ⟨1, 1⟩)
  else x

/-- Pure-kernel Witness 1 (`by decide`, ZERO postulates!):
    `shieldedExpBFSLP 2` (`23` gates): `BF` collapses ALL `(0, 1]` probes `2^{-j}` (`j = 0..4`) to
    the single 1-piece table `[⟨0, some 1, -1, 0⟩]` (`x ↦ x/2`), while `NB` leaks all `4` distinct
    transient shells (`expB2Rows` under `genX`)! -/
def expB2KernelRows : List (Dyad × Dyad × Dyad × Dyad × Dyad × Dyad) :=
  [ (⟨1, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 1⟩),
    (⟨1, 1⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 2⟩),
    (⟨1, 2⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 3⟩),
    (⟨1, 3⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 4⟩),
    (⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 5⟩),
    (⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨7, 3⟩, ⟨7, 8⟩) ]

theorem witness_bf_shields_expRocket_k2 :
    (shieldedExpBFSLP 2).length = 23 ∧
    (List.range 5).all (fun j =>
      let x : Dyad := ⟨1, j⟩
      match evalMergedTable [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] x with
      | some y => Dyad.eqb (genXFwd (liftFwd genFcFwd x)) y && Dyad.eqb y ⟨1, j + 1⟩
      | none => false) = true ∧
    expB2KernelRows.all (fun r =>
      let (x, x2, x4, m1, m2, nx) := r
      Dyad.eqb (genXFwd (Dyad.dbl x)) x &&
      Dyad.eqb (rightHalfFwd genFcFwd x) x &&
      Dyad.eqb (leftHalfFwd (rightHalfFwd genFcFwd) x) x &&
      Dyad.eqb (genxFwd (genxFwd x)) x2 &&
      Dyad.eqb (genXFwd (genXFwd x2)) x &&
      Dyad.eqb (genxFwd (genxFwd x2)) x4 &&
      Dyad.eqb (genFcFwd x4) m1 &&
      Dyad.eqb (genFcFwd m1) m2 &&
      Dyad.eqb (genXFwd (genXFwd (genXFwd (genXFwd (genXFwd m2))))) nx) = true := by
  decide

/-- Pure-kernel Witness 2 (`by decide`, ZERO postulates!):
    Concrete demonstration of the exact `1/2 < y < 1` `BF`-unwrapping threshold:
    - At `y = 1` (floor `≥ 1`) and `y = 1/2`: `(betaFreeBridge genFc)⁻¹(y) = genx(y)` (shielded!);
    - At `y = 3/4 ∈ (1/2, 1)` (strictly `< 1`!): `(betaFreeBridge genFc)⁻¹(3/4) = 5/4 ≠ 3/2 = genx(3/4)`
      (exact sub-`1` post-`COMM` unwrapping of `genFc⁻¹(1/2) = 1/4`)! -/
theorem witness_sub1_unwrap_vs_floor_shield :
    Dyad.eqb (liftFwd genFcInvFwd (genxFwd Dyad.one)) (genxFwd Dyad.one) = true ∧
    Dyad.eqb (liftFwd genFcInvFwd (genxFwd ⟨1, 1⟩)) (genxFwd ⟨1, 1⟩) = true ∧
    Dyad.eqb (liftFwd genFcInvFwd (genxFwd ⟨3, 2⟩)) ⟨5, 2⟩ = true ∧
    Dyad.eqb (genxFwd ⟨3, 2⟩) ⟨3, 1⟩ = true ∧
    Dyad.eqb ⟨5, 2⟩ ⟨3, 1⟩ = false := by
  decide

def checkStepChain (f : Dyad → Dyad) : List Dyad → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Dyad.eqb (f x) y && checkStepChain f (y :: rest)

def u16OrbitA (j : Nat) : List Dyad :=
  (List.range (j + 1)).map (fun t => ⟨5, j + 3 - t⟩) ++
  (List.range (16 - j)).map (fun s => ⟨(2 ^ (s + 4) : Int) - 7, s + 3⟩)

def u16OrbitB (j : Nat) : List Dyad :=
  (List.range (j + 1)).map (fun t => ⟨3, j + 2 - t⟩) ++
  (List.range (16 - j)).map (fun s => ⟨(2 ^ (s + 3) : Int) - 3, s + 2⟩)

/-- Pure-kernel Witness 3 (`by decide`, ZERO postulates!):
    Certifies Pillar 1's `W_fused(BF) > 11` breach mechanism directly inside the Lean kernel:
    `uPowFSLP 4` (`9` gates, `M = 16`!) verifies all `16 × 16 × 2 = 512` concrete `uStepFwdFast`
    orbit transitions across shells `j = 0 .. 15`, producing **`16 > 11` pairwise-distinct slopes**
    (`2j - 15` for `j = 0 .. 15`: `-15, -13, ..., +15`), while `betaFreeBridge (uPow 16)` STILL maps
    all 16 probes `⟨3, j + 2⟩` identically to `⟨3, j + 3⟩` via the 1-piece `BF` firewall table! -/
theorem witness_pillar1_uPow16_distinct_slopes :
    (uPowFSLP 4).length = 9 ∧
    (List.range 16).all (fun j =>
      let b : Dyad := ⟨3, j + 2⟩
      let endA : Dyad := ⟨(2 ^ (19 - j) : Int) - 7, 18 - j⟩
      let endB : Dyad := ⟨(2 ^ (18 - j) : Int) - 3, 17 - j⟩
      let dy := subFast endB endA
      let dx : Dyad := ⟨1, j + 3⟩
      let expectedSlope : Int := 2 * (j : Int) - 15
      (u16OrbitA j).length == 17 &&
      (u16OrbitB j).length == 17 &&
      checkStepChain uStepFwdFast (u16OrbitA j) &&
      checkStepChain uStepFwdFast (u16OrbitB j) &&
      Dyad.eqb dy (Dyad.scale2 dx expectedSlope) &&
      match evalMergedTable [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] b with
      | some y => Dyad.eqb (genXFwd (liftFwd (uPowFwdFast 16) b)) y && Dyad.eqb y ⟨3, j + 3⟩
      | none => false) = true := by
  decide

/-- **Grand Master Capstone (`track62b_bf_firewall_opnet_and_wfused_siege_master` — 100% Choice-Free)**:
    Unifies ALL Pillar 2 machine-proved results of Sprint 62 Track 62B:
    1. Unconditional `BF` `(0, 1]` unit firewall installation (`theorem_bfBridge_always_installs_unit_firewall`);
    2. Complete `BF` firewall composition, inverse, shift, conjugation, lift, and `DyadicSpine` invariance calculus
       (`theorem_bf_firewall_preservation_under_shift_and_lift`);
    3. Exact necessary & sufficient post-`COMM` `1/2 < e(1) < 1` unwrapping characterization
       (`theorem_bf_unwrapping_exact_characterization`);
    4. Concrete 9-rule S8S10 `OpNet` translation & arbitrary-schedule `BF` firewall preservation + `0`-`COMM` fan-floor
       unwrap blocking (`theorem_translateOpNet_hasLinearFirewalls`, `theorem_stepOpNet_bf_preserves_firewalls`,
       `theorem_runOpSched_bf_preserves_firewalls`, `theorem_zeroComm_floor_blocks_bf_unwrap`);
    5. Constructive `BF` shielding of `61B`'s `expBFSLP k` (`W_fused = 1, B(1) = 0`) vs `NB` exponential `≥ 2^k` leak
       (`theorem_bf_firewall_shields_expRocket_in_opNet`);
    6. Exact Pillar-1 `(x_0 ; X_1)^M` distinct-slope staircase lower bound (`≥ 2^k` slopes from `k + 5` gates!),
       `BF` re-shielding (`1` piece), and lazy `FusedDetLCRangeTable` polynomial-width bound `≤ |tbl0| + Q`
       (`theorem_staircase_uM_distinct_slopes`);
    7. All three pure-kernel `by decide` witnesses (`witness_bf_shields_expRocket_k2`,
       `witness_sub1_unwrap_vs_floor_shield`, `witness_pillar1_uPow16_distinct_slopes`). -/
theorem track62b_bf_firewall_opnet_and_wfused_siege_master :
    (∀ w : PosHomeo, HasBFFirewall (betaFreeBridge w) ∧ HasLinearFirewall (betaFreeBridge w).inv 1 1) ∧
    (∀ (w : PosHomeo), FixesGeOne w → ∀ (x : PosRat), DyadicSpine x →
      ((betaFreeBridge w).fwd x = genX.fwd x ∧ DyadicSpine ((betaFreeBridge w).fwd x)) ∧
      ((betaFreeBridge w).bwd x = genx.fwd x ∧ DyadicSpine ((betaFreeBridge w).bwd x))) ∧
    (∀ (w : PosHomeo), FixesGeOne w → ∀ (e : PosHomeo),
      (PosHomeo.comp e (betaFreeBridge w).inv).fwd PosRat.one ≠ (PosHomeo.comp e genx).fwd PosRat.one →
      PosRat.halfOne < e.fwd PosRat.one ∧ e.fwd PosRat.one < PosRat.one) ∧
    (∀ (ct : ClosedTerm) (sched : List (Nat × Nat)),
      OpNetHasLinearFirewalls (runOpSchedBF (translateOpNet WireSem.genX ct) sched).1) ∧
    (∀ (net : OpNet), HasFanFloor net → ∀ (w : PosHomeo), FixesGeOne w →
      ∀ nd ∈ net.nodes, isFanTag nd.tag →
        (PosHomeo.comp nd.fanWire.h (betaFreeBridge w).inv).fwd PosRat.one =
        (PosHomeo.comp nd.fanWire.h genx).fwd PosRat.one) ∧
    (∀ k : Nat,
      let S := shieldedExpBFSLP k
      let gBF := evalBridgeFSLP S (5 * k + 11)
      let gNB := evalBridgeFSLP S (5 * k + 12)
      S.length = 5 * k + 13 ∧
      TableSound [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] gBF ∧
      (∀ m : Nat, Dyad.Eqv ((DyadHomeo.iter gBF m).fwd Dyad.one) ⟨1, m⟩) ∧
      (∀ tbl : List MergedBitPiece,
        TableSound tbl gNB →
        (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨2, j⟩).isSome = true) →
        2 ^ k ≤ tbl.length)) ∧
    (∀ k : Nat,
      let S := uPowFSLP k
      let gU := evalBridgeFSLP S (k + 3)
      let gBF := evalBridgeFSLP S (k + 4)
      S.length = k + 5 ∧
      (∀ tbl : List MergedBitPiece,
        TableSound tbl gU →
        (∀ j : Nat, j < 2 ^ k → (evalMergedTable tbl ⟨3, j + 2⟩).isSome = true) →
        2 ^ k ≤ tbl.length) ∧
      TableSound [⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩] gBF) ∧
    (∀ (insertPiece : List MergedBitPiece → Dyad → MergedBitPiece)
       (coalesce : List MergedBitPiece → List MergedBitPiece),
      (∀ xs, (coalesce xs).length ≤ xs.length) →
      ∀ (tbl0 : List MergedBitPiece) (qs : List Dyad),
        (runLazyQueries insertPiece coalesce tbl0 qs).length ≤ tbl0.length + qs.length) ∧
    ((shieldedExpBFSLP 2).length = 23 ∧ (uPowFSLP 4).length = 9) := by
  refine ⟨fun w => ⟨(theorem_bfBridge_always_installs_unit_firewall w).1,
                    (theorem_bfBridge_always_installs_unit_firewall w).2.2.1⟩,
          fun w hw x hx =>
            let h := theorem_bf_firewall_preservation_under_shift_and_lift.2.2.2.2.2.2 w hw x hx
            ⟨h.1, h.2.1⟩,
          fun w hw => (theorem_bf_unwrapping_exact_characterization w hw).2.2.1,
          theorem_runOpSched_bf_preserves_firewalls,
          fun net hfl w hw => (theorem_zeroComm_floor_blocks_bf_unwrap net hfl w hw).1,
          fun k =>
            let h := theorem_bf_firewall_shields_expRocket_in_opNet k
            ⟨h.1, h.2.2.2.2.1.2.1, fun m => (h.2.2.2.2.1.2.2.2 m).1, h.2.2.2.2.2.1⟩,
          fun k =>
            let h := theorem_staircase_uM_distinct_slopes k
            ⟨h.1, h.2.1, h.2.2.2.1.2⟩,
          fun ins coal hc => theorem_lazy_table_width_le_queries ins coal hc,
          ⟨witness_bf_shields_expRocket_k2.1, witness_pillar1_uPow16_distinct_slopes.1⟩⟩

end S8S10.BFFirewallOpNetAndWFusedSiege
