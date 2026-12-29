/-!
# Track 67G1 — Universal `Pure-F+` <-> Dynamic Fraction-Stack Reference Oracle Bisimulation
(`UniversalPureFPlusRefBisim.lean`)

Standalone `Init`-only Lean `4.24.0` formalization (`0` non-`Init` imports, 100% constructive,
zero choice, zero placeholders) proving a universal, arbitrary-schedule, all-`9 / 9`-rule
lockstep bisimulation between:
  1. The **Reference Dynamic Fraction-Stack / `POL_MIX` Oracle Net** (`RefStackNet`), tracking
     canonical dyadic fraction stacks `FracStack` on fans and `POL_MIX` wire tokens `StackOp`, and
  2. The **Pure-`F+` Thompson-Group `OpNet`** (both `BF` / `betaFreeBridge` and `NB` /
     `nativeBetaBridge`, covering both `fanWire`-based `OpNet` and `fanPt`-only `PtOpNet`),
     tracking exact order-preserving homeomorphisms `PosHomeo` on positive rationals `PosRat`.

## Module Structure
- **Section 1**: Constructive Positive Rationals (`PosRat`) & Reduced Positive Dyadics (`DyadicPos`)
- **Section 2**: Canonical Complemented Fraction Stacks (`FracStack`) & Exact Constructive
                 Bijection `FracStack <-> DyadicPos` + Strict Order-Isomorphism into `PosRat`
- **Section 3**: Dynamic `POL_MIX` Wire Token Algebra (`StackOp`) <-> Thompson-`F+` `PosHomeo`,
                 Exact Thompson-`F` Presentation, `BF`/`NB` Bridge Commutation & Gauge
                 Factorization, and `pureFPlusOracle = refOracle`
- **Section 4**: Operational `RefStackNet`, `OpNet`, and `PtOpNet`, Exact UTLC Compilers
                 (`translateRefStack`, `translateOpNet`, `translatePtOpNet`), All `9 / 9` S8S10
                 Rules, `PureFPlusRefBisim`, and Universal Base Case (`∀ ct : ClosedTerm`)
- **Section 5**: All-`9 / 9`-Rule Single-Step Lockstep Bisimulation
                 (`theorem_pureFPlus_refStack_all9_step_bisim`) & Universal Arbitrary-Schedule
                 Multi-Step Theorem (`theorem_all_closed_utlc_all_schedules_pureFPlus_eq_refOracle`)
- **Section 6**: Global-Frame Lineage (`FrontCopyFanHistory`) Reference Oracle Coupling
- **Section 7**: Pure-Kernel Zero-Postulate (`{}`) Executable `PAHomeo`/`Dyad` vs `RefStackNet`
                 Witnesses (`C2 C2`, `C2 C3`, `C2 C2 I`, `C2 C2 D`, All-9-Rule Coverage,
                 Thompson-`F` Relations) & Master Capstone
-/

namespace S8S10.UniversalPureFPlusRefBisim

/-! ============================================================================
    SECTION 1 — Constructive Positive Rationals (`PosRat`) &
                Reduced Positive Dyadics (`DyadicPos`)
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

def QPos.addNat (k : Nat) (a : QPos) : QPos :=
  ⟨k * a.den + a.num, a.den, Nat.add_pos_right _ a.hnum, a.hden⟩

theorem QPos.addNat_equiv (k : Nat) {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *
  rw [Nat.add_mul, Nat.add_mul, h]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]

def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a))
    (fun _ _ h => Quotient.sound (QPos.addNat_equiv k h))

def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩ else a

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hge))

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
      exact nat_lt_of_mul_lt_mul_right h2
    · intro hb
      have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden
      rw [← h] at h1
      have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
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

def QPos.double (a : QPos) : QPos :=
  ⟨2 * a.num, a.den, by have := a.hnum; omega, a.hden⟩

theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.double a) (QPos.double b) := by
  unfold QPos.equiv QPos.double at *
  calc 2 * a.num * b.den = 2 * (a.num * b.den) := Nat.mul_assoc 2 a.num b.den
    _ = 2 * (b.num * a.den) := congrArg (2 * ·) h
    _ = 2 * b.num * a.den := (Nat.mul_assoc 2 b.num a.den).symm

def PosRat.double (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a))
    (fun _ _ h => Quotient.sound (QPos.double_equiv h))

def QPos.half (a : QPos) : QPos :=
  ⟨a.num, 2 * a.den, a.hnum, by have := a.hden; omega⟩

theorem QPos.half_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.half a) (QPos.half b) := by
  unfold QPos.equiv QPos.half at *
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := by
        rw [Nat.mul_left_comm a.num 2 b.den]
    _ = 2 * (b.num * a.den) := congrArg (2 * ·) h
    _ = b.num * (2 * a.den) := by rw [Nat.mul_left_comm b.num 2 a.den]

def PosRat.half (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a))
    (fun _ _ h => Quotient.sound (QPos.half_equiv h))

def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)

theorem QPos.leBool_equiv {a1 a2 b1 b2 : QPos}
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
  exact decide_eq_true (Nat.le_refl _)

theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  have h1' : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h1
  have h2' : b.num * a.den ≤ a.num * b.den := of_decide_eq_true h2
  exact Quotient.sound (show a.num * b.den = b.num * a.den by omega)

instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2)
    else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))

theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  have h1' : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h1
  have h2' : b.num * c.den ≤ c.num * b.den := of_decide_eq_true h2
  apply decide_eq_true
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1'
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2'
  have heq1 : (a.num * b.den) * c.den = (a.num * c.den) * b.den := Nat.mul_right_comm _ _ _
  have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
  have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  rw [heq1, heq2] at hm1; rw [heq3] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  by_cases h : a.num * b.den ≤ b.num * a.den
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (decide_eq_true (by omega))

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x
  · exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  rw [PosRat.lt_iff_not_le]
  intro hyx
  exact hne (PosRat.le_antisymm hle hyx)

theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := by
  rw [PosRat.lt_iff_not_le]; exact fun h => h (PosRat.le_refl x)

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

theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))

theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by
  apply Quotient.sound; change (1 * 1 + 1) * 1 = 2 * 1; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by
  apply Quotient.sound; change (2 * 1) * 1 = 2 * 1; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by
  apply Quotient.sound; change 1 * 2 = 1 * (2 * 1); decide
theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by
  apply Quotient.sound; change 2 * 1 = 1 * (2 * 1); decide
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := by
  apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide

theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (0 * a.den + a.num) * a.den = a.num * a.den
  simp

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
  have hnot : ¬ (a.num * 1 ≤ 1 * a.den) := of_decide_eq_false h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound
  change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne
  simp only [hlt, ↓reduceDIte]
  have hadd : 1 * a.den + (a.num - a.den) = a.num := by omega
  rw [hadd]

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  apply decide_eq_false
  change ¬ ((1 * a.den + a.num) * 1 ≤ 1 * a.den)
  have := a.hnum; omega

theorem PosRat.one_lt_addNat_succ (k : Nat) (r : PosRat) : PosRat.one < PosRat.addNat (k + 1) r := by
  rw [Nat.add_comm k 1, ← PosRat.addNat_add]
  exact PosRat.one_lt_addNat_one _

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  constructor
  · intro h
    have h' : (k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den := of_decide_eq_true h
    rw [Nat.add_mul, Nat.add_mul, h1] at h'
    exact decide_eq_true (by omega)
  · intro h
    have h' : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h
    apply decide_eq_true
    change (k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den
    rw [Nat.add_mul, Nat.add_mul, h1]
    omega

theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]

theorem PosRat.addNat_inj (k : Nat) {x y : PosRat} (h : PosRat.addNat k x = PosRat.addNat k y) :
    x = y :=
  PosRat.le_antisymm
    ((PosRat.addNat_le_addNat k).mp (h ▸ PosRat.le_refl _))
    ((PosRat.addNat_le_addNat k).mp (h.symm ▸ PosRat.le_refl _))

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

theorem PosRat.double_half (r : PosRat) : PosRat.double (PosRat.half r) = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_left_comm a.num 2 a.den, Nat.mul_assoc]

theorem PosRat.half_double (r : PosRat) : PosRat.half (PosRat.double r) = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_left_comm a.num 2 a.den, Nat.mul_assoc]

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  constructor
  · intro h
    have h' : 2 * a.num * b.den ≤ 2 * b.num * a.den := of_decide_eq_true h
    rw [Nat.mul_assoc, Nat.mul_assoc] at h'
    exact decide_eq_true (by omega)
  · intro h
    have h' : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h
    apply decide_eq_true
    change (2 * a.num) * b.den ≤ (2 * b.num) * a.den
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega

theorem PosRat.double_lt_double {x y : PosRat} : PosRat.double x < PosRat.double y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.double_le_double]

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]

theorem PosRat.half_lt_half {x y : PosRat} : PosRat.half x < PosRat.half y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.half_le_half]

theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_one]

theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]

theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one, PosRat.addNat_lt_addNat]
  exact h

theorem PosRat.addNat_le_addNat_of_le {j k : Nat} (hjk : j ≤ k) (r : PosRat) :
    PosRat.addNat j r ≤ PosRat.addNat k r := by
  refine Quotient.inductionOn r fun a => ?_
  apply decide_eq_true
  change (j * a.den + a.num) * a.den ≤ (k * a.den + a.num) * a.den
  have h1 : j * a.den ≤ k * a.den := Nat.mul_le_mul_right a.den hjk
  exact Nat.mul_le_mul_right a.den (by omega)

theorem PosRat.lt_addNat_one_of_le_one {x : PosRat} (hx : x ≤ PosRat.one) (y : PosRat) :
    x < PosRat.addNat 1 y :=
  PosRat.lt_of_le_of_lt hx (PosRat.one_lt_addNat_one y)

theorem PosRat.pow2_pos (e : Nat) : 0 < 2 ^ e := by
  induction e with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Reduced positive dyadic rational `num / 2^exp` (`num > 0`, and either `exp = 0` or `num` is odd). -/
structure DyadicPos where
  num  : Nat
  exp  : Nat
  hnum : 0 < num
  hred : exp = 0 ∨ num % 2 = 1
  deriving DecidableEq

theorem DyadicPos.ext {a b : DyadicPos} (hn : a.num = b.num) (he : a.exp = b.exp) : a = b := by
  cases a; cases b; cases hn; cases he; rfl

/-- Constructive dyadic normalization reducing `n / 2^e` to canonical reduced form. -/
def DyadicPos.norm : (n e : Nat) → 0 < n → DyadicPos
  | n, 0, hn => ⟨n, 0, hn, Or.inl rfl⟩
  | n, e + 1, hn =>
    if h : n % 2 = 0 then
      DyadicPos.norm (n / 2) e (by omega)
    else
      ⟨n, e + 1, hn, Or.inr (by omega)⟩

def DyadicPos.toPosRat (d : DyadicPos) : PosRat :=
  PosRat.mkQ d.num (2 ^ d.exp) d.hnum (PosRat.pow2_pos d.exp)

theorem DyadicPos.norm_toPosRat (n e : Nat) (hn : 0 < n) :
    (DyadicPos.norm n e hn).toPosRat = PosRat.mkQ n (2 ^ e) hn (PosRat.pow2_pos e) := by
  induction e generalizing n with
  | zero => rfl
  | succ k ih =>
    unfold DyadicPos.norm
    by_cases h : n % 2 = 0
    · rw [dif_pos h, ih (n / 2) (by omega)]
      apply Quotient.sound
      change (n / 2) * 2 ^ (k + 1) = n * 2 ^ k
      rw [Nat.pow_succ]
      have hdiv : (n / 2) * 2 = n := by omega
      calc (n / 2) * (2 ^ k * 2) = ((n / 2) * 2) * 2 ^ k := by
            rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]
        _ = n * 2 ^ k := by rw [hdiv]
    · rw [dif_neg h]; rfl

/-- Exact injectivity of reduced positive dyadic rationals into `PosRat`. -/
theorem DyadicPos.toPosRat_inj {a b : DyadicPos} (h : a.toPosRat = b.toPosRat) : a = b := by
  have heq : a.num * 2 ^ b.exp = b.num * 2 ^ a.exp := Quotient.exact h
  have hExpEq : a.exp = b.exp := by
    by_cases hlt : a.exp < b.exp
    · have hsub : b.exp = a.exp + (b.exp - a.exp) := by omega
      have hpos : 1 ≤ b.exp - a.exp := by omega
      have hdiv : a.num * 2 ^ (b.exp - a.exp) = b.num := by
        rw [hsub, Nat.pow_add, ← Nat.mul_assoc] at heq
        exact Nat.eq_of_mul_eq_mul_right (PosRat.pow2_pos a.exp)
          (by rw [Nat.mul_right_comm a.num (2 ^ a.exp) (2 ^ (b.exp - a.exp))] at heq; exact heq)
      have h2even : (a.num * 2 ^ (b.exp - a.exp)) % 2 = 0 := by
        have hk : b.exp - a.exp = (b.exp - a.exp - 1) + 1 := by omega
        rw [hk, Nat.pow_succ, ← Nat.mul_assoc]; omega
      rw [hdiv] at h2even
      rcases b.hred with hb0 | hbo
      · exact False.elim (by omega)
      · exact False.elim (by omega)
    · by_cases hgt : b.exp < a.exp
      · have hsub : a.exp = b.exp + (a.exp - b.exp) := by omega
        have hpos : 1 ≤ a.exp - b.exp := by omega
        have hdiv : b.num * 2 ^ (a.exp - b.exp) = a.num := by
          rw [hsub, Nat.pow_add, ← Nat.mul_assoc] at heq
          exact Nat.eq_of_mul_eq_mul_right (PosRat.pow2_pos b.exp)
            (by rw [Nat.mul_right_comm b.num (2 ^ b.exp) (2 ^ (a.exp - b.exp))] at heq; exact heq.symm)
        have h2even : (b.num * 2 ^ (a.exp - b.exp)) % 2 = 0 := by
          have hk : a.exp - b.exp = (a.exp - b.exp - 1) + 1 := by omega
          rw [hk, Nat.pow_succ, ← Nat.mul_assoc]; omega
        rw [hdiv] at h2even
        rcases a.hred with ha0 | hao
        · exact False.elim (by omega)
        · exact False.elim (by omega)
      · omega
  rw [hExpEq] at heq
  have hNumEq : a.num = b.num := Nat.eq_of_mul_eq_mul_right (PosRat.pow2_pos b.exp) heq
  exact DyadicPos.ext hNumEq hExpEq

/-! ============================================================================
    SECTION 2 — Canonical Dynamic Fraction Stacks (`FracStack`) &
                Exact Constructive Bijection `FracStack <-> DyadicPos`
                and Order-Isomorphism into `PosRat`
    ============================================================================ -/

/-- Strip trailing `true` bits from a complemented dyadic bit-stack (`trail_ones = 0`). -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

theorem stripOnes_nil : stripOnes [] = [] := rfl
theorem stripOnes_cons_false (rest : List Bool) :
    stripOnes (false :: rest) = false :: stripOnes rest := rfl

theorem stripOnes_idem (stk : List Bool) : stripOnes (stripOnes stk) = stripOnes stk := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp only [stripOnes, ih]
    | true =>
      simp only [stripOnes]
      cases h : stripOnes rest with
      | nil => rfl
      | cons c cs =>
        rw [h] at ih
        simp only [stripOnes, ih]

theorem canon_of_cons_false {rest : List Bool}
    (h : stripOnes (false :: rest) = false :: rest) : stripOnes rest = rest := by
  simp only [stripOnes] at h
  injection h

theorem canon_of_cons_true {rest : List Bool}
    (h : stripOnes (true :: rest) = true :: rest) : rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    injection h with _ hrest
    refine ⟨?_, hrest⟩
    intro hc
    rw [hc] at hrest
    cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp only [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool} (h : stripOnes rest = rest)
    (hne : rest ≠ []) : stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => simp only [stripOnes, h]

/-- Canonical dynamic fraction stack `(slot, stk)` with trailing `true`s stripped.
    Represents the exact positive dyadic rational `slot + fracPosVal stk ∈ (slot, slot + 1]`. -/
structure FracStack where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving DecidableEq, Repr

theorem FracStack.ext {a b : FracStack} (hs : a.slot = b.slot) (hstk : a.stk = b.stk) : a = b := by
  cases a; cases b; cases hs; cases hstk; rfl

/-- Canonical origin stack `(0, [])` corresponding to `1 ∈ Q_+`. -/
def FracStack.origin : FracStack := ⟨0, [], rfl⟩

/-- Canonical constructor normalizing any raw `(slot, stk)`. -/
def FracStack.mkCanon (s : Nat) (stk : List Bool) : FracStack :=
  ⟨s, stripOnes stk, stripOnes_idem stk⟩

/-- Lifting the integer slot by `+1` (`dup_lam` boundary lift). -/
def FracStack.liftSlot1 (st : FracStack) : FracStack :=
  ⟨st.slot + 1, st.stk, st.canon⟩

/-- Exact evaluation of a complemented fractional bit-stack into `(0, 1] ⊂ PosRat`. -/
def fracPosVal : List Bool → PosRat
  | [] => PosRat.one
  | false :: rest => PosRat.half (fracPosVal rest)
  | true :: rest => PosRat.half (PosRat.addNat 1 (fracPosVal rest))

/-- Exact evaluation map coupling every canonical `FracStack` to its dyadic coordinate in `PosRat`. -/
def evalStack (st : FracStack) : PosRat :=
  PosRat.addNat st.slot (fracPosVal st.stk)

theorem fracPosVal_stripOnes (bs : List Bool) : fracPosVal (stripOnes bs) = fracPosVal bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      change PosRat.half (fracPosVal (stripOnes rest)) = PosRat.half (fracPosVal rest)
      rw [ih]
    | true =>
      unfold stripOnes
      cases hs : stripOnes rest with
      | nil =>
        rw [hs] at ih
        change PosRat.one = PosRat.half (PosRat.addNat 1 (fracPosVal rest))
        rw [← ih]
        change PosRat.one = PosRat.half (PosRat.addNat 1 PosRat.one)
        rw [PosRat.addNat_one_one, PosRat.half_two]
      | cons c cs =>
        rw [hs] at ih
        change PosRat.half (PosRat.addNat 1 (fracPosVal (c :: cs))) =
               PosRat.half (PosRat.addNat 1 (fracPosVal rest))
        rw [ih]

theorem fracPosVal_le_one (bs : List Bool) : fracPosVal bs ≤ PosRat.one := by
  induction bs with
  | nil => exact PosRat.le_refl _
  | cons b tl ih =>
    cases b with
    | false =>
      change PosRat.half (fracPosVal tl) ≤ PosRat.one
      exact PosRat.le_trans (PosRat.half_le_half.mpr ih)
        (PosRat.le_of_lt (PosRat.half_one ▸ PosRat.halfOne_lt_one))
    | true =>
      change PosRat.half (PosRat.addNat 1 (fracPosVal tl)) ≤ PosRat.one
      rw [PosRat.half_le_one_iff, ← PosRat.addNat_one_one]
      exact (PosRat.addNat_le_addNat 1).mpr ih

theorem fracPosVal_lt_one_of_canon_ne_nil {bs : List Bool}
    (hcan : stripOnes bs = bs) (hne : bs ≠ []) : fracPosVal bs < PosRat.one := by
  induction bs with
  | nil => exact False.elim (hne rfl)
  | cons b rest ih =>
    cases b with
    | false =>
      change PosRat.half (fracPosVal rest) < PosRat.one
      have h1 : PosRat.half (fracPosVal rest) ≤ PosRat.halfOne := by
        rw [← PosRat.half_one]; exact PosRat.half_le_half.mpr (fracPosVal_le_one rest)
      exact PosRat.lt_of_le_of_lt h1 PosRat.halfOne_lt_one
    | true =>
      have ⟨hneR, hcanR⟩ := canon_of_cons_true hcan
      have hltR : fracPosVal rest < PosRat.one := ih hcanR hneR
      change PosRat.half (PosRat.addNat 1 (fracPosVal rest)) < PosRat.one
      rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one, PosRat.addNat_lt_addNat]
      exact hltR

theorem fracPosVal_eq_one_iff {bs : List Bool} (hcan : stripOnes bs = bs) :
    fracPosVal bs = PosRat.one ↔ bs = [] := by
  constructor
  · intro heq
    cases bs with
    | nil => rfl
    | cons b rest =>
      have hlt := fracPosVal_lt_one_of_canon_ne_nil hcan (fun h => List.noConfusion h)
      rw [heq] at hlt
      exact False.elim (PosRat.lt_irrefl _ hlt)
  · intro h; rw [h]; rfl

theorem evalStack_origin : evalStack FracStack.origin = PosRat.one := by
  unfold evalStack FracStack.origin fracPosVal; exact PosRat.addNat_zero _

theorem evalStack_mkCanon (s : Nat) (bs : List Bool) :
    evalStack (FracStack.mkCanon s bs) = PosRat.addNat s (fracPosVal bs) := by
  unfold evalStack FracStack.mkCanon
  dsimp only
  rw [fracPosVal_stripOnes]

theorem evalStack_liftSlot1 (st : FracStack) :
    evalStack (FracStack.liftSlot1 st) = PosRat.addNat 1 (evalStack st) := by
  unfold evalStack FracStack.liftSlot1
  dsimp only
  rw [PosRat.addNat_add, Nat.add_comm 1 st.slot]

theorem evalStack_le_one_iff (st : FracStack) : evalStack st ≤ PosRat.one ↔ st.slot = 0 := by
  unfold evalStack
  cases hs : st.slot with
  | zero =>
    rw [PosRat.addNat_zero]
    exact ⟨fun _ => rfl, fun _ => fracPosVal_le_one st.stk⟩
  | succ k =>
    have hgt : PosRat.one < PosRat.addNat (k + 1) (fracPosVal st.stk) :=
      PosRat.one_lt_addNat_succ k (fracPosVal st.stk)
    exact ⟨fun hle => False.elim ((PosRat.lt_iff_not_le.mp hgt) hle),
           fun h => False.elim (Nat.noConfusion h)⟩

theorem evalStack_gt_one_iff (st : FracStack) : PosRat.one < evalStack st ↔ 0 < st.slot := by
  rw [PosRat.lt_iff_not_le, evalStack_le_one_iff]
  constructor
  · intro hne; omega
  · intro hpos h0; omega

/-- Complemented lexicographic order on canonical fractional bit-stacks (`false < true`, trailing `1^∞`). -/
def stkLt : List Bool → List Bool → Prop
  | [], _ => False
  | _ :: _, [] => True
  | false :: r1, false :: r2 => stkLt r1 r2
  | false :: _, true :: _ => True
  | true :: _, false :: _ => False
  | true :: r1, true :: r2 => stkLt r1 r2

def FracStack.lt (a b : FracStack) : Prop :=
  a.slot < b.slot ∨ (a.slot = b.slot ∧ stkLt a.stk b.stk)

theorem fracPosVal_lt_iff {s1 s2 : List Bool}
    (h1 : stripOnes s1 = s1) (h2 : stripOnes s2 = s2) :
    stkLt s1 s2 ↔ fracPosVal s1 < fracPosVal s2 := by
  induction s1 generalizing s2 with
  | nil =>
    simp only [stkLt, false_iff]
    intro hlt
    exact (PosRat.lt_iff_not_le.mp hlt) (fracPosVal_le_one s2)
  | cons b1 r1 ih =>
    cases s2 with
    | nil =>
      simp only [stkLt, true_iff]
      exact fracPosVal_lt_one_of_canon_ne_nil h1 (fun h => List.noConfusion h)
    | cons b2 r2 =>
      cases b1 <;> cases b2
      · -- false, false
        simp only [stkLt, fracPosVal, PosRat.half_lt_half]
        exact ih (canon_of_cons_false h1) (canon_of_cons_false h2)
      · -- false, true
        simp only [stkLt, true_iff, fracPosVal, PosRat.half_lt_half]
        exact PosRat.lt_addNat_one_of_le_one (fracPosVal_le_one r1) (fracPosVal r2)
      · -- true, false
        simp only [stkLt, false_iff, fracPosVal, PosRat.half_lt_half]
        intro hlt
        exact PosRat.lt_irrefl _ (PosRat.lt_trans hlt
          (PosRat.lt_addNat_one_of_le_one (fracPosVal_le_one r2) (fracPosVal r1)))
      · -- true, true
        simp only [stkLt, fracPosVal, PosRat.half_lt_half, PosRat.addNat_lt_addNat]
        exact ih (canon_of_cons_true h1).2 (canon_of_cons_true h2).2

/-- Exact strict order-isomorphism between canonical `FracStack` and `PosRat`. -/
theorem evalStack_lt_iff (a b : FracStack) : FracStack.lt a b ↔ evalStack a < evalStack b := by
  unfold FracStack.lt evalStack
  have hslotLt : ∀ {i j : Nat} (hi : i < j) (x y : List Bool),
      PosRat.addNat i (fracPosVal x) < PosRat.addNat j (fracPosVal y) := by
    intro i j hi x y
    have hdiff : j = i + (j - i) := by omega
    have hpos : 0 < j - i := by omega
    have hsub : j - i = (j - i - 1) + 1 := by omega
    rw [hdiff, ← PosRat.addNat_add, PosRat.addNat_lt_addNat, hsub]
    exact PosRat.lt_of_le_of_lt (fracPosVal_le_one x) (PosRat.one_lt_addNat_succ _ _)
  constructor
  · rintro (hlt | ⟨heq, hstk⟩)
    · exact hslotLt hlt a.stk b.stk
    · rw [heq, PosRat.addNat_lt_addNat]
      exact (fracPosVal_lt_iff a.canon b.canon).mp hstk
  · intro hlt
    by_cases h1 : a.slot < b.slot
    · exact Or.inl h1
    · by_cases h2 : b.slot < a.slot
      · exact False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans hlt (hslotLt h2 b.stk a.stk)))
      · have heq : a.slot = b.slot := by omega
        rw [heq, PosRat.addNat_lt_addNat] at hlt
        exact Or.inr ⟨heq, (fracPosVal_lt_iff a.canon b.canon).mpr hlt⟩

theorem stk_eq_of_fracPosVal_eq {s1 s2 : List Bool}
    (h1 : stripOnes s1 = s1) (h2 : stripOnes s2 = s2)
    (heq : fracPosVal s1 = fracPosVal s2) : s1 = s2 := by
  induction s1 generalizing s2 with
  | nil =>
    exact ((fracPosVal_eq_one_iff h2).mp heq.symm).symm
  | cons b1 r1 ih =>
    cases s2 with
    | nil =>
      exact False.elim (List.noConfusion ((fracPosVal_eq_one_iff h1).mp heq))
    | cons b2 r2 =>
      cases b1 <;> cases b2
      · have hr : fracPosVal r1 = fracPosVal r2 := by
          have hc := congrArg PosRat.double heq
          simpa only [fracPosVal, PosRat.double_half] using hc
        rw [ih (canon_of_cons_false h1) (canon_of_cons_false h2) hr]
      · have hlt : fracPosVal (false :: r1) < fracPosVal (true :: r2) :=
          (fracPosVal_lt_iff h1 h2).mp trivial
        rw [heq] at hlt
        exact False.elim (PosRat.lt_irrefl _ hlt)
      · have hlt : fracPosVal (false :: r2) < fracPosVal (true :: r1) :=
          (fracPosVal_lt_iff h2 h1).mp trivial
        rw [heq] at hlt
        exact False.elim (PosRat.lt_irrefl _ hlt)
      · have hr : fracPosVal r1 = fracPosVal r2 := by
          have hc := congrArg PosRat.double heq
          simp only [fracPosVal, PosRat.double_half] at hc
          exact PosRat.addNat_inj 1 hc
        rw [ih (canon_of_cons_true h1).2 (canon_of_cons_true h2).2 hr]

/-- Exact injectivity of `evalStack : FracStack → PosRat`. -/
theorem evalStack_injective {a b : FracStack} (h : evalStack a = evalStack b) : a = b := by
  have hslot : a.slot = b.slot := by
    by_cases h1 : a.slot < b.slot
    · have hlt := (evalStack_lt_iff a b).mp (Or.inl h1)
      rw [h] at hlt; exact False.elim (PosRat.lt_irrefl _ hlt)
    · by_cases h2 : b.slot < a.slot
      · have hlt := (evalStack_lt_iff b a).mp (Or.inl h2)
        rw [h] at hlt; exact False.elim (PosRat.lt_irrefl _ hlt)
      · omega
  unfold evalStack at h
  rw [hslot] at h
  have hfrac : fracPosVal a.stk = fracPosVal b.stk := PosRat.addNat_inj b.slot h
  exact FracStack.ext hslot (stk_eq_of_fracPosVal_eq a.canon b.canon hfrac)

theorem evalStack_eq_iff (a b : FracStack) : evalStack a = evalStack b ↔ a = b :=
  ⟨evalStack_injective, fun h => congrArg evalStack h⟩

/-- Numerator of `fracPosVal bs` over denominator `2 ^ bs.length`. -/
def fracDyadNum : List Bool → Nat
  | [] => 1
  | false :: rest => fracDyadNum rest
  | true :: rest => 2 ^ rest.length + fracDyadNum rest

theorem fracDyadNum_pos (bs : List Bool) : 0 < fracDyadNum bs := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    cases b with
    | false => exact ih
    | true =>
      have hp := PosRat.pow2_pos rest.length
      simp only [fracDyadNum]; omega

theorem fracDyadNum_toPosRat (bs : List Bool) :
    PosRat.mkQ (fracDyadNum bs) (2 ^ bs.length) (fracDyadNum_pos bs) (PosRat.pow2_pos bs.length) =
    fracPosVal bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      change PosRat.mkQ (fracDyadNum rest) (2 ^ (rest.length + 1)) _ _ = PosRat.half (fracPosVal rest)
      rw [← ih]
      apply Quotient.sound
      change fracDyadNum rest * (2 * 2 ^ rest.length) = fracDyadNum rest * 2 ^ (rest.length + 1)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2]
    | true =>
      change PosRat.mkQ (2 ^ rest.length + fracDyadNum rest) (2 ^ (rest.length + 1)) _ _ =
             PosRat.half (PosRat.addNat 1 (fracPosVal rest))
      rw [← ih]
      apply Quotient.sound
      change (2 ^ rest.length + fracDyadNum rest) * (2 * 2 ^ rest.length) =
             (1 * 2 ^ rest.length + fracDyadNum rest) * 2 ^ (rest.length + 1)
      rw [Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2]

/-- Direct evaluation of `FracStack` to canonical reduced `DyadicPos`. -/
def evalStackDyad (st : FracStack) : DyadicPos :=
  DyadicPos.norm
    (st.slot * 2 ^ st.stk.length + fracDyadNum st.stk)
    st.stk.length
    (Nat.add_pos_right _ (fracDyadNum_pos st.stk))

theorem evalStackDyad_toPosRat (st : FracStack) :
    (evalStackDyad st).toPosRat = evalStack st := by
  unfold evalStackDyad evalStack
  rw [DyadicPos.norm_toPosRat, ← fracDyadNum_toPosRat st.stk]
  apply Quotient.sound
  change (st.slot * 2 ^ st.stk.length + fracDyadNum st.stk) * 2 ^ st.stk.length =
         (st.slot * 2 ^ st.stk.length + fracDyadNum st.stk) * 2 ^ st.stk.length
  rfl

/-- Constructive fractional bit extraction for `1 ≤ rem ≤ 2^e`. -/
def bitsOfRem : Nat → Nat → List Bool
  | 0, _ => []
  | e + 1, rem =>
    if rem ≤ 2 ^ e then false :: bitsOfRem e rem
    else true :: bitsOfRem e (rem - 2 ^ e)

theorem bitsOfRem_length (e rem : Nat) : (bitsOfRem e rem).length = e := by
  induction e generalizing rem with
  | zero => rfl
  | succ k ih =>
    unfold bitsOfRem
    by_cases h : rem ≤ 2 ^ k
    · rw [if_pos h, List.length_cons, ih]
    · rw [if_neg h, List.length_cons, ih]

theorem bitsOfRem_num (e rem : Nat) (h1 : 1 ≤ rem) (h2 : rem ≤ 2 ^ e) :
    fracDyadNum (bitsOfRem e rem) = rem := by
  induction e generalizing rem with
  | zero =>
    change 1 = rem
    have : 2 ^ 0 = 1 := rfl
    omega
  | succ k ih =>
    unfold bitsOfRem
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases h : rem ≤ 2 ^ k
    · rw [if_pos h]
      exact ih rem h1 h
    · rw [if_neg h]
      simp only [fracDyadNum, bitsOfRem_length]
      rw [ih (rem - 2 ^ k) (by omega) (by omega)]
      omega

/-- Exact constructive inverse `ofDyadic : DyadicPos → FracStack`. -/
def ofDyadic (d : DyadicPos) : FracStack :=
  let den := 2 ^ d.exp
  let slot := (d.num - 1) / den
  let rem := d.num - slot * den
  FracStack.mkCanon slot (bitsOfRem d.exp rem)

theorem evalStack_ofDyadic (d : DyadicPos) : evalStack (ofDyadic d) = d.toPosRat := by
  unfold ofDyadic
  dsimp only
  rw [evalStack_mkCanon, ← fracDyadNum_toPosRat]
  have hdenPos : 0 < 2 ^ d.exp := PosRat.pow2_pos d.exp
  have hmod : (d.num - 1) = ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp + (d.num - 1) % 2 ^ d.exp := by
    have := Nat.div_add_mod (d.num - 1) (2 ^ d.exp)
    rw [Nat.mul_comm] at this; exact this.symm
  have hremLt : (d.num - 1) % 2 ^ d.exp < 2 ^ d.exp := Nat.mod_lt _ hdenPos
  have hslotLe : ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp < d.num := by have := d.hnum; omega
  have hrem1 : 1 ≤ d.num - ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp := by omega
  have hrem2 : d.num - ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp ≤ 2 ^ d.exp := by omega
  have hnum := bitsOfRem_num d.exp (d.num - ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp) hrem1 hrem2
  have hlen := bitsOfRem_length d.exp (d.num - ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp)
  unfold DyadicPos.toPosRat PosRat.addNat PosRat.mkQ
  apply Quotient.sound
  change (((d.num - 1) / 2 ^ d.exp) * 2 ^ (bitsOfRem d.exp _).length + fracDyadNum (bitsOfRem d.exp _)) * 2 ^ d.exp =
         d.num * 2 ^ (bitsOfRem d.exp _).length
  rw [hlen, hnum]
  have hsum : ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp + (d.num - ((d.num - 1) / 2 ^ d.exp) * 2 ^ d.exp) = d.num := by
    omega
  rw [hsum]

/-- **Headline Theorem 2.1 (`theorem_fracStack_dyadicPos_bijection`)**:
    `evalStackDyad` and `ofDyadic` form a 100% constructive exact two-sided bijection
    `FracStack <-> DyadicPos`, commuting with `evalStack : FracStack → PosRat` and
    preserving the strict total order `<`. -/
theorem theorem_fracStack_dyadicPos_bijection :
    (∀ d : DyadicPos, evalStackDyad (ofDyadic d) = d) ∧
    (∀ st : FracStack, ofDyadic (evalStackDyad st) = st) ∧
    (∀ a b : FracStack, FracStack.lt a b ↔ evalStack a < evalStack b) ∧
    (∀ a b : FracStack, evalStack a = evalStack b ↔ a = b) := by
  refine ⟨?_, ?_, evalStack_lt_iff, evalStack_eq_iff⟩
  · intro d
    apply DyadicPos.toPosRat_inj
    rw [evalStackDyad_toPosRat, evalStack_ofDyadic]
  · intro st
    apply evalStack_injective
    rw [evalStack_ofDyadic, evalStackDyad_toPosRat]

/-! ============================================================================
    SECTION 3 — Dynamic `POL_MIX` Wire Token Algebra (`StackOp`) <->
                Thompson-`F+` Homeomorphisms (`PosHomeo`) & `BF`/`NB` Bridges
    ============================================================================ -/

/-- Exact order-preserving homeomorphism on `PosRat` representing Thompson's `F+` wire actions. -/
structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.fwd_inj (f : PosHomeo) {x y : PosRat} (h : f.fwd x = f.fwd y) : x = y := by
  have h1 := congrArg f.bwd h
  rwa [f.bwd_fwd, f.bwd_fwd] at h1

theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have hfy : y ≤ x := by simpa [f.fwd_bwd] using f.mono hge
    have heq : x = y := PosRat.le_antisymm h hfy
    rw [heq]; exact PosRat.le_refl _

theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y :=
  PosRat.lt_of_le_of_ne (f.mono (PosRat.le_of_lt h))
    (fun heq => PosRat.lt_irrefl x ((f.fwd_inj heq) ▸ h))

/-- Extensional equality of `PosHomeo` wire homeomorphisms. -/
def HomeoEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t

theorem HomeoEq.refl (u : PosHomeo) : HomeoEq u u := fun _ => rfl
theorem HomeoEq.symm {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq v u := fun t => (h t).symm
theorem HomeoEq.trans {u v w : PosHomeo} (h1 : HomeoEq u v) (h2 : HomeoEq v w) : HomeoEq u w :=
  fun t => (h1 t).trans (h2 t)

theorem HomeoEq.bwd_eq {u v : PosHomeo} (h : HomeoEq u v) (t : PosRat) : u.bwd t = v.bwd t := by
  apply u.fwd_inj
  rw [u.fwd_bwd, h (v.bwd t), v.fwd_bwd]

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

/-- Diagrammatic composition `(PosHomeo.comp u v).fwd x = v.fwd (u.fwd x)`. -/
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd x := v.fwd (u.fwd x)
  bwd x := u.bwd (v.bwd x)
  fwd_bwd x := by rw [u.fwd_bwd, v.fwd_bwd]
  bwd_fwd x := by rw [v.bwd_fwd, u.bwd_fwd]
  mono h := v.mono (u.mono h)

theorem HomeoEq.inv {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq u.inv v.inv :=
  fun t => h.bwd_eq t

theorem HomeoEq.comp {u1 u2 v1 v2 : PosHomeo} (hu : HomeoEq u1 u2) (hv : HomeoEq v1 v2) :
    HomeoEq (PosHomeo.comp u1 v1) (PosHomeo.comp u2 v2) := fun t => by
  change v1.fwd (u1.fwd t) = v2.fwd (u2.fwd t)
  rw [hu t, hv (u2.fwd t)]

def iterateHomeo (w : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | k + 1 => PosHomeo.comp (iterateHomeo w k) w

/-- Elementary Thompson-`F` generator `f_0` (`x ≤ 1 ? 2x : x + 1`). -/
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

/-- Inverse generator `f_0⁻¹` (`x ≤ 2 ? x/2 : x - 1`). -/
def genX : PosHomeo := genx.inv

/-- Right-shift lift `lift(w)` fixing `(0, 1]` pointwise and acting as `1 + w(x - 1)` on `(1, ∞)`. -/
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

theorem HomeoEq.liftHomeo {u v : PosHomeo} (h : HomeoEq u v) :
    HomeoEq (liftHomeo u) (liftHomeo v) := fun t => by
  change (if t ≤ PosRat.one then t else PosRat.addNat 1 (u.fwd (PosRat.subOne t))) =
         (if t ≤ PosRat.one then t else PosRat.addNat 1 (v.fwd (PosRat.subOne t)))
  by_cases ht : t ≤ PosRat.one
  · simp only [ht, ↓reduceIte]
  · simp only [ht, ↓reduceIte, h (PosRat.subOne t)]

def liftHomeoIter : Nat → PosHomeo → PosHomeo
  | 0, w => w
  | d + 1, w => liftHomeo (liftHomeoIter d w)

theorem HomeoEq.liftHomeoIter (d : Nat) {u v : PosHomeo} (h : HomeoEq u v) :
    HomeoEq (liftHomeoIter d u) (liftHomeoIter d v) := by
  induction d with
  | zero => exact h
  | succ k ih => exact ih.liftHomeo

/-- Thompson-`F` generator `f_m = lift^m(genx)`. -/
def genxAt (m : Nat) : PosHomeo := liftHomeoIter m genx

/-- Signed generator power `f_m^k` as a `PosHomeo`. -/
def bshiftHomeo (m : Nat) (k : Int) : PosHomeo :=
  if 0 ≤ k then iterateHomeo (genxAt m) k.toNat
  else iterateHomeo (genxAt m).inv (-k).toNat

/-- Beta bridge mode: `bf` (Beta-Free / Skip) or `nb` (Native Beta). -/
inductive BridgeMode where
  | bf
  | nb
  deriving DecidableEq, Repr

def betaFreeBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

def opBridge : BridgeMode → PosHomeo → PosHomeo
  | .bf, w => betaFreeBridge w
  | .nb, w => nativeBetaBridge w

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := by
  change (if t ≤ PosRat.one then _ else _) = _; rw [if_pos ht]

theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  by_cases h1 : t ≤ PosRat.one
  · have heq : t = PosRat.one := PosRat.le_antisymm h1 ht
    subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · change (if t ≤ PosRat.one then _ else _) = _; rw [if_neg h1]

theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := by
  change (if t ≤ PosRat.two then _ else _) = _; rw [if_pos ht]

theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  by_cases h2 : t ≤ PosRat.two
  · have heq : t = PosRat.two := PosRat.le_antisymm h2 ht
    subst heq; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
  · change (if t ≤ PosRat.two then _ else _) = _; rw [if_neg h2]

theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) :
    (liftHomeo w).fwd t = t := by
  change (if t ≤ PosRat.one then _ else _) = _; rw [if_pos ht]

theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) :
    (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by
  have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.one then _ else _) = _; rw [if_neg hnot]

theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) :
    (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by
  rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]

theorem liftHomeo_bwd_addNat_one (w : PosHomeo) (u : PosRat) :
    (liftHomeo w).bwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.bwd u) := by
  have hnot : ¬ (PosRat.addNat 1 u ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one u)
  change (if PosRat.addNat 1 u ≤ PosRat.one then _ else _) = _
  rw [if_neg hnot, PosRat.subOne_addNat_one]

theorem dupLamFan_at_one (wb w : PosHomeo) :
    (dupLamFan wb w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (wb.fwd PosRat.one)) := by
  change (liftHomeo (PosHomeo.comp wb w.inv)).fwd (genx.fwd PosRat.one) = _
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one,
      liftHomeo_eval_addNat_one]
  rfl

theorem theorem_opBridge_congr (mode : BridgeMode) {u v : PosHomeo} (h : HomeoEq u v) :
    HomeoEq (opBridge mode u) (opBridge mode v) := by
  cases mode with
  | bf => exact h.liftHomeo.comp (HomeoEq.refl genX)
  | nb =>
    unfold opBridge nativeBetaBridge
    dsimp only
    rw [h PosRat.one]
    by_cases h1 : v.fwd PosRat.one ≤ PosRat.one
    · rw [if_pos h1, if_pos h1]; exact (HomeoEq.refl genX).comp h
    · rw [if_neg h1, if_neg h1]; exact h.liftHomeo.comp (HomeoEq.refl genX)

/-- High-Ray Exact Shift Law for BOTH `BF` and `NB` bridges (`∀ t ≥ 1, B⁻¹(t) = 1 + w⁻¹(t)`). -/
theorem opBridge_highRay_bwd (mode : BridgeMode) (w : PosHomeo) {t : PosRat} (ht : PosRat.one ≤ t) :
    (opBridge mode w).bwd t = PosRat.addNat 1 (w.bwd t) := by
  cases mode with
  | bf =>
    change (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd t)
    rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]
  | nb =>
    unfold opBridge nativeBetaBridge
    dsimp only
    by_cases hw : w.fwd PosRat.one ≤ PosRat.one
    · rw [if_pos hw]
      change genx.fwd (w.bwd t) = PosRat.addNat 1 (w.bwd t)
      have h1w : PosRat.one ≤ w.bwd t := by
        have hm := w.bwd_mono (PosRat.le_trans hw ht); rwa [w.bwd_fwd] at hm
      exact genx_eval_ge_one h1w
    · rw [if_neg hw]
      change (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd t)
      rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]

/-- **Headline Theorem 3.1 (`theorem_BF_vs_NB_exact_highRay_and_gauge_factorization`)**:
    For EVERY `w : PosHomeo`:
    1. `BF` and `NB` satisfy the IDENTICAL High-Ray backward law `B⁻¹(t) = 1 + w⁻¹(t)` on `[1, ∞)`;
    2. `BF` and `NB` satisfy the IDENTICAL High-Ray forward law `B(1 + s) = w(s)` on `[w⁻¹(1), ∞)`;
    3. `nativeBetaBridge w` factors as `PosHomeo.comp (betaFreeBridge w) ψ` where the local gauge
       factor `ψ := PosHomeo.comp (betaFreeBridge w).inv (nativeBetaBridge w)` fixes EVERY `y ≥ 1`
       pointwise (`∀ y ≥ 1, ψ.fwd y = y`)! -/
theorem theorem_BF_vs_NB_exact_highRay_and_gauge_factorization (w : PosHomeo) :
    (∀ t : PosRat, PosRat.one ≤ t →
      (betaFreeBridge w).bwd t = PosRat.addNat 1 (w.bwd t) ∧
      (nativeBetaBridge w).bwd t = PosRat.addNat 1 (w.bwd t)) ∧
    (∀ s : PosRat, w.bwd PosRat.one ≤ s →
      (betaFreeBridge w).fwd (PosRat.addNat 1 s) = w.fwd s ∧
      (nativeBetaBridge w).fwd (PosRat.addNat 1 s) = w.fwd s) ∧
    (let ψ := PosHomeo.comp (betaFreeBridge w).inv (nativeBetaBridge w)
     (∀ y : PosRat, PosRat.one ≤ y → ψ.fwd y = y) ∧
     HomeoEq (nativeBetaBridge w) (PosHomeo.comp (betaFreeBridge w) ψ)) := by
  have hBwd : ∀ t, PosRat.one ≤ t →
      (betaFreeBridge w).bwd t = PosRat.addNat 1 (w.bwd t) ∧
      (nativeBetaBridge w).bwd t = PosRat.addNat 1 (w.bwd t) :=
    fun t ht => ⟨opBridge_highRay_bwd .bf w ht, opBridge_highRay_bwd .nb w ht⟩
  refine ⟨hBwd, ?_, ?_⟩
  · intro s hs
    have h1w : PosRat.one ≤ w.fwd s := by
      have hm := w.mono hs; rwa [w.fwd_bwd] at hm
    have ⟨hbf, hnb⟩ := hBwd (w.fwd s) h1w
    rw [w.bwd_fwd] at hbf hnb
    constructor
    · have hc := congrArg (betaFreeBridge w).fwd hbf
      rw [(betaFreeBridge w).fwd_bwd] at hc; exact hc.symm
    · have hc := congrArg (nativeBetaBridge w).fwd hnb
      rw [(nativeBetaBridge w).fwd_bwd] at hc; exact hc.symm
  · dsimp only
    constructor
    · intro y hy
      change (nativeBetaBridge w).fwd ((betaFreeBridge w).bwd y) = y
      rw [(hBwd y hy).1, ← (hBwd y hy).2, (nativeBetaBridge w).fwd_bwd]
    · intro t
      change (nativeBetaBridge w).fwd t =
             (nativeBetaBridge w).fwd ((betaFreeBridge w).bwd ((betaFreeBridge w).fwd t))
      rw [(betaFreeBridge w).bwd_fwd]

/-! ### Dynamic Fraction-Stack / `POL_MIX` Wire Token Algebra (`StackOp`) -/

/-- Exact forward Thompson-`F` generator `f_m` on canonical `FracStack`. -/
def evalStepFwd (m : Nat) : FracStack → FracStack
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else ⟨s + 1, stk, hcan⟩

/-- Exact inverse Thompson-`F` generator `f_m⁻¹` on canonical `FracStack`. -/
def evalStepBwd (m : Nat) : FracStack → FracStack
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (fun hc => List.noConfusion hc)⟩
    else ⟨s - 1, stk, hcan⟩

theorem evalStepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  unfold evalStepFwd; dsimp only; rw [if_pos h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  unfold evalStepFwd; dsimp only; rw [if_neg (Nat.lt_irrefl m), if_pos rfl]

theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hcan : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hcan⟩ = ⟨m, rest, canon_of_cons_false hcan⟩ := by
  unfold evalStepFwd; dsimp only; rw [if_neg (Nat.lt_irrefl m), if_pos rfl]

theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hcan : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hcan⟩ = ⟨m + 1, rest, (canon_of_cons_true hcan).2⟩ := by
  unfold evalStepFwd; dsimp only; rw [if_neg (Nat.lt_irrefl m), if_pos rfl]

theorem evalStepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  unfold evalStepFwd; dsimp only; rw [if_neg h1, if_neg h2]

theorem evalStepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  unfold evalStepBwd; dsimp only; rw [if_pos h]

theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hcan⟩ = ⟨m, false :: stk, canon_cons_false hcan⟩ := by
  unfold evalStepBwd; dsimp only; rw [if_neg (Nat.lt_irrefl m), if_pos rfl]

theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  have h2 : ¬ m + 1 = m := by omega
  unfold evalStepBwd; dsimp only; rw [if_neg h1, if_neg h2, if_pos rfl]

theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hcan : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (fun hc => List.noConfusion hc)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  have h2 : ¬ m + 1 = m := by omega
  unfold evalStepBwd; dsimp only; rw [if_neg h1, if_neg h2, if_pos rfl]

theorem evalStepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : ¬ s = m := by omega
  have h3 : ¬ s = m + 1 := by omega
  unfold evalStepBwd; dsimp only; rw [if_neg h1, if_neg h2, if_neg h3]

theorem evalStepFwd_evalStepBwd (m : Nat) (x : FracStack) :
    evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases h1 : s < m
  · rw [evalStepBwd_lt h1, evalStepFwd_lt h1]
  · by_cases h2 : s = m
    · subst s; rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases h3 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [evalStepBwd_gt1 hgt, evalStepFwd_gt (by omega : m < s - 1)]
        apply FracStack.ext <;> dsimp only <;> omega

theorem evalStepBwd_evalStepFwd (m : Nat) (x : FracStack) :
    evalStepBwd m (evalStepFwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases h1 : s < m
  · rw [evalStepFwd_lt h1, evalStepBwd_lt h1]
  · by_cases h2 : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b with
        | false => rw [evalStepFwd_eq_false, evalStepBwd_eq]
        | true =>
          have hneR := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact False.elim (hneR rfl)
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt1 (by omega : m + 1 < s + 1)]
      apply FracStack.ext <;> dsimp only <;> omega

/-- Exact Thompson-`F` presentation on canonical `FracStack`: `f_{m1} (f_{m2} x) = f_{m2+1} (f_{m1} x)`. -/
theorem thompson_F_relation_stack {m1 m2 : Nat} (hlt : m1 < m2) (x : FracStack) :
    evalStepFwd m1 (evalStepFwd m2 x) = evalStepFwd (m2 + 1) (evalStepFwd m1 x) := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases h1 : s < m1
  · rw [evalStepFwd_lt (by omega : s < m2), evalStepFwd_lt h1, evalStepFwd_lt (by omega : s < m2 + 1)]
  · by_cases h2 : s = m1
    · subst s
      rw [evalStepFwd_lt hlt]
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
      | cons b rest =>
        cases b with
        | false => rw [evalStepFwd_eq_false, evalStepFwd_lt (by omega : m1 < m2 + 1)]
        | true => rw [evalStepFwd_eq_true, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
    · by_cases h3 : s < m2
      · rw [evalStepFwd_lt h3, evalStepFwd_gt (by omega : m1 < s), evalStepFwd_lt (by omega : s + 1 < m2 + 1)]
      · by_cases h4 : s = m2
        · subst s
          rw [evalStepFwd_gt (by omega : m1 < m2)]
          cases stk with
          | nil => rw [evalStepFwd_eq_nil, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_nil]
          | cons b rest =>
            cases b with
            | false => rw [evalStepFwd_eq_false, evalStepFwd_gt (by omega : m1 < m2), evalStepFwd_eq_false]
            | true => rw [evalStepFwd_eq_true, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_true]
        · rw [evalStepFwd_gt (by omega : m2 < s), evalStepFwd_gt (by omega : m1 < s + 1),
              evalStepFwd_gt (by omega : m1 < s), evalStepFwd_gt (by omega : m2 + 1 < s + 1)]

/-- Dynamic `POL_MIX` bit-stream separation: distinct canonical stacks remain distinct under `f_m⁻¹`. -/
theorem thompson_dyadic_no_1bit_collision (m : Nat) (s1 s2 : List Bool)
    (h1 : stripOnes s1 = s1) (h2 : stripOnes s2 = s2) (hne : s1 ≠ s2) :
    evalStepBwd m ⟨m, s1, h1⟩ ≠ evalStepBwd m ⟨m, s2, h2⟩ := by
  intro heq
  have hnl : ¬ m < m := by omega
  unfold evalStepBwd at heq
  simp only [hnl, ↓reduceIte] at heq
  have hstk := congrArg FracStack.stk heq
  injection hstk with _ htail
  exact hne htail

/-- Iterate a function `n` times. -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterN f k (f x)

theorem iterN_step_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterN f (k + 1) x = f (iterN f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ j ih => exact ih (f x)

theorem iterN_inv {α : Type} {f g : α → α}
    (hfg : ∀ x, f (g x) = x) (n : Nat) (x : α) :
    iterN f n (iterN g n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterN_step_right, iterN, ih (g x), hfg]

def evalBShift (m : Nat) (k : Int) (x : FracStack) : FracStack :=
  if 0 ≤ k then iterN (evalStepFwd m) k.toNat x
  else iterN (evalStepBwd m) (-k).toNat x

/-- Dynamic fraction-stack / `POL_MIX` wire token AST (matching `LSRope` / `PolMixRope`). -/
inductive StackOp where
  | id
  | bshift (m : Nat) (k : Int)
  | cat    (a b : StackOp)
  | rev    (a : StackOp)
  | lift   (a : StackOp) (d : Nat)
  deriving Repr, DecidableEq

/-- Exact total evaluation of `StackOp` on `FracStack` (diagrammatic order: `cat a b` applies `a` then `b`). -/
def evalStackOp : StackOp → FracStack → FracStack
  | .id, x => x
  | .bshift m k, x => evalBShift m k x
  | .cat a b, x => evalStackOp b (evalStackOp a x)
  | .rev a, x => evalStackOpRev a x
  | .lift a d, x =>
    if x.slot < d then x
    else
      let y := evalStackOp a ⟨x.slot - d, x.stk, x.canon⟩
      ⟨y.slot + d, y.stk, y.canon⟩
where
  evalStackOpRev : StackOp → FracStack → FracStack
    | .id, x => x
    | .bshift m k, x => evalBShift m (-k) x
    | .cat a b, x => evalStackOpRev a (evalStackOpRev b x)
    | .rev a, x => evalStackOp a x
    | .lift a d, x =>
      if x.slot < d then x
      else
        let y := evalStackOpRev a ⟨x.slot - d, x.stk, x.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩

/-- Compact normalizing wire-token constructors (keeping kernel evaluation fast!). -/
def mkStackCat : StackOp → StackOp → StackOp
  | .id, b => b
  | a, .id => a
  | a, b => .cat a b

def mkStackRev : StackOp → StackOp
  | .id => .id
  | .bshift m k => .bshift m (-k)
  | .rev a => a
  | .lift a d => .lift (mkStackRev a) d
  | .cat a b => mkStackCat (mkStackRev b) (mkStackRev a)

def mkStackLift (r : StackOp) (d : Nat) : StackOp :=
  match d with
  | 0 => r
  | d' + 1 =>
    match r with
    | .id => .id
    | .bshift m k => .bshift (m + (d' + 1)) k
    | .lift a d0 => .lift a (d0 + (d' + 1))
    | _ => .lift r (d' + 1)

/-- Exact reference beta bridge on `StackOp` for BOTH `BF` and `NB` modes! -/
def refBridge (mode : BridgeMode) (op : StackOp) : StackOp :=
  let del0Bwd : StackOp := .bshift 0 (-1)
  match mode with
  | .bf => mkStackCat (mkStackLift op 1) del0Bwd
  | .nb =>
    if (evalStackOp op FracStack.origin).slot == 0 then
      mkStackCat del0Bwd op
    else
      mkStackCat (mkStackLift op 1) del0Bwd

/-- Exact homomorphism mapping `StackOp` wire tokens into `PosHomeo`. -/
def evalStackOpHomeo : StackOp → PosHomeo
  | .id => PosHomeo.id
  | .bshift m k => bshiftHomeo m k
  | .cat a b => PosHomeo.comp (evalStackOpHomeo a) (evalStackOpHomeo b)
  | .rev a => (evalStackOpHomeo a).inv
  | .lift a d => liftHomeoIter d (evalStackOpHomeo a)

/-- Exact equivariance of `evalStepFwd 0` with `genx`. -/
theorem evalStack_evalStepFwd_zero (st : FracStack) :
    evalStack (evalStepFwd 0 st) = genx.fwd (evalStack st) := by
  rcases st with ⟨s, stk, hcan⟩
  cases s with
  | zero =>
    have hle : evalStack ⟨0, stk, hcan⟩ ≤ PosRat.one := (evalStack_le_one_iff _).mpr rfl
    rw [genx_eval_le_one hle]
    unfold evalStepFwd evalStack
    have hnl : ¬ (0 < 0) := by omega
    simp only [hnl, ↓reduceIte, PosRat.addNat_zero]
    cases stk with
    | nil =>
      change PosRat.addNat 1 PosRat.one = PosRat.double PosRat.one
      rw [PosRat.addNat_one_one, PosRat.double_one]
    | cons b rest =>
      cases b with
      | false =>
        change PosRat.addNat 0 (fracPosVal rest) = PosRat.double (PosRat.half (fracPosVal rest))
        rw [PosRat.addNat_zero, PosRat.double_half]
      | true =>
        change PosRat.addNat 1 (fracPosVal rest) =
               PosRat.double (PosRat.half (PosRat.addNat 1 (fracPosVal rest)))
        rw [PosRat.double_half]
  | succ k =>
    have hgt : PosRat.one < evalStack ⟨k + 1, stk, hcan⟩ :=
      (evalStack_gt_one_iff _).mpr (Nat.succ_pos k)
    rw [genx_eval_ge_one (PosRat.le_of_lt hgt)]
    unfold evalStepFwd evalStack
    have h1 : ¬ (k + 1 < 0) := by omega
    have h2 : ¬ (k + 1 = 0) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [PosRat.addNat_add, Nat.add_comm 1 (k + 1)]

/-- Exact equivariance of `liftHomeoIter d` on `evalStack`. -/
theorem liftHomeoIter_evalStack (d : Nat) (w : PosHomeo) (st : FracStack) :
    (liftHomeoIter d w).fwd (evalStack st) =
    if st.slot < d then evalStack st
    else PosRat.addNat d (w.fwd (evalStack ⟨st.slot - d, st.stk, st.canon⟩)) := by
  induction d generalizing st with
  | zero =>
    have hnl : ¬ st.slot < 0 := by omega
    rw [if_neg hnl]
    unfold liftHomeoIter
    rw [PosRat.addNat_zero]
    have heq : (⟨st.slot - 0, st.stk, st.canon⟩ : FracStack) = st := by
      apply FracStack.ext <;> dsimp only <;> omega
    rw [heq]
  | succ k ih =>
    change (liftHomeo (liftHomeoIter k w)).fwd (evalStack st) = _
    cases hs : st.slot with
    | zero =>
      have hle : evalStack st ≤ PosRat.one := (evalStack_le_one_iff st).mpr hs
      rw [liftHomeo_eval_le_one _ hle, if_pos (by omega)]
    | succ s' =>
      have hgt : PosRat.one < evalStack st := (evalStack_gt_one_iff st).mpr (by omega)
      have hsub : PosRat.subOne (evalStack st) = evalStack ⟨s', st.stk, st.canon⟩ := by
        unfold evalStack
        rw [hs, Nat.add_comm s' 1, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
      rw [liftHomeo_eval_gt_one _ hgt, hsub, ih ⟨s', st.stk, st.canon⟩]
      dsimp only
      by_cases hlt : s' < k
      · have hlt' : s' + 1 < k + 1 := by omega
        rw [if_pos hlt, if_pos hlt']
        unfold evalStack
        rw [hs, PosRat.addNat_add, Nat.add_comm 1 s']
      · have hlt' : ¬ (s' + 1 < k + 1) := by omega
        rw [if_neg hlt, if_neg hlt', PosRat.addNat_add, Nat.add_comm 1 k]
        have hsubEq : (⟨s' - k, st.stk, st.canon⟩ : FracStack) =
                      ⟨s' + 1 - (k + 1), st.stk, st.canon⟩ := by
          apply FracStack.ext <;> dsimp only <;> omega
        rw [hsubEq]

/-- **Headline Theorem 3.2 (`theorem_evalStack_evalStepFwd` & `theorem_evalStack_evalStepBwd`)**:
    For EVERY generator index `m : Nat` and EVERY canonical fraction stack `st : FracStack`:
      `evalStack (evalStepFwd m st) = (genxAt m).fwd (evalStack st)`
      `evalStack (evalStepBwd m st) = (genxAt m).bwd (evalStack st)`! -/
theorem theorem_evalStack_evalStepFwd (m : Nat) (st : FracStack) :
    evalStack (evalStepFwd m st) = (genxAt m).fwd (evalStack st) := by
  unfold genxAt
  rw [liftHomeoIter_evalStack]
  rcases st with ⟨s, stk, hcan⟩
  dsimp only
  by_cases hlt : s < m
  · rw [if_pos hlt, evalStepFwd_lt hlt]
  · rw [if_neg hlt, ← evalStack_evalStepFwd_zero ⟨s - m, stk, hcan⟩]
    by_cases heq : s = m
    · subst s
      have hsub0 : (⟨m - m, stk, hcan⟩ : FracStack) = ⟨0, stk, hcan⟩ := by
        apply FracStack.ext <;> dsimp only <;> omega
      rw [hsub0]
      cases stk with
      | nil =>
        rw [evalStepFwd_eq_nil m, evalStepFwd_eq_nil 0]
        unfold evalStack; dsimp only; rw [PosRat.addNat_add]
      | cons b rest =>
        cases b with
        | false =>
          rw [evalStepFwd_eq_false m, evalStepFwd_eq_false 0]
          unfold evalStack; dsimp only; rw [PosRat.addNat_zero]
        | true =>
          rw [evalStepFwd_eq_true m, evalStepFwd_eq_true 0]
          unfold evalStack; dsimp only; rw [PosRat.addNat_add]
    · have hgt : m < s := by omega
      have hgt0 : 0 < s - m := by omega
      rw [evalStepFwd_gt hgt, evalStepFwd_gt hgt0]
      unfold evalStack; dsimp only
      rw [PosRat.addNat_add]
      have hadd : m + (s - m + 1) = s + 1 := by omega
      rw [hadd]

theorem theorem_evalStack_evalStepBwd (m : Nat) (st : FracStack) :
    evalStack (evalStepBwd m st) = (genxAt m).bwd (evalStack st) := by
  apply (genxAt m).fwd_inj
  rw [(genxAt m).fwd_bwd, ← theorem_evalStack_evalStepFwd, evalStepFwd_evalStepBwd]

theorem evalStack_evalBShift (m : Nat) (k : Int) (st : FracStack) :
    evalStack (evalBShift m k st) = (bshiftHomeo m k).fwd (evalStack st) := by
  unfold evalBShift bshiftHomeo
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_pos hk]
    generalize k.toNat = n
    induction n generalizing st with
    | zero => rfl
    | succ j ih =>
      rw [iterN_step_right, theorem_evalStack_evalStepFwd, ih]; rfl
  · rw [if_neg hk, if_neg hk]
    generalize (-k).toNat = n
    induction n generalizing st with
    | zero => rfl
    | succ j ih =>
      rw [iterN_step_right, theorem_evalStack_evalStepBwd, ih]; rfl

theorem evalBShift_neg_homeo (m : Nat) (k : Int) :
    HomeoEq (bshiftHomeo m (-k)) (bshiftHomeo m k).inv := by
  have hIterInv : ∀ (w : PosHomeo) (n : Nat),
      HomeoEq (iterateHomeo w.inv n) (iterateHomeo w n).inv := by
    intro w n
    induction n with
    | zero => exact HomeoEq.refl _
    | succ j ih =>
      intro t
      have hcomm : ∀ (r : Nat) (x : PosRat),
          (iterateHomeo w.inv r).fwd (w.bwd x) = w.bwd ((iterateHomeo w.inv r).fwd x) := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ q ihq =>
          intro x
          change w.bwd ((iterateHomeo w.inv q).fwd (w.bwd x)) = w.bwd (w.bwd ((iterateHomeo w.inv q).fwd x))
          rw [ihq x]
      change w.bwd ((iterateHomeo w.inv j).fwd t) = (iterateHomeo w j).inv.fwd (w.bwd t)
      rw [← ih (w.bwd t), hcomm j t]
  intro t
  unfold bshiftHomeo
  by_cases hz : k = 0
  · subst hz; rfl
  · by_cases hk : 0 ≤ k
    · have hneg : ¬ (0 ≤ -k) := by omega
      have hnn : -(-k) = k := by omega
      rw [if_neg hneg, if_pos hk, hnn]
      exact hIterInv (genxAt m) k.toNat t
    · have hpos : 0 ≤ -k := by omega
      rw [if_pos hpos, if_neg hk]
      have h1 := hIterInv (genxAt m) (-k).toNat
      have h2 := h1.inv.symm t
      exact h2

/-- **Headline Theorem 3.3 (`theorem_evalStack_evalStackOp`)**:
    EXACT HOMOMORPHIC EQUIVARIANCE OF EVERY `StackOp` (`POL_MIX` WIRE TOKEN) WITH `PosHomeo`:
    For EVERY `op : StackOp` and EVERY canonical `st : FracStack`:
      `evalStack (evalStackOp op st) = (evalStackOpHomeo op).fwd (evalStack st)`
      `evalStack (evalStackOp (.rev op) st) = (evalStackOpHomeo op).bwd (evalStack st)`! -/
theorem evalStack_evalStackOp_mutual (op : StackOp) :
    (∀ st : FracStack, evalStack (evalStackOp op st) = (evalStackOpHomeo op).fwd (evalStack st)) ∧
    (∀ st : FracStack, evalStack (evalStackOp.evalStackOpRev op st) = (evalStackOpHomeo op).bwd (evalStack st)) := by
  induction op with
  | id => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | bshift m k =>
    refine ⟨fun st => evalStack_evalBShift m k st, fun st => ?_⟩
    change evalStack (evalBShift m (-k) st) = (bshiftHomeo m k).bwd (evalStack st)
    rw [evalStack_evalBShift, evalBShift_neg_homeo]
    rfl
  | cat a b iha ihb =>
    refine ⟨fun st => ?_, fun st => ?_⟩
    · change evalStack (evalStackOp b (evalStackOp a st)) =
             (evalStackOpHomeo b).fwd ((evalStackOpHomeo a).fwd (evalStack st))
      rw [ihb.1, iha.1]
    · change evalStack (evalStackOp.evalStackOpRev a (evalStackOp.evalStackOpRev b st)) =
             (evalStackOpHomeo a).bwd ((evalStackOpHomeo b).bwd (evalStack st))
      rw [iha.2, ihb.2]
  | rev a iha =>
    exact ⟨iha.2, iha.1⟩
  | lift a d iha =>
    refine ⟨fun st => ?_, fun st => ?_⟩
    · change evalStack (if st.slot < d then st
        else let y := evalStackOp a ⟨st.slot - d, st.stk, st.canon⟩; ⟨y.slot + d, y.stk, y.canon⟩) =
        (liftHomeoIter d (evalStackOpHomeo a)).fwd (evalStack st)
      rw [liftHomeoIter_evalStack]
      by_cases hlt : st.slot < d
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]
        dsimp only
        rw [← iha.1 ⟨st.slot - d, st.stk, st.canon⟩]
        unfold evalStack; dsimp only
        rw [PosRat.addNat_add, Nat.add_comm d _]
    · have hBwdLift : ∀ (k : Nat) (w : PosHomeo) (x : FracStack),
          (liftHomeoIter k w).bwd (evalStack x) =
          if x.slot < k then evalStack x
          else PosRat.addNat k (w.bwd (evalStack ⟨x.slot - k, x.stk, x.canon⟩)) := by
        intro k w x
        have hInvEq : ∀ (r : Nat) (u : PosHomeo),
            HomeoEq (liftHomeoIter r u).inv (liftHomeoIter r u.inv) := by
          intro r u
          induction r with
          | zero => exact HomeoEq.refl _
          | succ q ihq =>
            intro t
            change (liftHomeo (liftHomeoIter q u)).bwd t = (liftHomeo (liftHomeoIter q u.inv)).fwd t
            unfold liftHomeo; dsimp only
            by_cases ht : t ≤ PosRat.one
            · rw [if_pos ht, if_pos ht]
            · rw [if_neg ht, if_neg ht]
              exact congrArg (PosRat.addNat 1) (ihq (PosRat.subOne t))
        change (liftHomeoIter k w).inv.fwd (evalStack x) = _
        rw [hInvEq k w (evalStack x), liftHomeoIter_evalStack]
        rfl
      change evalStack (if st.slot < d then st
        else let y := evalStackOp.evalStackOpRev a ⟨st.slot - d, st.stk, st.canon⟩; ⟨y.slot + d, y.stk, y.canon⟩) =
        (liftHomeoIter d (evalStackOpHomeo a)).bwd (evalStack st)
      rw [hBwdLift]
      by_cases hlt : st.slot < d
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]
        dsimp only
        rw [← iha.2 ⟨st.slot - d, st.stk, st.canon⟩]
        unfold evalStack; dsimp only
        rw [PosRat.addNat_add, Nat.add_comm d _]

theorem theorem_evalStack_evalStackOp (op : StackOp) (st : FracStack) :
    evalStack (evalStackOp op st) = (evalStackOpHomeo op).fwd (evalStack st) :=
  (evalStack_evalStackOp_mutual op).1 st

theorem theorem_evalStack_evalStackOp_rev (op : StackOp) (st : FracStack) :
    evalStack (evalStackOp (.rev op) st) = (evalStackOpHomeo op).bwd (evalStack st) :=
  (evalStack_evalStackOp_mutual op).2 st

theorem evalStackOp_rev_inv_right (op : StackOp) (st : FracStack) :
    evalStackOp op (evalStackOp (.rev op) st) = st := by
  apply evalStack_injective
  rw [theorem_evalStack_evalStackOp, theorem_evalStack_evalStackOp_rev, (evalStackOpHomeo op).fwd_bwd]

theorem evalStackOp_rev_inv_left (op : StackOp) (st : FracStack) :
    evalStackOp (.rev op) (evalStackOp op st) = st := by
  apply evalStack_injective
  rw [theorem_evalStack_evalStackOp_rev, theorem_evalStack_evalStackOp, (evalStackOpHomeo op).bwd_fwd]

theorem evalStackOpHomeo_mkStackCat (a b : StackOp) :
    HomeoEq (evalStackOpHomeo (mkStackCat a b))
            (PosHomeo.comp (evalStackOpHomeo a) (evalStackOpHomeo b)) := by
  cases a <;> cases b <;> exact HomeoEq.refl _

theorem evalStackOpHomeo_mkStackRev (a : StackOp) :
    HomeoEq (evalStackOpHomeo (mkStackRev a)) (evalStackOpHomeo a).inv := by
  induction a with
  | id => exact HomeoEq.refl _
  | bshift m k => exact evalBShift_neg_homeo m k
  | rev r _ => exact HomeoEq.refl _
  | cat u v ihu ihv =>
    change HomeoEq (evalStackOpHomeo (mkStackCat (mkStackRev v) (mkStackRev u)))
                   (PosHomeo.comp (evalStackOpHomeo u) (evalStackOpHomeo v)).inv
    exact (evalStackOpHomeo_mkStackCat _ _).trans (ihv.comp ihu)
  | lift u d ihu =>
    have hInvLift : ∀ (r : Nat) (w : PosHomeo),
        HomeoEq (liftHomeoIter r w.inv) (liftHomeoIter r w).inv := by
      intro r w
      induction r with
      | zero => exact HomeoEq.refl _
      | succ q ihq =>
        intro t
        change (liftHomeo (liftHomeoIter q w.inv)).fwd t = (liftHomeo (liftHomeoIter q w)).bwd t
        unfold liftHomeo; dsimp only
        by_cases ht : t ≤ PosRat.one
        · rw [if_pos ht, if_pos ht]
        · rw [if_neg ht, if_neg ht]
          exact congrArg (PosRat.addNat 1) (ihq (PosRat.subOne t))
    exact (HomeoEq.liftHomeoIter d ihu).trans (hInvLift d (evalStackOpHomeo u))

theorem liftHomeoIter_add (d1 d2 : Nat) (w : PosHomeo) :
    HomeoEq (liftHomeoIter (d1 + d2) w) (liftHomeoIter d2 (liftHomeoIter d1 w)) := by
  induction d2 with
  | zero => exact HomeoEq.refl _
  | succ k ih =>
    have hadd : d1 + (k + 1) = (d1 + k) + 1 := by omega
    rw [hadd]
    exact ih.liftHomeo

theorem liftHomeoIter_id (d : Nat) : HomeoEq (liftHomeoIter d PosHomeo.id) PosHomeo.id := by
  induction d with
  | zero => exact HomeoEq.refl _
  | succ k ih =>
    intro t
    change (if t ≤ PosRat.one then t else PosRat.addNat 1 ((liftHomeoIter k PosHomeo.id).fwd (PosRat.subOne t))) = t
    by_cases ht : t ≤ PosRat.one
    · rw [if_pos ht]
    · rw [if_neg ht, ih (PosRat.subOne t)]
      exact PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr ht)

theorem liftHomeoIter_bshift (d m : Nat) (k : Int) :
    HomeoEq (bshiftHomeo (m + d) k) (liftHomeoIter d (bshiftHomeo m k)) := by
  have hLiftComp : ∀ (r : Nat) (u v : PosHomeo),
      HomeoEq (PosHomeo.comp (liftHomeoIter r u) (liftHomeoIter r v))
              (liftHomeoIter r (PosHomeo.comp u v)) := by
    intro r u v
    induction r with
    | zero => exact HomeoEq.refl _
    | succ q ihq =>
      intro t
      change (liftHomeo (liftHomeoIter q v)).fwd ((liftHomeo (liftHomeoIter q u)).fwd t) =
             (liftHomeo (liftHomeoIter q (PosHomeo.comp u v))).fwd t
      by_cases ht : t ≤ PosRat.one
      · rw [liftHomeo_eval_le_one _ ht, liftHomeo_eval_le_one _ ht, liftHomeo_eval_le_one _ ht]
      · have hgt := PosRat.lt_iff_not_le.mpr ht
        rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_addNat_one, liftHomeo_eval_gt_one _ hgt]
        exact congrArg (PosRat.addNat 1) (ihq (PosRat.subOne t))
  have hLiftIter : ∀ (r : Nat) (w : PosHomeo) (n : Nat),
      HomeoEq (iterateHomeo (liftHomeoIter r w) n) (liftHomeoIter r (iterateHomeo w n)) := by
    intro r w n
    induction n with
    | zero => exact (liftHomeoIter_id r).symm
    | succ j ih =>
      exact (ih.comp (HomeoEq.refl _)).trans (hLiftComp r (iterateHomeo w j) w)
  have hInvLift : ∀ (r : Nat) (w : PosHomeo),
      HomeoEq (liftHomeoIter r w).inv (liftHomeoIter r w.inv) := by
    intro r w
    induction r with
    | zero => exact HomeoEq.refl _
    | succ q ihq =>
      intro t
      change (liftHomeo (liftHomeoIter q w)).bwd t = (liftHomeo (liftHomeoIter q w.inv)).fwd t
      unfold liftHomeo; dsimp only
      by_cases ht : t ≤ PosRat.one
      · rw [if_pos ht, if_pos ht]
      · rw [if_neg ht, if_neg ht]
        exact congrArg (PosRat.addNat 1) (ihq (PosRat.subOne t))
  unfold bshiftHomeo
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_pos hk]
    have hGen : HomeoEq (genxAt (m + d)) (liftHomeoIter d (genxAt m)) := liftHomeoIter_add m d genx
    have hItCong : ∀ (u v : PosHomeo) (n : Nat), HomeoEq u v →
        HomeoEq (iterateHomeo u n) (iterateHomeo v n) := by
      intro u v n huv
      induction n with
      | zero => exact HomeoEq.refl _
      | succ j ih => exact ih.comp huv
    exact (hItCong _ _ k.toNat hGen).trans (hLiftIter d (genxAt m) k.toNat)
  · rw [if_neg hk, if_neg hk]
    have hGen : HomeoEq (genxAt (m + d)).inv (liftHomeoIter d (genxAt m).inv) :=
      (liftHomeoIter_add m d genx).inv.trans (hInvLift d (genxAt m))
    have hItCong : ∀ (u v : PosHomeo) (n : Nat), HomeoEq u v →
        HomeoEq (iterateHomeo u n) (iterateHomeo v n) := by
      intro u v n huv
      induction n with
      | zero => exact HomeoEq.refl _
      | succ j ih => exact ih.comp huv
    exact (hItCong _ _ (-k).toNat hGen).trans (hLiftIter d (genxAt m).inv (-k).toNat)

theorem evalStackOpHomeo_mkStackLift (r : StackOp) (d : Nat) :
    HomeoEq (evalStackOpHomeo (mkStackLift r d)) (liftHomeoIter d (evalStackOpHomeo r)) := by
  cases d with
  | zero => exact HomeoEq.refl _
  | succ d' =>
    cases r with
    | id => exact (liftHomeoIter_id (d' + 1)).symm
    | bshift m k => exact liftHomeoIter_bshift (d' + 1) m k
    | lift a d0 => exact liftHomeoIter_add d0 (d' + 1) (evalStackOpHomeo a)
    | cat _ _ => exact HomeoEq.refl _
    | rev _ => exact HomeoEq.refl _

/-- **Headline Theorem 3.4 (`theorem_refBridge_eq_opBridge`)**:
    EXACT BRIDGE COMMUTATION FOR BOTH `BF` (`betaFreeBridge`) AND `NB` (`nativeBetaBridge`):
    For EVERY `mode : BridgeMode` and EVERY `op : StackOp`:
      `HomeoEq (evalStackOpHomeo (refBridge mode op)) (opBridge mode (evalStackOpHomeo op))`! -/
theorem theorem_refBridge_eq_opBridge (mode : BridgeMode) (op : StackOp) :
    HomeoEq (evalStackOpHomeo (refBridge mode op)) (opBridge mode (evalStackOpHomeo op)) := by
  have hDel0 : HomeoEq (evalStackOpHomeo (.bshift 0 (-1))) genX := HomeoEq.refl genX
  cases mode with
  | bf =>
    unfold refBridge opBridge betaFreeBridge
    exact (evalStackOpHomeo_mkStackCat _ _).trans
      ((evalStackOpHomeo_mkStackLift op 1).comp hDel0)
  | nb =>
    unfold refBridge opBridge nativeBetaBridge
    dsimp only
    have hCond : ((evalStackOp op FracStack.origin).slot == 0) = true ↔
                 (evalStackOpHomeo op).fwd PosRat.one ≤ PosRat.one := by
      rw [beq_iff_eq, ← evalStack_le_one_iff, theorem_evalStack_evalStackOp, evalStack_origin]
    by_cases hle : (evalStackOpHomeo op).fwd PosRat.one ≤ PosRat.one
    · have ht : ((evalStackOp op FracStack.origin).slot == 0) = true := hCond.mpr hle
      rw [if_pos ht, if_pos hle]
      exact (evalStackOpHomeo_mkStackCat _ _).trans (hDel0.comp (HomeoEq.refl _))
    · have hf : ¬ ((evalStackOp op FracStack.origin).slot == 0) = true :=
        fun h => hle (hCond.mp h)
      rw [if_neg hf, if_neg hle]
      exact (evalStackOpHomeo_mkStackCat _ _).trans
        ((evalStackOpHomeo_mkStackLift op 1).comp hDel0)

/-- Exact reference dynamic fraction-stack pairing oracle (`refOracle`). -/
def refOracle (op : StackOp) (stP stN : FracStack) : Bool :=
  decide (evalStackOp op stP = stN)

/-- Exact Pure-`F+` Thompson-group pairing oracle (`pureFPlusOracle`). -/
def pureFPlusOracle (w : PosHomeo) (ptP ptN : PosRat) : Bool :=
  decide (w.fwd ptP = ptN)

/-- **Headline Theorem 3.5 (`theorem_pureFPlusOracle_eq_refOracle`)**:
    Under exact stack-to-dyadic coupling (`HomeoEq (evalStackOpHomeo op) w`,
    `evalStack stP = ptP`, `evalStack stN = ptN`), `pureFPlusOracle` and `refOracle`
    produce the IDENTICAL Boolean `ANN` vs `COMM` decision! -/
theorem theorem_pureFPlusOracle_eq_refOracle
    {op : StackOp} {w : PosHomeo} {stP stN : FracStack} {ptP ptN : PosRat}
    (hw : HomeoEq (evalStackOpHomeo op) w)
    (hP : evalStack stP = ptP) (hN : evalStack stN = ptN) :
    pureFPlusOracle w ptP ptN = refOracle op stP stN := by
  unfold pureFPlusOracle refOracle
  have hiff : w.fwd ptP = ptN ↔ evalStackOp op stP = stN := by
    rw [← hP, ← hN, ← hw (evalStack stP), ← theorem_evalStack_evalStackOp, evalStack_eq_iff]
  by_cases h : evalStackOp op stP = stN
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun hc => h (hiff.mp hc)), decide_eq_false h]

/-! ============================================================================
    SECTION 4 — Operational `RefStackNet`, `OpNet`, & `PtOpNet`,
                Exact UTLC Compilers, All `9 / 9` S8S10 Rules,
                `PureFPlusRefBisim`, and Universal Base Case (`∀ ct : ClosedTerm`)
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

inductive PortSlot where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  | sock (sid : Nat)
  deriving DecidableEq, Repr

inductive PNKind where
  | ann | comm
  deriving DecidableEq, Repr

/-- Exact classification of all 10 rule outcomes across the 9 S8S10 active-pair classes
    (`era×5`, `beta`, `dup_app`, `dup_lam`, `dup_ann`, and non-identity `dup_comm`). -/
inductive Rule9 where
  | eraEra
  | eraApp
  | eraDupNeg
  | lamEra
  | dupPosEra
  | beta
  | dupApp
  | dupLam
  | dupAnn
  | dupComm
  deriving DecidableEq, Repr

def Rule9.toPNKind : Rule9 → Option PNKind
  | .dupAnn => some .ann
  | .dupComm => some .comm
  | _ => none

/-- Observable net topology (forgetting wire/fan algebra payloads). -/
structure NetTopology where
  nodes      : List (Nat × NodeTag × Nat)
  wires      : List (PortEndpoint × PortEndpoint)
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat
  deriving DecidableEq, Repr

def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep

/-! ### 4A. Dynamic Fraction-Stack Reference Net (`RefStackNet`) -/

structure RefStackNode where
  id     : Nat
  tag    : NodeTag
  origin : Nat
  stack  : FracStack
  deriving DecidableEq, Repr

structure RefStackWire where
  src : PortEndpoint
  dst : PortEndpoint
  op  : StackOp
  deriving DecidableEq, Repr

structure RefStackNet where
  nodes      : List RefStackNode
  wires      : List RefStackWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat
  deriving DecidableEq, Repr

def RefStackNet.topology (R : RefStackNet) : NetTopology :=
  ⟨R.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)),
   R.wires.map (fun e => (e.src, e.dst)),
   R.nextId, R.nextOrigin, R.eventClock⟩

def findRefNode (nodes : List RefStackNode) (nid : Nat) : Option RefStackNode :=
  nodes.find? (fun nd => nd.id == nid)

inductive CompilePlug where
  | port (ep : PortEndpoint)
  | var  (dbIdx : Nat)
  deriving DecidableEq, Repr

structure RefCompileState where
  nodes      : List RefStackNode
  wires      : List RefStackWire
  nextId     : Nat
  nextOrigin : Nat

def RefCompileState.addNode (st : RefCompileState) (tag : NodeTag) (orig : Nat) :
    RefCompileState × Nat :=
  let nid := st.nextId
  let nd : RefStackNode := ⟨nid, tag, orig, FracStack.origin⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig == 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)

def RefCompileState.addWire (st : RefCompileState) (src dst : PortEndpoint) (op : StackOp) :
    RefCompileState :=
  { st with wires := ⟨src, dst, op⟩ :: st.wires }

def wireVarUsesRef (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : RefCompileState) : RefCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) .id
  | [(ep, k)] =>
    st.addWire srcEp ep (.bshift 0 (Int.ofNat k))
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    let st2 := st1.addWire srcEp (.node dupId .p0) .id
    let st3 := st2.addWire (.node dupId .p1) ep1 (.bshift 0 (Int.ofNat k1))
    wireVarUsesRef (.node dupId .p2) rest st3

def compileRefRec (t : UTLC) (st : RefCompileState) :
    CompilePlug × List (Nat × PortEndpoint × Nat) × RefCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileRefRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) .id)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 == 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 == 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesRef (.node lid .p1) boundUses st3
    (.port (.node lid .p0), freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileRefRec fn st1
    let (argPlug, argEnv, st3) := compileRefRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) .id)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep => (argEnv, st4.addWire ep (.node aid .p1) .id)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateRefStackUTLC (t : UTLC) : RefStackNet :=
  let st0 : RefCompileState := ⟨[], [], 0, 1⟩
  let res := compileRefRec t st0
  let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root .id
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩

def translateRefStack (ct : ClosedTerm) : RefStackNet :=
  translateRefStackUTLC ct.term

def removeRefNodes (uid vid : Nat) (ns : List RefStackNode) : List RefStackNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainRefWire (uid vid : Nat) (ws : List RefStackWire) : List RefStackWire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapRefWires (f : PortEndpoint → PortEndpoint) (ws : List RefStackWire) : List RefStackWire :=
  ws.map fun e => ⟨f e.src, f e.dst, e.op⟩

def contractOneSocketRef (sid : Nat) (ws : List RefStackWire) : List RefStackWire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst, mkStackCat e1.op e2.op⟩ :: rest
  | _, _ => rest

def contractSockets4Ref (ws : List RefStackWire) : List RefStackWire :=
  contractOneSocketRef 3 (contractOneSocketRef 2 (contractOneSocketRef 1 (contractOneSocketRef 0 ws)))

def stepRefStage1 (mode : BridgeMode) (net : RefStackNet) (uid vid : Nat) :
    RefStackNet × Option Rule9 :=
  match findRefNode net.nodes uid, findRefNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeRefNodes uid vid net.nodes
    let baseWires := remapRefWires (detachAux4 uid vid) (removeMainRefWire uid vid net.wires)
    let op := em.op
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .eraEra)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, FracStack.origin⟩ ::
                ⟨e2, .posTag .eraPos, 0, FracStack.origin⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, .id⟩ :: ⟨.node e2 .p0, .sock 3, .id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .eraApp)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, FracStack.origin⟩ ::
                ⟨e2, .posTag .eraPos, 0, FracStack.origin⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, .id⟩ :: ⟨.node e2 .p0, .sock 3, .id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .eraDupNeg)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, FracStack.origin⟩ ::
                ⟨e2, .negTag .eraNeg, 0, FracStack.origin⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, .id⟩ :: ⟨.sock 1, .node e2 .p0, .id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .lamEra)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, FracStack.origin⟩ ::
                ⟨e2, .negTag .eraNeg, 0, FracStack.origin⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, .id⟩ :: ⟨.sock 1, .node e2 .p0, .id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .dupPosEra)
    | .posTag .lam, .negTag .app =>
      let B := refBridge mode op
      let ws := ⟨.sock 2, .sock 0, mkStackRev B⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .beta)
    | .posTag .dupPos, .negTag .dupNeg =>
      if refOracle op u.stack v.stack then
        let ws := ⟨.sock 0, .sock 2, op⟩ :: ⟨.sock 1, .sock 3, op⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let stN := evalStackOp (.rev op) v.stack
        let stP := evalStackOp op u.stack
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, stN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, stN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, stP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, stP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, .id⟩ :: ⟨.sock 1, .node cn1 .p0, .id⟩ ::
          ⟨.node cp0 .p0, .sock 2, .id⟩ :: ⟨.node cp1 .p0, .sock 3, .id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, op⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, op⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, op⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, op⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | .posTag .dupPos, .negTag .app =>
      let stNew := evalStackOp op u.stack
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, FracStack.origin⟩ ::
        ⟨a1, .negTag .app, 0, FracStack.origin⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, stNew⟩ ::
        ⟨fP, .posTag .dupPos, u.origin, stNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, op⟩ :: ⟨.sock 1, .node a1 .p0, op⟩ ::
        ⟨.sock 2, .node fN .p0, .id⟩ :: ⟨.node fP .p0, .sock 3, .id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, .id⟩ :: ⟨.node fN .p2, .node a1 .p1, .id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, .id⟩ :: ⟨.node a1 .p2, .node fP .p2, .id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupApp)
    | .posTag .lam, .negTag .dupNeg =>
      let stNew := FracStack.liftSlot1 (evalStackOp (.rev op) v.stack)
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, FracStack.origin⟩ ::
        ⟨l1, .posTag .lam, 0, FracStack.origin⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, stNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, stNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, op⟩ :: ⟨.node l1 .p0, .sock 3, op⟩ ::
        ⟨.node fP .p0, .sock 0, .id⟩ :: ⟨.sock 1, .node fN .p0, .id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, .id⟩ :: ⟨.node l1 .p1, .node fP .p2, .id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, .id⟩ :: ⟨.node fN .p2, .node l1 .p2, .id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupLam)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepRefStack (mode : BridgeMode) (net : RefStackNet) (uid vid : Nat) :
    RefStackNet × Option Rule9 :=
  let (st1, r) := stepRefStage1 mode net uid vid
  ({ st1 with wires := contractSockets4Ref st1.wires }, r)

def runRefSched (mode : BridgeMode) :
    RefStackNet → List (Nat × Nat) → RefStackNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, r) := stepRefStack mode net uid vid
    let (netF, rs) := runRefSched mode net1 rest
    (netF, r :: rs)

/-! ### 4B. Pure-`F+` Thompson-Group `OpNet` (Matching Sprint 66D `fanWire` + Sprint 66A `fanPt`!) -/

structure OpNode where
  id      : Nat
  tag     : NodeTag
  origin  : Nat
  fanWire : PosHomeo

def OpNode.fanPt (nd : OpNode) : PosRat := nd.fanWire.fwd PosRat.one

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

def OpNet.topology (F : OpNet) : NetTopology :=
  ⟨F.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)),
   F.wires.map (fun e => (e.src, e.dst)),
   F.nextId, F.nextOrigin, F.eventClock⟩

def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode :=
  nodes.find? (fun nd => nd.id == nid)

structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) :
    OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, orig, PosHomeo.id⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig == 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)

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
    CompilePlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 == 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 == 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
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

def translateOpNetUTLC (t : UTLC) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  let res := compileOpRec t st0
  let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root PosHomeo.id
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩

def translateOpNet (ct : ClosedTerm) : OpNet :=
  translateOpNetUTLC ct.term

def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire :=
  ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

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

def stepOpStage1 (mode : BridgeMode) (net : OpNet) (uid vid : Nat) :
    OpNet × Option Rule9 :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .eraEra)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .eraApp)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .eraDupNeg)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .lamEra)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .dupPosEra)
    | .posTag .lam, .negTag .app =>
      let B := opBridge mode w
      let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .beta)
    | .posTag .dupPos, .negTag .dupNeg =>
      if pureFPlusOracle w u.fanPt v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let wN := PosHomeo.comp v.fanWire w.inv
        let wP := PosHomeo.comp u.fanWire w
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, wP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, wP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ ::
          ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, PosHomeo.id⟩ ::
        ⟨a1, .negTag .app, 0, PosHomeo.id⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew⟩ ::
        ⟨fP, .posTag .dupPos, u.origin, wNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupApp)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, PosHomeo.id⟩ ::
        ⟨l1, .posTag .lam, 0, PosHomeo.id⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, wNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupLam)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepOpNet (mode : BridgeMode) (net : OpNet) (uid vid : Nat) :
    OpNet × Option Rule9 :=
  let (st1, r) := stepOpStage1 mode net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, r)

def runOpSched (mode : BridgeMode) :
    OpNet → List (Nat × Nat) → OpNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, r) := stepOpNet mode net uid vid
    let (netF, rs) := runOpSched mode net1 rest
    (netF, r :: rs)

/-! ### 4C. Direct `fanPt : PosRat` `PtOpNet` (Matching Sprint 66A `OpNet`!) -/

structure PtOpNode where
  id     : Nat
  tag    : NodeTag
  origin : Nat
  fanPt  : PosRat

structure PtOpNet where
  nodes      : List PtOpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

def PtOpNet.topology (P : PtOpNet) : NetTopology :=
  ⟨P.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)),
   P.wires.map (fun e => (e.src, e.dst)),
   P.nextId, P.nextOrigin, P.eventClock⟩

def OpNode.toPtNode (nd : OpNode) : PtOpNode :=
  ⟨nd.id, nd.tag, nd.origin, nd.fanPt⟩

def OpNet.toPtOpNet (F : OpNet) : PtOpNet :=
  ⟨F.nodes.map OpNode.toPtNode, F.wires, F.nextId, F.nextOrigin, F.eventClock⟩

def findPtOpNode (nodes : List PtOpNode) (nid : Nat) : Option PtOpNode :=
  nodes.find? (fun nd => nd.id == nid)

def removePtOpNodes (uid vid : Nat) (ns : List PtOpNode) : List PtOpNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def stepPtOpStage1 (mode : BridgeMode) (net : PtOpNet) (uid vid : Nat) :
    PtOpNet × Option Rule9 :=
  match findPtOpNode net.nodes uid, findPtOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removePtOpNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .eraEra)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosRat.one⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosRat.one⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .eraApp)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosRat.one⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosRat.one⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .eraDupNeg)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosRat.one⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosRat.one⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .lamEra)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosRat.one⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosRat.one⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, some .dupPosEra)
    | .posTag .lam, .negTag .app =>
      let B := opBridge mode w
      let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .beta)
    | .posTag .dupPos, .negTag .dupNeg =>
      if pureFPlusOracle w u.fanPt v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let pN := w.bwd v.fanPt
        let pP := w.fwd u.fanPt
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, pN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, pN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, pP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, pP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ ::
          ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | .posTag .dupPos, .negTag .app =>
      let pNew := w.fwd u.fanPt
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, PosRat.one⟩ ::
        ⟨a1, .negTag .app, 0, PosRat.one⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, pNew⟩ ::
        ⟨fP, .posTag .dupPos, u.origin, pNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupApp)
    | .posTag .lam, .negTag .dupNeg =>
      let pNew := PosRat.addNat 1 (w.bwd v.fanPt)
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, PosRat.one⟩ ::
        ⟨l1, .posTag .lam, 0, PosRat.one⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, pNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, pNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupLam)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepPtOpNet (mode : BridgeMode) (net : PtOpNet) (uid vid : Nat) :
    PtOpNet × Option Rule9 :=
  let (st1, r) := stepPtOpStage1 mode net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, r)

def runPtOpSched (mode : BridgeMode) :
    PtOpNet → List (Nat × Nat) → PtOpNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, r) := stepPtOpNet mode net uid vid
    let (netF, rs) := runPtOpSched mode net1 rest
    (netF, r :: rs)

def translatePtOpNet (ct : ClosedTerm) : PtOpNet :=
  (translateOpNet ct).toPtOpNet

/-! ### 4D. Exact Invariant Coupling `PureFPlusRefBisim` & Universal Base Case (`∀ ct : ClosedTerm`) -/

/-- Constructive lockstep list relation (zero choice!). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b xs ys} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

/-- Exact node-by-node coupling between `RefStackNode` and `OpNode`. -/
def NodeCoupled (rn : RefStackNode) (fn : OpNode) : Prop :=
  rn.id = fn.id ∧
  rn.tag = fn.tag ∧
  rn.origin = fn.origin ∧
  evalStack rn.stack = fn.fanPt

/-- Exact wire-by-wire coupling between `RefStackWire` and `OpWire`. -/
def WireCoupled (re : RefStackWire) (fe : OpWire) : Prop :=
  re.src = fe.src ∧
  re.dst = fe.dst ∧
  HomeoEq (evalStackOpHomeo re.op) fe.weight

/-- **Core Bisimulation Invariant (`PureFPlusRefBisim R F`)**:
    Couples a reference dynamic fraction-stack net `R : RefStackNet` to a Pure-`F+`
    Thompson-group net `F : OpNet` with exact node/wire topology identity, exact
    `evalStack` fan-coordinate coupling, and exact extensional `StackOp <-> PosHomeo`
    wire coupling! -/
structure PureFPlusRefBisim (R : RefStackNet) (F : OpNet) : Prop where
  nodes_rel   : ListRel NodeCoupled R.nodes F.nodes
  wires_rel   : ListRel WireCoupled R.wires F.wires
  nextId_eq   : R.nextId = F.nextId
  nextOrig_eq : R.nextOrigin = F.nextOrigin
  clock_eq    : R.eventClock = F.eventClock

theorem listRel_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hfg : ∀ a b, R a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hfg _ _ hab, ih]

theorem PureFPlusRefBisim.topology_eq {R : RefStackNet} {F : OpNet}
    (h : PureFPlusRefBisim R F) : R.topology = F.topology := by
  unfold RefStackNet.topology OpNet.topology
  have hn : R.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)) =
            F.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)) :=
    listRel_map_eq h.nodes_rel (fun rn fn hr => by
      rcases hr with ⟨h1, h2, h3, _⟩; rw [h1, h2, h3])
  have hw : R.wires.map (fun e => (e.src, e.dst)) =
            F.wires.map (fun e => (e.src, e.dst)) :=
    listRel_map_eq h.wires_rel (fun re fe hr => by
      rcases hr with ⟨h1, h2, _⟩; rw [h1, h2])
  rw [hn, hw, h.nextId_eq, h.nextOrig_eq, h.clock_eq]

/-- Compiler-state bisimulation coupling for structural induction over `UTLC`. -/
structure CompileStateCoupled (sr : RefCompileState) (so : OpCompileState) : Prop where
  nodes_rel   : ListRel NodeCoupled sr.nodes so.nodes
  wires_rel   : ListRel WireCoupled sr.wires so.wires
  nextId_eq   : sr.nextId = so.nextId
  nextOrig_eq : sr.nextOrigin = so.nextOrigin

theorem compileStateCoupled_addNode {sr : RefCompileState} {so : OpCompileState}
    (h : CompileStateCoupled sr so) (tag : NodeTag) (orig : Nat) :
    CompileStateCoupled (sr.addNode tag orig).1 (so.addNode tag orig).1 ∧
    (sr.addNode tag orig).2 = (so.addNode tag orig).2 := by
  unfold RefCompileState.addNode OpCompileState.addNode
  dsimp only
  refine ⟨⟨?_, h.wires_rel, by rw [h.nextId_eq], by rw [h.nextOrig_eq]⟩, h.nextId_eq⟩
  exact ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ h.nodes_rel

theorem compileStateCoupled_addWire {sr : RefCompileState} {so : OpCompileState}
    (h : CompileStateCoupled sr so) (src dst : PortEndpoint) {op : StackOp} {w : PosHomeo}
    (hw : HomeoEq (evalStackOpHomeo op) w) :
    CompileStateCoupled (sr.addWire src dst op) (so.addWire src dst w) :=
  ⟨h.nodes_rel, ListRel.cons ⟨rfl, rfl, hw⟩ h.wires_rel, h.nextId_eq, h.nextOrig_eq⟩

theorem evalStackOpHomeo_bshift0_ofNat (k : Nat) :
    HomeoEq (evalStackOpHomeo (.bshift 0 (Int.ofNat k))) (iterateHomeo genx k) := by
  have hge : 0 ≤ Int.ofNat k := Int.ofNat_zero_le k
  unfold evalStackOpHomeo bshiftHomeo
  rw [if_pos hge]
  exact HomeoEq.refl _

theorem wireVarUses_coupled (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    {sr : RefCompileState} {so : OpCompileState}
    (h : CompileStateCoupled sr so) :
    CompileStateCoupled (wireVarUsesRef srcEp uses sr) (wireVarUsesOp srcEp uses so) := by
  induction uses generalizing srcEp sr so with
  | nil =>
    unfold wireVarUsesRef wireVarUsesOp
    dsimp only
    have ⟨hc1, hid⟩ := compileStateCoupled_addNode h (.negTag .eraNeg) 0
    rw [hid]
    exact compileStateCoupled_addWire hc1 srcEp (.node (so.addNode (.negTag .eraNeg) 0).2 .p0)
      (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)
  | cons hd tl ih =>
    rcases hd with ⟨ep1, k1⟩
    cases tl with
    | nil =>
      unfold wireVarUsesRef wireVarUsesOp
      exact compileStateCoupled_addWire h srcEp ep1 (evalStackOpHomeo_bshift0_ofNat k1)
    | cons hd2 tl2 =>
      unfold wireVarUsesRef wireVarUsesOp
      dsimp only
      rw [h.nextOrig_eq]
      have ⟨hc1, hid⟩ := compileStateCoupled_addNode h (.negTag .dupNeg) so.nextOrigin
      rw [hid]
      have hc2 := compileStateCoupled_addWire hc1 srcEp
        (.node (so.addNode (.negTag .dupNeg) so.nextOrigin).2 .p0)
        (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)
      have hc3 := compileStateCoupled_addWire hc2
        (.node (so.addNode (.negTag .dupNeg) so.nextOrigin).2 .p1) ep1
        (evalStackOpHomeo_bshift0_ofNat k1)
      exact ih (.node (so.addNode (.negTag .dupNeg) so.nextOrigin).2 .p2) hc3

theorem compileRec_coupled (t : UTLC) :
    ∀ {sr : RefCompileState} {so : OpCompileState}, CompileStateCoupled sr so →
      (compileRefRec t sr).1 = (compileOpRec t so).1 ∧
      (compileRefRec t sr).2.1 = (compileOpRec t so).2.1 ∧
      CompileStateCoupled (compileRefRec t sr).2.2 (compileOpRec t so).2.2 := by
  induction t with
  | var k =>
    intro sr so h; exact ⟨rfl, rfl, h⟩
  | lam body ih =>
    intro sr so h
    unfold compileRefRec compileOpRec
    dsimp only
    have ⟨hc1, hlid⟩ := compileStateCoupled_addNode h (.posTag .lam) 0
    have ⟨hplug, henv, hc2⟩ := ih hc1
    rw [hlid, hplug, henv]
    generalize hlidVal : (so.addNode (.posTag .lam) 0).2 = lid
    cases hp : (compileOpRec body (so.addNode (.posTag .lam) 0).1).1 with
    | port ep =>
      have hc3 := compileStateCoupled_addWire hc2 ep (.node lid .p2)
        (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)
      exact ⟨rfl, rfl, wireVarUses_coupled (.node lid .p1) _ hc3⟩
    | var k =>
      exact ⟨rfl, rfl, wireVarUses_coupled (.node lid .p1) _ hc2⟩
  | app fn arg ihf iha =>
    intro sr so h
    unfold compileRefRec compileOpRec
    dsimp only
    have ⟨hc1, haid⟩ := compileStateCoupled_addNode h (.negTag .app) 0
    have ⟨hfp, hfe, hc2⟩ := ihf hc1
    have ⟨hap, hae, hc3⟩ := iha hc2
    rw [haid, hfp, hfe, hap, hae]
    generalize haidVal : (so.addNode (.negTag .app) 0).2 = aid
    cases hfp' : (compileOpRec fn (so.addNode (.negTag .app) 0).1).1 with
    | port epf =>
      have hc4 := compileStateCoupled_addWire hc3 epf (.node aid .p0)
        (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)
      cases hap' : (compileOpRec arg (compileOpRec fn (so.addNode (.negTag .app) 0).1).2.2).1 with
      | port epa =>
        exact ⟨rfl, rfl, compileStateCoupled_addWire hc4 epa (.node aid .p1)
          (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)⟩
      | var ka =>
        exact ⟨rfl, rfl, hc4⟩
    | var kf =>
      cases hap' : (compileOpRec arg (compileOpRec fn (so.addNode (.negTag .app) 0).1).2.2).1 with
      | port epa =>
        exact ⟨rfl, rfl, compileStateCoupled_addWire hc3 epa (.node aid .p1)
          (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)⟩
      | var ka =>
        exact ⟨rfl, rfl, hc3⟩

/-- **Headline Theorem 4.1 (`theorem_translate_pureFPlusRefBisim` — Universal Base Case)**:
    For **EVERY `ct : ClosedTerm`** (and indeed every `t : UTLC`), the compiled dynamic
    fraction-stack net `translateRefStack ct` and Pure-`F+` net `translateOpNet ct` satisfy
    `PureFPlusRefBisim`! -/
theorem theorem_translate_utlc_pureFPlusRefBisim (t : UTLC) :
    PureFPlusRefBisim (translateRefStackUTLC t) (translateOpNetUTLC t) := by
  unfold translateRefStackUTLC translateOpNetUTLC
  have h0 : CompileStateCoupled ⟨[], [], 0, 1⟩ ⟨[], [], 0, 1⟩ :=
    ⟨ListRel.nil, ListRel.nil, rfl, rfl⟩
  have ⟨hplug, _, hc⟩ := compileRec_coupled t h0
  dsimp only
  rw [hplug]
  cases hp : (compileOpRec t ⟨[], [], 0, 1⟩).1 with
  | port ep =>
    have hcF := compileStateCoupled_addWire hc ep .root
      (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)
    exact ⟨hcF.nodes_rel, hcF.wires_rel, hcF.nextId_eq, hcF.nextOrig_eq, rfl⟩
  | var _ =>
    exact ⟨hc.nodes_rel, hc.wires_rel, hc.nextId_eq, hc.nextOrig_eq, rfl⟩

theorem theorem_translate_pureFPlusRefBisim (ct : ClosedTerm) :
    PureFPlusRefBisim (translateRefStack ct) (translateOpNet ct) :=
  theorem_translate_utlc_pureFPlusRefBisim ct.term

/-! ============================================================================
    SECTION 5 — All-`9 / 9`-Rule Single-Step Lockstep Bisimulation &
                Universal Arbitrary-Schedule Multi-Step Theorem
    ============================================================================ -/

inductive OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop where
  | none : OptRel R none none
  | some {a b} : R a b → OptRel R (some a) (some b)

theorem listRel_find? {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hpq : ∀ a b, R a b → p a = q b) :
    OptRel R (xs.find? p) (ys.find? q) := by
  induction h with
  | nil => exact OptRel.none
  | cons hab _ ih =>
    simp only [List.find?, hpq _ _ hab]
    cases q _ with
    | true => exact OptRel.some hab
    | false => exact ih

theorem listRel_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hpq : ∀ a b, R a b → p a = q b) :
    ListRel R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih =>
    simp only [List.filter, hpq _ _ hab]
    cases q _ with
    | true => exact ListRel.cons hab ih
    | false => exact ih

theorem listRel_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hfg : ∀ a b, R a b → S (f a) (g b)) :
    ListRel S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (hfg _ _ hab) ih

theorem contractOneSocket_bisim (sid : Nat) {rw : List RefStackWire} {fw : List OpWire}
    (h : ListRel WireCoupled rw fw) :
    ListRel WireCoupled (contractOneSocketRef sid rw) (contractOneSocketOp sid fw) := by
  unfold contractOneSocketRef contractOneSocketOp
  dsimp only
  have hInc : OptRel WireCoupled
      (rw.find? (fun e => e.dst == .sock sid))
      (fw.find? (fun e => e.dst == .sock sid)) :=
    listRel_find? h (fun a b hab => by rw [hab.2.1])
  have hOut : OptRel WireCoupled
      (rw.find? (fun e => e.src == .sock sid))
      (fw.find? (fun e => e.src == .sock sid)) :=
    listRel_find? h (fun a b hab => by rw [hab.1])
  have hRest : ListRel WireCoupled
      (rw.filter (fun e => e.src != .sock sid && e.dst != .sock sid))
      (fw.filter (fun e => e.src != .sock sid && e.dst != .sock sid)) :=
    listRel_filter h (fun a b hab => by rw [hab.1, hab.2.1])
  generalize hIncR : rw.find? (fun e => e.dst == .sock sid) = incR at hInc ⊢
  generalize hIncF : fw.find? (fun e => e.dst == .sock sid) = incF at hInc ⊢
  generalize hOutR : rw.find? (fun e => e.src == .sock sid) = outR at hOut ⊢
  generalize hOutF : fw.find? (fun e => e.src == .sock sid) = outF at hOut ⊢
  cases hInc with
  | none => exact hRest
  | @some e1r e1f h1 =>
    cases hOut with
    | none => exact hRest
    | @some e2r e2f h2 =>
      dsimp only
      rcases h1 with ⟨h1s, h1d, h1w⟩
      rcases h2 with ⟨h2s, h2d, h2w⟩
      rw [h1s, h2d]
      by_cases hloop : (e1f.src == PortEndpoint.sock sid || e2f.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop, if_pos hloop]; exact hRest
      · rw [if_neg hloop, if_neg hloop]
        exact ListRel.cons
          ⟨rfl, rfl, (evalStackOpHomeo_mkStackCat _ _).trans (h1w.comp h2w)⟩ hRest

theorem contractSockets4_bisim {rw : List RefStackWire} {fw : List OpWire}
    (h : ListRel WireCoupled rw fw) :
    ListRel WireCoupled (contractSockets4Ref rw) (contractSockets4Op fw) :=
  contractOneSocket_bisim 3
    (contractOneSocket_bisim 2
      (contractOneSocket_bisim 1
        (contractOneSocket_bisim 0 h)))

theorem stepStage1_bisim (mode : BridgeMode) {R : RefStackNet} {F : OpNet}
    (h : PureFPlusRefBisim R F) (uid vid : Nat) :
    PureFPlusRefBisim (stepRefStage1 mode R uid vid).1 (stepOpStage1 mode F uid vid).1 ∧
    (stepRefStage1 mode R uid vid).2 = (stepOpStage1 mode F uid vid).2 := by
  unfold stepRefStage1 stepOpStage1
  have hu : OptRel NodeCoupled (findRefNode R.nodes uid) (findOpNode F.nodes uid) :=
    listRel_find? h.nodes_rel (fun a b hab => by rw [hab.1])
  have hv : OptRel NodeCoupled (findRefNode R.nodes vid) (findOpNode F.nodes vid) :=
    listRel_find? h.nodes_rel (fun a b hab => by rw [hab.1])
  have hem : OptRel WireCoupled
      (R.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0))
      (F.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)) :=
    listRel_find? h.wires_rel (fun a b hab => by rw [hab.1, hab.2.1])
  generalize huR : findRefNode R.nodes uid = uR at hu ⊢
  generalize huF : findOpNode F.nodes uid = uF at hu ⊢
  generalize hvR : findRefNode R.nodes vid = vR at hv ⊢
  generalize hvF : findOpNode F.nodes vid = vF at hv ⊢
  generalize hemR : R.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = emR at hem ⊢
  generalize hemF : F.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = emF at hem ⊢
  cases hu with
  | none => exact ⟨h, rfl⟩
  | @some ur uf huc =>
    cases hv with
    | none => exact ⟨h, rfl⟩
    | @some vr vf hvc =>
      cases hem with
      | none => exact ⟨h, rfl⟩
      | @some emr emf hemc =>
        dsimp only
        rcases huc with ⟨huid, hutag, huorig, hustk⟩
        rcases hvc with ⟨hvid, hvtag, hvorig, hvstk⟩
        rcases hemc with ⟨_, _, hwire⟩
        have hBaseNodes : ListRel NodeCoupled
            (removeRefNodes uid vid R.nodes) (removeOpNodes uid vid F.nodes) :=
          listRel_filter h.nodes_rel (fun a b hab => by rw [hab.1])
        have hBaseWires : ListRel WireCoupled
            (remapRefWires (detachAux4 uid vid) (removeMainRefWire uid vid R.wires))
            (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid F.wires)) :=
          listRel_map
            (listRel_filter h.wires_rel (fun a b hab => by rw [hab.1, hab.2.1]))
            (fun a b hab => ⟨by rw [hab.1], by rw [hab.2.1], hab.2.2⟩)
        rw [hutag, hvtag]
        -- Case split across ALL 9 S8S10 active-pair rules (and all non-active tag pairs)
        cases hta : uf.tag with
        | negTag _ => exact ⟨h, rfl⟩
        | posTag pt =>
          cases htb : vf.tag with
          | posTag _ => cases pt <;> exact ⟨h, rfl⟩
          | negTag nt =>
            cases pt <;> cases nt
            -- 1. lam × app (`beta`) — BOTH BF and NB!
            · dsimp only
              have hBr : HomeoEq (evalStackOpHomeo (refBridge mode emr.op)) (opBridge mode emf.weight) :=
                (theorem_refBridge_eq_opBridge mode emr.op).trans (theorem_opBridge_congr mode hwire)
              have hBrInv : HomeoEq (evalStackOpHomeo (mkStackRev (refBridge mode emr.op))) (opBridge mode emf.weight).inv :=
                (evalStackOpHomeo_mkStackRev _).trans hBr.inv
              exact ⟨⟨hBaseNodes,
                ListRel.cons ⟨rfl, rfl, hBrInv⟩ (ListRel.cons ⟨rfl, rfl, hBr⟩ hBaseWires),
                h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- lam × frc (non-core)
            · exact ⟨h, rfl⟩
            -- lam × nfrcNeg (non-core)
            · exact ⟨h, rfl⟩
            -- 2. lam × eraNeg (`lam_era`)
            · dsimp only
              exact ⟨⟨
                ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩
                  (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBaseNodes),
                ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                  (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ hBaseWires),
                congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- 3. lam × dupNeg (`dup_lam`)
            · dsimp only
              have hPtLam : evalStack (FracStack.liftSlot1 (evalStackOp (.rev emr.op) vr.stack)) =
                            (dupLamFan vf.fanWire emf.weight).fwd PosRat.one := by
                rw [evalStack_liftSlot1, theorem_evalStack_evalStackOp_rev,
                    hwire.bwd_eq, hvstk, dupLamFan_at_one]; rfl
              exact ⟨⟨
                ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩
                  (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩
                    (ListRel.cons ⟨congrArg (· + 2) h.nextId_eq, rfl, hvorig, hPtLam⟩
                      (ListRel.cons ⟨congrArg (· + 3) h.nextId_eq, rfl, hvorig, hPtLam⟩ hBaseNodes))),
                ListRel.cons ⟨by rw [h.nextId_eq], rfl, hwire⟩
                  (ListRel.cons ⟨by rw [h.nextId_eq], rfl, hwire⟩
                    (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                      (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                        (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                          (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                            (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                              (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                                hBaseWires))))))),
                congrArg (· + 4) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- lapp × * (non-core)
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            -- nfrcPos × * (non-core)
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            · exact ⟨h, rfl⟩
            -- 4. eraPos × app (`era_app`)
            · dsimp only
              exact ⟨⟨
                ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩
                  (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBaseNodes),
                ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                  (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ hBaseWires),
                congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- eraPos × frc (non-core)
            · exact ⟨h, rfl⟩
            -- eraPos × nfrcNeg (non-core)
            · exact ⟨h, rfl⟩
            -- 5. eraPos × eraNeg (`era_era`)
            · dsimp only
              exact ⟨⟨hBaseNodes, hBaseWires, h.nextId_eq, h.nextOrig_eq,
                      congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- 6. eraPos × dupNeg (`era_dupNeg`)
            · dsimp only
              exact ⟨⟨
                ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩
                  (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBaseNodes),
                ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                  (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ hBaseWires),
                congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- 7. dupPos × app (`dup_app`)
            · dsimp only
              have hPtApp : evalStack (evalStackOp emr.op ur.stack) =
                            (PosHomeo.comp uf.fanWire emf.weight).fwd PosRat.one := by
                rw [theorem_evalStack_evalStackOp, hwire, hustk]; rfl
              exact ⟨⟨
                ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩
                  (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩
                    (ListRel.cons ⟨congrArg (· + 2) h.nextId_eq, rfl, huorig, hPtApp⟩
                      (ListRel.cons ⟨congrArg (· + 3) h.nextId_eq, rfl, huorig, hPtApp⟩ hBaseNodes))),
                ListRel.cons ⟨rfl, by rw [h.nextId_eq], hwire⟩
                  (ListRel.cons ⟨rfl, by rw [h.nextId_eq], hwire⟩
                    (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                      (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                        (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                          (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                            (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                              (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                                hBaseWires))))))),
                congrArg (· + 4) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- dupPos × frc (non-core)
            · exact ⟨h, rfl⟩
            -- dupPos × nfrcNeg (non-core)
            · exact ⟨h, rfl⟩
            -- 8. dupPos × eraNeg (`dupPos_era`)
            · dsimp only
              exact ⟨⟨
                ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩
                  (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBaseNodes),
                ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                  (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ hBaseWires),
                congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            -- 9. dupPos × dupNeg (`dup_ann` AND non-identity `dup_comm`!)
            · dsimp only
              have hOrac : pureFPlusOracle emf.weight uf.fanPt vf.fanPt =
                           refOracle emr.op ur.stack vr.stack :=
                theorem_pureFPlusOracle_eq_refOracle hwire hustk hvstk
              rw [hOrac]
              cases hDec : refOracle emr.op ur.stack vr.stack with
              | true =>
                rw [if_pos rfl, if_pos rfl]
                exact ⟨⟨hBaseNodes,
                  ListRel.cons ⟨rfl, rfl, hwire⟩ (ListRel.cons ⟨rfl, rfl, hwire⟩ hBaseWires),
                  h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
              | false =>
                rw [if_neg (fun hc => Bool.noConfusion hc), if_neg (fun hc => Bool.noConfusion hc)]
                have hPtN : evalStack (evalStackOp (.rev emr.op) vr.stack) =
                            (PosHomeo.comp vf.fanWire emf.weight.inv).fwd PosRat.one := by
                  rw [theorem_evalStack_evalStackOp_rev, hwire.bwd_eq, hvstk]; rfl
                have hPtP : evalStack (evalStackOp emr.op ur.stack) =
                            (PosHomeo.comp uf.fanWire emf.weight).fwd PosRat.one := by
                  rw [theorem_evalStack_evalStackOp, hwire, hustk]; rfl
                exact ⟨⟨
                  ListRel.cons ⟨h.nextId_eq, rfl, hvorig, hPtN⟩
                    (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, hvorig, hPtN⟩
                      (ListRel.cons ⟨congrArg (· + 2) h.nextId_eq, rfl, huorig, hPtP⟩
                        (ListRel.cons ⟨congrArg (· + 3) h.nextId_eq, rfl, huorig, hPtP⟩ hBaseNodes))),
                  ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                    (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                      (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                        (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                          (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hwire⟩
                            (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hwire⟩
                              (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hwire⟩
                                (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hwire⟩
                                  hBaseWires))))))),
                  congrArg (· + 4) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩

/-- **Headline Theorem 5.1 (`theorem_pureFPlus_refStack_all9_step_bisim`)**:
    ALL `9 / 9` S8S10 RULES SINGLE-STEP LOCKSTEP BISIMULATION (for BOTH `BF` and `NB` bridges!):
    Under `PureFPlusRefBisim R F`, firing ANY pair `(uid, vid)`:
    1. Preserves `PureFPlusRefBisim` across ALL 9 S8S10 rules (`era×5`, `beta`, `dup_app`,
       `dup_lam`, `dup_ann`, AND non-identity `dup_comm`),
    2. Yields the IDENTICAL `Option Rule9` rule label (and hence IDENTICAL `ANN` vs `COMM`
       decision `pureFPlusOracle = refOracle`!),
    3. Yields IDENTICAL post-step net topology! -/
theorem theorem_pureFPlus_refStack_all9_step_bisim (mode : BridgeMode)
    {R : RefStackNet} {F : OpNet} (h : PureFPlusRefBisim R F) (uid vid : Nat) :
    PureFPlusRefBisim (stepRefStack mode R uid vid).1 (stepOpNet mode F uid vid).1 ∧
    (stepRefStack mode R uid vid).2 = (stepOpNet mode F uid vid).2 ∧
    (stepRefStack mode R uid vid).1.topology = (stepOpNet mode F uid vid).1.topology := by
  have ⟨h1, hr⟩ := stepStage1_bisim mode h uid vid
  unfold stepRefStack stepOpNet
  dsimp only
  have hFinal : PureFPlusRefBisim
      { (stepRefStage1 mode R uid vid).1 with wires := contractSockets4Ref (stepRefStage1 mode R uid vid).1.wires }
      { (stepOpStage1 mode F uid vid).1 with wires := contractSockets4Op (stepOpStage1 mode F uid vid).1.wires } :=
    ⟨h1.nodes_rel, contractSockets4_bisim h1.wires_rel, h1.nextId_eq, h1.nextOrig_eq, h1.clock_eq⟩
  exact ⟨hFinal, hr, hFinal.topology_eq⟩

theorem runSched_bisim (mode : BridgeMode) (s : List (Nat × Nat)) :
    ∀ {R : RefStackNet} {F : OpNet}, PureFPlusRefBisim R F →
      PureFPlusRefBisim (runRefSched mode R s).1 (runOpSched mode F s).1 ∧
      (runRefSched mode R s).2 = (runOpSched mode F s).2 ∧
      (runRefSched mode R s).1.topology = (runOpSched mode F s).1.topology := by
  induction s with
  | nil =>
    intro R F h; exact ⟨h, rfl, h.topology_eq⟩
  | cons p rest ih =>
    intro R F h
    have ⟨h1, hr1, _⟩ := theorem_pureFPlus_refStack_all9_step_bisim mode h p.1 p.2
    have ⟨hF, hrF, hTopo⟩ := ih h1
    unfold runRefSched runOpSched
    dsimp only
    exact ⟨hF, by rw [hr1, hrF], hTopo⟩

/-- **FLAGSHIP UNIVERSAL THEOREM (`theorem_all_closed_utlc_all_schedules_pureFPlus_eq_refOracle`)**:
    For **EVERY bridge mode `mode ∈ {BF, NB}`**, **EVERY closed UTLC term `ct : ClosedTerm`**,
    and **EVERY finite schedule `s : List (Nat × Nat)`**:
    Let `(R_final, R_trace) := runRefSched mode (translateRefStack ct) s`
    and `(F_final, F_trace) := runOpSched mode (translateOpNet ct) s`.
    Then:
    1. `PureFPlusRefBisim R_final F_final`,
    2. `R_trace = F_trace` (`trace_labels_eq` across ALL 9 S8S10 rules!),
    3. `R_final.topology = F_final.topology` (`topology_eq`!),
    4. `R_trace.map (Option.bind · Rule9.toPNKind) = F_trace.map (Option.bind · Rule9.toPNKind)`
       (`pureFPlusOracle = refOracle` at EVERY `PN` step!),
    5. Prefix lockstep: for EVERY prefix length `k`, `(s.take k)` executes in 100% lockstep! -/
theorem theorem_all_closed_utlc_all_schedules_pureFPlus_eq_refOracle
    (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)) :
    let R_res := runRefSched mode (translateRefStack ct) s
    let F_res := runOpSched mode (translateOpNet ct) s
    PureFPlusRefBisim R_res.1 F_res.1 ∧
    R_res.2 = F_res.2 ∧
    R_res.1.topology = F_res.1.topology ∧
    R_res.2.map (fun o => o.bind Rule9.toPNKind) = F_res.2.map (fun o => o.bind Rule9.toPNKind) ∧
    (∀ k : Nat,
      let Rp := runRefSched mode (translateRefStack ct) (s.take k)
      let Fp := runOpSched mode (translateOpNet ct) (s.take k)
      PureFPlusRefBisim Rp.1 Fp.1 ∧ Rp.2 = Fp.2 ∧ Rp.1.topology = Fp.1.topology) := by
  have hBase := theorem_translate_pureFPlusRefBisim ct
  have ⟨hBis, hTr, hTop⟩ := runSched_bisim mode s hBase
  refine ⟨hBis, hTr, hTop, congrArg (List.map (fun o => o.bind Rule9.toPNKind)) hTr, ?_⟩
  intro k
  exact runSched_bisim mode (s.take k) hBase

/-! ### Exact Projection Commutation with Sprint 66A's `PtOpNet` (`fanPt : PosRat`) -/

private theorem find?_map_toPtNode (nodes : List OpNode) (nid : Nat) :
    findPtOpNode (nodes.map OpNode.toPtNode) nid = (findOpNode nodes nid).map OpNode.toPtNode := by
  induction nodes with
  | nil => rfl
  | cons nd tl ih =>
    unfold findPtOpNode findOpNode
    simp only [List.map_cons, List.find?]
    cases h : (nd.id == nid) with
    | true => simp [OpNode.toPtNode, h]
    | false =>
      simp only [OpNode.toPtNode, h]
      exact ih

private theorem removeNodes_map_toPtNode (uid vid : Nat) (nodes : List OpNode) :
    removePtOpNodes uid vid (nodes.map OpNode.toPtNode) =
    (removeOpNodes uid vid nodes).map OpNode.toPtNode := by
  induction nodes with
  | nil => rfl
  | cons nd tl ih =>
    unfold removePtOpNodes removeOpNodes
    simp only [List.map_cons, List.filter_cons, OpNode.toPtNode]
    cases h : (nd.id != uid && nd.id != vid) with
    | true => simp only [↓reduceIte, List.map_cons]; exact congrArg (List.cons _) ih
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih

theorem stepPtOpNet_eq_toPtOpNet (mode : BridgeMode) (F : OpNet) (uid vid : Nat) :
    (stepPtOpNet mode F.toPtOpNet uid vid).1 = (stepOpNet mode F uid vid).1.toPtOpNet ∧
    (stepPtOpNet mode F.toPtOpNet uid vid).2 = (stepOpNet mode F uid vid).2 := by
  have hStage1 :
      (stepPtOpStage1 mode F.toPtOpNet uid vid).1 = (stepOpStage1 mode F uid vid).1.toPtOpNet ∧
      (stepPtOpStage1 mode F.toPtOpNet uid vid).2 = (stepOpStage1 mode F uid vid).2 := by
    unfold stepPtOpStage1 stepOpStage1 OpNet.toPtOpNet
    dsimp only
    rw [find?_map_toPtNode, find?_map_toPtNode]
    cases hu : findOpNode F.nodes uid with
    | none => exact ⟨rfl, rfl⟩
    | some u =>
      cases hv : findOpNode F.nodes vid with
      | none => exact ⟨rfl, rfl⟩
      | some v =>
        cases hem : F.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
        | none => exact ⟨rfl, rfl⟩
        | some em =>
          dsimp only [Option.map, OpNode.toPtNode]
          rw [removeNodes_map_toPtNode]
          cases htu : u.tag with
          | negTag _ => exact ⟨rfl, rfl⟩
          | posTag pt =>
            cases htv : v.tag with
            | posTag _ => cases pt <;> exact ⟨rfl, rfl⟩
            | negTag nt =>
              cases pt <;> cases nt
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · refine ⟨?_, rfl⟩
                simp only [List.map_cons, OpNode.toPtNode, OpNode.fanPt, dupLamFan_at_one]; rfl
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · cases hOr : pureFPlusOracle em.weight u.fanPt v.fanPt with
                | true => exact ⟨rfl, rfl⟩
                | false => exact ⟨rfl, rfl⟩
  unfold stepPtOpNet stepOpNet
  dsimp only
  rw [hStage1.1, hStage1.2]
  exact ⟨rfl, rfl⟩

/-- **Headline Theorem 5.2 (`theorem_all_closed_utlc_all_schedules_ptOpNet_eq_refOracle`)**:
    Simultaneous universal lockstep equivalence for Sprint 66A's `fanPt`-only `PtOpNet`
    across EVERY `mode ∈ {BF, NB}`, EVERY `ct : ClosedTerm`, and EVERY finite schedule `s`! -/
theorem theorem_all_closed_utlc_all_schedules_ptOpNet_eq_refOracle
    (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)) :
    let R_res := runRefSched mode (translateRefStack ct) s
    let F_res := runOpSched mode (translateOpNet ct) s
    let P_res := runPtOpSched mode (translatePtOpNet ct) s
    P_res.1 = F_res.1.toPtOpNet ∧
    P_res.2 = R_res.2 ∧
    P_res.1.topology = R_res.1.topology := by
  have hPtRun : ∀ (sch : List (Nat × Nat)) (F : OpNet),
      (runPtOpSched mode F.toPtOpNet sch).1 = (runOpSched mode F sch).1.toPtOpNet ∧
      (runPtOpSched mode F.toPtOpNet sch).2 = (runOpSched mode F sch).2 := by
    intro sch
    induction sch with
    | nil => intro F; exact ⟨rfl, rfl⟩
    | cons p rest ih =>
      intro F
      unfold runPtOpSched runOpSched
      dsimp only
      have ⟨h1, h2⟩ := stepPtOpNet_eq_toPtOpNet mode F p.1 p.2
      rw [h1, h2]
      have ⟨h3, h4⟩ := ih (stepOpNet mode F p.1 p.2).1
      exact ⟨h3, congrArg (List.cons _) h4⟩
  have ⟨hP1, hP2⟩ := hPtRun s (translateOpNet ct)
  have ⟨hBis, hTr, hTop, _, _⟩ := theorem_all_closed_utlc_all_schedules_pureFPlus_eq_refOracle mode ct s
  have hTopPt : ∀ G : OpNet, G.toPtOpNet.topology = G.topology := by
    intro G
    unfold PtOpNet.topology OpNet.toPtOpNet OpNet.topology
    dsimp only
    rw [List.map_map]
    rfl
  dsimp only [translatePtOpNet]
  exact ⟨hP1, hP2.trans hTr.symm, by rw [hP1, hTopPt, hTop]⟩

/-! ============================================================================
    SECTION 6 — Global-Frame Lineage (`FrontCopyFanHistory`) Oracle Coupling
    ============================================================================ -/

inductive SourceStep where | body | fn | arg deriving Repr, DecidableEq
abbrev SourceAddr := List SourceStep

structure SourceForkReq where
  owner : SourceAddr
  cut   : SourceAddr
  left  : List SourceAddr
  right : List SourceAddr
  deriving Repr, DecidableEq

inductive CopyHistory where
  | source (owner : SourceAddr)
  | copy   (owner : CopyHistory) (sites : List SourceAddr) (object : CopyHistory)
  deriving Repr, DecidableEq

def intervalBase (outerOwner : CopyHistory) (seg : List SourceAddr) : CopyHistory → CopyHistory
  | .copy o s b => if o == outerOwner && s == seg then b else .copy o s b
  | h => h

structure RefDescriptor where
  base  : SourceForkReq
  owner : CopyHistory
  front : Bool
  deriving Repr, DecidableEq

abbrev LineageKey := CopyHistory × SourceAddr
def RefDescriptor.key (d : RefDescriptor) : LineageKey := (d.owner, d.base.cut)
def RefDescriptor.asFront (d : RefDescriptor) : RefDescriptor := { d with front := true }

def descCopied (outer inner : RefDescriptor) (side : Bool) : RefDescriptor :=
  let grp := if side then outer.base.right else outer.base.left
  let seg := outer.base.left ++ outer.base.right
  let obj := intervalBase outer.owner seg inner.owner
  { inner with owner := .copy outer.owner grp obj }

/-- Exact upstream `FrontCopyFanHistory.compareRequests` lineage reference oracle. -/
def lineageRefOracle (dP dN : RefDescriptor) : Bool :=
  decide (dP.key = dN.key)

/-- Global coordinate frame bijection on `PosRat` (zero-holonomy gauge frame). -/
structure GlobalFrame where
  bij : PosHomeo

def WireGaugeInv (phi1 phi2 : GlobalFrame) (w : PosHomeo) : Prop :=
  ∀ x : PosRat, phi2.bij.fwd (w.fwd x) = phi1.bij.fwd x

structure CoupledLineageFan where
  nid   : Nat
  isPos : Bool
  stack : FracStack
  pt    : PosRat
  hCoup : evalStack stack = pt
  desc  : RefDescriptor

def globalPosCoord (Φ : Nat → GlobalFrame) (f : CoupledLineageFan) : PosRat :=
  (Φ f.nid).bij.fwd f.pt

structure PureFPlusLineageSim (fans : List CoupledLineageFan) (Φ : Nat → GlobalFrame) : Prop where
  keyFaithful : ∀ f1 ∈ fans, ∀ f2 ∈ fans,
    globalPosCoord Φ f1 = globalPosCoord Φ f2 ↔ f1.desc.key = f2.desc.key

/-- **Headline Theorem 6.1 (`theorem_three_way_oracle_agreement_pureFPlus_refStack_lineage`)**:
    Under exact stack-to-dyadic coupling (`HomeoEq (evalStackOpHomeo op) w`), zero-holonomy
    `WireGaugeInv`, and `PureFPlusLineageSim`, ALL THREE pairing oracles agree identically:
      `pureFPlusOracle w fP.pt fN.pt = refOracle op fP.stack fN.stack = lineageRefOracle fP.desc fN.desc`! -/
theorem theorem_three_way_oracle_agreement_pureFPlus_refStack_lineage
    {fans : List CoupledLineageFan} {Φ : Nat → GlobalFrame}
    (hSim : PureFPlusLineageSim fans Φ)
    {fP fN : CoupledLineageFan} (hP : fP ∈ fans) (hN : fN ∈ fans)
    {op : StackOp} {w : PosHomeo}
    (hw : HomeoEq (evalStackOpHomeo op) w)
    (hWire : WireGaugeInv (Φ fP.nid) (Φ fN.nid) w) :
    pureFPlusOracle w fP.pt fN.pt = refOracle op fP.stack fN.stack ∧
    pureFPlusOracle w fP.pt fN.pt = lineageRefOracle fP.desc fN.desc := by
  have h1 := theorem_pureFPlusOracle_eq_refOracle hw fP.hCoup fN.hCoup
  refine ⟨h1, ?_⟩
  unfold pureFPlusOracle lineageRefOracle
  have hiff : w.fwd fP.pt = fN.pt ↔ fP.desc.key = fN.desc.key := by
    constructor
    · intro heq
      have hG : globalPosCoord Φ fP = globalPosCoord Φ fN := by
        unfold globalPosCoord
        rw [← hWire fP.pt, heq]
      exact (hSim.keyFaithful fP hP fN hN).mp hG
    · intro hkey
      have hG : globalPosCoord Φ fP = globalPosCoord Φ fN :=
        (hSim.keyFaithful fP hP fN hN).mpr hkey
      unfold globalPosCoord at hG
      rw [← hWire fP.pt] at hG
      exact (Φ fN.nid).bij.fwd_inj hG
  by_cases h : fP.desc.key = fN.desc.key
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun hc => h (hiff.mp hc)), decide_eq_false h]

/-! ============================================================================
    SECTION 7 — Zero-Postulate (`{}`) Pure-Kernel Executable Engine
                (`Dyad` / `PAHomeo` vs `RefStackNet`), 5 Multi-`COMM` &
                All-9-Rule Kernel Witnesses, & Master Capstone
    ============================================================================ -/

/-- Computable dyadic rational `num / 2^exp` (zero quotient, pure kernel!). -/
structure Dyad where
  num : Nat
  exp : Nat
  deriving DecidableEq, Repr

def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp

def Dyad.norm : Nat → Nat → Dyad
  | 0, _ => ⟨0, 0⟩
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (Nat.mod n 2) 0 then Dyad.norm (Nat.div n 2) e else ⟨n, Nat.add e 1⟩

def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0

def Dyad.le (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.ble a.num b.num
  else if Nat.ble a.exp b.exp then Nat.ble (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else Nat.ble a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))

def Dyad.lt (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.blt a.num b.num
  else if Nat.ble a.exp b.exp then Nat.blt (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else Nat.blt a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))

def Dyad.add (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (Nat.add a.num b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (Nat.add (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp
  else Dyad.norm (Nat.add a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp

def Dyad.sub (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (Nat.sub a.num b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (Nat.sub (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp
  else Dyad.norm (Nat.sub a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp

def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if Nat.beq d.num 0 then Dyad.zero
  else match s with
    | Int.ofNat 0 => d
    | Int.ofNat k =>
      if Nat.ble k d.exp then Dyad.norm d.num (Nat.sub d.exp k)
      else ⟨Nat.mul d.num (Nat.pow 2 (Nat.sub k d.exp)), 0⟩
    | Int.negSucc k =>
      Dyad.norm d.num (Nat.add (Nat.add d.exp k) 1)

def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

def intNeg : Int → Int
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (k + 1) => Int.negSucc k
  | Int.negSucc k => Int.ofNat (Nat.add k 1)

def intAdd : Int → Int → Int
  | Int.ofNat 0, y => y
  | x, Int.ofNat 0 => x
  | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.add a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.add (Nat.add a b) 1)
  | Int.ofNat a, Int.negSucc b =>
    if Nat.ble (Nat.add b 1) a then Int.ofNat (Nat.sub a (Nat.add b 1))
    else Int.negSucc (Nat.sub b a)
  | Int.negSucc a, Int.ofNat b =>
    if Nat.ble (Nat.add a 1) b then Int.ofNat (Nat.sub b (Nat.add a 1))
    else Int.negSucc (Nat.sub a b)

/-- Piecewise-affine dyadic Thompson-`F+` homeomorphism (zero quotient, pure kernel!). -/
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

def paId : PAHomeo := [(none, 0)]
def paGenx : PAHomeo := [(some Dyad.one, 1), (none, 0)]
def paGenX : PAHomeo := [(some Dyad.two, -1), (none, 0)]

def paInvGo : PAHomeo → PAHomeo → PAHomeo
  | [], acc => acc.reverse
  | (none, s) :: rest, acc => paInvGo rest (paPush (none, intNeg s) acc)
  | (some dx, s) :: rest, acc => paInvGo rest (paPush (some (dx.scalePow2 s), intNeg s) acc)

def paInv : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)]
  | pa => paInvGo pa []

def paLift : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)]
  | (some dx, Int.ofNat 0) :: rest => (some (Dyad.add Dyad.one dx), 0) :: rest
  | pa => (some Dyad.one, 0) :: pa

def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse
  | _ + 1, [], _, _, _, acc => acc.reverse
  | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := intAdd su sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (intNeg su)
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
        let dx := vr.scalePow2 (intNeg su)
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
  | [(none, 0)], _ => v
  | _, [(none, 0)] => u
  | (ur, _) :: _, (vr, _) :: _ => paCompGo (Nat.add (Nat.add u.length v.length) 2) u ur v vr []
  | _, _ => paId

def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0
  | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
    else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest

def paEval (pa : PAHomeo) (pt : Dyad) : Dyad := paEvalGo Dyad.zero Dyad.zero pt pa

def paIterGenx : Nat → PAHomeo
  | 0 => paId
  | k + 1 => paComp (paIterGenx k) paGenx

def paBridge (mode : BridgeMode) (w : PAHomeo) : PAHomeo :=
  match mode with
  | .bf => paComp (paLift w) paGenX
  | .nb => if Dyad.le (paEval w Dyad.one) Dyad.one then paComp paGenX w else paComp (paLift w) paGenX

def paDupLamFan (wb w : PAHomeo) : PAHomeo :=
  paComp paGenx (paLift (paComp wb (paInv w)))

/-- Direct zero-typeclass equality helpers for sub-second pure-kernel `{}` reduction. -/
def slotBeq : PortSlot → PortSlot → Bool
  | .p0, .p0 | .p1, .p1 | .p2, .p2 => true
  | _, _ => false

def epBeq : PortEndpoint → PortEndpoint → Bool
  | .root, .root => true
  | .node a sa, .node b sb => Nat.beq a b && slotBeq sa sb
  | .sock a, .sock b => Nat.beq a b
  | _, _ => false

def posTagBeq : PosTag → PosTag → Bool
  | .lam, .lam | .lapp, .lapp | .nfrcPos, .nfrcPos | .eraPos, .eraPos | .dupPos, .dupPos => true
  | _, _ => false

def negTagBeq : NegTag → NegTag → Bool
  | .app, .app | .frc, .frc | .nfrcNeg, .nfrcNeg | .eraNeg, .eraNeg | .dupNeg, .dupNeg => true
  | _, _ => false

def tagBeq : NodeTag → NodeTag → Bool
  | .posTag a, .posTag b => posTagBeq a b
  | .negTag a, .negTag b => negTagBeq a b
  | _, _ => false

def ruleBeq : Rule9 → Rule9 → Bool
  | .eraEra, .eraEra | .eraApp, .eraApp | .eraDupNeg, .eraDupNeg
  | .lamEra, .lamEra | .dupPosEra, .dupPosEra | .beta, .beta
  | .dupApp, .dupApp | .dupLam, .dupLam | .dupAnn, .dupAnn | .dupComm, .dupComm => true
  | _, _ => false

def optRuleBeq : Option Rule9 → Option Rule9 → Bool
  | none, none => true
  | some a, some b => ruleBeq a b
  | _, _ => false

def boolListBeq : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && boolListBeq as bs
  | _, _ => false

/-- Proof-erased canonical fraction stack `(slot, stk)` for sub-second kernel evaluation. -/
abbrev RawStack := Nat × List Bool

def rawOrigin : RawStack := (0, [])

def rawStackBeq (a b : RawStack) : Bool :=
  Nat.beq a.1 b.1 && boolListBeq a.2 b.2

def rawEvalStepFwd (m : Nat) (x : RawStack) : RawStack :=
  let (s, stk) := x
  if Nat.blt s m then (s, stk)
  else if Nat.beq s m then
    match stk with
    | [] => (Nat.add m 1, [])
    | false :: rest => (m, rest)
    | true :: rest => (Nat.add m 1, rest)
  else (Nat.add s 1, stk)

def rawEvalStepBwd (m : Nat) (x : RawStack) : RawStack :=
  let (s, stk) := x
  if Nat.blt s m then (s, stk)
  else if Nat.beq s m then (m, false :: stk)
  else if Nat.beq s (Nat.add m 1) then
    match stk with
    | [] => (m, [])
    | b :: rest => (m, true :: b :: rest)
  else (Nat.sub s 1, stk)

def rawIterFwd (m : Nat) : Nat → RawStack → RawStack
  | 0, x => x
  | k + 1, x => rawIterFwd m k (rawEvalStepFwd m x)

def rawIterBwd (m : Nat) : Nat → RawStack → RawStack
  | 0, x => x
  | k + 1, x => rawIterBwd m k (rawEvalStepBwd m x)

def rawEvalBShift (m : Nat) (k : Int) (x : RawStack) : RawStack :=
  match k with
  | Int.ofNat n => rawIterFwd m n x
  | Int.negSucc n => rawIterBwd m (Nat.add n 1) x

def rawEvalStackOp : StackOp → RawStack → RawStack
  | .id, x => x
  | .bshift m k, x => rawEvalBShift m k x
  | .cat a b, x => rawEvalStackOp b (rawEvalStackOp a x)
  | .rev a, x => rawEvalStackOpRev a x
  | .lift a d, x =>
    if Nat.blt x.1 d then x
    else
      let y := rawEvalStackOp a (Nat.sub x.1 d, x.2)
      (Nat.add y.1 d, y.2)
where
  rawEvalStackOpRev : StackOp → RawStack → RawStack
    | .id, x => x
    | .bshift m k, x => rawEvalBShift m (intNeg k) x
    | .cat a b, x => rawEvalStackOpRev a (rawEvalStackOpRev b x)
    | .rev a, x => rawEvalStackOp a x
    | .lift a d, x =>
      if Nat.blt x.1 d then x
      else
        let y := rawEvalStackOpRev a (Nat.sub x.1 d, x.2)
        (Nat.add y.1 d, y.2)

def rawRefBridge (mode : BridgeMode) (op : StackOp) : StackOp :=
  let del0Bwd : StackOp := .bshift 0 (Int.negSucc 0)
  match mode with
  | .bf => mkStackCat (mkStackLift op 1) del0Bwd
  | .nb =>
    if Nat.beq (rawEvalStackOp op rawOrigin).1 0 then mkStackCat del0Bwd op
    else mkStackCat (mkStackLift op 1) del0Bwd

def evalRawStackDyad (st : RawStack) : Dyad :=
  Dyad.norm (Nat.add (Nat.mul st.1 (Nat.pow 2 st.2.length)) (fracDyadNum st.2)) st.2.length

def ofDyadRaw (d : Dyad) : RawStack :=
  let den := Nat.pow 2 d.exp
  let slot := Nat.div (Nat.sub d.num 1) den
  let rem := Nat.sub d.num (Nat.mul slot den)
  (slot, stripOnes (bitsOfRem d.exp rem))

def detachAux4Fast (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  match ep with
  | .node nid sl =>
    if Nat.beq nid uid then
      match sl with | .p1 => .sock 0 | .p2 => .sock 1 | .p0 => ep
    else if Nat.beq nid vid then
      match sl with | .p1 => .sock 2 | .p2 => .sock 3 | .p0 => ep
    else ep
  | _ => ep

structure RawRefNode where
  id     : Nat
  tag    : NodeTag
  origin : Nat
  stack  : RawStack

structure RawRefNet where
  nodes      : List RawRefNode
  wires      : List RefStackWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

def translateRawRefNet (t : UTLC) : RawRefNet :=
  let r := translateRefStackUTLC t
  ⟨r.nodes.map (fun nd => ⟨nd.id, nd.tag, nd.origin, (nd.stack.slot, nd.stack.stk)⟩),
   r.wires, r.nextId, r.nextOrigin, r.eventClock⟩

def findRawRefNode : List RawRefNode → Nat → Option RawRefNode
  | [], _ => none
  | nd :: rest, i => if Nat.beq nd.id i then some nd else findRawRefNode rest i

def isSockEp : PortEndpoint → Bool
  | .sock _ => true
  | _ => false

def splitNodes2RefGo (uid vid : Nat) :
    List RawRefNode → Option RawRefNode → Option RawRefNode → List RawRefNode →
    Option RawRefNode × Option RawRefNode × List RawRefNode
  | [], uo, vo, acc => (uo, vo, acc)
  | nd :: rest, uo, vo, acc =>
    if Nat.beq nd.id uid then splitNodes2RefGo uid vid rest (some nd) vo acc
    else if Nat.beq nd.id vid then splitNodes2RefGo uid vid rest uo (some nd) acc
    else splitNodes2RefGo uid vid rest uo vo (nd :: acc)

def splitMainWireRefGo (uid vid : Nat) (pu pv : PortEndpoint) :
    List RefStackWire → Option RefStackWire → List RefStackWire → List RefStackWire →
    Option RefStackWire × List RefStackWire × List RefStackWire
  | [], emo, sockAcc, freeAcc => (emo, sockAcc.reverse, freeAcc.reverse)
  | e :: rest, emo, sockAcc, freeAcc =>
    if epBeq e.src pu && epBeq e.dst pv then
      splitMainWireRefGo uid vid pu pv rest (match emo with | some _ => emo | none => some e) sockAcc freeAcc
    else
      let s' := detachAux4Fast uid vid e.src
      let d' := detachAux4Fast uid vid e.dst
      let e' : RefStackWire := ⟨s', d', e.op⟩
      if isSockEp s' || isSockEp d' then
        splitMainWireRefGo uid vid pu pv rest emo (e' :: sockAcc) freeAcc
      else
        splitMainWireRefGo uid vid pu pv rest emo sockAcc (e' :: freeAcc)

def splitSocketRefGo (s : PortEndpoint) :
    List RefStackWire → Option RefStackWire → Option RefStackWire → List RefStackWire →
    Option RefStackWire × Option RefStackWire × List RefStackWire
  | [], inc, out, acc => (inc, out, acc.reverse)
  | e :: rest, inc, out, acc =>
    let isSrc := epBeq e.src s
    let isDst := epBeq e.dst s
    if isSrc || isDst then
      let inc' := match inc with | some _ => inc | none => if isDst then some e else none
      let out' := match out with | some _ => out | none => if isSrc then some e else none
      splitSocketRefGo s rest inc' out' acc
    else
      splitSocketRefGo s rest inc out (e :: acc)

def contractOneSocketRefFast (sid : Nat) (ws : List RefStackWire) : List RefStackWire :=
  let s := PortEndpoint.sock sid
  match splitSocketRefGo s ws none none [] with
  | (some e1, some e2, rest) =>
    if epBeq e1.src s || epBeq e2.dst s then rest
    else ⟨e1.src, e2.dst, mkStackCat e1.op e2.op⟩ :: rest
  | (_, _, rest) => rest

def contractSockets4RefFast (ws : List RefStackWire) : List RefStackWire :=
  contractOneSocketRefFast 3 (contractOneSocketRefFast 2 (contractOneSocketRefFast 1 (contractOneSocketRefFast 0 ws)))

def stepRawRefNet (mode : BridgeMode) (net : RawRefNet) (uid vid : Nat) :
    RawRefNet × Option Rule9 :=
  let pu := PortEndpoint.node uid .p0
  let pv := PortEndpoint.node vid .p0
  match splitNodes2RefGo uid vid net.nodes none none [],
        splitMainWireRefGo uid vid pu pv net.wires none [] [] with
  | (some u, some v, baseNodes), (some em, sockWires, freeWires) =>
    let op := em.op
    let finish (ns : List RawRefNode) (newWires : List RefStackWire) (nextId' : Nat) (rl : Rule9) :
        RawRefNet × Option Rule9 :=
      (⟨ns, contractSockets4RefFast (newWires ++ sockWires) ++ freeWires,
        nextId', net.nextOrigin, Nat.add net.eventClock 1⟩, some rl)
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      finish baseNodes [] net.nextId .eraEra
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List RawRefNode := ⟨e1, .negTag .eraNeg, 0, rawOrigin⟩ :: ⟨e2, .posTag .eraPos, 0, rawOrigin⟩ :: baseNodes
      let nw : List RefStackWire := [⟨.sock 2, .node e1 .p0, .id⟩, ⟨.node e2 .p0, .sock 3, .id⟩]
      finish ns nw (Nat.add net.nextId 2) .eraApp
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List RawRefNode := ⟨e1, .posTag .eraPos, 0, rawOrigin⟩ :: ⟨e2, .posTag .eraPos, 0, rawOrigin⟩ :: baseNodes
      let nw : List RefStackWire := [⟨.node e1 .p0, .sock 2, .id⟩, ⟨.node e2 .p0, .sock 3, .id⟩]
      finish ns nw (Nat.add net.nextId 2) .eraDupNeg
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List RawRefNode := ⟨e1, .posTag .eraPos, 0, rawOrigin⟩ :: ⟨e2, .negTag .eraNeg, 0, rawOrigin⟩ :: baseNodes
      let nw : List RefStackWire := [⟨.node e1 .p0, .sock 0, .id⟩, ⟨.sock 1, .node e2 .p0, .id⟩]
      finish ns nw (Nat.add net.nextId 2) .lamEra
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List RawRefNode := ⟨e1, .negTag .eraNeg, 0, rawOrigin⟩ :: ⟨e2, .negTag .eraNeg, 0, rawOrigin⟩ :: baseNodes
      let nw : List RefStackWire := [⟨.sock 0, .node e1 .p0, .id⟩, ⟨.sock 1, .node e2 .p0, .id⟩]
      finish ns nw (Nat.add net.nextId 2) .dupPosEra
    | .posTag .lam, .negTag .app =>
      let B := rawRefBridge mode op
      let nw : List RefStackWire := [⟨.sock 2, .sock 0, mkStackRev B⟩, ⟨.sock 1, .sock 3, B⟩]
      finish baseNodes nw net.nextId .beta
    | .posTag .dupPos, .negTag .dupNeg =>
      let stP := rawEvalStackOp op u.stack
      if rawStackBeq stP v.stack then
        let nw : List RefStackWire := [⟨.sock 0, .sock 2, op⟩, ⟨.sock 1, .sock 3, op⟩]
        finish baseNodes nw net.nextId .dupAnn
      else
        let stN := rawEvalStackOp (.rev op) v.stack
        let cn0 := net.nextId; let cn1 := Nat.add net.nextId 1
        let cp0 := Nat.add net.nextId 2; let cp1 := Nat.add net.nextId 3
        let ns : List RawRefNode :=
          ⟨cn0, .negTag .dupNeg, v.origin, stN⟩ :: ⟨cn1, .negTag .dupNeg, v.origin, stN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, stP⟩ :: ⟨cp1, .posTag .dupPos, u.origin, stP⟩ :: baseNodes
        let nw : List RefStackWire :=
          [⟨.sock 0, .node cn0 .p0, .id⟩, ⟨.sock 1, .node cn1 .p0, .id⟩,
           ⟨.node cp0 .p0, .sock 2, .id⟩, ⟨.node cp1 .p0, .sock 3, .id⟩,
           ⟨.node cn0 .p1, .node cp0 .p1, op⟩, ⟨.node cn0 .p2, .node cp1 .p1, op⟩,
           ⟨.node cn1 .p1, .node cp0 .p2, op⟩, ⟨.node cn1 .p2, .node cp1 .p2, op⟩]
        finish ns nw (Nat.add net.nextId 4) .dupComm
    | .posTag .dupPos, .negTag .app =>
      let stNew := rawEvalStackOp op u.stack
      let a0 := net.nextId; let a1 := Nat.add net.nextId 1
      let fN := Nat.add net.nextId 2; let fP := Nat.add net.nextId 3
      let ns : List RawRefNode :=
        ⟨a0, .negTag .app, 0, rawOrigin⟩ :: ⟨a1, .negTag .app, 0, rawOrigin⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, stNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, stNew⟩ :: baseNodes
      let nw : List RefStackWire :=
        [⟨.sock 0, .node a0 .p0, op⟩, ⟨.sock 1, .node a1 .p0, op⟩,
         ⟨.sock 2, .node fN .p0, .id⟩, ⟨.node fP .p0, .sock 3, .id⟩,
         ⟨.node fN .p1, .node a0 .p1, .id⟩, ⟨.node fN .p2, .node a1 .p1, .id⟩,
         ⟨.node a0 .p2, .node fP .p1, .id⟩, ⟨.node a1 .p2, .node fP .p2, .id⟩]
      finish ns nw (Nat.add net.nextId 4) .dupApp
    | .posTag .lam, .negTag .dupNeg =>
      let jb := rawEvalStackOp (.rev op) v.stack
      let stNew : RawStack := (Nat.add jb.1 1, jb.2)
      let l0 := net.nextId; let l1 := Nat.add net.nextId 1
      let fP := Nat.add net.nextId 2; let fN := Nat.add net.nextId 3
      let ns : List RawRefNode :=
        ⟨l0, .posTag .lam, 0, rawOrigin⟩ :: ⟨l1, .posTag .lam, 0, rawOrigin⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, stNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, stNew⟩ :: baseNodes
      let nw : List RefStackWire :=
        [⟨.node l0 .p0, .sock 2, op⟩, ⟨.node l1 .p0, .sock 3, op⟩,
         ⟨.node fP .p0, .sock 0, .id⟩, ⟨.sock 1, .node fN .p0, .id⟩,
         ⟨.node l0 .p1, .node fP .p1, .id⟩, ⟨.node l1 .p1, .node fP .p2, .id⟩,
         ⟨.node fN .p1, .node l0 .p2, .id⟩, ⟨.node fN .p2, .node l1 .p2, .id⟩]
      finish ns nw (Nat.add net.nextId 4) .dupLam
    | _, _ => (net, none)
  | _, _ => (net, none)

/-- Pure-kernel computable `ExecOpNet` using `PAHomeo` (zero quotient, zero postulates!). -/
structure ExecOpNode where
  id      : Nat
  tag     : NodeTag
  origin  : Nat
  fanWire : PAHomeo

structure ExecOpWire where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : PAHomeo

structure ExecOpNet where
  nodes      : List ExecOpNode
  wires      : List ExecOpWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

structure ExecCompileState where
  nodes      : List ExecOpNode
  wires      : List ExecOpWire
  nextId     : Nat
  nextOrigin : Nat

def ExecCompileState.addNode (st : ExecCompileState) (tag : NodeTag) (orig : Nat) :
    ExecCompileState × Nat :=
  let nid := st.nextId
  let nd : ExecOpNode := ⟨nid, tag, orig, paId⟩
  (⟨nd :: st.nodes, st.wires, Nat.add nid 1,
    if Nat.beq orig 0 then st.nextOrigin else max st.nextOrigin (Nat.add orig 1)⟩, nid)

def ExecCompileState.addWire (st : ExecCompileState) (src dst : PortEndpoint) (w : PAHomeo) :
    ExecCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesExec (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : ExecCompileState) : ExecCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) paId
  | [(ep, k)] =>
    st.addWire srcEp ep (paIterGenx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    let st2 := st1.addWire srcEp (.node dupId .p0) paId
    let st3 := st2.addWire (.node dupId .p1) ep1 (paIterGenx k1)
    wireVarUsesExec (.node dupId .p2) rest st3

def compileExecRec (t : UTLC) (st : ExecCompileState) :
    CompilePlug × List (Nat × PortEndpoint × Nat) × ExecCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileExecRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) paId)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if Nat.beq e.1 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if Nat.beq e.1 0 then none else some (Nat.sub e.1 1, e.2.1, Nat.add e.2.2 1))
    let st4 := wireVarUsesExec (.node lid .p1) boundUses st3
    (.port (.node lid .p0), freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileExecRec fn st1
    let (argPlug, argEnv, st3) := compileExecRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) paId)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep => (argEnv, st4.addWire ep (.node aid .p1) paId)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateExecOpNet (t : UTLC) : ExecOpNet :=
  let st0 : ExecCompileState := ⟨[], [], 0, 1⟩
  let res := compileExecRec t st0
  let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root paId
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩

def splitNodes2ExecGo (uid vid : Nat) :
    List ExecOpNode → Option ExecOpNode → Option ExecOpNode → List ExecOpNode →
    Option ExecOpNode × Option ExecOpNode × List ExecOpNode
  | [], uo, vo, acc => (uo, vo, acc)
  | nd :: rest, uo, vo, acc =>
    if Nat.beq nd.id uid then splitNodes2ExecGo uid vid rest (some nd) vo acc
    else if Nat.beq nd.id vid then splitNodes2ExecGo uid vid rest uo (some nd) acc
    else splitNodes2ExecGo uid vid rest uo vo (nd :: acc)

def splitMainWireExecGo (uid vid : Nat) (pu pv : PortEndpoint) :
    List ExecOpWire → Option ExecOpWire → List ExecOpWire → List ExecOpWire →
    Option ExecOpWire × List ExecOpWire × List ExecOpWire
  | [], emo, sockAcc, freeAcc => (emo, sockAcc.reverse, freeAcc.reverse)
  | e :: rest, emo, sockAcc, freeAcc =>
    if epBeq e.src pu && epBeq e.dst pv then
      splitMainWireExecGo uid vid pu pv rest (match emo with | some _ => emo | none => some e) sockAcc freeAcc
    else
      let s' := detachAux4Fast uid vid e.src
      let d' := detachAux4Fast uid vid e.dst
      let e' : ExecOpWire := ⟨s', d', e.weight⟩
      if isSockEp s' || isSockEp d' then
        splitMainWireExecGo uid vid pu pv rest emo (e' :: sockAcc) freeAcc
      else
        splitMainWireExecGo uid vid pu pv rest emo sockAcc (e' :: freeAcc)

def splitSocketExecGo (s : PortEndpoint) :
    List ExecOpWire → Option ExecOpWire → Option ExecOpWire → List ExecOpWire →
    Option ExecOpWire × Option ExecOpWire × List ExecOpWire
  | [], inc, out, acc => (inc, out, acc.reverse)
  | e :: rest, inc, out, acc =>
    let isSrc := epBeq e.src s
    let isDst := epBeq e.dst s
    if isSrc || isDst then
      let inc' := match inc with | some _ => inc | none => if isDst then some e else none
      let out' := match out with | some _ => out | none => if isSrc then some e else none
      splitSocketExecGo s rest inc' out' acc
    else
      splitSocketExecGo s rest inc out (e :: acc)

def contractOneSocketExec (sid : Nat) (ws : List ExecOpWire) : List ExecOpWire :=
  let s := PortEndpoint.sock sid
  match splitSocketExecGo s ws none none [] with
  | (some e1, some e2, rest) =>
    if epBeq e1.src s || epBeq e2.dst s then rest
    else ⟨e1.src, e2.dst, paComp e1.weight e2.weight⟩ :: rest
  | (_, _, rest) => rest

def contractSockets4Exec (ws : List ExecOpWire) : List ExecOpWire :=
  contractOneSocketExec 3 (contractOneSocketExec 2 (contractOneSocketExec 1 (contractOneSocketExec 0 ws)))

def stepExecOpNet (mode : BridgeMode) (net : ExecOpNet) (uid vid : Nat) :
    ExecOpNet × Option Rule9 :=
  let pu := PortEndpoint.node uid .p0
  let pv := PortEndpoint.node vid .p0
  match splitNodes2ExecGo uid vid net.nodes none none [],
        splitMainWireExecGo uid vid pu pv net.wires none [] [] with
  | (some u, some v, baseNodes), (some em, sockWires, freeWires) =>
    let w := em.weight
    let finish (ns : List ExecOpNode) (newWires : List ExecOpWire) (nextId' : Nat) (rl : Rule9) :
        ExecOpNet × Option Rule9 :=
      (⟨ns, contractSockets4Exec (newWires ++ sockWires) ++ freeWires,
        nextId', net.nextOrigin, Nat.add net.eventClock 1⟩, some rl)
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      finish baseNodes [] net.nextId .eraEra
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List ExecOpNode := ⟨e1, .negTag .eraNeg, 0, paId⟩ :: ⟨e2, .posTag .eraPos, 0, paId⟩ :: baseNodes
      let nw : List ExecOpWire := [⟨.sock 2, .node e1 .p0, paId⟩, ⟨.node e2 .p0, .sock 3, paId⟩]
      finish ns nw (Nat.add net.nextId 2) .eraApp
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List ExecOpNode := ⟨e1, .posTag .eraPos, 0, paId⟩ :: ⟨e2, .posTag .eraPos, 0, paId⟩ :: baseNodes
      let nw : List ExecOpWire := [⟨.node e1 .p0, .sock 2, paId⟩, ⟨.node e2 .p0, .sock 3, paId⟩]
      finish ns nw (Nat.add net.nextId 2) .eraDupNeg
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List ExecOpNode := ⟨e1, .posTag .eraPos, 0, paId⟩ :: ⟨e2, .negTag .eraNeg, 0, paId⟩ :: baseNodes
      let nw : List ExecOpWire := [⟨.node e1 .p0, .sock 0, paId⟩, ⟨.sock 1, .node e2 .p0, paId⟩]
      finish ns nw (Nat.add net.nextId 2) .lamEra
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := Nat.add net.nextId 1
      let ns : List ExecOpNode := ⟨e1, .negTag .eraNeg, 0, paId⟩ :: ⟨e2, .negTag .eraNeg, 0, paId⟩ :: baseNodes
      let nw : List ExecOpWire := [⟨.sock 0, .node e1 .p0, paId⟩, ⟨.sock 1, .node e2 .p0, paId⟩]
      finish ns nw (Nat.add net.nextId 2) .dupPosEra
    | .posTag .lam, .negTag .app =>
      let B := paBridge mode w
      let nw : List ExecOpWire := [⟨.sock 2, .sock 0, paInv B⟩, ⟨.sock 1, .sock 3, B⟩]
      finish baseNodes nw net.nextId .beta
    | .posTag .dupPos, .negTag .dupNeg =>
      let uPt := paEval u.fanWire Dyad.one
      let vPt := paEval v.fanWire Dyad.one
      if Dyad.beq (paEval w uPt) vPt then
        let nw : List ExecOpWire := [⟨.sock 0, .sock 2, w⟩, ⟨.sock 1, .sock 3, w⟩]
        finish baseNodes nw net.nextId .dupAnn
      else
        let wN := paComp v.fanWire (paInv w)
        let wP := paComp u.fanWire w
        let cn0 := net.nextId; let cn1 := Nat.add net.nextId 1
        let cp0 := Nat.add net.nextId 2; let cp1 := Nat.add net.nextId 3
        let ns : List ExecOpNode :=
          ⟨cn0, .negTag .dupNeg, v.origin, wN⟩ :: ⟨cn1, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, wP⟩ :: ⟨cp1, .posTag .dupPos, u.origin, wP⟩ :: baseNodes
        let nw : List ExecOpWire :=
          [⟨.sock 0, .node cn0 .p0, paId⟩, ⟨.sock 1, .node cn1 .p0, paId⟩,
           ⟨.node cp0 .p0, .sock 2, paId⟩, ⟨.node cp1 .p0, .sock 3, paId⟩,
           ⟨.node cn0 .p1, .node cp0 .p1, w⟩, ⟨.node cn0 .p2, .node cp1 .p1, w⟩,
           ⟨.node cn1 .p1, .node cp0 .p2, w⟩, ⟨.node cn1 .p2, .node cp1 .p2, w⟩]
        finish ns nw (Nat.add net.nextId 4) .dupComm
    | .posTag .dupPos, .negTag .app =>
      let wNew := paComp u.fanWire w
      let a0 := net.nextId; let a1 := Nat.add net.nextId 1
      let fN := Nat.add net.nextId 2; let fP := Nat.add net.nextId 3
      let ns : List ExecOpNode :=
        ⟨a0, .negTag .app, 0, paId⟩ :: ⟨a1, .negTag .app, 0, paId⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew⟩ :: baseNodes
      let nw : List ExecOpWire :=
        [⟨.sock 0, .node a0 .p0, w⟩, ⟨.sock 1, .node a1 .p0, w⟩,
         ⟨.sock 2, .node fN .p0, paId⟩, ⟨.node fP .p0, .sock 3, paId⟩,
         ⟨.node fN .p1, .node a0 .p1, paId⟩, ⟨.node fN .p2, .node a1 .p1, paId⟩,
         ⟨.node a0 .p2, .node fP .p1, paId⟩, ⟨.node a1 .p2, .node fP .p2, paId⟩]
      finish ns nw (Nat.add net.nextId 4) .dupApp
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := paDupLamFan v.fanWire w
      let l0 := net.nextId; let l1 := Nat.add net.nextId 1
      let fP := Nat.add net.nextId 2; let fN := Nat.add net.nextId 3
      let ns : List ExecOpNode :=
        ⟨l0, .posTag .lam, 0, paId⟩ :: ⟨l1, .posTag .lam, 0, paId⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew⟩ :: baseNodes
      let nw : List ExecOpWire :=
        [⟨.node l0 .p0, .sock 2, w⟩, ⟨.node l1 .p0, .sock 3, w⟩,
         ⟨.node fP .p0, .sock 0, paId⟩, ⟨.sock 1, .node fN .p0, paId⟩,
         ⟨.node l0 .p1, .node fP .p1, paId⟩, ⟨.node l1 .p1, .node fP .p2, paId⟩,
         ⟨.node fN .p1, .node l0 .p2, paId⟩, ⟨.node fN .p2, .node l1 .p2, paId⟩]
      finish ns nw (Nat.add net.nextId 4) .dupLam
    | _, _ => (net, none)
  | _, _ => (net, none)

def isActivePairTags : NodeTag → NodeTag → Bool
  | .posTag .eraPos, .negTag .eraNeg => true
  | .posTag .eraPos, .negTag .app    => true
  | .posTag .eraPos, .negTag .dupNeg => true
  | .posTag .lam,    .negTag .eraNeg => true
  | .posTag .dupPos, .negTag .eraNeg => true
  | .posTag .lam,    .negTag .app    => true
  | .posTag .dupPos, .negTag .dupNeg => true
  | .posTag .dupPos, .negTag .app    => true
  | .posTag .lam,    .negTag .dupNeg => true
  | _, _ => false

def firstActivePairIn (nodes : List RawRefNode) : List RefStackWire → Option (Nat × Nat)
  | [] => none
  | e :: rest =>
    match e.src, e.dst with
    | .node u .p0, .node v .p0 =>
      match findRawRefNode nodes u, findRawRefNode nodes v with
      | some nu, some nv => if isActivePairTags nu.tag nv.tag then some (u, v) else firstActivePairIn nodes rest
      | _, _ => firstActivePairIn nodes rest
    | _, _ => firstActivePairIn nodes rest

def pickActivePairRaw (lifo : Bool) (net : RawRefNet) : Option (Nat × Nat) :=
  firstActivePairIn net.nodes (if lifo then net.wires.reverse else net.wires)

def paIsId : PAHomeo → Bool
  | [(none, Int.ofNat 0)] => true
  | _ => false

def checkNodeCouplingPure : List RawRefNode → List ExecOpNode → Bool
  | [], [] => true
  | rn :: rs, en :: es =>
    Nat.beq rn.id en.id && tagBeq rn.tag en.tag && Nat.beq rn.origin en.origin &&
    (if rawStackBeq rn.stack rawOrigin && paIsId en.fanWire then true
     else Dyad.beq (evalRawStackDyad rn.stack) (paEval en.fanWire Dyad.one)) &&
    checkNodeCouplingPure rs es
  | _, _ => false

def checkWireTopoPure : List RefStackWire → List ExecOpWire → Bool
  | [], [] => true
  | re :: rs, ee :: es =>
    epBeq re.src ee.src && epBeq re.dst ee.dst && checkWireTopoPure rs es
  | _, _ => false

def checkLockstepStatePure (R : RawRefNet) (E : ExecOpNet) : Bool :=
  Nat.beq R.nextId E.nextId && Nat.beq R.nextOrigin E.nextOrigin &&
  Nat.beq R.eventClock E.eventClock &&
  checkNodeCouplingPure R.nodes E.nodes &&
  checkWireTopoPure R.wires E.wires

def anyStackDiff : List RawRefNode → List RawRefNode → Bool
  | [], [] => false
  | a :: as, b :: bs => !rawStackBeq a.stack b.stack || anyStackDiff as bs
  | _, _ => true

/-- Summary record for simultaneous 4-engine lockstep execution. -/
structure QuadRes where
  steps      : Nat
  halted     : Bool
  annCnt     : Nat
  commCnt    : Nat
  diffs      : Nat
  bfNbPnDiff : Nat
  bfNbDiv    : Nat
  ruleLog    : List Rule9

def quadStats6 : QuadRes → Nat × Bool × Nat × Nat × Nat × Nat
  | ⟨s, h, a, c, d, p, _, _⟩ => (s, h, a, c, d, p)

def quadStats7 : QuadRes → Nat × Bool × Nat × Nat × Nat × Nat × Nat
  | ⟨s, h, a, c, d, p, dv, _⟩ => (s, h, a, c, d, p, dv)

def stepCounters (bOk bPn bDiv : Bool) (diffs pnDiffs divSteps : Nat)
    (k : Nat → Nat → Nat → QuadRes) : QuadRes :=
  match bOk, bPn, bDiv with
  | true,  true,  false => k diffs pnDiffs divSteps
  | true,  true,  true  => k diffs pnDiffs (Nat.add divSteps 1)
  | true,  false, false => k diffs (Nat.add pnDiffs 1) divSteps
  | true,  false, true  => k diffs (Nat.add pnDiffs 1) (Nat.add divSteps 1)
  | false, true,  false => k (Nat.add diffs 1) pnDiffs divSteps
  | false, true,  true  => k (Nat.add diffs 1) pnDiffs (Nat.add divSteps 1)
  | false, false, false => k (Nat.add diffs 1) (Nat.add pnDiffs 1) divSteps
  | false, false, true  => k (Nat.add diffs 1) (Nat.add pnDiffs 1) (Nat.add divSteps 1)

/-- Pure-kernel lockstep runner comparing `RawRefNet(NB)`, `ExecOpNet(NB)`,
    `RawRefNet(BF)`, and `ExecOpNet(BF)` simultaneously (`lifo = false` for FIFO, `true` for LIFO)! -/
def runQuadLockstepGo (lifo : Bool) :
    Nat → RawRefNet → ExecOpNet → RawRefNet → ExecOpNet →
    Nat → Nat → Nat → Nat → Nat → Nat → List Rule9 → QuadRes
  | 0, rNB, eNB, rBF, eBF, steps, ann, comm, diffs, pnDiffs, divSteps, log =>
    let halted := (pickActivePairRaw false rNB).isNone
    match checkLockstepStatePure rNB eNB && checkLockstepStatePure rBF eBF with
    | true  => ⟨steps, halted, ann, comm, diffs, pnDiffs, divSteps, log.reverse⟩
    | false => ⟨steps, halted, ann, comm, Nat.add diffs 1, pnDiffs, divSteps, log.reverse⟩
  | fuel + 1, rNB, eNB, rBF, eBF, steps, ann, comm, diffs, pnDiffs, divSteps, log =>
    match pickActivePairRaw lifo rNB with
    | none =>
      match checkLockstepStatePure rNB eNB && checkLockstepStatePure rBF eBF with
      | true  => ⟨steps, true, ann, comm, diffs, pnDiffs, divSteps, log.reverse⟩
      | false => ⟨steps, true, ann, comm, Nat.add diffs 1, pnDiffs, divSteps, log.reverse⟩
    | some (uid, vid) =>
      match stepRawRefNet .nb rNB uid vid, stepExecOpNet .nb eNB uid vid,
            stepRawRefNet .bf rBF uid vid, stepExecOpNet .bf eBF uid vid with
      | (rNB1, rlNB), (eNB1, elNB), (rBF1, rlBF), (eBF1, elBF) =>
        let deepCheck := match rlNB with | some .dupAnn | some .dupComm => true | _ => false
        let okNB := optRuleBeq rlNB elNB &&
          (if deepCheck then checkLockstepStatePure rNB1 eNB1 else checkWireTopoPure rNB1.wires eNB1.wires)
        let okBF := optRuleBeq rlBF elBF &&
          (if deepCheck then checkLockstepStatePure rBF1 eBF1 else checkWireTopoPure rBF1.wires eBF1.wires)
        stepCounters (okNB && okBF) (optRuleBeq rlNB rlBF) (anyStackDiff rNB1.nodes rBF1.nodes)
          diffs pnDiffs divSteps fun diffs' pnDiffs' divSteps' =>
          match rlNB with
          | some .dupAnn =>
            runQuadLockstepGo lifo fuel rNB1 eNB1 rBF1 eBF1
              (Nat.add steps 1) (Nat.add ann 1) comm diffs' pnDiffs' divSteps' (.dupAnn :: log)
          | some .dupComm =>
            runQuadLockstepGo lifo fuel rNB1 eNB1 rBF1 eBF1
              (Nat.add steps 1) ann (Nat.add comm 1) diffs' pnDiffs' divSteps' (.dupComm :: log)
          | some r =>
            runQuadLockstepGo lifo fuel rNB1 eNB1 rBF1 eBF1
              (Nat.add steps 1) ann comm diffs' pnDiffs' divSteps' (r :: log)
          | none =>
            runQuadLockstepGo lifo fuel rNB1 eNB1 rBF1 eBF1
              (Nat.add steps 1) ann comm diffs' pnDiffs' divSteps' log

def runQuadLockstep (t : UTLC) (lifo : Bool) (fuel : Nat) : QuadRes :=
  let r0 := translateRawRefNet t
  let e0 := translateExecOpNet t
  match checkLockstepStatePure r0 e0 with
  | true  => runQuadLockstepGo lifo fuel r0 e0 r0 e0 0 0 0 0 0 0 []
  | false => runQuadLockstepGo lifo fuel r0 e0 r0 e0 0 0 0 1 0 0 []

/-- Concrete closed UTLC benchmark suite for pure-kernel `{}` certification. -/
def utI : UTLC := .lam (.var 0)
def utK : UTLC := .lam (.lam (.var 1))
def utKI : UTLC := .lam (.lam (.var 0))
def utD : UTLC := .lam (.app (.var 0) (.var 0))
def utC2 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utC3 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0)))))
def utKII : UTLC := .app (.app utK utI) utI
def utDeltaK : UTLC := .app utD utK
def utC2C2 : UTLC := .app utC2 utC2
def utC2C2I : UTLC := .app (.app utC2 utC2) utI
def utC2C3 : UTLC := .app utC2 utC3
def utC2C2K : UTLC := .app (.app utC2 utC2) utK
def utC2C2D : UTLC := .app (.app utC2 utC2) utD
def utEraMix : UTLC := .app (.lam (.app utKI (.var 0))) (.lam (.app (.var 0) (.var 0)))
def utEraApp : UTLC := .app (.app utK utI) (.app utI utI)

/-- Exhaustive pure-kernel check of `ofDyadRaw (evalRawStackDyad st) == st` on 42 canonical stacks. -/
def checkBijectionBatch : Bool :=
  let slots := [0, 1, 2]
  let rawStks : List (List Bool) :=
    [[], [false], [true], [false, false], [false, true], [true, false], [true, true],
     [false, false, false], [false, true, false], [true, false, false], [true, true, false],
     [false, false, true, false], [true, false, true, false], [false, true, false, false]]
  slots.all fun s => rawStks.all fun bs =>
    let st : RawStack := (s, stripOnes bs)
    rawStackBeq (ofDyadRaw (evalRawStackDyad st)) st

/-- **Pure-Kernel Witness 1 (`witness_fracStack_dyad_bijection_kernel` — ZERO postulates `{}`!)** -/
theorem witness_fracStack_dyad_bijection_kernel : checkBijectionBatch = true := by
  decide +kernel

theorem witness_C2C2_fifo_zero_diff :
    quadStats6 (runQuadLockstep utC2C2 false 20) = (14, true, 3, 1, 0, 0) := by
  decide +kernel

theorem witness_C2C2_lifo_zero_diff :
    quadStats6 (runQuadLockstep utC2C2 true 20) = (14, true, 3, 1, 0, 0) := by
  decide +kernel

theorem witness_C2C3_fifo_zero_diff :
    quadStats6 (runQuadLockstep utC2C3 false 25) = (19, true, 4, 2, 0, 0) := by
  decide +kernel

/-- **Pure-Kernel Witness 2 (`witness_C2C2_and_C2C3_multiComm_BF_NB_zero_diff` — ZERO postulates `{}`!)**:
    `C2 C2` (`14` steps, `3 ANN, 1 COMM`, FIFO + LIFO) and `C2 C3` (`19` steps, `4 ANN, 2 COMM`, FIFO)
    across BOTH `BF` & `NB` bridges: `0` diffs across all 4 engines! -/
theorem witness_C2C2_and_C2C3_multiComm_BF_NB_zero_diff :
    quadStats6 (runQuadLockstep utC2C2 false 20) = (14, true, 3, 1, 0, 0) ∧
    quadStats6 (runQuadLockstep utC2C2 true 20)  = (14, true, 3, 1, 0, 0) ∧
    quadStats6 (runQuadLockstep utC2C3 false 25) = (19, true, 4, 2, 0, 0) :=
  ⟨witness_C2C2_fifo_zero_diff, witness_C2C2_lifo_zero_diff, witness_C2C3_fifo_zero_diff⟩

theorem witness_C2C2I_fifo_BF_NB_div :
    quadStats7 (runQuadLockstep utC2C2I false 25) = (20, true, 5, 1, 0, 0, 3) := by
  decide +kernel

theorem witness_C2C2I_lifo_BF_NB_div :
    quadStats7 (runQuadLockstep utC2C2I true 25) = (20, true, 5, 1, 0, 0, 5) := by
  decide +kernel

theorem witness_C2C2K_fifo_BF_NB_div :
    quadStats7 (runQuadLockstep utC2C2K false 30) = (26, true, 5, 1, 0, 0, 9) := by
  decide +kernel

/-- **Pure-Kernel Witness 3 (`witness_C2C2I_and_C2C2K_BF_NB_coord_divergence_same_oracle` — `{}`!)**:
    `C2 C2 I` (`20` steps, `5 ANN, 1 COMM`, `3`/`5` steps of genuine `BF ≠ NB` sub-1 coord divergence,
    FIFO + LIFO) and `C2 C2 K` (`26` steps, `5 ANN, 1 COMM, 3 dupPos_era`, `9` steps of genuine
    `BF ≠ NB` sub-1 coord divergence): `0` RefStack↔ExecOp diffs AND `0` `BF`↔`NB` oracle diffs! -/
theorem witness_C2C2I_and_C2C2K_BF_NB_coord_divergence_same_oracle :
    quadStats7 (runQuadLockstep utC2C2I false 25) = (20, true, 5, 1, 0, 0, 3) ∧
    quadStats7 (runQuadLockstep utC2C2I true 25)  = (20, true, 5, 1, 0, 0, 5) ∧
    quadStats7 (runQuadLockstep utC2C2K false 30) = (26, true, 5, 1, 0, 0, 9) :=
  ⟨witness_C2C2I_fifo_BF_NB_div, witness_C2C2I_lifo_BF_NB_div, witness_C2C2K_fifo_BF_NB_div⟩

def collectZeroDiffLog (acc : Bool × List Rule9) (r : QuadRes) : Bool × List Rule9 :=
  (acc.1 && Nat.beq r.diffs 0 && Nat.beq r.bfNbPnDiff 0, r.ruleLog ++ acc.2)

def checkEra5RulesZeroDiff : Bool :=
  let (ok, combined) :=
    collectZeroDiffLog
      (collectZeroDiffLog
        (collectZeroDiffLog
          (collectZeroDiffLog (true, []) (runQuadLockstep utKII false 10))
          (runQuadLockstep utDeltaK false 10))
        (runQuadLockstep utEraMix false 12))
      (runQuadLockstep utEraApp false 12)
  let era5 : List Rule9 := [.eraEra, .eraApp, .eraDupNeg, .lamEra, .dupPosEra, .beta, .dupAnn]
  ok && era5.all (fun rl => combined.any (fun x => ruleBeq x rl))

def checkCore5RulesZeroDiff : Bool :=
  let (ok, combined) := collectZeroDiffLog (true, []) (runQuadLockstep utC2C2 false 20)
  let core5 : List Rule9 := [.beta, .dupApp, .dupLam, .dupAnn, .dupComm]
  ok && core5.all (fun rl => combined.any (fun x => ruleBeq x rl))

theorem witness_era5_rules_zero_diff : checkEra5RulesZeroDiff = true := by
  decide +kernel

theorem witness_core5_rules_zero_diff : checkCore5RulesZeroDiff = true := by
  decide +kernel

/-- **Pure-Kernel Witness 4 (`witness_all_9_S8S10_rules_zero_diff_coverage` — ZERO postulates `{}`!)**:
    Verifies inside the pure kernel that ALL `10 / 10` S8S10 rule outcomes (`era×5`, `beta`,
    `dup_app`, `dup_lam`, `dup_ann`, and non-identity `dup_comm`) are exercised with `0` diffs! -/
theorem witness_all_9_S8S10_rules_zero_diff_coverage :
    checkEra5RulesZeroDiff = true ∧ checkCore5RulesZeroDiff = true :=
  ⟨witness_era5_rules_zero_diff, witness_core5_rules_zero_diff⟩

def checkThompsonFKernel : Bool :=
  let pts : List RawStack :=
    [rawOrigin, (0, [false]), (0, [true, false]),
     (1, []), (1, [false]), (2, [false, true, false])]
  let pairs : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]
  pairs.all fun (m1, m2) => pts.all fun x =>
    rawStackBeq (rawEvalStepFwd m1 (rawEvalStepFwd m2 x)) (rawEvalStepFwd (Nat.add m2 1) (rawEvalStepFwd m1 x)) &&
    rawStackBeq (rawEvalStepFwd m1 (rawEvalStepBwd m1 x)) x &&
    rawStackBeq (rawEvalStepBwd m1 (rawEvalStepFwd m1 x)) x

/-- **Pure-Kernel Witness 5 (`witness_thompson_F_dyadic_stack_relations_kernel` — ZERO postulates `{}`!)** -/
theorem witness_thompson_F_dyadic_stack_relations_kernel : checkThompsonFKernel = true := by
  decide +kernel

/-- **TRACK 67G1 GRAND MASTER CAPSTONE (`track67g1_universal_pureFPlus_refStack_bisim_master`)**:
    Unifies ALL pillars of Gap Group 4 closure in a single zero-choice Lean `4.24.0` theorem:
    1. Exact constructive bijection `FracStack <-> DyadicPos` & strict order-isomorphism into `PosRat`;
    2. Exact `StackOp <-> PosHomeo` equivariance & Thompson-`F` presentation;
    3. Exact `BF`/`NB` bridge commutation (`theorem_refBridge_eq_opBridge`) & `BF`/`NB` High-Ray
       exact shift + sub-1 gauge factorization;
    4. Exact oracle equality `pureFPlusOracle = refOracle` & 3-way lineage agreement;
    5. Universal base case (`∀ ct : ClosedTerm`), ALL-`9 / 9`-rule single-step lockstep
       bisimulation (`era×5`, `beta`, `dup_app`, `dup_lam`, `dup_ann`, non-identity `dup_comm`),
       and universal arbitrary-schedule multi-step lockstep theorem (`∀ mode ∀ ct ∀ s`) for BOTH
       `OpNet` (`fanWire`) AND `PtOpNet` (`fanPt`);
    6. All 5 pure-kernel `{}`-postulate witnesses covering `C2 C2`, `C2 C3`, `C2 C2 I`, `C2 C2 K`,
       `BF ≠ NB` sub-1 coordinate divergence with identical oracle traces, and all 9 S8S10 rules! -/
theorem track67g1_universal_pureFPlus_refStack_bisim_master :
    -- 1. Constructive bijection FracStack <-> DyadicPos & order-isomorphism into PosRat
    ((∀ d : DyadicPos, evalStackDyad (ofDyadic d) = d) ∧
     (∀ st : FracStack, ofDyadic (evalStackDyad st) = st) ∧
     (∀ a b : FracStack, FracStack.lt a b ↔ evalStack a < evalStack b) ∧
     (∀ a b : FracStack, evalStack a = evalStack b ↔ a = b)) ∧
    -- 2. Exact StackOp <-> PosHomeo equivariance & Thompson-F presentation
    ((∀ op st, evalStack (evalStackOp op st) = (evalStackOpHomeo op).fwd (evalStack st)) ∧
     (∀ op st, evalStack (evalStackOp (.rev op) st) = (evalStackOpHomeo op).bwd (evalStack st)) ∧
     (∀ m1 m2, m1 < m2 → ∀ x, evalStepFwd m1 (evalStepFwd m2 x) = evalStepFwd (m2 + 1) (evalStepFwd m1 x))) ∧
    -- 3. Exact BF & NB bridge commutation + High-Ray shift law
    ((∀ mode op, HomeoEq (evalStackOpHomeo (refBridge mode op)) (opBridge mode (evalStackOpHomeo op))) ∧
     (∀ mode w t, PosRat.one ≤ t → (opBridge mode w).bwd t = PosRat.addNat 1 (w.bwd t))) ∧
    -- 4. Universal base case + ALL-9-rule single-step bisimulation
    ((∀ ct : ClosedTerm, PureFPlusRefBisim (translateRefStack ct) (translateOpNet ct)) ∧
     (∀ mode R F, PureFPlusRefBisim R F → ∀ uid vid,
       PureFPlusRefBisim (stepRefStack mode R uid vid).1 (stepOpNet mode F uid vid).1 ∧
       (stepRefStack mode R uid vid).2 = (stepOpNet mode F uid vid).2 ∧
       (stepRefStack mode R uid vid).1.topology = (stepOpNet mode F uid vid).1.topology)) ∧
    -- 5. Universal ∀ mode ∀ ct : ClosedTerm ∀ s : List (Nat × Nat) lockstep bisimulation (OpNet + PtOpNet)
    ((∀ mode ct s,
       let R_res := runRefSched mode (translateRefStack ct) s
       let F_res := runOpSched mode (translateOpNet ct) s
       PureFPlusRefBisim R_res.1 F_res.1 ∧
       R_res.2 = F_res.2 ∧
       R_res.1.topology = F_res.1.topology ∧
       R_res.2.map (fun o => o.bind Rule9.toPNKind) = F_res.2.map (fun o => o.bind Rule9.toPNKind)) ∧
     (∀ mode ct s,
       let R_res := runRefSched mode (translateRefStack ct) s
       let P_res := runPtOpSched mode (translatePtOpNet ct) s
       P_res.2 = R_res.2 ∧ P_res.1.topology = R_res.1.topology)) ∧
    -- 6. All 5 pure-kernel `{}`-postulate witnesses
    (checkBijectionBatch = true ∧
     (quadStats6 (runQuadLockstep utC2C2 false 20) = (14, true, 3, 1, 0, 0) ∧
      quadStats6 (runQuadLockstep utC2C2 true 20)  = (14, true, 3, 1, 0, 0) ∧
      quadStats6 (runQuadLockstep utC2C3 false 25) = (19, true, 4, 2, 0, 0)) ∧
     (quadStats7 (runQuadLockstep utC2C2I false 25) = (20, true, 5, 1, 0, 0, 3) ∧
      quadStats7 (runQuadLockstep utC2C2I true 25)  = (20, true, 5, 1, 0, 0, 5) ∧
      quadStats7 (runQuadLockstep utC2C2K false 30) = (26, true, 5, 1, 0, 0, 9)) ∧
     (checkEra5RulesZeroDiff = true ∧ checkCore5RulesZeroDiff = true) ∧
     checkThompsonFKernel = true) := by
  refine ⟨theorem_fracStack_dyadicPos_bijection,
          ⟨theorem_evalStack_evalStackOp, theorem_evalStack_evalStackOp_rev,
           fun _ _ hlt x => thompson_F_relation_stack hlt x⟩,
          ⟨theorem_refBridge_eq_opBridge, fun mode w t ht => opBridge_highRay_bwd mode w ht⟩,
          ⟨theorem_translate_pureFPlusRefBisim,
           fun mode _ _ h uid vid => theorem_pureFPlus_refStack_all9_step_bisim mode h uid vid⟩,
          ⟨fun mode ct s =>
             let h := theorem_all_closed_utlc_all_schedules_pureFPlus_eq_refOracle mode ct s
             ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
           fun mode ct s =>
             let h := theorem_all_closed_utlc_all_schedules_ptOpNet_eq_refOracle mode ct s
             ⟨h.2.1, h.2.2⟩⟩,
          ⟨witness_fracStack_dyad_bijection_kernel,
           witness_C2C2_and_C2C3_multiComm_BF_NB_zero_diff,
           witness_C2C2I_and_C2C2K_BF_NB_coord_divergence_same_oracle,
           witness_all_9_S8S10_rules_zero_diff_coverage,
           witness_thompson_F_dyadic_stack_relations_kernel⟩⟩

end S8S10.UniversalPureFPlusRefBisim
