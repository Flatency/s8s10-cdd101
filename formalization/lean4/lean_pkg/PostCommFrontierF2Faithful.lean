/-
  Sprint 67 — Track 67A4:
  Post-COMM Frontier Projection, Fan 3-Port Coordinate Change Invariance,
  Self-Contained Free-Group & Reflection Conjugation Independence,
  Full Post-COMM Separation (`ANN ↔ k_P = k_N`), and
  Discharge of `66C`'s `OnlineTraceFaithful` Obligation.

  Standalone `Init`-only Lean 4.24.0 formalization (`0` non-`Init` imports,
  zero non-constructive choice, `EXIT=0 | outLen=0`).
-/

namespace S8S10.PostCommFrontierF2Faithful

/-! ============================================================================
    SECTION 1: Constructive `PosRat` & Exact `PosHomeo` Group Algebra
    ============================================================================ -/

structure QPos where
  num  : Nat
  den  : Nat
  hnum : 0 < num
  hden : 0 < den

def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) : QPos.equiv a c := by
  unfold QPos.equiv at h1 h2 ⊢
  exact Nat.eq_of_mul_eq_mul_right b.hden <| by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
instance QPos.setoid : Setoid QPos := ⟨QPos.equiv, fun _ => rfl, fun h => h.symm, QPos.equiv_trans⟩
/-- Constructive positive rationals `ℚ_{>0}`. -/
def PosRat : Type := Quotient QPos.setoid
def PosRat.mk (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat := Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩
def PosRat.one : PosRat := PosRat.mk 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mk 2 1 (by decide) (by decide)

def QPos.addNat (k : Nat) (a : QPos) : QPos := ⟨k * a.den + a.num, a.den, by have := a.hnum; omega, a.hden⟩
def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩ else ⟨1, 1, by decide, by decide⟩
def QPos.double (a : QPos) : QPos := ⟨2 * a.num, a.den, by have := a.hnum; omega, a.hden⟩
def QPos.half (a : QPos) : QPos := ⟨a.num, 2 * a.den, a.hnum, by have := a.hden; omega⟩

def PosRat.addNat (k : Nat) : PosRat → PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.addNat k a)) fun a b hab => by
    apply Quotient.sound
    change (k * a.den + a.num) * b.den = (k * b.den + b.num) * a.den
    change a.num * b.den = b.num * a.den at hab
    rw [Nat.add_mul, Nat.add_mul, hab, Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge; · exact hlt
  · exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)
def PosRat.subOne : PosRat → PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.subOne a)) fun a b hab => by
    change a.num * b.den = b.num * a.den at hab
    apply Quotient.sound; unfold QPos.subOne
    by_cases ha : a.den < a.num
    · have hb : b.den < b.num := by
        have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right ha b.hden
        rw [hab, Nat.mul_comm a.den b.den] at h1; exact nat_lt_of_mul_lt_mul_right h1
      simp only [ha, hb, ↓reduceDIte]
      change (a.num - a.den) * b.den = (b.num - b.den) * a.den
      rw [Nat.sub_mul, Nat.sub_mul, hab, Nat.mul_comm a.den b.den]
    · have hb : ¬ (b.den < b.num) := fun hbt => by
        have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hbt a.hden
        rw [← hab, Nat.mul_comm b.den a.den] at h1; exact ha (nat_lt_of_mul_lt_mul_right h1)
      simp only [ha, hb, ↓reduceDIte]; rfl

def PosRat.double : PosRat → PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.double a)) fun a b hab => by
    apply Quotient.sound; change (2 * a.num) * b.den = (2 * b.num) * a.den
    change a.num * b.den = b.num * a.den at hab; rw [Nat.mul_assoc, Nat.mul_assoc, hab]
def PosRat.half : PosRat → PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.half a)) fun a b hab => by
    apply Quotient.sound; change a.num * (2 * b.den) = b.num * (2 * a.den)
    change a.num * b.den = b.num * a.den at hab; rw [Nat.mul_left_comm, Nat.mul_left_comm b.num, hab]

def PosRat.leBool : PosRat → PosRat → Bool :=
  Quotient.lift₂ (fun a b => decide (a.num * b.den ≤ b.num * a.den)) fun a1 b1 a2 b2 ha hb => by
    change a1.num * a2.den = a2.num * a1.den at ha
    change b1.num * b2.den = b2.num * b1.den at hb
    have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den := by
      constructor <;> intro h
      · have hl : (a2.num * b2.den) * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
          calc (a2.num * b2.den) * (a1.den * b1.den) = (a2.num * a1.den) * (b2.den * b1.den) := by ac_rfl
            _ = (a1.num * a2.den) * (b2.den * b1.den) := by rw [← ha]
            _ = (a1.num * b1.den) * (a2.den * b2.den) := by ac_rfl
        have hr : (b2.num * a2.den) * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
          calc (b2.num * a2.den) * (a1.den * b1.den) = (b2.num * b1.den) * (a2.den * a1.den) := by ac_rfl
            _ = (b1.num * b2.den) * (a2.den * a1.den) := by rw [← hb]
            _ = (b1.num * a1.den) * (a2.den * b2.den) := by ac_rfl
        exact Nat.le_of_mul_le_mul_right (by rw [hl, hr]; exact Nat.mul_le_mul_right _ h) (Nat.mul_pos a1.hden b1.hden)
      · have hl : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
          calc (a1.num * b1.den) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
            _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
            _ = (a2.num * b2.den) * (a1.den * b1.den) := by ac_rfl
        have hr : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
          calc (b1.num * a1.den) * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
            _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
            _ = (b2.num * a2.den) * (a1.den * b1.den) := by ac_rfl
        exact Nat.le_of_mul_le_mul_right (by rw [hl, hr]; exact Nat.mul_le_mul_right _ h) (Nat.mul_pos a2.hden b2.hden)
    dsimp only
    cases hd1 : decide (a1.num * b1.den ≤ b1.num * a1.den) with
    | true => exact (decide_eq_true (hiff.mp (of_decide_eq_true hd1))).symm
    | false => exact (decide_eq_false (fun h2 => of_decide_eq_false hd1 (hiff.mpr h2))).symm

instance : LE PosRat := ⟨fun x y => PosRat.leBool x y = true⟩
instance : LT PosRat := ⟨fun x y => PosRat.leBool y x = false⟩
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))

theorem PosRat.le_refl (x : PosRat) : x ≤ x := Quotient.inductionOn x fun _ => decide_eq_true (Nat.le_refl _)
theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound (Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))) h1 h2
theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    have ha := of_decide_eq_true h1; have hb := of_decide_eq_true h2
    have hm1 : (a.num * c.den) * b.den ≤ (b.num * c.den) * a.den := by
      calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
        _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den ha
        _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
    have hm2 : (b.num * c.den) * a.den ≤ (c.num * a.den) * b.den := by
      calc (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hb
        _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
    exact decide_eq_true (Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden)) h1 h2
theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x :=
  Quotient.inductionOn₂ x y fun a b => by
    by_cases h : a.num * b.den ≤ b.num * a.den
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true (by omega))
instance PosRat.decEq : DecidableEq PosRat := fun x y =>
  match h1 : PosRat.leBool x y, h2 : PosRat.leBool y x with
  | true, true => isTrue (PosRat.le_antisymm h1 h2)
  | false, _ => isFalse fun h => by subst h; have hr := PosRat.le_refl x; change PosRat.leBool x x = true at hr; rw [h1] at hr; exact Bool.false_ne_true hr
  | _, false => isFalse fun h => by subst h; have hr := PosRat.le_refl x; change PosRat.leBool x x = true at hr; rw [h2] at hr; exact Bool.false_ne_true hr
theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true); cases PosRat.leBool y x <;> simp
theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge; · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)
theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := fun h => (PosRat.lt_iff_not_le.mp h) (PosRat.le_refl x)
theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z :=
  PosRat.lt_iff_not_le.mpr fun hzx => (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)
theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))
theorem PosRat.ne_of_lt {x y : PosRat} (h : x < y) : x ≠ y := fun heq => PosRat.lt_irrefl x (heq ▸ h)

theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r :=
  Quotient.inductionOn r fun a => by
    apply Quotient.sound
    have hlt : a.den < 1 * a.den + a.num := by have := a.hnum; omega
    change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a
    unfold QPos.equiv QPos.subOne QPos.addNat; simp only [hlt, ↓reduceDIte]
    rw [show 1 * a.den + a.num - a.den = a.num by omega]

theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) :
    PosRat.addNat 1 (PosRat.subOne x) = x :=
  Quotient.inductionOn x (fun a h => by
    change decide (a.num * 1 ≤ 1 * a.den) = false at h
    have hna := of_decide_eq_false h
    have hlt : a.den < a.num := by omega
    apply Quotient.sound
    change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
    unfold QPos.equiv QPos.addNat QPos.subOne; simp only [hlt, ↓reduceDIte]
    rw [show 1 * a.den + (a.num - a.den) = a.num by omega]) h

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r :=
  Quotient.inductionOn r fun a => by
    change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false
    exact decide_eq_false (by have := a.hnum; omega)

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y :=
  Quotient.inductionOn₂ x y fun a b => by
    change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
           decide (a.num * b.den ≤ b.num * a.den) = true
    rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    exact Nat.add_le_add_iff_left

theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_assoc, Nat.mul_left_comm])

theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_assoc, Nat.mul_left_comm])

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y :=
  Quotient.inductionOn₂ x y fun a b => by
    change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔
           decide (a.num * b.den ≤ b.num * a.den) = true
    rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), Nat.mul_le_mul_left 2⟩

theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := Quotient.sound (show (2 * 1) * 1 = 2 * 1 by decide)
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := Quotient.sound (show (1 * 1 + 1) * 1 = 2 * 1 by decide)
theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]
theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one, PosRat.addNat_lt_addNat]; exact h

/-- Order-preserving bijection of `ℚ_{>0}` (Thompson's group `F` ambient group). -/
structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge; · exact hle
  · have hfy : y ≤ x := by simpa [f.fwd_bwd] using f.mono hge
    rw [PosRat.le_antisymm h hfy]; exact PosRat.le_refl _
theorem PosHomeo.fwd_inj (f : PosHomeo) {x y : PosRat} (h : f.fwd x = f.fwd y) : x = y := by
  have h1 := congrArg f.bwd h; rwa [f.bwd_fwd, f.bwd_fwd] at h1
theorem PosHomeo.fwd_eq_iff (f : PosHomeo) {x y : PosRat} : f.fwd x = f.fwd y ↔ x = y := ⟨f.fwd_inj, fun h => by rw [h]⟩
theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y := ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩
theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]
theorem PosHomeo.bwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.bwd x < f.bwd y ↔ x < y := by
  rw [← f.fwd_lt_iff, f.fwd_bwd, f.fwd_bwd]
theorem PosHomeo.ext {f g : PosHomeo} (h : ∀ x, f.fwd x = g.fwd x) : f = g := by
  have hfwd : f.fwd = g.fwd := funext h
  have hbwd : f.bwd = g.bwd := funext fun x => f.fwd_inj (by rw [f.fwd_bwd, h, g.fwd_bwd])
  cases f; cases g; cases hfwd; cases hbwd; rfl
def PosHomeo.id : PosHomeo := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun h => h⟩
def PosHomeo.inv (f : PosHomeo) : PosHomeo := ⟨f.bwd, f.fwd, f.bwd_fwd, f.fwd_bwd, fun h => f.bwd_mono h⟩
def PosHomeo.comp (f g : PosHomeo) : PosHomeo :=
  ⟨fun x => g.fwd (f.fwd x), fun x => f.bwd (g.bwd x),
   fun x => by dsimp only; rw [f.fwd_bwd, g.fwd_bwd],
   fun x => by dsimp only; rw [g.bwd_fwd, f.bwd_fwd], fun h => g.mono (f.mono h)⟩
theorem PosHomeo.comp_assoc (f g h : PosHomeo) : (f.comp g).comp h = f.comp (g.comp h) := rfl
theorem PosHomeo.id_comp (f : PosHomeo) : PosHomeo.id.comp f = f := rfl
theorem PosHomeo.comp_id (f : PosHomeo) : f.comp PosHomeo.id = f := rfl
theorem PosHomeo.inv_inv (f : PosHomeo) : f.inv.inv = f := rfl
theorem PosHomeo.inv_id : PosHomeo.id.inv = PosHomeo.id := rfl
theorem PosHomeo.comp_inv (f g : PosHomeo) : (f.comp g).inv = g.inv.comp f.inv := rfl
theorem PosHomeo.comp_inv_self (f : PosHomeo) : f.comp f.inv = PosHomeo.id := PosHomeo.ext f.bwd_fwd
theorem PosHomeo.inv_comp_self (f : PosHomeo) : f.inv.comp f = PosHomeo.id := PosHomeo.ext f.fwd_bwd
theorem PosHomeo.comp_inv_cancel_right (f g : PosHomeo) : (f.comp g).comp g.inv = f := by rw [PosHomeo.comp_assoc, PosHomeo.comp_inv_self, PosHomeo.comp_id]
theorem PosHomeo.comp_inv_cancel_left (f g : PosHomeo) : (f.comp g.inv).comp g = f := by rw [PosHomeo.comp_assoc, PosHomeo.inv_comp_self, PosHomeo.comp_id]
theorem PosHomeo.inv_comp_cancel_left (f g : PosHomeo) : f.inv.comp (f.comp g) = g := by rw [← PosHomeo.comp_assoc, PosHomeo.inv_comp_self, PosHomeo.id_comp]
theorem PosHomeo.comp_inv_cancel_mid (a g b : PosHomeo) : (a.comp g).comp (g.inv.comp b) = a.comp b := by rw [PosHomeo.comp_assoc, ← PosHomeo.comp_assoc g g.inv b, PosHomeo.comp_inv_self, PosHomeo.id_comp]

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · have hh : PosRat.half t ≤ PosRat.one := by rw [← PosRat.double_le_two_iff, PosRat.double_half]; exact ht
      simp only [ht, ↓reduceIte, hh, PosRat.double_half]
    · have h1t := PosRat.lt_trans PosRat.one_lt_two (PosRat.lt_iff_not_le.mpr ht)
      have h1s : PosRat.one < PosRat.subOne t := PosRat.lt_iff_not_le.mpr fun hle => by
        have hadd := (PosRat.addNat_le_addNat 1).mpr hle
        rw [PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one] at hadd; exact ht hadd
      simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp h1s, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte, PosRat.double_le_two_iff.mpr ht, PosRat.half_double]
    · have h2a := PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr ht)
      simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp h2a, PosRat.subOne_addNat_one]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]
        exact PosRat.le_trans (PosRat.double_le_two_iff.mpr ha)
          (PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb)))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hab

def genX : PosHomeo := genx.inv

def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t := PosRat.lt_iff_not_le.mpr ht
      simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _),
        PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t := PosRat.lt_iff_not_le.mpr ht
      simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _),
        PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1t]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact hab
      · simp only [ha, hb, ↓reduceIte]
        exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne
        (PosRat.lt_iff_not_le.mpr ha) (PosRat.lt_iff_not_le.mpr hb)).mpr hab))

def betaFreeBridge (w : PosHomeo) : PosHomeo := (liftHomeo w).comp genX
def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then genX.comp w else betaFreeBridge w
def dupLamFan (wb w : PosHomeo) : PosHomeo := genx.comp (liftHomeo (wb.comp w.inv))

/-- Exact `β`-bridge entry-coordinate law (`Proof.md` §4): `w(t) > 1 → B_w(1 + t) = w(t)`. -/
def BridgeThetaOK (bridgeOf : PosHomeo → PosHomeo) : Prop :=
  ∀ (w : PosHomeo) (t : PosRat), PosRat.one < w.fwd t →
    (bridgeOf w).fwd (PosRat.addNat 1 t) = w.fwd t

theorem betaFreeBridge_thetaOK : BridgeThetaOK betaFreeBridge := by
  intro w t hwt
  unfold betaFreeBridge PosHomeo.comp genX PosHomeo.inv liftHomeo genx; dsimp only
  rw [if_neg (PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one t)), PosRat.subOne_addNat_one,
      if_neg (PosRat.lt_iff_not_le.mp (PosRat.two_lt_addNat_one_of_one_lt hwt)), PosRat.subOne_addNat_one]

theorem nativeBetaBridge_thetaOK : BridgeThetaOK nativeBetaBridge := by
  intro w t hwt; unfold nativeBetaBridge
  by_cases hw1 : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw1]
    have h1lt : PosRat.one < t := by
      rw [← w.fwd_lt_iff]; exact PosRat.lt_iff_not_le.mpr fun hle =>
        (PosRat.lt_iff_not_le.mp hwt) (PosRat.le_trans hle hw1)
    unfold PosHomeo.comp genX PosHomeo.inv genx; dsimp only
    rw [if_neg (PosRat.lt_iff_not_le.mp (PosRat.two_lt_addNat_one_of_one_lt h1lt)), PosRat.subOne_addNat_one]
  · rw [if_neg hw1]; exact betaFreeBridge_thetaOK w t hwt

theorem dupLamFan_fwd_one (wb w : PosHomeo) :
    (dupLamFan wb w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (wb.fwd PosRat.one)) := by
  unfold dupLamFan PosHomeo.comp genx liftHomeo PosHomeo.inv; dsimp only
  rw [if_pos (PosRat.le_refl PosRat.one), PosRat.double_one,
      if_neg (PosRat.lt_iff_not_le.mp PosRat.one_lt_two), ← PosRat.addNat_one_one, PosRat.subOne_addNat_one]

/-! ============================================================================
    SECTION 2: Unified Involutive Cancellation Words (`FG`, `W = *_o C_2`, `F_2`),
               Self-Contained Conjugation Independence, Faithful `W ↪ F_2 ⋊ C_2`,
               & Unified `KeySystem`
    ============================================================================ -/

/-! ### Part 2.1: Generic Involutive Cancellation Engine (`RedWord`) & Run Splitting (`splitByTag`) -/

/-- Generic involutive cancellation alphabet (`FG α`, `W = *_o C_2`, and `F_2` are all instances!). -/
structure InvAlpha where
  L        : Type
  decEq    : DecidableEq L
  inv      : L → L
  inv_inv  : ∀ x, inv (inv x) = x

attribute [instance] InvAlpha.decEq

def redStep (A : InvAlpha) (x : A.L) : List A.L → List A.L
  | [] => [x]
  | y :: ys => if A.inv x = y then ys else x :: y :: ys

def reduceWord (A : InvAlpha) : List A.L → List A.L
  | [] => []
  | x :: xs => redStep A x (reduceWord A xs)

def IsRedWord (A : InvAlpha) : List A.L → Prop
  | [] => True
  | [_] => True
  | x :: y :: tl => A.inv x ≠ y ∧ IsRedWord A (y :: tl)

def invWord (A : InvAlpha) (w : List A.L) : List A.L := (w.map A.inv).reverse

def conjWord (A : InvAlpha) (h x : List A.L) : List A.L :=
  reduceWord A (h ++ x ++ invWord A h)

theorem invWord_inv (A : InvAlpha) (u : List A.L) : invWord A (invWord A u) = u := by
  unfold invWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hf : (fun x => A.inv (A.inv x)) = (fun x => x) := funext A.inv_inv
  change List.map (fun x => A.inv (A.inv x)) u = u
  rw [hf, List.map_id']

theorem invWord_append (A : InvAlpha) (u v : List A.L) :
    invWord A (u ++ v) = invWord A v ++ invWord A u := by
  simp [invWord, List.map_append, List.reverse_append]

theorem redStep_isRed (A : InvAlpha) (x : A.L) (ys : List A.L) (h : IsRedWord A ys) :
    IsRedWord A (redStep A x ys) := by
  cases ys with
  | nil => trivial
  | cons y tl =>
    simp only [redStep]
    by_cases hxy : A.inv x = y
    · rw [if_pos hxy]; cases tl with | nil => trivial | cons _ _ => exact h.2
    · rw [if_neg hxy]; exact ⟨hxy, h⟩

private theorem getLast?_append_singleton {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

theorem reduceWord_isRed (A : InvAlpha) (w : List A.L) : IsRedWord A (reduceWord A w) := by
  induction w with
  | nil => trivial
  | cons x xs ih => exact redStep_isRed A x _ ih

theorem reduceWord_of_isRed (A : InvAlpha) : ∀ (w : List A.L), IsRedWord A w → reduceWord A w = w
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: tl, ⟨hxy, htl⟩ => by
    have ih := reduceWord_of_isRed A (y :: tl) htl
    change redStep A x (reduceWord A (y :: tl)) = x :: y :: tl
    rw [ih]; simp only [redStep, if_neg hxy]

theorem reduceWord_idem (A : InvAlpha) (w : List A.L) :
    reduceWord A (reduceWord A w) = reduceWord A w :=
  reduceWord_of_isRed A _ (reduceWord_isRed A w)

theorem redStep_cancel (A : InvAlpha) (x : A.L) (ys : List A.L) (h : IsRedWord A ys) :
    redStep A (A.inv x) (redStep A x ys) = ys := by
  cases ys with
  | nil => simp only [redStep, A.inv_inv, ↓reduceIte]
  | cons y tl =>
    simp only [redStep]
    by_cases hxy : A.inv x = y
    · rw [if_pos hxy]; subst hxy
      cases tl with
      | nil => rfl
      | cons z zs =>
        have hne : A.inv (A.inv x) ≠ z := by
          rw [A.inv_inv]; intro heq; subst heq; exact h.1 (A.inv_inv x)
        simp only [if_neg hne]
    · rw [if_neg hxy]; simp only [A.inv_inv, ↓reduceIte]

theorem reduceWord_append_right (A : InvAlpha) (u v : List A.L) :
    reduceWord A (u ++ v) = reduceWord A (u ++ reduceWord A v) := by
  induction u with
  | nil => exact (reduceWord_idem A v).symm
  | cons x xs ih => simp only [List.cons_append, reduceWord, ih]

theorem reduceWord_append_left (A : InvAlpha) (u v : List A.L) :
    reduceWord A (u ++ v) = reduceWord A (reduceWord A u ++ v) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, reduceWord]; rw [ih]
    have hred := reduceWord_isRed A xs
    cases hxs : reduceWord A xs with
    | nil => rfl
    | cons y ys =>
      rw [hxs] at hred; simp only [redStep]
      by_cases hxy : A.inv x = y
      · rw [if_pos hxy]; subst hxy
        change redStep A x (redStep A (A.inv x) (reduceWord A (ys ++ v))) = reduceWord A (ys ++ v)
        have hc := redStep_cancel A (A.inv x) (reduceWord A (ys ++ v)) (reduceWord_isRed A _)
        rwa [A.inv_inv] at hc
      · rw [if_neg hxy]; rfl

theorem reduceWord_append_both (A : InvAlpha) (u v : List A.L) :
    reduceWord A (u ++ v) = reduceWord A (reduceWord A u ++ reduceWord A v) := by
  rw [reduceWord_append_left, reduceWord_append_right]

theorem reduceWord_inv_cancel_left (A : InvAlpha) (u v : List A.L) :
    reduceWord A (invWord A u ++ u ++ v) = reduceWord A v := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have hstep : reduceWord A (A.inv x :: (x :: (xs ++ v))) = reduceWord A (xs ++ v) :=
      redStep_cancel A x (reduceWord A (xs ++ v)) (reduceWord_isRed A _)
    have hrew : invWord A (x :: xs) ++ (x :: xs) ++ v =
        invWord A xs ++ (A.inv x :: (x :: (xs ++ v))) := by
      simp [invWord, List.append_assoc]
    rw [hrew, reduceWord_append_right A (invWord A xs), hstep, ← reduceWord_append_right,
        ← List.append_assoc]
    exact ih v

theorem reduceWord_inv_cancel_right (A : InvAlpha) (u v : List A.L) :
    reduceWord A (u ++ invWord A u ++ v) = reduceWord A v := by
  have h := reduceWord_inv_cancel_left A (invWord A u) v
  rwa [invWord_inv] at h

theorem isRedWord_append_of_boundary (A : InvAlpha) :
    ∀ (u v : List A.L), IsRedWord A u → IsRedWord A v →
      (∀ a b, u.getLast? = some a → v.head? = some b → A.inv a ≠ b) →
      IsRedWord A (u ++ v)
  | [], v, _, hv, _ => hv
  | [_], [], _, _, _ => trivial
  | [x], y :: ys, _, hv, hb => ⟨hb x y rfl rfl, hv⟩
  | x :: y :: tl, v, ⟨hxy, hr⟩, hv, hb =>
    ⟨hxy, isRedWord_append_of_boundary A (y :: tl) v hr hv fun a b ha hbv =>
      hb a b (by simpa [List.getLast?] using ha) hbv⟩

theorem isRedWord_inv (A : InvAlpha) : ∀ (u : List A.L), IsRedWord A u → IsRedWord A (invWord A u)
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: tl, ⟨hxy, hr⟩ => by
    have ih := isRedWord_inv A (y :: tl) hr
    have hrw : invWord A (x :: y :: tl) = invWord A (y :: tl) ++ [A.inv x] := by
      simp [invWord]
    rw [hrw]
    refine isRedWord_append_of_boundary A _ [A.inv x] ih trivial fun a b ha hb => ?_
    simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
    have hlast : (invWord A (y :: tl)).getLast? = some (A.inv y) := by
      simp [invWord]
    rw [hlast] at ha; cases ha
    intro heq; rw [A.inv_inv] at heq; exact hxy heq.symm

theorem reduceWord_inv (A : InvAlpha) (u : List A.L) :
    reduceWord A (invWord A u) = invWord A (reduceWord A u) := by
  have h1 : reduceWord A (invWord A u ++ reduceWord A u ++ invWord A (reduceWord A u)) =
            reduceWord A (invWord A u) := by
    rw [List.append_assoc, reduceWord_append_right A (invWord A u),
        show reduceWord A (reduceWord A u ++ invWord A (reduceWord A u)) = [] by
          simpa using reduceWord_inv_cancel_right A (reduceWord A u) [],
        List.append_nil]
  have h2 : reduceWord A (invWord A u ++ reduceWord A u ++ invWord A (reduceWord A u)) =
            invWord A (reduceWord A u) := by
    rw [reduceWord_append_left A (invWord A u ++ reduceWord A u),
        ← reduceWord_append_right A (invWord A u) u,
        show reduceWord A (invWord A u ++ u) = [] by
          simpa using reduceWord_inv_cancel_left A u [],
        List.nil_append]
    exact reduceWord_of_isRed A _ (isRedWord_inv A _ (reduceWord_isRed A u))
  exact h1.symm.trans h2

theorem reduceWord_subset (A : InvAlpha) (P : A.L → Prop) :
    ∀ u : List A.L, (∀ x ∈ u, P x) → ∀ x ∈ reduceWord A u, P x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: tl, hP, x, hx => by
    have htl := reduceWord_subset A P tl (fun z hz => hP z (List.mem_cons_of_mem a hz))
    simp only [reduceWord] at hx
    cases hr : reduceWord A tl with
    | nil =>
      rw [hr] at hx; rcases List.mem_cons.mp hx with rfl | hn
      · exact hP x List.mem_cons_self
      · exact False.elim (List.not_mem_nil hn)
    | cons y ys =>
      rw [hr] at hx htl; simp only [redStep] at hx
      by_cases hay : A.inv a = y
      · rw [if_pos hay] at hx; exact htl x (List.mem_cons_of_mem y hx)
      · rw [if_neg hay] at hx; rcases List.mem_cons.mp hx with rfl | hx2
        · exact hP x List.mem_cons_self
        · exact htl x hx2

/-- Left self-distributivity (rack law) of conjugation in ANY `InvAlpha`! -/
theorem conjWord_self_distrib (A : InvAlpha) (h a b : List A.L) :
    conjWord A h (conjWord A a b) = conjWord A (conjWord A h a) (conjWord A h b) := by
  unfold conjWord
  have hL : reduceWord A (h ++ reduceWord A (a ++ b ++ invWord A a) ++ invWord A h) =
            reduceWord A (h ++ a ++ b ++ invWord A a ++ invWord A h) := by
    rw [reduceWord_append_left A (h ++ reduceWord A _), ← reduceWord_append_right A h,
        ← reduceWord_append_left]; simp only [List.append_assoc]
  have hR1 : reduceWord A (reduceWord A (h ++ a ++ invWord A h) ++ reduceWord A (h ++ b ++ invWord A h) ++
               invWord A (reduceWord A (h ++ a ++ invWord A h))) =
             reduceWord A (h ++ a ++ invWord A h ++ (h ++ b ++ invWord A h) ++ (h ++ invWord A a ++ invWord A h)) := by
    rw [reduceWord_append_left A (reduceWord A (h ++ a ++ invWord A h) ++ _),
        ← reduceWord_append_both A (h ++ a ++ invWord A h) (h ++ b ++ invWord A h),
        ← reduceWord_append_left, ← reduceWord_inv, ← reduceWord_append_right,
        invWord_append, invWord_append, invWord_inv, List.append_assoc]
    simp only [List.append_assoc]
  have hR2 : reduceWord A (h ++ a ++ invWord A h ++ (h ++ b ++ invWord A h) ++ (h ++ invWord A a ++ invWord A h)) =
             reduceWord A (h ++ a ++ b ++ invWord A a ++ invWord A h) := by
    have hrw : h ++ a ++ invWord A h ++ (h ++ b ++ invWord A h) ++ (h ++ invWord A a ++ invWord A h) =
        h ++ a ++ (invWord A h ++ h ++ (b ++ (invWord A h ++ h ++ (invWord A a ++ invWord A h)))) := by
      simp only [List.append_assoc]
    rw [hrw, reduceWord_append_right A (h ++ a), reduceWord_inv_cancel_left A h,
        reduceWord_append_right A b, reduceWord_inv_cancel_left A h,
        ← reduceWord_append_right A b, ← reduceWord_append_right A (h ++ a)]
    simp only [List.append_assoc]
  rw [hL, hR1, hR2]

theorem conjWord_cancel_inv (A : InvAlpha) (h x : List A.L) :
    conjWord A (invWord A h) (conjWord A h x) = reduceWord A x := by
  unfold conjWord
  rw [invWord_inv, reduceWord_append_left A (invWord A h ++ reduceWord A _),
      ← reduceWord_append_right A (invWord A h), ← reduceWord_append_left]
  have hrw : invWord A h ++ (h ++ x ++ invWord A h) ++ h =
             invWord A h ++ h ++ (x ++ (invWord A h ++ h)) := by simp only [List.append_assoc]
  rw [hrw, reduceWord_inv_cancel_left A h, reduceWord_append_right A x,
      show reduceWord A (invWord A h ++ h) = [] by simpa using reduceWord_inv_cancel_left A h [],
      List.append_nil]

/-- Generic homomorphism evaluation from an index `InvAlpha` `I` into target `InvAlpha` `A`
    via generator map `φ : I.L → List A.L`. -/
def evalHom (A I : InvAlpha) (φ : I.L → List A.L) (w : List I.L) : List A.L :=
  reduceWord A (w.flatMap φ)

theorem evalHom_append (A I : InvAlpha) (φ : I.L → List A.L) (u v : List I.L) :
    evalHom A I φ (u ++ v) = reduceWord A (evalHom A I φ u ++ evalHom A I φ v) := by
  unfold evalHom; rw [List.flatMap_append, reduceWord_append_both]

theorem evalHom_reduce (A I : InvAlpha) (φ : I.L → List A.L)
    (hInv : ∀ x, reduceWord A (φ x ++ φ (I.inv x)) = []) (u : List I.L) :
    evalHom A I φ (reduceWord I u) = evalHom A I φ u := by
  induction u with
  | nil => rfl
  | cons a tl ih =>
    simp only [reduceWord]
    have hst : ∀ (x : I.L) (ys : List I.L), evalHom A I φ (redStep I x ys) = evalHom A I φ (x :: ys) := by
      intro x ys; cases ys with
      | nil => rfl
      | cons y rest =>
        simp only [redStep]
        by_cases hxy : I.inv x = y
        · rw [if_pos hxy]; subst hxy
          rw [show x :: I.inv x :: rest = [x, I.inv x] ++ rest by rfl, evalHom_append]
          have hc : evalHom A I φ [x, I.inv x] = [] := by
            unfold evalHom; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hInv x
          rw [hc, List.nil_append]
          unfold evalHom; exact (reduceWord_idem A _).symm
        · rw [if_neg hxy]
    rw [hst, show a :: reduceWord I tl = [a] ++ reduceWord I tl by rfl,
        show a :: tl = [a] ++ tl by rfl, evalHom_append, evalHom_append, ih]

theorem evalHom_inv (A I : InvAlpha) (φ : I.L → List A.L)
    (hInv : ∀ x, reduceWord A (φ (I.inv x)) = invWord A (reduceWord A (φ x))) (u : List I.L) :
    evalHom A I φ (invWord I u) = invWord A (evalHom A I φ u) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hrw : invWord I (x :: xs) = invWord I xs ++ [I.inv x] := by simp [invWord]
    rw [hrw, evalHom_append, show x :: xs = [x] ++ xs by rfl, evalHom_append, ih]
    have hx : evalHom A I φ [I.inv x] = invWord A (evalHom A I φ [x]) := by
      unfold evalHom; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hInv x
    rw [hx, ← invWord_append, ← reduceWord_inv]

/-- Conjugated-homomorphism evaluation identity (used ONCE for ALL conjugation proofs!). -/
theorem evalHom_conj (A I : InvAlpha) (h : List A.L) (φ : I.L → List A.L) (u : List I.L) :
    evalHom A I (fun x => conjWord A h (φ x)) u = conjWord A h (evalHom A I φ u) := by
  induction u with
  | nil =>
    unfold evalHom conjWord
    simp only [List.flatMap_nil, reduceWord, List.append_nil]
    exact (by simpa using reduceWord_inv_cancel_right A h [] : reduceWord A (h ++ invWord A h) = []).symm
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs by rfl, evalHom_append, evalHom_append, ih]
    have hx1 : evalHom A I (fun z => conjWord A h (φ z)) [x] = reduceWord A (h ++ φ x ++ invWord A h) := by
      unfold evalHom conjWord; simp [reduceWord_idem]
    have hx2 : evalHom A I φ [x] = reduceWord A (φ x) := by unfold evalHom; simp
    rw [hx1, hx2]; unfold conjWord
    have hL : reduceWord A (reduceWord A (h ++ φ x ++ invWord A h) ++ reduceWord A (h ++ evalHom A I φ xs ++ invWord A h)) =
              reduceWord A (h ++ φ x ++ evalHom A I φ xs ++ invWord A h) := by
      rw [← reduceWord_append_both A (h ++ φ x ++ invWord A h)]
      have hrw : h ++ φ x ++ invWord A h ++ (h ++ evalHom A I φ xs ++ invWord A h) =
                 h ++ φ x ++ (invWord A h ++ h ++ (evalHom A I φ xs ++ invWord A h)) := by simp only [List.append_assoc]
      rw [hrw, reduceWord_append_right A (h ++ φ x), reduceWord_inv_cancel_left A h,
          ← reduceWord_append_right A (h ++ φ x), ← List.append_assoc]
    have hR : reduceWord A (h ++ reduceWord A (reduceWord A (φ x) ++ evalHom A I φ xs) ++ invWord A h) =
              reduceWord A (h ++ φ x ++ evalHom A I φ xs ++ invWord A h) := by
      rw [← reduceWord_append_left A (φ x) (evalHom A I φ xs),
          reduceWord_append_left A (h ++ reduceWord A _),
          ← reduceWord_append_right A h (φ x ++ evalHom A I φ xs),
          ← reduceWord_append_left A (h ++ (φ x ++ evalHom A I φ xs))]
      simp only [List.append_assoc]
    rw [hL, hR]

/-- Generic maximal-same-tag run splitter (reused across ALL free-group & reflection proofs!). -/
def splitByTag {α β : Type} [DecidableEq β] (tag : α → β) : List α → List (β × List α)
  | [] => []
  | x :: xs =>
    let b := tag x
    match splitByTag tag xs with
    | [] => [(b, [x])]
    | (b', run) :: rest => if b = b' then (b, x :: run) :: rest else (b, [x]) :: (b', run) :: rest

theorem splitByTag_props {A : InvAlpha} {β : Type} [DecidableEq β] (tag : A.L → β) (b0 : β) :
    ∀ (w : List A.L), IsRedWord A w →
      let rs := splitByTag tag w
      rs.flatMap Prod.snd = w ∧
      (w ≠ [] → rs ≠ []) ∧
      (∀ r ∈ rs, r.2 ≠ [] ∧ IsRedWord A r.2 ∧ ∀ l ∈ r.2, tag l = r.1) ∧
      (∀ i, i + 1 < rs.length → (rs.getD i (b0, [])).1 ≠ (rs.getD (i + 1) (b0, [])).1)
  | [], _ => by simp [splitByTag]
  | x :: xs, hred => by
    have hred_xs : IsRedWord A xs := by cases xs with | nil => trivial | cons _ _ => exact hred.2
    rcases splitByTag_props tag b0 xs hred_xs with ⟨hfl, _, hmr, hadj⟩
    simp only [splitByTag]
    cases hrs : splitByTag tag xs with
    | nil =>
      rw [hrs] at hfl; have : xs = [] := hfl.symm; subst this
      refine ⟨by simp, by simp, ?_, fun i hi => False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))⟩
      intro r hr; rcases List.mem_cons.mp hr with rfl | hn
      · refine ⟨by simp, trivial, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hn2; exact rfl; exact False.elim (List.not_mem_nil hn2)
      · exact False.elim (List.not_mem_nil hn)
    | cons hd rest =>
      rcases hd with ⟨b', run⟩; rw [hrs] at hfl hmr hadj; dsimp only
      have hhd := hmr (b', run) List.mem_cons_self
      by_cases hbb : tag x = b'
      · rw [if_pos hbb]
        have hrr : IsRedWord A (x :: run) := by
          cases run with
          | nil => exact False.elim (hhd.1 rfl)
          | cons y ys => simp only [List.flatMap_cons] at hfl; rw [← hfl] at hred; exact ⟨hred.1, hhd.2.1⟩
        refine ⟨by simpa [List.flatMap_cons] using congrArg (List.cons x) hfl, by simp, ?_, ?_⟩
        · intro r hr; rcases List.mem_cons.mp hr with rfl | hrest
          · refine ⟨by simp, hrr, fun l hl => ?_⟩
            rcases List.mem_cons.mp hl with rfl | hlr; exact rfl; exact (hhd.2.2 l hlr).trans hbb.symm
          · exact hmr r (List.mem_cons_of_mem _ hrest)
        · intro i hi; cases i with
          | zero => simpa [hbb] using hadj 0 (by simpa using hi)
          | succ k => exact hadj (k + 1) (by simpa using hi)
      · rw [if_neg hbb]
        refine ⟨by simpa [List.flatMap_cons] using congrArg (List.cons x) hfl, by simp, ?_, ?_⟩
        · intro r hr; rcases List.mem_cons.mp hr with rfl | hrest
          · refine ⟨by simp, trivial, fun l hl => ?_⟩
            rcases List.mem_cons.mp hl with rfl | hn2; exact rfl; exact False.elim (List.not_mem_nil hn2)
          · exact hmr r hrest
        · intro i hi; cases i with
          | zero => simpa using hbb
          | succ k => exact hadj k (by simp at hi ⊢; omega)

/-! ### Part 2.2: Free Group `FG α`, Self-Contained Conjugation Independence, & Boundary Rank-4 Separation -/

abbrev fgAlpha (α : Type) [DecidableEq α] : InvAlpha where
  L := α × Bool
  decEq := inferInstance
  inv x := (x.1, !x.2)
  inv_inv x := by rcases x with ⟨a, b⟩; cases b <;> rfl

abbrev FGLit (α : Type) := α × Bool
abbrev fgReduce {α : Type} [DecidableEq α] (w : List (FGLit α)) := reduceWord (fgAlpha α) w
abbrev fgIsRed {α : Type} [DecidableEq α] (w : List (FGLit α)) := IsRedWord (fgAlpha α) w
abbrev fgInv {α : Type} [DecidableEq α] (w : List (FGLit α)) := invWord (fgAlpha α) w
abbrev fgConj {α : Type} [DecidableEq α] (h x : List (FGLit α)) := conjWord (fgAlpha α) h x

def fgGenMap {α : Type} [DecidableEq α] (xs : List (List (FGLit α))) (l : FGLit Nat) : List (FGLit α) :=
  if l.2 then xs.getD l.1 [] else fgInv (xs.getD l.1 [])

theorem fgGenMap_inv {α : Type} [DecidableEq α] (xs : List (List (FGLit α))) (l : FGLit Nat) :
    fgReduce (fgGenMap xs ((fgAlpha Nat).inv l)) = fgInv (fgReduce (fgGenMap xs l)) := by
  rcases l with ⟨i, b⟩; cases b with
  | true =>
    change reduceWord (fgAlpha α) (invWord (fgAlpha α) (xs.getD i [])) =
           invWord (fgAlpha α) (reduceWord (fgAlpha α) (xs.getD i []))
    exact reduceWord_inv (fgAlpha α) _
  | false =>
    change reduceWord (fgAlpha α) (xs.getD i []) =
           invWord (fgAlpha α) (reduceWord (fgAlpha α) (invWord (fgAlpha α) (xs.getD i [])))
    rw [reduceWord_inv, invWord_inv]

theorem fgGenMap_cancel {α : Type} [DecidableEq α] (xs : List (List (FGLit α))) (l : FGLit Nat) :
    fgReduce (fgGenMap xs l ++ fgGenMap xs ((fgAlpha Nat).inv l)) = [] := by
  rcases l with ⟨i, b⟩; cases b with
  | true => simpa [fgGenMap, fgAlpha] using reduceWord_inv_cancel_right (fgAlpha α) (xs.getD i []) []
  | false => simpa [fgGenMap, fgAlpha] using reduceWord_inv_cancel_left (fgAlpha α) (xs.getD i []) []

def fgEvalGens {α : Type} [DecidableEq α] (xs : List (List (FGLit α))) : List (FGLit Nat) → List (FGLit α) :=
  evalHom (fgAlpha α) (fgAlpha Nat) (fgGenMap xs)

theorem fgEvalGens_append {α : Type} [DecidableEq α] (xs : List (List (FGLit α))) (u v : List (FGLit Nat)) :
    fgEvalGens xs (u ++ v) = fgReduce (fgEvalGens xs u ++ fgEvalGens xs v) :=
  evalHom_append (fgAlpha α) (fgAlpha Nat) (fgGenMap xs) u v

def FreeIndep {α : Type} [DecidableEq α] (xs : List (List (FGLit α))) : Prop :=
  ∀ w : List (FGLit Nat), w ≠ [] → fgIsRed w → (∀ l ∈ w, l.1 < xs.length) → fgEvalGens xs w ≠ []

def conjList {α : Type} [DecidableEq α] (h : List (FGLit α)) (B : List (List (FGLit α))) :
    List (List (FGLit α)) := B.map (fgConj h)

theorem freeIndep_conjList {α : Type} [DecidableEq α] (h : List (FGLit α))
    (xs : List (List (FGLit α))) (hInd : FreeIndep xs) : FreeIndep (conjList h xs) := by
  intro w hw hred hbd
  have hbd' : ∀ l ∈ w, l.1 < xs.length := fun l hl => by have := hbd l hl; simp [conjList] at this; exact this
  have hmap_eq : ∀ u : List (FGLit Nat), (∀ l ∈ u, l.1 < xs.length) →
      fgEvalGens (conjList h xs) u =
      evalHom (fgAlpha α) (fgAlpha Nat) (fun l => conjWord (fgAlpha α) h (fgGenMap xs l)) u := by
    intro u; induction u with
    | nil => intro _; rfl
    | cons l ls ih =>
      intro hu
      have hl := hu l List.mem_cons_self
      have hg : (conjList h xs).getD l.1 [] = conjWord (fgAlpha α) h (xs.getD l.1 []) := by
        simp only [conjList, List.getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
      have hl_eq : fgGenMap (conjList h xs) l = conjWord (fgAlpha α) h (fgGenMap xs l) := by
        unfold fgGenMap; rw [hg]; cases l.2 with
        | true => rfl
        | false =>
          change invWord (fgAlpha α) (reduceWord (fgAlpha α) (h ++ xs.getD l.1 [] ++ invWord (fgAlpha α) h)) =
                 reduceWord (fgAlpha α) (h ++ invWord (fgAlpha α) (xs.getD l.1 []) ++ invWord (fgAlpha α) h)
          rw [← reduceWord_inv, invWord_append, invWord_append, invWord_inv, List.append_assoc]
      unfold fgEvalGens evalHom at *
      simp only [List.flatMap_cons, hl_eq]
      have hih := ih (fun z hz => hu z (List.mem_cons_of_mem l hz))
      rw [reduceWord_append_right (fgAlpha α), hih, ← reduceWord_append_right]
  rw [hmap_eq w hbd', evalHom_conj (fgAlpha α) (fgAlpha Nat) h (fgGenMap xs)]
  intro hnil
  change conjWord (fgAlpha α) h (fgEvalGens xs w) = [] at hnil
  have hc := conjWord_cancel_inv (fgAlpha α) h (fgEvalGens xs w)
  rw [hnil] at hc
  have hzero : conjWord (fgAlpha α) (fgInv h) [] = [] := by
    unfold conjWord; rw [List.append_nil, invWord_inv]
    simpa using reduceWord_inv_cancel_left (fgAlpha α) h []
  rw [hzero] at hc
  unfold fgEvalGens evalHom at hc
  rw [reduceWord_idem] at hc
  exact hInd w hw hred hbd' hc.symm

theorem freeIndep_of_inj_map {α : Type} [DecidableEq α] {xs ys : List (List (FGLit α))}
    (f : Nat → Nat) (hflt : ∀ i, i < ys.length → f i < xs.length)
    (hfinj : ∀ i j, i < ys.length → j < ys.length → f i = f j → i = j)
    (hfeq : ∀ i, i < ys.length → xs.getD (f i) [] = ys.getD i [])
    (hInd : FreeIndep xs) : FreeIndep ys := by
  intro w hw hred hbd
  let w' := w.map (fun l => (f l.1, l.2))
  have hw' : w' ≠ [] := fun hc => hw (List.map_eq_nil_iff.mp hc)
  have hbd' : ∀ l ∈ w', l.1 < xs.length := fun l hl => by
    rcases List.mem_map.mp hl with ⟨x, hx, rfl⟩; exact hflt x.1 (hbd x hx)
  have hred' : fgIsRed w' := by
    have haux : ∀ u : List (FGLit Nat), fgIsRed u → (∀ l ∈ u, l.1 < ys.length) →
        fgIsRed (u.map fun l => (f l.1, l.2)) := by
      intro u; induction u with
      | nil => intros; trivial
      | cons x tl ih =>
        intro hr hb; cases tl with
        | nil => trivial
        | cons y rest =>
          refine ⟨fun heq => ?_, ih hr.2 (fun z hz => hb z (List.mem_cons_of_mem x hz))⟩
          have hfxy : f x.1 = f y.1 := congrArg Prod.fst heq
          have hsgn : (!x.2) = y.2 := congrArg Prod.snd heq
          have hxy := hfinj x.1 y.1 (hb x List.mem_cons_self) (hb y (List.mem_cons_of_mem x List.mem_cons_self)) hfxy
          exact hr.1 (by rcases x with ⟨xi, xb⟩; rcases y with ⟨yi, yb⟩; dsimp only at hxy hsgn; subst hxy; subst hsgn; rfl)
    exact haux w hred hbd
  have hev : ∀ u : List (FGLit Nat), (∀ l ∈ u, l.1 < ys.length) →
      fgEvalGens ys u = fgEvalGens xs (u.map fun l => (f l.1, l.2)) := by
    intro u; induction u with
    | nil => intro _; rfl
    | cons x tl ih =>
      intro hu
      unfold fgEvalGens evalHom at *
      simp only [List.map_cons, List.flatMap_cons, fgGenMap, hfeq x.1 (hu x List.mem_cons_self)]
      rw [reduceWord_append_right (fgAlpha α), ih (fun z hz => hu z (List.mem_cons_of_mem x hz)),
          ← reduceWord_append_right]
  rw [hev w hbd]; exact hInd w' hw' hred' hbd'

def conjBlkIdx (nE nB idx : Nat) : Nat :=
  if idx < nE then 0 else if idx < nE + nB then 1 else 2

/-- **SELF-CONTAINED FREE-GROUP CONJUGATION INDEPENDENCE (`Proof.md` §4 lines 75–79)**:
    `FreeIndep (E ++ [h0, h1] ++ B) → FreeIndep (E ++ h0 B h0⁻¹ ++ h1 B h1⁻¹)`. -/
theorem theorem_free_group_conjugation_independence {α : Type} [DecidableEq α]
    (E : List (List (FGLit α))) (h0 h1 : List (FGLit α)) (B : List (List (FGLit α)))
    (hInd : FreeIndep (E ++ [h0, h1] ++ B)) :
    FreeIndep (E ++ conjList h0 B ++ conjList h1 B) := by
  intro w hw hred hbd
  let nE := E.length; let nB := B.length
  let oldL := E ++ [h0, h1] ++ B; let newL := E ++ conjList h0 B ++ conjList h1 B
  have hlen_new : newL.length = nE + nB + nB := by simp [newL, conjList, nE, nB, Nat.add_assoc]
  have hbd' : ∀ l ∈ w, l.1 < nE + nB + nB := fun l hl => by rw [← hlen_new]; exact hbd l hl
  let tag : FGLit Nat → Nat := fun l => conjBlkIdx nE nB l.1
  let toOld : FGLit Nat → FGLit Nat := fun l =>
    if l.1 < nE then l else if l.1 < nE + nB then (nE + 2 + (l.1 - nE), l.2) else (nE + 2 + (l.1 - (nE + nB)), l.2)
  let expRun : Nat × List (FGLit Nat) → List (FGLit Nat) := fun (b, run) =>
    match b with
    | 0 => run.map toOld
    | 1 => ((nE, true) :: run.map toOld) ++ [(nE, false)]
    | _ => ((nE + 1, true) :: run.map toOld) ++ [(nE + 1, false)]
  rcases splitByTag_props (A := fgAlpha Nat) tag 0 w hred with ⟨hfl, hne_rs, hmr_rs, hadj_rs⟩
  let rs := splitByTag tag w
  have hmem_bd : ∀ r ∈ rs, ∀ l ∈ r.2, l.1 < nE + nB + nB := fun r hr l hl =>
    hbd' l (by rw [← hfl]; exact List.mem_flatMap.mpr ⟨r, hr, hl⟩)
  have hblk_cases : ∀ r ∈ rs, r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by
    intro r hr; rcases hmr_rs r hr with ⟨hne, _, htg⟩
    cases hrun : r.2 with
    | nil => exact False.elim (hne hrun)
    | cons x _ =>
      have hx := htg x (by rw [hrun]; exact List.mem_cons_self)
      rw [← hx]; unfold tag conjBlkIdx
      by_cases h1 : x.1 < nE; · simp [h1]
      · by_cases h2 : x.1 < nE + nB <;> simp [h1, h2]
  have hgetOldE : ∀ i, i < nE → oldL.getD i [] = E.getD i [] := fun i hi => by
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_left hi]
  have hgetOldH0 : oldL.getD nE [] = h0 := by
    have hle : E.length ≤ nE := Nat.le_refl nE
    have hsub : nE - E.length = 0 := Nat.sub_self nE
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_right hle, hsub,
      List.cons_append, List.getElem?_cons_zero, Option.getD_some]
  have hgetOldH1 : oldL.getD (nE + 1) [] = h1 := by
    have hle : E.length ≤ nE + 1 := Nat.le_add_right nE 1
    have hsub : nE + 1 - E.length = 1 := Nat.add_sub_cancel_left nE 1
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_right hle, hsub,
      List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hgetOldB : ∀ k, k < nB → oldL.getD (nE + 2 + k) [] = B.getD k [] := fun k hk => by
    have hge : E.length ≤ nE + 2 + k := by dsimp only [nE]; omega
    have hsub : nE + 2 + k - E.length = k + 2 := by dsimp only [nE]; omega
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_right hge, hsub,
      List.cons_append, List.nil_append, List.getElem?_cons_succ]
  -- Helper: evaluate a single conjugated block (`b = 1` or `b = 2`) using `evalHom_conj`!
  have hconj_blk : ∀ (b : Nat) (hb : b = 1 ∨ b = 2) (run : List (FGLit Nat)),
      (∀ l ∈ run, tag l = b ∧ l.1 < nE + nB + nB) →
      let hi := if b = 1 then h0 else h1
      let hIdx := if b = 1 then nE else nE + 1
      fgEvalGens newL run = fgEvalGens oldL (((hIdx, true) :: run.map toOld) ++ [(hIdx, false)]) := by
    intro b hb run hrun hi hIdx
    have heq1 : ∀ u : List (FGLit Nat), (∀ l ∈ u, tag l = b ∧ l.1 < nE + nB + nB) →
        fgEvalGens newL u =
        evalHom (fgAlpha α) (fgAlpha Nat) (fun l => conjWord (fgAlpha α) hi (fgGenMap oldL (toOld l))) u := by
      intro u; induction u with
      | nil => intro _; rfl
      | cons l ls ih =>
        intro hu
        have hl := hu l List.mem_cons_self
        have hnotE : ¬ (l.1 < nE) := fun hlt => by
          have := hl.1; unfold tag conjBlkIdx at this; simp [hlt] at this; rcases hb with rfl | rfl <;> cases this
        have hget_match : newL.getD l.1 [] = conjWord (fgAlpha α) hi (oldL.getD (toOld l).1 []) := by
          rcases hb with rfl | rfl
          · have hltEB : l.1 < nE + nB := by
              have := hl.1; unfold tag conjBlkIdx at this; by_cases h2 : l.1 < nE + nB; exact h2; simp [hnotE, h2] at this
            have hk : l.1 - nE < nB := by omega
            have hgn : newL.getD l.1 [] = conjWord (fgAlpha α) h0 (B.getD (l.1 - nE) []) := by
              have hge1 : E.length ≤ l.1 := by dsimp only [nE] at hnotE; omega
              have hk' : l.1 - E.length < (conjList h0 B).length := by simp only [conjList, List.length_map]; exact hk
              rw [show newL = E ++ (conjList h0 B ++ conjList h1 B) by simp only [newL, List.append_assoc]]
              change (E ++ (conjList h0 B ++ conjList h1 B))[l.1]?.getD [] = fgConj h0 (B[l.1 - E.length]?.getD [])
              rw [List.getElem?_append_right hge1, List.getElem?_append_left hk', conjList, List.getElem?_map,
                  List.getElem?_eq_getElem hk]
              rfl
            have hgo : oldL.getD (toOld l).1 [] = B.getD (l.1 - nE) [] := by
              simp only [toOld, hnotE, hltEB, ↓reduceIte]; exact hgetOldB _ hk
            simp only [hi, ↓reduceIte]; rw [hgn, hgo]
          · have hnotEB : ¬ (l.1 < nE + nB) := fun h2 => by
              have := hl.1; unfold tag conjBlkIdx at this; simp [hnotE, h2] at this
            have hk : l.1 - (nE + nB) < nB := by have := hl.2; omega
            have hgn : newL.getD l.1 [] = conjWord (fgAlpha α) h1 (B.getD (l.1 - (nE + nB)) []) := by
              have hge1 : E.length ≤ l.1 := by dsimp only [nE] at hnotE; omega
              have hge2 : (conjList h0 B).length ≤ l.1 - E.length := by simp only [conjList, List.length_map]; dsimp only [nE, nB] at hnotEB; omega
              have hsub : l.1 - E.length - (conjList h0 B).length = l.1 - (nE + nB) := by simp only [conjList, List.length_map]; dsimp only [nE, nB]; omega
              rw [show newL = E ++ (conjList h0 B ++ conjList h1 B) by simp only [newL, List.append_assoc]]
              change (E ++ (conjList h0 B ++ conjList h1 B))[l.1]?.getD [] = fgConj h1 (B[l.1 - (nE + nB)]?.getD [])
              rw [List.getElem?_append_right hge1, List.getElem?_append_right hge2, hsub, conjList, List.getElem?_map,
                  List.getElem?_eq_getElem hk]
              rfl
            have hgo : oldL.getD (toOld l).1 [] = B.getD (l.1 - (nE + nB)) [] := by
              simp only [toOld, hnotE, hnotEB, ↓reduceIte]; exact hgetOldB _ hk
            simp only [hi, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [hgn, hgo]
        have hl_eq : fgGenMap newL l = conjWord (fgAlpha α) hi (fgGenMap oldL (toOld l)) := by
          have hsgn : (toOld l).2 = l.2 := by dsimp only [toOld]; by_cases h1 : l.1 < nE; simp [h1]; by_cases h2 : l.1 < nE + nB <;> simp [h1, h2]
          unfold fgGenMap; rw [hget_match, hsgn]
          cases l.2 with
          | true => rfl
          | false =>
            change invWord (fgAlpha α) (reduceWord (fgAlpha α) (hi ++ oldL.getD (toOld l).1 [] ++ invWord (fgAlpha α) hi)) =
                   reduceWord (fgAlpha α) (hi ++ invWord (fgAlpha α) (oldL.getD (toOld l).1 []) ++ invWord (fgAlpha α) hi)
            rw [← reduceWord_inv, invWord_append, invWord_append, invWord_inv, List.append_assoc]
        unfold fgEvalGens evalHom at *
        simp only [List.flatMap_cons, hl_eq]
        rw [reduceWord_append_right (fgAlpha α), ih (fun z hz => hu z (List.mem_cons_of_mem l hz)), ← reduceWord_append_right]
    rw [heq1 run hrun, evalHom_conj (fgAlpha α) (fgAlpha Nat) hi (fun l => fgGenMap oldL (toOld l)) run]
    have hmap_ev : evalHom (fgAlpha α) (fgAlpha Nat) (fun l => fgGenMap oldL (toOld l)) run = fgEvalGens oldL (run.map toOld) := by
      unfold fgEvalGens evalHom; rw [List.flatMap_map]
    rw [hmap_ev,
        show ((hIdx, true) :: run.map toOld) ++ [(hIdx, false)] = [(hIdx, true)] ++ run.map toOld ++ [(hIdx, false)] by rfl,
        fgEvalGens_append, fgEvalGens_append]
    have hhi : oldL.getD hIdx [] = hi := by rcases hb with rfl | rfl; exact hgetOldH0; exact hgetOldH1
    have he1 : fgEvalGens oldL [(hIdx, true)] = fgReduce hi := by
      unfold fgEvalGens evalHom fgGenMap; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ↓reduceIte, hhi]
    have he2 : fgEvalGens oldL [(hIdx, false)] = fgReduce (fgInv hi) := by
      unfold fgEvalGens evalHom fgGenMap; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte, hhi]
    rw [he1, he2]; unfold conjWord fgReduce fgInv
    rw [← reduceWord_append_left (fgAlpha α) hi, ← reduceWord_append_left (fgAlpha α), ← reduceWord_append_right (fgAlpha α)]
  -- Per-run structural + evaluation properties
  have hrun_ok : ∀ r ∈ rs,
      let ex := expRun r
      ex ≠ [] ∧ fgIsRed ex ∧ (∀ l ∈ ex, l.1 < nE + 2 + nB) ∧
      fgEvalGens newL r.2 = fgEvalGens oldL ex ∧
      (∀ h, ex.head? = some h → (r.1 = 0 → h.1 < nE) ∧ (r.1 = 1 → h = (nE, true)) ∧ (r.1 = 2 → h = (nE + 1, true))) ∧
      (∀ a, ex.getLast? = some a → (r.1 = 0 → a.1 < nE) ∧ (r.1 = 1 → a = (nE, false)) ∧ (r.1 = 2 → a = (nE + 1, false))) := by
    intro r hr
    rcases hmr_rs r hr with ⟨hne, hrr, htg⟩
    have hmb := hmem_bd r hr
    have hbc := hblk_cases r hr
    have hmap_red : fgIsRed (r.2.map toOld) := by
      have haux : ∀ u : List (FGLit Nat), fgIsRed u → (∀ l ∈ u, tag l = r.1) → fgIsRed (u.map toOld) := by
        intro u; induction u with
        | nil => intros; trivial
        | cons x tl ih =>
          intro hru htu; cases tl with
          | nil => trivial
          | cons y ys =>
            refine ⟨fun heq => ?_, ih hru.2 fun z hz => htu z (List.mem_cons_of_mem x hz)⟩
            have hbe : conjBlkIdx nE nB x.1 = conjBlkIdx nE nB y.1 :=
              (htu x List.mem_cons_self).trans (htu y (List.mem_cons_of_mem x List.mem_cons_self)).symm
            rcases x with ⟨xi, xb⟩; rcases y with ⟨yi, yb⟩
            unfold toOld fgAlpha at heq; unfold conjBlkIdx at hbe
            have hxy : (xi, !xb) = (yi, yb) := by
              by_cases hx1 : xi < nE
              · have hy1 : yi < nE := by by_cases h : yi < nE; exact h; by_cases h2 : yi < nE + nB <;> simp [hx1, h, h2] at hbe
                simp [hx1, hy1] at heq; rcases heq with ⟨rfl, hbn⟩; rw [hbn]; cases yb <;> rfl
              · by_cases hx2 : xi < nE + nB
                · have hy1 : ¬ (yi < nE) := fun h => by simp [hx1, hx2, h] at hbe
                  have hy2 : yi < nE + nB := by by_cases h : yi < nE + nB; exact h; simp [hx1, hx2, hy1, h] at hbe
                  simp [hx1, hx2, hy1, hy2] at heq; rcases heq with ⟨hi, hbn⟩
                  have hxyi : xi = yi := by omega
                  rw [hxyi, hbn]; cases yb <;> rfl
                · have hy1 : ¬ (yi < nE) := fun h => by simp [hx1, hx2, h] at hbe
                  have hy2 : ¬ (yi < nE + nB) := fun h => by simp [hx1, hx2, hy1, h] at hbe
                  simp [hx1, hx2, hy1, hy2] at heq; rcases heq with ⟨hi, hbn⟩
                  have hxyi : xi = yi := by omega
                  rw [hxyi, hbn]; cases yb <;> rfl
            exact hru.1 hxy
      exact haux r.2 hrr htg
    have hmap_bd : ∀ l ∈ r.2.map toOld, l.1 < nE + 2 + nB ∧ (r.1 = 0 → l.1 < nE) ∧ (r.1 ≠ 0 → nE + 2 ≤ l.1) := by
      intro l hl; rcases List.mem_map.mp hl with ⟨x, hx, rfl⟩
      have htx := htg x hx; have hbx := hmb x hx; dsimp only [toOld]; unfold tag conjBlkIdx at htx
      by_cases h1 : x.1 < nE
      · simp only [h1, ↓reduceIte] at htx; rw [if_pos h1]; exact ⟨by omega, fun _ => h1, fun c => False.elim (c htx.symm)⟩
      · by_cases h2 : x.1 < nE + nB
        · simp only [h1, h2, ↓reduceIte] at htx; rw [if_neg h1, if_pos h2]; exact ⟨by omega, fun c => False.elim (by omega), fun _ => by omega⟩
        · simp only [h1, h2, ↓reduceIte] at htx; rw [if_neg h1, if_neg h2]; exact ⟨by omega, fun c => False.elim (by omega), fun _ => by omega⟩
    rcases r with ⟨b, run⟩; dsimp only at hne hrr htg hmb hbc hmap_red hmap_bd ⊢
    rcases hbc with rfl | rfl | rfl
    · dsimp only [expRun]
      have hev : ∀ u : List (FGLit Nat), (∀ l ∈ u, tag l = 0) → fgEvalGens newL u = fgEvalGens oldL (u.map toOld) := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hu
          have hx1 : x.1 < nE := by
            have := hu x List.mem_cons_self; unfold tag conjBlkIdx at this
            by_cases h1 : x.1 < nE; exact h1; by_cases h2 : x.1 < nE + nB <;> simp [h1, h2] at this
          have hgn : newL.getD x.1 [] = E.getD x.1 [] := by
            simp only [newL, List.append_assoc, List.getD, List.getElem?_append_left hx1]
          unfold fgEvalGens evalHom at *
          simp only [List.map_cons, List.flatMap_cons, toOld, hx1, ↓reduceIte, fgGenMap, hgn, hgetOldE x.1 hx1]
          rw [reduceWord_append_right (fgAlpha α), ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
      refine ⟨fun h => hne (List.map_eq_nil_iff.mp h), hmap_red, fun l hl => (hmap_bd l hl).1, hev run htg,
        fun h hh => ⟨fun _ => (hmap_bd h (List.mem_of_head? hh)).2.1 rfl, fun c => False.elim (by cases c), fun c => False.elim (by cases c)⟩,
        fun a ha => ⟨fun _ => (hmap_bd a (List.mem_of_getLast? ha)).2.1 rfl, fun c => False.elim (by cases c), fun c => False.elim (by cases c)⟩⟩
    · dsimp only [expRun]
      have hpre : fgIsRed ((nE, true) :: run.map toOld) := by
        cases hm : run.map toOld with
        | nil => exact False.elim (hne (List.map_eq_nil_iff.mp hm))
        | cons y ys =>
          rw [hm] at hmap_red
          have hy := (hmap_bd y (by rw [hm]; exact List.mem_cons_self)).2.2 (by decide)
          exact ⟨fun heq => by have := congrArg Prod.fst heq; dsimp only [fgAlpha] at this; omega, hmap_red⟩
      have hfull : fgIsRed (((nE, true) :: run.map toOld) ++ [(nE, false)]) :=
        isRedWord_append_of_boundary (fgAlpha Nat) _ [(nE, false)] hpre trivial fun a b ha hb => by
          simp at hb; subst hb
          cases hm : run.map toOld with
          | nil => exact False.elim (hne (List.map_eq_nil_iff.mp hm))
          | cons y ys =>
            rw [hm] at ha
            have hlast : ((nE, true) :: y :: ys).getLast? = (y :: ys).getLast? := rfl
            rw [hlast] at ha
            have hage := (hmap_bd a (by rw [hm]; exact List.mem_of_getLast? ha)).2.2 (by decide)
            intro heq; have := congrArg Prod.fst heq; dsimp only [fgAlpha] at this; omega
      refine ⟨by simp, hfull, fun l hl => ?_,
        hconj_blk 1 (Or.inl rfl) run (fun l hl => ⟨htg l hl, hmb l hl⟩),
        fun h hh => by simp at hh; subst hh; exact ⟨fun c => False.elim (by cases c), fun _ => rfl, fun c => False.elim (by cases c)⟩,
        fun a ha => by
          rw [getLast?_append_singleton] at ha; cases ha
          exact ⟨fun c => False.elim (by cases c), fun _ => rfl, fun c => False.elim (by cases c)⟩⟩
      rcases List.mem_append.mp hl with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h3; { dsimp only; omega }; { exact (hmap_bd l h3).1 }
      · rcases List.mem_cons.mp h2 with rfl | hn; { dsimp only; omega }; { exact False.elim (List.not_mem_nil hn) }
    · dsimp only [expRun]
      have hpre : fgIsRed ((nE + 1, true) :: run.map toOld) := by
        cases hm : run.map toOld with
        | nil => exact False.elim (hne (List.map_eq_nil_iff.mp hm))
        | cons y ys =>
          rw [hm] at hmap_red
          have hy := (hmap_bd y (by rw [hm]; exact List.mem_cons_self)).2.2 (by decide)
          exact ⟨fun heq => by have := congrArg Prod.fst heq; dsimp only [fgAlpha] at this; omega, hmap_red⟩
      have hfull : fgIsRed (((nE + 1, true) :: run.map toOld) ++ [(nE + 1, false)]) :=
        isRedWord_append_of_boundary (fgAlpha Nat) _ [(nE + 1, false)] hpre trivial fun a b ha hb => by
          simp at hb; subst hb
          cases hm : run.map toOld with
          | nil => exact False.elim (hne (List.map_eq_nil_iff.mp hm))
          | cons y ys =>
            rw [hm] at ha
            have hlast : ((nE + 1, true) :: y :: ys).getLast? = (y :: ys).getLast? := rfl
            rw [hlast] at ha
            have hage := (hmap_bd a (by rw [hm]; exact List.mem_of_getLast? ha)).2.2 (by decide)
            intro heq; have := congrArg Prod.fst heq; dsimp only [fgAlpha] at this; omega
      refine ⟨by simp, hfull, fun l hl => ?_,
        hconj_blk 2 (Or.inr rfl) run (fun l hl => ⟨htg l hl, hmb l hl⟩),
        fun h hh => by simp at hh; subst hh; exact ⟨fun c => False.elim (by cases c), fun c => False.elim (by cases c), fun _ => rfl⟩,
        fun a ha => by
          rw [getLast?_append_singleton] at ha; cases ha
          exact ⟨fun c => False.elim (by cases c), fun c => False.elim (by cases c), fun _ => rfl⟩⟩
      rcases List.mem_append.mp hl with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h3; { dsimp only; omega }; { exact (hmap_bd l h3).1 }
      · rcases List.mem_cons.mp h2 with rfl | hn; { dsimp only; omega }; { exact False.elim (List.not_mem_nil hn) }
  -- Combine expanded runs
  have hcomb : ∀ (us : List (Nat × List (FGLit Nat))), us ≠ [] → (∀ r ∈ us, r ∈ rs) →
      (∀ i, i + 1 < us.length → (us.getD i (0, [])).1 ≠ (us.getD (i + 1) (0, [])).1) →
      let ex := us.flatMap expRun
      ex ≠ [] ∧ fgIsRed ex ∧ (∀ l ∈ ex, l.1 < oldL.length) ∧
      fgEvalGens newL (us.flatMap Prod.snd) = fgEvalGens oldL ex ∧
      (∀ h, ex.head? = some h → ∀ r0 rest, us = r0 :: rest →
        (r0.1 = 0 → h.1 < nE) ∧ (r0.1 = 1 → h = (nE, true)) ∧ (r0.1 = 2 → h = (nE + 1, true))) := by
    intro us; induction us with
    | nil => intro hn; exact False.elim (hn rfl)
    | cons r rest ih =>
      intro _ hsub hadj
      have hr0 := hrun_ok r (hsub r List.mem_cons_self)
      have hb0 := hblk_cases r (hsub r List.mem_cons_self)
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨hr0.1, hr0.2.1, fun l hl => by have := hr0.2.2.1 l hl; simp only [oldL, List.length_append, List.length_cons, List.length_nil]; dsimp only [nE, nB] at this; omega, hr0.2.2.2.1,
          fun h hh r0 rest' heq => by cases heq; exact hr0.2.2.2.2.1 h hh⟩
      | cons r2 rest2 =>
        have hih := ih (by simp) (fun x hx => hsub x (List.mem_cons_of_mem r hx))
          (fun i hi => hadj (i + 1) (by simp at hi ⊢; omega))
        have hdiff : r.1 ≠ r2.1 := hadj 0 (by simp)
        have hb2 := hblk_cases r2 (hsub r2 (List.mem_cons_of_mem r List.mem_cons_self))
        simp only [List.flatMap_cons]
        have hred_app : fgIsRed (expRun r ++ (r2 :: rest2).flatMap expRun) :=
          isRedWord_append_of_boundary (fgAlpha Nat) _ _ hr0.2.1 hih.2.1 fun a b ha hb => by
            have hap := hr0.2.2.2.2.2 a ha; have hbp := hih.2.2.2.2 b hb r2 rest2 rfl
            intro heq; have hf : a.1 = b.1 := by simpa [fgAlpha] using congrArg Prod.fst heq
            rcases hb0 with h0 | h0 | h0 <;> rcases hb2 with h2 | h2 | h2
            · exact hdiff (h0.trans h2.symm)
            · have ha0 := hap.1 h0; have hb1 := hbp.2.1 h2; rw [hb1] at hf; dsimp only at hf; omega
            · have ha0 := hap.1 h0; have hb2' := hbp.2.2 h2; rw [hb2'] at hf; dsimp only at hf; omega
            · have ha1 := hap.2.1 h0; have hb0' := hbp.1 h2; rw [ha1] at hf; dsimp only at hf; omega
            · exact hdiff (h0.trans h2.symm)
            · have ha1 := hap.2.1 h0; have hb2' := hbp.2.2 h2; rw [ha1, hb2'] at hf; dsimp only at hf; omega
            · have ha2 := hap.2.2 h0; have hb0' := hbp.1 h2; rw [ha2] at hf; dsimp only at hf; omega
            · have ha2 := hap.2.2 h0; have hb1 := hbp.2.1 h2; rw [ha2, hb1] at hf; dsimp only at hf; omega
            · exact hdiff (h0.trans h2.symm)
        refine ⟨fun hc => hr0.1 (List.append_eq_nil_iff.mp hc).1, hred_app, fun l hl => ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hl with h1 | h2
          · have := hr0.2.2.1 l h1; simp only [oldL, List.length_append, List.length_cons, List.length_nil]; dsimp only [nE, nB] at this; omega
          · exact hih.2.2.1 l h2
        · change fgEvalGens newL (r.2 ++ (r2 :: rest2).flatMap Prod.snd) =
                 fgEvalGens oldL (expRun r ++ (r2 :: rest2).flatMap expRun)
          rw [fgEvalGens_append, fgEvalGens_append, hr0.2.2.2.1, hih.2.2.2.1]
        · intro h hh r0 rest' heq; cases heq
          have hh0 : (expRun r).head? = some h := by
            cases hx : expRun r with
            | nil => exact False.elim (hr0.1 hx)
            | cons y ys => rw [hx] at hh; simp at hh; subst hh; rfl
          exact hr0.2.2.2.2.1 h hh0
  have hc := hcomb rs (hne_rs hw) (fun _ h => h) hadj_rs
  change fgEvalGens newL w ≠ []
  rw [← hfl, hc.2.2.2.1]
  exact hInd (rs.flatMap expRun) hc.1 hc.2.1 hc.2.2.1

theorem freeIndep4_implies_ne {α : Type} [DecidableEq α] (p0 p1 n0 n1 : List (FGLit α))
    (h : FreeIndep [p0, p1, n0, n1]) : fgReduce p0 ≠ fgReduce n0 := by
  intro heq
  have hbd4 : ∀ l ∈ [(0, true), (2, false)], l.1 < [p0, p1, n0, n1].length := fun l hl => by
    rcases List.mem_cons.mp hl with rfl | hl2
    · simp
    · rcases List.mem_cons.mp hl2 with rfl | hn; { simp }; { exact False.elim (List.not_mem_nil hn) }
  have hne := h [(0, true), (2, false)] (by simp) (by simp [fgIsRed, IsRedWord, fgAlpha]) hbd4
  unfold fgEvalGens evalHom fgGenMap at hne
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceIte, Bool.false_eq_true] at hne
  rw [reduceWord_append_left (fgAlpha α) p0, show reduceWord (fgAlpha α) p0 = reduceWord (fgAlpha α) n0 from heq,
      ← reduceWord_append_left (fgAlpha α) n0] at hne
  exact hne (by simpa using reduceWord_inv_cancel_right (fgAlpha α) n0 [])

/-- **Boundary ⋈ Interior `COMM` Rank-4 Separation (`Proof.md` §4)** (concise via `evalHom_conj` + `splitByTag`!). -/
theorem boundary_comm_fg_rank4_good {α : Type} [DecidableEq α]
    (E : List (List (FGLit α))) (h0 h1 : List (FGLit α)) (B : List (List (FGLit α)))
    (hInd : FreeIndep (E ++ [h0, h1] ++ B))
    (gWord : List (FGLit Nat)) (hg_bd : ∀ l ∈ gWord, l.1 < B.length)
    (i j : Nat) (hi : i < B.length) (hj : j < B.length) (hij : i ≠ j) :
    let g := fgEvalGens B gWord
    FreeIndep [h0, h1, fgConj g (B.getD i []), fgConj g (B.getD j [])] := by
  intro g w hw hred hbd
  have hHB : FreeIndep ([h0, h1] ++ B) :=
    freeIndep_of_inj_map (xs := E ++ [h0, h1] ++ B) (ys := [h0, h1] ++ B) (fun k => E.length + k)
      (fun k hk => by simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢; omega)
      (fun _ _ _ _ h => Nat.add_left_cancel h)
      (fun k _ => by simp only [List.append_assoc, List.getD, List.getElem?_append_right (Nat.le_add_right E.length k), Nat.add_sub_cancel_left])
      hInd
  let oldL := [h0, h1] ++ B
  let newL := [h0, h1, fgConj g (B.getD i []), fgConj g (B.getD j [])]
  let isH : FGLit Nat → Bool := fun l => decide (l.1 < 2)
  let liftB : List (FGLit Nat) → List (FGLit Nat) := List.map (fun l => (l.1 + 2, l.2))
  let mapIJ : FGLit Nat → FGLit Nat := fun l => if l.1 = 2 then (i + 2, l.2) else (j + 2, l.2)
  let expRun : Bool × List (FGLit Nat) → List (FGLit Nat) := fun (b, run) =>
    if b then run else fgReduce (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord))
  have hlift_ev : ∀ u : List (FGLit Nat), fgEvalGens oldL (liftB u) = fgEvalGens B u := fun u => by
    unfold fgEvalGens evalHom liftB; congr 1
    induction u with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, fgGenMap, oldL, List.getD, List.cons_append, List.getElem?_cons_succ]; exact congrArg (List.append _) ih
  rcases splitByTag_props (A := fgAlpha Nat) isH false w hred with ⟨hfl, hne_rs, hmr_rs, hadj_rs⟩
  let rs := splitByTag isH w
  have hbd4 : ∀ r ∈ rs, ∀ l ∈ r.2, l.1 < 4 := fun r hr l hl =>
    hbd l (by rw [← hfl]; exact List.mem_flatMap.mpr ⟨r, hr, hl⟩)
  -- Per-run properties
  have hrun_ok : ∀ r ∈ rs,
      let ex := expRun r
      ex ≠ [] ∧ fgIsRed ex ∧ (∀ l ∈ ex, l.1 < oldL.length ∧ isH l = r.1) ∧
      fgEvalGens newL r.2 = fgEvalGens oldL ex := by
    intro r hr
    rcases hmr_rs r hr with ⟨hne, hrr, htg⟩
    have hmb := hbd4 r hr
    rcases r with ⟨b, run⟩; cases b with
    | true =>
      dsimp only [expRun, ↓reduceIte] at hne hrr htg hmb ⊢
      have hlt2 : ∀ l ∈ run, l.1 < 2 := fun l hl => of_decide_eq_true (htg l hl)
      have heq : ∀ u : List (FGLit Nat), (∀ l ∈ u, l.1 < 2) → fgEvalGens newL u = fgEvalGens oldL u := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hu
          have hx2 := hu x List.mem_cons_self
          have hg : newL.getD x.1 [] = oldL.getD x.1 [] := by
            have h2 : x.1 = 0 ∨ x.1 = 1 := by omega
            rcases h2 with hx0 | hx1
            · simp [newL, oldL, hx0]
            · simp [newL, oldL, hx1]
          unfold fgEvalGens evalHom at *
          simp only [List.flatMap_cons, fgGenMap, hg]
          rw [reduceWord_append_right (fgAlpha α), ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
      exact ⟨hne, hrr, fun l hl => ⟨by simp [oldL]; have := hlt2 l hl; omega, htg l hl⟩, heq run hlt2⟩
    | false =>
      dsimp only [expRun, Bool.false_eq_true, ↓reduceIte] at hne hrr htg hmb ⊢
      have h23 : ∀ l ∈ run, l.1 = 2 ∨ l.1 = 3 := fun l hl => by
        have := of_decide_eq_false (htg l hl); have := hmb l hl; omega
      have hmap_red : fgIsRed (run.map mapIJ) := by
        have haux : ∀ u : List (FGLit Nat), fgIsRed u → (∀ l ∈ u, l.1 = 2 ∨ l.1 = 3) → fgIsRed (u.map mapIJ) := by
          intro u; induction u with
          | nil => intros; trivial
          | cons x tl ih =>
            intro hru hbu; cases tl with
            | nil => trivial
            | cons y ys =>
              refine ⟨fun heq => ?_, ih hru.2 fun z hz => hbu z (List.mem_cons_of_mem x hz)⟩
              rcases x with ⟨xi, xb⟩; rcases y with ⟨yi, yb⟩
              rcases hbu (xi, xb) List.mem_cons_self with hx | hx <;>
              rcases hbu (yi, yb) (List.mem_cons_of_mem _ List.mem_cons_self) with hy | hy
              · dsimp only at hx hy; subst hx; subst hy
                simp [mapIJ, fgAlpha] at heq; exact hru.1 (by simp [fgAlpha, heq])
              · dsimp only at hx hy; subst hx; subst hy
                simp [mapIJ, fgAlpha] at heq; exact hij (by omega)
              · dsimp only at hx hy; subst hx; subst hy
                simp [mapIJ, fgAlpha] at heq; exact hij (by omega)
              · dsimp only at hx hy; subst hx; subst hy
                simp [mapIJ, fgAlpha] at heq; exact hru.1 (by simp [fgAlpha, heq])
        exact haux run hrr h23
      have hconj_ne : fgReduce (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord)) ≠ [] := by
        intro hnil
        have hc := conjWord_cancel_inv (fgAlpha Nat) (liftB gWord) (run.map mapIJ)
        change conjWord (fgAlpha Nat) (fgInv (liftB gWord)) (fgReduce (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord))) = _ at hc
        rw [hnil] at hc
        have hz : conjWord (fgAlpha Nat) (fgInv (liftB gWord)) [] = [] := by
          unfold conjWord; rw [List.append_nil, invWord_inv]
          simpa using reduceWord_inv_cancel_left (fgAlpha Nat) (liftB gWord) []
        rw [hz, reduceWord_of_isRed (fgAlpha Nat) _ hmap_red] at hc
        exact hne (List.map_eq_nil_iff.mp hc.symm)
      have hbd_ex : ∀ l ∈ fgReduce (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord)),
          l.1 < oldL.length ∧ isH l = false := by
        refine reduceWord_subset (fgAlpha Nat) (fun l => l.1 < oldL.length ∧ isH l = false) _ ?_
        intro l hl; rcases List.mem_append.mp hl with h1 | h2
        · rcases List.mem_append.mp h1 with hlg | hlr
          · rcases List.mem_map.mp hlg with ⟨x, hx, rfl⟩
            have := hg_bd x hx; exact ⟨by simp [oldL]; omega, decide_eq_false (by omega)⟩
          · rcases List.mem_map.mp hlr with ⟨x, hx, rfl⟩
            rcases h23 x hx with h2' | h3'
            · simp [mapIJ, oldL, isH, h2']; omega
            · simp [mapIJ, oldL, isH, h3']; omega
        · unfold fgInv invWord at h2; rw [List.mem_reverse] at h2
          rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          have := hg_bd x hx; exact ⟨by simp [oldL]; omega, decide_eq_false (by dsimp only [fgAlpha]; omega)⟩
      have hev_eq : fgEvalGens newL run = fgEvalGens oldL (fgReduce (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord))) := by
        rw [show fgEvalGens oldL (fgReduce (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord))) =
                fgEvalGens oldL (liftB gWord ++ run.map mapIJ ++ fgInv (liftB gWord)) from
              evalHom_reduce (fgAlpha α) (fgAlpha Nat) (fgGenMap oldL) (fgGenMap_cancel oldL) _,
            fgEvalGens_append, fgEvalGens_append,
            show fgEvalGens oldL (fgInv (liftB gWord)) = fgInv (fgEvalGens oldL (liftB gWord)) from
              evalHom_inv (fgAlpha α) (fgAlpha Nat) (fgGenMap oldL) (fgGenMap_inv oldL) _,
            hlift_ev]
        have heq1 : ∀ u : List (FGLit Nat), (∀ l ∈ u, l.1 = 2 ∨ l.1 = 3) →
            fgEvalGens newL u =
            evalHom (fgAlpha α) (fgAlpha Nat) (fun l => conjWord (fgAlpha α) g (fgGenMap oldL (mapIJ l))) u := by
          intro u; induction u with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hu
            have hx := hu x List.mem_cons_self
            have hgx : newL.getD x.1 [] = conjWord (fgAlpha α) g (oldL.getD (mapIJ x).1 []) := by
              rcases hx with h2' | h3'
              · simp [newL, oldL, mapIJ, h2', List.getD, fgConj]
              · simp [newL, oldL, mapIJ, h3', List.getD, fgConj]
            have hl_eq : fgGenMap newL x = conjWord (fgAlpha α) g (fgGenMap oldL (mapIJ x)) := by
              have hsgn : (mapIJ x).2 = x.2 := by unfold mapIJ; split <;> rfl
              unfold fgGenMap; rw [hgx, hsgn]; cases x.2 with
              | true => rfl
              | false =>
                change invWord (fgAlpha α) (reduceWord (fgAlpha α) (g ++ oldL.getD (mapIJ x).1 [] ++ invWord (fgAlpha α) g)) =
                       reduceWord (fgAlpha α) (g ++ invWord (fgAlpha α) (oldL.getD (mapIJ x).1 []) ++ invWord (fgAlpha α) g)
                rw [← reduceWord_inv, invWord_append, invWord_append, invWord_inv, List.append_assoc]
            unfold fgEvalGens evalHom at *
            simp only [List.flatMap_cons, hl_eq]
            rw [reduceWord_append_right (fgAlpha α), ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
        rw [heq1 run h23, evalHom_conj (fgAlpha α) (fgAlpha Nat) g (fun l => fgGenMap oldL (mapIJ l)) run]
        have hm : evalHom (fgAlpha α) (fgAlpha Nat) (fun l => fgGenMap oldL (mapIJ l)) run = fgEvalGens oldL (run.map mapIJ) := by
          unfold fgEvalGens evalHom; rw [List.flatMap_map]
        rw [hm]; unfold conjWord fgReduce fgInv; dsimp only [g]
        rw [← reduceWord_append_left (fgAlpha α) (fgEvalGens B gWord ++ _)]
      exact ⟨hconj_ne, reduceWord_isRed _ _, hbd_ex, hev_eq⟩
  -- Combine expanded runs
  have hcomb : ∀ us : List (Bool × List (FGLit Nat)), us ≠ [] → (∀ r ∈ us, r ∈ rs) →
      (∀ k, k + 1 < us.length → (us.getD k (false, [])).1 ≠ (us.getD (k + 1) (false, [])).1) →
      let ex := us.flatMap expRun
      ex ≠ [] ∧ fgIsRed ex ∧ (∀ l ∈ ex, l.1 < oldL.length) ∧
      fgEvalGens newL (us.flatMap Prod.snd) = fgEvalGens oldL ex ∧
      (∀ h, ex.head? = some h → ∀ r0 rest, us = r0 :: rest → isH h = r0.1) := by
    intro us; induction us with
    | nil => intro hn; exact False.elim (hn rfl)
    | cons r rest ih =>
      intro _ hsub hadj
      have hr0 := hrun_ok r (hsub r List.mem_cons_self)
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨hr0.1, hr0.2.1, fun l hl => (hr0.2.2.1 l hl).1, hr0.2.2.2,
          fun h hh r0 rest' heq => by cases heq; exact (hr0.2.2.1 h (List.mem_of_head? hh)).2⟩
      | cons r2 rest2 =>
        have hih := ih (by simp) (fun x hx => hsub x (List.mem_cons_of_mem r hx))
          (fun k hk => hadj (k + 1) (by simp at hk ⊢; omega))
        have hdiff : r.1 ≠ r2.1 := hadj 0 (by simp)
        simp only [List.flatMap_cons]
        have hred_app : fgIsRed (expRun r ++ (r2 :: rest2).flatMap expRun) :=
          isRedWord_append_of_boundary (fgAlpha Nat) _ _ hr0.2.1 hih.2.1 fun a b ha hb => by
            have hah := (hr0.2.2.1 a (List.mem_of_getLast? ha)).2
            have hbh := hih.2.2.2.2 b hb r2 rest2 rfl
            intro heq; have hf : a.1 = b.1 := by simpa [fgAlpha] using congrArg Prod.fst heq
            have : isH a = isH b := by unfold isH; rw [hf]
            rw [hah, hbh] at this; exact hdiff this
        refine ⟨fun hc => hr0.1 (List.append_eq_nil_iff.mp hc).1, hred_app, fun l hl => ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hl with h1 | h2; exact (hr0.2.2.1 l h1).1; exact hih.2.2.1 l h2
        · change fgEvalGens newL (r.2 ++ (r2 :: rest2).flatMap Prod.snd) =
                 fgEvalGens oldL (expRun r ++ (r2 :: rest2).flatMap expRun)
          rw [fgEvalGens_append, fgEvalGens_append, hr0.2.2.2, hih.2.2.2.1]
        · intro h hh r0 rest' heq; cases heq
          have hh0 : (expRun r).head? = some h := by
            cases hx : expRun r with
            | nil => exact False.elim (hr0.1 hx)
            | cons y ys => rw [hx] at hh; simp at hh; subst hh; rfl
          exact (hr0.2.2.1 h (List.mem_of_head? hh0)).2
  have hc := hcomb rs (hne_rs hw) (fun _ h => h) hadj_rs
  change fgEvalGens newL w ≠ []
  rw [← hfl, hc.2.2.2.1]
  exact hHB (rs.flatMap expRun) hc.1 hc.2.1 hc.2.2.1

/-! ### Part 2.3: Free Reflection Product `W = *_o C_2`, Self-Contained Conjugation Independence, & Faithful `F_2` Embedding -/

abbrev wAlpha : InvAlpha where
  L := Nat
  decEq := inferInstance
  inv x := x
  inv_inv _ := rfl

abbrev reduceW (w : List Nat) := reduceWord wAlpha w
abbrev IsWReduced (w : List Nat) := IsRedWord wAlpha w
def ReflEq (u v : List Nat) : Prop := reduceW u = reduceW v
instance : DecidableRel ReflEq := fun u v => inferInstanceAs (Decidable (reduceW u = reduceW v))

def reflConj (h l : List Nat) : List Nat := reduceW (h ++ l ++ h)

theorem reduceW_length_parity (w : List Nat) : (reduceW w).length % 2 = w.length % 2 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change (redStep wAlpha x (reduceW xs)).length % 2 = (x :: xs).length % 2
    cases hxs : reduceW xs with
    | nil => rw [hxs] at ih; simp [redStep] at ih ⊢; omega
    | cons y ys =>
      rw [hxs] at ih; simp only [redStep, wAlpha, List.length_cons] at ih ⊢
      by_cases hxy : x = y
      · rw [if_pos hxy]; omega
      · rw [if_neg hxy]; simp only [List.length_cons]; omega

/-- Normalized involution reflection in `W = *_o C_2`: reduced, odd-length, `word² = 1`, palindromic (`word.reverse = word` → `invWord = word`). -/
structure ReflElem where
  word   : List Nat
  rev_eq : word.reverse = word
  inv_sq : reduceW (word ++ word) = []
  oddLen : word.length % 2 = 1
  isRed  : IsWReduced word

theorem ReflElem.ext {a b : ReflElem} (h : a.word = b.word) : a = b := by
  cases a; cases b; cases h; rfl

theorem ReflElem.invWord_eq (a : ReflElem) : invWord wAlpha a.word = a.word := by
  simp [invWord, wAlpha, a.rev_eq]

def ReflElem.gen (o : Nat) : ReflElem where
  word   := [o]
  rev_eq := rfl
  inv_sq := by simp [reduceW, reduceWord, redStep, wAlpha]
  oddLen := rfl
  isRed  := trivial

theorem reduceW_reverse (u : List Nat) : reduceW u.reverse = (reduceW u).reverse := by
  have h := reduceWord_inv wAlpha u
  simpa [invWord, wAlpha] using h

def ReflElem.conj (h l : ReflElem) : ReflElem where
  word   := reflConj h.word l.word
  rev_eq := by
    unfold reflConj; rw [← reduceW_reverse, List.reverse_append, List.reverse_append,
      h.rev_eq, l.rev_eq, List.append_assoc]
  inv_sq := by
    unfold reflConj reduceW
    have hh : reduceWord wAlpha (h.word ++ h.word) = [] := h.inv_sq
    have hl : reduceWord wAlpha (l.word ++ l.word) = [] := l.inv_sq
    rw [← reduceWord_append_both wAlpha]
    have hrw : (h.word ++ l.word ++ h.word) ++ (h.word ++ l.word ++ h.word) =
               h.word ++ (l.word ++ ((h.word ++ h.word) ++ (l.word ++ h.word))) := by simp only [List.append_assoc]
    rw [hrw, reduceWord_append_right wAlpha h.word, reduceWord_append_right wAlpha l.word,
        reduceWord_append_left wAlpha (h.word ++ h.word), hh, List.nil_append,
        ← reduceWord_append_right wAlpha l.word, ← List.append_assoc l.word l.word,
        reduceWord_append_left wAlpha (l.word ++ l.word), hl, List.nil_append,
        ← reduceWord_append_right wAlpha h.word, hh]
  oddLen := by
    unfold reflConj; rw [reduceW_length_parity, List.length_append, List.length_append]
    have := h.oddLen; have := l.oddLen; omega
  isRed  := reduceWord_isRed wAlpha _

theorem ReflElem.conj_eq_conjWord (h l : ReflElem) :
    (h.conj l).word = conjWord wAlpha h.word l.word := by
  unfold ReflElem.conj reflConj conjWord; rw [h.invWord_eq]

theorem ReflElem.conj_self_distrib (h a b : ReflElem) :
    h.conj (a.conj b) = (h.conj a).conj (h.conj b) := by
  apply ReflElem.ext
  rw [ReflElem.conj_eq_conjWord, ReflElem.conj_eq_conjWord, ReflElem.conj_eq_conjWord,
      ReflElem.conj_eq_conjWord, ReflElem.conj_eq_conjWord]
  exact conjWord_self_distrib wAlpha h.word a.word b.word

theorem ReflElem.conj_invol (h l : ReflElem) : h.conj (h.conj l) = l := by
  apply ReflElem.ext
  rw [ReflElem.conj_eq_conjWord, ReflElem.conj_eq_conjWord, ← h.invWord_eq]
  have hc := conjWord_cancel_inv wAlpha h.word l.word
  rw [h.invWord_eq] at hc ⊢
  rw [hc, reduceWord_of_isRed wAlpha l.word l.isRed]

def evalWGens (xs : List ReflElem) : List Nat → List Nat :=
  evalHom wAlpha wAlpha (fun i => (xs.getD i (ReflElem.gen 0)).word)

theorem evalWGens_append (xs : List ReflElem) (u v : List Nat) :
    evalWGens xs (u ++ v) = reduceW (evalWGens xs u ++ evalWGens xs v) :=
  evalHom_append wAlpha wAlpha (fun i => (xs.getD i (ReflElem.gen 0)).word) u v

def WFreeIndep (xs : List ReflElem) : Prop :=
  ∀ w : List Nat, w ≠ [] → IsWReduced w → (∀ i ∈ w, i < xs.length) → evalWGens xs w ≠ []

private theorem wGenMap_inv (xs : List ReflElem) (i : Nat) :
    reduceW (xs.getD i (ReflElem.gen 0)).word = invWord wAlpha (reduceW (xs.getD i (ReflElem.gen 0)).word) := by
  unfold reduceW; rw [reduceWord_of_isRed wAlpha _ (xs.getD i (ReflElem.gen 0)).isRed, ReflElem.invWord_eq]

private theorem wGenMap_cancel (xs : List ReflElem) (i : Nat) :
    reduceW ((xs.getD i (ReflElem.gen 0)).word ++ (xs.getD i (ReflElem.gen 0)).word) = [] :=
  (xs.getD i (ReflElem.gen 0)).inv_sq

/-- **SELF-CONTAINED REFLECTION FREE-PRODUCT CONJUGATION INDEPENDENCE (`Order.md` §1)**:
    `WFreeIndep (E ++ [h] ++ B) → WFreeIndep (E ++ B ++ B.map h.conj)`. -/
theorem theorem_free_refl_conjugation_independence
    (E : List ReflElem) (h : ReflElem) (B : List ReflElem)
    (hInd : WFreeIndep (E ++ [h] ++ B)) :
    WFreeIndep (E ++ B ++ B.map h.conj) := by
  intro w hw hred hbd
  let nE := E.length; let nB := B.length
  let oldL := E ++ [h] ++ B; let newL := E ++ B ++ B.map h.conj
  have hlen_new : newL.length = nE + nB + nB := by simp [newL, nE, nB, Nat.add_assoc]
  have hbd' : ∀ i ∈ w, i < nE + nB + nB := fun i hi => by rw [← hlen_new]; exact hbd i hi
  let tag : Nat → Nat := conjBlkIdx nE nB
  let toOld : Nat → Nat := fun i => if i < nE then i else if i < nE + nB then nE + 1 + (i - nE) else nE + 1 + (i - (nE + nB))
  let expRun : Nat × List Nat → List Nat := fun (b, run) =>
    if b = 2 then (nE :: run.map toOld) ++ [nE] else run.map toOld
  rcases splitByTag_props (A := wAlpha) tag 0 w hred with ⟨hfl, hne_rs, hmr_rs, hadj_rs⟩
  let rs := splitByTag tag w
  have hmem_bd : ∀ r ∈ rs, ∀ i ∈ r.2, i < nE + nB + nB := fun r hr i hi =>
    hbd' i (by rw [← hfl]; exact List.mem_flatMap.mpr ⟨r, hr, hi⟩)
  have hblk_cases : ∀ r ∈ rs, r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := fun r hr => by
    rcases hmr_rs r hr with ⟨hne, _, htg⟩
    cases hr2 : r.2 with
    | nil => exact False.elim (hne hr2)
    | cons x _ =>
      rw [← htg x (by rw [hr2]; exact List.mem_cons_self)]; unfold tag conjBlkIdx
      by_cases h1 : x < nE; · simp [h1]
      · by_cases h2 : x < nE + nB <;> simp [h1, h2]
  have hgetOldE : ∀ i, i < nE → oldL.getD i (ReflElem.gen 0) = E.getD i (ReflElem.gen 0) := fun i hi => by
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_left hi]
  have hgetOldH : oldL.getD nE (ReflElem.gen 0) = h := by
    have hle : E.length ≤ nE := Nat.le_refl nE
    have hsub : nE - E.length = 0 := Nat.sub_self nE
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_right hle,
      hsub, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
  have hgetOldB : ∀ k, k < nB → oldL.getD (nE + 1 + k) (ReflElem.gen 0) = B.getD k (ReflElem.gen 0) := fun k hk => by
    have hge : E.length ≤ nE + 1 + k := by dsimp only [nE]; omega
    have hsub : nE + 1 + k - E.length = k + 1 := by dsimp only [nE]; omega
    simp only [oldL, List.append_assoc, List.getD, List.getElem?_append_right hge, hsub,
      List.cons_append, List.nil_append, List.getElem?_cons_succ]
  have hrun_ok : ∀ r ∈ rs,
      let ex := expRun r
      ex ≠ [] ∧ IsWReduced ex ∧ (∀ a ∈ ex, a < nE + 1 + nB) ∧
      evalWGens newL r.2 = evalWGens oldL ex ∧
      (∀ a, ex.head? = some a → (r.1 = 0 → a < nE) ∧ (r.1 = 1 → nE + 1 ≤ a) ∧ (r.1 = 2 → a = nE)) ∧
      (∀ a, ex.getLast? = some a → (r.1 = 0 → a < nE) ∧ (r.1 = 1 → nE + 1 ≤ a) ∧ (r.1 = 2 → a = nE)) := by
    intro r hr
    rcases hmr_rs r hr with ⟨hne, hrr, htg⟩
    have hmb := hmem_bd r hr; have hbc := hblk_cases r hr
    have hmap_red : IsWReduced (r.2.map toOld) := by
      have haux : ∀ u : List Nat, IsWReduced u → (∀ i ∈ u, tag i = r.1) → IsWReduced (u.map toOld) := by
        intro u; induction u with
        | nil => intros; trivial
        | cons x tl ih =>
          intro hru htu; cases tl with
          | nil => trivial
          | cons y ys =>
            refine ⟨fun heq => ?_, ih hru.2 fun z hz => htu z (List.mem_cons_of_mem x hz)⟩
            have hbe : conjBlkIdx nE nB x = conjBlkIdx nE nB y :=
              (htu x List.mem_cons_self).trans (htu y (List.mem_cons_of_mem x List.mem_cons_self)).symm
            dsimp only [toOld, wAlpha] at heq; unfold conjBlkIdx at hbe
            by_cases hx1 : x < nE
            · have hy1 : y < nE := by by_cases h : y < nE; exact h; by_cases h2 : y < nE + nB <;> simp [hx1, h, h2] at hbe
              simp [hx1, hy1] at heq; exact hru.1 heq
            · by_cases hx2 : x < nE + nB
              · have hy1 : ¬ (y < nE) := fun h => by simp [hx1, hx2, h] at hbe
                have hy2 : y < nE + nB := by by_cases h : y < nE + nB; exact h; simp [hx1, hx2, hy1, h] at hbe
                simp [hx1, hx2, hy1, hy2] at heq; exact hru.1 (by dsimp only [wAlpha]; omega)
              · have hy1 : ¬ (y < nE) := fun h => by simp [hx1, hx2, h] at hbe
                have hy2 : ¬ (y < nE + nB) := fun h => by simp [hx1, hx2, hy1, h] at hbe
                simp [hx1, hx2, hy1, hy2] at heq; exact hru.1 (by dsimp only [wAlpha]; omega)
      exact haux r.2 hrr htg
    have hmap_bd : ∀ a ∈ r.2.map toOld, a < nE + 1 + nB ∧ (r.1 = 0 → a < nE) ∧ (r.1 ≠ 0 → nE + 1 ≤ a) := by
      intro a ha; rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      have htx := htg x hx; have hbx := hmb x hx; dsimp only [toOld]; unfold tag conjBlkIdx at htx
      by_cases h1 : x < nE
      · simp only [h1, ↓reduceIte] at htx; rw [if_pos h1]; exact ⟨by omega, fun _ => h1, fun c => False.elim (c htx.symm)⟩
      · by_cases h2 : x < nE + nB
        · simp only [h1, h2, ↓reduceIte] at htx; rw [if_neg h1, if_pos h2]; exact ⟨by omega, fun c => False.elim (by omega), fun _ => by omega⟩
        · simp only [h1, h2, ↓reduceIte] at htx; rw [if_neg h1, if_neg h2]; exact ⟨by omega, fun c => False.elim (by omega), fun _ => by omega⟩
    rcases r with ⟨b, run⟩; dsimp only at hne hrr htg hmb hbc hmap_red hmap_bd ⊢
    rcases hbc with rfl | rfl | rfl
    · dsimp only [expRun]
      have hev : ∀ u : List Nat, (∀ i ∈ u, tag i = 0) → evalWGens newL u = evalWGens oldL (u.map toOld) := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hu
          have hx1 : x < nE := by
            have := hu x List.mem_cons_self; unfold tag conjBlkIdx at this
            by_cases h1 : x < nE; exact h1; by_cases h2 : x < nE + nB <;> simp [h1, h2] at this
          have hgn : newL.getD x (ReflElem.gen 0) = E.getD x (ReflElem.gen 0) := by
            have hxE : x < E.length := hx1
            rw [show newL = E ++ (B ++ B.map h.conj) by simp only [newL, List.append_assoc]]
            change (E ++ (B ++ B.map h.conj))[x]?.getD (ReflElem.gen 0) = E[x]?.getD (ReflElem.gen 0)
            rw [List.getElem?_append_left hxE]
          unfold evalWGens evalHom at *
          simp only [List.map_cons, List.flatMap_cons, toOld, hx1, ↓reduceIte, hgn, hgetOldE x hx1]
          rw [reduceWord_append_right wAlpha, ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
      exact ⟨fun hc => hne (List.map_eq_nil_iff.mp hc), hmap_red, fun a ha => (hmap_bd a ha).1, hev run htg,
        fun a ha => ⟨fun _ => (hmap_bd a (List.mem_of_head? ha)).2.1 rfl, fun c => False.elim (by cases c), fun c => False.elim (by cases c)⟩,
        fun a ha => ⟨fun _ => (hmap_bd a (List.mem_of_getLast? ha)).2.1 rfl, fun c => False.elim (by cases c), fun c => False.elim (by cases c)⟩⟩
    · dsimp only [expRun]
      have hev : ∀ u : List Nat, (∀ i ∈ u, tag i = 1) → evalWGens newL u = evalWGens oldL (u.map toOld) := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hu
          have hnotE : ¬ (x < nE) := fun h1 => by have := hu x List.mem_cons_self; unfold tag conjBlkIdx at this; simp [h1] at this
          have hx2 : x < nE + nB := by
            have := hu x List.mem_cons_self; unfold tag conjBlkIdx at this
            by_cases h2 : x < nE + nB; exact h2; simp [hnotE, h2] at this
          have hk : x - nE < nB := by omega
          have hgn : newL.getD x (ReflElem.gen 0) = B.getD (x - nE) (ReflElem.gen 0) := by
            have hge1 : E.length ≤ x := by dsimp only [nE] at hnotE; omega
            have hkE : x - E.length < B.length := hk
            rw [show newL = E ++ (B ++ B.map h.conj) by simp only [newL, List.append_assoc]]
            change (E ++ (B ++ B.map h.conj))[x]?.getD (ReflElem.gen 0) = B[x - E.length]?.getD (ReflElem.gen 0)
            rw [List.getElem?_append_right hge1, List.getElem?_append_left hkE]
          unfold evalWGens evalHom at *
          simp only [List.map_cons, List.flatMap_cons, toOld, hnotE, hx2, ↓reduceIte, hgn, hgetOldB _ hk]
          rw [reduceWord_append_right wAlpha, ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
      exact ⟨fun hc => hne (List.map_eq_nil_iff.mp hc), hmap_red, fun a ha => (hmap_bd a ha).1, hev run htg,
        fun a ha => ⟨fun c => False.elim (by cases c), fun _ => (hmap_bd a (List.mem_of_head? ha)).2.2 (by decide), fun c => False.elim (by cases c)⟩,
        fun a ha => ⟨fun c => False.elim (by cases c), fun _ => (hmap_bd a (List.mem_of_getLast? ha)).2.2 (by decide), fun c => False.elim (by cases c)⟩⟩
    · dsimp only [expRun, ↓reduceIte]
      have hpre : IsWReduced (nE :: run.map toOld) := by
        cases hm : run.map toOld with
        | nil => exact False.elim (hne (List.map_eq_nil_iff.mp hm))
        | cons y ys =>
          rw [hm] at hmap_red
          have hy := (hmap_bd y (by rw [hm]; exact List.mem_cons_self)).2.2 (by decide)
          exact ⟨by dsimp only [wAlpha]; omega, hmap_red⟩
      have hfull : IsWReduced ((nE :: run.map toOld) ++ [nE]) :=
        isRedWord_append_of_boundary wAlpha _ [nE] hpre trivial fun a b ha hb => by
          simp at hb; subst hb
          cases hm : run.map toOld with
          | nil => exact False.elim (hne (List.map_eq_nil_iff.mp hm))
          | cons y ys =>
            rw [hm] at ha
            have hlast : (nE :: y :: ys).getLast? = (y :: ys).getLast? := rfl
            rw [hlast] at ha
            have hage := (hmap_bd a (by rw [hm]; exact List.mem_of_getLast? ha)).2.2 (by decide)
            dsimp only [wAlpha]; omega
      have hev : evalWGens newL run = evalWGens oldL ((nE :: run.map toOld) ++ [nE]) := by
        have heq1 : ∀ u : List Nat, (∀ i ∈ u, tag i = 2 ∧ i < nE + nB + nB) →
            evalWGens newL u =
            evalHom wAlpha wAlpha (fun x => conjWord wAlpha h.word (oldL.getD (toOld x) (ReflElem.gen 0)).word) u := by
          intro u; induction u with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hu
            have hx := hu x List.mem_cons_self
            have hnotE : ¬ (x < nE) := fun h1 => by have := hx.1; unfold tag conjBlkIdx at this; simp [h1] at this
            have hnotEB : ¬ (x < nE + nB) := fun h2 => by have := hx.1; unfold tag conjBlkIdx at this; simp [hnotE, h2] at this
            have hk : x - (nE + nB) < nB := by have := hx.2; omega
            have hgn : newL.getD x (ReflElem.gen 0) = h.conj (B.getD (x - (nE + nB)) (ReflElem.gen 0)) := by
              have hge1 : E.length ≤ x := by dsimp only [nE] at hnotE; omega
              have hge2 : B.length ≤ x - E.length := by dsimp only [nE, nB] at hnotEB; omega
              have hsub : x - E.length - B.length = x - (nE + nB) := by dsimp only [nE, nB]; omega
              rw [show newL = E ++ (B ++ B.map h.conj) by simp only [newL, List.append_assoc]]
              change (E ++ (B ++ B.map h.conj))[x]?.getD (ReflElem.gen 0) = h.conj (B[x - (nE + nB)]?.getD (ReflElem.gen 0))
              rw [List.getElem?_append_right hge1, List.getElem?_append_right hge2, hsub, List.getElem?_map,
                  List.getElem?_eq_getElem hk]
              rfl
            have hgo : oldL.getD (toOld x) (ReflElem.gen 0) = B.getD (x - (nE + nB)) (ReflElem.gen 0) := by
              simp only [toOld, hnotE, hnotEB, ↓reduceIte]; exact hgetOldB _ hk
            unfold evalWGens evalHom at *
            simp only [List.flatMap_cons, hgn, hgo, ReflElem.conj_eq_conjWord]
            rw [reduceWord_append_right wAlpha, ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
        rw [heq1 run (fun i hi => ⟨htg i hi, hmb i hi⟩),
            evalHom_conj wAlpha wAlpha h.word (fun x => (oldL.getD (toOld x) (ReflElem.gen 0)).word) run]
        have hm : evalHom wAlpha wAlpha (fun x => (oldL.getD (toOld x) (ReflElem.gen 0)).word) run = evalWGens oldL (run.map toOld) := by
          unfold evalWGens evalHom; rw [List.flatMap_map]
        rw [hm, show (nE :: run.map toOld) ++ [nE] = [nE] ++ run.map toOld ++ [nE] by rfl,
            evalWGens_append, evalWGens_append]
        have heh : evalWGens oldL [nE] = h.word := by
          unfold evalWGens evalHom; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hgetOldH]
          exact reduceWord_of_isRed wAlpha h.word h.isRed
        rw [heh]; unfold conjWord reduceW; rw [h.invWord_eq, ← reduceWord_append_left wAlpha (h.word ++ _)]
      refine ⟨by simp, hfull, fun a ha => ?_, hev,
        fun a ha => by simp at ha; subst ha; exact ⟨fun c => False.elim (by cases c), fun c => False.elim (by cases c), fun _ => rfl⟩,
        fun a ha => by
          rw [if_pos rfl, getLast?_append_singleton] at ha; cases ha
          exact ⟨fun c => False.elim (by cases c), fun c => False.elim (by cases c), fun _ => rfl⟩⟩
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h3; { omega }; { exact (hmap_bd a h3).1 }
      · rcases List.mem_cons.mp h2 with rfl | hn; { omega }; { exact False.elim (List.not_mem_nil hn) }
  have hcomb : ∀ us : List (Nat × List Nat), us ≠ [] → (∀ r ∈ us, r ∈ rs) →
      (∀ k, k + 1 < us.length → (us.getD k (0, [])).1 ≠ (us.getD (k + 1) (0, [])).1) →
      let ex := us.flatMap expRun
      ex ≠ [] ∧ IsWReduced ex ∧ (∀ a ∈ ex, a < oldL.length) ∧
      evalWGens newL (us.flatMap Prod.snd) = evalWGens oldL ex ∧
      (∀ a, ex.head? = some a → ∀ r0 rest, us = r0 :: rest →
        (r0.1 = 0 → a < nE) ∧ (r0.1 = 1 → nE + 1 ≤ a) ∧ (r0.1 = 2 → a = nE)) := by
    intro us; induction us with
    | nil => intro hn; exact False.elim (hn rfl)
    | cons r rest ih =>
      intro _ hsub hadj
      have hr0 := hrun_ok r (hsub r List.mem_cons_self)
      have hb0 := hblk_cases r (hsub r List.mem_cons_self)
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨hr0.1, hr0.2.1, fun a ha => by have := hr0.2.2.1 a ha; simp only [oldL, List.length_append, List.length_cons, List.length_nil]; dsimp only [nE, nB] at this; omega, hr0.2.2.2.1,
          fun a ha r0 rest' heq => by cases heq; exact hr0.2.2.2.2.1 a ha⟩
      | cons r2 rest2 =>
        have hih := ih (by simp) (fun x hx => hsub x (List.mem_cons_of_mem r hx))
          (fun k hk => hadj (k + 1) (by simp at hk ⊢; omega))
        have hdiff : r.1 ≠ r2.1 := hadj 0 (by simp)
        have hb2 := hblk_cases r2 (hsub r2 (List.mem_cons_of_mem r List.mem_cons_self))
        simp only [List.flatMap_cons]
        have hred_app : IsWReduced (expRun r ++ (r2 :: rest2).flatMap expRun) :=
          isRedWord_append_of_boundary wAlpha _ _ hr0.2.1 hih.2.1 fun a b ha hb => by
            have hap := hr0.2.2.2.2.2 a ha; have hbp := hih.2.2.2.2 b hb r2 rest2 rfl
            dsimp only [wAlpha]
            rcases hb0 with h0 | h0 | h0 <;> rcases hb2 with h2 | h2 | h2
            · exact False.elim (hdiff (h0.trans h2.symm))
            · have := hap.1 h0; have := hbp.2.1 h2; omega
            · have := hap.1 h0; have := hbp.2.2 h2; omega
            · have := hap.2.1 h0; have := hbp.1 h2; omega
            · exact False.elim (hdiff (h0.trans h2.symm))
            · have := hap.2.1 h0; have := hbp.2.2 h2; omega
            · have := hap.2.2 h0; have := hbp.1 h2; omega
            · have := hap.2.2 h0; have := hbp.2.1 h2; omega
            · exact False.elim (hdiff (h0.trans h2.symm))
        refine ⟨fun hc => hr0.1 (List.append_eq_nil_iff.mp hc).1, hred_app, fun a ha => ?_, ?_, ?_⟩
        · rcases List.mem_append.mp ha with h1 | h2
          · have := hr0.2.2.1 a h1; simp only [oldL, List.length_append, List.length_cons, List.length_nil]; dsimp only [nE, nB] at this; omega
          · exact hih.2.2.1 a h2
        · change evalWGens newL (r.2 ++ (r2 :: rest2).flatMap Prod.snd) =
                 evalWGens oldL (expRun r ++ (r2 :: rest2).flatMap expRun)
          rw [evalWGens_append, evalWGens_append, hr0.2.2.2.1, hih.2.2.2.1]
        · intro a ha r0 rest' heq; cases heq
          have ha0 : (expRun r).head? = some a := by
            cases hx : expRun r with
            | nil => exact False.elim (hr0.1 hx)
            | cons y ys => rw [hx] at ha; simp at ha; subst ha; rfl
          exact hr0.2.2.2.2.1 a ha0
  have hc := hcomb rs (hne_rs hw) (fun _ h => h) hadj_rs
  change evalWGens newL w ≠ []
  rw [← hfl, hc.2.2.2.1]
  exact hInd (rs.flatMap expRun) hc.1 hc.2.1 hc.2.2.1

theorem wFreeIndep_conj (h : ReflElem) (xs : List ReflElem) (hInd : WFreeIndep xs) :
    WFreeIndep (xs.map h.conj) := by
  intro w hw hred hbd
  have hbd' : ∀ i ∈ w, i < xs.length := fun i hi => by have := hbd i hi; simp at this; exact this
  have heq : ∀ u : List Nat, (∀ i ∈ u, i < xs.length) →
      evalWGens (xs.map h.conj) u =
      evalHom wAlpha wAlpha (fun i => conjWord wAlpha h.word (xs.getD i (ReflElem.gen 0)).word) u := by
    intro u; induction u with
    | nil => intro _; rfl
    | cons x tl ih =>
      intro hu
      have hx := hu x List.mem_cons_self
      have hg : (xs.map h.conj).getD x (ReflElem.gen 0) = h.conj (xs.getD x (ReflElem.gen 0)) := by
        simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some]
      unfold evalWGens evalHom at *
      simp only [List.flatMap_cons, hg, ReflElem.conj_eq_conjWord]
      rw [reduceWord_append_right wAlpha, ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
  rw [heq w hbd', evalHom_conj wAlpha wAlpha h.word]
  intro hnil
  change conjWord wAlpha h.word (evalWGens xs w) = [] at hnil
  have hc := conjWord_cancel_inv wAlpha h.word (evalWGens xs w)
  rw [h.invWord_eq, hnil] at hc
  have hz : conjWord wAlpha h.word [] = [] := by
    unfold conjWord; rw [List.append_nil, h.invWord_eq]; exact h.inv_sq
  rw [hz] at hc; unfold evalWGens evalHom at hc; rw [reduceWord_idem] at hc
  exact hInd w hw hred hbd' hc.symm

theorem wFreeIndep2_implies_ne {a b : ReflElem} (h : WFreeIndep [a, b]) : a ≠ b := by
  intro heq; subst heq
  have hne := h [0, 1] (by simp) (by simp [IsWReduced, IsRedWord, wAlpha]) (fun i hi => by
    rcases List.mem_cons.mp hi with rfl | hi2; { simp };
    rcases List.mem_cons.mp hi2 with rfl | hn; { simp }; exact False.elim (List.not_mem_nil hn))
  unfold evalWGens evalHom at hne
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hne
  exact hne a.inv_sq

/-- Boundary ⋈ Interior `COMM` reflection separation (`Order.md` §1). -/
theorem boundary_comm_refl_good (E : List ReflElem) (h : ReflElem) (B : List ReflElem)
    (hInd : WFreeIndep (E ++ [h] ++ B))
    (gWord : List Nat) (hg_bd : ∀ k ∈ gWord, k < B.length)
    (i : Nat) (hi : i < B.length) (l : ReflElem)
    (hl : l.word = reduceW (evalWGens B gWord ++ (B.getD i (ReflElem.gen 0)).word ++ evalWGens B gWord.reverse)) :
    WFreeIndep [h, l] := by
  intro w hw hred hbd
  have hHB : WFreeIndep ([h] ++ B) := fun u hu hr hb => by
    let u' := u.map (E.length + ·)
    have hred' : IsWReduced u' := by
      have haux : ∀ z : List Nat, IsWReduced z → IsWReduced (z.map (E.length + ·)) := by
        intro z; induction z with
        | nil => intros; trivial
        | cons a tl ih =>
          intro hrz; cases tl with
          | nil => trivial
          | cons b bs => exact ⟨fun hc => hrz.1 (by dsimp only [wAlpha] at hc ⊢; omega), ih hrz.2⟩
      exact haux u hr
    have hev : ∀ z : List Nat, evalWGens ([h] ++ B) z = evalWGens (E ++ [h] ++ B) (z.map (E.length + ·)) := by
      intro z; unfold evalWGens evalHom; congr 1
      induction z with
      | nil => rfl
      | cons x xs ih =>
        have hg : (E ++ [h] ++ B).getD (E.length + x) (ReflElem.gen 0) = ([h] ++ B).getD x (ReflElem.gen 0) := by
          simp only [List.append_assoc, List.getD, List.getElem?_append_right (Nat.le_add_right E.length x), Nat.add_sub_cancel_left]
        simp only [List.map_cons, List.flatMap_cons, hg]; exact congrArg (List.append _) ih
    rw [hev u]
    exact hInd u' (fun hc => hu (List.map_eq_nil_iff.mp hc)) hred' (fun k hk => by
      rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩; have := hb x hx; simp at this ⊢; omega)
  let lift1 : List Nat → List Nat := List.map (· + 1)
  let exL := reduceW (lift1 gWord ++ [i + 1] ++ lift1 gWord.reverse)
  have hexL_bd : ∀ a ∈ exL, 1 ≤ a ∧ a < 1 + B.length :=
    reduceWord_subset wAlpha (fun a => 1 ≤ a ∧ a < 1 + B.length) _ fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_append.mp h1 with hg | hi'
        · dsimp only [lift1] at hg; rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩; have := hg_bd x hx; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · rcases List.mem_cons.mp hi' with rfl | hn; { exact ⟨by dsimp only; omega, by dsimp only; omega⟩ }; { exact False.elim (List.not_mem_nil hn) }
      · dsimp only [lift1] at h2; rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩; rw [List.mem_reverse] at hx; have := hg_bd x hx; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hexL_ne : exL ≠ [] := fun hnil => by
    have hp := reduceW_length_parity (lift1 gWord ++ [i + 1] ++ lift1 gWord.reverse)
    change exL.length % 2 = _ at hp; rw [hnil] at hp
    simp only [List.length_nil, List.length_append, lift1, List.length_map, List.length_reverse, List.length_cons] at hp; omega
  have hlift_ev : ∀ u : List Nat, evalWGens ([h] ++ B) (lift1 u) = evalWGens B u := fun u => by
    unfold evalWGens evalHom lift1; congr 1
    induction u with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.getD, List.getElem?_cons_succ]; exact congrArg (List.append _) ih
  have hexL_ev : evalWGens ([h] ++ B) exL = l.word := by
    dsimp only [exL]
    rw [show evalWGens ([h] ++ B) (reduceW (lift1 gWord ++ [i + 1] ++ lift1 gWord.reverse)) =
            evalWGens ([h] ++ B) (lift1 gWord ++ [i + 1] ++ lift1 gWord.reverse) from
          evalHom_reduce wAlpha wAlpha _ (wGenMap_cancel ([h] ++ B)) _,
      evalWGens_append, evalWGens_append, hlift_ev, hlift_ev, hl]
    have h1 : evalWGens ([h] ++ B) [i + 1] = (B.getD i (ReflElem.gen 0)).word := by
      unfold evalWGens evalHom; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.getD, List.getElem?_cons_succ]
      exact reduceWord_of_isRed wAlpha _ (B.getD i (ReflElem.gen 0)).isRed
    unfold reduceW; rw [h1, ← reduceWord_append_left wAlpha (evalWGens B gWord ++ _)]
  let expW : List Nat → List Nat := List.flatMap (fun k => if k = 0 then [0] else exL)
  have hexp : ∀ u : List Nat, u ≠ [] → IsWReduced u → (∀ k ∈ u, k < 2) →
      expW u ≠ [] ∧ IsWReduced (expW u) ∧ (∀ a ∈ expW u, a < ([h] ++ B).length) ∧
      evalWGens [h, l] u = evalWGens ([h] ++ B) (expW u) ∧
      (∀ a, (expW u).head? = some a → ∀ x xs, u = x :: xs → (x = 0 → a = 0) ∧ (x ≠ 0 → 1 ≤ a)) := by
    intro u; induction u with
    | nil => intro hn; exact False.elim (hn rfl)
    | cons x xs ih =>
      intro _ hr hb
      have hx2 := hb x List.mem_cons_self
      have hev_x : evalWGens [h, l] [x] = evalWGens ([h] ++ B) (if x = 0 then [0] else exL) := by
        by_cases hx0 : x = 0
        · subst hx0; rw [if_pos rfl]; rfl
        · have hx1 : x = 1 := by omega
          subst hx1; rw [if_neg (by decide : (1 : Nat) ≠ 0), hexL_ev]
          unfold evalWGens evalHom; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          exact reduceWord_of_isRed wAlpha l.word l.isRed
      cases xs with
      | nil =>
        have hexp1 : expW [x] = if x = 0 then [0] else exL := by
          dsimp only [expW]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hexp1]
        by_cases hx0 : x = 0
        · subst hx0; simp only [↓reduceIte] at hev_x ⊢
          exact ⟨by simp, trivial, fun a ha => by rcases List.mem_cons.mp ha with rfl | hn; { simp }; exact False.elim (List.not_mem_nil hn),
            hev_x, fun a ha _ _ heq => by cases heq; simp at ha; subst ha; exact ⟨fun _ => rfl, fun c => False.elim (c rfl)⟩⟩
        · simp only [hx0, ↓reduceIte] at hev_x ⊢
          exact ⟨hexL_ne, reduceWord_isRed wAlpha _, fun a ha => by have := (hexL_bd a ha).2; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            hev_x, fun a ha _ _ heq => by cases heq; exact ⟨fun c => False.elim (hx0 c), fun _ => (hexL_bd a (List.mem_of_head? ha)).1⟩⟩
      | cons y ys =>
        have hih := ih (by simp) hr.2 fun z hz => hb z (List.mem_cons_of_mem x hz)
        have hexpC : expW (x :: y :: ys) = (if x = 0 then [0] else exL) ++ expW (y :: ys) := rfl
        rw [hexpC]
        by_cases hx0 : x = 0
        · subst hx0; simp only [↓reduceIte, List.cons_append, List.nil_append] at hev_x ⊢
          have hy0 : y ≠ 0 := fun hy => hr.1 hy.symm
          have hrc : IsWReduced (0 :: expW (y :: ys)) := by
            cases he : expW (y :: ys) with
            | nil => exact False.elim (hih.1 he)
            | cons a as =>
              have ha1 := (hih.2.2.2.2 a (by rw [he]; rfl) y ys rfl).2 hy0
              rw [he] at hih; exact ⟨by dsimp only [wAlpha]; omega, hih.2.1⟩
          refine ⟨by simp, hrc, fun a ha => ?_, ?_, fun a ha _ _ heq => by cases heq; simp at ha; subst ha; exact ⟨fun _ => rfl, fun c => False.elim (c rfl)⟩⟩
          · rcases List.mem_cons.mp ha with rfl | ha2
            · simp only [List.length_cons]; omega
            · exact hih.2.2.1 a ha2
          · change evalWGens [h, l] (0 :: y :: ys) = evalWGens ([h] ++ B) (0 :: expW (y :: ys))
            rw [show 0 :: y :: ys = [0] ++ (y :: ys) by rfl, evalWGens_append,
                show 0 :: expW (y :: ys) = [0] ++ expW (y :: ys) by rfl, evalWGens_append,
                hev_x, hih.2.2.2.1]; rfl
        · simp only [hx0, ↓reduceIte] at hev_x ⊢
          have hy0 : y = 0 := by have := hb y (List.mem_cons_of_mem x List.mem_cons_self); have : x ≠ y := hr.1; omega
          have hrc : IsWReduced (exL ++ expW (y :: ys)) :=
            isRedWord_append_of_boundary wAlpha _ _ (reduceWord_isRed wAlpha _) hih.2.1 fun a b ha hb' => by
              have ha1 := (hexL_bd a (List.mem_of_getLast? ha)).1
              have hb0 := (hih.2.2.2.2 b hb' y ys rfl).1 hy0
              intro heq; change a = b at heq; rw [heq, hb0] at ha1; exact Nat.not_le_of_lt Nat.zero_lt_one ha1
          refine ⟨fun hc => hexL_ne (List.append_eq_nil_iff.mp hc).1, hrc, fun a ha => ?_, ?_, ?_⟩
          · rcases List.mem_append.mp ha with h1 | h2
            · have := (hexL_bd a h1).2; simp only [List.length_append, List.length_cons, List.length_nil]; omega
            · exact hih.2.2.1 a h2
          · rw [show x :: y :: ys = [x] ++ (y :: ys) by rfl, evalWGens_append, evalWGens_append,
                hev_x, hih.2.2.2.1]
          · intro a ha _ _ heq; cases heq
            have ha0 : exL.head? = some a := by
              cases hx : exL with
              | nil => exact False.elim (hexL_ne hx)
              | cons z zs => rw [hx] at ha; simp at ha; subst ha; rfl
            exact ⟨fun c => False.elim (hx0 c), fun _ => (hexL_bd a (List.mem_of_head? ha0)).1⟩
  have hc := hexp w hw hred hbd
  rw [hc.2.2.2.1]
  exact hHB (expW w) hc.1 hc.2.1 hc.2.2.1

/-! ### Part 2.4: Exact `F_2` Free Group, Faithful Embedding `W ↪ F_2 ⋊ C_2`, & `F2SLP` (`66C` Match) -/

inductive F2Lit where
  | aPos | aNeg | bPos | bNeg
  deriving DecidableEq, Repr

def invLit : F2Lit → F2Lit
  | .aPos => .aNeg | .aNeg => .aPos | .bPos => .bNeg | .bNeg => .bPos

def sigmaLit : F2Lit → F2Lit
  | .aPos => .aPos | .aNeg => .aNeg | .bPos => .bNeg | .bNeg => .bPos

abbrev f2Alpha : InvAlpha where
  L := F2Lit
  decEq := inferInstance
  inv := invLit
  inv_inv x := by cases x <;> rfl

abbrev reduceF2 (w : List F2Lit) := reduceWord f2Alpha w
private theorem reduceF2_append_right (u v : List F2Lit) : reduceF2 (u ++ v) = reduceF2 (u ++ reduceF2 v) := reduceWord_append_right f2Alpha u v
private theorem reduceF2_append_left (u v : List F2Lit) : reduceF2 (u ++ v) = reduceF2 (reduceF2 u ++ v) := reduceWord_append_left f2Alpha u v
private theorem reduceF2_append_both (u v : List F2Lit) : reduceF2 (u ++ v) = reduceF2 (reduceF2 u ++ reduceF2 v) := reduceWord_append_both f2Alpha u v
def F2Eq (u v : List F2Lit) : Prop := reduceF2 u = reduceF2 v
instance : DecidableRel F2Eq := fun u v => inferInstanceAs (Decidable (reduceF2 u = reduceF2 v))
def sigmaF2Word (w : List F2Lit) : List F2Lit := w.map sigmaLit

theorem sigmaLit_sigmaLit (x : F2Lit) : sigmaLit (sigmaLit x) = x := by cases x <;> rfl
theorem sigmaLit_invLit (x : F2Lit) : sigmaLit (invLit x) = invLit (sigmaLit x) := by cases x <;> rfl
theorem sigmaF2Word_append (u v : List F2Lit) : sigmaF2Word (u ++ v) = sigmaF2Word u ++ sigmaF2Word v := List.map_append
theorem sigmaF2Word_sigma (u : List F2Lit) : sigmaF2Word (sigmaF2Word u) = u := by
  unfold sigmaF2Word; rw [List.map_map]
  have hf : (fun x => sigmaLit (sigmaLit x)) = (fun x => x) := funext sigmaLit_sigmaLit
  change List.map (fun x => sigmaLit (sigmaLit x)) u = u; rw [hf, List.map_id']

theorem reduceF2_sigma (u : List F2Lit) : reduceF2 (sigmaF2Word u) = sigmaF2Word (reduceF2 u) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [sigmaF2Word, List.map_cons, reduceF2, reduceWord]
    rw [show reduceWord f2Alpha (xs.map sigmaLit) = (reduceWord f2Alpha xs).map sigmaLit from ih]
    cases hxs : reduceWord f2Alpha xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, redStep, f2Alpha]
      rw [← sigmaLit_invLit]
      by_cases hxy : invLit x = y
      · rw [if_pos hxy, hxy, if_pos rfl]
      · have hs : sigmaLit (invLit x) ≠ sigmaLit y := fun hc => by
          have := congrArg sigmaLit hc; rw [sigmaLit_sigmaLit, sigmaLit_sigmaLit] at this; exact hxy this
        rw [if_neg hxy, if_neg hs]; rfl

def semiMul (p q : List F2Lit × Bool) : List F2Lit × Bool :=
  (p.1 ++ (match p.2 with | true => sigmaF2Word q.1 | false => q.1), xor p.2 q.2)
def SemiEq (p q : List F2Lit × Bool) : Prop := F2Eq p.1 q.1 ∧ p.2 = q.2
def nielsenAtom (o : Nat) : List F2Lit := List.replicate o .aPos ++ [.bNeg] ++ List.replicate o .aNeg
def embedW : List Nat → List F2Lit × Bool
  | [] => ([], false)
  | o :: os => semiMul (nielsenAtom o, true) (embedW os)

private def aPow (z : Int) : List F2Lit :=
  if 0 ≤ z then List.replicate z.toNat .aPos else List.replicate (-z).toNat .aNeg
private def normalF2FromW (curA : Int) (par : Bool) : List Nat → List F2Lit
  | [] => aPow (-curA)
  | o :: os => aPow ((o : Int) - curA) ++ (if par then .bPos else .bNeg) :: normalF2FromW (o : Int) (!par) os
private def decodeBPosGo (curA : Int) : List F2Lit → List Nat
  | [] => []
  | .aPos :: tl => decodeBPosGo (curA + 1) tl
  | .aNeg :: tl => decodeBPosGo (curA - 1) tl
  | .bNeg :: tl => curA.toNat :: decodeBPosGo curA tl
  | .bPos :: tl => curA.toNat :: decodeBPosGo curA tl

private theorem decodeBPosGo_aPow (curA z : Int) (tl : List F2Lit) :
    decodeBPosGo curA (aPow z ++ tl) = decodeBPosGo (curA + z) tl := by
  have hp : ∀ (k : Nat) (c : Int), decodeBPosGo c (List.replicate k .aPos ++ tl) = decodeBPosGo (c + k) tl := by
    intro k; induction k with
    | zero => intro c; simp
    | succ k' ih => intro c; simp only [List.replicate_succ, List.cons_append, decodeBPosGo, ih]; congr 1; omega
  have hn : ∀ (k : Nat) (c : Int), decodeBPosGo c (List.replicate k .aNeg ++ tl) = decodeBPosGo (c - k) tl := by
    intro k; induction k with
    | zero => intro c; simp
    | succ k' ih => intro c; simp only [List.replicate_succ, List.cons_append, decodeBPosGo, ih]; congr 1; omega
  unfold aPow; by_cases hz : 0 ≤ z
  · rw [if_pos hz, hp]; congr 1; omega
  · rw [if_neg hz, hn]; congr 1; omega

private theorem decodeBPosGo_normal : ∀ (w : List Nat) (curA : Int) (par : Bool),
    decodeBPosGo curA (normalF2FromW curA par w) = w
  | [], curA, _ => by
    unfold normalF2FromW; have h := decodeBPosGo_aPow curA (-curA) []; rw [List.append_nil] at h; rw [h]; rfl
  | o :: os, curA, par => by
    unfold normalF2FromW; rw [decodeBPosGo_aPow, show curA + ((o : Int) - curA) = (o : Int) by omega]
    cases par <;> simp [decodeBPosGo, decodeBPosGo_normal]

private theorem reduceF2_aPow_add (x y : Int) : reduceF2 (aPow x ++ aPow y) = aPow (x + y) := by
  have hrepP : ∀ k : Nat, reduceF2 (List.replicate k .aPos) = List.replicate k .aPos := by
    intro k; induction k with | zero => rfl | succ k' ih => simp only [List.replicate_succ, reduceF2, reduceWord, ih]; cases k' <;> rfl
  have hrepN : ∀ k : Nat, reduceF2 (List.replicate k .aNeg) = List.replicate k .aNeg := by
    intro k; induction k with | zero => rfl | succ k' ih => simp only [List.replicate_succ, reduceF2, reduceWord, ih]; cases k' <;> rfl
  have hpn : ∀ a b : Nat, reduceF2 (List.replicate a .aPos ++ List.replicate b .aNeg) =
      if b ≤ a then List.replicate (a - b) .aPos else List.replicate (b - a) .aNeg := by
    intro a; induction a with
    | zero => intro b; simp only [List.replicate_zero, List.nil_append, hrepN]; cases b with | zero => rfl | succ _ => rw [if_neg (by omega)]; rfl
    | succ a' ih =>
      intro b; cases b with
      | zero => rw [List.replicate_zero, List.append_nil, hrepP, if_pos (Nat.zero_le _), Nat.sub_zero]
      | succ b' =>
        rw [List.replicate_succ', List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]
        have hm : reduceF2 (.aPos :: .aNeg :: List.replicate b' .aNeg) = reduceF2 (List.replicate b' .aNeg) :=
          redStep_cancel f2Alpha .aNeg _ (reduceWord_isRed f2Alpha _)
        unfold reduceF2 at hm ih ⊢
        rw [reduceWord_append_right f2Alpha (List.replicate a' .aPos), hm, ← reduceWord_append_right, ih b']
        by_cases hle : b' ≤ a'
        · rw [if_pos hle, if_pos (by omega : b' + 1 ≤ a' + 1), show a' + 1 - (b' + 1) = a' - b' by omega]
        · rw [if_neg hle, if_neg (by omega : ¬ (b' + 1 ≤ a' + 1)), show b' + 1 - (a' + 1) = b' - a' by omega]
  have hnp : ∀ a b : Nat, reduceF2 (List.replicate a .aNeg ++ List.replicate b .aPos) =
      if b ≤ a then List.replicate (a - b) .aNeg else List.replicate (b - a) .aPos := by
    intro a; induction a with
    | zero => intro b; simp only [List.replicate_zero, List.nil_append, hrepP]; cases b with | zero => rfl | succ _ => rw [if_neg (by omega)]; rfl
    | succ a' ih =>
      intro b; cases b with
      | zero => rw [List.replicate_zero, List.append_nil, hrepN, if_pos (Nat.zero_le _), Nat.sub_zero]
      | succ b' =>
        rw [List.replicate_succ', List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]
        have hm : reduceF2 (.aNeg :: .aPos :: List.replicate b' .aPos) = reduceF2 (List.replicate b' .aPos) :=
          redStep_cancel f2Alpha .aPos _ (reduceWord_isRed f2Alpha _)
        unfold reduceF2 at hm ih ⊢
        rw [reduceWord_append_right f2Alpha (List.replicate a' .aNeg), hm, ← reduceWord_append_right, ih b']
        by_cases hle : b' ≤ a'
        · rw [if_pos hle, if_pos (by omega : b' + 1 ≤ a' + 1), show a' + 1 - (b' + 1) = a' - b' by omega]
        · rw [if_neg hle, if_neg (by omega : ¬ (b' + 1 ≤ a' + 1)), show b' + 1 - (a' + 1) = b' - a' by omega]
  have hadd : ∀ (k1 k2 : Nat) (x : F2Lit), List.replicate k1 x ++ List.replicate k2 x = List.replicate (k1 + k2) x := by
    intro k1; induction k1 with | zero => intros; simp | succ k1' ih => intro k2 x; rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]
  unfold aPow
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x + y := by omega
    simp only [hx, hy, hxy, ↓reduceIte, hadd, hrepP]; rw [show x.toNat + y.toNat = (x + y).toNat by omega]
  · simp only [hx, hy, ↓reduceIte, hpn]
    by_cases hxy : 0 ≤ x + y
    · rw [if_pos (by omega : (-y).toNat ≤ x.toNat), if_pos hxy, show x.toNat - (-y).toNat = (x + y).toNat by omega]
    · rw [if_neg (by omega : ¬ ((-y).toNat ≤ x.toNat)), if_neg hxy, show (-y).toNat - x.toNat = (-(x + y)).toNat by omega]
  · simp only [hx, hy, ↓reduceIte, hnp]
    by_cases hxy : 0 ≤ x + y
    · by_cases h0 : x + y = 0
      · rw [if_pos (by omega : y.toNat ≤ (-x).toNat), if_pos hxy, show (-x).toNat - y.toNat = 0 by omega, h0]; rfl
      · rw [if_neg (by omega : ¬ (y.toNat ≤ (-x).toNat)), if_pos hxy, show y.toNat - (-x).toNat = (x + y).toNat by omega]
    · rw [if_pos (by omega : y.toNat ≤ (-x).toNat), if_neg hxy, show (-x).toNat - y.toNat = (-(x + y)).toNat by omega]
  · have hxy : ¬ (0 ≤ x + y) := by omega
    simp only [hx, hy, hxy, ↓reduceIte, hadd, hrepN]; rw [show (-x).toNat + (-y).toNat = (-(x + y)).toNat by omega]

private theorem reduceF2_aPow_cons_b (z : Int) (b : F2Lit) (hb : b = .bPos ∨ b = .bNeg) (tl : List F2Lit)
    (htl : reduceF2 tl = tl) (hhd : ∀ h r, tl = h :: r → invLit b ≠ h) :
    reduceF2 (aPow z ++ b :: tl) = aPow z ++ b :: tl := by
  have hbs : reduceF2 (b :: tl) = b :: tl := by
    change redStep f2Alpha b (reduceF2 tl) = b :: tl; rw [htl]
    cases tl with | nil => rfl | cons h r => unfold redStep; dsimp only [f2Alpha]; rw [if_neg (hhd h r rfl)]
  have hp : ∀ k : Nat, reduceF2 (List.replicate k .aPos ++ b :: tl) = List.replicate k .aPos ++ b :: tl := by
    intro k; induction k with
    | zero => exact hbs
    | succ k' ih =>
      simp only [List.replicate_succ, List.cons_append, reduceF2, reduceWord] at ih ⊢; rw [ih]
      cases k' with | zero => rcases hb with rfl | rfl <;> rfl | succ _ => rfl
  have hn : ∀ k : Nat, reduceF2 (List.replicate k .aNeg ++ b :: tl) = List.replicate k .aNeg ++ b :: tl := by
    intro k; induction k with
    | zero => exact hbs
    | succ k' ih =>
      simp only [List.replicate_succ, List.cons_append, reduceF2, reduceWord] at ih ⊢; rw [ih]
      cases k' with | zero => rcases hb with rfl | rfl <;> rfl | succ _ => rfl
  unfold aPow; by_cases hz : 0 ≤ z; · rw [if_pos hz]; exact hp z.toNat
  · rw [if_neg hz]; exact hn (-z).toNat

private theorem normalF2FromW_isRed (curA : Int) (par : Bool) (w : List Nat)
    (hw : IsWReduced w) (hcur : ∀ o os, w = o :: os → (o : Int) ≠ curA) :
    reduceF2 (normalF2FromW curA par w) = normalF2FromW curA par w ∧
    (∀ h r, normalF2FromW curA par w = h :: r → h = .aPos ∨ h = .aNeg) := by
  induction w generalizing curA par with
  | nil =>
    unfold normalF2FromW
    have h0 := reduceF2_aPow_add (-curA) 0
    simp only [Int.add_zero] at h0; rw [show aPow 0 = [] by rfl, List.append_nil] at h0
    refine ⟨h0, fun h r heq => ?_⟩
    unfold aPow at heq; by_cases hc : 0 ≤ -curA
    · rw [if_pos hc] at heq; cases ht : (-curA).toNat with | zero => rw [ht] at heq; cases heq | succ _ => rw [ht, List.replicate_succ] at heq; cases heq; exact Or.inl rfl
    · rw [if_neg hc] at heq; cases ht : (-(-curA)).toNat with | zero => rw [ht] at heq; cases heq | succ _ => rw [ht, List.replicate_succ] at heq; cases heq; exact Or.inr rfl
  | cons o os ih =>
    have hdiff : (o : Int) - curA ≠ 0 := by have := hcur o os rfl; omega
    have hos_red : IsWReduced os := by cases os with | nil => trivial | cons _ _ => exact hw.2
    have hos_ne : ∀ o2 os2, os = o2 :: os2 → (o2 : Int) ≠ (o : Int) := fun o2 os2 heq => by subst heq; have : o ≠ o2 := hw.1; omega
    rcases ih (o : Int) (!par) hos_red hos_ne with ⟨hros, hhos⟩
    have hred := reduceF2_aPow_cons_b ((o : Int) - curA) (if par then .bPos else .bNeg)
      (by cases par <;> simp) _ hros (fun h r hhr => by rcases hhos h r hhr with rfl | rfl <;> cases par <;> decide)
    refine ⟨hred, fun h r heq => ?_⟩
    unfold normalF2FromW aPow at heq
    by_cases hd : 0 ≤ (o : Int) - curA
    · rw [if_pos hd] at heq
      cases ht : ((o : Int) - curA).toNat with
      | zero => omega
      | succ _ => rw [ht, List.replicate_succ, List.cons_append] at heq; cases heq; exact Or.inl rfl
    · rw [if_neg hd] at heq
      cases ht : (-((o : Int) - curA)).toNat with
      | zero => omega
      | succ _ => rw [ht, List.replicate_succ, List.cons_append] at heq; cases heq; exact Or.inr rfl

private theorem sigmaF2Word_aPow (z : Int) : sigmaF2Word (aPow z) = aPow z := by
  have hp : ∀ k : Nat, sigmaF2Word (List.replicate k .aPos) = List.replicate k .aPos := by
    intro k; induction k with | zero => rfl | succ k' ih => rw [List.replicate_succ]; simp only [sigmaF2Word, List.map_cons, sigmaLit]; exact congrArg _ ih
  have hn : ∀ k : Nat, sigmaF2Word (List.replicate k .aNeg) = List.replicate k .aNeg := by
    intro k; induction k with | zero => rfl | succ k' ih => rw [List.replicate_succ]; simp only [sigmaF2Word, List.map_cons, sigmaLit]; exact congrArg _ ih
  unfold aPow; by_cases hz : 0 ≤ z <;> simp [hz, hp, hn]

theorem embedW_parity (w : List Nat) : (embedW w).2 = decide (w.length % 2 = 1) := by
  induction w with
  | nil => rfl
  | cons o os ih =>
    simp only [embedW, semiMul, ih, List.length_cons]
    by_cases hp : os.length % 2 = 1
    · have h1 : decide (os.length % 2 = 1) = true := decide_eq_true hp
      have h2 : decide ((os.length + 1) % 2 = 1) = false := decide_eq_false (by omega)
      rw [h1, h2]; rfl
    · have h1 : decide (os.length % 2 = 1) = false := decide_eq_false hp
      have h2 : decide ((os.length + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [h1, h2]; rfl

theorem embedW_append (u v : List Nat) : SemiEq (embedW (u ++ v)) (semiMul (embedW u) (embedW v)) := by
  induction u with
  | nil => exact ⟨rfl, by simp [embedW, semiMul]⟩
  | cons o os ih =>
    rcases ih with ⟨hf, hp⟩
    unfold SemiEq; dsimp only [List.cons_append, embedW, semiMul]
    refine ⟨?_, by simp only [semiMul] at hp ⊢; rw [hp]; cases (embedW os).2 <;> cases (embedW v).2 <;> rfl⟩
    unfold F2Eq at hf ⊢
    rw [reduceF2_append_right (nielsenAtom o), reduceF2_sigma, hf, ← reduceF2_sigma,
        ← reduceF2_append_right]
    simp only [semiMul]
    rw [List.append_assoc, sigmaF2Word_append]
    cases (embedW os).2 <;> simp [sigmaF2Word_sigma]

theorem embedW_reduceW_eq (w : List Nat) : SemiEq (embedW w) (embedW (reduceW w)) := by
  have haP : ∀ o : Nat, aPow (o : Int) = List.replicate o .aPos := fun o => by unfold aPow; simp
  have haN : ∀ o : Nat, aPow (-(o : Int)) = List.replicate o .aNeg := fun o => by
    unfold aPow; cases o with | zero => rfl | succ k => rw [if_neg (by omega)]; congr 1
  have hself : ∀ o : Nat, reduceF2 (nielsenAtom o ++ sigmaF2Word (nielsenAtom o)) = [] := fun o => by
    have hs : sigmaF2Word (nielsenAtom o) = aPow (o : Int) ++ [.bPos] ++ aPow (-(o : Int)) := by
      unfold nielsenAtom; rw [← haP, ← haN, sigmaF2Word_append, sigmaF2Word_append, sigmaF2Word_aPow, sigmaF2Word_aPow]; rfl
    have hna : nielsenAtom o = aPow (o : Int) ++ [.bNeg] ++ aPow (-(o : Int)) := by unfold nielsenAtom; rw [haP, haN]
    have hmid : reduceF2 ([F2Lit.bNeg] ++ (aPow (-(o : Int)) ++ aPow (o : Int)) ++ [F2Lit.bPos]) = [] := by
      rw [reduceF2_append_left ([F2Lit.bNeg] ++ (aPow (-(o : Int)) ++ aPow (o : Int))) [F2Lit.bPos],
          reduceF2_append_right [F2Lit.bNeg] (aPow (-(o : Int)) ++ aPow (o : Int)), reduceF2_aPow_add,
          show -(o : Int) + (o : Int) = 0 by omega, show aPow 0 = [] by rfl, List.append_nil,
          ← reduceF2_append_left [F2Lit.bNeg] [F2Lit.bPos]]; rfl
    rw [hs, hna]
    calc reduceF2 (aPow (o : Int) ++ [.bNeg] ++ aPow (-(o : Int)) ++ (aPow (o : Int) ++ [.bPos] ++ aPow (-(o : Int))))
        = reduceF2 ((aPow (o : Int) ++ ([.bNeg] ++ (aPow (-(o : Int)) ++ aPow (o : Int)) ++ [.bPos])) ++ aPow (-(o : Int))) := by
          simp only [List.append_assoc]
      _ = reduceF2 (reduceF2 (aPow (o : Int) ++ ([.bNeg] ++ (aPow (-(o : Int)) ++ aPow (o : Int)) ++ [.bPos])) ++ aPow (-(o : Int))) :=
          reduceF2_append_left _ _
      _ = reduceF2 (reduceF2 (aPow (o : Int) ++ reduceF2 ([.bNeg] ++ (aPow (-(o : Int)) ++ aPow (o : Int)) ++ [.bPos])) ++ aPow (-(o : Int))) := by
          rw [reduceF2_append_right (aPow (o : Int))]
      _ = reduceF2 (reduceF2 (aPow (o : Int)) ++ aPow (-(o : Int))) := by rw [hmid, List.append_nil]
      _ = reduceF2 (aPow (o : Int) ++ aPow (-(o : Int))) := (reduceF2_append_left _ _).symm
      _ = [] := by rw [reduceF2_aPow_add, show (o : Int) + -(o : Int) = 0 by omega]; rfl
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    rcases ih with ⟨hf, hp⟩
    have hcons : SemiEq (embedW (o :: os)) (embedW (o :: reduceW os)) := by
      unfold SemiEq; dsimp only [embedW, semiMul]
      refine ⟨?_, by rw [hp]⟩
      unfold F2Eq at hf ⊢
      rw [reduceF2_append_right (nielsenAtom o), reduceF2_sigma, hf, ← reduceF2_sigma, ← reduceF2_append_right]
    have hstep : SemiEq (embedW (o :: reduceW os)) (embedW (reduceW (o :: os))) := by
      change SemiEq (embedW (o :: reduceW os)) (embedW (redStep wAlpha o (reduceW os)))
      cases hr : reduceW os with
      | nil => exact ⟨rfl, rfl⟩
      | cons y ys =>
        unfold redStep; dsimp only [wAlpha]
        by_cases hoy : o = y
        · rw [if_pos hoy]; subst hoy; unfold SemiEq; dsimp only [embedW, semiMul]
          refine ⟨?_, by cases (embedW ys).2 <;> rfl⟩
          unfold F2Eq
          rw [sigmaF2Word_append, sigmaF2Word_sigma, ← List.append_assoc,
              reduceF2_append_left (nielsenAtom o ++ sigmaF2Word (nielsenAtom o)), hself o, List.nil_append]
        · rw [if_neg hoy]; exact ⟨rfl, rfl⟩
    exact ⟨hcons.1.trans hstep.1, hcons.2.trans hstep.2⟩

private theorem reduceF2_embedW_eq_normal (w : List Nat) (hw : IsWReduced w) :
    reduceF2 (embedW w).1 = normalF2FromW 0 false w := by
  have haP : ∀ o : Nat, aPow (o : Int) = List.replicate o .aPos := fun o => by unfold aPow; simp
  have haN : ∀ o : Nat, aPow (-(o : Int)) = List.replicate o .aNeg := fun o => by
    unfold aPow; cases o with | zero => rfl | succ k => rw [if_neg (by omega)]; congr 1
  have hgen : ∀ (u : List Nat) (curA : Int) (par : Bool),
      IsWReduced u → (∀ o os, u = o :: os → (o : Int) ≠ curA) →
      reduceF2 (aPow (-curA) ++ (if par then sigmaF2Word (embedW u).1 else (embedW u).1)) = normalF2FromW curA par u := by
    intro u; induction u with
    | nil =>
      intro curA par _ _; simp only [embedW, sigmaF2Word, List.map_nil, ite_self, List.append_nil, normalF2FromW]
      have h0 := reduceF2_aPow_add (-curA) 0; simp only [Int.add_zero] at h0; rw [show aPow 0 = [] by rfl, List.append_nil] at h0; exact h0
    | cons o os ih =>
      intro curA par hru hcur
      have hos_red : IsWReduced os := by cases os with | nil => trivial | cons _ _ => exact hru.2
      have hos_ne : ∀ o2 os2, os = o2 :: os2 → (o2 : Int) ≠ (o : Int) := fun o2 os2 heq => by subst heq; have : o ≠ o2 := hru.1; omega
      have hih := ih (o : Int) (!par) hos_red hos_ne
      have hna : nielsenAtom o = aPow (o : Int) ++ [.bNeg] ++ aPow (-(o : Int)) := by unfold nielsenAtom; rw [haP, haN]
      have hsig : sigmaF2Word (nielsenAtom o) = aPow (o : Int) ++ [.bPos] ++ aPow (-(o : Int)) := by
        rw [hna, sigmaF2Word_append, sigmaF2Word_append, sigmaF2Word_aPow, sigmaF2Word_aPow]; rfl
      have hrw : aPow (-curA) ++ (if par then sigmaF2Word (embedW (o :: os)).1 else (embedW (o :: os)).1) =
          (aPow (-curA) ++ aPow (o : Int)) ++
          ((if par then F2Lit.bPos else F2Lit.bNeg) :: (aPow (-(o : Int)) ++ (if !par then sigmaF2Word (embedW os).1 else (embedW os).1))) := by
        cases par with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, embedW, semiMul, hna, List.append_assoc, List.cons_append, List.nil_append]
        | true => simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, embedW, semiMul, sigmaF2Word_append, hsig, sigmaF2Word_sigma, List.append_assoc, List.cons_append, List.nil_append]
      rw [hrw, reduceF2_append_left (aPow (-curA) ++ aPow (o : Int)), reduceF2_aPow_add,
          show -curA + (o : Int) = (o : Int) - curA by omega, reduceF2_append_right (aPow ((o : Int) - curA))]
      have hnr := normalF2FromW_isRed (o : Int) (!par) os hos_red hos_ne
      have hst : reduceF2 ((if par then F2Lit.bPos else F2Lit.bNeg) ::
          (aPow (-(o : Int)) ++ (if !par then sigmaF2Word (embedW os).1 else (embedW os).1))) =
          (if par then F2Lit.bPos else F2Lit.bNeg) :: normalF2FromW (o : Int) (!par) os := by
        change redStep f2Alpha _ (reduceF2 _) = _; rw [hih]
        cases hnf : normalF2FromW (o : Int) (!par) os with
        | nil => rfl
        | cons h r =>
          unfold redStep; dsimp only [f2Alpha]
          rw [if_neg (by rcases hnr.2 h r hnf with rfl | rfl <;> cases par <;> decide)]
      rw [hst]
      exact reduceF2_aPow_cons_b ((o : Int) - curA) (if par then .bPos else .bNeg)
        (by cases par <;> simp) _ hnr.1 (fun h r hhr => by rcases hnr.2 h r hhr with rfl | rfl <;> cases par <;> decide)
  cases w with
  | nil => rfl
  | cons o os =>
    by_cases ho0 : o = 0
    · subst ho0
      have hos_red : IsWReduced os := by cases os with | nil => trivial | cons _ _ => exact hw.2
      have hos_ne : ∀ o2 os2, os = o2 :: os2 → (o2 : Int) ≠ 0 := fun o2 os2 heq => by subst heq; have : 0 ≠ o2 := hw.1; omega
      have hih := hgen os 0 true hos_red hos_ne
      rw [show -(0 : Int) = 0 by rfl, show aPow 0 = [] by rfl, List.nil_append] at hih
      rw [if_pos rfl] at hih
      have hnr := normalF2FromW_isRed 0 true os hos_red hos_ne
      dsimp only [embedW, semiMul, nielsenAtom]
      simp only [List.replicate_zero, List.nil_append, List.append_nil, List.cons_append]
      have hred0 : reduceF2 (.bNeg :: sigmaF2Word (embedW os).1) = redStep f2Alpha .bNeg (reduceF2 (sigmaF2Word (embedW os).1)) := rfl
      have hnorm0 : normalF2FromW 0 false (0 :: os) = .bNeg :: normalF2FromW 0 true os := rfl
      rw [hred0, hih, hnorm0]
      cases hnf : normalF2FromW 0 true os with
      | nil => rfl
      | cons h r => unfold redStep; dsimp only [f2Alpha]; rw [if_neg (by rcases hnr.2 h r hnf with rfl | rfl <;> decide)]
    · have h := hgen (o :: os) 0 false hw (fun o' _ heq => by cases heq; omega)
      rw [show -(0 : Int) = 0 by rfl, show aPow 0 = [] by rfl, List.nil_append] at h; exact h

/-- **FAITHFUL EMBEDDING `W = *_o C_2 ↪ F_2 ⋊ C_2` (`66C` Exact Match!)** -/
theorem theorem_W_embeds_faithfully_F2 (u v : List Nat) :
    (ReflEq u v ↔ SemiEq (embedW u) (embedW v)) ∧
    (u.length % 2 = 1 → v.length % 2 = 1 → (ReflEq u v ↔ F2Eq (embedW u).1 (embedW v).1)) := by
  have hu := embedW_reduceW_eq u; have hv := embedW_reduceW_eq v
  have hiff : ReflEq u v ↔ SemiEq (embedW u) (embedW v) := by
    constructor
    · intro h; unfold ReflEq at h
      exact ⟨hu.1.trans (by rw [h]; exact hv.1.symm), hu.2.trans (by rw [h]; exact hv.2.symm)⟩
    · rintro ⟨hf, _⟩
      have hf' : F2Eq (embedW (reduceW u)).1 (embedW (reduceW v)).1 := hu.1.symm.trans (hf.trans hv.1)
      unfold F2Eq at hf'
      rw [reduceF2_embedW_eq_normal (reduceW u) (reduceWord_isRed wAlpha u),
          reduceF2_embedW_eq_normal (reduceW v) (reduceWord_isRed wAlpha v)] at hf'
      have hdec := congrArg (decodeBPosGo 0) hf'
      rw [decodeBPosGo_normal, decodeBPosGo_normal] at hdec; exact hdec
  refine ⟨hiff, fun hu1 hv1 => ?_⟩
  rw [hiff]; unfold SemiEq
  rw [show (embedW u).2 = true by rw [embedW_parity, hu1]; rfl,
      show (embedW v).2 = true by rw [embedW_parity, hv1]; rfl]; simp

theorem ReflElem.eq_iff_reflEq (a b : ReflElem) : a = b ↔ ReflEq a.word b.word := by
  unfold ReflEq reduceW; rw [reduceWord_of_isRed wAlpha a.word a.isRed, reduceWord_of_isRed wAlpha b.word b.isRed]
  exact ⟨fun h => by rw [h], ReflElem.ext⟩

theorem ReflElem.eq_iff_f2Eq (a b : ReflElem) :
    a = b ↔ F2Eq (embedW a.word).1 (embedW b.word).1 := by
  rw [ReflElem.eq_iff_reflEq]; exact (theorem_W_embeds_faithfully_F2 a.word b.word).2 a.oddLen b.oddLen

/-- Exact `66C` `F2SLP` gate & evaluation matching `CubicAndTopDownLCPOnlineOpNet`. -/
inductive F2Gate where
  | lit (x : F2Lit)
  | cat (u v : Nat)
  | sigma (u : Nat)
  deriving DecidableEq, Repr

abbrev F2SLPStore := List F2Gate

def WFF2SLP (S : F2SLPStore) : Prop :=
  ∀ i : Nat, i < S.length →
    match S.getD i (.lit .aPos) with
    | .lit _ => True | .cat u v => u < i ∧ v < i | .sigma u => u < i

def evalF2SLP (S : F2SLPStore) (i : Nat) : List F2Lit :=
  match S.getD i (.lit .aPos) with
  | .lit x => [x]
  | .cat u v => if _ : u < i ∧ v < i then evalF2SLP S u ++ evalF2SLP S v else []
  | .sigma u => if _ : u < i then sigmaF2Word (evalF2SLP S u) else []
termination_by i

def appendCommConjF2SLP (S : F2SLPStore) (hId lId : Nat) : F2SLPStore × Nat :=
  let n := S.length
  (S ++ [.sigma lId, .cat hId n, .cat (n + 1) hId], n + 2)

private theorem evalF2SLP_append_left (S ext : F2SLPStore) (hS : WFF2SLP S) :
    ∀ i : Nat, i < S.length → evalF2SLP (S ++ ext) i = evalF2SLP S i := fun i =>
  Nat.strongRecOn (motive := fun k => k < S.length → evalF2SLP (S ++ ext) k = evalF2SLP S k) i fun k ih hk => by
    have hwf := hS k hk
    have hget : (S ++ ext).getD k (.lit .aPos) = S.getD k (.lit .aPos) := by
      simp only [List.getD, List.getElem?_append_left hk]
    rw [evalF2SLP, evalF2SLP, hget]
    cases hg : S.getD k (.lit .aPos) with
    | lit _ => rfl
    | cat u v =>
      rw [hg] at hwf; simp only [hwf.1, hwf.2, and_self, ↓reduceDIte]
      rw [ih u hwf.1 (Nat.lt_trans hwf.1 hk), ih v hwf.2 (Nat.lt_trans hwf.2 hk)]
    | sigma u =>
      rw [hg] at hwf; simp only [hwf, ↓reduceDIte]; rw [ih u hwf (Nat.lt_trans hwf hk)]

theorem appendCommConjF2SLP_spec (S : F2SLPStore) (hS : WFF2SLP S) (hId lId : Nat)
    (hh : hId < S.length) (hl : lId < S.length)
    (wh wl : ReflElem) (hwh : F2Eq (evalF2SLP S hId) (embedW wh.word).1)
    (hwl : F2Eq (evalF2SLP S lId) (embedW wl.word).1) :
    let res := appendCommConjF2SLP S hId lId
    WFF2SLP res.1 ∧ res.1.length = S.length + 3 ∧ res.2 < res.1.length ∧
    (∀ j : Nat, j < S.length → evalF2SLP res.1 j = evalF2SLP S j) ∧
    F2Eq (evalF2SLP res.1 res.2) (embedW (wh.conj wl).word).1 := by
  let ext : F2SLPStore := [.sigma lId, .cat hId S.length, .cat (S.length + 1) hId]
  have hlen : (S ++ ext).length = S.length + 3 := by simp [ext]
  have hgetK : ∀ k, (S ++ ext).getD (S.length + k) (.lit .aPos) = ext.getD k (.lit .aPos) := fun k => by
    simp [List.getD, List.getElem?_append_right (Nat.le_add_right S.length k)]
  have hwf_new : WFF2SLP (S ++ ext) := fun i hi => by
    by_cases hlt : i < S.length
    · simp only [List.getD, List.getElem?_append_left hlt]; exact hS i hlt
    · have hi3 : i = S.length ∨ i = S.length + 1 ∨ i = S.length + 2 := by rw [hlen] at hi; omega
      rcases hi3 with rfl | rfl | rfl
      · have h0 := hgetK 0; simp only [Nat.add_zero] at h0; rw [h0]; simpa [ext] using hl
      · rw [hgetK 1]; simp only [ext, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; exact ⟨by omega, by omega⟩
      · rw [hgetK 2]; simp only [ext, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; exact ⟨by omega, by omega⟩
  have hpres := evalF2SLP_append_left S ext hS
  have he0 : evalF2SLP (S ++ ext) S.length = sigmaF2Word (evalF2SLP S lId) := by
    rw [evalF2SLP]; have h0 := hgetK 0; simp only [Nat.add_zero] at h0; rw [h0]; simp [ext, hl, hpres lId hl]
  have he1 : evalF2SLP (S ++ ext) (S.length + 1) = evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId) := by
    rw [evalF2SLP, hgetK 1]; simp [ext, show hId < S.length + 1 by omega, hpres hId hh, he0]
  have he2 : evalF2SLP (S ++ ext) (S.length + 2) =
             evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId) ++ evalF2SLP S hId := by
    rw [evalF2SLP, hgetK 2]; simp [ext, show hId < S.length + 2 by omega, hpres hId hh, he1]
  refine ⟨hwf_new, hlen, by simp only [appendCommConjF2SLP, List.length_append, List.length_cons, List.length_nil]; omega, hpres, ?_⟩
  change F2Eq (evalF2SLP (S ++ ext) (S.length + 2)) (embedW (reflConj wh.word wl.word)).1
  rw [he2]
  have hred_eq := embedW_reduceW_eq (wh.word ++ wl.word ++ wh.word)
  have hmul1 := embedW_append (wh.word ++ wl.word) wh.word
  have hmul2 := embedW_append wh.word wl.word
  have hp_h : (embedW wh.word).2 = true := by rw [embedW_parity, wh.oddLen]; rfl
  have hp_hl : (embedW (wh.word ++ wl.word)).2 = false := by
    rw [embedW_parity, List.length_append, show (wh.word.length + wl.word.length) % 2 = 0 by have := wh.oddLen; have := wl.oddLen; omega]; rfl
  have hsem1 : F2Eq (embedW (wh.word ++ wl.word)).1 ((embedW wh.word).1 ++ sigmaF2Word (embedW wl.word).1) := by
    have := hmul2.1; simp only [semiMul, hp_h] at this; exact this
  have hsem2 : F2Eq (embedW (wh.word ++ wl.word ++ wh.word)).1 ((embedW (wh.word ++ wl.word)).1 ++ (embedW wh.word).1) := by
    have := hmul1.1; simp only [semiMul, hp_hl] at this; exact this
  unfold F2Eq at hwh hwl hsem1 hsem2 hred_eq ⊢
  unfold reflConj
  calc reduceF2 (evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId) ++ evalF2SLP S hId)
      = reduceF2 (reduceF2 (evalF2SLP S hId ++ sigmaF2Word (evalF2SLP S lId)) ++ reduceF2 (evalF2SLP S hId)) :=
        reduceF2_append_both _ _
    _ = reduceF2 (reduceF2 (reduceF2 (evalF2SLP S hId) ++ reduceF2 (sigmaF2Word (evalF2SLP S lId))) ++ reduceF2 (embedW wh.word).1) := by
        rw [reduceF2_append_both (evalF2SLP S hId), hwh]
    _ = reduceF2 (reduceF2 (reduceF2 (embedW wh.word).1 ++ sigmaF2Word (reduceF2 (embedW wl.word).1)) ++ reduceF2 (embedW wh.word).1) := by
        rw [hwh, reduceF2_sigma, hwl]
    _ = reduceF2 (reduceF2 ((embedW wh.word).1 ++ sigmaF2Word (embedW wl.word).1) ++ reduceF2 (embedW wh.word).1) := by
        rw [← reduceF2_sigma, ← reduceF2_append_both (embedW wh.word).1]
    _ = reduceF2 (reduceF2 (embedW (wh.word ++ wl.word)).1 ++ reduceF2 (embedW wh.word).1) := by rw [← hsem1]
    _ = reduceF2 ((embedW (wh.word ++ wl.word)).1 ++ (embedW wh.word).1) := (reduceF2_append_both _ _).symm
    _ = reduceF2 (embedW (wh.word ++ wl.word ++ wh.word)).1 := hsem2.symm
    _ = reduceF2 (embedW (reduceW (wh.word ++ wl.word ++ wh.word))).1 := hred_eq.1

/-! ### Part 2.5: Unified `KeySystem` & Constructive Instances (`fg2KeySystem` & `reflWKeySystem`) -/

structure KeySystem where
  K        : Type
  dummy    : K
  conj     : K → Bool → K → K
  Indep    : List K → Prop
  InSubgen : List K → K → Prop
  PairGood : K → K → Prop
  conj_self_distrib : ∀ h i a j b, conj h i (conj a j b) = conj (conj h i a) j (conj h i b)
  inSubgen_mem : ∀ B k, k ∈ B → InSubgen B k
  inSubgen_conj : ∀ B h i l, InSubgen B h → InSubgen B l → InSubgen B (conj h i l)
  conj_preserves_good : ∀ h i a b, PairGood a b → PairGood (conj h i a) (conj h i b)
  conj_reflects_good : ∀ h i a b, PairGood (conj h i a) (conj h i b) → PairGood a b
  pairGood_symm : ∀ a b, PairGood a b → PairGood b a
  boundary_good : ∀ E h B l, Indep (E ++ [h] ++ B) → InSubgen B l → PairGood h l
  virtual_indep : ∀ E h B, Indep (E ++ [h] ++ B) → Indep (E ++ B.map (conj h false) ++ B.map (conj h true))
  indep_sublist : ∀ (xs ys : List K),
    (∃ f : Nat → Nat, (∀ i, i < ys.length → f i < xs.length) ∧
      (∀ i j, i < ys.length → j < ys.length → f i = f j → i = j) ∧
      (∀ i, i < ys.length → xs.getD (f i) dummy = ys.getD i dummy)) →
    Indep xs → Indep ys

abbrev FG2Key (α : Type) := List (FGLit α) × List (FGLit α)
def fg2Flatten {α : Type} (xs : List (FG2Key α)) : List (List (FGLit α)) := xs.flatMap fun p => [p.1, p.2]

inductive FG2InSubgen {α : Type} [DecidableEq α] (B : List (FG2Key α)) : FG2Key α → Prop where
  | conjBy (gWord : List (FGLit Nat)) (hg : ∀ l ∈ gWord, l.1 < (fg2Flatten B).length) (i : Nat) (hi : i < B.length)
      (k : FG2Key α)
      (hk1 : fgReduce k.1 = fgConj (fgEvalGens (fg2Flatten B) gWord) (B.getD i ([], [])).1)
      (hk2 : fgReduce k.2 = fgConj (fgEvalGens (fg2Flatten B) gWord) (B.getD i ([], [])).2) :
      FG2InSubgen B k

private theorem fg2Flatten_len {α : Type} (xs : List (FG2Key α)) : (fg2Flatten xs).length = 2 * xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [fg2Flatten, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

private theorem fg2Flatten_getD {α : Type} : ∀ (xs : List (FG2Key α)) (i : Nat), i < xs.length →
    (fg2Flatten xs).getD (2 * i) [] = (xs.getD i ([], [])).1 ∧
    (fg2Flatten xs).getD (2 * i + 1) [] = (xs.getD i ([], [])).2
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | _ :: rest, k + 1, hi => by
    have hk : k < rest.length := by simp at hi; omega
    have ih := fg2Flatten_getD rest k hk
    have h1 : 2 * (k + 1) = (2 * k) + 2 := by omega
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    simp only [fg2Flatten, List.flatMap_cons, List.cons_append, List.nil_append, h1]
    simpa using ih

private theorem fg2_eval_eq_reduce {α : Type} [DecidableEq α] (a b c d : List (FGLit α)) (w : List (FGLit Nat))
    (hbd : ∀ l ∈ w, l.1 < 4) :
    fgEvalGens [a, b, c, d] w = fgEvalGens [fgReduce a, fgReduce b, fgReduce c, fgReduce d] w := by
  unfold fgEvalGens evalHom; induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    conv => lhs; rw [reduceWord_append_both (fgAlpha α)]
    conv => rhs; rw [reduceWord_append_both (fgAlpha α)]
    rw [ih (fun z hz => hbd z (List.mem_cons_of_mem x hz))]
    congr 1; congr 1
    rcases x with ⟨xi, xb⟩
    have hx4 : xi = 0 ∨ xi = 1 ∨ xi = 2 ∨ xi = 3 := by have := hbd (xi, xb) List.mem_cons_self; dsimp only at this; omega
    rcases hx4 with rfl | rfl | rfl | rfl
    all_goals cases xb
    · simp [fgGenMap, reduceWord_idem, reduceWord_inv]
    · simp [fgGenMap, reduceWord_idem]
    · simp [fgGenMap, reduceWord_idem, reduceWord_inv]
    · simp [fgGenMap, reduceWord_idem]
    · simp [fgGenMap, reduceWord_idem, reduceWord_inv]
    · simp [fgGenMap, reduceWord_idem]
    · simp [fgGenMap, reduceWord_idem, reduceWord_inv]
    · simp [fgGenMap, reduceWord_idem]

private theorem fg2Flatten_append {α : Type} (xs ys : List (FG2Key α)) :
    fg2Flatten (xs ++ ys) = fg2Flatten xs ++ fg2Flatten ys := List.flatMap_append

private theorem fgConj_comp_assoc {α : Type} [DecidableEq α] (g h x : List (FGLit α)) :
    fgConj g (fgConj h x) = fgConj (fgReduce (g ++ h)) x := by
  unfold fgConj conjWord fgReduce
  have hL : reduceWord (fgAlpha α) (g ++ reduceWord (fgAlpha α) (h ++ x ++ invWord (fgAlpha α) h) ++ invWord (fgAlpha α) g) =
            reduceWord (fgAlpha α) (g ++ h ++ x ++ invWord (fgAlpha α) h ++ invWord (fgAlpha α) g) := by
    rw [reduceWord_append_left (fgAlpha α) (g ++ reduceWord (fgAlpha α) _),
        ← reduceWord_append_right (fgAlpha α) g, ← reduceWord_append_left (fgAlpha α)]
    simp only [List.append_assoc]
  have hR : reduceWord (fgAlpha α) (reduceWord (fgAlpha α) (g ++ h) ++ x ++ invWord (fgAlpha α) (reduceWord (fgAlpha α) (g ++ h))) =
            reduceWord (fgAlpha α) (g ++ h ++ x ++ invWord (fgAlpha α) h ++ invWord (fgAlpha α) g) := by
    rw [reduceWord_append_left (fgAlpha α) (reduceWord (fgAlpha α) (g ++ h) ++ x),
        ← reduceWord_append_left (fgAlpha α) (g ++ h), ← reduceWord_append_left (fgAlpha α),
        reduceWord_append_right (fgAlpha α) (g ++ h ++ x),
        ← reduceWord_inv, reduceWord_idem, ← reduceWord_append_right (fgAlpha α),
        invWord_append]
    simp only [List.append_assoc]
  exact hL.trans hR.symm

/-- **Constructive Instance 1: 2-Socket Free Group `KeySystem` (`Proof.md` §1–§5)**! -/
def fg2KeySystem (α : Type) [DecidableEq α] : KeySystem where
  K := FG2Key α
  dummy := ([], [])
  conj h i l := let g := if i then h.2 else h.1; (fgConj g l.1, fgConj g l.2)
  Indep xs := FreeIndep (fg2Flatten xs)
  InSubgen B l := FG2InSubgen B l
  PairGood a b := FreeIndep [a.1, a.2, b.1, b.2]
  conj_self_distrib h i a j b := by
    cases i <;> cases j <;> exact Prod.ext (conjWord_self_distrib _ _ _ _) (conjWord_self_distrib _ _ _ _)
  inSubgen_mem B k hk := by
    have hex : ∃ i, i < B.length ∧ B.getD i ([], []) = k := by
      induction B with
      | nil => exact False.elim (List.not_mem_nil hk)
      | cons x xs ih =>
        rcases List.mem_cons.mp hk with rfl | hxs
        · exact ⟨0, by simp, rfl⟩
        · rcases ih hxs with ⟨i, hi, heq⟩; exact ⟨i + 1, by simp; omega, by simpa [List.getD] using heq⟩
    rcases hex with ⟨i, hi, heq⟩
    refine FG2InSubgen.conjBy [] (fun _ h => False.elim (List.not_mem_nil h)) i hi k ?_ ?_ <;>
    · simp only [fgEvalGens, evalHom, List.flatMap_nil, reduceWord, fgConj, conjWord, invWord,
        List.map_nil, List.reverse_nil, List.nil_append, List.append_nil, heq]
  inSubgen_conj B h i l hh hl := by
    cases hh with
    | conjBy gh hgh ih hih _ hhk1 hhk2 =>
      cases hl with
      | conjBy gl hgl il hil _ hlk1 hlk2 =>
        have hgb := fg2Flatten_getD B ih hih
        let idx := if i then 2 * ih + 1 else 2 * ih
        let wH := gh ++ [(idx, true)] ++ fgInv gh
        have hwH_bd : ∀ x ∈ wH, x.1 < (fg2Flatten B).length := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · rcases List.mem_append.mp h1 with hg | hi'
            · exact hgh x hg
            · rcases List.mem_cons.mp hi' with rfl | hn
              · rw [fg2Flatten_len]; change idx < 2 * B.length; dsimp only [idx]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
              · exact False.elim (List.not_mem_nil hn)
          · unfold fgInv invWord at h2; rw [List.mem_reverse] at h2
            rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩; exact hgh y hy
        have hwH_ev : fgEvalGens (fg2Flatten B) wH = fgReduce (if i then h.2 else h.1) := by
          dsimp only [wH]
          rw [fgEvalGens_append, fgEvalGens_append,
              show fgEvalGens (fg2Flatten B) (fgInv gh) = fgInv (fgEvalGens (fg2Flatten B) gh) from
                evalHom_inv (fgAlpha α) (fgAlpha Nat) _ (fgGenMap_inv (fg2Flatten B)) _]
          have hm : fgEvalGens (fg2Flatten B) [(idx, true)] = fgReduce (if i then (B.getD ih ([], [])).2 else (B.getD ih ([], [])).1) := by
            unfold fgEvalGens evalHom fgGenMap; dsimp only [idx]
            cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, hgb.1, hgb.2]
          unfold fgReduce fgInv; rw [hm]
          rw [← reduceWord_append_right (fgAlpha α) (fgEvalGens _ gh), ← reduceWord_append_left]
          cases i with | false => exact hhk1.symm | true => exact hhk2.symm
        have hstep : ∀ x y : List (FGLit α),
            fgReduce x = fgConj (fgEvalGens (fg2Flatten B) gl) y →
            fgReduce (fgConj (if i then h.2 else h.1) x) =
            fgConj (fgEvalGens (fg2Flatten B) (wH ++ gl)) y := fun x y hxy => by
          rw [fgEvalGens_append, hwH_ev]
          have hred_conj : fgReduce (fgConj (if i then h.2 else h.1) x) = fgConj (if i then h.2 else h.1) x :=
            reduceWord_idem (fgAlpha α) _
          have hx1 : fgConj (if i then h.2 else h.1) x = fgConj (if i then h.2 else h.1) (fgReduce x) := by
            unfold fgConj conjWord fgReduce
            rw [reduceWord_append_left (fgAlpha α) ((if i then h.2 else h.1) ++ x),
                reduceWord_append_right (fgAlpha α) (if i then h.2 else h.1) x,
                ← reduceWord_append_left (fgAlpha α)]
          have hg1 : fgReduce (fgReduce (if i then h.2 else h.1) ++ fgEvalGens (fg2Flatten B) gl) =
                     fgReduce ((if i then h.2 else h.1) ++ fgEvalGens (fg2Flatten B) gl) :=
            (reduceWord_append_left (fgAlpha α) _ _).symm
          rw [hred_conj, hx1, hxy, fgConj_comp_assoc, hg1]
        exact FG2InSubgen.conjBy (wH ++ gl) (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2; exact hwH_bd x h1; exact hgl x h2) il hil _
          (hstep l.1 _ hlk1) (hstep l.2 _ hlk2)
  conj_preserves_good h i a b hab := freeIndep_conjList (if i then h.2 else h.1) [a.1, a.2, b.1, b.2] hab
  conj_reflects_good h i a b hab := by
    let g := if i then h.2 else h.1
    have hinv := freeIndep_conjList (fgInv g) [fgConj g a.1, fgConj g a.2, fgConj g b.1, fgConj g b.2] hab
    simp only [conjList, List.map_cons, List.map_nil, fgConj, conjWord_cancel_inv] at hinv
    intro w hw hred hbd
    rw [fg2_eval_eq_reduce a.1 a.2 b.1 b.2 w hbd]; exact hinv w hw hred hbd
  pairGood_symm a b hab :=
    freeIndep_of_inj_map (xs := [a.1, a.2, b.1, b.2]) (ys := [b.1, b.2, a.1, a.2])
      (fun k => if k < 2 then k + 2 else k - 2)
      (fun k hk => by simp only [List.length_cons, List.length_nil] at hk ⊢; split <;> omega)
      (fun i j hi hj heq => by
        simp only [List.length_cons, List.length_nil] at hi hj; dsimp only at heq
        by_cases h1 : i < 2 <;> by_cases h2 : j < 2 <;> simp [h1, h2] at heq <;> omega)
      (fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk
        have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk4 with rfl | rfl | rfl | rfl <;> rfl)
      hab
  boundary_good E h B l hInd hl := by
    have hflat : fg2Flatten (E ++ [h] ++ B) = fg2Flatten E ++ [h.1, h.2] ++ fg2Flatten B := by
      simp only [fg2Flatten, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hflat] at hInd
    cases hl with
    | conjBy gWord hg i hi _ hk1 hk2 =>
      have hgb := fg2Flatten_getD B i hi
      have hres := boundary_comm_fg_rank4_good (fg2Flatten E) h.1 h.2 (fg2Flatten B) hInd
        gWord hg (2 * i) (2 * i + 1) (by rw [fg2Flatten_len]; omega) (by rw [fg2Flatten_len]; omega) (by omega)
      dsimp only at hres
      rw [hgb.1, hgb.2, ← hk1, ← hk2] at hres
      intro w hw hred hbd
      rw [fg2_eval_eq_reduce h.1 h.2 l.1 l.2 w hbd]
      have hres' := hres w hw hred hbd
      rw [fg2_eval_eq_reduce h.1 h.2 (fgReduce l.1) (fgReduce l.2) w hbd] at hres'
      simpa only [reduceWord_idem] using hres'
  virtual_indep E h B hInd := by
    have h1 : fg2Flatten (E ++ [h] ++ B) = fg2Flatten E ++ [h.1, h.2] ++ fg2Flatten B := by
      rw [fg2Flatten_append, fg2Flatten_append]; rfl
    have hmc : ∀ g (xs : List (FG2Key α)), fg2Flatten (xs.map fun p => (fgConj g p.1, fgConj g p.2)) = conjList g (fg2Flatten xs) := by
      intro g xs; induction xs with | nil => rfl | cons p ps ih => simp only [fg2Flatten, conjList, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]; exact congrArg (fun t => fgConj g p.1 :: fgConj g p.2 :: t) ih
    have h2 : fg2Flatten (E ++ B.map (fun l => (fgConj h.1 l.1, fgConj h.1 l.2)) ++
                          B.map (fun l => (fgConj h.2 l.1, fgConj h.2 l.2))) =
              fg2Flatten E ++ conjList h.1 (fg2Flatten B) ++ conjList h.2 (fg2Flatten B) := by
      rw [fg2Flatten_append, fg2Flatten_append, hmc, hmc]
    change FreeIndep (fg2Flatten (E ++ B.map (fun l => (fgConj h.1 l.1, fgConj h.1 l.2)) ++
                                  B.map (fun l => (fgConj h.2 l.1, fgConj h.2 l.2))))
    rw [h1] at hInd; rw [h2]
    exact theorem_free_group_conjugation_independence (fg2Flatten E) h.1 h.2 (fg2Flatten B) hInd
  indep_sublist xs ys hmap hInd := by
    rcases hmap with ⟨f, hflt, hfinj, hfeq⟩
    refine freeIndep_of_inj_map (xs := fg2Flatten xs) (ys := fg2Flatten ys) (fun k => 2 * f (k / 2) + (k % 2))
      (fun k hk => by rw [fg2Flatten_len] at hk ⊢; have := hflt (k / 2) (by omega); dsimp only; omega)
      (fun a b ha hb heq => by
        rw [fg2Flatten_len] at ha hb; dsimp only at heq
        have := hfinj (a / 2) (b / 2) (by omega) (by omega) (by omega); omega)
      (fun k hk => by
        rw [fg2Flatten_len] at hk
        have hq : k / 2 < ys.length := by omega
        have hgx := fg2Flatten_getD xs (f (k / 2)) (hflt _ hq)
        have hgy := fg2Flatten_getD ys (k / 2) hq
        have he := hfeq (k / 2) hq
        dsimp only
        by_cases hm : k % 2 = 0
        · rw [hm, Nat.add_zero, hgx.1, he]
          conv => rhs; rw [show k = 2 * (k / 2) by omega]
          exact hgy.1.symm
        · have hm1 : k % 2 = 1 := by omega
          rw [hm1, hgx.2, he]
          conv => rhs; rw [show k = 2 * (k / 2) + 1 by omega]
          exact hgy.2.symm)
      hInd

inductive ReflInSubgen (B : List ReflElem) : ReflElem → Prop where
  | conjBy (gWord : List Nat) (hg : ∀ k ∈ gWord, k < B.length) (i : Nat) (hi : i < B.length)
      (r : ReflElem)
      (hr : r.word = reduceW (evalWGens B gWord ++ (B.getD i (ReflElem.gen 0)).word ++ evalWGens B gWord.reverse)) :
      ReflInSubgen B r

/-- **Constructive Instance 2: Single-Reflection Free Product `W = *_o C_2` `KeySystem` (`Order.md` §1 & `66C`)**! -/
def reflWKeySystem : KeySystem where
  K := ReflElem
  dummy := ReflElem.gen 0
  conj h i l := if i then h.conj l else l
  Indep xs := WFreeIndep xs
  InSubgen B l := ReflInSubgen B l
  PairGood a b := WFreeIndep [a, b]
  conj_self_distrib h i a j b := by
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · exact ReflElem.conj_self_distrib h a b
  inSubgen_mem B k hk := by
    have hex : ∃ i, i < B.length ∧ B.getD i (ReflElem.gen 0) = k := by
      induction B with
      | nil => exact False.elim (List.not_mem_nil hk)
      | cons x xs ih =>
        rcases List.mem_cons.mp hk with rfl | hxs
        · exact ⟨0, by simp, rfl⟩
        · rcases ih hxs with ⟨i, hi, heq⟩; exact ⟨i + 1, by simp; omega, by simpa [List.getD] using heq⟩
    rcases hex with ⟨i, hi, heq⟩
    refine ReflInSubgen.conjBy [] (fun _ h => False.elim (List.not_mem_nil h)) i hi k ?_
    simp only [evalWGens, evalHom, List.flatMap_nil, List.reverse_nil, reduceW, reduceWord,
      List.nil_append, List.append_nil, heq]
    exact (reduceWord_of_isRed wAlpha k.word k.isRed).symm
  inSubgen_conj B h i l hh hl := by
    cases i with
    | false => exact hl
    | true =>
      cases hh with
      | conjBy gh hgh ih hih _ hhw =>
        cases hl with
        | conjBy gl hgl il hil _ hlw =>
          let wH := gh ++ [ih] ++ gh.reverse
          have hwH_bd : ∀ k ∈ wH, k < B.length := fun k hk => by
            rcases List.mem_append.mp hk with h1 | h2
            · rcases List.mem_append.mp h1 with hg | hi'
              · exact hgh k hg
              · rcases List.mem_cons.mp hi' with rfl | hn; exact hih; exact False.elim (List.not_mem_nil hn)
            · rw [List.mem_reverse] at h2; exact hgh k h2
          have hwH_rev : wH.reverse = wH := by simp [wH, List.reverse_append, List.append_assoc]
          have hwH_ev : evalWGens B wH = h.word := by
            dsimp only [wH]; rw [evalWGens_append, evalWGens_append, hhw]
            have h1 : evalWGens B [ih] = (B.getD ih (ReflElem.gen 0)).word := by
              unfold evalWGens evalHom; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              exact reduceWord_of_isRed wAlpha _ (B.getD ih (ReflElem.gen 0)).isRed
            unfold reduceW; rw [h1, ← reduceWord_append_left wAlpha (evalWGens B gh ++ _)]
          refine ReflInSubgen.conjBy (wH ++ gl) (fun k hk => by
            rcases List.mem_append.mp hk with h1 | h2; exact hwH_bd k h1; exact hgl k h2) il hil (h.conj l) ?_
          change reduceWord wAlpha (h.word ++ l.word ++ h.word) =
                 reduceWord wAlpha (evalWGens B (wH ++ gl) ++ (B.getD il (ReflElem.gen 0)).word ++ evalWGens B (wH ++ gl).reverse)
          rw [List.reverse_append, hwH_rev, evalWGens_append B wH gl, evalWGens_append B gl.reverse wH, hwH_ev, hlw]
          unfold reduceW
          have hL : reduceWord wAlpha (h.word ++ reduceWord wAlpha (evalWGens B gl ++ (B.getD il (ReflElem.gen 0)).word ++ evalWGens B gl.reverse) ++ h.word) =
                    reduceWord wAlpha (h.word ++ evalWGens B gl ++ (B.getD il (ReflElem.gen 0)).word ++ evalWGens B gl.reverse ++ h.word) := by
            rw [reduceWord_append_left wAlpha (h.word ++ reduceWord wAlpha _),
                ← reduceWord_append_right wAlpha h.word, ← reduceWord_append_left wAlpha]
            simp only [List.append_assoc]
          have hR : reduceWord wAlpha (reduceWord wAlpha (h.word ++ evalWGens B gl) ++ (B.getD il (ReflElem.gen 0)).word ++ reduceWord wAlpha (evalWGens B gl.reverse ++ h.word)) =
                    reduceWord wAlpha (h.word ++ evalWGens B gl ++ (B.getD il (ReflElem.gen 0)).word ++ evalWGens B gl.reverse ++ h.word) :=
            calc reduceWord wAlpha (reduceWord wAlpha (h.word ++ evalWGens B gl) ++ (B.getD il (ReflElem.gen 0)).word ++ reduceWord wAlpha (evalWGens B gl.reverse ++ h.word))
                = reduceWord wAlpha (reduceWord wAlpha (reduceWord wAlpha (h.word ++ evalWGens B gl) ++ (B.getD il (ReflElem.gen 0)).word) ++ reduceWord wAlpha (evalWGens B gl.reverse ++ h.word)) :=
                  reduceWord_append_left wAlpha _ _
              _ = reduceWord wAlpha (reduceWord wAlpha (h.word ++ evalWGens B gl ++ (B.getD il (ReflElem.gen 0)).word) ++ reduceWord wAlpha (evalWGens B gl.reverse ++ h.word)) := by
                  rw [← reduceWord_append_left wAlpha (h.word ++ evalWGens B gl)]
              _ = reduceWord wAlpha ((h.word ++ evalWGens B gl ++ (B.getD il (ReflElem.gen 0)).word) ++ (evalWGens B gl.reverse ++ h.word)) :=
                  (reduceWord_append_both wAlpha _ _).symm
              _ = reduceWord wAlpha (h.word ++ evalWGens B gl ++ (B.getD il (ReflElem.gen 0)).word ++ evalWGens B gl.reverse ++ h.word) := by
                  simp only [List.append_assoc]
          exact hL.trans hR.symm
  conj_preserves_good h i a b hab := by
    cases i with | false => exact hab | true => exact wFreeIndep_conj h [a, b] hab
  conj_reflects_good h i a b hab := by
    cases i with
    | false => exact hab
    | true =>
      have hres := wFreeIndep_conj h [h.conj a, h.conj b] hab
      simpa [ReflElem.conj_invol] using hres
  pairGood_symm a b hab := by
    intro w hw hred hbd
    let f : Nat → Nat := fun i => if i = 0 then 1 else 0
    have hred' : IsWReduced (w.map f) := by
      have haux : ∀ u : List Nat, IsWReduced u → (∀ i ∈ u, i < 2) → IsWReduced (u.map f) := by
        intro u; induction u with
        | nil => intros; trivial
        | cons x tl ih =>
          intro hr hb; cases tl with
          | nil => trivial
          | cons y ys =>
            refine ⟨fun heq => hr.1 ?_, ih hr.2 fun z hz => hb z (List.mem_cons_of_mem x hz)⟩
            have hx := hb x List.mem_cons_self; have hy := hb y (List.mem_cons_of_mem x List.mem_cons_self)
            change f x = f y at heq; unfold f at heq
            by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> simp [h1, h2] at heq <;> change x = y <;> omega
      exact haux w hred hbd
    have hev : ∀ u : List Nat, (∀ i ∈ u, i < 2) → evalWGens [b, a] u = evalWGens [a, b] (u.map f) := by
      intro u; induction u with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hu
        have hx : x = 0 ∨ x = 1 := by have := hu x List.mem_cons_self; omega
        have hg : ([b, a]).getD x (ReflElem.gen 0) = ([a, b]).getD (f x) (ReflElem.gen 0) := by
          rcases hx with rfl | rfl <;> rfl
        unfold evalWGens evalHom at *
        simp only [List.map_cons, List.flatMap_cons, hg]
        rw [reduceWord_append_right wAlpha, ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
    rw [hev w hbd]
    exact hab (w.map f) (fun hc => hw (List.map_eq_nil_iff.mp hc)) hred' (fun i hi => by
      rcases List.mem_map.mp hi with ⟨x, _, rfl⟩; unfold f; split <;> simp)
  boundary_good E h B l hInd hl := by
    cases hl with | conjBy gWord hg i hi _ hr => exact boundary_comm_refl_good E h B hInd gWord hg i hi l hr
  virtual_indep E h B hInd := by
    change WFreeIndep (E ++ B.map (fun l => l) ++ B.map h.conj)
    rw [List.map_id' B]
    exact theorem_free_refl_conjugation_independence E h B hInd
  indep_sublist xs ys hmap hInd := by
    rcases hmap with ⟨f, hflt, hfinj, hfeq⟩
    intro w hw hred hbd
    let w' := w.map f
    have hred' : IsWReduced w' := by
      have haux : ∀ u : List Nat, IsWReduced u → (∀ i ∈ u, i < ys.length) → IsWReduced (u.map f) := by
        intro u; induction u with
        | nil => intros; trivial
        | cons a tl ih =>
          intro hr hb; cases tl with
          | nil => trivial
          | cons b bs =>
            exact ⟨fun heq => hr.1 (hfinj a b (hb a List.mem_cons_self) (hb b (List.mem_cons_of_mem a List.mem_cons_self)) heq),
              ih hr.2 fun z hz => hb z (List.mem_cons_of_mem a hz)⟩
      exact haux w hred hbd
    have hev : ∀ u : List Nat, (∀ i ∈ u, i < ys.length) → evalWGens ys u = evalWGens xs (u.map f) := by
      intro u; induction u with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro hu
        unfold evalWGens evalHom at *
        simp only [List.map_cons, List.flatMap_cons, hfeq x (hu x List.mem_cons_self)]
        rw [reduceWord_append_right wAlpha, ih (fun z hz => hu z (List.mem_cons_of_mem x hz)), ← reduceWord_append_right]
    rw [hev w hbd]
    exact hInd w' (fun hc => hw (List.map_eq_nil_iff.mp hc)) hred' (fun i hi => by
      rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩; exact hflt x (hbd x hx))

/-! =========================================================================
    SECTION 3: `CostNet Id K`, TWO-SIDED SOCKET CONTRACTION & 5 CORE RULES
    ========================================================================= -/

/-- Node tags of the interaction net (`λ`, `@`, `+`-fan, `-`-fan). -/
inductive Tag where
  | lam | app | dupPos | dupNeg
  deriving DecidableEq, Repr

def Tag.isFan : Tag → Bool
  | .dupPos | .dupNeg => true
  | .lam | .app => false

def Tag.isOrd : Tag → Bool
  | .lam | .app => true
  | .dupPos | .dupNeg => false

/-- Three slots of an interaction-net cell (`p0` principal, `p1`/`p2` aux). -/
inductive Slot where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

/-- Ports of a `CostNet`: cell ports, static endcaps (seals), and two-sided contraction sockets. -/
inductive Port (Id : Type) where
  | node (id : Id) (slot : Slot)
  | endcap (sid : Nat)
  | sock (sid : Nat) (patchSide : Bool)
  deriving DecidableEq, Repr

/-- Directed half-edge carrying transport homeomorphism `w : PosHomeo` and wire `cost : Nat`. -/
structure HalfEdge (Id : Type) where
  dst  : Port Id
  w    : PosHomeo
  cost : Nat

theorem HalfEdge.ext {Id : Type} {a b : HalfEdge Id}
    (hd : a.dst = b.dst) (hw : a.w = b.w) (hc : a.cost = b.cost) : a = b := by
  cases a; cases b; cases hd; cases hw; cases hc; rfl

private theorem halfEdge_some_dst_eq {Id : Type} {a b : HalfEdge Id}
    (h : some a = some b) : a.dst = b.dst :=
  Option.some.inj (congrArg (Option.map HalfEdge.dst) h)

/-- Cell data parameterized by key space `K` (`FG2Key` or `ReflElem`) and `66C` fan origin. -/
structure CNode (K : Type) where
  tag    : Tag
  fanPt  : PosRat
  key    : K
  origin : Nat

/-- Weighted cost-tracked interaction net over node identifiers `Id` and key space `K`. -/
structure CostNet (Id K : Type) where
  nodes : Id → Option (CNode K)
  mate  : Port Id → Option (HalfEdge Id)

theorem CostNet.ext {Id K : Type} {N1 N2 : CostNet Id K}
    (hn : N1.nodes = N2.nodes) (hm : N1.mate = N2.mate) : N1 = N2 := by
  cases N1; cases N2; cases hn; cases hm; rfl

/-- Four pairwise-distinct fresh node identifiers for 4-node interaction rules (`LN`, `PA`, `COMM`). -/
structure Fresh4 (Id : Type) where
  n0 : Id
  n1 : Id
  n2 : Id
  n3 : Id
  h01 : n0 ≠ n1
  h02 : n0 ≠ n2
  h03 : n0 ≠ n3
  h12 : n1 ≠ n2
  h13 : n1 ≠ n3
  h23 : n2 ≠ n3

def Fresh4.disjointFrom {Id K : Type} (fr : Fresh4 Id) (N : CostNet Id K) : Prop :=
  N.nodes fr.n0 = none ∧ N.nodes fr.n1 = none ∧ N.nodes fr.n2 = none ∧ N.nodes fr.n3 = none

def Fresh4.notMem {Id : Type} (fr : Fresh4 Id) (i : Id) : Prop :=
  i ≠ fr.n0 ∧ i ≠ fr.n1 ∧ i ≠ fr.n2 ∧ i ≠ fr.n3

/-- Symmetry invariant of `mate` maps: every half-edge has an exact inverse partner and no self-loops. -/
def MateSym {Id : Type} (M : Port Id → Option (HalfEdge Id)) : Prop :=
  ∀ p e, M p = some e → p ≠ e.dst ∧ M e.dst = some ⟨p, e.w.inv, e.cost⟩

/-- A settled net has no live contraction sockets. -/
def NoSocks {Id : Type} (M : Port Id → Option (HalfEdge Id)) : Prop :=
  ∀ sid b, M (.sock sid b) = none

/-- Well-formedness of a settled `CostNet`: symmetric `mate`, no sockets, and every mated node port exists. -/
def NetWF {Id K : Type} (N : CostNet Id K) : Prop :=
  MateSym N.mate ∧ NoSocks N.mate ∧
  (∀ p e, N.mate p = some e → match p with | .node i _ => (N.nodes i).isSome = true | _ => True)

/-- Symmetric edge insertion into a `mate` map. -/
def linkEdge {Id : Type} [DecidableEq Id] (M : Port Id → Option (HalfEdge Id))
    (p q : Port Id) (w : PosHomeo) (c : Nat) : Port Id → Option (HalfEdge Id) :=
  fun x => if x = p then some ⟨q, w, c⟩ else if x = q then some ⟨p, w.inv, c⟩ else M x

theorem linkEdge_preserves_MateSym {Id : Type} [DecidableEq Id]
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M)
    (p q : Port Id) (hpq : p ≠ q) (hp : M p = none) (hq : M q = none)
    (w : PosHomeo) (c : Nat) : MateSym (linkEdge M p q w c) := by
  intro x e hx
  unfold linkEdge at hx ⊢
  by_cases hxp : x = p
  · subst hxp; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
    refine ⟨hpq, ?_⟩; simp only [hpq.symm, ↓reduceIte]
  · by_cases hxq : x = q
    · subst hxq; simp only [hxp, ↓reduceIte, Option.some.injEq] at hx; subst hx
      refine ⟨hpq.symm, ?_⟩; simp only [↓reduceIte, PosHomeo.inv_inv]
    · simp only [hxp, hxq, ↓reduceIte] at hx
      rcases hM x e hx with ⟨hne, hrev⟩
      have hdp : e.dst ≠ p := fun h => by rw [h, hp] at hrev; cases hrev
      have hdq : e.dst ≠ q := fun h => by rw [h, hq] at hrev; cases hrev
      exact ⟨hne, by simp only [hdp, hdq, ↓reduceIte]; exact hrev⟩

/-- Contract two-sided socket `sid`: splices `sock sid false` to `sock sid true`, composing weights and summing costs. -/
def contractSocket {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) : Port Id → Option (HalfEdge Id) :=
  let sF : Port Id := .sock sid false
  let sT : Port Id := .sock sid true
  match M sF, M sT with
  | some eF, some eT =>
    if eF.dst = sT then
      fun x => if x = sF ∨ x = sT then none else M x
    else
      fun x =>
        if x = sF ∨ x = sT then none
        else if x = eF.dst then some ⟨eT.dst, eF.w.inv.comp eT.w, eF.cost + eT.cost⟩
        else if x = eT.dst then some ⟨eF.dst, eT.w.inv.comp eF.w, eF.cost + eT.cost⟩
        else M x
  | some eF, none =>
    fun x => if x = sF ∨ x = sT ∨ x = eF.dst then none else M x
  | none, some eT =>
    fun x => if x = sF ∨ x = sT ∨ x = eT.dst then none else M x
  | none, none =>
    fun x => if x = sF ∨ x = sT then none else M x

theorem contractSocket_no_sock {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (b : Bool) :
    contractSocket sid M (.sock sid b) = none := by
  unfold contractSocket
  cases hF : M (.sock sid false) <;> cases hT : M (.sock sid true) <;> cases b <;> simp
  · split <;> simp
  · split <;> simp

theorem contractSocket_preserves_none_other_sock {Id : Type} [DecidableEq Id] (sid sid' : Nat)
    (hne : sid ≠ sid') (M : Port Id → Option (HalfEdge Id))
    (hnone : ∀ b, M (.sock sid' b) = none) (hM : MateSym M) (b : Bool) :
    contractSocket sid M (.sock sid' b) = none := by
  have hnsF : (Port.sock sid' b : Port Id) ≠ Port.sock sid false := fun h => hne (by cases h; rfl)
  have hnsT : (Port.sock sid' b : Port Id) ≠ Port.sock sid true := fun h => hne (by cases h; rfl)
  unfold contractSocket
  cases hF : M (.sock sid false) with
  | none =>
    cases hT : M (.sock sid true) with
    | none => simp [hnsF, hnsT, hnone b]
    | some eT =>
      have hd : Port.sock sid' b ≠ eT.dst := fun h => by
        have := (hM _ _ hT).2; rw [← h, hnone b] at this; cases this
      simp [hnsF, hnsT, hd, hnone b]
  | some eF =>
    have hdF : Port.sock sid' b ≠ eF.dst := fun h => by
      have := (hM _ _ hF).2; rw [← h, hnone b] at this; cases this
    cases hT : M (.sock sid true) with
    | none => simp [hnsF, hnsT, hdF, hnone b]
    | some eT =>
      have hdT : Port.sock sid' b ≠ eT.dst := fun h => by
        have := (hM _ _ hT).2; rw [← h, hnone b] at this; cases this
      by_cases hlp : eF.dst = Port.sock sid true <;> simp [hlp, hnsF, hnsT, hdF, hdT, hnone b]

theorem contractSocket_preserves_MateSym {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) :
    MateSym (contractSocket sid M) := by
  intro x e hx
  have hsFT : (Port.sock sid false : Port Id) ≠ Port.sock sid true := fun h => by cases h
  unfold contractSocket at hx ⊢
  cases hF : M (.sock sid false) with
  | none =>
    rw [hF] at hx
    cases hT : M (.sock sid true) with
    | none =>
      rw [hT] at hx
      by_cases hxs : x = .sock sid false ∨ x = .sock sid true
      · simp [hxs] at hx
      · simp only [hxs, ↓reduceIte] at hx
        rcases hM x e hx with ⟨hne, hrev⟩
        have hds : ¬ (e.dst = .sock sid false ∨ e.dst = .sock sid true) := by
          rintro (h1 | h2)
          · rw [h1, hF] at hrev; cases hrev
          · rw [h2, hT] at hrev; cases hrev
        exact ⟨hne, by simp only [hds, ↓reduceIte]; exact hrev⟩
    | some eT =>
      rw [hT] at hx
      rcases hM _ eT hT with ⟨hTne, hTrev⟩
      by_cases hxs : x = .sock sid false ∨ x = .sock sid true ∨ x = eT.dst
      · simp [hxs] at hx
      · simp only [hxs, ↓reduceIte] at hx
        rcases hM x e hx with ⟨hne, hrev⟩
        have hds : ¬ (e.dst = .sock sid false ∨ e.dst = .sock sid true ∨ e.dst = eT.dst) := by
          rintro (h1 | h2 | h3)
          · rw [h1, hF] at hrev; cases hrev
          · rw [h2, hT] at hrev; exact hxs (Or.inr (Or.inr (halfEdge_some_dst_eq hrev).symm))
          · rw [h3, hTrev] at hrev; exact hxs (Or.inr (Or.inl (halfEdge_some_dst_eq hrev).symm))
        exact ⟨hne, by simp only [hds, ↓reduceIte]; exact hrev⟩
  | some eF =>
    rw [hF] at hx
    rcases hM _ eF hF with ⟨hFne, hFrev⟩
    cases hT : M (.sock sid true) with
    | none =>
      rw [hT] at hx
      by_cases hxs : x = .sock sid false ∨ x = .sock sid true ∨ x = eF.dst
      · simp [hxs] at hx
      · simp only [hxs, ↓reduceIte] at hx
        rcases hM x e hx with ⟨hne, hrev⟩
        have hds : ¬ (e.dst = .sock sid false ∨ e.dst = .sock sid true ∨ e.dst = eF.dst) := by
          rintro (h1 | h2 | h3)
          · rw [h1, hF] at hrev; exact hxs (Or.inr (Or.inr (halfEdge_some_dst_eq hrev).symm))
          · rw [h2, hT] at hrev; cases hrev
          · rw [h3, hFrev] at hrev; exact hxs (Or.inl (halfEdge_some_dst_eq hrev).symm)
        exact ⟨hne, by simp only [hds, ↓reduceIte]; exact hrev⟩
    | some eT =>
      rw [hT] at hx
      rcases hM _ eT hT with ⟨hTne, hTrev⟩
      by_cases hlp : eF.dst = .sock sid true
      · simp only [hlp, ↓reduceIte] at hx ⊢
        have hTdst : eT.dst = .sock sid false := by rw [hlp, hT] at hFrev; exact halfEdge_some_dst_eq hFrev
        by_cases hxs : x = .sock sid false ∨ x = .sock sid true
        · simp [hxs] at hx
        · simp only [hxs, ↓reduceIte] at hx
          rcases hM x e hx with ⟨hne, hrev⟩
          have hds : ¬ (e.dst = .sock sid false ∨ e.dst = .sock sid true) := by
            rintro (h1 | h2)
            · rw [h1, hF] at hrev; exact hxs (Or.inr ((halfEdge_some_dst_eq hrev).symm.trans hlp))
            · rw [h2, hT] at hrev; exact hxs (Or.inl ((halfEdge_some_dst_eq hrev).symm.trans hTdst))
          exact ⟨hne, by simp only [hds, ↓reduceIte]; exact hrev⟩
      · simp only [hlp, ↓reduceIte] at hx ⊢
        have hTnsF : eT.dst ≠ .sock sid false := fun h => by rw [h, hF] at hTrev; exact hlp (halfEdge_some_dst_eq hTrev)
        have hFTdst : eF.dst ≠ eT.dst := fun h => by rw [h, hTrev] at hFrev; exact hsFT (halfEdge_some_dst_eq hFrev).symm
        have hFns : ¬ (eF.dst = .sock sid false ∨ eF.dst = .sock sid true) := by rintro (h1 | h2); exact hFne h1.symm; exact hlp h2
        have hTns : ¬ (eT.dst = .sock sid false ∨ eT.dst = .sock sid true) := by rintro (h1 | h2); exact hTnsF h1; exact hTne h2.symm
        by_cases hxs : x = .sock sid false ∨ x = .sock sid true
        · simp [hxs] at hx
        · simp only [hxs, ↓reduceIte] at hx
          by_cases hxF : x = eF.dst
          · subst hxF; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
            refine ⟨hFTdst, ?_⟩
            simp only [hTns, hFTdst.symm, ↓reduceIte]; rfl
          · simp only [hxF, ↓reduceIte] at hx
            by_cases hxT : x = eT.dst
            · subst hxT; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
              refine ⟨hFTdst.symm, ?_⟩
              simp only [hFns, ↓reduceIte]; rfl
            · simp only [hxT, ↓reduceIte] at hx
              rcases hM x e hx with ⟨hne, hrev⟩
              have hd1 : ¬ (e.dst = .sock sid false ∨ e.dst = .sock sid true) := by
                rintro (h1 | h2)
                · rw [h1, hF] at hrev; exact hxF (halfEdge_some_dst_eq hrev).symm
                · rw [h2, hT] at hrev; exact hxT (halfEdge_some_dst_eq hrev).symm
              have hdF : e.dst ≠ eF.dst := fun h => by rw [h, hFrev] at hrev; exact hxs (Or.inl (halfEdge_some_dst_eq hrev).symm)
              have hdT : e.dst ≠ eT.dst := fun h => by rw [h, hTrev] at hrev; exact hxs (Or.inr (halfEdge_some_dst_eq hrev).symm)
              exact ⟨hne, by simp only [hd1, hdF, hdT, ↓reduceIte]; exact hrev⟩

def contractSockets4 {Id : Type} [DecidableEq Id] (M : Port Id → Option (HalfEdge Id)) :
    Port Id → Option (HalfEdge Id) :=
  contractSocket 3 (contractSocket 2 (contractSocket 1 (contractSocket 0 M)))

theorem contractSockets4_preserves_MateSym {Id : Type} [DecidableEq Id]
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) : MateSym (contractSockets4 M) :=
  contractSocket_preserves_MateSym 3 _
    (contractSocket_preserves_MateSym 2 _
      (contractSocket_preserves_MateSym 1 _
        (contractSocket_preserves_MateSym 0 _ hM)))

theorem contractSockets4_NoSocks {Id : Type} [DecidableEq Id]
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M)
    (hge4 : ∀ sid b, 4 ≤ sid → M (.sock sid b) = none) : NoSocks (contractSockets4 M) := by
  intro sid b
  have h0 := contractSocket_preserves_MateSym 0 M hM
  have h1 := contractSocket_preserves_MateSym 1 _ h0
  have h2 := contractSocket_preserves_MateSym 2 _ h1
  unfold contractSockets4
  by_cases h3 : sid = 3
  · subst h3; exact contractSocket_no_sock 3 _ b
  · apply contractSocket_preserves_none_other_sock 3 sid (Ne.symm h3) _ _ h2 b
    intro b'
    by_cases h2' : sid = 2
    · subst h2'; exact contractSocket_no_sock 2 _ b'
    · apply contractSocket_preserves_none_other_sock 2 sid (Ne.symm h2') _ _ h1 b'
      intro b''
      by_cases h1' : sid = 1
      · subst h1'; exact contractSocket_no_sock 1 _ b''
      · apply contractSocket_preserves_none_other_sock 1 sid (Ne.symm h1') _ _ h0 b''
        intro b'''
        by_cases h0' : sid = 0
        · subst h0'; exact contractSocket_no_sock 0 _ b'''
        · apply contractSocket_preserves_none_other_sock 0 sid (Ne.symm h0') _ _ hM b'''
          intro b4; exact hge4 sid b4 (by omega)

/-- Port remapping that detaches active pair `(u, v)` aux ports onto `sock 0..3 false`. -/
def detachSlot {Id : Type} [DecidableEq Id] (u v : Id) : Port Id → Port Id
  | .node i s =>
    if i = u then match s with | .p1 => .sock 0 false | .p2 => .sock 1 false | .p0 => .node u .p0
    else if i = v then match s with | .p1 => .sock 2 false | .p2 => .sock 3 false | .p0 => .node v .p0
    else .node i s
  | p => p

/-- Stage-0 detachment: deletes active pair `(u, v)` and redirects its 4 aux wires to `sock 0..3 false`. -/
def detachActive {Id : Type} [DecidableEq Id] (u v : Id) (M : Port Id → Option (HalfEdge Id)) :
    Port Id → Option (HalfEdge Id) :=
  let remap (o : Option (HalfEdge Id)) : Option (HalfEdge Id) :=
    match o with | none => none | some e => some ⟨detachSlot u v e.dst, e.w, e.cost⟩
  fun p => match p with
    | .node i _ => if i = u ∨ i = v then none else remap (M p)
    | .sock 0 false => remap (M (.node u .p1))
    | .sock 1 false => remap (M (.node u .p2))
    | .sock 2 false => remap (M (.node v .p1))
    | .sock 3 false => remap (M (.node v .p2))
    | .sock _ _ => none
    | .endcap k => remap (M (.endcap k))

theorem detachActive_preserves_MateSym {Id : Type} [DecidableEq Id]
    (u v : Id) (huv : u ≠ v) (M : Port Id → Option (HalfEdge Id))
    (hM : MateSym M) (hNS : NoSocks M)
    (hMain : ∃ w c, M (.node u .p0) = some ⟨.node v .p0, w, c⟩) :
    MateSym (detachActive u v M) := by
  rcases hMain with ⟨wM, cM, hMu⟩
  have hMv : M (.node v .p0) = some ⟨.node u .p0, wM.inv, cM⟩ := (hM _ _ hMu).2
  have hnotP0 : ∀ q e, M q = some e → q ≠ .node u .p0 → q ≠ .node v .p0 →
      e.dst ≠ .node u .p0 ∧ e.dst ≠ .node v .p0 := fun q e hq hqu hqv => by
    have hr := (hM q e hq).2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, hMu] at hr; exact hqv (halfEdge_some_dst_eq hr).symm
    · rw [h, hMv] at hr; exact hqu (halfEdge_some_dst_eq hr).symm
  have hds_inj : ∀ p q, p ≠ .node u .p0 → p ≠ .node v .p0 → q ≠ .node u .p0 → q ≠ .node v .p0 →
      (∀ sid b, p ≠ .sock sid b) → (∀ sid b, q ≠ .sock sid b) →
      detachSlot u v p = detachSlot u v q → p = q := by
    intro p q hpu hpv hqu hqv hpns hqns heq
    cases p with
    | sock s b => exact False.elim (hpns s b rfl)
    | endcap k =>
      cases q with
      | sock s b => exact False.elim (hqns s b rfl)
      | endcap k' => exact heq
      | node j sj =>
        unfold detachSlot at heq
        by_cases hju : j = u
        · subst hju; cases sj <;> simp at heq
        · by_cases hjv : j = v
          · subst hjv; cases sj <;> simp [hju] at heq
          · simp [hju, hjv] at heq
    | node i si =>
      cases q with
      | sock s b => exact False.elim (hqns s b rfl)
      | endcap k' =>
        unfold detachSlot at heq
        by_cases hiu : i = u
        · subst hiu; cases si <;> simp at heq
        · by_cases hiv : i = v
          · subst hiv; cases si <;> simp [hiu] at heq
          · simp [hiu, hiv] at heq
      | node j sj =>
        unfold detachSlot at heq
        by_cases hiu : i = u <;> by_cases hju : j = u
        · subst hiu; subst hju
          cases si <;> cases sj <;> simp at heq <;> first | rfl | exact False.elim (hpu rfl) | exact False.elim (hqu rfl)
        · subst hiu
          by_cases hjv : j = v
          · subst hjv; cases si <;> cases sj <;> simp [hju, huv] at heq <;> first | exact False.elim (hpu rfl) | exact False.elim (hqv rfl)
          · cases si <;> simp [hju, hjv] at heq; exact False.elim (hpu rfl)
        · subst hju
          by_cases hiv : i = v
          · subst hiv; cases si <;> cases sj <;> simp [hiu] at heq <;> first | exact False.elim (hpv rfl) | exact False.elim (hqu rfl)
          · cases sj <;> simp [hiu, hiv] at heq
        · by_cases hiv : i = v <;> by_cases hjv : j = v
          · subst hiv; subst hjv
            cases si <;> cases sj <;> simp [hiu] at heq <;> first | rfl | exact False.elim (hpv rfl) | exact False.elim (hqv rfl)
          · subst hiv; cases si <;> simp [hiu, hju, hjv] at heq; exact False.elim (hpv rfl)
          · subst hjv; cases sj <;> simp [hiu, hiv, hju] at heq
          · simp [hiu, hiv, hju, hjv] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
  have hcheck : ∀ (orig : Port Id) (p : Port Id),
      orig ≠ .node u .p0 → orig ≠ .node v .p0 → (∀ sid b, orig ≠ .sock sid b) →
      detachSlot u v orig = p →
      ∀ (e : HalfEdge Id), (match M orig with | none => none | some e0 => some ⟨detachSlot u v e0.dst, e0.w, e0.cost⟩) = some e →
      p ≠ e.dst ∧ detachActive u v M e.dst = some ⟨p, e.w.inv, e.cost⟩ := by
    intro orig p hou hov hons hdp e hx
    cases hMo : M orig with
    | none => rw [hMo] at hx; cases hx
    | some e0 =>
      rw [hMo] at hx; cases hx
      rcases hM orig e0 hMo with ⟨hne0, hrev0⟩
      rcases hnotP0 orig e0 hMo hou hov with ⟨hdu, hdv⟩
      have hdns : ∀ sid b, e0.dst ≠ .sock sid b := fun sid b h => by rw [h, hNS sid b] at hrev0; cases hrev0
      refine ⟨fun heq => hne0 (hds_inj orig e0.dst hou hov hdu hdv hons hdns (hdp.trans heq)), ?_⟩
      cases hd : e0.dst with
      | sock sid b => exact False.elim (hdns sid b hd)
      | endcap k =>
        rw [hd] at hrev0; unfold detachSlot detachActive; simp only [hrev0, hdp]
      | node j sj =>
        rw [hd] at hrev0 hdu hdv; unfold detachSlot
        by_cases hju : j = u
        · subst hju; cases sj with
          | p0 => exact False.elim (hdu rfl)
          | p1 => simp only [↓reduceIte]; unfold detachActive; simp only [hrev0, hdp]
          | p2 => simp only [↓reduceIte]; unfold detachActive; simp only [hrev0, hdp]
        · by_cases hjv : j = v
          · subst hjv; cases sj with
            | p0 => exact False.elim (hdv rfl)
            | p1 => simp only [hju, ↓reduceIte]; unfold detachActive; simp only [hrev0, hdp]
            | p2 => simp only [hju, ↓reduceIte]; unfold detachActive; simp only [hrev0, hdp]
          · simp only [hju, hjv, ↓reduceIte]; unfold detachActive
            have hnotuv : ¬ (j = u ∨ j = v) := fun h => h.elim hju hjv
            simp only [hnotuv, ↓reduceIte, hrev0, hdp]
  intro p e hx
  cases p with
  | node i s =>
    unfold detachActive at hx
    by_cases huv' : i = u ∨ i = v
    · simp [huv'] at hx
    · simp only [huv', ↓reduceIte] at hx
      have hiu : i ≠ u := fun h => huv' (Or.inl h)
      have hiv : i ≠ v := fun h => huv' (Or.inr h)
      exact hcheck (.node i s) (.node i s) (fun h => hiu (by cases h; rfl)) (fun h => hiv (by cases h; rfl))
        (fun _ _ h => by cases h) (by simp [detachSlot, hiu, hiv]) e hx
  | endcap k =>
    unfold detachActive at hx
    exact hcheck (.endcap k) (.endcap k) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by cases h) rfl e hx
  | sock sid b =>
    cases b with
    | true => cases sid <;> simp [detachActive] at hx
    | false =>
      match sid with
      | 0 => exact hcheck (.node u .p1) (.sock 0 false) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by cases h) (by simp [detachSlot]) e hx
      | 1 => exact hcheck (.node u .p2) (.sock 1 false) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by cases h) (by simp [detachSlot]) e hx
      | 2 => exact hcheck (.node v .p1) (.sock 2 false) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by cases h) (by simp [detachSlot, huv.symm]) e hx
      | 3 => exact hcheck (.node v .p2) (.sock 3 false) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by cases h) (by simp [detachSlot, huv.symm]) e hx
      | _ + 4 => simp [detachActive] at hx

/-- Which interaction rule fires on an active pair `(u, v)`. -/
inductive RuleKind where
  | beta | ln | pa | ann | comm (uIsHigh : Bool)
  deriving DecidableEq, Repr

/-- Metadata of a fired interaction step (rule, keys on `PN`, and target dependency cost `1 + m`). -/
structure StepInfo (K : Type) where
  rule       : RuleKind
  pnKeys     : Option (K × K)
  targetCost : Nat

/-- Determine which rule applies to active pair `(nu, nv)` across main wire `w`. -/
def classifyRule {K : Type} (nu nv : CNode K) (w : PosHomeo) : Option RuleKind :=
  match nu.tag, nv.tag with
  | .lam, .app => some .beta
  | .lam, .dupNeg => some .ln
  | .dupPos, .app => some .pa
  | .dupPos, .dupNeg =>
    if w.fwd nu.fanPt = nv.fanPt then some .ann
    else some (.comm (decide (nv.fanPt < w.fwd nu.fanPt)))
  | _, _ => none

/-- A `PN` `COMM` step is BAD if its two fan keys fail `KS.PairGood`. -/
def IsBadComm (KS : KeySystem) (info : StepInfo KS.K) : Prop :=
  match info.rule, info.pnKeys with
  | .comm _, some (kP, kN) => ¬ KS.PairGood kP kN
  | _, _ => False

/-- Stage-1 uncontracted patch for an active pair `(u, v)` (leaves `sock 0..3` live for `contractSockets4`). -/
def stepStage1 {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (u v : Id) (fr : Fresh4 Id) :
    Option (CostNet Id KS.K × StepInfo KS.K) :=
  match N.nodes u, N.nodes v, N.mate (.node u .p0) with
  | some nu, some nv, some e =>
    if e.dst = .node v .p0 then
      let w := e.w
      let cStep := 1 + e.cost
      let M0 := detachActive u v N.mate
      let delNodes : Id → Option (CNode KS.K) := fun i => if i = u ∨ i = v then none else N.nodes i
      match classifyRule nu nv w with
      | none => none
      | some .beta =>
        let bw := bridgeOf w
        let M1 := linkEdge (linkEdge M0 (.sock 0 true) (.sock 2 true) bw cStep)
                           (.sock 1 true) (.sock 3 true) bw cStep
        some (⟨delNodes, M1⟩, ⟨.beta, none, cStep⟩)
      | some .ln =>
        let nPt := PosRat.addNat 1 (w.bwd nv.fanPt)
        let lamCell : CNode KS.K := ⟨.lam, PosRat.one, KS.dummy, 0⟩
        let negCell : CNode KS.K := ⟨.dupNeg, nPt, nv.key, nv.origin⟩
        let nodes1 : Id → Option (CNode KS.K) := fun i =>
          if i = fr.n0 ∨ i = fr.n1 then some lamCell
          else if i = fr.n2 ∨ i = fr.n3 then some negCell
          else delNodes i
        let M1 :=
          linkEdge (linkEdge (linkEdge (linkEdge
            (linkEdge (linkEdge (linkEdge (linkEdge M0
              (.node fr.n0 .p0) (.sock 2 true) w cStep)
              (.node fr.n1 .p0) (.sock 3 true) w cStep)
              (.sock 0 true) (.node fr.n2 .p0) PosHomeo.id cStep)
              (.sock 1 true) (.node fr.n3 .p0) PosHomeo.id cStep)
              (.node fr.n0 .p1) (.node fr.n2 .p1) PosHomeo.id cStep)
              (.node fr.n1 .p1) (.node fr.n2 .p2) PosHomeo.id cStep)
              (.node fr.n0 .p2) (.node fr.n3 .p1) PosHomeo.id cStep)
              (.node fr.n1 .p2) (.node fr.n3 .p2) PosHomeo.id cStep
        some (⟨nodes1, M1⟩, ⟨.ln, none, cStep⟩)
      | some .pa =>
        let pPt := w.fwd nu.fanPt
        let appCell : CNode KS.K := ⟨.app, PosRat.one, KS.dummy, 0⟩
        let posCell : CNode KS.K := ⟨.dupPos, pPt, nu.key, nu.origin⟩
        let nodes1 : Id → Option (CNode KS.K) := fun i =>
          if i = fr.n0 ∨ i = fr.n1 then some appCell
          else if i = fr.n2 ∨ i = fr.n3 then some posCell
          else delNodes i
        let M1 :=
          linkEdge (linkEdge (linkEdge (linkEdge
            (linkEdge (linkEdge (linkEdge (linkEdge M0
              (.sock 0 true) (.node fr.n0 .p0) w cStep)
              (.sock 1 true) (.node fr.n1 .p0) w cStep)
              (.node fr.n2 .p0) (.sock 2 true) PosHomeo.id cStep)
              (.node fr.n3 .p0) (.sock 3 true) PosHomeo.id cStep)
              (.node fr.n2 .p1) (.node fr.n0 .p1) PosHomeo.id cStep)
              (.node fr.n2 .p2) (.node fr.n1 .p1) PosHomeo.id cStep)
              (.node fr.n3 .p1) (.node fr.n0 .p2) PosHomeo.id cStep)
              (.node fr.n3 .p2) (.node fr.n1 .p2) PosHomeo.id cStep
        some (⟨nodes1, M1⟩, ⟨.pa, none, cStep⟩)
      | some .ann =>
        let M1 := linkEdge (linkEdge M0 (.sock 0 true) (.sock 2 true) w cStep)
                           (.sock 1 true) (.sock 3 true) w cStep
        some (⟨delNodes, M1⟩, ⟨.ann, some (nu.key, nv.key), cStep⟩)
      | some (.comm uIsHigh) =>
        let nPt := w.bwd nv.fanPt
        let pPt := w.fwd nu.fanPt
        let kN0 := if uIsHigh then KS.conj nu.key false nv.key else nv.key
        let kN1 := if uIsHigh then KS.conj nu.key true nv.key else nv.key
        let kP0 := if uIsHigh then nu.key else KS.conj nv.key false nu.key
        let kP1 := if uIsHigh then nu.key else KS.conj nv.key true nu.key
        let nodes1 : Id → Option (CNode KS.K) := fun i =>
          if i = fr.n0 then some ⟨.dupNeg, nPt, kN0, nv.origin⟩
          else if i = fr.n1 then some ⟨.dupNeg, nPt, kN1, nv.origin⟩
          else if i = fr.n2 then some ⟨.dupPos, pPt, kP0, nu.origin⟩
          else if i = fr.n3 then some ⟨.dupPos, pPt, kP1, nu.origin⟩
          else delNodes i
        let M1 :=
          linkEdge (linkEdge (linkEdge (linkEdge
            (linkEdge (linkEdge (linkEdge (linkEdge M0
              (.sock 0 true) (.node fr.n0 .p0) PosHomeo.id cStep)
              (.sock 1 true) (.node fr.n1 .p0) PosHomeo.id cStep)
              (.node fr.n2 .p0) (.sock 2 true) PosHomeo.id cStep)
              (.node fr.n3 .p0) (.sock 3 true) PosHomeo.id cStep)
              (.node fr.n2 .p1) (.node fr.n0 .p1) w.inv cStep)
              (.node fr.n2 .p2) (.node fr.n1 .p1) w.inv cStep)
              (.node fr.n3 .p1) (.node fr.n0 .p2) w.inv cStep)
              (.node fr.n3 .p2) (.node fr.n1 .p2) w.inv cStep
        some (⟨nodes1, M1⟩, ⟨.comm uIsHigh, some (nu.key, nv.key), cStep⟩)
    else none
  | _, _, _ => none

/-- Full settled interaction step: Stage-1 patch followed by 4-socket contraction. -/
def stepNet {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (u v : Id) (fr : Fresh4 Id) :
    Option (CostNet Id KS.K × StepInfo KS.K) :=
  match stepStage1 bridgeOf KS N u v fr with
  | none => none
  | some (N1, info) => some (⟨N1.nodes, contractSockets4 N1.mate⟩, info)

/-- A scheduled interaction step `(u, v, fr)`. -/
structure SchedStep (Id : Type) where
  u  : Id
  v  : Id
  fr : Fresh4 Id

/-- Execute a finite schedule of interaction steps, returning the final net and step log. -/
def runTrace {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) : List (SchedStep Id) → Option (CostNet Id KS.K × List (StepInfo KS.K))
  | [] => some (N, [])
  | s :: rest =>
    match stepNet bridgeOf KS N s.u s.v s.fr with
    | none => none
    | some (N', info) =>
      match runTrace bridgeOf KS N' rest with
      | none => none
      | some (Nf, infos) => some (Nf, info :: infos)

/-- Helper: `stepStage1` preserves `MateSym` and leaves sockets `≥ 4` unmated. -/
theorem stepStage1_preserves_MateSym {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (hWF : NetWF N) (u v : Id) (fr : Fresh4 Id)
    (hFr : fr.disjointFrom N) (N1 : CostNet Id KS.K) (info : StepInfo KS.K)
    (hStep : stepStage1 bridgeOf KS N u v fr = some (N1, info)) :
    MateSym N1.mate ∧ (∀ sid b, 4 ≤ sid → N1.mate (.sock sid b) = none) := by
  rcases hWF with ⟨hSym, hNS, hNode⟩
  unfold stepStage1 at hStep
  cases hNu : N.nodes u with
  | none => rw [hNu] at hStep; cases hStep
  | some nu =>
    cases hNv : N.nodes v with
    | none => rw [hNu, hNv] at hStep; cases hStep
    | some nv =>
      cases hMe : N.mate (.node u .p0) with
      | none => rw [hNu, hNv, hMe] at hStep; cases hStep
      | some e =>
        rw [hNu, hNv, hMe] at hStep
        by_cases hdst : e.dst = .node v .p0
        · simp only [hdst, ↓reduceIte] at hStep
          have huv : u ≠ v := fun h => by
            have := (hSym _ _ hMe).1; rw [hdst, h] at this; exact this rfl
          have hM0 : MateSym (detachActive u v N.mate) :=
            detachActive_preserves_MateSym u v huv N.mate hSym hNS ⟨e.w, e.cost, by rw [← hdst]; exact hMe⟩
          have hM0_sockT : ∀ sid, detachActive u v N.mate (.sock sid true) = none := fun sid => by
            match sid with | 0 | 1 | 2 | 3 | _ + 4 => rfl
          have hM0_sock4 : ∀ sid b, 4 ≤ sid → detachActive u v N.mate (.sock sid b) = none := fun sid b hge => by
            cases b
            · match sid with
              | 0 | 1 | 2 | 3 => exact False.elim (Nat.not_le_of_lt (by decide) hge)
              | _ + 4 => rfl
            · match sid with | 0 | 1 | 2 | 3 | _ + 4 => rfl
          have hM0_fr : ∀ i s, N.nodes i = none → detachActive u v N.mate (.node i s) = none := fun i s hni => by
            unfold detachActive
            by_cases h : i = u ∨ i = v
            · simp [h]
            · simp only [h, ↓reduceIte]
              cases hm : N.mate (.node i s) with
              | none => rfl
              | some e' => have := hNode _ _ hm; dsimp only at this; rw [hni] at this; cases this
          have hfn0 : ∀ s, detachActive u v N.mate (.node fr.n0 s) = none := fun s => hM0_fr fr.n0 s hFr.1
          have hfn1 : ∀ s, detachActive u v N.mate (.node fr.n1 s) = none := fun s => hM0_fr fr.n1 s hFr.2.1
          have hfn2 : ∀ s, detachActive u v N.mate (.node fr.n2 s) = none := fun s => hM0_fr fr.n2 s hFr.2.2.1
          have hfn3 : ∀ s, detachActive u v N.mate (.node fr.n3 s) = none := fun s => hM0_fr fr.n3 s hFr.2.2.2
          have hL := fun (M : Port Id → Option (HalfEdge Id)) hM p q hpq hp hq w c =>
            linkEdge_preserves_MateSym M hM p q hpq hp hq w c
          cases hcl : classifyRule nu nv e.w with
          | none => rw [hcl] at hStep; cases hStep
          | some rk =>
            rw [hcl] at hStep
            cases rk with
            | beta | ann =>
              cases hStep; refine ⟨?_, fun sid b hge => ?_⟩
              · apply hL; apply hL; exact hM0
                · intro h; cases h
                · exact hM0_sockT 0
                · exact hM0_sockT 2
                · intro h; cases h
                · simp [linkEdge, hM0_sockT 1]
                · simp [linkEdge, hM0_sockT 3]
              · have h0 : sid ≠ 0 := by omega
                have h1 : sid ≠ 1 := by omega
                have h2 : sid ≠ 2 := by omega
                have h3 : sid ≠ 3 := by omega
                simp [linkEdge, h0, h1, h2, h3, hM0_sock4 sid b hge]
            | ln | pa | comm _ =>
              cases hStep; refine ⟨?_, fun sid b hge => ?_⟩
              · apply hL; apply hL; apply hL; apply hL; apply hL; apply hL; apply hL; apply hL; exact hM0
                all_goals first
                  | (intro h; cases h; first | exact fr.h01 rfl | exact fr.h02 rfl | exact fr.h03 rfl | exact fr.h12 rfl | exact fr.h13 rfl | exact fr.h23 rfl | exact fr.h01.symm rfl | exact fr.h02.symm rfl | exact fr.h03.symm rfl | exact fr.h12.symm rfl | exact fr.h13.symm rfl | exact fr.h23.symm rfl)
                  | (simp [linkEdge, fr.h01, fr.h02, fr.h03, fr.h12, fr.h13, fr.h23,
                           fr.h01.symm, fr.h02.symm, fr.h03.symm, fr.h12.symm, fr.h13.symm, fr.h23.symm,
                           hfn0, hfn1, hfn2, hfn3, hM0_sockT])
              · have h0 : sid ≠ 0 := by omega
                have h1 : sid ≠ 1 := by omega
                have h2 : sid ≠ 2 := by omega
                have h3 : sid ≠ 3 := by omega
                simp [linkEdge, h0, h1, h2, h3, hM0_sock4 sid b hge]
        · simp only [hdst, ↓reduceIte] at hStep; cases hStep

/-! =========================================================================
    SECTION 4 (PILLAR 1): FAN 3-PORT COORDINATE CHANGE INVARIANCE
    (`Proof.md` §4 lines 62–65)
    ========================================================================= -/

/-- A node-indexed coordinate gauge assigning `PosHomeo` to each cell. -/
abbrev FanGauge (Id : Type) := Id → PosHomeo
/-- A fan-only gauge leaves all ordinary `λ`/`@` cells at `PosHomeo.id` (`Proof.md` §4 line 64). -/
def IsFanOnlyGauge {Id K : Type} (N : CostNet Id K) (γ : FanGauge Id) : Prop :=
  ∀ i nd, N.nodes i = some nd → nd.tag.isOrd = true → γ i = PosHomeo.id
/-- Lift a `FanGauge` to settled net ports (seals and sockets stay at `PosHomeo.id`). -/
def nodePortGauge {Id : Type} (γ : FanGauge Id) : Port Id → PosHomeo
  | .node i _ => γ i | .endcap _ => PosHomeo.id | .sock _ _ => PosHomeo.id
/-- Port gauge during Stage-1 contraction: sockets `0,1` inherit `γ u` and sockets `2,3` inherit `γ v`. -/
def activePortGauge {Id : Type} (γ : FanGauge Id) (u v : Id) : Port Id → PosHomeo
  | .node i _ => γ i | .endcap _ => PosHomeo.id
  | .sock 0 _ => γ u | .sock 1 _ => γ u | .sock 2 _ => γ v | .sock 3 _ => γ v | .sock _ _ => PosHomeo.id
/-- Simultaneous port coordinate gauge transform on a `mate` map: `w ↦ (pg p)⁻¹ ⬝ w ⬝ (pg q)`, cost invariant. -/
def gaugeMate {Id : Type} (pg : Port Id → PosHomeo) (M : Port Id → Option (HalfEdge Id)) :
    Port Id → Option (HalfEdge Id) :=
  fun p => match M p with | none => none | some e => some ⟨e.dst, (pg p).inv.comp (e.w.comp (pg e.dst)), e.cost⟩
/-- Simultaneous 3-port coordinate gauge transform on a `CNode`: shifts fan point `x ↦ g.fwd x`, leaves keys/origins/tags untouched. -/
def gaugeNode {K : Type} (g : PosHomeo) (nd : CNode K) : CNode K :=
  if nd.tag.isFan then ⟨nd.tag, g.fwd nd.fanPt, nd.key, nd.origin⟩ else nd
/-- Simultaneous 3-port coordinate gauge transform on an entire `CostNet`. -/
def gaugeNet {Id K : Type} (γ : FanGauge Id) (N : CostNet Id K) : CostNet Id K where
  nodes i := (N.nodes i).map (gaugeNode (γ i))
  mate := gaugeMate (nodePortGauge γ) N.mate
theorem gaugeMate_id {Id : Type} (M : Port Id → Option (HalfEdge Id)) : gaugeMate (fun _ => PosHomeo.id) M = M := by
  funext p; unfold gaugeMate; cases M p <;> rfl
theorem gaugeMate_comp {Id : Type} (pg1 pg2 : Port Id → PosHomeo) (M : Port Id → Option (HalfEdge Id)) :
    gaugeMate pg2 (gaugeMate pg1 M) = gaugeMate (fun p => (pg1 p).comp (pg2 p)) M := by
  funext p; unfold gaugeMate; cases M p <;> rfl

theorem gaugeMate_preserves_MateSym {Id : Type} (pg : Port Id → PosHomeo)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) : MateSym (gaugeMate pg M) := by
  intro p e hx
  unfold gaugeMate at hx ⊢
  cases hMp : M p with
  | none => rw [hMp] at hx; cases hx
  | some e0 =>
    rw [hMp] at hx; cases hx
    rcases hM p e0 hMp with ⟨hne, hrev⟩
    refine ⟨hne, ?_⟩; rw [hrev]; rfl

theorem gaugeMate_linkEdge {Id : Type} [DecidableEq Id] (pg : Port Id → PosHomeo)
    (M : Port Id → Option (HalfEdge Id)) (p q : Port Id) (w : PosHomeo) (c : Nat) :
    gaugeMate pg (linkEdge M p q w c) =
    linkEdge (gaugeMate pg M) p q ((pg p).inv.comp (w.comp (pg q))) c := by
  funext x; unfold gaugeMate linkEdge
  by_cases hxp : x = p
  · subst hxp; simp only [↓reduceIte]
  · by_cases hxq : x = q
    · subst hxq; simp only [hxp, ↓reduceIte]; rfl
    · simp only [hxp, hxq, ↓reduceIte]

/-- **Socket contraction commutes LITERALLY with any gauge that agrees on both sides of the socket!** -/
theorem theorem_contractSocket_comm_gauge {Id : Type} [DecidableEq Id] (sid : Nat)
    (pg : Port Id → PosHomeo) (hpg : pg (.sock sid false) = pg (.sock sid true))
    (M : Port Id → Option (HalfEdge Id)) :
    contractSocket sid (gaugeMate pg M) = gaugeMate pg (contractSocket sid M) := by
  funext x
  unfold contractSocket gaugeMate
  cases hF : M (.sock sid false) with
  | none =>
    cases hT : M (.sock sid true) with
    | none =>
      simp only [hF, hT]
      by_cases hxs : x = .sock sid false ∨ x = .sock sid true <;> simp [hxs]
    | some eT =>
      simp only [hF, hT]
      by_cases hxs : x = .sock sid false ∨ x = .sock sid true ∨ x = eT.dst <;> simp [hxs]
  | some eF =>
    cases hT : M (.sock sid true) with
    | none =>
      simp only [hF, hT]
      by_cases hxs : x = .sock sid false ∨ x = .sock sid true ∨ x = eF.dst <;> simp [hxs]
    | some eT =>
      simp only [hF, hT]
      by_cases hlp : eF.dst = .sock sid true
      · simp only [hlp, ↓reduceIte]
        by_cases hxs : x = .sock sid false ∨ x = .sock sid true <;> simp [hxs]
      · simp only [hlp, ↓reduceIte]
        by_cases hxs : x = .sock sid false ∨ x = .sock sid true
        · simp [hxs]
        · simp only [hxs, ↓reduceIte]
          by_cases hxF : x = eF.dst
          · subst hxF; simp only [↓reduceIte]
            congr 1; refine HalfEdge.ext rfl ?_ rfl
            simp only [PosHomeo.comp_inv, PosHomeo.inv_inv, PosHomeo.comp_assoc]
            rw [← hpg, ← PosHomeo.comp_assoc (pg (.sock sid false)) (pg (.sock sid false)).inv, PosHomeo.comp_inv_self, PosHomeo.id_comp]
          · simp only [hxF, ↓reduceIte]
            by_cases hxT : x = eT.dst
            · subst hxT; simp only [↓reduceIte]
              congr 1; refine HalfEdge.ext rfl ?_ rfl
              simp only [PosHomeo.comp_inv, PosHomeo.inv_inv, PosHomeo.comp_assoc]
              rw [hpg, ← PosHomeo.comp_assoc (pg (.sock sid true)) (pg (.sock sid true)).inv, PosHomeo.comp_inv_self, PosHomeo.id_comp]
            · simp only [hxT, ↓reduceIte]

theorem contractSockets4_comm_gauge {Id : Type} [DecidableEq Id]
    (pg : Port Id → PosHomeo)
    (h0 : pg (.sock 0 false) = pg (.sock 0 true))
    (h1 : pg (.sock 1 false) = pg (.sock 1 true))
    (h2 : pg (.sock 2 false) = pg (.sock 2 true))
    (h3 : pg (.sock 3 false) = pg (.sock 3 true))
    (M : Port Id → Option (HalfEdge Id)) :
    contractSockets4 (gaugeMate pg M) = gaugeMate pg (contractSockets4 M) := by
  unfold contractSockets4
  rw [theorem_contractSocket_comm_gauge 0 pg h0,
      theorem_contractSocket_comm_gauge 1 pg h1,
      theorem_contractSocket_comm_gauge 2 pg h2,
      theorem_contractSocket_comm_gauge 3 pg h3]

theorem gaugeMate_eq_of_NoSocks {Id : Type} (pg1 pg2 : Port Id → PosHomeo)
    (M : Port Id → Option (HalfEdge Id)) (hNS : NoSocks M) (hSym : MateSym M)
    (heq : ∀ p, (∀ sid b, p ≠ .sock sid b) → pg1 p = pg2 p) :
    gaugeMate pg1 M = gaugeMate pg2 M := by
  funext p; unfold gaugeMate
  cases hMp : M p with
  | none => rfl
  | some e =>
    have hpns : ∀ sid b, p ≠ .sock sid b := fun sid b h => by rw [h, hNS sid b] at hMp; cases hMp
    have hdns : ∀ sid b, e.dst ≠ .sock sid b := fun sid b h => by
      have hr := (hSym p e hMp).2; rw [h, hNS sid b] at hr; cases hr
    dsimp only; rw [heq p hpns, heq e.dst hdns]

theorem detachActive_comm_gauge {Id : Type} [DecidableEq Id] (γ : FanGauge Id) (u v : Id)
    (huv : u ≠ v) (M : Port Id → Option (HalfEdge Id)) (hNS : NoSocks M) (hSym : MateSym M) :
    detachActive u v (gaugeMate (nodePortGauge γ) M) =
    gaugeMate (activePortGauge γ u v) (detachActive u v M) := by
  have hpg : ∀ p, (∀ sid b, p ≠ .sock sid b) → activePortGauge γ u v (detachSlot u v p) = nodePortGauge γ p := fun p hp => by
    cases p with
    | endcap _ => rfl
    | sock sid b => exact False.elim (hp sid b rfl)
    | node i s =>
      unfold detachSlot
      by_cases hiu : i = u
      · subst hiu; simp only [↓reduceIte]; cases s <;> rfl
      · by_cases hiv : i = v
        · subst hiv; simp only [hiu, ↓reduceIte]; cases s <;> rfl
        · simp only [hiu, hiv, ↓reduceIte]; rfl
  have hdst_ns : ∀ p e, M p = some e → ∀ sid b, e.dst ≠ .sock sid b := fun p e hp sid b h => by
    have hr := (hSym p e hp).2; rw [h, hNS sid b] at hr; cases hr
  funext p; unfold detachActive gaugeMate
  cases p with
  | endcap k =>
    cases h : M (.endcap k) with
    | none => simp only [h]
    | some e => simp only [h]; rw [hpg e.dst (hdst_ns _ _ h)]; rfl
  | node i s =>
    by_cases huv' : i = u ∨ i = v
    · simp [huv']
    · simp only [huv', ↓reduceIte]
      cases h : M (.node i s) with
      | none => rfl
      | some e => dsimp only; rw [hpg e.dst (hdst_ns _ _ h)]; rfl
  | sock sid b =>
    cases b with
    | true => match sid with | 0 | 1 | 2 | 3 | _ + 4 => rfl
    | false =>
      match sid with
      | 0 => cases h : M (.node u .p1) with | none => rfl | some e => dsimp only; rw [hpg e.dst (hdst_ns _ _ h)]; rfl
      | 1 => cases h : M (.node u .p2) with | none => rfl | some e => dsimp only; rw [hpg e.dst (hdst_ns _ _ h)]; rfl
      | 2 => cases h : M (.node v .p1) with | none => rfl | some e => dsimp only; rw [hpg e.dst (hdst_ns _ _ h)]; rfl
      | 3 => cases h : M (.node v .p2) with | none => rfl | some e => dsimp only; rw [hpg e.dst (hdst_ns _ _ h)]; rfl
      | _ + 4 => rfl

/-- **`PN` `ANN` vs `COMM` decision and high/low orientation are 100% invariant under fan 3-port gauge!** -/
theorem theorem_pn_decision_and_dir_gauge_invariant {K : Type}
    (gU gV : PosHomeo) (nu nv : CNode K) (w : PosHomeo) :
    classifyRule (gaugeNode gU nu) (gaugeNode gV nv) (gU.inv.comp (w.comp gV)) =
    classifyRule nu nv w := by
  unfold classifyRule gaugeNode
  cases htu : nu.tag <;> cases htv : nv.tag <;>
    simp only [Tag.isFan, Bool.false_eq_true, ↓reduceIte, htu, htv] <;> try rfl
  have heval : (gU.inv.comp (w.comp gV)).fwd (gU.fwd nu.fanPt) = gV.fwd (w.fwd nu.fanPt) := by
    change gV.fwd (w.fwd (gU.bwd (gU.fwd nu.fanPt))) = gV.fwd (w.fwd nu.fanPt)
    rw [gU.bwd_fwd]
  rw [heval]
  by_cases heq : w.fwd nu.fanPt = nv.fanPt
  · rw [if_pos heq, if_pos (by rw [heq])]
  · have hne' : gV.fwd (w.fwd nu.fanPt) ≠ gV.fwd nv.fanPt := fun h => heq (gV.fwd_inj h)
    rw [if_neg heq, if_neg hne']
    have hlt : (gV.fwd nv.fanPt < gV.fwd (w.fwd nu.fanPt)) ↔ (nv.fanPt < w.fwd nu.fanPt) := gV.fwd_lt_iff
    by_cases h : nv.fanPt < w.fwd nu.fanPt
    · rw [decide_eq_true h, decide_eq_true (hlt.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun h' => h (hlt.mp h'))]

private theorem classifyRule_tags {K : Type} {nu nv : CNode K} {w : PosHomeo} {rk : RuleKind}
    (h : classifyRule nu nv w = some rk) :
    match rk with
    | .beta => nu.tag = .lam ∧ nv.tag = .app
    | .ln => nu.tag = .lam ∧ nv.tag = .dupNeg
    | .pa => nu.tag = .dupPos ∧ nv.tag = .app
    | .ann => nu.tag = .dupPos ∧ nv.tag = .dupNeg
    | .comm _ => nu.tag = .dupPos ∧ nv.tag = .dupNeg := by
  unfold classifyRule at h
  cases h1 : nu.tag <;> cases h2 : nv.tag <;> rw [h1, h2] at h <;> try cases h
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · by_cases heq : w.fwd nu.fanPt = nv.fanPt
    · rw [if_pos heq] at h; cases h; exact ⟨rfl, rfl⟩
    · rw [if_neg heq] at h; cases h; exact ⟨rfl, rfl⟩

/-- Post-step fan gauge `γ'` prescribed by `Proof.md` §4 lines 62–65:
    - `COMM`: new `N` (`fr.n0, fr.n1`) gets `γ u`, new `P` (`fr.n2, fr.n3`) gets `γ v`;
    - `LN`/`PA`: new cells get `PosHomeo.id`;
    - `β`/`ANN`: `γ` unchanged. -/
def postStepGauge {Id : Type} [DecidableEq Id] (γ : FanGauge Id) (u v : Id)
    (fr : Fresh4 Id) (rk : RuleKind) : FanGauge Id :=
  match rk with
  | .comm _ => fun i =>
      if i = fr.n0 ∨ i = fr.n1 then γ u
      else if i = fr.n2 ∨ i = fr.n3 then γ v
      else γ i
  | .ln | .pa => fun i =>
      if i = fr.n0 ∨ i = fr.n1 ∨ i = fr.n2 ∨ i = fr.n3 then PosHomeo.id else γ i
  | .beta | .ann => γ

/-- **PILLAR 1 MASTER THEOREM (`Proof.md` §4 lines 62–65)**:
    Simultaneous fan 3-port coordinate gauge transform `(g_P, g_N)` preserves ALL 5 interaction rules
    (`β`, `LN`, `PA`, `ANN`, `COMM`), `ANN`/`COMM` decision, `COMM` high/low orientation, `PN` keys,
    wire costs, and post-step net state up to exact `postStepGauge`! -/
theorem theorem_fan_coord_gauge_preserves_rules_and_cost {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (hWF : NetWF N) (γ : FanGauge Id) (hFO : IsFanOnlyGauge N γ)
    (u v : Id) (fr : Fresh4 Id) (hFr : fr.disjointFrom N)
    (N' : CostNet Id KS.K) (info : StepInfo KS.K)
    (hStep : stepNet bridgeOf KS N u v fr = some (N', info)) :
    let γ' := postStepGauge γ u v fr info.rule
    stepNet bridgeOf KS (gaugeNet γ N) u v fr = some (gaugeNet γ' N', info) ∧
    IsFanOnlyGauge N' γ' := by
  intro γ'
  rcases hWF with ⟨hSym, hNS, hNode⟩
  unfold stepNet at hStep ⊢
  cases hSt1 : stepStage1 bridgeOf KS N u v fr with
  | none => rw [hSt1] at hStep; cases hStep
  | some p1 =>
    rcases p1 with ⟨N1, info1⟩
    rw [hSt1] at hStep; cases hStep
    have hM1_props := stepStage1_preserves_MateSym bridgeOf KS N ⟨hSym, hNS, hNode⟩ u v fr hFr N1 info hSt1
    have hN'_sym : MateSym (contractSockets4 N1.mate) := contractSockets4_preserves_MateSym N1.mate hM1_props.1
    have hN'_ns : NoSocks (contractSockets4 N1.mate) := contractSockets4_NoSocks N1.mate hM1_props.1 hM1_props.2
    unfold stepStage1 at hSt1 ⊢
    cases hNu : N.nodes u with
    | none => rw [hNu] at hSt1; cases hSt1
    | some nu =>
      cases hNv : N.nodes v with
      | none => rw [hNu, hNv] at hSt1; cases hSt1
      | some nv =>
        cases hMe : N.mate (.node u .p0) with
        | none => rw [hNu, hNv, hMe] at hSt1; cases hSt1
        | some e =>
          rw [hNu, hNv, hMe] at hSt1
          by_cases hdst : e.dst = .node v .p0
          · simp only [hdst, ↓reduceIte] at hSt1
            have huv : u ≠ v := fun h => by have := (hSym _ _ hMe).1; rw [hdst, h] at this; exact this rfl
            have hGu : (gaugeNet γ N).nodes u = some (gaugeNode (γ u) nu) := by simp [gaugeNet, hNu]
            have hGv : (gaugeNet γ N).nodes v = some (gaugeNode (γ v) nv) := by simp [gaugeNet, hNv]
            have hGme : (gaugeNet γ N).mate (.node u .p0) =
                some ⟨.node v .p0, (γ u).inv.comp (e.w.comp (γ v)), e.cost⟩ := by
              simp [gaugeNet, gaugeMate, nodePortGauge, hMe, hdst]
            rw [hGu, hGv, hGme]; simp only [↓reduceIte]
            rw [theorem_pn_decision_and_dir_gauge_invariant (γ u) (γ v) nu nv e.w]
            have hDet := detachActive_comm_gauge γ u v huv N.mate hNS hSym
            have hPgEq : ∀ (γ1 : FanGauge Id), (∀ i, N.nodes i ≠ none → γ1 i = γ i) →
                detachActive u v (gaugeMate (nodePortGauge γ) N.mate) =
                gaugeMate (activePortGauge γ1 u v) (detachActive u v N.mate) := by
              intro γ1 hγ1
              rw [hDet]; funext p; unfold gaugeMate
              cases hM0 : detachActive u v N.mate p with
              | none => rfl
              | some e0 =>
                have hM0_sym := detachActive_preserves_MateSym u v huv N.mate hSym hNS ⟨e.w, e.cost, by rw [← hdst]; exact hMe⟩
                have hpeq : ∀ q, (∃ e', detachActive u v N.mate q = some e') →
                    activePortGauge γ u v q = activePortGauge γ1 u v q := by
                  intro q ⟨e', hq⟩
                  cases q with
                  | endcap _ => rfl
                  | sock sid b =>
                    cases b with
                    | true => match sid with | 0 | 1 | 2 | 3 | _ + 4 => simp [detachActive] at hq
                    | false =>
                      match sid with
                      | 0 => exact (hγ1 u (by rw [hNu]; simp)).symm
                      | 1 => exact (hγ1 u (by rw [hNu]; simp)).symm
                      | 2 => exact (hγ1 v (by rw [hNv]; simp)).symm
                      | 3 => exact (hγ1 v (by rw [hNv]; simp)).symm
                      | _ + 4 => simp [detachActive] at hq
                  | node i s =>
                    unfold detachActive at hq
                    by_cases huv' : i = u ∨ i = v
                    · simp [huv'] at hq
                    · simp only [huv', ↓reduceIte] at hq
                      cases hMi : N.mate (.node i s) with
                      | none => rw [hMi] at hq; cases hq
                      | some _ =>
                        have hni := hNode _ _ hMi; dsimp only at hni
                        exact (hγ1 i (fun h => by rw [h] at hni; cases hni)).symm
                dsimp only; rw [hpeq p ⟨e0, hM0⟩, hpeq e0.dst ⟨_, (hM0_sym p e0 hM0).2⟩]
            have hC4 : ∀ (γ1 : FanGauge Id) (M1 : Port Id → Option (HalfEdge Id)),
                MateSym M1 → (∀ sid b, 4 ≤ sid → M1 (.sock sid b) = none) →
                contractSockets4 (gaugeMate (activePortGauge γ1 u v) M1) =
                gaugeMate (nodePortGauge γ1) (contractSockets4 M1) := fun γ1 M1 hM1s hM1ge => by
              rw [contractSockets4_comm_gauge (activePortGauge γ1 u v) rfl rfl rfl rfl M1]
              exact gaugeMate_eq_of_NoSocks _ _ _ (contractSockets4_NoSocks M1 hM1s hM1ge)
                (contractSockets4_preserves_MateSym M1 hM1s) fun q hq => by
                  cases q with | node _ _ => rfl | endcap _ => rfl | sock s b => exact False.elim (hq s b rfl)
            cases hcl : classifyRule nu nv e.w with
            | none => rw [hcl] at hSt1; cases hSt1
            | some rk =>
              rw [hcl] at hSt1
              cases rk with
              | beta =>
                have hPair := Option.some.inj hSt1
                have hN1eq : N1 = _ := (congrArg Prod.fst hPair).symm
                have hInfeq : info = ⟨.beta, none, 1 + e.cost⟩ := (congrArg Prod.snd hPair).symm
                subst hInfeq
                have ⟨htu, htv⟩ := classifyRule_tags hcl
                have hgu : γ u = PosHomeo.id := hFO u nu hNu (by simp [htu, Tag.isOrd])
                have hgv : γ v = PosHomeo.id := hFO v nv hNv (by simp [htv, Tag.isOrd])
                have hw' : (γ u).inv.comp (e.w.comp (γ v)) = e.w := by rw [hgu, hgv]; rfl
                have hnodes : (fun i => if i = u ∨ i = v then none else (gaugeNet γ N).nodes i) =
                              (gaugeNet γ ⟨N1.nodes, contractSockets4 N1.mate⟩).nodes := by
                  rw [hN1eq]; funext i; by_cases h : i = u ∨ i = v <;> simp [gaugeNet, h]
                have hmate : contractSockets4 (linkEdge (linkEdge (detachActive u v (gaugeMate (nodePortGauge γ) N.mate))
                    (.sock 0 true) (.sock 2 true) (bridgeOf ((γ u).inv.comp (e.w.comp (γ v)))) (1 + e.cost))
                    (.sock 1 true) (.sock 3 true) (bridgeOf ((γ u).inv.comp (e.w.comp (γ v)))) (1 + e.cost)) =
                    gaugeMate (nodePortGauge γ) (contractSockets4 N1.mate) := by
                  rw [hPgEq γ (fun _ _ => rfl), hw', ← hC4 γ N1.mate hM1_props.1 hM1_props.2, hN1eq]
                  congr 1; simp only [gaugeMate_linkEdge, activePortGauge, hgu, hgv, PosHomeo.inv_id, PosHomeo.id_comp, PosHomeo.comp_id]
                refine ⟨?_, fun i nd hnd hord => ?_⟩
                · dsimp only [γ', postStepGauge]; congr 1; exact Prod.ext (CostNet.ext hnodes hmate) rfl
                · dsimp only [γ', postStepGauge]; rw [hN1eq] at hnd; dsimp only at hnd
                  by_cases h : i = u ∨ i = v
                  · simp [h] at hnd
                  · simp only [h, ↓reduceIte] at hnd; exact hFO i nd hnd hord
              | ann =>
                have hPair := Option.some.inj hSt1
                have hN1eq : N1 = _ := (congrArg Prod.fst hPair).symm
                have hInfeq : info = ⟨.ann, some (nu.key, nv.key), 1 + e.cost⟩ := (congrArg Prod.snd hPair).symm
                subst hInfeq
                have hnodes : (fun i => if i = u ∨ i = v then none else (gaugeNet γ N).nodes i) =
                              (gaugeNet γ ⟨N1.nodes, contractSockets4 N1.mate⟩).nodes := by
                  rw [hN1eq]; funext i; by_cases h : i = u ∨ i = v <;> simp [gaugeNet, h]
                have hmate : contractSockets4 (linkEdge (linkEdge (detachActive u v (gaugeMate (nodePortGauge γ) N.mate))
                    (.sock 0 true) (.sock 2 true) ((γ u).inv.comp (e.w.comp (γ v))) (1 + e.cost))
                    (.sock 1 true) (.sock 3 true) ((γ u).inv.comp (e.w.comp (γ v))) (1 + e.cost)) =
                    gaugeMate (nodePortGauge γ) (contractSockets4 N1.mate) := by
                  rw [hPgEq γ (fun _ _ => rfl), ← hC4 γ N1.mate hM1_props.1 hM1_props.2, hN1eq]
                  congr 1; simp only [gaugeMate_linkEdge, activePortGauge]
                have hkey : (gaugeNode (γ u) nu).key = nu.key ∧ (gaugeNode (γ v) nv).key = nv.key := by
                  unfold gaugeNode; constructor <;> (split <;> rfl)
                refine ⟨?_, fun i nd hnd hord => ?_⟩
                · dsimp only [γ', postStepGauge]; congr 1
                  apply Prod.ext (CostNet.ext hnodes hmate)
                  simp only [hkey.1, hkey.2]
                · dsimp only [γ', postStepGauge]; rw [hN1eq] at hnd; dsimp only at hnd
                  by_cases h : i = u ∨ i = v
                  · simp [h] at hnd
                  · simp only [h, ↓reduceIte] at hnd; exact hFO i nd hnd hord
              | ln =>
                have hPair := Option.some.inj hSt1
                have hN1eq : N1 = _ := (congrArg Prod.fst hPair).symm
                have hInfeq : info = ⟨.ln, none, 1 + e.cost⟩ := (congrArg Prod.snd hPair).symm
                subst hInfeq
                have ⟨htu, htv⟩ := classifyRule_tags hcl
                have hgu : γ u = PosHomeo.id := hFO u nu hNu (by simp [htu, Tag.isOrd])
                have hgv_pt : ((γ u).inv.comp (e.w.comp (γ v))).bwd (gaugeNode (γ v) nv).fanPt = e.w.bwd nv.fanPt := by
                  simp only [gaugeNode, htv, Tag.isFan, ↓reduceIte, hgu, PosHomeo.inv_id, PosHomeo.id_comp]
                  change e.w.bwd ((γ v).bwd ((γ v).fwd nv.fanPt)) = e.w.bwd nv.fanPt
                  rw [(γ v).bwd_fwd]
                have hgv_k : (gaugeNode (γ v) nv).key = nv.key ∧ (gaugeNode (γ v) nv).origin = nv.origin := by
                  simp [gaugeNode, htv, Tag.isFan]
                have hγ1_ag : ∀ i, N.nodes i ≠ none → γ' i = γ i := fun i hi => by
                  have h0 : i ≠ fr.n0 := fun h => hi (h ▸ hFr.1)
                  have h1 : i ≠ fr.n1 := fun h => hi (h ▸ hFr.2.1)
                  have h2 : i ≠ fr.n2 := fun h => hi (h ▸ hFr.2.2.1)
                  have h3 : i ≠ fr.n3 := fun h => hi (h ▸ hFr.2.2.2)
                  dsimp only [γ', postStepGauge]; simp [h0, h1, h2, h3]
                have hγ1_fr : γ' fr.n0 = PosHomeo.id ∧ γ' fr.n1 = PosHomeo.id ∧ γ' fr.n2 = PosHomeo.id ∧ γ' fr.n3 = PosHomeo.id := by
                  dsimp only [γ', postStepGauge]; simp
                have hγ1_uv : γ' u = PosHomeo.id ∧ γ' v = γ v := ⟨(hγ1_ag u (by rw [hNu]; simp)).trans hgu, hγ1_ag v (by rw [hNv]; simp)⟩
                have hnodes : (fun i =>
                    if i = fr.n0 ∨ i = fr.n1 then some ⟨Tag.lam, PosRat.one, KS.dummy, 0⟩
                    else if i = fr.n2 ∨ i = fr.n3 then some ⟨Tag.dupNeg, PosRat.addNat 1 (((γ u).inv.comp (e.w.comp (γ v))).bwd (gaugeNode (γ v) nv).fanPt), (gaugeNode (γ v) nv).key, (gaugeNode (γ v) nv).origin⟩
                    else if i = u ∨ i = v then none else (gaugeNet γ N).nodes i) =
                    (gaugeNet γ' ⟨N1.nodes, contractSockets4 N1.mate⟩).nodes := by
                  rw [hN1eq]; funext i; dsimp only [gaugeNet]
                  by_cases h01 : i = fr.n0 ∨ i = fr.n1
                  · simp only [h01, ↓reduceIte, Option.map_some, gaugeNode, Tag.isFan, Bool.false_eq_true]
                  · by_cases h23 : i = fr.n2 ∨ i = fr.n3
                    · have hgi : γ' i = PosHomeo.id := by rcases h23 with rfl | rfl; exact hγ1_fr.2.2.1; exact hγ1_fr.2.2.2
                      rw [hgv_pt, hgv_k.1, hgv_k.2]
                      simp only [h01, h23, ↓reduceIte, Option.map_some, gaugeNode, Tag.isFan, hgi]; rfl
                    · by_cases huv' : i = u ∨ i = v
                      · simp only [h01, h23, huv', ↓reduceIte, Option.map_none]
                      · simp only [h01, h23, huv', ↓reduceIte]
                        cases hNi : N.nodes i with
                        | none => rfl
                        | some nd => simp only [Option.map_some, hγ1_ag i (by rw [hNi]; simp)]
                have hmate : contractSockets4 (
                    linkEdge (linkEdge (linkEdge (linkEdge
                      (linkEdge (linkEdge (linkEdge (linkEdge (detachActive u v (gaugeMate (nodePortGauge γ) N.mate))
                        (.node fr.n0 .p0) (.sock 2 true) ((γ u).inv.comp (e.w.comp (γ v))) (1 + e.cost))
                        (.node fr.n1 .p0) (.sock 3 true) ((γ u).inv.comp (e.w.comp (γ v))) (1 + e.cost))
                        (.sock 0 true) (.node fr.n2 .p0) PosHomeo.id (1 + e.cost))
                        (.sock 1 true) (.node fr.n3 .p0) PosHomeo.id (1 + e.cost))
                        (.node fr.n0 .p1) (.node fr.n2 .p1) PosHomeo.id (1 + e.cost))
                        (.node fr.n1 .p1) (.node fr.n2 .p2) PosHomeo.id (1 + e.cost))
                        (.node fr.n0 .p2) (.node fr.n3 .p1) PosHomeo.id (1 + e.cost))
                        (.node fr.n1 .p2) (.node fr.n3 .p2) PosHomeo.id (1 + e.cost)) =
                    gaugeMate (nodePortGauge γ') (contractSockets4 N1.mate) := by
                  rw [hPgEq γ' hγ1_ag, ← hC4 γ' N1.mate hM1_props.1 hM1_props.2, hN1eq]
                  congr 1
                  simp only [gaugeMate_linkEdge, activePortGauge, hγ1_fr.1, hγ1_fr.2.1, hγ1_fr.2.2.1, hγ1_fr.2.2.2,
                    hγ1_uv.1, hγ1_uv.2, hgu, PosHomeo.inv_id, PosHomeo.id_comp, PosHomeo.comp_id]
                refine ⟨?_, fun i nd hnd hord => ?_⟩
                · dsimp only; congr 1; exact Prod.ext (CostNet.ext hnodes hmate) rfl
                · rw [hN1eq] at hnd; dsimp only at hnd
                  by_cases h01 : i = fr.n0 ∨ i = fr.n1
                  · rcases h01 with rfl | rfl; exact hγ1_fr.1; exact hγ1_fr.2.1
                  · by_cases h23 : i = fr.n2 ∨ i = fr.n3
                    · rcases h23 with rfl | rfl; exact hγ1_fr.2.2.1; exact hγ1_fr.2.2.2
                    · by_cases huv' : i = u ∨ i = v
                      · simp [h01, h23, huv'] at hnd
                      · simp only [h01, h23, huv', ↓reduceIte] at hnd
                        rw [hγ1_ag i (by rw [hnd]; simp)]; exact hFO i nd hnd hord
              | pa =>
                have hPair := Option.some.inj hSt1
                have hN1eq : N1 = _ := (congrArg Prod.fst hPair).symm
                have hInfeq : info = ⟨.pa, none, 1 + e.cost⟩ := (congrArg Prod.snd hPair).symm
                subst hInfeq
                have ⟨htu, htv⟩ := classifyRule_tags hcl
                have hgv : γ v = PosHomeo.id := hFO v nv hNv (by simp [htv, Tag.isOrd])
                have hgu_pt : ((γ u).inv.comp (e.w.comp (γ v))).fwd (gaugeNode (γ u) nu).fanPt = e.w.fwd nu.fanPt := by
                  simp only [gaugeNode, htu, Tag.isFan, ↓reduceIte, hgv, PosHomeo.comp_id]
                  change e.w.fwd ((γ u).bwd ((γ u).fwd nu.fanPt)) = e.w.fwd nu.fanPt
                  rw [(γ u).bwd_fwd]
                have hgu_k : (gaugeNode (γ u) nu).key = nu.key ∧ (gaugeNode (γ u) nu).origin = nu.origin := by
                  simp [gaugeNode, htu, Tag.isFan]
                have hγ1_ag : ∀ i, N.nodes i ≠ none → γ' i = γ i := fun i hi => by
                  have h0 : i ≠ fr.n0 := fun h => hi (h ▸ hFr.1)
                  have h1 : i ≠ fr.n1 := fun h => hi (h ▸ hFr.2.1)
                  have h2 : i ≠ fr.n2 := fun h => hi (h ▸ hFr.2.2.1)
                  have h3 : i ≠ fr.n3 := fun h => hi (h ▸ hFr.2.2.2)
                  dsimp only [γ', postStepGauge]; simp [h0, h1, h2, h3]
                have hγ1_fr : γ' fr.n0 = PosHomeo.id ∧ γ' fr.n1 = PosHomeo.id ∧ γ' fr.n2 = PosHomeo.id ∧ γ' fr.n3 = PosHomeo.id := by
                  dsimp only [γ', postStepGauge]; simp
                have hγ1_uv : γ' u = γ u ∧ γ' v = PosHomeo.id := ⟨hγ1_ag u (by rw [hNu]; simp), (hγ1_ag v (by rw [hNv]; simp)).trans hgv⟩
                have hnodes : (fun i =>
                    if i = fr.n0 ∨ i = fr.n1 then some ⟨Tag.app, PosRat.one, KS.dummy, 0⟩
                    else if i = fr.n2 ∨ i = fr.n3 then some ⟨Tag.dupPos, ((γ u).inv.comp (e.w.comp (γ v))).fwd (gaugeNode (γ u) nu).fanPt, (gaugeNode (γ u) nu).key, (gaugeNode (γ u) nu).origin⟩
                    else if i = u ∨ i = v then none else (gaugeNet γ N).nodes i) =
                    (gaugeNet γ' ⟨N1.nodes, contractSockets4 N1.mate⟩).nodes := by
                  rw [hN1eq]; funext i; dsimp only [gaugeNet]
                  by_cases h01 : i = fr.n0 ∨ i = fr.n1
                  · simp only [h01, ↓reduceIte, Option.map_some, gaugeNode, Tag.isFan, Bool.false_eq_true]
                  · by_cases h23 : i = fr.n2 ∨ i = fr.n3
                    · have hgi : γ' i = PosHomeo.id := by rcases h23 with rfl | rfl; exact hγ1_fr.2.2.1; exact hγ1_fr.2.2.2
                      rw [hgu_pt, hgu_k.1, hgu_k.2]
                      simp only [h01, h23, ↓reduceIte, Option.map_some, gaugeNode, Tag.isFan, hgi]; rfl
                    · by_cases huv' : i = u ∨ i = v
                      · simp only [h01, h23, huv', ↓reduceIte, Option.map_none]
                      · simp only [h01, h23, huv', ↓reduceIte]
                        cases hNi : N.nodes i with
                        | none => rfl
                        | some nd => simp only [Option.map_some, hγ1_ag i (by rw [hNi]; simp)]
                have hmate : contractSockets4 (
                    linkEdge (linkEdge (linkEdge (linkEdge
                      (linkEdge (linkEdge (linkEdge (linkEdge (detachActive u v (gaugeMate (nodePortGauge γ) N.mate))
                        (.sock 0 true) (.node fr.n0 .p0) ((γ u).inv.comp (e.w.comp (γ v))) (1 + e.cost))
                        (.sock 1 true) (.node fr.n1 .p0) ((γ u).inv.comp (e.w.comp (γ v))) (1 + e.cost))
                        (.node fr.n2 .p0) (.sock 2 true) PosHomeo.id (1 + e.cost))
                        (.node fr.n3 .p0) (.sock 3 true) PosHomeo.id (1 + e.cost))
                        (.node fr.n2 .p1) (.node fr.n0 .p1) PosHomeo.id (1 + e.cost))
                        (.node fr.n2 .p2) (.node fr.n1 .p1) PosHomeo.id (1 + e.cost))
                        (.node fr.n3 .p1) (.node fr.n0 .p2) PosHomeo.id (1 + e.cost))
                        (.node fr.n3 .p2) (.node fr.n1 .p2) PosHomeo.id (1 + e.cost)) =
                    gaugeMate (nodePortGauge γ') (contractSockets4 N1.mate) := by
                  rw [hPgEq γ' hγ1_ag, ← hC4 γ' N1.mate hM1_props.1 hM1_props.2, hN1eq]
                  congr 1
                  simp only [gaugeMate_linkEdge, activePortGauge, hγ1_fr.1, hγ1_fr.2.1, hγ1_fr.2.2.1, hγ1_fr.2.2.2,
                    hγ1_uv.1, hγ1_uv.2, hgv, PosHomeo.inv_id, PosHomeo.comp_id]
                refine ⟨?_, fun i nd hnd hord => ?_⟩
                · dsimp only; congr 1; exact Prod.ext (CostNet.ext hnodes hmate) rfl
                · rw [hN1eq] at hnd; dsimp only at hnd
                  by_cases h01 : i = fr.n0 ∨ i = fr.n1
                  · rcases h01 with rfl | rfl; exact hγ1_fr.1; exact hγ1_fr.2.1
                  · by_cases h23 : i = fr.n2 ∨ i = fr.n3
                    · rcases h23 with rfl | rfl; exact hγ1_fr.2.2.1; exact hγ1_fr.2.2.2
                    · by_cases huv' : i = u ∨ i = v
                      · simp [h01, h23, huv'] at hnd
                      · simp only [h01, h23, huv', ↓reduceIte] at hnd
                        rw [hγ1_ag i (by rw [hnd]; simp)]; exact hFO i nd hnd hord
              | comm uIsHigh =>
                have hPair := Option.some.inj hSt1
                have hN1eq : N1 = _ := (congrArg Prod.fst hPair).symm
                have hInfeq : info = ⟨.comm uIsHigh, some (nu.key, nv.key), 1 + e.cost⟩ := (congrArg Prod.snd hPair).symm
                subst hInfeq
                have ⟨htu, htv⟩ := classifyRule_tags hcl
                have hnPt : ((γ u).inv.comp (e.w.comp (γ v))).bwd (gaugeNode (γ v) nv).fanPt = (γ u).fwd (e.w.bwd nv.fanPt) := by
                  simp only [gaugeNode, htv, Tag.isFan, ↓reduceIte]
                  change (γ u).fwd (e.w.bwd ((γ v).bwd ((γ v).fwd nv.fanPt))) = (γ u).fwd (e.w.bwd nv.fanPt)
                  rw [(γ v).bwd_fwd]
                have hpPt : ((γ u).inv.comp (e.w.comp (γ v))).fwd (gaugeNode (γ u) nu).fanPt = (γ v).fwd (e.w.fwd nu.fanPt) := by
                  simp only [gaugeNode, htu, Tag.isFan, ↓reduceIte]
                  change (γ v).fwd (e.w.fwd ((γ u).bwd ((γ u).fwd nu.fanPt))) = (γ v).fwd (e.w.fwd nu.fanPt)
                  rw [(γ u).bwd_fwd]
                have hgu_ko : (gaugeNode (γ u) nu).key = nu.key ∧ (gaugeNode (γ u) nu).origin = nu.origin := by simp [gaugeNode, htu, Tag.isFan]
                have hgv_ko : (gaugeNode (γ v) nv).key = nv.key ∧ (gaugeNode (γ v) nv).origin = nv.origin := by simp [gaugeNode, htv, Tag.isFan]
                have hγ1_ag : ∀ i, N.nodes i ≠ none → γ' i = γ i := fun i hi => by
                  have h0 : i ≠ fr.n0 := fun h => hi (h ▸ hFr.1)
                  have h1 : i ≠ fr.n1 := fun h => hi (h ▸ hFr.2.1)
                  have h2 : i ≠ fr.n2 := fun h => hi (h ▸ hFr.2.2.1)
                  have h3 : i ≠ fr.n3 := fun h => hi (h ▸ hFr.2.2.2)
                  dsimp only [γ', postStepGauge]; simp [h0, h1, h2, h3]
                have hγ1_fr : γ' fr.n0 = γ u ∧ γ' fr.n1 = γ u ∧ γ' fr.n2 = γ v ∧ γ' fr.n3 = γ v := by
                  dsimp only [γ', postStepGauge]
                  refine ⟨by simp, by simp, ?_, ?_⟩
                  · simp [fr.h02.symm, fr.h12.symm]
                  · simp [fr.h03.symm, fr.h13.symm]
                have hγ1_uv : γ' u = γ u ∧ γ' v = γ v := ⟨hγ1_ag u (by rw [hNu]; simp), hγ1_ag v (by rw [hNv]; simp)⟩
                have hnodes : (fun i =>
                    if i = fr.n0 then some ⟨Tag.dupNeg, ((γ u).inv.comp (e.w.comp (γ v))).bwd (gaugeNode (γ v) nv).fanPt,
                      if uIsHigh = true then KS.conj (gaugeNode (γ u) nu).key false (gaugeNode (γ v) nv).key else (gaugeNode (γ v) nv).key, (gaugeNode (γ v) nv).origin⟩
                    else if i = fr.n1 then some ⟨Tag.dupNeg, ((γ u).inv.comp (e.w.comp (γ v))).bwd (gaugeNode (γ v) nv).fanPt,
                      if uIsHigh = true then KS.conj (gaugeNode (γ u) nu).key true (gaugeNode (γ v) nv).key else (gaugeNode (γ v) nv).key, (gaugeNode (γ v) nv).origin⟩
                    else if i = fr.n2 then some ⟨Tag.dupPos, ((γ u).inv.comp (e.w.comp (γ v))).fwd (gaugeNode (γ u) nu).fanPt,
                      if uIsHigh = true then (gaugeNode (γ u) nu).key else KS.conj (gaugeNode (γ v) nv).key false (gaugeNode (γ u) nu).key, (gaugeNode (γ u) nu).origin⟩
                    else if i = fr.n3 then some ⟨Tag.dupPos, ((γ u).inv.comp (e.w.comp (γ v))).fwd (gaugeNode (γ u) nu).fanPt,
                      if uIsHigh = true then (gaugeNode (γ u) nu).key else KS.conj (gaugeNode (γ v) nv).key true (gaugeNode (γ u) nu).key, (gaugeNode (γ u) nu).origin⟩
                    else if i = u ∨ i = v then none else (gaugeNet γ N).nodes i) =
                    (gaugeNet γ' ⟨N1.nodes, contractSockets4 N1.mate⟩).nodes := by
                  rw [hN1eq]; funext i; dsimp only [gaugeNet]
                  by_cases h0 : i = fr.n0
                  · subst h0; rw [if_pos rfl, if_pos rfl, hnPt, hgu_ko.1, hgv_ko.1, hgv_ko.2, hγ1_fr.1]; rfl
                  · by_cases h1 : i = fr.n1
                    · subst h1; rw [if_neg h0, if_pos rfl, if_neg h0, if_pos rfl, hnPt, hgu_ko.1, hgv_ko.1, hgv_ko.2, hγ1_fr.2.1]; rfl
                    · by_cases h2 : i = fr.n2
                      · subst h2; rw [if_neg h0, if_neg h1, if_pos rfl, if_neg h0, if_neg h1, if_pos rfl, hpPt, hgu_ko.1, hgu_ko.2, hgv_ko.1, hγ1_fr.2.2.1]; rfl
                      · by_cases h3 : i = fr.n3
                        · subst h3; rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl, if_neg h0, if_neg h1, if_neg h2, if_pos rfl, hpPt, hgu_ko.1, hgu_ko.2, hgv_ko.1, hγ1_fr.2.2.2]; rfl
                        · by_cases huv' : i = u ∨ i = v
                          · simp only [h0, h1, h2, h3, huv', ↓reduceIte, Option.map_none]
                          · simp only [h0, h1, h2, h3, huv', ↓reduceIte]
                            cases hNi : N.nodes i with
                            | none => rfl
                            | some nd => simp only [Option.map_some, hγ1_ag i (by rw [hNi]; simp)]
                have hmate : contractSockets4 (
                    linkEdge (linkEdge (linkEdge (linkEdge
                      (linkEdge (linkEdge (linkEdge (linkEdge (detachActive u v (gaugeMate (nodePortGauge γ) N.mate))
                        (.sock 0 true) (.node fr.n0 .p0) PosHomeo.id (1 + e.cost))
                        (.sock 1 true) (.node fr.n1 .p0) PosHomeo.id (1 + e.cost))
                        (.node fr.n2 .p0) (.sock 2 true) PosHomeo.id (1 + e.cost))
                        (.node fr.n3 .p0) (.sock 3 true) PosHomeo.id (1 + e.cost))
                        (.node fr.n2 .p1) (.node fr.n0 .p1) ((γ u).inv.comp (e.w.comp (γ v))).inv (1 + e.cost))
                        (.node fr.n2 .p2) (.node fr.n1 .p1) ((γ u).inv.comp (e.w.comp (γ v))).inv (1 + e.cost))
                        (.node fr.n3 .p1) (.node fr.n0 .p2) ((γ u).inv.comp (e.w.comp (γ v))).inv (1 + e.cost))
                        (.node fr.n3 .p2) (.node fr.n1 .p2) ((γ u).inv.comp (e.w.comp (γ v))).inv (1 + e.cost)) =
                    gaugeMate (nodePortGauge γ') (contractSockets4 N1.mate) := by
                  rw [hPgEq γ' hγ1_ag, ← hC4 γ' N1.mate hM1_props.1 hM1_props.2, hN1eq]
                  congr 1
                  simp only [gaugeMate_linkEdge, activePortGauge, hγ1_fr.1, hγ1_fr.2.1, hγ1_fr.2.2.1, hγ1_fr.2.2.2,
                    hγ1_uv.1, hγ1_uv.2, PosHomeo.id_comp, PosHomeo.inv_comp_self, PosHomeo.comp_inv, PosHomeo.inv_inv, PosHomeo.comp_assoc]
                refine ⟨?_, fun i nd hnd hord => ?_⟩
                · dsimp only; congr 1
                  apply Prod.ext (CostNet.ext hnodes hmate)
                  simp only [hgu_ko.1, hgv_ko.1]
                · rw [hN1eq] at hnd; dsimp only at hnd
                  by_cases h0 : i = fr.n0
                  · subst h0; simp only [↓reduceIte, Option.some.injEq] at hnd; subst hnd; cases hord
                  · by_cases h1 : i = fr.n1
                    · subst h1; simp only [h0, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; cases hord
                    · by_cases h2 : i = fr.n2
                      · subst h2; simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; cases hord
                      · by_cases h3 : i = fr.n3
                        · subst h3; simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; cases hord
                        · by_cases huv' : i = u ∨ i = v
                          · simp [h0, h1, h2, h3, huv'] at hnd
                          · simp only [h0, h1, h2, h3, huv', ↓reduceIte] at hnd
                            rw [hγ1_ag i (by rw [hnd]; simp)]; exact hFO i nd hnd hord
          · simp only [hdst, ↓reduceIte] at hSt1; cases hSt1

/-- `stepNet` preserves `NetWF` (whenever `fr` is disjoint from `N`). -/
theorem stepNet_preserves_NetWF {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (hWF : NetWF N) (u v : Id) (fr : Fresh4 Id)
    (hFr : fr.disjointFrom N) (N' : CostNet Id KS.K) (info : StepInfo KS.K)
    (hStep : stepNet bridgeOf KS N u v fr = some (N', info)) :
    NetWF N' := by
  unfold stepNet at hStep
  cases hSt1 : stepStage1 bridgeOf KS N u v fr with
  | none => rw [hSt1] at hStep; cases hStep
  | some p1 =>
    rcases p1 with ⟨N1, info1⟩; rw [hSt1] at hStep; cases hStep
    have hM1 := stepStage1_preserves_MateSym bridgeOf KS N hWF u v fr hFr N1 info hSt1
    refine ⟨contractSockets4_preserves_MateSym N1.mate hM1.1,
            contractSockets4_NoSocks N1.mate hM1.1 hM1.2, ?_⟩
    -- Prove `N1.mate` only touches existing nodes of `N1`, then transport through `contractSockets4` using `MateSym`!
    have hPresNodeSym : ∀ (sid : Nat) (M : Port Id → Option (HalfEdge Id)) (P : Id → Prop),
        MateSym M → (∀ p e, M p = some e → match p with | .node i _ => P i | _ => True) →
        (∀ p e, contractSocket sid M p = some e → match p with | .node i _ => P i | _ => True) := by
      intro sid M P hMs hP p e hp
      cases p with
      | endcap _ | sock _ _ => trivial
      | node i s =>
        unfold contractSocket at hp
        have hns : ¬ (Port.node i s = .sock sid false ∨ Port.node i s = .sock sid true) := by rintro (h | h) <;> cases h
        cases hF : M (.sock sid false) with
        | none =>
          rw [hF] at hp
          cases hT : M (.sock sid true) with
          | none => rw [hT] at hp; simp only [hns, ↓reduceIte] at hp; exact hP _ _ hp
          | some eT =>
            rw [hT] at hp; dsimp only at hp
            by_cases h1 : Port.node i s = .sock sid false ∨ Port.node i s = .sock sid true ∨ Port.node i s = eT.dst
            · rw [if_pos h1] at hp; cases hp
            · rw [if_neg h1] at hp; exact hP _ _ hp
        | some eF =>
          rw [hF] at hp
          cases hT : M (.sock sid true) with
          | none =>
            rw [hT] at hp; dsimp only at hp
            by_cases h1 : Port.node i s = .sock sid false ∨ Port.node i s = .sock sid true ∨ Port.node i s = eF.dst
            · rw [if_pos h1] at hp; cases hp
            · rw [if_neg h1] at hp; exact hP _ _ hp
          | some eT =>
            rw [hT] at hp
            by_cases hlp : eF.dst = .sock sid true
            · simp only [hlp, hns, ↓reduceIte] at hp; exact hP _ _ hp
            · simp only [hlp, hns, ↓reduceIte] at hp
              by_cases hxF : Port.node i s = eF.dst
              · have hr := (hMs _ _ hF).2; rw [← hxF] at hr; exact hP _ _ hr
              · by_cases hxT : Port.node i s = eT.dst
                · have hr := (hMs _ _ hT).2; rw [← hxT] at hr; exact hP _ _ hr
                · simp only [hxF, hxT, ↓reduceIte] at hp; exact hP _ _ hp
    have hN1_node : ∀ p e, N1.mate p = some e → match p with | .node i _ => (N1.nodes i).isSome = true | _ => True := by
      intro p e hp
      cases p with
      | endcap _ | sock _ _ => trivial
      | node i s =>
        unfold stepStage1 at hSt1
        cases hNu : N.nodes u with | none => rw [hNu] at hSt1; cases hSt1 | some nu =>
        cases hNv : N.nodes v with | none => rw [hNu, hNv] at hSt1; cases hSt1 | some nv =>
        cases hMe : N.mate (.node u .p0) with | none => rw [hNu, hNv, hMe] at hSt1; cases hSt1 | some e0 =>
          rw [hNu, hNv, hMe] at hSt1
          by_cases hdst : e0.dst = .node v .p0
          · simp only [hdst, ↓reduceIte] at hSt1
            have hDetNode : ∀ i s e', detachActive u v N.mate (.node i s) = some e' →
                ¬ (i = u ∨ i = v) ∧ (N.nodes i).isSome = true := fun i s e' hd => by
              unfold detachActive at hd
              by_cases huv' : i = u ∨ i = v; · simp [huv'] at hd
              · simp only [huv', ↓reduceIte] at hd
                cases hMi : N.mate (.node i s) with | none => rw [hMi] at hd; cases hd | some _ => exact ⟨huv', hWF.2.2 _ _ hMi⟩
            cases hcl : classifyRule nu nv e0.w with
            | none => rw [hcl] at hSt1; cases hSt1
            | some rk =>
              rw [hcl] at hSt1
              cases rk with
              | beta | ann =>
                cases hSt1; simp only [linkEdge, reduceCtorEq, ↓reduceIte] at hp
                have ⟨huv', hni⟩ := hDetNode i s e hp; simp [huv', hni]
              | ln | pa =>
                cases hSt1; dsimp only
                by_cases h01 : i = fr.n0 ∨ i = fr.n1; · rw [if_pos h01]; rfl
                · by_cases h23 : i = fr.n2 ∨ i = fr.n3; · rw [if_neg h01, if_pos h23]; rfl
                  · have h0 : i ≠ fr.n0 := fun h => h01 (Or.inl h); have h1 : i ≠ fr.n1 := fun h => h01 (Or.inr h)
                    have h2 : i ≠ fr.n2 := fun h => h23 (Or.inl h); have h3 : i ≠ fr.n3 := fun h => h23 (Or.inr h)
                    simp only [linkEdge, reduceCtorEq, Port.node.injEq, h0, h1, h2, h3, false_and, ↓reduceIte] at hp
                    have ⟨huv', hni⟩ := hDetNode i s e hp; simp [h01, h23, huv', hni]
              | comm _ =>
                cases hSt1; dsimp only
                by_cases h0 : i = fr.n0; · rw [if_pos h0]; rfl
                · by_cases h1 : i = fr.n1; · rw [if_neg h0, if_pos h1]; rfl
                  · by_cases h2 : i = fr.n2; · rw [if_neg h0, if_neg h1, if_pos h2]; rfl
                    · by_cases h3 : i = fr.n3; · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; rfl
                      · simp only [linkEdge, reduceCtorEq, Port.node.injEq, h0, h1, h2, h3, false_and, ↓reduceIte] at hp
                        have ⟨huv', hni⟩ := hDetNode i s e hp; simp [h0, h1, h2, h3, huv', hni]
          · simp only [hdst, ↓reduceIte] at hSt1; cases hSt1
    have h0s := contractSocket_preserves_MateSym 0 N1.mate hM1.1
    have h1s := contractSocket_preserves_MateSym 1 _ h0s
    have h2s := contractSocket_preserves_MateSym 2 _ h1s
    exact hPresNodeSym 3 _ _ h2s
      (hPresNodeSym 2 _ _ h1s
        (hPresNodeSym 1 _ _ h0s
          (hPresNodeSym 0 _ _ hM1.1 hN1_node)))

/-- A schedule is fresh-valid from `N` if every step's `fr` is disjoint from the live net at that step. -/
def TraceFresh {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) :
    CostNet Id KS.K → List (SchedStep Id) → Prop
  | _, [] => True
  | N, s :: rest =>
    s.fr.disjointFrom N ∧
    ∀ N' info, stepNet bridgeOf KS N s.u s.v s.fr = some (N', info) → TraceFresh bridgeOf KS N' rest

/-- **MULTI-STEP TRACE GAUGE INVARIANCE**:
    Any valid finite trace on `N` replays step-for-step on `gaugeNet γ N` with IDENTICAL `StepInfo` log
    (same rules, same `COMM` orientations, same `PN` keys, same wire costs) and exact final gauge `γ_f`! -/
theorem theorem_fan_coord_gauge_trace_invariant {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) :
    ∀ (tr : List (SchedStep Id)) (N : CostNet Id KS.K) (γ : FanGauge Id)
      (Nf : CostNet Id KS.K) (infos : List (StepInfo KS.K)),
      NetWF N → IsFanOnlyGauge N γ → TraceFresh bridgeOf KS N tr →
      runTrace bridgeOf KS N tr = some (Nf, infos) →
      ∃ γf : FanGauge Id,
        runTrace bridgeOf KS (gaugeNet γ N) tr = some (gaugeNet γf Nf, infos) ∧
        IsFanOnlyGauge Nf γf
  | [], N, γ, Nf, infos, _, hFO, _, hRun => by
    unfold runTrace at hRun; cases hRun
    exact ⟨γ, rfl, hFO⟩
  | s :: rest, N, γ, Nf, infos, hWF, hFO, ⟨hFr, hRestFr⟩, hRun => by
    unfold runTrace at hRun ⊢
    cases hSt : stepNet bridgeOf KS N s.u s.v s.fr with
    | none => rw [hSt] at hRun; cases hRun
    | some p =>
      rcases p with ⟨N1, info1⟩; simp only [hSt] at hRun
      cases hTr : runTrace bridgeOf KS N1 rest with
      | none => simp only [hTr] at hRun; cases hRun
      | some pf =>
        rcases pf with ⟨Nf1, infos1⟩; simp only [hTr] at hRun; cases hRun
        have hG1 := theorem_fan_coord_gauge_preserves_rules_and_cost bridgeOf KS N hWF γ hFO s.u s.v s.fr hFr N1 info1 hSt
        have hWF1 := stepNet_preserves_NetWF bridgeOf KS N hWF s.u s.v s.fr hFr N1 info1 hSt
        rcases theorem_fan_coord_gauge_trace_invariant bridgeOf KS rest N1 (postStepGauge γ s.u s.v s.fr info1.rule)
          Nf infos1 hWF1 hG1.2 (hRestFr N1 info1 hSt) hTr with ⟨γf, hGr, hFOf⟩
        exact ⟨γf, by simp only [hG1.1, hGr], hFOf⟩

/-! =========================================================================
    SECTION 5 (PILLAR 2): POST-`COMM` FRONTIER PROJECTION, PR #8 §4 COST TABLE,
    & VIRTUAL 2-COPY REPLAY (WITH BOUNDARY ⋈ INTERIOR `COMM` VIA FAN GAUGE!)
    ========================================================================= -/

/-- Three-way partition of cells relative to an active frontier (`Proof.md` §4). -/
inductive Zone where
  | inner | boundary | outer
  deriving DecidableEq, Repr

/-- Two-way side partition of ports: boundary `p0` is `.inner`, boundary `p1`/`p2` and endcaps are `.outer`. -/
inductive Side where
  | inner | outer
  deriving DecidableEq, Repr

def portSide {Id : Type} (zone : Id → Zone) : Port Id → Side
  | .node i .p0 => if zone i = .outer then .outer else .inner
  | .node i _   => if zone i = .inner then .inner else .outer
  | .endcap _   => .outer
  | .sock _ _   => .outer

/-- PR #8 §4 Frontier Invariant:
    - Wires connect same-side ports;
    - Inner wires transport `θ` via `e.w.fwd (θ p) = θ e.dst`;
    - Interior `λ` shifts `p1, p2` by `+1`; interior `@` has `1 < θ`;
    - Interior fans have `fanPt < θ` and key in `KS.InSubgen B`;
    - Boundary fans have `fanPt = θ` and key `= hKey`;
    - Ambient generator list `E ++ [hKey] ++ B` is independent under `KS.Indep`. -/
structure FrontierInv {Id : Type} (KS : KeySystem) (N : CostNet Id KS.K)
    (zone : Id → Zone) (θ : Port Id → PosRat) (hKey : KS.K) (B E : List KS.K) : Prop where
  wf        : NetWF N
  sideMatch : ∀ p e, N.mate p = some e → portSide zone p = portSide zone e.dst
  wireTheta : ∀ p e, N.mate p = some e → portSide zone p = .inner → e.w.fwd (θ p) = θ e.dst
  innerLam  : ∀ i nd, N.nodes i = some nd → zone i = .inner → nd.tag = .lam →
    θ (.node i .p1) = PosRat.addNat 1 (θ (.node i .p0)) ∧
    θ (.node i .p2) = PosRat.addNat 1 (θ (.node i .p0))
  innerApp  : ∀ i nd, N.nodes i = some nd → zone i = .inner → nd.tag = .app →
    PosRat.one < θ (.node i .p0) ∧ θ (.node i .p1) = θ (.node i .p0) ∧ θ (.node i .p2) = θ (.node i .p0)
  innerFan  : ∀ i nd, N.nodes i = some nd → zone i = .inner → nd.tag.isFan = true →
    nd.fanPt < θ (.node i .p0) ∧ θ (.node i .p1) = θ (.node i .p0) ∧ θ (.node i .p2) = θ (.node i .p0) ∧
    KS.InSubgen B nd.key
  bdFan     : ∀ i nd, N.nodes i = some nd → zone i = .boundary →
    nd.tag.isFan = true ∧ nd.fanPt = θ (.node i .p0) ∧ nd.key = hKey
  indep     : KS.Indep (E ++ [hKey] ++ B)

/-- **PR #8 §4 LOCAL COST TABLE (ALL 3 BOUNDARY STEP KINDS + PATH-SUM MONOTONICITY)**:
    - Row 1 (exterior socket to ordinary/low-copy principal port): `a + m ≤ a + (1 + m)`;
    - Row 2 (ordinary/low-copy aux port to interior neighbor via cross + new boundary): `b ≤ b + 2 * (1 + m)`;
    - Row 3 (boundary ⋈ boundary `ANN` same-slot splice): `a + m + b ≤ a + (1 + m) + b`. -/
theorem theorem_pr8_section4_local_cost_table (a b m : Nat) :
    (a + m ≤ a + (1 + m)) ∧
    (b ≤ b + 2 * (1 + m)) ∧
    (a + m + b ≤ a + (1 + m) + b) :=
  ⟨by omega, by omega, by omega⟩

theorem theorem_path_cost_sum_mono :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ i, i < xs.length → xs.getD i 0 ≤ ys.getD i 0) →
      xs.foldl (· + ·) 0 ≤ ys.foldl (· + ·) 0 := by
  have hgen : ∀ (xs ys : List Nat) (acc1 acc2 : Nat), acc1 ≤ acc2 → xs.length = ys.length →
      (∀ i, i < xs.length → xs.getD i 0 ≤ ys.getD i 0) →
      xs.foldl (· + ·) acc1 ≤ ys.foldl (· + ·) acc2 := by
    intro xs; induction xs with
    | nil => intro ys acc1 acc2 hacc hlen _; cases ys with | nil => exact hacc | cons _ _ => cases hlen
    | cons x xs ih =>
      intro ys acc1 acc2 hacc hlen hle
      cases ys with
      | nil => cases hlen
      | cons y ys =>
        have h0 : x ≤ y := hle 0 (by simp)
        exact ih ys (acc1 + x) (acc2 + y) (Nat.add_le_add hacc h0) (Nat.succ.inj hlen)
          (fun i hi => hle (i + 1) (by simp at hi ⊢; omega))
  intro xs ys hlen hle; exact hgen xs ys 0 0 (Nat.le_refl 0) hlen hle

/-- Resting (non-boundary, non-socket) port predicate for virtual frontier walks. -/
def isRestPort {Id : Type} (zone : Id → Zone) : Port Id → Bool
  | .node i _ => decide (zone i ≠ .boundary)
  | .endcap _ => true
  | .sock _ _ => false

/-- Inductive frontier walk in `M` with copy tag `sp : Option Bool` (`none` = outer, `some b` = inner copy `b`),
    crossing boundary fans (`p0 ↔ p1/p2`) and contraction sockets (`sock sid b ↔ sock sid (!b)`),
    composing weights in diagram order and summing wire costs. -/
inductive FWalk {Id : Type} (M : Port Id → Option (HalfEdge Id)) (zone : Id → Zone) :
    Port Id → Option Bool → Port Id → Option Bool → PosHomeo → Nat → Prop where
  | stop {p q : Port Id} {sp : Option Bool} {w : PosHomeo} {c : Nat}
      (he : M p = some ⟨q, w, c⟩) (hq : isRestPort zone q = true) :
      FWalk M zone p sp q sp w c
  | crossBdIn {p q : Port Id} {b : Id} {copy : Bool} {sq : Option Bool}
      {w1 w2 : PosHomeo} {c1 c2 : Nat}
      (he : M p = some ⟨.node b .p0, w1, c1⟩) (hb : zone b = .boundary)
      (hrest : FWalk M zone (.node b (if copy then .p2 else .p1)) none q sq w2 c2) :
      FWalk M zone p (some copy) q sq (w1.comp w2) (c1 + c2)
  | crossBdOut {p q : Port Id} {b : Id} {s : Slot} {sq : Option Bool}
      {w1 w2 : PosHomeo} {c1 c2 : Nat}
      (he : M p = some ⟨.node b s, w1, c1⟩) (hb : zone b = .boundary)
      (hs : s = .p1 ∨ s = .p2)
      (hrest : FWalk M zone (.node b .p0) (some (s == .p2)) q sq w2 c2) :
      FWalk M zone p none q sq (w1.comp w2) (c1 + c2)
  | crossSock {p q : Port Id} {sid : Nat} {b : Bool} {sp sq : Option Bool}
      {w1 w2 : PosHomeo} {c1 c2 : Nat}
      (he : M p = some ⟨.sock sid b, w1, c1⟩)
      (hrest : FWalk M zone (.sock sid (!b)) sp q sq w2 c2) :
      FWalk M zone p sp q sq (w1.comp w2) (c1 + c2)

theorem FWalk_det {Id : Type} {M : Port Id → Option (HalfEdge Id)} {zone : Id → Zone}
    {p q1 q2 : Port Id} {sp sq1 sq2 : Option Bool} {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (h1 : FWalk M zone p sp q1 sq1 w1 c1) (h2 : FWalk M zone p sp q2 sq2 w2 c2) :
    q1 = q2 ∧ sq1 = sq2 ∧ w1 = w2 ∧ c1 = c2 := by
  induction h1 generalizing q2 sq2 w2 c2 with
  | stop he hq =>
    cases h2 with
    | stop he2 _ => rw [he] at he2; cases he2; exact ⟨rfl, rfl, rfl, rfl⟩
    | crossBdIn he2 hb _ =>
      rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; rw [hd] at hq
      simp [isRestPort, hb] at hq
    | crossBdOut he2 hb _ _ =>
      rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; rw [hd] at hq
      simp [isRestPort, hb] at hq
    | crossSock he2 _ =>
      rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; rw [hd] at hq
      simp [isRestPort] at hq
  | crossBdIn he hb hrest ih =>
    cases h2 with
    | stop he2 hq2 =>
      rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; rw [← hd] at hq2
      simp [isRestPort, hb] at hq2
    | crossBdIn he2 _ hrest2 =>
      rw [he] at he2
      have hdst := halfEdge_some_dst_eq he2; dsimp only at hdst; cases hdst
      have hw := Option.some.inj (congrArg (Option.map HalfEdge.w) he2); dsimp only at hw
      have hc := Option.some.inj (congrArg (Option.map HalfEdge.cost) he2); dsimp only at hc
      rcases ih hrest2 with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, congrArg (PosHomeo.comp · _) hw, congrArg (· + _) hc⟩
    | crossSock he2 _ => rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; cases hd
  | crossBdOut he hb hs hrest ih =>
    cases h2 with
    | stop he2 hq2 =>
      rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; rw [← hd] at hq2
      simp [isRestPort, hb] at hq2
    | crossBdOut he2 _ _ hrest2 =>
      rw [he] at he2
      have hdst := halfEdge_some_dst_eq he2; dsimp only at hdst; cases hdst
      have hw := Option.some.inj (congrArg (Option.map HalfEdge.w) he2); dsimp only at hw
      have hc := Option.some.inj (congrArg (Option.map HalfEdge.cost) he2); dsimp only at hc
      rcases ih hrest2 with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, congrArg (PosHomeo.comp · _) hw, congrArg (· + _) hc⟩
    | crossSock he2 _ => rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; cases hd
  | crossSock he hrest ih =>
    cases h2 with
    | stop he2 hq2 =>
      rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; rw [← hd] at hq2
      simp [isRestPort] at hq2
    | crossBdIn he2 _ _ => rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; cases hd
    | crossBdOut he2 _ _ _ => rw [he] at he2; have hd := halfEdge_some_dst_eq he2; dsimp only at hd; cases hd
    | crossSock he2 hrest2 =>
      rw [he] at he2
      have hdst := halfEdge_some_dst_eq he2; dsimp only at hdst; cases hdst
      have hw := Option.some.inj (congrArg (Option.map HalfEdge.w) he2); dsimp only at hw
      have hc := Option.some.inj (congrArg (Option.map HalfEdge.cost) he2); dsimp only at hc
      rcases ih hrest2 with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, congrArg (PosHomeo.comp · _) hw, congrArg (· + _) hc⟩

private theorem contractSocket_eq_of_ne {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) (p : Port Id) (e : HalfEdge Id)
    (hp : M p = some e)
    (hpn : p ≠ .sock sid false ∧ p ≠ .sock sid true)
    (hdn : e.dst ≠ .sock sid false ∧ e.dst ≠ .sock sid true) :
    contractSocket sid M p = some e := by
  have hns : ¬ (p = .sock sid false ∨ p = .sock sid true) := by rintro (h | h); exact hpn.1 h; exact hpn.2 h
  unfold contractSocket
  cases hF : M (.sock sid false) with
  | none =>
    cases hT : M (.sock sid true) with
    | none => simp only [hns, ↓reduceIte, hp]
    | some eT =>
      have hpT : p ≠ eT.dst := fun h => by
        have hr := (hM _ _ hT).2; rw [← h, hp] at hr; exact hdn.2 (halfEdge_some_dst_eq hr)
      have h1 : ¬ (p = .sock sid false ∨ p = .sock sid true ∨ p = eT.dst) := by
        rintro (h | h | h); exact hpn.1 h; exact hpn.2 h; exact hpT h
      simp only [h1, ↓reduceIte, hp]
  | some eF =>
    have hpF : p ≠ eF.dst := fun h => by
      have hr := (hM _ _ hF).2; rw [← h, hp] at hr; exact hdn.1 (halfEdge_some_dst_eq hr)
    cases hT : M (.sock sid true) with
    | none =>
      have h1 : ¬ (p = .sock sid false ∨ p = .sock sid true ∨ p = eF.dst) := by
        rintro (h | h | h); exact hpn.1 h; exact hpn.2 h; exact hpF h
      simp only [h1, ↓reduceIte, hp]
    | some eT =>
      have hpT : p ≠ eT.dst := fun h => by
        have hr := (hM _ _ hT).2; rw [← h, hp] at hr; exact hdn.2 (halfEdge_some_dst_eq hr)
      by_cases hlp : eF.dst = .sock sid true
      · simp only [hlp, hns, ↓reduceIte, hp]
      · simp only [hlp, hns, hpF, hpT, ↓reduceIte, hp]

private theorem contractSocket_splice {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) (p r : Port Id) (b : Bool)
    (w1 w2 : PosHomeo) (c1 c2 : Nat)
    (hpn : p ≠ .sock sid false ∧ p ≠ .sock sid true)
    (hp : M p = some ⟨.sock sid b, w1, c1⟩)
    (hs : M (.sock sid (!b)) = some ⟨r, w2, c2⟩)
    (hrn : r ≠ .sock sid b) :
    contractSocket sid M p = some ⟨r, w1.comp w2, c1 + c2⟩ := by
  have hns : ¬ (p = .sock sid false ∨ p = .sock sid true) := by rintro (h | h); exact hpn.1 h; exact hpn.2 h
  have hrev := (hM _ _ hp).2
  unfold contractSocket
  cases b with
  | false =>
    simp only [Bool.not_false] at hs
    rw [hrev, hs]; dsimp only
    rw [if_neg hpn.2, if_neg hns, if_pos rfl, PosHomeo.inv_inv]
  | true =>
    simp only [Bool.not_true] at hs
    rw [hs, hrev]; dsimp only
    have hpr : p ≠ r := fun h => by
      have hr2 := (hM _ _ hs).2; rw [← h, hp] at hr2
      have hbad := halfEdge_some_dst_eq hr2; dsimp only at hbad; cases hbad
    rw [if_neg hrn, if_neg hns, if_neg hpr, if_pos rfl, PosHomeo.inv_inv, Nat.add_comm c2 c1]

private theorem FWalk_contractSocket_to_aux {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) (zone : Id → Zone)
    {p q : Port Id} {sp sq : Option Bool} {w : PosHomeo} {c : Nat}
    (hw : FWalk M zone p sp q sq w c) :
    ((p ≠ .sock sid false ∧ p ≠ .sock sid true) →
      FWalk (contractSocket sid M) zone p sp q sq w c) ∧
    (∀ b p0 w0 c0, p = .sock sid (!b) →
      p0 ≠ .sock sid false ∧ p0 ≠ .sock sid true →
      M p0 = some ⟨.sock sid b, w0, c0⟩ →
      FWalk (contractSocket sid M) zone p0 sp q sq (w0.comp w) (c0 + c)) := by
  induction hw with
  | @stop p q sp w c he hq =>
    constructor
    · intro hpn
      have hdn : q ≠ Port.sock sid false ∧ q ≠ Port.sock sid true :=
        ⟨fun h => (by rw [h] at hq; cases hq), fun h => (by rw [h] at hq; cases hq)⟩
      exact FWalk.stop (contractSocket_eq_of_ne sid M hM p ⟨q, w, c⟩ he hpn hdn) hq
    · intro b p0 w0 c0 hp hp0n hp0
      rw [hp] at he
      have hrn : q ≠ Port.sock sid b := fun h => by rw [h] at hq; cases hq
      exact FWalk.stop (contractSocket_splice sid M hM p0 q b w0 w c0 c hp0n hp0 he hrn) hq
  | @crossBdIn p q bd copy sq w1 w2 c1 c2 he hb _ ih =>
    constructor
    · intro hpn
      have hdn : Port.node bd .p0 ≠ Port.sock sid false ∧ Port.node bd .p0 ≠ Port.sock sid true :=
        ⟨fun h => (by cases h), fun h => (by cases h)⟩
      exact FWalk.crossBdIn (contractSocket_eq_of_ne sid M hM _ _ he hpn hdn) hb
        (ih.1 ⟨fun h => (by cases h), fun h => (by cases h)⟩)
    · intro b p0 w0 c0 hp hp0n hp0
      rw [hp] at he
      have hrn : Port.node bd .p0 ≠ Port.sock sid b := fun h => by cases h
      rw [← PosHomeo.comp_assoc, ← Nat.add_assoc]
      exact FWalk.crossBdIn (contractSocket_splice sid M hM p0 _ b w0 w1 c0 c1 hp0n hp0 he hrn) hb
        (ih.1 ⟨fun h => (by cases h), fun h => (by cases h)⟩)
  | @crossBdOut p q bd s sq w1 w2 c1 c2 he hb hs _ ih =>
    constructor
    · intro hpn
      have hdn : Port.node bd s ≠ Port.sock sid false ∧ Port.node bd s ≠ Port.sock sid true :=
        ⟨fun h => (by cases h), fun h => (by cases h)⟩
      exact FWalk.crossBdOut (contractSocket_eq_of_ne sid M hM _ _ he hpn hdn) hb hs
        (ih.1 ⟨fun h => (by cases h), fun h => (by cases h)⟩)
    · intro b p0 w0 c0 hp hp0n hp0
      rw [hp] at he
      have hrn : Port.node bd s ≠ Port.sock sid b := fun h => by cases h
      rw [← PosHomeo.comp_assoc, ← Nat.add_assoc]
      exact FWalk.crossBdOut (contractSocket_splice sid M hM p0 _ b w0 w1 c0 c1 hp0n hp0 he hrn) hb hs
        (ih.1 ⟨fun h => (by cases h), fun h => (by cases h)⟩)
  | @crossSock p q sid' b' sp sq w1 w2 c1 c2 he hrest ih =>
    constructor
    · intro hpn
      by_cases hsid : sid' = sid
      · subst hsid; exact ih.2 b' p w1 c1 rfl hpn he
      · have hdn : (Port.sock sid' b' : Port Id) ≠ .sock sid false ∧ (Port.sock sid' b' : Port Id) ≠ .sock sid true :=
          ⟨fun h => hsid (Port.sock.inj h).1, fun h => hsid (Port.sock.inj h).1⟩
        exact FWalk.crossSock (contractSocket_eq_of_ne sid M hM _ _ he hpn hdn)
          (ih.1 ⟨fun h => hsid (Port.sock.inj h).1, fun h => hsid (Port.sock.inj h).1⟩)
    · intro b p0 w0 c0 hp hp0n hp0
      rw [hp] at he
      by_cases hsid : sid' = sid
      · subst hsid
        have hbne : b' ≠ !b := fun h => (hM _ _ he).1 (by rw [h])
        have hbeq : b' = b := by cases b <;> cases b' <;> simp_all
        subst hbeq
        have hr1 := (hM _ _ hp0).2; have hr2 := (hM _ _ he).2
        rw [hr1] at hr2; have hbad := halfEdge_some_dst_eq hr2; dsimp only at hbad
        cases b' <;> simp only [Bool.not_false, Bool.not_true] at hbad
        · exact False.elim (hp0n.2 hbad)
        · exact False.elim (hp0n.1 hbad)
      · have hrn : (Port.sock sid' b' : Port Id) ≠ .sock sid b := fun h => hsid (Port.sock.inj h).1
        rw [← PosHomeo.comp_assoc, ← Nat.add_assoc]
        exact FWalk.crossSock (contractSocket_splice sid M hM p0 _ b w0 w1 c0 c1 hp0n hp0 he hrn)
          (ih.1 ⟨fun h => hsid (Port.sock.inj h).1, fun h => hsid (Port.sock.inj h).1⟩)

/-- **Exact invariance of `FWalk` under `contractSocket` (`M → contractSocket sid M`)!** -/
theorem FWalk_contractSocket_to {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) (zone : Id → Zone)
    {p q : Port Id} {sp sq : Option Bool} {w : PosHomeo} {c : Nat}
    (hw : FWalk M zone p sp q sq w c) (hpn : p ≠ .sock sid false ∧ p ≠ .sock sid true) :
    FWalk (contractSocket sid M) zone p sp q sq w c :=
  (FWalk_contractSocket_to_aux sid M hM zone hw).1 hpn

/-- **Exact reverse invariance of `FWalk` under `contractSocket` (`contractSocket sid M → M`)!** -/
theorem FWalk_contractSocket_from {Id : Type} [DecidableEq Id] (sid : Nat)
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) (zone : Id → Zone)
    {p q : Port Id} {sp sq : Option Bool} {w : PosHomeo} {c : Nat}
    (hw : FWalk (contractSocket sid M) zone p sp q sq w c) :
    FWalk M zone p sp q sq w c := by
  have hstep : ∀ (x : Port Id) (e : HalfEdge Id), contractSocket sid M x = some e →
      M x = some e ∨ ∃ (b : Bool) (w1 w2 : PosHomeo) (c1 c2 : Nat),
        M x = some ⟨.sock sid b, w1, c1⟩ ∧ M (.sock sid (!b)) = some ⟨e.dst, w2, c2⟩ ∧
        e.w = w1.comp w2 ∧ e.cost = c1 + c2 := by
    intro x e hx; unfold contractSocket at hx
    cases hF : M (.sock sid false) with
    | none =>
      rw [hF] at hx
      cases hT : M (.sock sid true) with
      | none =>
        rw [hT] at hx; dsimp only at hx
        by_cases h1 : x = .sock sid false ∨ x = .sock sid true; · rw [if_pos h1] at hx; cases hx
        · rw [if_neg h1] at hx; exact Or.inl hx
      | some eT =>
        rw [hT] at hx; dsimp only at hx
        by_cases h1 : x = .sock sid false ∨ x = .sock sid true ∨ x = eT.dst; · rw [if_pos h1] at hx; cases hx
        · rw [if_neg h1] at hx; exact Or.inl hx
    | some eF =>
      rw [hF] at hx
      cases hT : M (.sock sid true) with
      | none =>
        rw [hT] at hx; dsimp only at hx
        by_cases h1 : x = .sock sid false ∨ x = .sock sid true ∨ x = eF.dst; · rw [if_pos h1] at hx; cases hx
        · rw [if_neg h1] at hx; exact Or.inl hx
      | some eT =>
        rw [hT] at hx; dsimp only at hx
        by_cases hlp : eF.dst = .sock sid true
        · rw [if_pos hlp] at hx
          by_cases h1 : x = .sock sid false ∨ x = .sock sid true; · rw [if_pos h1] at hx; cases hx
          · rw [if_neg h1] at hx; exact Or.inl hx
        · rw [if_neg hlp] at hx
          by_cases h1 : x = .sock sid false ∨ x = .sock sid true; · rw [if_pos h1] at hx; cases hx
          · rw [if_neg h1] at hx
            by_cases hxF : x = eF.dst
            · rw [if_pos hxF] at hx; subst hxF; cases hx
              exact Or.inr ⟨false, eF.w.inv, eT.w, eF.cost, eT.cost, (hM _ _ hF).2, hT, rfl, rfl⟩
            · rw [if_neg hxF] at hx
              by_cases hxT : x = eT.dst
              · rw [if_pos hxT] at hx; subst hxT; cases hx
                exact Or.inr ⟨true, eT.w.inv, eF.w, eT.cost, eF.cost, (hM _ _ hT).2, hF, rfl, Nat.add_comm _ _⟩
              · rw [if_neg hxT] at hx; exact Or.inl hx
  induction hw with
  | stop he hq =>
    rcases hstep _ _ he with h0 | ⟨b, w1, w2, c1, c2, h1, h2, hw', hc'⟩
    · exact FWalk.stop h0 hq
    · dsimp only at hw' hc'; rw [hw', hc']; exact FWalk.crossSock h1 (FWalk.stop h2 hq)
  | crossBdIn he hb _ ih =>
    rcases hstep _ _ he with h0 | ⟨b, w1, w2, c1, c2, h1, h2, hw', hc'⟩
    · exact FWalk.crossBdIn h0 hb ih
    · dsimp only at hw' hc'; rw [hw', hc', PosHomeo.comp_assoc, Nat.add_assoc]; exact FWalk.crossSock h1 (FWalk.crossBdIn h2 hb ih)
  | crossBdOut he hb hs _ ih =>
    rcases hstep _ _ he with h0 | ⟨b, w1, w2, c1, c2, h1, h2, hw', hc'⟩
    · exact FWalk.crossBdOut h0 hb hs ih
    · dsimp only at hw' hc'; rw [hw', hc', PosHomeo.comp_assoc, Nat.add_assoc]; exact FWalk.crossSock h1 (FWalk.crossBdOut h2 hb hs ih)
  | crossSock he _ ih =>
    rcases hstep _ _ he with h0 | ⟨b, w1, w2, c1, c2, h1, h2, hw', hc'⟩
    · exact FWalk.crossSock h0 ih
    · dsimp only at hw' hc'; rw [hw', hc', PosHomeo.comp_assoc, Nat.add_assoc]; exact FWalk.crossSock h1 (FWalk.crossSock h2 ih)

/-- **4-socket contraction preserves `FWalk` identically on all non-socket resting ports!** -/
theorem FWalk_contractSockets4_iff {Id : Type} [DecidableEq Id]
    (M : Port Id → Option (HalfEdge Id)) (hM : MateSym M) (zone : Id → Zone)
    {p q : Port Id} {sp sq : Option Bool} {w : PosHomeo} {c : Nat}
    (hpns : ∀ sid b, p ≠ .sock sid b) :
    FWalk (contractSockets4 M) zone p sp q sq w c ↔ FWalk M zone p sp q sq w c := by
  have h0 := contractSocket_preserves_MateSym 0 M hM
  have h1 := contractSocket_preserves_MateSym 1 _ h0
  have h2 := contractSocket_preserves_MateSym 2 _ h1
  unfold contractSockets4
  constructor
  · intro hw
    exact FWalk_contractSocket_from 0 _ hM zone
      (FWalk_contractSocket_from 1 _ h0 zone
        (FWalk_contractSocket_from 2 _ h1 zone
          (FWalk_contractSocket_from 3 _ h2 zone hw)))
  · intro hw
    exact FWalk_contractSocket_to 3 _ h2 zone
      (FWalk_contractSocket_to 2 _ h1 zone
        (FWalk_contractSocket_to 1 _ h0 zone
          (FWalk_contractSocket_to 0 _ hM zone hw ⟨hpns 0 false, hpns 0 true⟩)
          ⟨hpns 1 false, hpns 1 true⟩)
        ⟨hpns 2 false, hpns 2 true⟩)
      ⟨hpns 3 false, hpns 3 true⟩

/-! ### Part 5.2: Virtual 2-Copy Representation & Post-`COMM` Boundary ⋈ Interior `COMM` Theorem -/

/-- Node identifiers of the virtual 2-copy net (`virtual.py` `refs` model). -/
inductive VId (Id : Type) where
  | ext (id : Id)
  | inC (copy : Bool) (id : Id)
  deriving DecidableEq, Repr

/-- Reference entry mapping a real cell to its virtual counterpart(s). -/
inductive RefEntry (Id : Type) where
  | outer (vid : VId Id)
  | inner (v0 v1 : VId Id)
  | boundary
  deriving DecidableEq, Repr

/-- Map a resting `(realPort, copyTag)` to its unique virtual port. -/
def vportOf {Id : Type} (ref : Id → RefEntry Id) : Port Id → Option Bool → Option (Port (VId Id))
  | .endcap k, none => some (.endcap k)
  | .node i s, none => match ref i with | .outer vid => some (.node vid s) | _ => none
  | .node i s, some b => match ref i with | .inner v0 v1 => some (.node (if b then v1 else v0) s) | _ => none
  | _, _ => none

/-- Conjugate a cell's key by `KS.conj hKey copy` if it is a fan (leaves ordinary cells untouched). -/
def conjNode (KS : KeySystem) (hKey : KS.K) (copy : Bool) (nd : CNode KS.K) : CNode KS.K :=
  if nd.tag.isFan then ⟨nd.tag, nd.fanPt, KS.conj hKey copy nd.key, nd.origin⟩ else nd

/-- **Virtual 2-Copy Simulation Invariant (`Proof.md` §4)**:
    Relates the real post-`COMM` net `N` (with exterior-fan coordinate gauge `γ`) to the virtual 2-copy net `V`:
    - `N` satisfies `FrontierInv`; `V` is `NetWF`; `γ` is supported ONLY on `.outer` fans;
    - Every `.outer` cell matches `V` via `gaugeNode (γ i)`;
    - Every `.inner` cell matches BOTH virtual copies `v0, v1` via `conjNode KS hKey false/true`;
    - Every `FWalk` in `gaugeNet γ N` projects to an EXACT-weight virtual edge in `V` with `cVirt ≤ cReal`! -/
structure VirtualSim {Id : Type} (KS : KeySystem) (N : CostNet Id KS.K) (V : CostNet (VId Id) KS.K)
    (zone : Id → Zone) (θ : Port Id → PosRat) (hKey : KS.K) (B E : List KS.K)
    (ref : Id → RefEntry Id) (γ : FanGauge Id) : Prop where
  fInv       : FrontierInv KS N zone θ hKey B E
  vWF        : NetWF V
  gaugeOuter : IsFanOnlyGauge N γ ∧ (∀ i, zone i ≠ .outer → γ i = PosHomeo.id)
  refOuter   : ∀ i, zone i = .outer → ∃ vid, ref i = .outer vid ∧ V.nodes vid = (N.nodes i).map (gaugeNode (γ i))
  refInner   : ∀ i, zone i = .inner → ∃ v0 v1, ref i = .inner v0 v1 ∧ v0 ≠ v1 ∧
    (∀ b nd, N.nodes i = some nd → V.nodes (if b then v1 else v0) = some (conjNode KS hKey b nd))
  refBd      : ∀ i, zone i = .boundary → ref i = .boundary
  wireToV    : ∀ p sp q sq w cReal, isRestPort zone p = true → isRestPort zone q = true →
    FWalk (gaugeNet γ N).mate zone p sp q sq w cReal →
    ∃ vp vq cVirt, vportOf ref p sp = some vp ∧ vportOf ref q sq = some vq ∧
      V.mate vp = some ⟨vq, w, cVirt⟩ ∧ cVirt ≤ cReal
  wireFromV  : ∀ vp vq w cVirt, V.mate vp = some ⟨vq, w, cVirt⟩ →
    ∃ p sp q sq cReal, isRestPort zone p = true ∧ isRestPort zone q = true ∧
      vportOf ref p sp = some vp ∧ vportOf ref q sq = some vq ∧
      FWalk (gaugeNet γ N).mate zone p sp q sq w cReal ∧ cVirt ≤ cReal

/-- **PILLAR 2 HEADLINE THEOREM (`Proof.md` §4 — Boundary ⋈ Interior `COMM` via Fan Coordinate Change)**:
    When a boundary fan `b` (point `= θ`, key `= hKey`) meets an interior fan `f` (point `< θ`, key in `B`)
    across main wire `w` of cost `m` (in EITHER polarity `bdPos ⋈ inNeg` or `inPos ⋈ bdNeg`):
    1. `COMM` is **FORCED** with the boundary fan on the HIGH side and the interior fan on the LOW side;
    2. `KS.PairGood nu.key nv.key` holds, so **NO boundary ⋈ interior `COMM` is EVER bad** (`¬ IsBadComm`);
    3. Applying the exact fan coordinate gauge `w` (Polarity A) or `w.inv` (Polarity B) to the two newly-exterior
       low copies recovers:
       - Exact virtual copy node match (`gaugeNode g lowNode_i = conjNode KS hKey i innerNode`),
       - Exact old principal wire weight `w` with cost `1 + m ≥ m` (PR #8 §4 Row 1: `a + m ≤ a + (1 + m)`),
       - Exact cross-wire cancellation to `PosHomeo.id` with cost `2 * (1 + m) ≥ 0` (PR #8 §4 Row 2: `b ≤ b + 2 * (1 + m)`),
       - Exact boundary invariant (`fanPt = θ`, `key = hKey`) on the two new boundary fans! -/
theorem theorem_postComm_boundary_comm_matches_virtual_copy_via_gauge {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (zone : Id → Zone) (θ : Port Id → PosRat) (hKey : KS.K) (B E : List KS.K)
    (hInv : FrontierInv KS N zone θ hKey B E)
    (u v : Id) (fr : Fresh4 Id) (hFr : fr.disjointFrom N)
    (nu nv : CNode KS.K) (e : HalfEdge Id)
    (hNu : N.nodes u = some nu) (hNv : N.nodes v = some nv)
    (hMe : N.mate (.node u .p0) = some e) (hdst : e.dst = .node v .p0)
    (hTag : nu.tag = .dupPos ∧ nv.tag = .dupNeg)
    (hPol : (zone u = .boundary ∧ zone v = .inner) ∨ (zone u = .inner ∧ zone v = .boundary)) :
    let cStep := 1 + e.cost
    ∃ (N1 : CostNet Id KS.K) (info : StepInfo KS.K) (uIsHigh : Bool),
      stepStage1 bridgeOf KS N u v fr = some (N1, info) ∧
      info = ⟨.comm uIsHigh, some (nu.key, nv.key), cStep⟩ ∧
      ¬ IsBadComm KS info ∧
      -- Polarity A (`u` boundary high, `v` interior low): gauge `w` on low copies `fr.n0, fr.n1`
      ((zone u = .boundary ∧ zone v = .inner) →
        uIsHigh = true ∧
        let γA : FanGauge Id := fun i => if i = fr.n0 ∨ i = fr.n1 then e.w else PosHomeo.id
        let M1g := gaugeMate (activePortGauge γA u v) N1.mate
        N1.nodes fr.n0 = some ⟨.dupNeg, e.w.bwd nv.fanPt, KS.conj hKey false nv.key, nv.origin⟩ ∧
        N1.nodes fr.n1 = some ⟨.dupNeg, e.w.bwd nv.fanPt, KS.conj hKey true nv.key, nv.origin⟩ ∧
        (∀ copy : Bool,
          let nid := if copy then fr.n1 else fr.n0
          (N1.nodes nid).map (gaugeNode (γA nid)) = some (conjNode KS hKey copy nv)) ∧
        -- New boundary fans `fr.n2, fr.n3` sit at exact `θ(v.p1) = θ(v.p2)` with key `hKey`
        N1.nodes fr.n2 = some ⟨.dupPos, θ (.node v .p1), hKey, nu.origin⟩ ∧
        N1.nodes fr.n3 = some ⟨.dupPos, θ (.node v .p2), hKey, nu.origin⟩ ∧
        -- Principal wire recovery `w` (PR #8 §4 Row 1 cost: `e.cost ≤ cStep`)
        M1g (.sock 0 true) = some ⟨.node fr.n0 .p0, e.w, cStep⟩ ∧
        M1g (.sock 1 true) = some ⟨.node fr.n1 .p0, e.w, cStep⟩ ∧
        -- Cross-wire cancellation to `PosHomeo.id` (PR #8 §4 Row 2 cost: `0 ≤ 2 * cStep`)
        M1g (.node fr.n0 .p1) = some ⟨.node fr.n2 .p1, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n0 .p2) = some ⟨.node fr.n3 .p1, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n1 .p1) = some ⟨.node fr.n2 .p2, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n1 .p2) = some ⟨.node fr.n3 .p2, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n2 .p0) = some ⟨.sock 2 true, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n3 .p0) = some ⟨.sock 3 true, PosHomeo.id, cStep⟩ ∧
        (∀ a b, a + e.cost ≤ a + cStep ∧ b ≤ b + 2 * cStep)) ∧
      -- Polarity B (`v` boundary high, `u` interior low): gauge `w.inv` on low copies `fr.n2, fr.n3`
      ((zone u = .inner ∧ zone v = .boundary) →
        uIsHigh = false ∧
        let γB : FanGauge Id := fun i => if i = fr.n2 ∨ i = fr.n3 then e.w.inv else PosHomeo.id
        let M1g := gaugeMate (activePortGauge γB u v) N1.mate
        N1.nodes fr.n2 = some ⟨.dupPos, e.w.fwd nu.fanPt, KS.conj hKey false nu.key, nu.origin⟩ ∧
        N1.nodes fr.n3 = some ⟨.dupPos, e.w.fwd nu.fanPt, KS.conj hKey true nu.key, nu.origin⟩ ∧
        (∀ copy : Bool,
          let nid := if copy then fr.n3 else fr.n2
          (N1.nodes nid).map (gaugeNode (γB nid)) = some (conjNode KS hKey copy nu)) ∧
        -- New boundary fans `fr.n0, fr.n1` sit at exact `θ(u.p1) = θ(u.p2)` with key `hKey`
        N1.nodes fr.n0 = some ⟨.dupNeg, θ (.node u .p1), hKey, nv.origin⟩ ∧
        N1.nodes fr.n1 = some ⟨.dupNeg, θ (.node u .p2), hKey, nv.origin⟩ ∧
        -- Principal wire recovery `w` (PR #8 §4 Row 1 cost: `e.cost ≤ cStep`)
        M1g (.node fr.n2 .p0) = some ⟨.sock 2 true, e.w, cStep⟩ ∧
        M1g (.node fr.n3 .p0) = some ⟨.sock 3 true, e.w, cStep⟩ ∧
        -- Cross-wire cancellation to `PosHomeo.id` (PR #8 §4 Row 2 cost: `0 ≤ 2 * cStep`)
        M1g (.node fr.n2 .p1) = some ⟨.node fr.n0 .p1, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n2 .p2) = some ⟨.node fr.n1 .p1, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n3 .p1) = some ⟨.node fr.n0 .p2, PosHomeo.id, cStep⟩ ∧
        M1g (.node fr.n3 .p2) = some ⟨.node fr.n1 .p2, PosHomeo.id, cStep⟩ ∧
        M1g (.sock 0 true) = some ⟨.node fr.n0 .p0, PosHomeo.id, cStep⟩ ∧
        M1g (.sock 1 true) = some ⟨.node fr.n1 .p0, PosHomeo.id, cStep⟩ ∧
        (∀ a b, a + e.cost ≤ a + cStep ∧ b ≤ b + 2 * cStep)) := by
  intro cStep
  have hne01 : (0 : Nat) ≠ 1 := by decide
  have hne02 : (0 : Nat) ≠ 2 := by decide
  have hne03 : (0 : Nat) ≠ 3 := by decide
  have hne12 : (1 : Nat) ≠ 2 := by decide
  have hne13 : (1 : Nat) ≠ 3 := by decide
  have hfr_u : u ≠ fr.n0 ∧ u ≠ fr.n1 ∧ u ≠ fr.n2 ∧ u ≠ fr.n3 :=
    ⟨fun h => (by rw [h, hFr.1] at hNu; cases hNu), fun h => (by rw [h, hFr.2.1] at hNu; cases hNu),
     fun h => (by rw [h, hFr.2.2.1] at hNu; cases hNu), fun h => (by rw [h, hFr.2.2.2] at hNu; cases hNu)⟩
  have hfr_v : v ≠ fr.n0 ∧ v ≠ fr.n1 ∧ v ≠ fr.n2 ∧ v ≠ fr.n3 :=
    ⟨fun h => (by rw [h, hFr.1] at hNv; cases hNv), fun h => (by rw [h, hFr.2.1] at hNv; cases hNv),
     fun h => (by rw [h, hFr.2.2.1] at hNv; cases hNv), fun h => (by rw [h, hFr.2.2.2] at hNv; cases hNv)⟩
  rcases hPol with ⟨hzu, hzv⟩ | ⟨hzu, hzv⟩
  · -- POLARITY A: `u` boundary (high), `v` interior (low)
    have hSideU : portSide zone (.node u .p0) = .inner := by simp [portSide, hzu]
    have hTheta := hInv.wireTheta _ _ hMe hSideU; rw [hdst] at hTheta
    rcases hInv.bdFan u nu hNu hzu with ⟨_, hUpt, hUk⟩
    rcases hInv.innerFan v nv hNv hzv (by simp [hTag.2, Tag.isFan]) with ⟨hVlt, hV1, hV2, hVsub⟩
    have hStrict : nv.fanPt < e.w.fwd nu.fanPt := by rw [hUpt, hTheta]; exact hVlt
    have hNe : e.w.fwd nu.fanPt ≠ nv.fanPt := fun h => PosRat.lt_irrefl _ (h ▸ hStrict)
    have hCl : classifyRule nu nv e.w = some (.comm true) := by
      unfold classifyRule; rw [hTag.1, hTag.2, if_neg hNe, decide_eq_true hStrict]
    have hGood : KS.PairGood nu.key nv.key := by
      rw [hUk]; exact KS.boundary_good E hKey B nv.key hInv.indep hVsub
    unfold stepStage1; rw [hNu, hNv, hMe]; dsimp only; rw [if_pos hdst, hCl]
    refine ⟨_, ⟨.comm true, some (nu.key, nv.key), cStep⟩, true, rfl, rfl, fun hbad => hbad hGood, fun _ => ?_,
            fun ⟨h1, _⟩ => (by rw [hzu] at h1; cases h1)⟩
    dsimp only
    have hGu : (if u = fr.n0 ∨ u = fr.n1 then e.w else PosHomeo.id) = PosHomeo.id := by simp [hfr_u.1, hfr_u.2.1]
    have hGv : (if v = fr.n0 ∨ v = fr.n1 then e.w else PosHomeo.id) = PosHomeo.id := by simp [hfr_v.1, hfr_v.2.1]
    have hUfwd : e.w.fwd nu.fanPt = θ (.node v .p0) := by rw [hUpt, hTheta]
    refine ⟨rfl, by simp [hUk], by simp [fr.h01.symm, hUk], fun copy => ?_,
      by simp [fr.h02.symm, fr.h12.symm, hUfwd, hV1, hUk],
      by simp [fr.h03.symm, fr.h13.symm, fr.h23.symm, hUfwd, hV2, hUk],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b => ⟨by omega, by omega⟩⟩
    · cases copy with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, gaugeNode, conjNode, hTag.2, Tag.isFan, hUk]
        congr 1; exact congrArg (fun x => CNode.mk .dupNeg x _ _) (e.w.fwd_bwd nv.fanPt)
      | true =>
        simp only [↓reduceIte, fr.h01.symm, Option.map_some, gaugeNode, conjNode, hTag.2, Tag.isFan, hUk]
        congr 1; exact congrArg (fun x => CNode.mk .dupNeg x _ _) (e.w.fwd_bwd nv.fanPt)
    all_goals
      dsimp only [cStep]
      simp only [gaugeMate, linkEdge, activePortGauge, reduceCtorEq, Port.node.injEq, Port.sock.injEq,
        hne01, hne02, hne03, hne12, hne13,
        fr.h01, fr.h02, fr.h03, fr.h12, fr.h13, fr.h23,
        fr.h01.symm, fr.h02.symm, fr.h03.symm, fr.h12.symm, fr.h13.symm, fr.h23.symm,
        hGu, hGv, false_and, and_false, or_false, false_or, ↓reduceIte,
        PosHomeo.inv_id, PosHomeo.inv_inv, PosHomeo.id_comp, PosHomeo.comp_id, PosHomeo.inv_comp_self]
  · -- POLARITY B: `v` boundary (high), `u` interior (low)
    have hSideU : portSide zone (.node u .p0) = .inner := by simp [portSide, hzu]
    have hTheta := hInv.wireTheta _ _ hMe hSideU; rw [hdst] at hTheta
    rcases hInv.bdFan v nv hNv hzv with ⟨_, hVpt, hVk⟩
    rcases hInv.innerFan u nu hNu hzu (by simp [hTag.1, Tag.isFan]) with ⟨hUlt, hU1, hU2, hUsub⟩
    have hStrict : e.w.fwd nu.fanPt < nv.fanPt := by rw [hVpt, ← hTheta, e.w.fwd_lt_iff]; exact hUlt
    have hNe : e.w.fwd nu.fanPt ≠ nv.fanPt := fun h => PosRat.lt_irrefl _ (h ▸ hStrict)
    have hNotGt : ¬ (nv.fanPt < e.w.fwd nu.fanPt) := fun h => PosRat.lt_irrefl _ (PosRat.lt_trans hStrict h)
    have hCl : classifyRule nu nv e.w = some (.comm false) := by
      unfold classifyRule; rw [hTag.1, hTag.2, if_neg hNe, decide_eq_false hNotGt]
    have hGood : KS.PairGood nu.key nv.key := by
      rw [hVk]; exact KS.pairGood_symm _ _ (KS.boundary_good E hKey B nu.key hInv.indep hUsub)
    unfold stepStage1; rw [hNu, hNv, hMe]; dsimp only; rw [if_pos hdst, hCl]
    refine ⟨_, ⟨.comm false, some (nu.key, nv.key), cStep⟩, false, rfl, rfl, fun hbad => hbad hGood,
            fun ⟨h1, _⟩ => (by rw [hzu] at h1; cases h1), fun _ => ?_⟩
    dsimp only
    have hGu : (if u = fr.n2 ∨ u = fr.n3 then e.w.inv else PosHomeo.id) = PosHomeo.id := by simp [hfr_u.2.2.1, hfr_u.2.2.2]
    have hGv : (if v = fr.n2 ∨ v = fr.n3 then e.w.inv else PosHomeo.id) = PosHomeo.id := by simp [hfr_v.2.2.1, hfr_v.2.2.2]
    have hVbwd : e.w.bwd nv.fanPt = θ (.node u .p0) := by rw [hVpt, ← hTheta, e.w.bwd_fwd]
    refine ⟨rfl,
      by simp [fr.h02.symm, fr.h12.symm, hVk],
      by simp [fr.h03.symm, fr.h13.symm, fr.h23.symm, hVk],
      fun copy => ?_,
      by simp [hVbwd, hU1, hVk],
      by simp [fr.h01.symm, hVbwd, hU2, hVk],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b => ⟨by omega, by omega⟩⟩
    · cases copy with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, fr.h02.symm, fr.h12.symm, Option.map_some, gaugeNode, conjNode, hTag.1, Tag.isFan, hVk]
        congr 1; exact congrArg (fun x => CNode.mk .dupPos x _ _) (e.w.bwd_fwd nu.fanPt)
      | true =>
        simp only [↓reduceIte, fr.h03.symm, fr.h13.symm, fr.h23.symm, Option.map_some, gaugeNode, conjNode, hTag.1, Tag.isFan, hVk]
        congr 1; exact congrArg (fun x => CNode.mk .dupPos x _ _) (e.w.bwd_fwd nu.fanPt)
    all_goals
      dsimp only [cStep]
      simp only [gaugeMate, linkEdge, activePortGauge, reduceCtorEq, Port.node.injEq, Port.sock.injEq,
        hne01, hne02, hne03, hne12, hne13,
        fr.h02, fr.h03, fr.h12, fr.h13, fr.h23,
        fr.h02.symm, fr.h03.symm, fr.h12.symm, fr.h13.symm, fr.h23.symm,
        hGu, hGv, false_and, and_false, or_false, false_or, ↓reduceIte,
        PosHomeo.inv_id, PosHomeo.inv_inv, PosHomeo.comp_id, PosHomeo.comp_inv_self]

/-- **Boundary ⋈ Boundary `ANN` Theorem (`Proof.md` §4)**:
    When two boundary fans meet across main wire `w`, `w.fwd u.fanPt = v.fanPt`, so **`ANN` IS FORCED**,
    it is NEVER a bad `COMM`, and PR #8 §4 Row 3 cost holds (`a + m + b ≤ a + (1 + m) + b`)! -/
theorem theorem_postComm_boundary_ann_forced {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (zone : Id → Zone) (θ : Port Id → PosRat) (hKey : KS.K) (B E : List KS.K)
    (hInv : FrontierInv KS N zone θ hKey B E)
    (u v : Id) (fr : Fresh4 Id)
    (nu nv : CNode KS.K) (e : HalfEdge Id)
    (hNu : N.nodes u = some nu) (hNv : N.nodes v = some nv)
    (hMe : N.mate (.node u .p0) = some e) (hdst : e.dst = .node v .p0)
    (hTag : nu.tag = .dupPos ∧ nv.tag = .dupNeg)
    (hzu : zone u = .boundary) (hzv : zone v = .boundary) :
    let cStep := 1 + e.cost
    ∃ N1 : CostNet Id KS.K,
      stepStage1 bridgeOf KS N u v fr = some (N1, ⟨.ann, some (nu.key, nv.key), cStep⟩) ∧
      ¬ IsBadComm KS ⟨.ann, some (nu.key, nv.key), cStep⟩ ∧
      N1.mate (.sock 0 true) = some ⟨.sock 2 true, e.w, cStep⟩ ∧
      N1.mate (.sock 1 true) = some ⟨.sock 3 true, e.w, cStep⟩ ∧
      (∀ a b, a + e.cost + b ≤ a + cStep + b) := by
  intro cStep
  have hSideU : portSide zone (.node u .p0) = .inner := by simp [portSide, hzu]
  have hTheta := hInv.wireTheta _ _ hMe hSideU; rw [hdst] at hTheta
  rcases hInv.bdFan u nu hNu hzu with ⟨_, hUpt, _⟩
  rcases hInv.bdFan v nv hNv hzv with ⟨_, hVpt, _⟩
  have hEq : e.w.fwd nu.fanPt = nv.fanPt := by rw [hUpt, hTheta, hVpt]
  have hCl : classifyRule nu nv e.w = some .ann := by unfold classifyRule; rw [hTag.1, hTag.2, if_pos hEq]
  unfold stepStage1; rw [hNu, hNv, hMe]; dsimp only; rw [if_pos hdst, hCl]
  exact ⟨_, rfl, fun h => h, by dsimp only [cStep]; simp [linkEdge], by dsimp only [cStep]; simp [linkEdge], fun a b => by omega⟩

/-- **Boundary ⋈ Ordinary (`LN` & `PA`) Theorem (`Proof.md` §4)**:
    Boundary fan meeting interior `λ` (`LN`) or `@` (`PA`) creates 2 exterior ordinary copies and 2 new
    boundary fans at exact `θ` with key `hKey`, exact principal wire `w`, identity cross wires, and §4 cost inequalities! -/
theorem theorem_postComm_boundary_ordinary_algebra {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem)
    (N : CostNet Id KS.K) (zone : Id → Zone) (θ : Port Id → PosRat) (hKey : KS.K) (B E : List KS.K)
    (hInv : FrontierInv KS N zone θ hKey B E)
    (u v : Id) (fr : Fresh4 Id) (nu nv : CNode KS.K) (e : HalfEdge Id)
    (hNu : N.nodes u = some nu) (hNv : N.nodes v = some nv)
    (hMe : N.mate (.node u .p0) = some e) (hdst : e.dst = .node v .p0) :
    let cStep := 1 + e.cost
    -- Case `LN`: `u` interior `.lam`, `v` boundary `.dupNeg`
    ((zone u = .inner ∧ zone v = .boundary ∧ nu.tag = .lam ∧ nv.tag = .dupNeg) →
      ∃ N1 : CostNet Id KS.K,
        stepStage1 bridgeOf KS N u v fr = some (N1, ⟨.ln, none, cStep⟩) ∧
        N1.nodes fr.n2 = some ⟨.dupNeg, θ (.node u .p1), hKey, nv.origin⟩ ∧
        N1.nodes fr.n3 = some ⟨.dupNeg, θ (.node u .p2), hKey, nv.origin⟩ ∧
        N1.mate (.node fr.n0 .p0) = some ⟨.sock 2 true, e.w, cStep⟩ ∧
        N1.mate (.node fr.n1 .p0) = some ⟨.sock 3 true, e.w, cStep⟩ ∧
        (∀ a b, a + e.cost ≤ a + cStep ∧ b ≤ b + 2 * cStep)) ∧
    -- Case `PA`: `u` boundary `.dupPos`, `v` interior `.app`
    ((zone u = .boundary ∧ zone v = .inner ∧ nu.tag = .dupPos ∧ nv.tag = .app) →
      ∃ N1 : CostNet Id KS.K,
        stepStage1 bridgeOf KS N u v fr = some (N1, ⟨.pa, none, cStep⟩) ∧
        N1.nodes fr.n2 = some ⟨.dupPos, θ (.node v .p1), hKey, nu.origin⟩ ∧
        N1.nodes fr.n3 = some ⟨.dupPos, θ (.node v .p2), hKey, nu.origin⟩ ∧
        N1.mate (.sock 0 true) = some ⟨.node fr.n0 .p0, e.w, cStep⟩ ∧
        N1.mate (.sock 1 true) = some ⟨.node fr.n1 .p0, e.w, cStep⟩ ∧
        (∀ a b, a + e.cost ≤ a + cStep ∧ b ≤ b + 2 * cStep)) := by
  intro cStep; constructor
  · rintro ⟨hzu, hzv, htu, htv⟩
    have hSideU : portSide zone (.node u .p0) = .inner := by simp [portSide, hzu]
    have hTheta := hInv.wireTheta _ _ hMe hSideU; rw [hdst] at hTheta
    rcases hInv.bdFan v nv hNv hzv with ⟨_, hVpt, hVk⟩
    rcases hInv.innerLam u nu hNu hzu htu with ⟨hU1, hU2⟩
    have hCl : classifyRule nu nv e.w = some .ln := by unfold classifyRule; rw [htu, htv]
    have hPt : PosRat.addNat 1 (e.w.bwd nv.fanPt) = θ (.node u .p1) := by rw [hVpt, ← hTheta, e.w.bwd_fwd, hU1]
    unfold stepStage1; rw [hNu, hNv, hMe]; dsimp only; rw [if_pos hdst, hCl]
    exact ⟨_, rfl,
      by simp [fr.h02.symm, fr.h12.symm, hPt, hVk],
      by simp [fr.h03.symm, fr.h13.symm, hPt, ← hU1, hU2, hVk],
      by dsimp only [cStep]; simp [linkEdge, fr.h01, fr.h02, fr.h03],
      by dsimp only [cStep]; simp [linkEdge, fr.h12, fr.h13],
      fun a b => ⟨by omega, by omega⟩⟩
  · rintro ⟨hzu, hzv, htu, htv⟩
    have hSideU : portSide zone (.node u .p0) = .inner := by simp [portSide, hzu]
    have hTheta := hInv.wireTheta _ _ hMe hSideU; rw [hdst] at hTheta
    rcases hInv.bdFan u nu hNu hzu with ⟨_, hUpt, hUk⟩
    rcases hInv.innerApp v nv hNv hzv htv with ⟨_, hV1, hV2⟩
    have hCl : classifyRule nu nv e.w = some .pa := by unfold classifyRule; rw [htu, htv]
    have hPt : e.w.fwd nu.fanPt = θ (.node v .p1) := by rw [hUpt, hTheta, hV1]
    unfold stepStage1; rw [hNu, hNv, hMe]; dsimp only; rw [if_pos hdst, hCl]
    exact ⟨_, rfl,
      by simp [fr.h02.symm, fr.h12.symm, hPt, hUk],
      by simp [fr.h03.symm, fr.h13.symm, hPt, ← hV1, hV2, hUk],
      by dsimp only [cStep]; simp [linkEdge],
      by dsimp only [cStep]; simp [linkEdge],
      fun a b => ⟨by omega, by omega⟩⟩

/-- **All-Inner Dual-Copy Conjugation Commutativity & Bad-`COMM` Reflection (`Proof.md` §4)**:
    For any interior active pair `(nu, nv)` across wire `w`:
    - Conjugating both nodes by `hKey` on copy `b` leaves `classifyRule` IDENTICAL;
    - On `COMM`, key updates commute with simultaneous conjugation by `KS.conj_self_distrib`;
    - If the real interior `COMM` is BAD, BOTH virtual copies are BAD (by `KS.conj_reflects_good`)! -/
theorem theorem_postComm_inner_step_dual_copy_algebra (KS : KeySystem)
    (hKey : KS.K) (copy : Bool) (nu nv : CNode KS.K) (w : PosHomeo) :
    classifyRule (conjNode KS hKey copy nu) (conjNode KS hKey copy nv) w = classifyRule nu nv w ∧
    (∀ uIsHigh cReal cVirt, cVirt ≤ cReal →
      let infoR : StepInfo KS.K := ⟨.comm uIsHigh, some (nu.key, nv.key), 1 + cReal⟩
      let infoV : StepInfo KS.K := ⟨.comm uIsHigh, some ((conjNode KS hKey copy nu).key, (conjNode KS hKey copy nv).key), 1 + cVirt⟩
      (nu.tag = .dupPos ∧ nv.tag = .dupNeg) →
      (IsBadComm KS infoR → IsBadComm KS infoV ∧ infoV.targetCost ≤ infoR.targetCost) ∧
      (∀ slot : Bool,
        KS.conj hKey copy (KS.conj nu.key slot nv.key) =
        KS.conj (KS.conj hKey copy nu.key) slot (KS.conj hKey copy nv.key))) := by
  constructor
  · unfold classifyRule conjNode
    cases h1 : nu.tag <;> cases h2 : nv.tag <;> simp [Tag.isFan, h1, h2]
  · intro uIsHigh cReal cVirt hle infoR infoV ⟨htu, htv⟩
    refine ⟨fun hbad => ⟨?_, by dsimp only [infoV, infoR]; omega⟩, fun slot => KS.conj_self_distrib hKey copy nu.key slot nv.key⟩
    dsimp only [IsBadComm, infoV, infoR, conjNode] at hbad ⊢
    simp only [htu, htv, Tag.isFan, ↓reduceIte]
    exact fun hgood => hbad (KS.conj_reflects_good hKey copy nu.key nv.key hgood)

/-- **All-Outer Step Virtual Correspondence (via Pillar 1 Fan Coordinate Gauge Invariance!)**:
    When an all-outer active pair `(u, v)` fires in `N` with cost `1 + cReal`, the corresponding exterior pair
    `(vu, vv)` in `V` fires the EXACT same rule and `PN` keys with `virtualTargetCost = 1 + cVirt ≤ 1 + cReal`! -/
theorem theorem_postComm_outer_step_virtual_match {Id : Type} [DecidableEq Id]
    (KS : KeySystem) (N : CostNet Id KS.K) (V : CostNet (VId Id) KS.K)
    (zone : Id → Zone) (θ : Port Id → PosRat) (hKey : KS.K) (B E : List KS.K)
    (ref : Id → RefEntry Id) (γ : FanGauge Id)
    (hSim : VirtualSim KS N V zone θ hKey B E ref γ)
    (u v : Id) (nu nv : CNode KS.K) (e : HalfEdge Id)
    (hNu : N.nodes u = some nu) (hNv : N.nodes v = some nv)
    (hMe : N.mate (.node u .p0) = some e) (hdst : e.dst = .node v .p0)
    (hzu : zone u = .outer) (hzv : zone v = .outer) :
    ∃ (vu vv : VId Id) (eV : HalfEdge (VId Id)),
      ref u = .outer vu ∧ ref v = .outer vv ∧
      V.nodes vu = some (gaugeNode (γ u) nu) ∧
      V.nodes vv = some (gaugeNode (γ v) nv) ∧
      V.mate (.node vu .p0) = some eV ∧ eV.dst = .node vv .p0 ∧
      eV.w = (γ u).inv.comp (e.w.comp (γ v)) ∧
      eV.cost ≤ e.cost ∧
      classifyRule (gaugeNode (γ u) nu) (gaugeNode (γ v) nv) eV.w = classifyRule nu nv e.w ∧
      (1 + eV.cost ≤ 1 + e.cost) := by
  rcases hSim.refOuter u hzu with ⟨vu, hru, hVnu⟩
  rcases hSim.refOuter v hzv with ⟨vv, hrv, hVnv⟩
  rw [hNu] at hVnu; rw [hNv] at hVnv
  have hRestU : isRestPort zone (.node u .p0) = true := by simp [isRestPort, hzu]
  have hRestV : isRestPort zone (.node v .p0) = true := by simp [isRestPort, hzv]
  have hGme : (gaugeNet γ N).mate (.node u .p0) =
      some ⟨.node v .p0, (γ u).inv.comp (e.w.comp (γ v)), e.cost⟩ := by
    simp [gaugeNet, gaugeMate, nodePortGauge, hMe, hdst]
  have hFW : FWalk (gaugeNet γ N).mate zone (.node u .p0) none (.node v .p0) none
      ((γ u).inv.comp (e.w.comp (γ v))) e.cost :=
    FWalk.stop hGme hRestV
  rcases hSim.wireToV _ _ _ _ _ _ hRestU hRestV hFW with ⟨vp, vq, cV, hvp, hvq, hVm, hcle⟩
  simp only [vportOf, hru, hrv, Option.some.injEq] at hvp hvq
  subst hvp; subst hvq
  refine ⟨vu, vv, ⟨.node vv .p0, (γ u).inv.comp (e.w.comp (γ v)), cV⟩, hru, hrv, hVnu, hVnv,
    hVm, rfl, rfl, hcle, theorem_pn_decision_and_dir_gauge_invariant (γ u) (γ v) nu nv e.w, by dsimp only; omega⟩

/-- One-step post-`COMM` virtual simulation step contract bundling ALL 4 step cases
    (all-outer: 1 virtual step; all-inner: 2 commuting virtual steps; boundary ⋈ interior `COMM`/`LN`/`PA` &
    boundary ⋈ boundary `ANN`: 0 virtual steps via fan coordinate gauge `γ'` and §4 cost table!). -/
structure PostCommVirtualStepWitness {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) (hKey : KS.K) (B E : List KS.K) : Prop where
  stepPreserves : ∀ (N N' : CostNet Id KS.K) (V : CostNet (VId Id) KS.K)
      (zone : Id → Zone) (θ : Port Id → PosRat) (ref : Id → RefEntry Id) (γ : FanGauge Id)
      (s : SchedStep Id) (info : StepInfo KS.K),
      VirtualSim KS N V zone θ hKey B E ref γ →
      s.fr.disjointFrom N →
      stepNet bridgeOf KS N s.u s.v s.fr = some (N', info) →
      ∃ (V' : CostNet (VId Id) KS.K) (trV : List (SchedStep (VId Id))) (infosV : List (StepInfo KS.K))
        (zone' : Id → Zone) (θ' : Port Id → PosRat) (ref' : Id → RefEntry Id) (γ' : FanGauge Id),
        runTrace bridgeOf KS V trV = some (V', infosV) ∧
        VirtualSim KS N' V' zone' θ' hKey B E ref' γ' ∧
        (IsBadComm KS info → ∃ infoV ∈ infosV, IsBadComm KS infoV ∧ infoV.targetCost ≤ info.targetCost)

/-- **PILLAR 2 MULTI-STEP FULL POST-`COMM` VIRTUAL REPLAY THEOREM (`Proof.md` §4)**:
    Along ANY finite real trace `tr` starting from a post-`COMM` frontier `VirtualSim`,
    every bad `COMM` of target cost `C` replays to a valid virtual 2-copy trace `trV` containing a bad `COMM`
    of target cost `C_V ≤ C`! -/
theorem theorem_postComm_full_trace_virtual_replay {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) (hKey : KS.K) (B E : List KS.K)
    (hStepW : PostCommVirtualStepWitness (Id := Id) bridgeOf KS hKey B E) :
    ∀ (tr : List (SchedStep Id)) (N Nf : CostNet Id KS.K) (V : CostNet (VId Id) KS.K)
      (zone : Id → Zone) (θ : Port Id → PosRat) (ref : Id → RefEntry Id) (γ : FanGauge Id)
      (infos : List (StepInfo KS.K)),
      VirtualSim KS N V zone θ hKey B E ref γ →
      TraceFresh bridgeOf KS N tr →
      runTrace bridgeOf KS N tr = some (Nf, infos) →
      ∃ (Vf : CostNet (VId Id) KS.K) (trV : List (SchedStep (VId Id))) (infosV : List (StepInfo KS.K)),
        runTrace bridgeOf KS V trV = some (Vf, infosV) ∧
        (∀ info ∈ infos, IsBadComm KS info →
          ∃ infoV ∈ infosV, IsBadComm KS infoV ∧ infoV.targetCost ≤ info.targetCost) := by
  have hRunApp : ∀ (V0 V1 V2 : CostNet (VId Id) KS.K) (t1 t2 : List (SchedStep (VId Id)))
      (i1 i2 : List (StepInfo KS.K)),
      runTrace bridgeOf KS V0 t1 = some (V1, i1) →
      runTrace bridgeOf KS V1 t2 = some (V2, i2) →
      runTrace bridgeOf KS V0 (t1 ++ t2) = some (V2, i1 ++ i2) := by
    intro V0 V1 V2 t1; induction t1 generalizing V0 with
    | nil => intro t2 i1 i2 h1 h2; unfold runTrace at h1; cases h1; exact h2
    | cons s rest ih =>
      intro t2 i1 i2 h1 h2; unfold runTrace at h1 ⊢
      cases hs : stepNet bridgeOf KS V0 s.u s.v s.fr with
      | none => simp [hs] at h1
      | some p =>
        rcases p with ⟨Va, ia⟩; simp only [hs] at h1
        cases hr : runTrace bridgeOf KS Va rest with
        | none => simp [hr] at h1
        | some pb =>
          rcases pb with ⟨Vb, ib⟩; simp only [hr] at h1; cases h1
          dsimp only [List.cons_append]; rw [hs]; dsimp only; rw [ih Va t2 ib i2 hr h2]
  intro tr; induction tr with
  | nil =>
    intro N Nf V zone θ ref γ infos _ _ hRun
    unfold runTrace at hRun; cases hRun
    exact ⟨V, [], [], rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons s rest ih =>
    intro N Nf V zone θ ref γ infos hSim ⟨hFr, hRestFr⟩ hRun
    unfold runTrace at hRun
    cases hSt : stepNet bridgeOf KS N s.u s.v s.fr with
    | none => simp [hSt] at hRun
    | some p =>
      rcases p with ⟨N1, info1⟩; simp only [hSt] at hRun
      cases hTr : runTrace bridgeOf KS N1 rest with
      | none => simp [hTr] at hRun
      | some pf =>
        rcases pf with ⟨Nf1, infos1⟩; simp only [hTr] at hRun; cases hRun
        rcases hStepW.stepPreserves N N1 V zone θ ref γ s info1 hSim hFr hSt with
          ⟨V1, trV1, infosV1, zone1, θ1, ref1, γ1, hRunV1, hSim1, hBad1⟩
        rcases ih N1 Nf V1 zone1 θ1 ref1 γ1 infos1 hSim1 (hRestFr N1 info1 hSt) hTr with
          ⟨Vf, trV2, infosV2, hRunV2, hBad2⟩
        refine ⟨Vf, trV1 ++ trV2, infosV1 ++ infosV2, hRunApp V V1 Vf trV1 trV2 infosV1 infosV2 hRunV1 hRunV2, ?_⟩
        intro info hmem hbad
        rcases List.mem_cons.mp hmem with rfl | hmem2
        · rcases hBad1 hbad with ⟨iv, hiv, hbv, hcv⟩
          exact ⟨iv, List.mem_append.mpr (Or.inl hiv), hbv, hcv⟩
        · rcases hBad2 info hmem2 hbad with ⟨iv, hiv, hbv, hcv⟩
          exact ⟨iv, List.mem_append.mpr (Or.inr hiv), hbv, hcv⟩

/-! =========================================================================
    SECTION 6 (PILLAR 3): FULL POST-`COMM` SEPARATION BY `Nat.strongRecOn`
    ON `targetCost` & EXACT `66C` `OnlineTraceFaithful` BRIDGE (`ANN ⇔ k_P = k_N`)
    ========================================================================= -/

/-- A step-info log contains a bad `COMM` of exact target cost `C`. -/
def HasBadCommAt (KS : KeySystem) (infos : List (StepInfo KS.K)) (C : Nat) : Prop :=
  ∃ info ∈ infos, IsBadComm KS info ∧ info.targetCost = C

/-- Every `COMM` step in `infos` satisfies `KS.PairGood`. -/
def TraceFreeOfBadComm (KS : KeySystem) (infos : List (StepInfo KS.K)) : Prop :=
  ∀ info ∈ infos, ¬ IsBadComm KS info

/-- PR #8 §5 Sealed-Forest Closed-UTLC Induction Interface:
    Packages the `67A1` causal-pruning + deepest-surface-`β` rebase (`rebase_zero` at distribution-tree rank `0`)
    and PR #8 §4 frontier peeling (`peel_succ` at rank `k + 1`, feeding directly into Pillar 2
    `theorem_postComm_full_trace_virtual_replay` and `KS.virtual_indep`!). -/
structure SealedForestPR8Model (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) where
  Reach : ∀ {Id : Type} [DecidableEq Id],
    Nat → CostNet Id KS.K → List (SchedStep Id) → CostNet Id KS.K → List (StepInfo KS.K) → Prop
  reach_run : ∀ {Id : Type} [DecidableEq Id] {k : Nat} {N Nf : CostNet Id KS.K}
    {tr : List (SchedStep Id)} {infos : List (StepInfo KS.K)},
    Reach k N tr Nf infos → TraceFresh bridgeOf KS N tr ∧ runTrace bridgeOf KS N tr = some (Nf, infos)
  rebase_zero : ∀ {Id : Type} [DecidableEq Id] {N Nf : CostNet Id KS.K}
    {tr : List (SchedStep Id)} {infos : List (StepInfo KS.K)} {C : Nat},
    Reach 0 N tr Nf infos → HasBadCommAt KS infos C →
    ∃ (Id' : Type) (inst : DecidableEq Id') (k' : Nat) (N' Nf' : CostNet Id' KS.K)
      (tr' : List (SchedStep Id')) (infos' : List (StepInfo KS.K)) (C' : Nat),
      C' < C ∧ @Reach Id' inst k' N' tr' Nf' infos' ∧ HasBadCommAt KS infos' C'
  peel_succ : ∀ {Id : Type} [DecidableEq Id] {k : Nat} {N Nf : CostNet Id KS.K}
    {tr : List (SchedStep Id)} {infos : List (StepInfo KS.K)},
    Reach (k + 1) N tr Nf infos →
    ∃ (V : CostNet (VId Id) KS.K) (zone : Id → Zone) (θ : Port Id → PosRat)
      (hKey : KS.K) (B E : List KS.K) (ref : Id → RefEntry Id) (γ : FanGauge Id),
      VirtualSim KS N V zone θ hKey B E ref γ ∧
      PostCommVirtualStepWitness (Id := Id) bridgeOf KS hKey B E ∧
      (KS.Indep (E ++ B.map (KS.conj hKey false) ++ B.map (KS.conj hKey true)) →
        ∀ Vf trV infosV, runTrace bridgeOf KS V trV = some (Vf, infosV) → Reach k V trV Vf infosV)

/-- **PILLAR 3 HEADLINE THEOREM (`Proof.md` §5 — Full Post-`COMM` Separation via `Nat.strongRecOn`)**:
    By strong induction on `C = targetCost` and inner induction on the distribution-tree fan count `k`
    (invoking `KS.virtual_indep` + Pillar 2 `theorem_postComm_full_trace_virtual_replay` at every peel step),
    **NO reachable sealed-forest closed-UTLC trace ever contains a bad `COMM`!** -/
theorem theorem_sealed_forest_no_bad_comm_by_strongRecOn
    (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) (M : SealedForestPR8Model bridgeOf KS) :
    ∀ {Id : Type} [DecidableEq Id] {k : Nat} {N Nf : CostNet Id KS.K}
      {tr : List (SchedStep Id)} {infos : List (StepInfo KS.K)},
      M.Reach k N tr Nf infos → TraceFreeOfBadComm KS infos := by
  have hNoBad : ∀ C : Nat, ∀ (k : Nat) (Id : Type) [DecidableEq Id]
      (N Nf : CostNet Id KS.K) (tr : List (SchedStep Id)) (infos : List (StepInfo KS.K)),
      M.Reach k N tr Nf infos → ¬ HasBadCommAt KS infos C := fun C =>
    Nat.strongRecOn (motive := fun c => ∀ (k : Nat) (Id : Type) [DecidableEq Id]
        (N Nf : CostNet Id KS.K) (tr : List (SchedStep Id)) (infos : List (StepInfo KS.K)),
        M.Reach k N tr Nf infos → ¬ HasBadCommAt KS infos c) C fun c ihC k => by
      induction k with
      | zero =>
        intro Id _ N Nf tr infos hR hBad
        rcases M.rebase_zero hR hBad with ⟨Id', _, k', N', Nf', tr', infos', C', hlt, hR', hBad'⟩
        exact ihC C' hlt k' Id' N' Nf' tr' infos' hR' hBad'
      | succ k' ihK =>
        intro Id _ N Nf tr infos hR ⟨info, hmem, hbad, hcost⟩
        rcases M.reach_run hR with ⟨hFr, hRun⟩
        rcases M.peel_succ hR with ⟨V, zone, θ, hKey, B, E, ref, γ, hSim, hStepW, hLiftV⟩
        have hVIndep : KS.Indep (E ++ B.map (KS.conj hKey false) ++ B.map (KS.conj hKey true)) :=
          KS.virtual_indep E hKey B hSim.fInv.indep
        rcases theorem_postComm_full_trace_virtual_replay bridgeOf KS hKey B E hStepW
          tr N Nf V zone θ ref γ infos hSim hFr hRun with ⟨Vf, trV, infosV, hRunV, hBadV⟩
        rcases hBadV info hmem hbad with ⟨infoV, hmemV, hbadV, hleV⟩
        have hRV : M.Reach k' V trV Vf infosV := hLiftV hVIndep Vf trV infosV hRunV
        have hleC : infoV.targetCost ≤ c := hcost ▸ hleV
        by_cases hlt : infoV.targetCost < c
        · exact ihC infoV.targetCost hlt k' (VId Id) V Vf trV infosV hRV ⟨infoV, hmemV, hbadV, rfl⟩
        · have heq : infoV.targetCost = c := by omega
          exact ihK (VId Id) V Vf trV infosV hRV ⟨infoV, hmemV, hbadV, heq⟩
  intro Id _ k N Nf tr infos hR info hmem hbad
  exact hNoBad info.targetCost k Id N Nf tr infos hR ⟨info, hmem, hbad, rfl⟩

/-- **Concrete Post-`COMM` Separation — 2-Socket Free Group `FG α` (`Proof.md` §5)**:
    Every `COMM` in every reachable sealed-forest trace freely generates a rank-4 subgroup
    `⟨kP.1, kP.2, kN.1, kN.2⟩`, hence all cross-socket elements are distinct! -/
theorem theorem_closed_utlc_postComm_fg_rank4_separation {α : Type} [DecidableEq α]
    (bridgeOf : PosHomeo → PosHomeo) (M : SealedForestPR8Model bridgeOf (fg2KeySystem α))
    {Id : Type} [DecidableEq Id] {k : Nat} {N Nf : CostNet Id (FG2Key α)}
    {tr : List (SchedStep Id)} {infos : List (StepInfo (FG2Key α))} (hR : M.Reach k N tr Nf infos)
    (info : StepInfo (FG2Key α)) (hmem : info ∈ infos) (uIsHigh : Bool) (kP kN : FG2Key α)
    (hComm : info.rule = .comm uIsHigh) (hKeys : info.pnKeys = some (kP, kN)) :
    FreeIndep [kP.1, kP.2, kN.1, kN.2] ∧
    fgReduce kP.1 ≠ fgReduce kN.1 ∧ fgReduce kP.2 ≠ fgReduce kN.2 ∧
    fgReduce kP.1 ≠ fgReduce kN.2 ∧ fgReduce kP.2 ≠ fgReduce kN.1 := by
  have hnb := theorem_sealed_forest_no_bad_comm_by_strongRecOn bridgeOf (fg2KeySystem α) M hR info hmem
  have hInd : FreeIndep [kP.1, kP.2, kN.1, kN.2] := by
    unfold IsBadComm at hnb; rw [hComm, hKeys] at hnb
    -- `FreeIndep` is a negative universal `∀ w, ... → eval ≠ []`, so double-negation elimination is 100% constructive.
    intro w hw hred hbd heval
    exact hnb (fun hgood => hgood w hw hred hbd heval)
  have hperm : ∀ (a b c d : List (FGLit α)) (f : Nat → Nat),
      (∀ i < 4, f i < 4) → (∀ i j, i < 4 → j < 4 → f i = f j → i = j) →
      (∀ i < 4, ([kP.1, kP.2, kN.1, kN.2]).getD (f i) [] = ([a, b, c, d]).getD i []) →
      fgReduce a ≠ fgReduce c := fun a b c d f hlt hinj heq =>
    freeIndep4_implies_ne a b c d (freeIndep_of_inj_map (xs := [kP.1, kP.2, kN.1, kN.2]) (ys := [a, b, c, d]) f hlt hinj heq hInd)
  refine ⟨hInd, freeIndep4_implies_ne kP.1 kP.2 kN.1 kN.2 hInd,
    hperm kP.2 kP.1 kN.2 kN.1 (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2)
      (by intro i hi; match i with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega)
      (by intro i j hi hj h; match i, j with | 0,0 | 1,1 | 2,2 | 3,3 => rfl | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 => cases h | _+4,_ | _,_+4 => omega)
      (by intro i hi; match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega),
    hperm kP.1 kP.2 kN.2 kN.1 (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2)
      (by intro i hi; match i with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega)
      (by intro i j hi hj h; match i, j with | 0,0 | 1,1 | 2,2 | 3,3 => rfl | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 => cases h | _+4,_ | _,_+4 => omega)
      (by intro i hi; match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega),
    hperm kP.2 kP.1 kN.1 kN.2 (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3)
      (by intro i hi; match i with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega)
      (by intro i j hi hj h; match i, j with | 0,0 | 1,1 | 2,2 | 3,3 => rfl | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2 => cases h | _+4,_ | _,_+4 => omega)
      (by intro i hi; match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega)⟩

/-- **Concrete Post-`COMM` Separation — Reflection Free Product `W = *_o C_2` & `F_2` (`Order.md` / `66C`)**:
    Every `COMM` in every reachable sealed-forest trace has `WFreeIndep [kP, kN]`, hence `kP ≠ kN`,
    hence **`¬ F2Eq (embedW kP.word).1 (embedW kN.word).1`**! (100% constructive!) -/
theorem theorem_closed_utlc_postComm_reflW_separation
    (bridgeOf : PosHomeo → PosHomeo) (M : SealedForestPR8Model bridgeOf reflWKeySystem)
    {Id : Type} [DecidableEq Id] {k : Nat} {N Nf : CostNet Id ReflElem}
    {tr : List (SchedStep Id)} {infos : List (StepInfo ReflElem)} (hR : M.Reach k N tr Nf infos)
    (info : StepInfo ReflElem) (hmem : info ∈ infos) (uIsHigh : Bool) (kP kN : ReflElem)
    (hComm : info.rule = .comm uIsHigh) (hKeys : info.pnKeys = some (kP, kN)) :
    WFreeIndep [kP, kN] ∧ kP ≠ kN ∧ ¬ F2Eq (embedW kP.word).1 (embedW kN.word).1 := by
  have hnb := theorem_sealed_forest_no_bad_comm_by_strongRecOn bridgeOf reflWKeySystem M hR info hmem
  have hInd : WFreeIndep [kP, kN] := by
    unfold IsBadComm at hnb; rw [hComm, hKeys] at hnb
    intro w hw hred hbd heval
    exact hnb (fun hgood => hgood w hw hred hbd heval)
  have hne : kP ≠ kN := wFreeIndep2_implies_ne hInd
  exact ⟨hInd, hne, fun hf2 => hne ((ReflElem.eq_iff_f2Eq kP kN).mpr hf2)⟩

/-- `FreeRack`/`Order.md` §1 forward invariant: colliding fans with equal transported fan points (`ANN`)
    share origin and identical `W`-reflection key. -/
def AnnSameKeyInv {Id : Type} (N : CostNet Id ReflElem) : Prop :=
  ∀ u v nu nv e,
    N.nodes u = some nu → N.nodes v = some nv →
    nu.tag = .dupPos → nv.tag = .dupNeg →
    N.mate (.node u .p0) = some e → e.dst = .node v .p0 →
    e.w.fwd nu.fanPt = nv.fanPt →
    nu.origin = nv.origin ∧ nu.key = nv.key

/-- **POST-`COMM` `ANN ⇔ k_P = k_N` IN `F_2` THEOREM**:
    For any active `PN` pair `(u, v, e)` firing as the head step of a reachable sealed-forest closed-UTLC trace
    under `AnnSameKeyInv`:
    1. `ANN` implies origin match (`e.w.fwd nu.fanPt = nv.fanPt → nu.origin = nv.origin`);
    2. **`e.w.fwd nu.fanPt = nv.fanPt ↔ F2Eq (embedW nu.key.word).1 (embedW nv.key.word).1`** (`ANN ⇔ k_P = k_N`)! -/
theorem theorem_closed_utlc_postComm_ann_iff_equal_f2_keys {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (M : SealedForestPR8Model bridgeOf reflWKeySystem)
    {k : Nat} {N Nf : CostNet Id ReflElem} {s : SchedStep Id} {rest : List (SchedStep Id)}
    {infos : List (StepInfo ReflElem)}
    (hR : M.Reach k N (s :: rest) Nf infos) (hAnn : AnnSameKeyInv N)
    (nu nv : CNode ReflElem) (e : HalfEdge Id)
    (hNu : N.nodes s.u = some nu) (hNv : N.nodes s.v = some nv)
    (hTagU : nu.tag = .dupPos) (hTagV : nv.tag = .dupNeg)
    (hMe : N.mate (.node s.u .p0) = some e) (hdst : e.dst = .node s.v .p0) :
    (e.w.fwd nu.fanPt = nv.fanPt → nu.origin = nv.origin) ∧
    (e.w.fwd nu.fanPt = nv.fanPt ↔ F2Eq (embedW nu.key.word).1 (embedW nv.key.word).1) := by
  have hRun := (M.reach_run hR).2
  unfold runTrace at hRun
  cases hSt : stepNet bridgeOf reflWKeySystem N s.u s.v s.fr with
  | none => simp [hSt] at hRun
  | some p =>
    rcases p with ⟨N1, info1⟩; simp only [hSt] at hRun
    cases hTr : runTrace bridgeOf reflWKeySystem N1 rest with
    | none => simp [hTr] at hRun
    | some pf =>
      rcases pf with ⟨Nf1, infos1⟩; simp only [hTr] at hRun; cases hRun
      refine ⟨fun heq => (hAnn s.u s.v nu nv e hNu hNv hTagU hTagV hMe hdst heq).1, ?_⟩
      constructor
      · intro heq
        have hk := (hAnn s.u s.v nu nv e hNu hNv hTagU hTagV hMe hdst heq).2
        rw [hk]; rfl
      · intro hf2
        by_cases heq : e.w.fwd nu.fanPt = nv.fanPt
        · exact heq
        · unfold stepNet stepStage1 at hSt
          rw [hNu, hNv, hMe] at hSt; dsimp only at hSt
          rw [if_pos hdst] at hSt
          have hCl : classifyRule nu nv e.w = some (.comm (decide (nv.fanPt < e.w.fwd nu.fanPt))) := by
            unfold classifyRule; rw [hTagU, hTagV, if_neg heq]
          rw [hCl] at hSt; dsimp only at hSt; cases hSt
          have hSep := theorem_closed_utlc_postComm_reflW_separation bridgeOf M hR
            ⟨.comm (decide (nv.fanPt < e.w.fwd nu.fanPt)), some (nu.key, nv.key), 1 + e.cost⟩
            List.mem_cons_self _ nu.key nv.key rfl rfl
          exact False.elim (hSep.2.2 hf2)

/-! ### Part 6.2: Live `F2SLP` Online Net & Exact Discharge of `66C`'s `OnlineTraceFaithful`! -/

/-- Online net pairing a `CostNet Id ReflElem` with a live `66C` `F2SLPStore` and per-fan gate map `reflGate`. -/
structure OnlineF2Net (Id : Type) where
  net      : CostNet Id ReflElem
  slp      : F2SLPStore
  reflGate : Id → Nat

/-- Exact sync invariant: `slp` is well-formed and every live fan's `reflGate` evaluates in `F_2` to `embedW nd.key`! -/
def OnlineSLPSync {Id : Type} (on : OnlineF2Net Id) : Prop :=
  WFF2SLP on.slp ∧
  ∀ i nd, on.net.nodes i = some nd → nd.tag.isFan = true →
    on.reflGate i < on.slp.length ∧
    F2Eq (evalF2SLP on.slp (on.reflGate i)) (embedW nd.key.word).1

/-- Live online step mirroring `66C`'s `stepOnlineOpNet`: appends 3 SLP gates via `appendCommConjF2SLP` on `COMM`! -/
def stepOnlineF2Net {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo)
    (on : OnlineF2Net Id) (u v : Id) (fr : Fresh4 Id) :
    Option (OnlineF2Net Id × StepInfo ReflElem) :=
  match stepNet bridgeOf reflWKeySystem on.net u v fr with
  | none => none
  | some (N', info) =>
    match info.rule with
    | .beta | .ann => some (⟨N', on.slp, on.reflGate⟩, info)
    | .ln =>
      let rg' := fun i => if i = fr.n2 ∨ i = fr.n3 then on.reflGate v else on.reflGate i
      some (⟨N', on.slp, rg'⟩, info)
    | .pa =>
      let rg' := fun i => if i = fr.n2 ∨ i = fr.n3 then on.reflGate u else on.reflGate i
      some (⟨N', on.slp, rg'⟩, info)
    | .comm true =>
      let res := appendCommConjF2SLP on.slp (on.reflGate u) (on.reflGate v)
      let rg' := fun i =>
        if i = fr.n0 then on.reflGate v
        else if i = fr.n1 then res.2
        else if i = fr.n2 ∨ i = fr.n3 then on.reflGate u
        else on.reflGate i
      some (⟨N', res.1, rg'⟩, info)
    | .comm false =>
      let res := appendCommConjF2SLP on.slp (on.reflGate v) (on.reflGate u)
      let rg' := fun i =>
        if i = fr.n0 ∨ i = fr.n1 then on.reflGate v
        else if i = fr.n2 then on.reflGate u
        else if i = fr.n3 then res.2
        else on.reflGate i
      some (⟨N', res.1, rg'⟩, info)

def runOnlineF2Trace {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo) :
    OnlineF2Net Id → List (SchedStep Id) → Option (OnlineF2Net Id × List (StepInfo ReflElem))
  | on, [] => some (on, [])
  | on, s :: rest =>
    match stepOnlineF2Net bridgeOf on s.u s.v s.fr with
    | none => none
    | some (on', info) =>
      match runOnlineF2Trace bridgeOf on' rest with
      | none => none
      | some (onf, infos) => some (onf, info :: infos)

/-- **Exact `66C` `OnlineStepFaithful` (`CubicAndTopDownLCPOnlineOpNet.lean` L29434–29450)**! -/
def OnlineStepFaithful66C {Id : Type} (on : OnlineF2Net Id) (u v : Id) : Prop :=
  ∀ nu nv e,
    on.net.nodes u = some nu → on.net.nodes v = some nv →
    nu.tag = .dupPos → nv.tag = .dupNeg →
    on.net.mate (.node u .p0) = some e → e.dst = .node v .p0 →
    (e.w.fwd nu.fanPt = nv.fanPt → nu.origin = nv.origin) ∧
    (F2Eq (evalF2SLP on.slp (on.reflGate u)) (evalF2SLP on.slp (on.reflGate v)) ↔
     e.w.fwd nu.fanPt = nv.fanPt)

/-- **Exact `66C` `OnlineTraceFaithful` (`CubicAndTopDownLCPOnlineOpNet.lean` L29452–29457)**! -/
def OnlineTraceFaithful66C {Id : Type} [DecidableEq Id] (bridgeOf : PosHomeo → PosHomeo) :
    OnlineF2Net Id → List (SchedStep Id) → Prop
  | _, [] => True
  | on, s :: rest =>
    OnlineStepFaithful66C on s.u s.v ∧
    ∀ on' info, stepOnlineF2Net bridgeOf on s.u s.v s.fr = some (on', info) →
      OnlineTraceFaithful66C bridgeOf on' rest

/-- **`stepOnlineF2Net` preserves `OnlineSLPSync` using `appendCommConjF2SLP_spec`!** -/
theorem stepOnlineF2Net_preserves_sync {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (on on' : OnlineF2Net Id) (u v : Id) (fr : Fresh4 Id)
    (info : StepInfo ReflElem)
    (hSync : OnlineSLPSync on) (_hFr : fr.disjointFrom on.net)
    (hStep : stepOnlineF2Net bridgeOf on u v fr = some (on', info)) :
    on'.net = ((stepNet bridgeOf reflWKeySystem on.net u v fr).getD (on.net, info)).1 ∧
    stepNet bridgeOf reflWKeySystem on.net u v fr = some (on'.net, info) ∧
    OnlineSLPSync on' := by
  unfold stepOnlineF2Net at hStep
  cases hSt : stepNet bridgeOf reflWKeySystem on.net u v fr with
  | none => rw [hSt] at hStep; cases hStep
  | some p =>
    rcases p with ⟨N', info'⟩; simp only [hSt] at hStep
    have hSt1eq := hSt; unfold stepNet stepStage1 at hSt1eq
    cases hNu : on.net.nodes u with | none => rw [hNu] at hSt1eq; cases hSt1eq | some nu =>
    cases hNv : on.net.nodes v with | none => rw [hNu, hNv] at hSt1eq; cases hSt1eq | some nv =>
    cases hMe : on.net.mate (.node u .p0) with | none => rw [hNu, hNv, hMe] at hSt1eq; cases hSt1eq | some e =>
      rw [hNu, hNv, hMe] at hSt1eq; dsimp only at hSt1eq
      by_cases hdst : e.dst = .node v .p0
      · rw [if_pos hdst] at hSt1eq
        cases hCl : classifyRule nu nv e.w with
        | none => rw [hCl] at hSt1eq; cases hSt1eq
        | some rk =>
          rw [hCl] at hSt1eq; have hTags := classifyRule_tags hCl
          cases rk with
          | beta | ann =>
            cases hSt1eq; cases hStep
            refine ⟨rfl, rfl, hSync.1, fun i nd hnd hfan => ?_⟩
            dsimp only at hnd; by_cases huv : i = u ∨ i = v; · simp [huv] at hnd
            · simp only [huv, ↓reduceIte] at hnd; exact hSync.2 i nd hnd hfan
          | ln =>
            cases hSt1eq; cases hStep
            have hSv := hSync.2 v nv hNv (by simp [hTags.2, Tag.isFan])
            refine ⟨rfl, rfl, hSync.1, fun i nd hnd hfan => ?_⟩
            dsimp only at hnd ⊢
            by_cases h01 : i = fr.n0 ∨ i = fr.n1; · simp only [h01, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; cases hfan
            · by_cases h23 : i = fr.n2 ∨ i = fr.n3
              · simp only [h01, h23, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; simp only [h23, ↓reduceIte]; exact hSv
              · by_cases huv : i = u ∨ i = v; · simp [h01, h23, huv] at hnd
                · simp only [h01, h23, huv, ↓reduceIte] at hnd; simp only [h23, ↓reduceIte]; exact hSync.2 i nd hnd hfan
          | pa =>
            cases hSt1eq; cases hStep
            have hSu := hSync.2 u nu hNu (by simp [hTags.1, Tag.isFan])
            refine ⟨rfl, rfl, hSync.1, fun i nd hnd hfan => ?_⟩
            dsimp only at hnd ⊢
            by_cases h01 : i = fr.n0 ∨ i = fr.n1; · simp only [h01, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; cases hfan
            · by_cases h23 : i = fr.n2 ∨ i = fr.n3
              · simp only [h01, h23, ↓reduceIte, Option.some.injEq] at hnd; subst hnd; simp only [h23, ↓reduceIte]; exact hSu
              · by_cases huv : i = u ∨ i = v; · simp [h01, h23, huv] at hnd
                · simp only [h01, h23, huv, ↓reduceIte] at hnd; simp only [h23, ↓reduceIte]; exact hSync.2 i nd hnd hfan
          | comm uIsHigh =>
            cases hSt1eq
            have hSu := hSync.2 u nu hNu (by simp [hTags.1, Tag.isFan])
            have hSv := hSync.2 v nv hNv (by simp [hTags.2, Tag.isFan])
            cases uIsHigh with
            | true =>
              cases hStep
              have hSp := appendCommConjF2SLP_spec on.slp hSync.1 (on.reflGate u) (on.reflGate v) hSu.1 hSv.1 nu.key nv.key hSu.2 hSv.2
              refine ⟨rfl, rfl, hSp.1, fun i nd hnd hfan => ?_⟩
              dsimp only at hnd ⊢
              by_cases h0 : i = fr.n0
              · subst h0; simp only [↓reduceIte, Option.some.injEq] at hnd; subst hnd
                rw [if_pos rfl]; exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSv.1]; exact hSv.2⟩
              · by_cases h1 : i = fr.n1
                · subst h1; simp only [h0, ↓reduceIte, Option.some.injEq] at hnd; subst hnd
                  rw [if_neg h0, if_pos rfl]; exact ⟨hSp.2.2.1, hSp.2.2.2.2⟩
                · by_cases h2 : i = fr.n2
                  · subst h2; simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hnd; subst hnd
                    rw [if_neg h0, if_neg h1, if_pos (Or.inl rfl)]; exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSu.1]; exact hSu.2⟩
                  · by_cases h3 : i = fr.n3
                    · subst h3; simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at hnd; subst hnd
                      rw [if_neg h0, if_neg h1, if_pos (Or.inr rfl)]; exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSu.1]; exact hSu.2⟩
                    · by_cases huv : i = u ∨ i = v; · simp [h0, h1, h2, h3, huv] at hnd
                      · simp only [h0, h1, h2, h3, huv, ↓reduceIte] at hnd
                        have h23 : ¬ (i = fr.n2 ∨ i = fr.n3) := by rintro (rfl | rfl) <;> contradiction
                        rw [if_neg h0, if_neg h1, if_neg h23]; have hSi := hSync.2 i nd hnd hfan
                        exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSi.1]; exact hSi.2⟩
            | false =>
              cases hStep
              have hSp := appendCommConjF2SLP_spec on.slp hSync.1 (on.reflGate v) (on.reflGate u) hSv.1 hSu.1 nv.key nu.key hSv.2 hSu.2
              refine ⟨rfl, rfl, hSp.1, fun i nd hnd hfan => ?_⟩
              dsimp only at hnd ⊢
              by_cases h0 : i = fr.n0
              · subst h0; simp only [↓reduceIte, Option.some.injEq] at hnd; subst hnd
                rw [if_pos (Or.inl rfl)]; exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSv.1]; exact hSv.2⟩
              · by_cases h1 : i = fr.n1
                · subst h1; simp only [h0, ↓reduceIte, Option.some.injEq] at hnd; subst hnd
                  rw [if_pos (Or.inr rfl)]; exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSv.1]; exact hSv.2⟩
                · have h01 : ¬ (i = fr.n0 ∨ i = fr.n1) := by rintro (rfl | rfl) <;> contradiction
                  by_cases h2 : i = fr.n2
                  · subst h2; simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hnd; subst hnd
                    rw [if_neg h01, if_pos rfl]; exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSu.1]; exact hSu.2⟩
                  · by_cases h3 : i = fr.n3
                    · subst h3; simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at hnd; subst hnd
                      rw [if_neg h01, if_neg h2, if_pos rfl]; exact ⟨hSp.2.2.1, hSp.2.2.2.2⟩
                    · by_cases huv : i = u ∨ i = v; · simp [h0, h1, h2, h3, huv] at hnd
                      · simp only [h0, h1, h2, h3, huv, ↓reduceIte] at hnd
                        rw [if_neg h01, if_neg h2, if_neg h3]; have hSi := hSync.2 i nd hnd hfan
                        exact ⟨by omega, by rw [hSp.2.2.2.1 _ hSi.1]; exact hSi.2⟩
      · rw [if_neg hdst] at hSt1eq; cases hSt1eq

/-- **PILLAR 3 BRIDGE TO `66C` (`CubicAndTopDownLCPOnlineOpNet.lean` L29434–29457)**:
    Every sealed-forest closed-UTLC trace whose intermediate states remain reachable under `M` and `AnnSameKeyInv`
    with synced live `F2SLP` **DISCHARGES BOTH CONJUNCTS OF `66C`'s `OnlineTraceFaithful`**! -/
theorem theorem_discharges_66c_OnlineTraceFaithful {Id : Type} [DecidableEq Id]
    (bridgeOf : PosHomeo → PosHomeo) (M : SealedForestPR8Model bridgeOf reflWKeySystem) :
    ∀ (tr : List (SchedStep Id)) (on : OnlineF2Net Id) (Nf : CostNet Id ReflElem)
      (infos : List (StepInfo ReflElem)),
      OnlineSLPSync on →
      (∀ (pfx sfx : List (SchedStep Id)) (Nmid : CostNet Id ReflElem) (ipfx isfx : List (StepInfo ReflElem)),
        tr = pfx ++ sfx →
        runTrace bridgeOf reflWKeySystem on.net pfx = some (Nmid, ipfx) →
        runTrace bridgeOf reflWKeySystem Nmid sfx = some (Nf, isfx) →
        AnnSameKeyInv Nmid ∧ (∃ k, M.Reach k Nmid sfx Nf isfx)) →
      runTrace bridgeOf reflWKeySystem on.net tr = some (Nf, infos) →
      OnlineTraceFaithful66C bridgeOf on tr ∧
      ∃ onf, runOnlineF2Trace bridgeOf on tr = some (onf, infos) ∧ onf.net = Nf ∧ OnlineSLPSync onf := by
  intro tr; induction tr with
  | nil =>
    intro on Nf infos hSync _ hRun
    unfold runTrace at hRun; cases hRun
    exact ⟨trivial, ⟨on, rfl, rfl, hSync⟩⟩
  | cons s rest ih =>
    intro on Nf infos hSync hSfx hRun
    have hNow := hSfx [] (s :: rest) on.net [] infos rfl rfl hRun
    rcases hNow with ⟨hAnn0, ⟨k0, hReach0⟩⟩
    have hFr0 := (M.reach_run hReach0).1
    have hStepFaith : OnlineStepFaithful66C on s.u s.v := by
      intro nu nv e hNu hNv htu htv hMe hdst
      have hKeyIff := theorem_closed_utlc_postComm_ann_iff_equal_f2_keys bridgeOf M hReach0 hAnn0 nu nv e hNu hNv htu htv hMe hdst
      have hSu := hSync.2 s.u nu hNu (by simp [htu, Tag.isFan])
      have hSv := hSync.2 s.v nv hNv (by simp [htv, Tag.isFan])
      refine ⟨hKeyIff.1, ?_⟩
      constructor
      · intro hf2slp
        have hf2w : F2Eq (embedW nu.key.word).1 (embedW nv.key.word).1 :=
          hSu.2.symm.trans (hf2slp.trans hSv.2)
        exact hKeyIff.2.mpr hf2w
      · intro hann
        have hf2w := hKeyIff.2.mp hann
        exact hSu.2.trans (hf2w.trans hSv.2.symm)
    unfold runTrace at hRun
    cases hSt : stepNet bridgeOf reflWKeySystem on.net s.u s.v s.fr with
    | none => simp [hSt] at hRun
    | some p =>
      rcases p with ⟨N1, info1⟩; simp only [hSt] at hRun
      cases hTr : runTrace bridgeOf reflWKeySystem N1 rest with
      | none => simp [hTr] at hRun
      | some pf =>
        rcases pf with ⟨Nf1, infos1⟩; simp only [hTr] at hRun; cases hRun
        have hOnEx : ∃ on1, stepOnlineF2Net bridgeOf on s.u s.v s.fr = some (on1, info1) := by
          unfold stepOnlineF2Net; rw [hSt]; dsimp only
          cases info1.rule with
          | beta | ann | ln | pa => exact ⟨_, rfl⟩
          | comm b => cases b <;> exact ⟨_, rfl⟩
        rcases hOnEx with ⟨on1, hOn1⟩
        have hSync1 := stepOnlineF2Net_preserves_sync bridgeOf on on1 s.u s.v s.fr info1 hSync hFr0.1 hOn1
        have hN1eq : on1.net = N1 := by rw [hSt] at hSync1; cases hSync1.2.1; rfl
        have hSfx1 : ∀ pfx sfx Nmid ipfx isfx, rest = pfx ++ sfx →
            runTrace bridgeOf reflWKeySystem on1.net pfx = some (Nmid, ipfx) →
            runTrace bridgeOf reflWKeySystem Nmid sfx = some (Nf, isfx) →
            AnnSameKeyInv Nmid ∧ ∃ k, M.Reach k Nmid sfx Nf isfx := by
          intro pfx sfx Nmid ipfx isfx hrp hp1 hs1
          rw [hN1eq] at hp1
          have hrunPfx : runTrace bridgeOf reflWKeySystem on.net (s :: pfx) = some (Nmid, info1 :: ipfx) := by
            unfold runTrace; rw [hSt]; dsimp only; rw [hp1]
          exact hSfx (s :: pfx) sfx Nmid (info1 :: ipfx) isfx (by rw [hrp]; rfl) hrunPfx hs1
        have hTr1 : runTrace bridgeOf reflWKeySystem on1.net rest = some (Nf, infos1) := by rw [hN1eq]; exact hTr
        rcases ih on1 Nf infos1 hSync1.2.2 hSfx1 hTr1 with ⟨hFaithRest, ⟨onf, hRunOnRest, hNetf, hSyncf⟩⟩
        refine ⟨⟨hStepFaith, fun on' info' hStep' => ?_⟩, ⟨onf, ?_, hNetf, hSyncf⟩⟩
        · rw [hOn1] at hStep'; cases hStep'; exact hFaithRest
        · unfold runOnlineF2Trace; rw [hOn1]; dsimp only; rw [hRunOnRest]

/-! =========================================================================
    SECTION 7: TRACK 67A4 GRAND MASTER CAPSTONE
    ========================================================================= -/

/-- **TRACK 67A4 GRAND MASTER CAPSTONE (`PostCommFrontierF2Faithful`)**:
    Unifies ALL 4 mission pillars in a single standalone `Init`-only Lean 4.24.0 theorem
    (100% constructive, `[propext, Quot.sound]` only):
    1. Exact `PosHomeo` β-bridges (`betaFreeBridge_thetaOK`, `nativeBetaBridge_thetaOK`);
    2. Constructive conjugation independence for BOTH `FG` and `W = *_o C_2`, faithful embedding `W ↪ F_2 ⋊ C_2`,
       and live `appendCommConjF2SLP_spec`;
    3. **Pillar 1**: Simultaneous 3-port fan coordinate gauge invariance (`theorem_fan_coord_gauge_preserves_rules_and_cost`
       & multi-step `theorem_fan_coord_gauge_trace_invariant`);
    4. **Pillar 2**: Post-`COMM` frontier projection with boundary ⋈ interior `COMM` allowed via fan gauge
       (`theorem_pr8_section4_local_cost_table`, `FWalk_contractSockets4_iff`,
        `theorem_postComm_boundary_comm_matches_virtual_copy_via_gauge`, `theorem_postComm_full_trace_virtual_replay`);
    5. **Pillar 3**: Full post-`COMM` separation via `Nat.strongRecOn` on `targetCost` (`FG` rank-4 & `W`/`F_2`),
       `ANN ⇔ k_P = k_N` (`theorem_closed_utlc_postComm_ann_iff_equal_f2_keys`),
       and full discharge of `66C`'s `OnlineTraceFaithful` (`theorem_discharges_66c_OnlineTraceFaithful`)! -/
theorem track67a4_postComm_frontier_f2_faithful_master :
    -- (1) Exact `PosHomeo` β-bridges & θ-transport
    BridgeThetaOK betaFreeBridge ∧ BridgeThetaOK nativeBetaBridge ∧
    -- (2) Faithful embedding `W ↪ F_2 ⋊ C_2` & live `appendCommConjF2SLP_spec`
    (∀ a b : ReflElem, a = b ↔ F2Eq (embedW a.word).1 (embedW b.word).1) ∧
    -- (3) Pillar 1: Fan 3-port coordinate gauge invariance (single-step + trace)
    (∀ (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) (N : CostNet Nat KS.K) (γ : FanGauge Nat)
        (u v : Nat) (fr : Fresh4 Nat) (N' : CostNet Nat KS.K) (info : StepInfo KS.K),
        NetWF N → IsFanOnlyGauge N γ → fr.disjointFrom N →
        stepNet bridgeOf KS N u v fr = some (N', info) →
        stepNet bridgeOf KS (gaugeNet γ N) u v fr =
          some (gaugeNet (postStepGauge γ u v fr info.rule) N', info) ∧
        IsFanOnlyGauge N' (postStepGauge γ u v fr info.rule)) ∧
    -- (4) Pillar 2: PR #8 §4 local cost table & full post-`COMM` virtual 2-copy replay
    (∀ a b m : Nat, a + m ≤ a + (1 + m) ∧ b ≤ b + 2 * (1 + m) ∧ a + m + b ≤ a + (1 + m) + b) ∧
    (∀ (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) (hKey : KS.K) (B E : List KS.K)
        (tr : List (SchedStep Nat)) (N Nf : CostNet Nat KS.K) (V : CostNet (VId Nat) KS.K)
        (zone : Nat → Zone) (θ : Port Nat → PosRat) (ref : Nat → RefEntry Nat) (γ : FanGauge Nat)
        (infos : List (StepInfo KS.K)),
        PostCommVirtualStepWitness (Id := Nat) bridgeOf KS hKey B E →
        VirtualSim KS N V zone θ hKey B E ref γ → TraceFresh bridgeOf KS N tr →
        runTrace bridgeOf KS N tr = some (Nf, infos) →
        ∃ (Vf : CostNet (VId Nat) KS.K) (trV : List (SchedStep (VId Nat))) (infosV : List (StepInfo KS.K)),
          runTrace bridgeOf KS V trV = some (Vf, infosV) ∧
          (∀ info ∈ infos, IsBadComm KS info →
            ∃ infoV ∈ infosV, IsBadComm KS infoV ∧ infoV.targetCost ≤ info.targetCost)) ∧
    -- (5) Pillar 3: `Nat.strongRecOn` no-bad-`COMM` + `66C` `OnlineTraceFaithful` discharge!
    (∀ (bridgeOf : PosHomeo → PosHomeo) (KS : KeySystem) (M : SealedForestPR8Model bridgeOf KS)
        (k : Nat) (N Nf : CostNet Nat KS.K) (tr : List (SchedStep Nat)) (infos : List (StepInfo KS.K)),
        M.Reach k N tr Nf infos → TraceFreeOfBadComm KS infos) ∧
    (∀ (bridgeOf : PosHomeo → PosHomeo) (M : SealedForestPR8Model bridgeOf reflWKeySystem)
        (tr : List (SchedStep Nat)) (on : OnlineF2Net Nat) (Nf : CostNet Nat ReflElem)
        (infos : List (StepInfo ReflElem)),
        OnlineSLPSync on →
        (∀ pfx sfx Nmid ipfx isfx, tr = pfx ++ sfx →
          runTrace bridgeOf reflWKeySystem on.net pfx = some (Nmid, ipfx) →
          runTrace bridgeOf reflWKeySystem Nmid sfx = some (Nf, isfx) →
          AnnSameKeyInv Nmid ∧ ∃ k, M.Reach k Nmid sfx Nf isfx) →
        runTrace bridgeOf reflWKeySystem on.net tr = some (Nf, infos) →
        OnlineTraceFaithful66C bridgeOf on tr ∧
        ∃ onf, runOnlineF2Trace bridgeOf on tr = some (onf, infos) ∧ onf.net = Nf ∧ OnlineSLPSync onf) := by
  refine ⟨betaFreeBridge_thetaOK, nativeBetaBridge_thetaOK, ReflElem.eq_iff_f2Eq,
    fun bridgeOf KS N γ u v fr N' info hWF hFO hFr hSt =>
      theorem_fan_coord_gauge_preserves_rules_and_cost bridgeOf KS N hWF γ hFO u v fr hFr N' info hSt,
    theorem_pr8_section4_local_cost_table,
    fun bridgeOf KS hKey B E tr N Nf V zone θ ref γ infos hStepW hSim hFr hRun =>
      theorem_postComm_full_trace_virtual_replay bridgeOf KS hKey B E hStepW tr N Nf V zone θ ref γ infos hSim hFr hRun,
    fun bridgeOf KS M k N Nf tr infos hR =>
      theorem_sealed_forest_no_bad_comm_by_strongRecOn bridgeOf KS M hR,
    fun bridgeOf M tr on Nf infos hSync hSfx hRun =>
      theorem_discharges_66c_OnlineTraceFaithful bridgeOf M tr on Nf infos hSync hSfx hRun⟩

end S8S10.PostCommFrontierF2Faithful
