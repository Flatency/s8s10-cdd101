/-
  Sprint 55 — Track 55D: Boss-2 Ultimate Native-Beta Red-Team on Single-Wire
  `TopSign` Complexity (`0`-`COMM` Submonoid Barrier, `0`-`COMM` NB ↔ BF Mirror
  Duality, `COMM ≥ 1` Copy-Tax vs Root-Cancellation) & Live-`PN` `dSepStack` Obstructions.

  Standalone Init-only Lean 4.24.0 formalization (zero outside modules, zero proof holes,
  zero unchecked reductions, zero custom postulates).

  Architecture (5 Sections):
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson's Group `F`
               Operators (`genX`, `genx`, `genxIntPow`, `liftHomeo`, `dOp`, `genFc`, `genKII`).
    SECTION 2: Assault 1 — Exact `0`-`COMM` Positive Submonoid Theorem, PR #6 `U(F)`
               Local-Expansion Proof, Root-Bump Cancellation Law, & `COMM ≥ 1` Copy-Tax:
               - `theorem_posMonoid_deltaAb_nonneg`: ∀ w ∈ ⟨X_0, x_0, F_c, dOp⟩^+, 0 ≤ ab_2 - ab_1;
               - `theorem_posMonoid_shifted_contraction`: ∀ w t, w(t) ≤ x_0^{ab_2(w)}(t);
               - `theorem_native_beta_0comm_posMonoid_excludes_FcInv_and_X1`: unconditionally
                 excludes BOTH `F_c^{-1}` (`genKII`) AND `X_1 = [X_0]` AND every `[1, ∞)`-fixing
                 expanding homeomorphism from the positive submonoid `PosMonoidWord`!
               - `theorem_pr6_U_operator_exact_expansion`: formalizes PR #6's `0`-`COMM` NB wire
                 `V_U(dF) = H⁻¹ · x · [H x²] · X³` (`H = X · dF`), proving `FixesGeOne` and exact
                 local inversion `V_U(dF)(dF(q)) = q/2` for `q ≤ 1/4`, yielding `E_pr6(1/32) = 1/16 > 1/32`
                 (`¬ IsContracting E_pr6`, breaking out of `PosMonoidWord` at `0` `COMM`s!);
               - `theorem_root_bump_lam_wrap_cancels_to_id`: single-`L` carrier with loop `id`
                 and ANY root wire `B` (e.g. `utS284`) cancels `v⁻¹ · id · v = id` under `λx. T x`;
               - `theorem_comm_ge1_copytax_beats_every_polynomial`: `2^{k+1} - 1` (`utS509`) and
                 `2^k + 2` (`utUA`, `utDirectUA3KI3`) dominate every polynomial `C * (k + 1)^d`.
    SECTION 3: Assault 2 — Exact Structural Obstruction Blocking `W_FC_Below1(k)`-to-`PN` Lifting:
               - `theorem_dupLamFan_bwd_le_one_eq_half`: ∀ U, ∀ y ≤ 1, (x · [U])⁻¹(y) = y / 2 ≤ 1/2;
               - `theorem_dupLamFan_crushes_wfc_below1_to_dsep_1`: even when a wire achieves
                 `w⁻¹(1) = 1 - 2^{-(2^k + 1)}`, colliding with any `dup_lam` fan crushes
                 `g⁻¹(1)` to `(1 - 2^{-(2^k + 1)}) / 2 < 1/2` (`HasExactDSepStack _ 1`)!
               - `theorem_hasFanFloor_and_lift2c_above1_flip`: every `dup_lam` fan satisfies
                 `1 < (x · [U])(1)` (`HasFanFloor`), pushing `Lift2C_D_FC(k)` to
                 `p = 2 - 2^{-(2^k + 1)} > 1 = q` with `g⁻¹(1) = 1/2` (`dSepStack = 1`) ∀ k!
    SECTION 4: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact 10-Rule
               `S8Net` Interaction-Net Engine (Raw Closed-UTLC ASTs):
               - `utGenx1_direct` (`ast=17`, st `4`, `0` COMM) = exact global `x_1`, AND
                 `utGenX1_direct` (`ast=15`, st `5`, `0` COMM) = exact global `X_1 = x_1⁻¹`
                 in BOTH NB & BF (refuting naive `0`-`COMM` NB monotonicity without `U(F)`!);
               - `utFC_I` (`ast=12`, halts st `7`, `0` COMM, 1 `L` node): root wire = `dOp(F_c⁻¹)`;
               - Exact `0`-`COMM` NB ↔ BF Mirror Duality: `utE_pr6` (`ast=39`, halts st `21`, `0` COMM,
                 NB expanding loop `1/64 ↦ 1/32, 1/32 ↦ 1/16, 1/16 ↦ 3/32` vs BF `id`) paired with
                 `utExpLam` (`ast=9`, halts st `6`, `0` COMM, BF expanding loop `F_c⁻¹` vs NB `id`);
               - `utS284` (`ast=22`, halts st `53`, `3` COMM, 1 `L` node, NB expanding root + `id` loop)
                 vs `utS284_lam` (`ast=25`, halts st `54`, `3` COMM, 1 `L` node, NB BOTH root & loop = `id`);
               - `utS509` (`ast=19`, `1` COMM, `7` stuck nodes) & `utUA` (`ast=22`, `3` COMM, `3` stuck nodes);
               - `utLift2C_D_FC 2` (`ast=56`, st `34`, BOTH NB & BF): `p = 31/16, q = 1, g(1) = 31/16, g⁻¹(1) = 1/2`.
    SECTION 5: Track 55D Crown Master Theorem
               (`track55d_native_beta_topsign_and_pn_precision_master`).
-/

namespace S8S10.NativeBetaTopSign55D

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

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [PosRat.lt_iff_not_le]
  intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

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

theorem PosRat.addNat_le_addNat_left {m n : Nat} (h : m ≤ n) (r : PosRat) :
    PosRat.addNat m r ≤ PosRat.addNat n r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((m * a.den + a.num) * a.den ≤ (n * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff]
  exact Nat.mul_le_mul_right a.den (Nat.add_le_add_right (Nat.mul_le_mul_right a.den h) a.num)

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
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := by change decide (1 * 1 ≤ 1 * 2) = true; decide
theorem PosRat.quarter_le_halfOne : PosRat.quarter ≤ PosRat.halfOne := by change decide (1 * 2 ≤ 1 * 4) = true; decide
theorem PosRat.quarter_le_one : PosRat.quarter ≤ PosRat.one := by change decide (1 * 1 ≤ 1 * 4) = true; decide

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

/-- Integer power `x_0^k` (`k ≥ 0` uses `genx`, `k < 0` uses `genX`). -/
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

/-- `x_1 = [x_0]` and `X_1 = [X_0] = x_1^{-1}`. -/
def genx1 : PosHomeo := liftHomeo genx
def genX1 : PosHomeo := liftHomeo genX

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
  | ofNat n =>
    change (iterateHomeo genx (n + 1)).fwd t = genx.fwd ((iterateHomeo genx n).fwd t)
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h0 : (Int.negSucc 0 + 1 : Int) = Int.ofNat 0 := by decide
      rw [h0]
      change t = genx.fwd (genX.fwd t)
      exact (genx_genX t).symm
    | succ m =>
      have hm : (Int.negSucc (m + 1) + 1 : Int) = Int.negSucc m := by omega
      rw [hm]
      change (iterateHomeo genX (m + 1)).fwd t = genx.fwd (genX.fwd ((iterateHomeo genX (m + 1)).fwd t))
      exact (genx_genX _).symm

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
      have hk : a + Int.ofNat (k + 1) = (a + Int.ofNat k) + 1 := by
        simp only [Int.ofNat_eq_coe]; omega
      rw [hk, genxIntPow_step_pos, ih]
      rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h0 : a + Int.negSucc 0 = a - 1 := by
        rw [Int.negSucc_eq]; omega
      rw [h0, genxIntPow_step_neg]
      rfl
    | succ k ih =>
      have hk : a + Int.negSucc (k + 1) = (a + Int.negSucc k) - 1 := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [hk, genxIntPow_step_neg, ih]
      rfl

theorem genxIntPow_comm_conj (z : Int) (t : PosRat) :
    genX.fwd ((genxIntPow z).fwd (genx.fwd t)) = (genxIntPow z).fwd t := by
  have h1 : genX.fwd ((genxIntPow z).fwd (genx.fwd t)) =
            (genxIntPow (Int.ofNat 1 + z + Int.negSucc 0)).fwd t := by
    rw [genxIntPow_add (Int.ofNat 1 + z) (Int.negSucc 0) t,
        genxIntPow_add (Int.ofNat 1) z t]
    rfl
  have hz : Int.ofNat 1 + z + Int.negSucc 0 = z := by
    rw [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
  rw [h1, hz]

theorem iterateHomeo_genx_gt_one (n : Nat) {t : PosRat} (ht : PosRat.one < t) :
    (iterateHomeo genx n).fwd t = PosRat.addNat n t := by
  induction n with
  | zero => rw [PosRat.addNat_zero]; rfl
  | succ k ih =>
    change genx.fwd ((iterateHomeo genx k).fwd t) = PosRat.addNat (k + 1) t
    rw [ih]
    have h1k : PosRat.one < PosRat.addNat k t := by
      cases k with
      | zero => rw [PosRat.addNat_zero]; exact ht
      | succ r =>
        have hpos : PosRat.one < PosRat.addNat 1 (PosRat.addNat r t) := PosRat.one_lt_addNat_one _
        rw [← PosRat.addNat_add, Nat.add_comm 1 r] at hpos; exact hpos
    rw [genx_eval_gt_one h1k, Nat.add_comm k 1, PosRat.addNat_add]

theorem iterateHomeo_genX_addNat (n : Nat) (r : PosRat) :
    (iterateHomeo genX n).fwd (PosRat.addNat (n + 1) r) = PosRat.addNat 1 r := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterateHomeo_succ_left]
    have hgt2 : PosRat.two < PosRat.addNat (k + 1 + 1) r := by
      have h1 : PosRat.addNat (k + 1 + 1) r = PosRat.addNat 1 (PosRat.addNat (k + 1) r) := by
        rw [← PosRat.addNat_add]; congr 1; omega
      rw [h1, ← PosRat.addNat_one_one]
      apply (PosRat.addNat_lt_addNat 1).mpr
      have h2 : PosRat.addNat (k + 1) r = PosRat.addNat 1 (PosRat.addNat k r) := by
        rw [← PosRat.addNat_add]; congr 1; omega
      rw [h2]; exact PosRat.one_lt_addNat_one _
    have hsub : PosRat.subOne (PosRat.addNat (k + 1 + 1) r) = PosRat.addNat (k + 1) r := by
      have h1 : PosRat.addNat (k + 1 + 1) r = PosRat.addNat 1 (PosRat.addNat (k + 1) r) := by
        rw [← PosRat.addNat_add]; congr 1; omega
      rw [h1, PosRat.subOne_addNat_one]
    rw [genX_eval_gt_two hgt2, hsub, ih]

theorem iterateHomeo_genx_genX_cancel (n : Nat) (t : PosRat) :
    (iterateHomeo genx n).fwd ((iterateHomeo genX n).fwd t) = t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterateHomeo_succ_left]
    change (iterateHomeo genx k).fwd (genx.fwd (genX.fwd ((iterateHomeo genX k).fwd t))) = t
    rw [genx_genX, ih]

theorem theorem_unshrink_conjugation_exact (W : PosHomeo) (d : Nat) (t : PosRat) :
    (PosHomeo.comp (PosHomeo.comp (iterateHomeo genX d) (dOpIter d W)) (iterateHomeo genx d)).fwd t =
    W.fwd t := by
  induction d generalizing t with
  | zero => rfl
  | succ k ih =>
    change (iterateHomeo genx (k + 1)).fwd
             (genX.fwd ((dOpIter k W).fwd (genx.fwd ((iterateHomeo genX (k + 1)).fwd t)))) = W.fwd t
    rw [iterateHomeo_succ_left genx k]
    change (iterateHomeo genx k).fwd
             (genx.fwd (genX.fwd ((dOpIter k W).fwd (genx.fwd (genX.fwd ((iterateHomeo genX k).fwd t)))))) = W.fwd t
    rw [genx_genX, genx_genX]
    exact ih t


/-! ============================================================================
    SECTION 2: Assault 1 — Positive `0`-`COMM` Submonoid Barrier, PR #6 `U(F)`
               Local Expansion, Root-Bump Cancellation, & `COMM ≥ 1` Copy-Tax
    ============================================================================ -/

/-- A positive homeomorphism is globally monotone-contracting if `∀ t, w(t) ≤ t`. -/
def IsContracting (w : PosHomeo) : Prop :=
  ∀ t : PosRat, w.fwd t ≤ t

/-- A positive homeomorphism fixes the high ray `[1, ∞)` pointwise. -/
def FixesGeOne (w : PosHomeo) : Prop :=
  ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t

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
      have hstep1 : genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.double (PosRat.subOne (PosRat.double t))))) ≤
                    genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.double t))) :=
        genX.mono (genX.mono hle_2t_1)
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

theorem dOp_fixesGeOne {V : PosHomeo} (hV : FixesGeOne V) : FixesGeOne (dOp V) := by
  intro t ht
  change genX.fwd (V.fwd (genx.fwd t)) = t
  have h1x : PosRat.one ≤ genx.fwd t := by
    by_cases heq : t = PosRat.one
    · subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one]; exact PosRat.le_of_lt PosRat.one_lt_two
    · have h1t : PosRat.one < t := PosRat.lt_of_le_of_ne ht (Ne.symm heq)
      rw [genx_eval_gt_one h1t]; exact PosRat.le_of_lt (PosRat.one_lt_addNat_one t)
  rw [hV (genx.fwd t) h1x, genX_genx]

theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := by
  intro t ht
  change v.fwd (u.fwd t) = t
  rw [hu t ht, hv t ht]

theorem genKII_fixesGeOne : FixesGeOne genKII := by
  intro t ht
  have hinv : genFc.fwd t = t := genFc_fixesGeOne t ht
  have hcomp : ∀ u : PosRat, genKII.fwd (genFc.fwd u) = u := by
    intro u
    change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
            (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd u))))))) = u
    rw [genx_genX, genx_genX]
    have hl : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd u)) = genx.fwd u :=
      (liftHomeo genX).fwd_bwd _
    rw [hl, genX_genx]
  calc genKII.fwd t = genKII.fwd (genFc.fwd t) := by rw [hinv]
    _ = t := hcomp t

/-- Exact positive `0`-`COMM` submonoid generated by `{X_0, x_0, F_c}` and closed under `dOp`
    (containing `x_1 = X_0 · F_c · x_0^2` and all `x_n`). -/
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

/-- Exact Thompson-`F` abelianization `ab(w) = (slope_0, shift_∞) ∈ ℤ × ℤ`. -/
def PosMonoidWord.ab : PosMonoidWord → Int × Int
  | .id => (0, 0)
  | .X0 => (-1, -1)
  | .x0 => (1, 1)
  | .fc => (-1, 0)
  | .conjD w => w.ab
  | .comp u v => (u.ab.1 + v.ab.1, u.ab.2 + v.ab.2)

/-- Abelianization gap functional `Δ(w) = ab_2(w) - ab_1(w)`. -/
def PosMonoidWord.deltaAb (w : PosMonoidWord) : Int :=
  w.ab.2 - w.ab.1

/-- Canonical `x_1 = X_0 · F_c · x_0^2` inside `PosMonoidWord`. -/
def pmWord_x1 : PosMonoidWord :=
  .comp (.comp .X0 .fc) (.comp .x0 .x0)

theorem pmWord_x1_eval_eq_genx1 (t : PosRat) :
    pmWord_x1.eval.fwd t = genx1.fwd t := by
  change genx.fwd (genx.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genX.fwd t)))))) =
         (liftHomeo genx).fwd t
  rw [genx_genX, genx_genX, genx_genX]

/-- **SECTION 2A HEADLINE 1 (`theorem_posMonoid_deltaAb_nonneg`)**:
    Every word in the positive `0`-`COMM` submonoid `⟨X_0, x_0, F_c, dOp⟩^+` satisfies
    `Δ(w) = ab_2(w) - ab_1(w) ≥ 0` (counting the number of `F_c` occurrences), whereas
    `F_c^{-1}` has `ab = (1, 0)` (`Δ = -1 < 0`) and `X_1 = x_1^{-1}` has `ab = (0, -1)` (`Δ = -1 < 0`). -/
theorem theorem_posMonoid_deltaAb_nonneg (w : PosMonoidWord) :
    0 ≤ w.deltaAb := by
  induction w with
  | id => decide
  | X0 => decide
  | x0 => decide
  | fc => decide
  | conjD _ ih => exact ih
  | comp u v ihu ihv =>
    change 0 ≤ (u.ab.2 + v.ab.2) - (u.ab.1 + v.ab.1)
    change 0 ≤ u.ab.2 - u.ab.1 at ihu
    change 0 ≤ v.ab.2 - v.ab.1 at ihv
    omega

/-- **SECTION 2A HEADLINE 2 (`theorem_posMonoid_shifted_contraction`)**:
    GLOBAL SHIFTED CONTRACTION LAW:
    Every word `w ∈ ⟨X_0, x_0, F_c, dOp⟩^+` is bounded pointwise on all of `ℚ_{>0}` by
    the pure shift `x_0^{ab_2(w)}`:
      `∀ t ∈ ℚ_{>0}, w(t) ≤ x_0^{ab_2(w)}(t)`. -/
theorem theorem_posMonoid_shifted_contraction (w : PosMonoidWord) (t : PosRat) :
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
    have h1 : v.eval.fwd (u.eval.fwd t) ≤ (genxIntPow v.ab.2).fwd (u.eval.fwd t) :=
      ihv (u.eval.fwd t)
    have h2 : (genxIntPow v.ab.2).fwd (u.eval.fwd t) ≤
              (genxIntPow v.ab.2).fwd ((genxIntPow u.ab.2).fwd t) :=
      (genxIntPow v.ab.2).mono (ihu t)
    rw [← genxIntPow_add u.ab.2 v.ab.2 t] at h2
    exact PosRat.le_trans h1 h2

/-- Eventual exact high-ray shift predicate: `∃ M, ∀ r, f(M + 1 + r) = x_0^k(M + 1 + r)`. -/
def HasHighRayShift (f : PosHomeo) (k : Int) : Prop :=
  ∃ M : Nat, ∀ r : PosRat, f.fwd (PosRat.addNat (M + 1) r) = (genxIntPow k).fwd (PosRat.addNat (M + 1) r)

private theorem genxIntPow_addNat_of_large (k : Int) (M : Nat) (hM : k.natAbs ≤ M) (r : PosRat) :
    (genxIntPow k).fwd (PosRat.addNat (M + 1) r) =
    PosRat.addNat (((M + 1 : Int) + k).toNat) r := by
  cases k with
  | ofNat n =>
    have h1 : PosRat.one < PosRat.addNat (M + 1) r := by
      have ha : PosRat.addNat (M + 1) r = PosRat.addNat 1 (PosRat.addNat M r) := by
        rw [← PosRat.addNat_add]; congr 1; omega
      rw [ha]; exact PosRat.one_lt_addNat_one _
    change (iterateHomeo genx n).fwd (PosRat.addNat (M + 1) r) = _
    rw [iterateHomeo_genx_gt_one n h1, ← PosRat.addNat_add]
    congr 1
    rw [Int.ofNat_eq_coe]; omega
  | negSucc n =>
    have hle : n + 1 ≤ M := by
      have : (Int.negSucc n).natAbs = n + 1 := rfl
      omega
    have hsplit : PosRat.addNat (M + 1) r = PosRat.addNat ((n + 1) + 1) (PosRat.addNat (M - (n + 1)) r) := by
      rw [← PosRat.addNat_add]; congr 1; omega
    change (iterateHomeo genX (n + 1)).fwd (PosRat.addNat (M + 1) r) = _
    rw [hsplit, iterateHomeo_genX_addNat (n + 1), ← PosRat.addNat_add]
    congr 1
    rw [Int.negSucc_eq]; omega

theorem hasHighRayShift_unique {f : PosHomeo} {k1 k2 : Int}
    (h1 : HasHighRayShift f k1) (h2 : HasHighRayShift f k2) : k1 = k2 := by
  rcases h1 with ⟨M1, hM1⟩
  rcases h2 with ⟨M2, hM2⟩
  let M := M1 + M2 + k1.natAbs + k2.natAbs
  have hL : PosRat.addNat (M + 1) PosRat.one = PosRat.addNat (M1 + 1) (PosRat.addNat (M - M1) PosRat.one) := by
    rw [← PosRat.addNat_add]; congr 1; omega
  have hR : PosRat.addNat (M + 1) PosRat.one = PosRat.addNat (M2 + 1) (PosRat.addNat (M - M2) PosRat.one) := by
    rw [← PosRat.addNat_add]; congr 1; omega
  have heq1 : f.fwd (PosRat.addNat (M + 1) PosRat.one) = (genxIntPow k1).fwd (PosRat.addNat (M + 1) PosRat.one) := by
    rw [hL, hM1]
  have heq2 : f.fwd (PosRat.addNat (M + 1) PosRat.one) = (genxIntPow k2).fwd (PosRat.addNat (M + 1) PosRat.one) := by
    rw [hR, hM2]
  have heq : (genxIntPow k1).fwd (PosRat.addNat (M + 1) PosRat.one) =
             (genxIntPow k2).fwd (PosRat.addNat (M + 1) PosRat.one) := heq1.symm.trans heq2
  rw [genxIntPow_addNat_of_large k1 M (by omega), genxIntPow_addNat_of_large k2 M (by omega)] at heq
  have hnat : ((M + 1 : Int) + k1).toNat = ((M + 1 : Int) + k2).toNat := by
    have hq := Quotient.exact heq
    change (((M + 1 : Int) + k1).toNat * 1 + 1) * 1 =
           (((M + 1 : Int) + k2).toNat * 1 + 1) * 1 at hq
    omega
  omega

theorem posMonoid_hasHighRayShift (w : PosMonoidWord) : HasHighRayShift w.eval w.ab.2 := by
  induction w with
  | id => exact ⟨0, fun _ => rfl⟩
  | X0 => exact ⟨0, fun _ => rfl⟩
  | x0 => exact ⟨0, fun _ => rfl⟩
  | fc =>
    refine ⟨0, fun r => ?_⟩
    exact genFc_fixesGeOne _ (PosRat.le_of_lt (PosRat.one_lt_addNat_one r))
  | conjD u ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨M, fun r => ?_⟩
    change genX.fwd (u.eval.fwd (genx.fwd (PosRat.addNat (M + 1) r))) = (genxIntPow u.ab.2).fwd (PosRat.addNat (M + 1) r)
    have h1 : PosRat.one < PosRat.addNat (M + 1) r := by
      have ha : PosRat.addNat (M + 1) r = PosRat.addNat 1 (PosRat.addNat M r) := by
        rw [← PosRat.addNat_add]; congr 1; omega
      rw [ha]; exact PosRat.one_lt_addNat_one _
    rw [genx_eval_gt_one h1]
    have hshift : PosRat.addNat 1 (PosRat.addNat (M + 1) r) = PosRat.addNat (M + 1) (PosRat.addNat 1 r) := by
      rw [← PosRat.addNat_add, ← PosRat.addNat_add]; congr 1; omega
    rw [hshift, hM (PosRat.addNat 1 r), ← hshift, ← genx_eval_gt_one h1, genxIntPow_comm_conj]
  | comp u v ihu ihv =>
    rcases ihu with ⟨M1, hM1⟩
    rcases ihv with ⟨M2, hM2⟩
    let M := M1 + M2 + u.ab.2.natAbs + 1
    refine ⟨M, fun r => ?_⟩
    change v.eval.fwd (u.eval.fwd (PosRat.addNat (M + 1) r)) =
           (genxIntPow (u.ab.2 + v.ab.2)).fwd (PosRat.addNat (M + 1) r)
    have hu1 : PosRat.addNat (M + 1) r = PosRat.addNat (M1 + 1) (PosRat.addNat (M - M1) r) := by
      rw [← PosRat.addNat_add]; congr 1; omega
    have hu_eval : u.eval.fwd (PosRat.addNat (M + 1) r) = (genxIntPow u.ab.2).fwd (PosRat.addNat (M + 1) r) := by
      rw [hu1, hM1]
    rw [hu_eval]
    have hl := genxIntPow_addNat_of_large u.ab.2 M (by omega) r
    have hge : M2 + 1 ≤ ((M + 1 : Int) + u.ab.2).toNat := by omega
    have hv_split : PosRat.addNat (((M + 1 : Int) + u.ab.2).toNat) r =
                    PosRat.addNat (M2 + 1) (PosRat.addNat (((M + 1 : Int) + u.ab.2).toNat - (M2 + 1)) r) := by
      rw [← PosRat.addNat_add]; congr 1; omega
    rw [hl, hv_split, hM2, ← hv_split, ← hl, ← genxIntPow_add]

/-- **SECTION 2A HEADLINE 3 (`theorem_native_beta_0comm_posMonoid_excludes_FcInv_and_X1`)**:
    UNCONDITIONAL POSITIVE-SUBMONOID EXCLUSION THEOREM:
      1. Every `ab_2 = 0` element of `PosMonoidWord` (`⟨X_0, x_0, F_c, dOp⟩^+`) is globally contracting.
      2. NO element of `PosMonoidWord` can equal `F_c^{-1}` (`genKII`) pointwise on `ℚ_{>0}`.
      3. NO element of `PosMonoidWord` can equal `X_1 = [X_0]` (`genX1`) pointwise on `ℚ_{>0}`.
      4. NO element of `PosMonoidWord` can equal ANY `[1, ∞)`-fixing strictly expanding homeomorphism! -/
theorem theorem_native_beta_0comm_posMonoid_excludes_FcInv_and_X1 :
    (∀ w : PosMonoidWord, w.ab.2 = 0 → IsContracting w.eval) ∧
    (∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = genKII.fwd t)) ∧
    (∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = genX1.fwd t)) ∧
    (∀ (E : PosHomeo), FixesGeOne E → ¬ IsContracting E →
      ∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = E.fwd t)) := by
  have h1 : ∀ w : PosMonoidWord, w.ab.2 = 0 → IsContracting w.eval := by
    intro w h0 t
    have h := theorem_posMonoid_shifted_contraction w t
    rw [h0] at h; exact h
  have h4 : ∀ (E : PosHomeo), FixesGeOne E → ¬ IsContracting E →
            ∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = E.fwd t) := by
    intro E hFix hNotC w heq
    have hShiftW : HasHighRayShift w.eval w.ab.2 := posMonoid_hasHighRayShift w
    have hShiftE : HasHighRayShift w.eval 0 :=
      ⟨0, fun r => (heq _).trans (hFix _ (PosRat.le_of_lt (PosRat.one_lt_addNat_one r)))⟩
    have hab0 : w.ab.2 = 0 := hasHighRayShift_unique hShiftW hShiftE
    apply hNotC
    intro t
    rw [← heq t]
    exact h1 w hab0 t
  have hNotKII : ¬ IsContracting genKII := by
    intro hK
    have hhalf := hK PosRat.halfOne
    have hfc34 : genFc.fwd PosRat.threeQuarters = PosRat.halfOne := by
      have h34_1 : PosRat.threeQuarters ≤ PosRat.one := by change decide (3 * 1 ≤ 1 * 4) = true; decide
      have hdbl34 : PosRat.double PosRat.threeQuarters = PosRat.addNat 1 PosRat.halfOne := by
        apply Quotient.sound; change (2 * 3) * 2 = (1 * 2 + 1) * 4; decide
      have hval2 : PosRat.addNat 1 (PosRat.double PosRat.halfOne) = PosRat.two := by
        rw [PosRat.double_halfOne, PosRat.addNat_one_one]
      change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd PosRat.threeQuarters))) = PosRat.halfOne
      rw [genx_eval_le_one h34_1, hdbl34, liftHomeo_eval_gt_one genx (PosRat.one_lt_addNat_one _),
          PosRat.subOne_addNat_one, genx_eval_le_one PosRat.halfOne_le_one, hval2,
          genX_eval_le_two (PosRat.le_refl _), PosRat.half_two,
          genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
    have hcomp : ∀ u : PosRat, genKII.fwd (genFc.fwd u) = u := by
      intro u
      change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
              (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd u))))))) = u
      rw [genx_genX, genx_genX]
      have hl : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd u)) = genx.fwd u :=
        (liftHomeo genX).fwd_bwd _
      rw [hl, genX_genx]
    have hk_val : genKII.fwd PosRat.halfOne = PosRat.threeQuarters := by
      rw [← hfc34, hcomp]
    rw [hk_val] at hhalf
    have hcontra : ¬ (PosRat.threeQuarters ≤ PosRat.halfOne) := by
      change ¬ (decide (3 * 2 ≤ 1 * 4) = true); decide
    exact hcontra hhalf
  have h2 : ∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = genKII.fwd t) :=
    h4 genKII genKII_fixesGeOne hNotKII
  have h3 : ∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = genX1.fwd t) := by
    intro w heq
    have hShiftW : HasHighRayShift w.eval w.ab.2 := posMonoid_hasHighRayShift w
    have hShiftX1 : HasHighRayShift w.eval (-1) := by
      refine ⟨2, fun r => ?_⟩
      rw [heq]
      have h3eq : PosRat.addNat 3 r = PosRat.addNat 1 (PosRat.addNat 2 r) := by
        rw [← PosRat.addNat_add]
      have h2eq : PosRat.addNat 2 r = PosRat.addNat 1 (PosRat.addNat 1 r) := by
        rw [← PosRat.addNat_add]
      have h2gt1 : PosRat.one < PosRat.addNat 2 r := by
        rw [h2eq]; exact PosRat.one_lt_addNat_one _
      have h2gt2 : PosRat.two < PosRat.addNat 2 r := by
        rw [h2eq, ← PosRat.addNat_one_one]
        exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
      have h3gt1 : PosRat.one < PosRat.addNat 3 r := by
        rw [h3eq]; exact PosRat.one_lt_addNat_one _
      have h3gt2 : PosRat.two < PosRat.addNat 3 r := by
        rw [h3eq, ← PosRat.addNat_one_one]
        exact (PosRat.addNat_lt_addNat 1).mpr h2gt1
      have hsub3 : PosRat.subOne (PosRat.addNat 3 r) = PosRat.addNat 2 r := by
        rw [h3eq, PosRat.subOne_addNat_one]
      have hsub2 : PosRat.subOne (PosRat.addNat 2 r) = PosRat.addNat 1 r := by
        rw [h2eq, PosRat.subOne_addNat_one]
      change (liftHomeo genX).fwd (PosRat.addNat 3 r) = genX.fwd (PosRat.addNat 3 r)
      rw [liftHomeo_eval_gt_one genX h3gt1, hsub3, genX_eval_gt_two h2gt2, hsub2,
          genX_eval_gt_two h3gt2, hsub3, h2eq]
    exact False.elim (by
      have hab : w.ab.2 = -1 := hasHighRayShift_unique hShiftW hShiftX1
      have hbound := theorem_posMonoid_shifted_contraction w PosRat.one
      rw [hab, heq PosRat.one] at hbound
      change (liftHomeo genX).fwd PosRat.one ≤ genX.fwd PosRat.one at hbound
      rw [liftHomeo_eval_le_one genX (PosRat.le_refl _),
          genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two),
          PosRat.half_one_eq_halfOne] at hbound
      have hcontra : ¬ (PosRat.one ≤ PosRat.halfOne) := by
        change ¬ (decide (1 * 2 ≤ 1 * 1) = true); decide
      exact hcontra hbound)
  exact ⟨h1, h2, h3, h4⟩

-- === SECTION 2B: PR #6 Exact 0-COMM Native-Beta U(F) Operator (V_U) & E_pr6 ===

/-- Exact `0`-`COMM` Native-Beta wire produced by PR #6's `U(F) = λy. W(S) ((F K) y)`:
    `V_U(dF) = H⁻¹ · x · [H · x²] · X³` where `H = X · dF`. -/
def pr6UWire (dF : PosHomeo) : PosHomeo :=
  let H := PosHomeo.comp genX dF
  PosHomeo.comp
    (PosHomeo.comp (PosHomeo.comp H.inv genx) (liftHomeo (PosHomeo.comp H (iterateHomeo genx 2))))
    (iterateHomeo genX 3)

/-- Exact `0`-`COMM` Native-Beta single-`L` expanding carrier `E_pr6 = U(C(F_c, F_c))`
    with `dF = dOp(F_c) · dOp(F_c)`. -/
def wire_E_pr6 : PosHomeo :=
  pr6UWire (PosHomeo.comp (dOp genFc) (dOp genFc))

/-- **SECTION 2B HEADLINE 1 (`theorem_pr6_U_fixes_ge_one`)**:
    For EVERY `dF` fixing `[1, ∞)` pointwise, PR #6's `0`-`COMM` Native-Beta `V_U(dF)`
    ALSO fixes `[1, ∞)` pointwise! -/
theorem theorem_pr6_U_fixes_ge_one {dF : PosHomeo} (hFix : FixesGeOne dF) :
    FixesGeOne (pr6UWire dF) := by
  intro t ht
  have hFixBwd : ∀ u : PosRat, PosRat.one ≤ u → dF.bwd u = u := by
    intro u hu
    calc dF.bwd u = dF.bwd (dF.fwd u) := by rw [hFix u hu]
      _ = u := dF.bwd_fwd u
  have hx1_gt1 : PosRat.one < genx.fwd t := by
    by_cases heq : t = PosRat.one
    · subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one]; exact PosRat.one_lt_two
    · have h1t : PosRat.one < t := PosRat.lt_of_le_of_ne ht (Ne.symm heq)
      rw [genx_eval_gt_one h1t]; exact PosRat.one_lt_addNat_one t
  -- Step 1: `H⁻¹(t) = genx(dF⁻¹(t)) = genx(t)`!
  -- Step 2: `genx(H⁻¹(t)) = genx(genx(t)) = 1 + genx(t) > 1`!
  -- Step 3: `[H · x²](1 + genx(t)) = 1 + x²(dF(X(genx(t)))) = 1 + x²(dF(t)) = 1 + x²(t) = 1 + (1 + genx(t))`!
  -- Step 4: `X³(1 + (1 + genx(t))) = X(X(X(1 + 1 + genx(t)))) = X(genx(t)) = t`!
  change (iterateHomeo genX 3).fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX dF) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd (dF.bwd t)))) = t
  rw [hFixBwd t ht, genx_eval_gt_one hx1_gt1,
      liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]
  change (iterateHomeo genX 3).fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd (genx.fwd t)))))) = t
  rw [genX_genx, hFix t ht, genx_eval_gt_one hx1_gt1]
  have hgt2a : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (genx.fwd t)) := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr (PosRat.one_lt_addNat_one _)
  have hgt2b : PosRat.two < PosRat.addNat 1 (genx.fwd t) := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hx1_gt1
  change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.addNat 1 (genx.fwd t))))) = t
  rw [genX_eval_gt_two hgt2a, PosRat.subOne_addNat_one,
      genX_eval_gt_two hgt2b, PosRat.subOne_addNat_one, genX_genx]

/-- **SECTION 2B HEADLINE 2 (`theorem_pr6_U_local_inverse_law`)**:
    EXACT LOCAL INVERSION LAW OF `0`-`COMM` NATIVE BETA `U(F)`:
    For EVERY `dF` and EVERY `q ≤ 1/4`, `V_U(dF)(dF(q)) = q / 2`! -/
theorem theorem_pr6_U_local_inverse_law (dF : PosHomeo) {q : PosRat} (hq : q ≤ PosRat.quarter) :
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
      genX_eval_le_two h2q_2, PosRat.half_double,
      genX_eval_le_two hq2]

/-- **SECTION 2B HEADLINE 3 (`theorem_E_pr6_breaks_posMonoid_at_0comm`)**:
    PR #6's `0`-`COMM` Native-Beta carrier `E_pr6 = U(C(F_c, F_c))` fixes `[1, ∞)` pointwise,
    strictly expands `1/32 ↦ 1/16 > 1/32` (`¬ IsContracting wire_E_pr6`), and therefore
    ESCAPES the positive `0`-`COMM` submonoid `PosMonoidWord` using ZERO `COMM`s! -/
theorem theorem_E_pr6_breaks_posMonoid_at_0comm :
    FixesGeOne wire_E_pr6 ∧
    wire_E_pr6.fwd PosRat.thirtySecond = PosRat.sixteenth ∧
    PosRat.thirtySecond < wire_E_pr6.fwd PosRat.thirtySecond ∧
    ¬ IsContracting wire_E_pr6 ∧
    (∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = wire_E_pr6.fwd t)) := by
  have hdFix : FixesGeOne (PosHomeo.comp (dOp genFc) (dOp genFc)) :=
    comp_fixesGeOne (dOp_fixesGeOne genFc_fixesGeOne) (dOp_fixesGeOne genFc_fixesGeOne)
  have hFixE : FixesGeOne wire_E_pr6 := theorem_pr6_U_fixes_ge_one hdFix
  -- Compute `dOp(genFc)(1/8) = 1/16` and `dOp(genFc)(1/16) = 1/32`!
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
  have h18_q : PosRat.eighth ≤ PosRat.quarter := by change decide (1 * 4 ≤ 1 * 8) = true; decide
  have h116_q : PosRat.sixteenth ≤ PosRat.quarter := by change decide (1 * 4 ≤ 1 * 16) = true; decide
  have hhalf_18 : PosRat.half PosRat.eighth = PosRat.sixteenth := by apply Quotient.sound; change 1 * 16 = 1 * (2 * 8); decide
  have hhalf_116 : PosRat.half PosRat.sixteenth = PosRat.thirtySecond := by apply Quotient.sound; change 1 * 32 = 1 * (2 * 16); decide
  have hdF_18 : (PosHomeo.comp (dOp genFc) (dOp genFc)).fwd PosRat.eighth = PosRat.thirtySecond := by
    change (dOp genFc).fwd ((dOp genFc).fwd PosRat.eighth) = PosRat.thirtySecond
    rw [hdOp_half PosRat.eighth h18_q, hhalf_18, hdOp_half PosRat.sixteenth h116_q, hhalf_116]
  have hE32 : wire_E_pr6.fwd PosRat.thirtySecond = PosRat.sixteenth := by
    rw [← hdF_18]
    have hinv := theorem_pr6_U_local_inverse_law (PosHomeo.comp (dOp genFc) (dOp genFc)) h18_q
    rw [hhalf_18] at hinv
    exact hinv
  have hlt : PosRat.thirtySecond < PosRat.sixteenth := by change decide (1 * 32 ≤ 1 * 16) = false; decide
  have hNotC : ¬ IsContracting wire_E_pr6 := by
    intro hC
    have h32 := hC PosRat.thirtySecond
    rw [hE32] at h32
    exact (PosRat.lt_iff_not_le.mp hlt) h32
  exact ⟨hFixE, hE32, by rw [hE32]; exact hlt, hNotC,
         theorem_native_beta_0comm_posMonoid_excludes_FcInv_and_X1.2.2.2 wire_E_pr6 hFixE hNotC⟩

/-- **SECTION 2C HEADLINE 1 (`theorem_root_bump_lam_wrap_cancels_to_id`)**:
    ROOT-BUMP CANCELLATION OBSTRUCTION (explaining why `utS284_lam = λx. utS284 x` has constant
    `COMM = 3` yet `0` amplification):
    Any single-`L` carrier with loop wire `id` and ANY root wire `B` (emitting bridge `v`)
    produces loop wire `v⁻¹ · id · v = id` identically when wrapped as `λx. T x`! -/
theorem theorem_root_bump_lam_wrap_cancels_to_id (v : PosHomeo) (t : PosRat) :
    (PosHomeo.comp (PosHomeo.comp v.inv PosHomeo.id) v).fwd t = t :=
  v.fwd_bwd t

private theorem pow2_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by have ih := pow2_gt_self n; rw [Nat.pow_succ]; omega

private theorem two_mul_lt_pow2 (n : Nat) (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ r ih =>
    by_cases h3 : r < 3
    · have hr : r = 2 := by omega
      subst hr; decide
    · have ihr := ih (by omega)
      rw [Nat.pow_succ]; omega

/-- **SECTION 2C HEADLINE 2 (`theorem_comm_ge1_copytax_beats_every_polynomial`)**:
    Every known `COMM ≥ 1` non-`U(F)` expanding carrier with stuck fans (`utS509`: `2^{k+1} - 1`,
    `utUA` & `utDirectUA3KI3`: `2^k + 2`) incurs super-polynomial `COMM` copy-tax, beating
    EVERY polynomial `C * (k + 1)^d`! -/
theorem theorem_comm_ge1_copytax_beats_every_polynomial (C d : Nat) :
    ∃ k : Nat, C * (k + 1) ^ d < 2 ^ (k + 1) - 1 ∧ C * (k + 1) ^ d < 2 ^ k + 2 := by
  let j := C + d + 3
  refine ⟨(d + 1) * (2 * j), ?_⟩
  have hj1 : d + 2 ≤ 2 ^ j :=
    Nat.le_trans (show d + 2 ≤ j by omega) (Nat.le_of_lt (pow2_gt_self j))
  have hj2 : 2 * j < 2 ^ j := two_mul_lt_pow2 j (by omega)
  have hk_lt : (d + 1) * (2 * j) + 1 ≤ 2 ^ (2 * j) := by
    have h1 : (d + 1) * (2 * j) + 1 ≤ (d + 2) * (2 * j) := by
      rw [Nat.add_mul (d + 1) 1 (2 * j), Nat.one_mul]; omega
    have h2 : (d + 2) * (2 * j) ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul hj1 (Nat.le_of_lt hj2)
    have h3 : 2 ^ j * 2 ^ j = 2 ^ (2 * j) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  have hC_lt : C < 2 ^ (2 * j) := by
    have hCj : C < 2 * j := by omega
    have h2j : 2 * j < 2 ^ (2 * j) := pow2_gt_self (2 * j)
    omega
  have hpow_le : ((d + 1) * (2 * j) + 1) ^ d ≤ (2 ^ (2 * j)) ^ d := Nat.pow_le_pow_left hk_lt d
  have hpow_pos : 0 < (2 ^ (2 * j)) ^ d := Nat.pow_pos (Nat.pow_pos (by decide))
  have hmul1 : C * ((d + 1) * (2 * j) + 1) ^ d ≤ C * (2 ^ (2 * j)) ^ d :=
    Nat.mul_le_mul_left C hpow_le
  have hmul2 : C * (2 ^ (2 * j)) ^ d < 2 ^ (2 * j) * (2 ^ (2 * j)) ^ d :=
    Nat.mul_lt_mul_of_pos_right hC_lt hpow_pos
  have hEq : 2 ^ (2 * j) * (2 ^ (2 * j)) ^ d = 2 ^ ((d + 1) * (2 * j)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (2 * j), Nat.add_comm]
  have hpow_succ : 2 ^ ((d + 1) * (2 * j) + 1) = 2 * 2 ^ ((d + 1) * (2 * j)) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos_big : 1 ≤ 2 ^ ((d + 1) * (2 * j)) := Nat.one_le_pow _ 2 (by decide)
  omega


/-! ============================================================================
    SECTION 3: Assault 2 — Exact Structural Obstruction Blocking
               `W_FC_Below1(k)`-to-`PN` Lifting (`dupLamFan` Half-Barrier & `HasFanFloor`)
    ============================================================================ -/

/-- Exact dyadic point `1 - 1 / 2^n` for `n ≥ 1`. -/
def oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) : PosRat :=
  PosRat.mk (2 ^ n - 1) (2 ^ n)
    (by
      have h2 : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
        simpa using this
      omega)
    (Nat.pow_pos (by decide))

/-- Exact canonical Thompson-`F` stack separation depth condition for `x < 1`. -/
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h

theorem oneMinusInvPow2_one_eq_half : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := by
  apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide

theorem hasExactDSepStack_one_iff {x : PosRat} (hx : x ≤ PosRat.halfOne) :
    HasExactDSepStack x 1 := by
  refine ⟨by decide, ?_, Or.inl rfl, ?_⟩
  · have hhalf_lt : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
    rw [PosRat.lt_iff_not_le]
    intro hge
    exact (PosRat.lt_iff_not_le.mp hhalf_lt) (PosRat.le_trans hge hx)
  · intro _
    rw [oneMinusInvPow2_one_eq_half]; exact hx

/-- **SECTION 3 HEADLINE 1 (`theorem_dupLamFan_bwd_le_one_eq_half`)**:
    UNIVERSAL `dup_lam` HALF-BARRIER:
    For EVERY `dup_lam` fan `wa = x · [U]` and EVERY `y ≤ 1`,
      `wa⁻¹(y) = y / 2 ≤ 1/2`! -/
theorem theorem_dupLamFan_bwd_le_one_eq_half (wb w : PosHomeo) {y : PosRat} (hy : y ≤ PosRat.one) :
    (dupLamFan wb w).bwd y = PosRat.half y ∧
    (dupLamFan wb w).bwd y ≤ PosRat.halfOne := by
  have hy2 : y ≤ PosRat.two := PosRat.le_trans hy (PosRat.le_of_lt PosRat.one_lt_two)
  have hbwd : (dupLamFan wb w).bwd y = PosRat.half y := by
    change genX.fwd ((liftHomeo (PosHomeo.comp wb w.inv)).bwd y) = PosRat.half y
    rw [liftHomeo_bwd_le_one _ hy, genX_eval_le_two hy2]
  have hle : PosRat.half y ≤ PosRat.halfOne := by
    rw [← PosRat.half_one_eq_halfOne]; exact PosRat.half_le_half.mpr hy
  exact ⟨hbwd, by rw [hbwd]; exact hle⟩

/-- **SECTION 3 HEADLINE 2 (`theorem_dupLamFan_crushes_wfc_below1_to_dsep_1`)**:
    EXACT `W_FC_Below1(k)`-TO-`PN` CRUSHING OBSTRUCTION:
    Even when a live wire `w_wire` hits exact exponential below-1 precision
    `w_wire⁻¹(wb_N(1)) = 1 - 2^{-(2^k + 1)}` (`dSepStack = 2^k + 1`),
    colliding ANY `dup_lam` fan `wa = dupLamFan wb_f w_f` across `w_wire` CRUSHES
    `g⁻¹(1) = wa⁻¹(w_wire⁻¹(wb_N(1)))` down to `PosRat.half (1 - 2^{-(2^k + 1)}) < 1/2`,
    collapsing `dSepStack` from `2^k + 1` ALL THE WAY TO **`1`** for ALL `k : Nat`! -/
theorem theorem_dupLamFan_crushes_wfc_below1_to_dsep_1
    (wb_f w_f w_wire wb_N : PosHomeo) (k : Nat)
    (hw : w_wire.bwd (wb_N.fwd PosRat.one) = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) :
    let g := PosHomeo.comp (PosHomeo.comp (dupLamFan wb_f w_f) w_wire) wb_N.inv
    g.bwd PosRat.one = PosRat.half (oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) ∧
    g.bwd PosRat.one < PosRat.halfOne ∧
    HasExactDSepStack (g.bwd PosRat.one) 1 := by
  intro g
  have hlt1 : oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) < PosRat.one := by
    change decide (1 * 2 ^ (2 ^ k + 1) ≤ (2 ^ (2 ^ k + 1) - 1) * 1) = false
    rw [decide_eq_false_iff_not]
    have hpos : 0 < 2 ^ (2 ^ k + 1) := Nat.pow_pos (by decide)
    omega
  have hle1 : oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) ≤ PosRat.one :=
    PosRat.le_of_lt hlt1
  have hbwd_g : g.bwd PosRat.one = (dupLamFan wb_f w_f).bwd (w_wire.bwd (wb_N.fwd PosRat.one)) := rfl
  have hcrushed : g.bwd PosRat.one = PosRat.half (oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) := by
    rw [hbwd_g, hw]
    exact (theorem_dupLamFan_bwd_le_one_eq_half wb_f w_f hle1).1
  have hlt_half : g.bwd PosRat.one < PosRat.halfOne := by
    rw [hcrushed, ← PosRat.half_one_eq_halfOne]
    exact PosRat.half_lt_half.mpr hlt1
  exact ⟨hcrushed, hlt_half, hasExactDSepStack_one_iff (PosRat.le_of_lt hlt_half)⟩

/-- **SECTION 3 HEADLINE 3 (`theorem_hasFanFloor_and_lift2c_above1_flip`)**:
    `HasFanFloor` & `Lift2C_D_FC(k)` ABOVE-`1` FLIP BARRIER:
      1. Every `dup_lam` fan `wa = dupLamFan wb w` satisfies `1 < wa(1)` (`= 1 + (wb · w⁻¹)(1)`).
      2. When `W_FC_Below1(k)`'s inverted wire (`w⁻¹(1) = 1 - 2^{-(2^k + 1)}`) enters `dup_lam`
         (`Lift2C_D_FC(k)`!), `wa_k(1) = 1 + (1 - 2^{-(2^k + 1)}) = 2 - 2^{-(2^k + 1)} > 1 = q`,
         flipping the collision strictly ABOVE `1` (`TopSign = +1`, `dSepStack = 0` on `g(1)`),
         while `wa_k⁻¹(1) = 1/2` (`HasExactDSepStack _ 1`) for ALL `k : Nat`! -/
theorem theorem_hasFanFloor_and_lift2c_above1_flip (wb w : PosHomeo) (k : Nat) :
    PosRat.one < (dupLamFan wb w).fwd PosRat.one ∧
    (∀ w_k : PosHomeo, w_k.bwd PosRat.one = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) →
      let wa_k := dupLamFan PosHomeo.id w_k
      wa_k.fwd PosRat.one = PosRat.addNat 1 (oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) ∧
      PosRat.one < wa_k.fwd PosRat.one ∧
      wa_k.bwd PosRat.one = PosRat.halfOne ∧
      HasExactDSepStack (wa_k.bwd PosRat.one) 1) := by
  have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
  have hfloor : ∀ u v : PosHomeo, (dupLamFan u v).fwd PosRat.one = PosRat.addNat 1 ((PosHomeo.comp u v.inv).fwd PosRat.one) := by
    intro u v
    change (liftHomeo (PosHomeo.comp u v.inv)).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
        liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]
  refine ⟨by rw [hfloor]; exact PosRat.one_lt_addNat_one _, ?_⟩
  intro w_k hw_k wa_k
  have hfwd : wa_k.fwd PosRat.one = PosRat.addNat 1 (oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) := by
    rw [hfloor PosHomeo.id w_k]
    change PosRat.addNat 1 (w_k.bwd PosRat.one) = _
    rw [hw_k]
  have hbwd : wa_k.bwd PosRat.one = PosRat.halfOne := by
    have h := (theorem_dupLamFan_bwd_le_one_eq_half PosHomeo.id w_k (PosRat.le_refl _)).1
    rw [PosRat.half_one_eq_halfOne] at h
    exact h
  exact ⟨hfwd, by rw [hfwd]; exact PosRat.one_lt_addNat_one _, hbwd,
         by rw [hbwd]; exact hasExactDSepStack_one_iff (PosRat.le_refl _)⟩


/-! ============================================================================
    SECTION 4: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact
               10-Rule `S8Net` Engine (Raw Closed-UTLC ASTs!)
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
def Dyad.threeHalves : Dyad := ⟨3, 1⟩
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

def utLams : Nat → UTTerm → UTTerm
  | 0, b => b
  | n + 1, b => .lam (utLams n b)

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

/-- Inspect front `P`-`N` query on `net.todo`: returns `some (p, q, g(1), g⁻¹(1))`. -/
def s8FrontPNQuery (net : S8Net) : Option (Dyad × Dyad × Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N then
        let p := paEval w (paEval ni.fw Dyad.one)
        let q := paEval nj.fw Dyad.one
        let g := paComp (paComp ni.fw w) (paInv nj.fw)
        some (p, q, paEval g Dyad.one, paEval (paInv g) Dyad.one)
      else none
    | _, _, _ => none
  | [] => none

/-- Inspect front `(L, A)` wire at 6 sample points `(1/4, 1/2, 3/4, 1, 3/2, 2)`. -/
def s8FrontLASixPts (net : S8Net) : Option (Dyad × Dyad × Dyad × Dyad × Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A then
        some (paEval w Dyad.quarter, paEval w Dyad.half, paEval w Dyad.threeQuarters,
              paEval w Dyad.one, paEval w Dyad.threeHalves, paEval w Dyad.two)
      else none
    | _, _, _ => none
  | [] => none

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

-- Closed UTLC Combinators & Sprint 55D Concrete Witnesses!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExpLam : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utSComb : UTTerm := .lam (.app (.var 0) utI)
def utWWrap (t : UTTerm) : UTTerm := .app (.lam (utLift 1 t)) utI
def utCComp (f g : UTTerm) : UTTerm := .lam (.app (utLift 1 g) (.app (utLift 1 f) (.var 0)))
def utUPr6 (f : UTTerm) : UTTerm := .lam (.app (utWWrap utSComb) (.app (.app (utLift 1 f) utK) (.var 0)))
def utE_pr6 : UTTerm := utUPr6 (utCComp utFc utFc)

def utS50 : UTTerm := .lam (.app (.var 0) (.lam (.var 1)))
def utSwap1 : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utS284 : UTTerm := .app (.app (.app utD utS50) (.app utSwap1 utI)) utI
def utS284_lam : UTTerm := .lam (.app utS284 (.var 0))
def utUA : UTTerm := .lam (.app (.app (.app utD utS50) (.app utSwap1 (.var 0))) utI)
def utS509 : UTTerm := .app utC2 (.lam (.lam (.app (.var 1) (.app utD (.lam (.var 1))))))

def utKRet : Nat → UTTerm → UTTerm
  | 0, e => e
  | s + 1, e => .app (.lam (utLift 1 (utKRet s e))) utI

def utLetSq (base : UTTerm) : Nat → UTTerm → UTTerm
  | 0, body => .app (.lam body) base
  | k + 1, body => utLetSq base k (.app (.lam body) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))

def utGenx1_direct : UTTerm :=
  .app (.lam (.app (.lam (.app (.var 0) utI)) (.app (.var 0) utI))) (.lam (.app (.var 0) utI))

def utGenX1_direct : UTTerm :=
  .app (.lam (.app (.var 0) (utKRet 1 utI))) (.lam (.app (.var 0) utI))

def utFC_I : UTTerm := .app utFc utI

def utLift2C_D_FC (k : Nat) : UTTerm :=
  utLetSq utFc k (.app (.lam (utLams (k + 1) (.app utD (.var (k + 1))))) (.app (.var 0) (utKRet (k + 1) utD)))

set_option maxRecDepth 300000 in
/-- **SECTION 4 WITNESS 1 (`theorem_kernel_cert_0comm_NB_exact_x1_and_X1`)**:
    Pure-kernel `0`-postulate certification that `0`-`COMM` closed-UTLC live `(L, A)` wires
    (ZERO `U(F)`!) ALREADY realize BOTH exact global `x_1 = [x_0]` (`astSize = 17`, step `4`)
    AND exact global `X_1 = x_1⁻¹ = [X_0]` (`astSize = 15`, step `5`, `Δ = -1 < 0`) in
    BOTH Native Beta AND Beta-Free — directly refuting the naive conjecture that `0`-`COMM`
    Native-Beta `(L, A)` wires are confined to `PosMonoidWord`! -/
theorem theorem_kernel_cert_0comm_NB_exact_x1_and_X1 :
    utGenx1_direct.isClosed = true ∧ utGenx1_direct.astSize = 17 ∧
    utGenX1_direct.isClosed = true ∧ utGenX1_direct.astSize = 15 ∧
    ((s8Run false 4 (s8CompileNet utGenx1_direct)).bind s8FrontLASixPts) =
      some (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩) ∧
    ((s8Run true 4 (s8CompileNet utGenx1_direct)).bind s8FrontLASixPts) =
      some (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩) ∧
    ((s8Run false 5 (s8CompileNet utGenX1_direct)).bind s8FrontLASixPts) =
      some (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩, ⟨5, 2⟩, ⟨3, 1⟩) ∧
    ((s8Run true 5 (s8CompileNet utGenX1_direct)).bind s8FrontLASixPts) =
      some (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩, ⟨5, 2⟩, ⟨3, 1⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 300000 in
/-- **SECTION 4 WITNESS 2 (`theorem_kernel_cert_0comm_NB_FC_I_root_FcInv`)**:
    Pure-kernel `0`-postulate certification that `utFC_I = F_c I` (`astSize = 12`, halts step `7`,
    `0` `COMM`s, 1 `L` node) emits the strictly expanding wire `dOp(F_c⁻¹) = x³ [X] X²`
    (`1/4 ↦ 3/8 > 1/4`, `1/2 ↦ 1/2`, `1 ↦ 1`, `2 ↦ 2`) on its root edge in BOTH NB & BF! -/
theorem theorem_kernel_cert_0comm_NB_FC_I_root_FcInv :
    utFC_I.isClosed = true ∧ utFC_I.astSize = 12 ∧
    ((s8Run false 7 (s8CompileNet utFC_I)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.one, Dyad.two))) =
      some (true, 0, (⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩), (⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩)) ∧
    ((s8Run true 7 (s8CompileNet utFC_I)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.one, Dyad.two))) =
      some (true, 0, (⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩), (⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 400000 in
/-- **SECTION 4 WITNESS 3 (`theorem_kernel_cert_0comm_mirror_duality_Epr6_vs_ExpLam`)**:
    Pure-kernel `0`-postulate certification of the EXACT `0`-`COMM` NB ↔ BF MIRROR DUALITY
    of single-`L` loop-expanding carriers:
      - `utE_pr6 = U(C(F_c, F_c))` (`astSize = 39`, halts step `21`, `0` `COMM`, 1 `L` node):
        **NB loop expands `(1/64, 1/32, 1/16, 1) ↦ (1/32, 1/16, 3/32, 1)`**, while **BF loop = `id`**!
      - `utExpLam` (`astSize = 9`, halts step `6`, `0` `COMM`, 1 `L` node):
        **BF loop expands `(1/4, 1/2, 3/4, 1) ↦ (1/2, 3/4, 7/8, 1)` (`F_c⁻¹`)**, while **NB loop = `id`**! -/
theorem theorem_kernel_cert_0comm_mirror_duality_Epr6_vs_ExpLam :
    utE_pr6.isClosed = true ∧ utE_pr6.astSize = 39 ∧
    utExpLam.isClosed = true ∧ utExpLam.astSize = 9 ∧
    ((s8Run false 21 (s8CompileNet utE_pr6)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.sixteenth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨3, 5⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 21 (s8CompileNet utE_pr6)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.sixteenth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 0⟩), (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 0⟩)) ∧
    ((s8Run true 6 (s8CompileNet utExpLam)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.threeQuarters, Dyad.one))) =
      some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨3, 2⟩, ⟨7, 3⟩, ⟨1, 0⟩)) ∧
    ((s8Run false 6 (s8CompileNet utExpLam)).bind
      (s8SingleLInspect (Dyad.quarter, Dyad.half, Dyad.threeQuarters, Dyad.one))) =
      some (true, 0, (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩), (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 4 WITNESS 4 (`theorem_kernel_cert_utS284_root_bump_and_lam_cancel`)**:
    Pure-kernel `0`-postulate certification of `utS284` vs `utS284_lam = λx. utS284 x` in NB:
      - `utS284` (`astSize = 22`, halts step `53`, `3` `COMM`, 1 `L` node): NB root wire expands
        `(1/8, 1/4, 3/8, 1) ↦ (1/4, 3/8, 7/16, 1)`, while loop wire = `id`;
      - `utS284_lam` (`astSize = 25`, halts step `54`, `3` `COMM`, 1 `L` node): BOTH root wire AND
        loop wire collapse identically to `id` (`0` amplification despite constant `COMM = 3`)! -/
theorem theorem_kernel_cert_utS284_root_bump_and_lam_cancel :
    utS284.isClosed = true ∧ utS284.astSize = 22 ∧
    utS284_lam.isClosed = true ∧ utS284_lam.astSize = 25 ∧
    ((s8Run false 53 (s8CompileNet utS284)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 3, (⟨1, 2⟩, ⟨3, 3⟩, ⟨7, 4⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩)) ∧
    ((s8Run false 54 (s8CompileNet utS284_lam)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 3, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 4 WITNESS 5 (`theorem_kernel_cert_utS509_and_utUA_stuck_fans`)**:
    Pure-kernel `0`-postulate certification that `utS509` (`ast=19`, `1` COMM) retains `7` stuck nodes
    and `utUA` (`ast=22`, `3` COMM) retains `3` stuck nodes at normal form in Native Beta — the exact
    structural source of their `2^{k+1}-1` / `2^k+2` copy-tax! -/
theorem theorem_kernel_cert_utS509_and_utUA_stuck_fans :
    utS509.isClosed = true ∧ utS509.astSize = 19 ∧
    utUA.isClosed = true ∧ utUA.astSize = 22 ∧
    ((s8Run false 26 (s8CompileNet utS509)).map (fun n => (n.todo.isEmpty, n.commCount, n.nodes.length))) =
      some (true, 1, 7) ∧
    ((s8Run false 51 (s8CompileNet utUA)).map (fun n => (n.todo.isEmpty, n.commCount, n.nodes.length))) =
      some (true, 3, 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 4 WITNESS 6 (`theorem_kernel_cert_Lift2C_D_FC_2_fanfloor_block`)**:
    Pure-kernel `0`-postulate certification of `utLift2C_D_FC 2` (`astSize = 56`, step `34`,
    BOTH NB & BF!): feeding `W_FC_Below1(2)` (`w⁻¹(1) = 31/32`) into a live `PN` collision
    hits exact `p = 31/16 = 2 - 2^{-4} > 1 = q`, `g(1) = 31/16`, `g⁻¹(1) = 1/2` (`dSepStack = 1`)! -/
theorem theorem_kernel_cert_Lift2C_D_FC_2_fanfloor_block :
    (utLift2C_D_FC 2).isClosed = true ∧ (utLift2C_D_FC 2).astSize = 56 ∧
    ((s8Run false 34 (s8CompileNet (utLift2C_D_FC 2))).bind s8FrontPNQuery) =
      some (⟨31, 4⟩, ⟨1, 0⟩, ⟨31, 4⟩, ⟨1, 1⟩) ∧
    ((s8Run true 34 (s8CompileNet (utLift2C_D_FC 2))).bind s8FrontPNQuery) =
      some (⟨31, 4⟩, ⟨1, 0⟩, ⟨31, 4⟩, ⟨1, 1⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 5: Track 55D Crown Master Theorem
    ============================================================================ -/

/-- **TRACK 55D CROWN MASTER THEOREM (`track55d_native_beta_topsign_and_pn_precision_master`)**:
    Unconditionally certifies BOTH Sprint 55D Assault breakthroughs in a single theorem:
      1. **Assault 1 — Native-Beta Single-Wire `TopSign` Dichotomy**:
         - Exact positive `0`-`COMM` submonoid barrier (`⟨X_0, x_0, F_c, dOp⟩^+`): `0 ≤ Δ(w)`,
           `w(t) ≤ x_0^{ab_2(w)}(t)`, unconditionally excluding `F_c^{-1}`, `X_1`, and every
           `[1, ∞)`-fixing expanding homeomorphism;
         - Pure-kernel `0`-postulate refutation of naive `0`-`COMM` NB monotonicity: real `0`-`COMM`
           NB `(L, A)` wires (ZERO `U(F)`) ALREADY realize exact global `x_1` (`ast=17`) and
           `X_1 = x_1⁻¹` (`ast=15`, `Δ = -1`), and `F_c I` (`ast=12`) emits root wire `dOp(F_c⁻¹)`;
         - Universal proof of PR #6's `0`-`COMM` NB `U(F)` local-inversion & expansion law
           (`E_pr6(1/32) = 1/16 > 1/32`, `FixesGeOne E_pr6`, `¬ IsContracting E_pr6`) plus
           pure-kernel `0`-postulate certification of the exact `0`-`COMM` NB ↔ BF Mirror Duality
           (`utE_pr6` expands in NB / `id` in BF vs `utExpLam` expands in BF / `id` in NB);
         - `COMM ≥ 1` non-`U(F)` dichotomy: root-bump cancellation (`utS284_lam` cancels `v⁻¹ · id · v = id`,
           pure-kernel certified) vs super-polynomial `COMM` copy-tax (`2^{k+1}-1` / `2^k+2`, stuck fans
           of `utS509` & `utUA` pure-kernel certified).
      2. **Assault 2 — Live-`PN` `W_FC_Below1(k)` Lifting Obstruction**:
         - Universal `dup_lam` half-barrier (`∀ y ≤ 1, wa⁻¹(y) = y / 2 ≤ 1/2`) crushing
           `W_FC_Below1(k)`'s `2^k + 1` wire precision to `HasExactDSepStack _ 1` ∀ k;
         - Universal `HasFanFloor` (`1 < wa(1)`) flipping `Lift2C_D_FC(k)` to `2 - 2^{-(2^k+1)} > 1`,
           pure-kernel certified at `k = 2` (`p = 31/16, q = 1, g⁻¹(1) = 1/2`) in BOTH NB & BF! -/
theorem track55d_native_beta_topsign_and_pn_precision_master :
    -- 1. Assault 1A: Positive 0-COMM Submonoid Barrier
    (∀ w : PosMonoidWord, 0 ≤ w.deltaAb ∧ ∀ t : PosRat, w.eval.fwd t ≤ (genxIntPow w.ab.2).fwd t) ∧
    (∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = genKII.fwd t)) ∧
    (∀ w : PosMonoidWord, ¬ (∀ t : PosRat, w.eval.fwd t = genX1.fwd t)) ∧
    -- 2. Assault 1B: PR #6 0-COMM NB U(F) Expansion & Root-Bump Cancellation & COMM>=1 Copy-Tax
    (FixesGeOne wire_E_pr6 ∧ wire_E_pr6.fwd PosRat.thirtySecond = PosRat.sixteenth ∧ ¬ IsContracting wire_E_pr6) ∧
    (∀ v : PosHomeo, ∀ t : PosRat, (PosHomeo.comp (PosHomeo.comp v.inv PosHomeo.id) v).fwd t = t) ∧
    (∀ C d : Nat, ∃ k : Nat, C * (k + 1) ^ d < 2 ^ (k + 1) - 1 ∧ C * (k + 1) ^ d < 2 ^ k + 2) ∧
    -- 3. Assault 2: Universal dup_lam Half-Barrier & HasFanFloor Lifting Obstruction
    (∀ wb w : PosHomeo, ∀ y : PosRat, y ≤ PosRat.one → (dupLamFan wb w).bwd y = PosRat.half y) ∧
    (∀ wb_f w_f w_wire wb_N : PosHomeo, ∀ k : Nat,
      w_wire.bwd (wb_N.fwd PosRat.one) = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) →
      HasExactDSepStack ((PosHomeo.comp (PosHomeo.comp (dupLamFan wb_f w_f) w_wire) wb_N.inv).bwd PosRat.one) 1) ∧
    (∀ wb w : PosHomeo, PosRat.one < (dupLamFan wb w).fwd PosRat.one) ∧
    -- 4. Pure-Kernel Zero-Postulate Concrete Certifications (Exact 10-Rule S8Net!)
    (((s8Run false 5 (s8CompileNet utGenX1_direct)).bind s8FrontLASixPts) =
      some (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩, ⟨5, 2⟩, ⟨3, 1⟩)) ∧
    (((s8Run false 21 (s8CompileNet utE_pr6)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.sixteenth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 0⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨3, 5⟩, ⟨1, 0⟩))) ∧
    (((s8Run true 21 (s8CompileNet utE_pr6)).bind
      (s8SingleLInspect (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.sixteenth, Dyad.one))) =
      some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 0⟩), (⟨1, 6⟩, ⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 0⟩))) ∧
    (((s8Run false 54 (s8CompileNet utS284_lam)).bind
      (s8SingleLInspect (Dyad.eighth, Dyad.quarter, Dyad.threeEighths, Dyad.one))) =
      some (true, 3, (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 0⟩))) ∧
    (((s8Run false 34 (s8CompileNet (utLift2C_D_FC 2))).bind s8FrontPNQuery) =
      some (⟨31, 4⟩, ⟨1, 0⟩, ⟨31, 4⟩, ⟨1, 1⟩)) :=
  ⟨fun w => ⟨theorem_posMonoid_deltaAb_nonneg w, theorem_posMonoid_shifted_contraction w⟩,
   theorem_native_beta_0comm_posMonoid_excludes_FcInv_and_X1.2.1,
   theorem_native_beta_0comm_posMonoid_excludes_FcInv_and_X1.2.2.1,
   ⟨theorem_E_pr6_breaks_posMonoid_at_0comm.1, theorem_E_pr6_breaks_posMonoid_at_0comm.2.1,
    theorem_E_pr6_breaks_posMonoid_at_0comm.2.2.2.1⟩,
   theorem_root_bump_lam_wrap_cancels_to_id,
   theorem_comm_ge1_copytax_beats_every_polynomial,
   fun wb w _ hy => (theorem_dupLamFan_bwd_le_one_eq_half wb w hy).1,
   fun wb_f w_f w_wire wb_N k hw => (theorem_dupLamFan_crushes_wfc_below1_to_dsep_1 wb_f w_f w_wire wb_N k hw).2.2,
   fun wb w => (theorem_hasFanFloor_and_lift2c_above1_flip wb w 0).1,
   theorem_kernel_cert_0comm_NB_exact_x1_and_X1.2.2.2.2.2.2.1,
   theorem_kernel_cert_0comm_mirror_duality_Epr6_vs_ExpLam.2.2.2.2.1,
   theorem_kernel_cert_0comm_mirror_duality_Epr6_vs_ExpLam.2.2.2.2.2.1,
   theorem_kernel_cert_utS284_root_bump_and_lam_cancel.2.2.2.2.2,
   theorem_kernel_cert_Lift2C_D_FC_2_fanfloor_block.2.2.1⟩

end S8S10.NativeBetaTopSign55D
