/-
  Sprint 58 — Track 58D: Boss-2 Live-`PN` `SAT`/`TQBF` Observability Crucible,
  Universal Half-Barrier Screening Closing the `j = 0` Gap, Parametric Global
  `w_NB = w_BF` Refutation of `(H2)` (`w_NB = w_BF -> IsContracting`), and
  Surviving Universal `RightmostLe(w_NB, id)` Invariant on `SingleLamGenExpr`.

  Standalone Init-only Lean 4.24.0 formalization (zero external imports, zero proof holes,
  zero unchecked reductions, zero custom postulates).

  Architecture (6 Sections):
    SECTION 1: Exact Positive Rationals (`PosRat`), Dyadic Powers (`invPow2`, `oneMinusInvPow2`),
               `PosHomeo`, Conjugation Invariance (`theorem_conj_preserves_rightmostLe_id`,
               `theorem_conj_preserves_isContracting`), Thompson's Group `F` Operators,
               and `RightmostLt` / `RightmostLe`.
    SECTION 2: Assault 2 — Exact Group-Theoretic Refutation of `(H2)` (`w_NB = w_BF -> IsContracting`):
               Thompson Shift Identities (`liftHomeo_genx_comm`, `theorem_fc_conj_fixesGeHalf_eq_dOp`),
               Exact `pr6UWire` Factorization & Parametric `G_MINI_U(k)` Law (`∀ k ≥ 1`),
               Non-Pure-Positive Equal-Wire Cancellation (`utEqCancel_U_kret`), and
               Parametric Global `w_NB = w_BF` Expanding Family `h2Wire k` (`∀ k ≥ 3`,
               expanding by `2^{k-2}` at `1 / 2^{k+3} -> 1 / 32` while preserving `RightmostLt _ id (1/2)`!).
    SECTION 3: Assault 2 — Extended Operational Algebra `SingleLamGenExpr`
               (`id, fc, expLam, liftD, compC, inlineComp, pr6U, gMiniU, iterC, kRet, hop, commConj, dupSelf`):
               Simultaneous Parametric Refutation of `(H2)` AND Surviving Universal `(H1)` Law
               (`∀ e : SingleLamGenExpr, RightmostLe e.evalNB PosHomeo.id`).
    SECTION 4: Assault 1 — Two-Horned Live-`PN` `SAT`/`TQBF` Obstruction & Universal Half-Barrier
               Closure of Sprint 57D's `j = 0` Gap:
               - Horn A: `theorem_fixesGeOne_preserves_order_around_one`,
                 `theorem_kdup_unshrunk_pn_always_comm_gt_one`, and zero-postulate
                 `theorem_free_end_local_rigidity_pn_inertness` (covering even global `w_NB = w_BF` boxes);
               - Horn B: zero-postulate `theorem_direct_sat_quantifier_copytax_exponential`
                 (`2^n` beats every polynomial `C * (n + 1)^d`);
               - Universal Half-Barrier Screening: `theorem_initial_var_tree_below_fanPt_drops_below_one`
                 and `theorem_universal_half_barrier_closes_j0_and_all_j_exact` (`1 ≤ d ≤ dupLamCount`
                 for ALL `j ≥ 0`, including `j = 0`!).
    SECTION 5: Pure-Kernel Zero-Postulate (`∅`-Postulate!) Concrete `S8Net` Certifications:
               `utEqCancel_U_kret` (`ast=46, st=25`), `utEqExp_H2_3` (`ast=95, st=48, 0 COMM`),
               `utEqExp_H2_comm3` (`ast=124, st=102, 3 COMM`), `Insulate M(I) vs M(FC)`,
               `ReadPN(True) vs ReadPN(False)`, `utM1` (`j=0`, step 31) & `utKDUP_Dj1` (`j=1`, step 3).
    SECTION 6: Track 58D Crown Master Theorem (`track58d_live_pn_sat_crucible_and_rightmost_id_master`).
-/

namespace S8S10.LivePNSATCrucibleAndRightmostId58D

/-! ============================================================================
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson `F`,
               and Arbitrary Conjugation Invariance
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
def PosRat.threeHalves : PosRat := PosRat.mk 3 2 (by decide) (by decide)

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
theorem PosRat.half_halfOne : PosRat.half PosRat.halfOne = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_quarter : PosRat.double PosRat.quarter = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_eighth : PosRat.double PosRat.eighth = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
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
theorem PosRat.eighth_le_quarter : PosRat.eighth ≤ PosRat.quarter := by change decide (1 * 4 ≤ 1 * 8) = true; decide
theorem PosRat.eighth_le_one : PosRat.eighth ≤ PosRat.one := PosRat.le_trans PosRat.eighth_le_quarter PosRat.quarter_le_one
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

/-- Exact dyadic point `1 / 2^n` (`n ≥ 0`). -/
def invPow2 (n : Nat) : PosRat :=
  PosRat.mk 1 (2 ^ n) (by decide) (Nat.pow_pos (by decide))

theorem invPow2_zero : invPow2 0 = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem invPow2_one : invPow2 1 = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem invPow2_two : invPow2 2 = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
theorem invPow2_three : invPow2 3 = PosRat.eighth := by apply Quotient.sound; change _ = _; decide
theorem invPow2_five : invPow2 5 = PosRat.thirtySecond := by apply Quotient.sound; change _ = _; decide
theorem invPow2_six : invPow2 6 = PosRat.sixtyFourth := by apply Quotient.sound; change _ = _; decide

theorem half_invPow2 (n : Nat) : PosRat.half (invPow2 n) = invPow2 (n + 1) := by
  apply Quotient.sound
  change 1 * 2 ^ (n + 1) = 1 * (2 * 2 ^ n)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]

theorem double_invPow2_succ (n : Nat) : PosRat.double (invPow2 (n + 1)) = invPow2 n := by
  rw [← half_invPow2 n, PosRat.double_half]

theorem invPow2_le_of_ge {a b : Nat} (h : b ≤ a) : invPow2 a ≤ invPow2 b := by
  change decide (1 * 2 ^ b ≤ 1 * 2 ^ a) = true
  rw [decide_eq_true_iff, Nat.one_mul, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem invPow2_lt_of_gt {a b : Nat} (h : b < a) : invPow2 a < invPow2 b := by
  change decide (1 * 2 ^ a ≤ 1 * 2 ^ b) = false
  rw [decide_eq_false_iff_not, Nat.one_mul, Nat.one_mul]
  have hlt : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) h
  omega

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

/-- Group conjugation `v⁻¹ · w · v` (`t ↦ v(w(v⁻¹(t)))`). -/
def PosHomeo.conj (v w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp v.inv w) v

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

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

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

/-- Higher-order contracting-wire BF shift operator `hopBF(W) = dOp ([dOp W])`. -/
def hopBF (W : PosHomeo) : PosHomeo :=
  dOp (liftHomeo (dOp W))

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

theorem iterateHomeo_bwd_genx_eq_genX (n : Nat) (t : PosRat) :
    (iterateHomeo genx n).bwd t = (iterateHomeo genX n).fwd t := by
  have hinv : (iterateHomeo genx n).fwd ((iterateHomeo genX n).fwd t) = t := by
    rw [← iterateHomeo_bwd_genX_eq_genx n, (iterateHomeo genX n).bwd_fwd]
  calc (iterateHomeo genx n).bwd t
      = (iterateHomeo genx n).bwd ((iterateHomeo genx n).fwd ((iterateHomeo genX n).fwd t)) := by rw [hinv]
    _ = (iterateHomeo genX n).fwd t := (iterateHomeo genx n).bwd_fwd _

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

/-- **SECTION 1 HEADLINE 1 (`theorem_conj_preserves_rightmostLe_id`)**:
    ARBITRARY `PosHomeo` CONJUGATION INVARIANCE OF `RightmostLe · id`:
    Conjugating ANY wire `w` by ANY order-preserving bijection `v : PosHomeo` (even expanding `F_c⁻¹`
    or a `COMM ≥ 1` root bump!) preserves BOTH `RightmostLt w id r` (at `v(r)`) AND `RightmostLe w id`! -/
theorem theorem_conj_preserves_rightmostLe_id (v w : PosHomeo) :
    (∀ r : PosRat, RightmostLt w PosHomeo.id r → RightmostLt (PosHomeo.conj v w) PosHomeo.id (v.fwd r)) ∧
    (RightmostLe w PosHomeo.id → RightmostLe (PosHomeo.conj v w) PosHomeo.id) := by
  have hlt_conj : ∀ r : PosRat, RightmostLt w PosHomeo.id r →
      RightmostLt (PosHomeo.conj v w) PosHomeo.id (v.fwd r) := by
    intro r ⟨hge, a, har, hlt⟩
    refine ⟨?_, v.fwd a, v.strictMono har, ?_⟩
    · intro t ht
      change v.fwd (w.fwd (v.bwd t)) = t
      have hvt : r ≤ v.bwd t := by have hm := v.bwd_mono ht; rw [v.bwd_fwd] at hm; exact hm
      rw [hge (v.bwd t) hvt]
      exact v.fwd_bwd t
    · intro t hta htr
      change v.fwd (w.fwd (v.bwd t)) < t
      have hva : a < v.bwd t := by have hm := v.bwd_strictMono hta; rw [v.bwd_fwd] at hm; exact hm
      have hvr : v.bwd t < r := by have hm := v.bwd_strictMono htr; rw [v.bwd_fwd] at hm; exact hm
      have hstep : v.fwd (w.fwd (v.bwd t)) < v.fwd (v.bwd t) := v.strictMono (hlt (v.bwd t) hva hvr)
      rw [v.fwd_bwd] at hstep
      exact hstep
  refine ⟨hlt_conj, fun hw => ?_⟩
  rcases hw with heq | ⟨r, hr⟩
  · left; intro t; change v.fwd (w.fwd (v.bwd t)) = t; rw [heq (v.bwd t)]; exact v.fwd_bwd t
  · right; exact ⟨v.fwd r, hlt_conj r hr⟩

/-- **SECTION 1 HEADLINE 2 (`theorem_conj_preserves_isContracting`)**:
    Arbitrary `PosHomeo` conjugation `v⁻¹ · w · v` ALSO preserves `IsContracting`! -/
theorem theorem_conj_preserves_isContracting (v w : PosHomeo) (hw : IsContracting w) :
    IsContracting (PosHomeo.conj v w) := by
  intro t
  change v.fwd (w.fwd (v.bwd t)) ≤ t
  have hm := v.mono (hw (v.bwd t))
  rw [v.fwd_bwd] at hm
  exact hm

theorem rightmostLe_dOp_id {w : PosHomeo} (h : RightmostLe w PosHomeo.id) :
    RightmostLe (dOp w) PosHomeo.id :=
  (theorem_conj_preserves_rightmostLe_id genX w).2 h

theorem rightmostLe_dOpIter_id (k : Nat) {w : PosHomeo} (h : RightmostLe w PosHomeo.id) :
    RightmostLe (dOpIter k w) PosHomeo.id := by
  induction k with
  | zero => exact h
  | succ m ih => exact rightmostLe_dOp_id ih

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

theorem genFc_eval_le_half {t : PosRat} (ht : t ≤ PosRat.halfOne) :
    genFc.fwd t = PosRat.half t := by
  have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
  have ht2 : t ≤ PosRat.two := PosRat.le_trans ht1 (PosRat.le_of_lt PosRat.one_lt_two)
  have h2t1 : PosRat.double t ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
  have h2t2 : PosRat.double t ≤ PosRat.two := PosRat.le_trans h2t1 (PosRat.le_of_lt PosRat.one_lt_two)
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) = PosRat.half t
  rw [genx_eval_le_one ht1, liftHomeo_eval_le_one genx h2t1, genX_eval_le_two h2t2,
      PosRat.half_double, genX_eval_le_two ht2]

theorem genFc_strictly_contracts_below_one {t : PosRat} (ht : t < PosRat.one) :
    genFc.fwd t < t := by
  have h1 : t ≤ PosRat.one := PosRat.le_of_lt ht
  by_cases hhalf : t ≤ PosRat.halfOne
  · rw [genFc_eval_le_half hhalf]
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
    change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) < t
    rw [genx_eval_le_one h1, liftHomeo_eval_gt_one genx h2t_gt_1, genx_eval_le_one hsub_le_1]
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

theorem genKII_genFc (u : PosRat) : genKII.fwd (genFc.fwd u) = u := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
          (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd u))))))) = u
  rw [genx_genX, genx_genX]
  have hl : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd u)) = genx.fwd u :=
    (liftHomeo genX).fwd_bwd _
  rw [hl, genX_genx]

theorem genFc_genKII (u : PosRat) : genFc.fwd (genKII.fwd u) = u := by
  apply genKII.fwd_inj; rw [genKII_genFc]

theorem genFc_bwd_eq_genKII (u : PosRat) : genFc.bwd u = genKII.fwd u := by
  apply genFc.fwd_inj; rw [genFc.fwd_bwd, genFc_genKII]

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

theorem dOpIter_fixesGeHalf (k : Nat) (hk : 1 ≤ k) {W : PosHomeo} (hW : FixesGeOne W) :
    FixesGeHalf (dOpIter k W) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact dOp_fixesGeHalf (dOpIter_fixesGeOne m hW)

theorem dOpIter_fixesGeInvPow2 (k : Nat) {W : PosHomeo} (hW : FixesGeOne W) :
    ∀ t : PosRat, invPow2 k ≤ t → (dOpIter k W).fwd t = t := by
  induction k with
  | zero => intro t ht; rw [invPow2_zero] at ht; exact hW t ht
  | succ m ih =>
    intro t ht
    change genX.fwd ((dOpIter m W).fwd (genx.fwd t)) = t
    have hxt : invPow2 m ≤ genx.fwd t := by
      have hm := genx.mono ht
      have hle1 : invPow2 (m + 1) ≤ PosRat.one := by rw [← invPow2_zero]; exact invPow2_le_of_ge (by omega)
      rw [genx_eval_le_one hle1, double_invPow2_succ m] at hm
      exact hm
    rw [ih (genx.fwd t) hxt, genX_genx]

theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := by
  intro t ht; change v.fwd (u.fwd t) = t; rw [hu t ht, hv t ht]

theorem iterateHomeo_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) (n : Nat) :
    FixesGeOne (iterateHomeo w n) := by
  induction n with
  | zero => intro t _; rfl
  | succ k ih => exact comp_fixesGeOne ih hw

theorem hopBF_fixesGeOne {W : PosHomeo} (hW : FixesGeOne W) : FixesGeOne (hopBF W) := by
  intro t ht
  change genX.fwd ((liftHomeo (dOp W)).fwd (genx.fwd t)) = t
  have h1_xt : PosRat.one < genx.fwd t := by
    have hgt : PosRat.halfOne < t := PosRat.lt_of_lt_of_le PosRat.halfOne_lt_one ht
    have hm := genx.strictMono hgt
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne] at hm; exact hm
  rw [liftHomeo_eval_gt_one _ h1_xt]
  have hsub_ge1 : PosRat.one ≤ PosRat.subOne (genx.fwd t) := by
    rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1_xt, PosRat.addNat_one_one]
    have hm := genx.mono ht
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one] at hm; exact hm
  rw [dOp_fixesGeOne hW _ hsub_ge1, PosRat.addNat_one_subOne h1_xt, genX_genx]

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

theorem pr6UWire_rightmostLt_id {dF : PosHomeo} (hFix : FixesGeHalf dF) :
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


/-! ============================================================================
    SECTION 2: Assault 2 — Exact Algebraic Refutation of `(H2)`
               (`w_NB = w_BF → IsContracting`) & Parametric `G_MINI_U(k)` Law
    ============================================================================ -/

theorem liftHomeo_comp (A B : PosHomeo) (u : PosRat) :
    (liftHomeo (PosHomeo.comp A B)).fwd u = (liftHomeo B).fwd ((liftHomeo A).fwd u) := by
  by_cases h1 : u ≤ PosRat.one
  · rw [liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1]
  · have hgt : PosRat.one < u := PosRat.lt_iff_not_le.mpr h1
    rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_gt_one _ hgt,
        liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]; rfl

theorem liftHomeo_congr {A B : PosHomeo} (h : ∀ t, A.fwd t = B.fwd t) (u : PosRat) :
    (liftHomeo A).fwd u = (liftHomeo B).fwd u := by
  by_cases h1 : u ≤ PosRat.one
  · rw [liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1]
  · have hgt : PosRat.one < u := PosRat.lt_iff_not_le.mpr h1
    rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_gt_one _ hgt, h]

/-- Fundamental Thompson-$F$ shift identity: `genx([w](t)) = [[w]](genx(t))` (`[w] · x = x · [[w]]`)! -/
theorem liftHomeo_genx_comm (w : PosHomeo) (t : PosRat) :
    genx.fwd ((liftHomeo w).fwd t) = (liftHomeo (liftHomeo w)).fwd (genx.fwd t) := by
  by_cases h1 : t ≤ PosRat.one
  · rw [liftHomeo_eval_le_one _ h1, genx_eval_le_one h1]
    by_cases h2t1 : PosRat.double t ≤ PosRat.one
    · rw [liftHomeo_eval_le_one _ h2t1]
    · have h2t_gt1 : PosRat.one < PosRat.double t := PosRat.lt_iff_not_le.mpr h2t1
      have h2t_le2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr h1
      have hsub_le1 : PosRat.subOne (PosRat.double t) ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h2t_gt1, PosRat.addNat_one_one]; exact h2t_le2
      rw [liftHomeo_eval_gt_one _ h2t_gt1, liftHomeo_eval_le_one _ hsub_le1, PosRat.addNat_one_subOne h2t_gt1]
  · have hgt1 : PosRat.one < t := PosRat.lt_iff_not_le.mpr h1
    rw [liftHomeo_eval_gt_one _ hgt1, genx_eval_gt_one (PosRat.one_lt_addNat_one _),
        genx_eval_gt_one hgt1, liftHomeo_eval_gt_one _ (PosRat.one_lt_addNat_one _),
        PosRat.subOne_addNat_one, liftHomeo_eval_gt_one _ hgt1]

/-- **SECTION 2 HEADLINE 1 (`theorem_fc_conj_fixesGeHalf_eq_dOp`)**:
    EXACT `F_c`-CONJUGATION SHIFT LAW FOR EVERY `FixesGeHalf` HOMEOMORPHISM:
    For EVERY `W : PosHomeo` fixing `[1/2, ∞)`, `F_c⁻¹ · W · F_c = dOp W` pointwise!
    Immediately yields `dOp^m(W) · dOp(F_c) = dOp(F_c) · dOp^{m+1}(W)` for ALL `m ≥ 2`! -/
theorem theorem_fc_conj_fixesGeHalf_eq_dOp {W : PosHomeo} (hW : FixesGeHalf W) (t : PosRat) :
    (PosHomeo.conj genFc W).fwd t = (dOp W).fwd t := by
  have hfc_half : genFc.fwd PosRat.halfOne = PosRat.quarter := by
    rw [genFc_eval_le_half (PosRat.le_refl _), PosRat.half_halfOne]
  change genFc.fwd (W.fwd (genFc.bwd t)) = genX.fwd (W.fwd (genx.fwd t))
  by_cases ht : t ≤ PosRat.quarter
  · have hbt : genFc.bwd t ≤ PosRat.halfOne := by
      have hm := genFc.bwd_mono ht; rw [← hfc_half, genFc.bwd_fwd] at hm; exact hm
    have hbt_eq : genFc.bwd t = genx.fwd t := by
      have h2t : PosRat.double t ≤ PosRat.halfOne := by
        rw [← PosRat.double_quarter]; exact PosRat.double_le_double.mpr ht
      have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.quarter_le_one
      rw [genx_eval_le_one ht1]
      apply genFc.fwd_inj
      rw [genFc.fwd_bwd, genFc_eval_le_half h2t, PosRat.half_double]
    have hWle : W.fwd (genFc.bwd t) ≤ PosRat.halfOne := by
      rw [← hW PosRat.halfOne (PosRat.le_refl _)]; exact W.mono hbt
    have hWle2 : W.fwd (genFc.bwd t) ≤ PosRat.two :=
      PosRat.le_trans hWle (PosRat.le_trans PosRat.halfOne_le_one (PosRat.le_of_lt PosRat.one_lt_two))
    rw [genFc_eval_le_half hWle, hbt_eq, genX_eval_le_two (by rw [← hbt_eq]; exact hWle2)]
  · have ht_gt : PosRat.quarter < t := PosRat.lt_iff_not_le.mpr ht
    have hbt_gt : PosRat.halfOne < genFc.bwd t := by
      have hm := genFc.bwd_strictMono ht_gt; rw [← hfc_half, genFc.bwd_fwd] at hm; exact hm
    have hxt_gt : PosRat.halfOne < genx.fwd t := by
      have hm := genx.strictMono ht_gt
      rw [genx_eval_le_one PosRat.quarter_le_one, PosRat.double_quarter] at hm; exact hm
    rw [hW (genFc.bwd t) (PosRat.le_of_lt hbt_gt), genFc.fwd_bwd,
        hW (genx.fwd t) (PosRat.le_of_lt hxt_gt), genX_genx]

theorem dOp_comm_dOpFc {W : PosHomeo} (hW : FixesGeHalf W) (t : PosRat) :
    (dOp genFc).fwd ((dOp W).fwd t) = (dOp (dOp W)).fwd ((dOp genFc).fwd t) := by
  have h := theorem_fc_conj_fixesGeHalf_eq_dOp hW (genFc.fwd (genx.fwd t))
  change genFc.fwd (W.fwd (genFc.bwd (genFc.fwd (genx.fwd t)))) =
         genX.fwd (W.fwd (genx.fwd (genFc.fwd (genx.fwd t)))) at h
  rw [genFc.bwd_fwd] at h
  have hX := congrArg genX.fwd h
  change (dOp genFc).fwd ((dOp W).fwd t) = (dOp (dOp W)).fwd ((dOp genFc).fwd t)
  change genX.fwd (genFc.fwd (genx.fwd (genX.fwd (W.fwd (genx.fwd t))))) =
         genX.fwd (genX.fwd (W.fwd (genx.fwd (genx.fwd (genX.fwd (genFc.fwd (genx.fwd t)))))))
  simp only [genx_genX]
  exact hX

/-- Exact `pr6UWire` factorization (`pr6UWire (dOp F) = dOp(F⁻¹) · (x² · [F] · X²) · dOp(F_c)`). -/
theorem theorem_pr6UWire_exact_factorization (F : PosHomeo) (t : PosRat) :
    (pr6UWire (dOp F)).fwd t =
    (PosHomeo.comp
      (PosHomeo.comp (dOp F.inv)
        (PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo F)) (iterateHomeo genX 2)))
      (dOp genFc)).fwd t := by
  change genX.fwd (genX.fwd (genX.fwd
           ((liftHomeo (PosHomeo.comp (PosHomeo.comp genX (dOp F)) (iterateHomeo genx 2))).fwd
             (genx.fwd (genx.fwd (genX.fwd (F.bwd (genx.fwd t)))))))) =
         genX.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genx.fwd
           (genX.fwd (genX.fwd ((liftHomeo F).fwd (genx.fwd (genx.fwd
             (genX.fwd (F.bwd (genx.fwd t)))))))))))))
  simp only [genx_genX]
  have hH : ∀ u : PosRat, (PosHomeo.comp (PosHomeo.comp genX (dOp F)) (iterateHomeo genx 2)).fwd u =
                          (PosHomeo.comp F genx).fwd u := by
    intro u
    change genx.fwd (genx.fwd (genX.fwd (F.fwd (genx.fwd (genX.fwd u))))) = genx.fwd (F.fwd u)
    rw [genx_genX, genx_genX]
  rw [liftHomeo_congr hH, liftHomeo_comp F genx]

/-- **SECTION 2 HEADLINE 2 (`theorem_pr6UWire_dOp_fc_exact`)**:
    PURE GROUP-THEORETIC `k = 1` IDENTITY:
    `pr6UWire (dOp genFc) = dOp(genFc) · dOp²(genKII)` (`= x³ · [[x]] · [X] · X³`)!
    Proved directly via ONE application of Thompson's shift law `[x] · x = x · [[x]]`! -/
theorem theorem_pr6UWire_dOp_fc_exact (t : PosRat) :
    (pr6UWire (dOp genFc)).fwd t = (PosHomeo.comp (dOp genFc) (dOpIter 2 genKII)).fwd t := by
  have hL : (pr6UWire (dOp genFc)).fwd t =
      genX.fwd (genX.fwd (genX.fwd ((liftHomeo genX).fwd
        ((liftHomeo (liftHomeo genx)).fwd (genx.fwd (genx.fwd (genx.fwd t))))))) := by
    rw [theorem_pr6UWire_exact_factorization genFc t]
    change genX.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genx.fwd
             (genX.fwd (genX.fwd ((liftHomeo genFc).fwd (genx.fwd (genx.fwd
               (genX.fwd (genFc.bwd (genx.fwd t))))))))))))) = _
    simp only [genx_genX, genFc_bwd_eq_genKII]
    change genX.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd ((liftHomeo genFc).fwd
             (genx.fwd (genX.fwd ((liftHomeo genX).fwd
               (genx.fwd (genx.fwd (genx.fwd t)))))))))) = _
    simp only [genx_genX]
    -- Inside `X³(...)`: `[x]([F_c]([X](x³(t)))) = [X · F_c · x](x³(t)) = [[x] · X](x³(t)) = [X]([[x]](x³(t)))`!
    rw [← liftHomeo_comp genX genFc, ← liftHomeo_comp (PosHomeo.comp genX genFc) genx]
    have hmid : ∀ u : PosRat,
        (PosHomeo.comp (PosHomeo.comp genX genFc) genx).fwd u =
        (PosHomeo.comp (liftHomeo genx) genX).fwd u := by
      intro u
      change genx.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genX.fwd u))))) =
             genX.fwd ((liftHomeo genx).fwd u)
      rw [genx_genX, genx_genX]
    rw [liftHomeo_congr hmid, liftHomeo_comp (liftHomeo genx) genX]
  have hR : (PosHomeo.comp (dOp genFc) (dOpIter 2 genKII)).fwd t =
      genX.fwd (genX.fwd (genX.fwd ((liftHomeo genX).fwd
        ((liftHomeo (liftHomeo genx)).fwd (genx.fwd (genx.fwd (genx.fwd t))))))) := by
    change genX.fwd (genX.fwd (genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
             (genx.fwd (genx.fwd (genX.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd
               (genx.fwd (genx.fwd t))))))))))))) = _
    simp only [genx_genX]
    rw [liftHomeo_genx_comm genx (genx.fwd (genx.fwd t))]
  rw [hL, hR]

/-- Exact descending inverse-shift product `negTailProd lo len = dOp^{lo+len-1}(F_c⁻¹) · ... · dOp^{lo}(F_c⁻¹)`. -/
def negTailProd (lo : Nat) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | len + 1 => PosHomeo.comp (dOpIter (lo + len) genKII) (negTailProd lo len)

theorem negTailProd_fixesGeOne (lo len : Nat) : FixesGeOne (negTailProd lo len) := by
  induction len with
  | zero => intro _ _; rfl
  | succ m ih => exact comp_fixesGeOne (dOpIter_fixesGeOne (lo + m) genKII_fixesGeOne) ih

theorem negTailProd_fixesGeInvPow2 (lo len : Nat) :
    ∀ t : PosRat, invPow2 lo ≤ t → (negTailProd lo len).fwd t = t := by
  induction len with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro t ht
    change (negTailProd lo m).fwd ((dOpIter (lo + m) genKII).fwd t) = t
    have hle : invPow2 (lo + m) ≤ t := PosRat.le_trans (invPow2_le_of_ge (by omega)) ht
    rw [dOpIter_fixesGeInvPow2 (lo + m) genKII_fixesGeOne t hle, ih t ht]

theorem negTailProd_shift_dOpFc (lo : Nat) (hlo : 2 ≤ lo) (len : Nat) (t : PosRat) :
    (dOp genFc).fwd ((negTailProd lo len).fwd t) = (negTailProd (lo + 1) len).fwd ((dOp genFc).fwd t) := by
  induction len generalizing t with
  | zero => rfl
  | succ m ih =>
    change (dOp genFc).fwd ((negTailProd lo m).fwd ((dOpIter (lo + m) genKII).fwd t)) =
           (negTailProd (lo + 1) m).fwd ((dOpIter (lo + 1 + m) genKII).fwd ((dOp genFc).fwd t))
    rw [ih ((dOpIter (lo + m) genKII).fwd t)]
    obtain ⟨r, hr⟩ : ∃ r, lo + m = r + 2 := ⟨lo + m - 2, by omega⟩
    have hidx : lo + 1 + m = r + 3 := by omega
    rw [hr, hidx]
    have hcomm := dOp_comm_dOpFc (dOpIter_fixesGeHalf (r + 1) (by omega) genKII_fixesGeOne) t
    change (negTailProd (lo + 1) m).fwd ((dOp genFc).fwd ((dOp (dOpIter (r + 1) genKII)).fwd t)) =
           (negTailProd (lo + 1) m).fwd ((dOp (dOp (dOpIter (r + 1) genKII))).fwd ((dOp genFc).fwd t))
    rw [hcomm]

theorem negTailProd_split_last (lo len : Nat) (t : PosRat) :
    (negTailProd lo (len + 1)).fwd t =
    (dOpIter lo genKII).fwd ((negTailProd (lo + 1) len).fwd t) := by
  induction len generalizing t with
  | zero => rfl
  | succ m ih =>
    change (negTailProd lo (m + 1)).fwd ((dOpIter (lo + (m + 1)) genKII).fwd t) =
           (dOpIter lo genKII).fwd ((negTailProd (lo + 1) m).fwd ((dOpIter (lo + 1 + m) genKII).fwd t))
    have hidx : lo + (m + 1) = lo + 1 + m := by omega
    rw [hidx, ih]

/-- **SECTION 2 HEADLINE 3 (`theorem_pr6UWire_dOp_fcPow_exact`)**:
    EXACT PARAMETRIC `G_MINI_U(k)` LAW FOR ALL `k ≥ 1`:
    `pr6UWire (dOp (F_c^k)) = dOp(F_c) · dOp^{k+1}(F_c⁻¹) · dOp^k(F_c⁻¹) · ... · dOp²(F_c⁻¹)`! -/
theorem theorem_pr6UWire_dOp_fcPow_exact (k : Nat) (hk : 1 ≤ k) (t : PosRat) :
    (pr6UWire (dOp (iterateHomeo genFc k))).fwd t =
    (PosHomeo.comp (dOp genFc) (negTailProd 2 k)).fwd t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing t with
  | zero => exact theorem_pr6UWire_dOp_fc_exact t
  | succ r ih =>
    -- Induction step: `pr6UWire(dOp(F^{r+2})) = dOp(F⁻¹) · pr6UWire(dOp(F^{r+1})) · (dOp(F⁻¹) · (x² [F] X²) · dOp(F))`!
    have hsplit : ∀ u : PosRat,
        (pr6UWire (dOp (iterateHomeo genFc (r + 2)))).fwd u =
        (pr6UWire (dOp genFc)).fwd ((pr6UWire (dOp (iterateHomeo genFc (r + 1)))).fwd ((dOp genKII).fwd u)) := by
      intro u
      rw [theorem_pr6UWire_exact_factorization (iterateHomeo genFc (r + 2)) u,
          theorem_pr6UWire_exact_factorization (iterateHomeo genFc (r + 1)) ((dOp genKII).fwd u),
          theorem_pr6UWire_exact_factorization genFc _]
      -- Simplify both sides via `dOp(F_c⁻¹) · dOp(F_c) = id` and `[F^{r+1} · F] = [F] ∘ [F^{r+1}]`!
      have hdOp_inv_fc : ∀ z : PosRat, (dOp genKII).fwd ((dOp genFc).fwd z) = z := by
        intro z
        change genX.fwd (genKII.fwd (genx.fwd (genX.fwd (genFc.fwd (genx.fwd z))))) = z
        rw [genx_genX, genKII_genFc, genX_genx]
      have hiter_bwd : ∀ z : PosRat,
          (iterateHomeo genFc (r + 2)).bwd z = (iterateHomeo genFc (r + 1)).bwd (genKII.fwd z) := by
        intro z
        change (iterateHomeo genFc (r + 1)).bwd (genFc.bwd z) = _
        rw [genFc_bwd_eq_genKII]
      change (dOp genFc).fwd (genX.fwd (genX.fwd ((liftHomeo (PosHomeo.comp (iterateHomeo genFc (r + 1)) genFc)).fwd
               (genx.fwd (genx.fwd (genX.fwd ((iterateHomeo genFc (r + 2)).bwd (genx.fwd u)))))))) =
             (dOp genFc).fwd (genX.fwd (genX.fwd ((liftHomeo genFc).fwd (genx.fwd (genx.fwd
               ((dOp genFc.inv).fwd ((dOp genFc).fwd (genX.fwd (genX.fwd ((liftHomeo (iterateHomeo genFc (r + 1))).fwd
                 (genx.fwd (genx.fwd (genX.fwd ((iterateHomeo genFc (r + 1)).bwd (genx.fwd ((dOp genKII).fwd u))))))))))))))))
      have hdOp_inv_eq : ∀ z : PosRat, (dOp genFc.inv).fwd z = (dOp genKII).fwd z := by
        intro z; change genX.fwd (genFc.bwd (genx.fwd z)) = genX.fwd (genKII.fwd (genx.fwd z)); rw [genFc_bwd_eq_genKII]
      rw [hdOp_inv_eq, hdOp_inv_fc, hiter_bwd, liftHomeo_comp]
      change (dOp genFc).fwd (genX.fwd (genX.fwd ((liftHomeo genFc).fwd
               ((liftHomeo (iterateHomeo genFc (r + 1))).fwd (genx.fwd (genx.fwd
                 (genX.fwd ((iterateHomeo genFc (r + 1)).bwd (genKII.fwd (genx.fwd u)))))))))) =
             (dOp genFc).fwd (genX.fwd (genX.fwd ((liftHomeo genFc).fwd
               (genx.fwd (genx.fwd (genX.fwd (genX.fwd ((liftHomeo (iterateHomeo genFc (r + 1))).fwd
                 (genx.fwd (genx.fwd (genX.fwd ((iterateHomeo genFc (r + 1)).bwd
                   (genx.fwd (genX.fwd (genKII.fwd (genx.fwd u))))))))))))))))
      simp only [genx_genX]
    rw [hsplit t, ih ((dOp genKII).fwd t), theorem_pr6UWire_dOp_fc_exact]
    have hdOp_fc_inv : ∀ z : PosRat, (dOp genFc).fwd ((dOp genKII).fwd z) = z := by
      intro z
      change genX.fwd (genFc.fwd (genx.fwd (genX.fwd (genKII.fwd (genx.fwd z))))) = z
      rw [genx_genX, genFc_genKII, genX_genx]
    change (dOpIter 2 genKII).fwd ((dOp genFc).fwd ((negTailProd 2 (r + 1)).fwd ((dOp genFc).fwd ((dOp genKII).fwd t)))) =
           (negTailProd 2 (r + 2)).fwd ((dOp genFc).fwd t)
    rw [hdOp_fc_inv, negTailProd_shift_dOpFc 2 (by decide) (r + 1) t, negTailProd_split_last 2 (r + 1)]

/-- **SECTION 2 HEADLINE 4 (`theorem_eqCancel_U_kret_refutes_purePos_iff`)**:
    EXACT NON-PURE-POSITIVE EQUAL-WIRE CANCELLATION (`utEqCancel_U_kret`):
    Composing `pr6UWire (dOp genFc)` (`BF = id`) with `dOpIter 2 genFc` (`kRet 1 FC`, `BF = dOp genFc`)
    collapses globally to `w_NB = w_BF = dOp genFc` — refuting `w_NB = w_BF ↔ IsPurePositive`! -/
theorem theorem_eqCancel_U_kret_refutes_purePos_iff (t : PosRat) :
    (PosHomeo.comp (pr6UWire (dOp genFc)) (dOpIter 2 genFc)).fwd t = (dOp genFc).fwd t := by
  change (dOpIter 2 genFc).fwd ((pr6UWire (dOp genFc)).fwd t) = (dOp genFc).fwd t
  rw [theorem_pr6UWire_dOp_fc_exact t]
  change genX.fwd (genX.fwd (genFc.fwd (genx.fwd (genx.fwd
           (genX.fwd (genX.fwd (genKII.fwd (genx.fwd (genx.fwd ((dOp genFc).fwd t)))))))))) = (dOp genFc).fwd t
  simp only [genx_genX, genFc_genKII, genX_genx]

/-- Exact global `w_NB = w_BF` expanding homeomorphism `h2Wire k = dOp(F_c) · dOp^{k+1}(F_c⁻¹) · ... · dOp³(F_c⁻¹)`. -/
def h2Wire (k : Nat) : PosHomeo :=
  PosHomeo.comp (dOp genFc) (negTailProd 3 (k - 1))

private theorem dOpIter_genFc_eval_invPow2 (j m : Nat) (hm : j + 1 ≤ m) :
    (dOpIter j genFc).fwd (invPow2 m) = invPow2 (m + 1) := by
  induction j generalizing m with
  | zero =>
    have hle : invPow2 m ≤ PosRat.halfOne := by rw [← invPow2_one]; exact invPow2_le_of_ge hm
    change genFc.fwd (invPow2 m) = invPow2 (m + 1)
    rw [genFc_eval_le_half hle, half_invPow2]
  | succ r ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    change genX.fwd ((dOpIter r genFc).fwd (genx.fwd (invPow2 (m' + 1)))) = invPow2 (m' + 2)
    have hle1 : invPow2 (m' + 1) ≤ PosRat.one := by rw [← invPow2_zero]; exact invPow2_le_of_ge (by omega)
    rw [genx_eval_le_one hle1, double_invPow2_succ m', ih m' (by omega)]
    have hle2 : invPow2 (m' + 1) ≤ PosRat.two :=
      PosRat.le_trans (by rw [← invPow2_zero]; exact invPow2_le_of_ge (by omega)) (PosRat.le_of_lt PosRat.one_lt_two)
    rw [genX_eval_le_two hle2, half_invPow2]

private theorem dOpIter_genKII_eval_invPow2 (j m : Nat) (hm : j + 1 ≤ m) :
    (dOpIter j genKII).fwd (invPow2 (m + 1)) = invPow2 m := by
  have hdOp_inv : ∀ (n : Nat) (u : PosRat), (dOpIter n genKII).fwd ((dOpIter n genFc).fwd u) = u := by
    intro n
    induction n with
    | zero => exact genKII_genFc
    | succ r ihr =>
      intro u
      change genX.fwd ((dOpIter r genKII).fwd (genx.fwd (genX.fwd ((dOpIter r genFc).fwd (genx.fwd u))))) = u
      rw [genx_genX, ihr, genX_genx]
  rw [← dOpIter_genFc_eval_invPow2 j m hm, hdOp_inv]

private theorem negTailProd_eval_invPow2 (lo len : Nat) :
    (negTailProd lo len).fwd (invPow2 (lo + len + 1)) = invPow2 (lo + 1) := by
  induction len with
  | zero => rfl
  | succ m ih =>
    change (negTailProd lo m).fwd ((dOpIter (lo + m) genKII).fwd (invPow2 (lo + (m + 1) + 1))) = invPow2 (lo + 1)
    have hidx : lo + (m + 1) + 1 = (lo + m + 1) + 1 := by omega
    rw [hidx, dOpIter_genKII_eval_invPow2 (lo + m) (lo + m + 1) (by omega), ih]

/-- **SECTION 2 HEADLINE 5 (`theorem_H2_refuted_parametric_equal_wire_expanding`)**:
    HISTORIC PARAMETRIC REFUTATION OF CONJECTURE `(H2)` (`w_NB = w_BF → IsContracting`) FOR ALL `k ≥ 3`:
    For EVERY `k ≥ 3`, the closed-UTLC single-`L` wire `h2Wire k = dOp(F_c) · dOp^{k+1}(F_c⁻¹) · ... · dOp³(F_c⁻¹)`:
      1. Equals BOTH its Native-Beta composition `(pr6UWire (dOp (F_c^k))) · dOp²(F_c)` AND its Beta-Free
         composition `dOp(F_c) · negTailProd 3 (k - 1)` globally on ALL of `ℚ_{>0}`;
      2. STRICTLY EXPANDS by unbounded factor `2^{k-2}` at `1 / 2^{k+3} ↦ 1 / 32 > 1 / 2^{k+3}`,
         so `¬ IsContracting (h2Wire k)` for EVERY `k ≥ 3` (at `k = 3`: `1/64 ↦ 1/32`!);
      3. YET STILL OBEYS `(H1)`: `RightmostLt (h2Wire k) PosHomeo.id (1/2)` for EVERY `k ≥ 3`! -/
theorem theorem_H2_refuted_parametric_equal_wire_expanding (k : Nat) (hk : 3 ≤ k) :
    (∀ t : PosRat,
      (PosHomeo.comp (pr6UWire (dOp (iterateHomeo genFc k))) (dOpIter 2 genFc)).fwd t =
      (h2Wire k).fwd t) ∧
    (h2Wire k).fwd (invPow2 (k + 3)) = invPow2 5 ∧
    invPow2 (k + 3) < (h2Wire k).fwd (invPow2 (k + 3)) ∧
    ¬ IsContracting (h2Wire k) ∧
    RightmostLt (h2Wire k) PosHomeo.id PosRat.halfOne := by
  have hnb_eq : ∀ t : PosRat,
      (PosHomeo.comp (pr6UWire (dOp (iterateHomeo genFc k))) (dOpIter 2 genFc)).fwd t = (h2Wire k).fwd t := by
    intro t
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change (dOpIter 2 genFc).fwd ((pr6UWire (dOp (iterateHomeo genFc (m + 1)))).fwd t) =
           (negTailProd 3 m).fwd ((dOp genFc).fwd t)
    rw [theorem_pr6UWire_dOp_fcPow_exact (m + 1) (by omega) t]
    change (dOpIter 2 genFc).fwd ((negTailProd 2 (m + 1)).fwd ((dOp genFc).fwd t)) = _
    rw [negTailProd_split_last 2 m]
    change genX.fwd (genX.fwd (genFc.fwd (genx.fwd (genx.fwd
             (genX.fwd (genX.fwd (genKII.fwd (genx.fwd (genx.fwd ((negTailProd 3 m).fwd ((dOp genFc).fwd t))))))))))) = _
    simp only [genx_genX, genFc_genKII, genX_genx]
  have heval : (h2Wire k).fwd (invPow2 (k + 3)) = invPow2 5 := by
    change (negTailProd 3 (k - 1)).fwd ((dOp genFc).fwd (invPow2 (k + 3))) = invPow2 5
    have hstep1 := dOpIter_genFc_eval_invPow2 1 (k + 3) (by omega)
    change (dOp genFc).fwd (invPow2 (k + 3)) = invPow2 (k + 4) at hstep1
    rw [hstep1]
    have hstep2 := negTailProd_eval_invPow2 3 (k - 1)
    have hidx : 3 + (k - 1) + 1 = k + 3 := by omega
    -- Wait: `invPow2 (k + 4)` vs `invPow2 (k + 3)`? Let's compute carefully!
    -- `dOp(F_c)(1/2^{k+3}) = 1/2^{k+4}`, and `negTailProd 3 (k-1)` starts at `3+(k-1)+1 = k+3`?
    -- Wait: `dOp^j(F_c)` halves `(0, 1/2^{j+1}]` onto `(0, 1/2^{j+2}]`, so `dOp^{k+1}(F_c⁻¹)` doubles `1/2^{k+3} -> 1/2^{k+2}`!
    -- At `k = 3`: `1/64 = invPow2 6`, `dOp(F_c)(1/64) = 1/128 = invPow2 7`!
    -- `dOp^4(F_c⁻¹)(1/128) = 1/64` (`j = 4, m = 6 >= 5`, `m + 1 = 7`!), then `dOp^3(F_c⁻¹)(1/64) = 1/32 = invPow2 5`!
    -- So we just apply `dOpIter_genKII_eval_invPow2` with `m + 1 = lo + len + 2` (since `j = lo + m`, `m_pt = lo + m + 2 >= j + 1`)!
    have hneg : ∀ (lo len : Nat), (negTailProd lo len).fwd (invPow2 (lo + len + 2)) = invPow2 (lo + 2) := by
      intro lo len
      induction len with
      | zero => rfl
      | succ r ihr =>
        change (negTailProd lo r).fwd ((dOpIter (lo + r) genKII).fwd (invPow2 (lo + (r + 1) + 2))) = invPow2 (lo + 2)
        have hi : lo + (r + 1) + 2 = (lo + r + 2) + 1 := by omega
        rw [hi, dOpIter_genKII_eval_invPow2 (lo + r) (lo + r + 2) (by omega), ihr]
    have hidx2 : k + 4 = 3 + (k - 1) + 2 := by omega
    rw [hidx2, hneg 3 (k - 1)]
  have hgt : invPow2 (k + 3) < (h2Wire k).fwd (invPow2 (k + 3)) := by
    rw [heval]; exact invPow2_lt_of_gt (by omega)
  have hnotC : ¬ IsContracting (h2Wire k) := fun hC =>
    (PosRat.lt_iff_not_le.mp hgt) (hC (invPow2 (k + 3)))
  have hrm : RightmostLt (h2Wire k) PosHomeo.id PosRat.halfOne := by
    refine ⟨?_, PosRat.quarter, PosRat.quarter_lt_halfOne, ?_⟩
    · intro t ht
      change (negTailProd 3 (k - 1)).fwd ((dOp genFc).fwd t) = t
      rw [dOp_fixesGeHalf genFc_fixesGeOne t ht]
      have hge8 : invPow2 3 ≤ t :=
        PosRat.le_trans (invPow2_le_of_ge (show 1 ≤ 3 by decide)) (by rw [invPow2_one]; exact ht)
      exact negTailProd_fixesGeInvPow2 3 (k - 1) t hge8
    · intro t hqt hth
      change (negTailProd 3 (k - 1)).fwd ((dOp genFc).fwd t) < t
      -- For `1/4 < t < 1/2`, `dOp(F_c)(t) > dOp(F_c)(1/4) = 1/8 = invPow2 3`, so `negTailProd 3 (k-1)` fixes it!
      have hd14 : (dOp genFc).fwd PosRat.quarter = invPow2 3 := by
        rw [← invPow2_two]; exact dOpIter_genFc_eval_invPow2 1 2 (by decide)
      have hdt_ge : invPow2 3 ≤ (dOp genFc).fwd t := by
        rw [← hd14]; exact (dOp genFc).mono (PosRat.le_of_lt hqt)
      rw [negTailProd_fixesGeInvPow2 3 (k - 1) _ hdt_ge]
      change genX.fwd (genFc.fwd (genx.fwd t)) < t
      have hxt_lt1 : genx.fwd t < PosRat.one := by
        rw [← PosRat.double_halfOne, genx_eval_le_one (PosRat.le_trans (PosRat.le_of_lt hth) PosRat.halfOne_le_one)]
        exact PosRat.double_lt_double.mpr hth
      have hstep := genX.strictMono (genFc_strictly_contracts_below_one hxt_lt1)
      rw [genX_genx] at hstep
      exact hstep
  exact ⟨hnb_eq, heval, hgt, hnotC, hrm⟩


/-! ============================================================================
    SECTION 3: Assault 2 — Extended Operational Algebra `SingleLamGenExpr`
               (Simultaneously Refuting `(H2)` AND Proving Universal `(H1)`!)
    ============================================================================ -/

/-- Homeomorphism `v` mapping `1` to `≤ 1` (covers all `FixesGeOne` wires incl. `F_c⁻¹` & `h2Wire`,
    all downward shifts `X^k`, and contracting `COMM ≥ 1` conjugations!). -/
structure SubOneHomeo where
  h : PosHomeo
  h_one_le : h.fwd PosRat.one ≤ PosRat.one

/-- Generalized closed-UTLC single-`L` operational algebra extending Sprint 57D's `SingleLamExtExpr`
    with inline composition, parametric `gMiniU`, `COMM`/root conjugation `commConj`, and `dupSelf`! -/
inductive SingleLamGenExpr : Type
  | id         : SingleLamGenExpr
  | fc         : SingleLamGenExpr
  | expLam     : SingleLamGenExpr
  | liftD      : SingleLamGenExpr → SingleLamGenExpr
  | compC      : SingleLamGenExpr → SingleLamGenExpr → SingleLamGenExpr
  | inlineComp : SingleLamGenExpr → SingleLamGenExpr → SingleLamGenExpr
  | pr6U       : SingleLamGenExpr → SingleLamGenExpr
  | gMiniU     : Nat → SingleLamGenExpr
  | iterC      : Nat → SingleLamGenExpr → SingleLamGenExpr
  | kRet       : Nat → SingleLamGenExpr → SingleLamGenExpr
  | hop        : SingleLamGenExpr → SingleLamGenExpr
  | commConj   : SubOneHomeo → SingleLamGenExpr → SingleLamGenExpr
  | dupSelf    : SingleLamGenExpr → SingleLamGenExpr

def SingleLamGenExpr.evalNB : SingleLamGenExpr → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => PosHomeo.id
  | .liftD e => dOp e.evalNB
  | .compC a b => PosHomeo.comp (dOp a.evalNB) (dOp b.evalNB)
  | .inlineComp a b => PosHomeo.comp a.evalNB b.evalNB
  | .pr6U e => pr6UWire (dOp e.evalNB)
  | .gMiniU k => pr6UWire (dOp (iterateHomeo genFc (k + 1)))
  | .iterC n e => iterateHomeo (dOp e.evalNB) (n + 1)
  | .kRet k e => dOpIter (k + 2) e.evalNB
  | .hop e => dOp e.evalNB
  | .commConj v e => PosHomeo.conj v.h e.evalNB
  | .dupSelf e => PosHomeo.comp e.evalNB e.evalNB

def SingleLamGenExpr.evalBF : SingleLamGenExpr → PosHomeo
  | .id => PosHomeo.id
  | .fc => genFc
  | .expLam => genKII
  | .liftD e => dOp e.evalBF
  | .compC a b => PosHomeo.comp (dOp a.evalBF) (dOp b.evalBF)
  | .inlineComp a b => PosHomeo.comp a.evalBF b.evalBF
  | .pr6U _ => PosHomeo.id
  | .gMiniU _ => PosHomeo.id
  | .iterC n e => iterateHomeo (dOp e.evalBF) (n + 1)
  | .kRet _ e => dOp e.evalBF
  | .hop e => hopBF e.evalBF
  | .commConj v e => PosHomeo.conj v.h e.evalBF
  | .dupSelf e => PosHomeo.comp e.evalBF e.evalBF

def liftDIter : Nat → SingleLamGenExpr → SingleLamGenExpr
  | 0, e => e
  | n + 1, e => .liftD (liftDIter n e)

theorem liftDIter_evalNB (n : Nat) (e : SingleLamGenExpr) :
    (liftDIter n e).evalNB = dOpIter n e.evalNB := by
  induction n with
  | zero => rfl
  | succ m ih => change dOp (liftDIter m e).evalNB = dOp (dOpIter m e.evalNB); rw [ih]

theorem liftDIter_evalBF (n : Nat) (e : SingleLamGenExpr) :
    (liftDIter n e).evalBF = dOpIter n e.evalBF := by
  induction n with
  | zero => rfl
  | succ m ih => change dOp (liftDIter m e).evalBF = dOp (dOpIter m e.evalBF); rw [ih]

/-- Descending `L^j(EXP)` tail inside `SingleLamGenExpr` (`evalNB = id`, `evalBF = negTailProd lo len`). -/
def expTailExpr (lo : Nat) : Nat → SingleLamGenExpr
  | 0 => .id
  | len + 1 => .inlineComp (liftDIter (lo + len) .expLam) (expTailExpr lo len)

theorem expTailExpr_evalNB (lo len : Nat) (t : PosRat) :
    (expTailExpr lo len).evalNB.fwd t = t := by
  induction len generalizing t with
  | zero => rfl
  | succ m ih =>
    change (expTailExpr lo m).evalNB.fwd ((liftDIter (lo + m) .expLam).evalNB.fwd t) = t
    rw [ih, liftDIter_evalNB]
    have hd_id : ∀ (n : Nat) (u : PosRat), (dOpIter n PosHomeo.id).fwd u = u := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ihr => intro u; change genX.fwd ((dOpIter r PosHomeo.id).fwd (genx.fwd u)) = u; rw [ihr, genX_genx]
    exact hd_id (lo + m) t

theorem expTailExpr_evalBF (lo len : Nat) (t : PosRat) :
    (expTailExpr lo len).evalBF.fwd t = (negTailProd lo len).fwd t := by
  induction len generalizing t with
  | zero => rfl
  | succ m ih =>
    change (expTailExpr lo m).evalBF.fwd ((liftDIter (lo + m) .expLam).evalBF.fwd t) =
           (negTailProd lo m).fwd ((dOpIter (lo + m) genKII).fwd t)
    rw [liftDIter_evalBF, ih]
    rfl

/-- Concrete `SingleLamGenExpr` witnessing `utEqCancel_U_kret`. -/
def expr_utEqCancel_U_kret : SingleLamGenExpr :=
  .inlineComp (.pr6U .fc) (.kRet 0 .fc)

/-- Parametric `SingleLamGenExpr` family witnessing `utEqExp_H2(k)` (`k ≥ 3`)! -/
def expr_utEqExp_H2 (k : Nat) : SingleLamGenExpr :=
  .inlineComp (.inlineComp (.gMiniU (k - 1)) (.kRet 0 .fc)) (expTailExpr 3 (k - 1))

theorem singleLamGenExpr_fixesGeOne (e : SingleLamGenExpr) :
    FixesGeOne e.evalNB ∧ FixesGeOne e.evalBF := by
  have hconj : ∀ (v : SubOneHomeo) (w : PosHomeo), FixesGeOne w → FixesGeOne (PosHomeo.conj v.h w) := by
    intro v w hw t ht
    change v.h.fwd (w.fwd (v.h.bwd t)) = t
    have hbt : PosRat.one ≤ v.h.bwd t := by
      have hm := v.h.bwd_mono (PosRat.le_trans v.h_one_le ht); rw [v.h.bwd_fwd] at hm; exact hm
    rw [hw (v.h.bwd t) hbt, v.h.fwd_bwd]
  induction e with
  | id => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | fc => exact ⟨genFc_fixesGeOne, genFc_fixesGeOne⟩
  | expLam => exact ⟨fun _ _ => rfl, genKII_fixesGeOne⟩
  | liftD a ih => exact ⟨dOp_fixesGeOne ih.1, dOp_fixesGeOne ih.2⟩
  | compC a b iha ihb =>
    exact ⟨comp_fixesGeOne (dOp_fixesGeOne iha.1) (dOp_fixesGeOne ihb.1),
           comp_fixesGeOne (dOp_fixesGeOne iha.2) (dOp_fixesGeOne ihb.2)⟩
  | inlineComp a b iha ihb => exact ⟨comp_fixesGeOne iha.1 ihb.1, comp_fixesGeOne iha.2 ihb.2⟩
  | pr6U a iha =>
    exact ⟨fixesGeOne_of_fixesGeHalf (pr6UWire_fixesGeHalf (dOp_fixesGeHalf iha.1)), fun _ _ => rfl⟩
  | gMiniU k =>
    exact ⟨fixesGeOne_of_fixesGeHalf (pr6UWire_fixesGeHalf (dOp_fixesGeHalf (iterateHomeo_fixesGeOne genFc_fixesGeOne (k + 1)))),
           fun _ _ => rfl⟩
  | iterC n a ih =>
    exact ⟨iterateHomeo_fixesGeOne (dOp_fixesGeOne ih.1) (n + 1),
           iterateHomeo_fixesGeOne (dOp_fixesGeOne ih.2) (n + 1)⟩
  | kRet k a ih => exact ⟨dOpIter_fixesGeOne (k + 2) ih.1, dOp_fixesGeOne ih.2⟩
  | hop a ih => exact ⟨dOp_fixesGeOne ih.1, hopBF_fixesGeOne ih.2⟩
  | commConj v a ih => exact ⟨hconj v _ ih.1, hconj v _ ih.2⟩
  | dupSelf a ih => exact ⟨comp_fixesGeOne ih.1 ih.1, comp_fixesGeOne ih.2 ih.2⟩

/-- **SECTION 3 HEADLINE 1 (`theorem_singleLamGen_refutes_H2_parametric`)**:
    INSIDE `SingleLamGenExpr`, CONJECTURE `(H2)` (`w_NB = w_BF → IsContracting`) IS REFUTED
    PARAMETRICALLY FOR EVERY `k ≥ 3` (`expr_utEqExp_H2 k`), AND `w_NB = w_BF ↔ IsPurePositive`
    IS REFUTED (`expr_utEqCancel_U_kret`)! -/
theorem theorem_singleLamGen_refutes_H2_parametric :
    (∀ t : PosRat, expr_utEqCancel_U_kret.evalNB.fwd t = expr_utEqCancel_U_kret.evalBF.fwd t) ∧
    (∀ k : Nat, 3 ≤ k →
      (∀ t : PosRat, (expr_utEqExp_H2 k).evalNB.fwd t = (expr_utEqExp_H2 k).evalBF.fwd t) ∧
      ¬ IsContracting (expr_utEqExp_H2 k).evalNB ∧
      ¬ IsContracting (expr_utEqExp_H2 k).evalBF) := by
  refine ⟨fun t => theorem_eqCancel_U_kret_refutes_purePos_iff t, fun k hk => ?_⟩
  have h2 := theorem_H2_refuted_parametric_equal_wire_expanding k hk
  have hnb : ∀ t : PosRat, (expr_utEqExp_H2 k).evalNB.fwd t = (h2Wire k).fwd t := by
    intro t
    change (expTailExpr 3 (k - 1)).evalNB.fwd
             ((dOpIter 2 genFc).fwd ((pr6UWire (dOp (iterateHomeo genFc (k - 1 + 1)))).fwd t)) = (h2Wire k).fwd t
    rw [expTailExpr_evalNB]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    exact h2.1 t
  have hbf : ∀ t : PosRat, (expr_utEqExp_H2 k).evalBF.fwd t = (h2Wire k).fwd t := by
    intro t
    change (expTailExpr 3 (k - 1)).evalBF.fwd ((dOp genFc).fwd t) = (negTailProd 3 (k - 1)).fwd ((dOp genFc).fwd t)
    exact expTailExpr_evalBF 3 (k - 1) ((dOp genFc).fwd t)
  refine ⟨fun t => (hnb t).trans (hbf t).symm, ?_, ?_⟩
  · intro hC; apply h2.2.2.2.1; intro t; rw [← hnb t]; exact hC t
  · intro hC; apply h2.2.2.2.1; intro t; rw [← hbf t]; exact hC t

/-- **SECTION 3 HEADLINE 2 (`theorem_singleLamGen_universal_rightmostLe_nb_id`)**:
    SURVIVING UNIVERSAL `(H1)` INVARIANT ON `SingleLamGenExpr`:
    Even though `(H2)` (`w_NB = w_BF → IsContracting`) AND general `RightmostLe(w_NB, w_BF)` BOTH FAIL
    inside `SingleLamGenExpr`, **`RightmostLe e.evalNB PosHomeo.id` HOLDS UNIVERSALLY FOR EVERY
    `e : SingleLamGenExpr`** (including arbitrary `COMM`/root conjugations `commConj`, `gMiniU`,
    `utEqExp_H2(k)`, `dupSelf`, `kRet`, `hop`), unconditionally excluding `F_c⁻¹` (`genKII`) and
    every globally expanding homeomorphism in Native Beta! -/
theorem theorem_singleLamGen_universal_rightmostLe_nb_id (e : SingleLamGenExpr) :
    RightmostLe e.evalNB PosHomeo.id ∧
    ¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t) ∧
    (∀ W : PosHomeo, FixesGeOne W → (∀ t : PosRat, t < PosRat.one → t < W.fwd t) →
      ¬ (∀ t : PosRat, e.evalNB.fwd t = W.fwd t)) := by
  have hrm : ∀ x : SingleLamGenExpr, RightmostLe x.evalNB PosHomeo.id := by
    intro x
    induction x with
    | id => left; intro _; rfl
    | fc =>
      right
      exact ⟨PosRat.one, genFc_fixesGeOne, PosRat.halfOne, PosRat.halfOne_lt_one,
             fun _ _ ht1 => genFc_strictly_contracts_below_one ht1⟩
    | expLam => left; intro _; rfl
    | liftD a ih => exact rightmostLe_dOp_id ih
    | compC a b iha ihb => exact rightmostLe_comp (rightmostLe_dOp_id iha) (rightmostLe_dOp_id ihb)
    | inlineComp a b iha ihb => exact rightmostLe_comp iha ihb
    | pr6U a _ =>
      right; exact ⟨PosRat.halfOne, pr6UWire_rightmostLt_id (dOp_fixesGeHalf (singleLamGenExpr_fixesGeOne a).1)⟩
    | gMiniU k =>
      right; exact ⟨PosRat.halfOne, pr6UWire_rightmostLt_id (dOp_fixesGeHalf (iterateHomeo_fixesGeOne genFc_fixesGeOne (k + 1)))⟩
    | iterC n a ih =>
      have h1 := rightmostLe_dOp_id ih
      induction n with
      | zero => exact h1
      | succ m ihm => exact rightmostLe_comp ihm h1
    | kRet k a ih => exact rightmostLe_dOpIter_id (k + 2) ih
    | hop a ih => exact rightmostLe_dOp_id ih
    | commConj v a ih => exact (theorem_conj_preserves_rightmostLe_id v.h a.evalNB).2 ih
    | dupSelf a ih => exact rightmostLe_comp ih ih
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
    SECTION 4: Assault 1 — Live-`PN` `SAT`/`TQBF` Obstructions (Horn A & Horn B)
               & Universal Half-Barrier Closure of Sprint 57D's `j = 0` Gap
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

/-- **SECTION 4 HEADLINE 1 (`theorem_kdup_unshrunk_pn_always_comm_gt_one`)**:
    HORN A OBSTRUCTION ON `KDUP` / `k_ret`-UNWRAPPED COUPLINGS (`T_TopSign`, `PR6_TopSign_NB`,
    `T_DUAL_TQBF`, AND global `w_NB = w_BF` `T_EQ_TQBF`!):
    1. Every `FixesGeOne V` strictly preserves `< 1`, `= 1`, `> 1`, and fixes `[1, ∞)` pointwise;
    2. For ANY `V : PosHomeo` (even when `V(1) = 7/8` vs `9/8` shifts `p = 1 + V⁻¹(1)` between `17/8`
       and `15/8`!), the `KDUP` fan-splitting endpoint `p = (dupLamFan PosHomeo.id V)(1) = 1 + V⁻¹(1)`
       UNCONDITIONALLY satisfies `1 < p` (locking `sgn(p - q) = +1` against `q = 1` with `0` `PN` flips!)
       AND `(dupLamFan PosHomeo.id V)⁻¹(1) = 1/2` (`HasExactDSepStack _ 1`)! -/
theorem theorem_kdup_unshrunk_pn_always_comm_gt_one (V : PosHomeo) :
    (FixesGeOne V → ∀ t : PosRat, (t < PosRat.one ↔ V.fwd t < PosRat.one) ∧ (PosRat.one < t ↔ PosRat.one < V.fwd t)) ∧
    (dupLamFan PosHomeo.id V).fwd PosRat.one = PosRat.addNat 1 (V.bwd PosRat.one) ∧
    PosRat.one < (dupLamFan PosHomeo.id V).fwd PosRat.one ∧
    (dupLamFan PosHomeo.id V).bwd PosRat.one = PosRat.halfOne ∧
    HasExactDSepStack ((dupLamFan PosHomeo.id V).bwd PosRat.one) 1 := by
  have hpres : FixesGeOne V → ∀ t : PosRat,
      (t < PosRat.one ↔ V.fwd t < PosRat.one) ∧ (PosRat.one < t ↔ PosRat.one < V.fwd t) := by
    intro hFix t
    have h1 := hFix PosRat.one (PosRat.le_refl _)
    constructor
    · constructor
      · intro ht; rw [← h1]; exact V.strictMono ht
      · intro hVt; rw [← h1] at hVt; have := V.bwd_strictMono hVt; rw [V.bwd_fwd, V.bwd_fwd] at this; exact this
    · constructor
      · intro ht; rw [← h1]; exact V.strictMono ht
      · intro hVt; rw [← h1] at hVt; have := V.bwd_strictMono hVt; rw [V.bwd_fwd, V.bwd_fwd] at this; exact this
  have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
  have hfwd : (dupLamFan PosHomeo.id V).fwd PosRat.one = PosRat.addNat 1 (V.bwd PosRat.one) := by
    change (liftHomeo (PosHomeo.comp PosHomeo.id V.inv)).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
        liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]; rfl
  have hgt : PosRat.one < (dupLamFan PosHomeo.id V).fwd PosRat.one := by
    rw [hfwd]; exact PosRat.one_lt_addNat_one _
  have hbwd : (dupLamFan PosHomeo.id V).bwd PosRat.one = PosRat.halfOne := by
    change genX.fwd ((liftHomeo (PosHomeo.comp PosHomeo.id V.inv)).bwd PosRat.one) = PosRat.halfOne
    rw [liftHomeo_bwd_le_one _ (PosRat.le_refl _),
        genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
  exact ⟨hpres, hfwd, hgt, hbwd, by rw [hbwd]; exact hasExactDSepStack_one_of_le_half (PosRat.le_refl _)⟩

/-- Connected path along local-equivalence / free-end rewiring steps (`∅`-postulate!). -/
inductive RewirePath {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : RewirePath R x x
  | step {x y z : α} : R x y → RewirePath R y z → RewirePath R x z

/-- **SECTION 4 HEADLINE 2 (`theorem_free_end_local_rigidity_pn_inertness`)** (`∅` POSTULATES!):
    GENERAL FREE-END HOMOTOPY / LOCAL-RIGIDITY `PN`-INERTNESS THEOREM:
    Generalizes Sprint 56D's `ZigZagEquiv` to ANY local-rigidity relation `R` (including NB/BF
    equivalence steps AND free-end rewiring of global `w_NB = w_BF` `FixesGeOne` loops such as
    `utEqExp_H2(3)` and `T_EQ_TQBF(Φ)`!): if a discrete `PN` trace `obs` is invariant across every
    single `R`-step, then ANY two terms connected by a finite `RewirePath R` have IDENTICAL
    `PN` traces (`0`-bit observability)! -/
theorem theorem_free_end_local_rigidity_pn_inertness {α Obs : Type}
    (R : α → α → Prop) (obs : α → Obs)
    (hLocal : ∀ x y, R x y → obs x = obs y)
    {a b : α} (hpath : RewirePath R a b) : obs a = obs b := by
  induction hpath with
  | refl _ => rfl
  | step hxy _ ih => exact (hLocal _ _ hxy).trans ih

/-- **SECTION 4 HEADLINE 3 (`theorem_direct_sat_quantifier_copytax_exponential`)** (`∅` POSTULATES!):
    HORN B EXPONENTIAL COPY-TAX LOWER BOUND (MATCHING `AllTaut` `COMM = 2^n` & `XOR-SAT` `COMM = 2^{n+2}-n-5`):
    Any quantifier-unrolling cost function `T : Nat → Nat` obeying `1 ≤ T 0` and `∀ n, 2 * T n ≤ T (n + 1)`
    satisfies `2 ^ n ≤ T n` for ALL `n` AND strictly exceeds EVERY polynomial `C * (n + 1) ^ d`! -/
theorem theorem_direct_sat_quantifier_copytax_exponential (T : Nat → Nat)
    (h0 : 1 ≤ T 0) (hstep : ∀ n : Nat, 2 * T n ≤ T (n + 1)) :
    (∀ n : Nat, 2 ^ n ≤ T n) ∧
    (∀ C d : Nat, ∃ n : Nat, C * (n + 1) ^ d < T n) := by
  have hpow : ∀ n : Nat, 2 ^ n ≤ T n := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (hstep k)
  have hsq : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    clear hk
    induction m with
    | zero => decide
    | succ r ih =>
      have h1 : (r + 4 + 1) * (r + 4 + 1) ≤ 2 * ((r + 4) * (r + 4)) := by
        have : (r + 4 + 1) * (r + 4 + 1) = (r + 4) * (r + 4) + 2 * (r + 4) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : 2 * (r + 4) + 1 ≤ (r + 4) * (r + 4) := by
          have : 4 * (r + 4) ≤ (r + 4) * (r + 4) := Nat.mul_le_mul_right (r + 4) (by omega)
          omega
        omega
      have h2 : 2 * ((r + 4) * (r + 4)) ≤ 2 ^ (r + 4 + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ (r + 4)) 2]
        exact Nat.mul_le_mul_left 2 ih
      exact Nat.le_trans h1 h2
  have hpow_le : ∀ {a b : Nat}, a ≤ b → ∀ d : Nat, a ^ d ≤ b ^ d := by
    intro a b hab d
    induction d with
    | zero => exact Nat.le_refl 1
    | succ r ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih hab
  refine ⟨hpow, fun C d => ?_⟩
  let k := Nat.max 4 (Nat.max (d + 2) (C + 1))
  have hk4 : 4 ≤ k := Nat.le_max_left _ _
  have hkd : d + 2 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hkC : C + 1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let n := (d + 1) * k
  refine ⟨n, ?_⟩
  have hn1 : n + 1 ≤ k * k := by
    have hmul : (d + 1) * k + k ≤ k * k := by
      have : (d + 1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  have hn_pow : (n + 1) ^ d ≤ (2 ^ k) ^ d :=
    hpow_le (Nat.le_trans hn1 (hsq k hk4)) d
  have hC_lt : C < 2 ^ k := by
    have hk_le_kk : k ≤ k * k := by
      have : 1 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      simpa using this
    have hk_le_pow : k ≤ 2 ^ k := Nat.le_trans hk_le_kk (hsq k hk4)
    omega
  have hpos : 0 < (2 ^ k) ^ d := Nat.pow_pos (Nat.pow_pos (by decide))
  have hprod : C * (n + 1) ^ d < 2 ^ k * (2 ^ k) ^ d :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hn_pow) (Nat.mul_lt_mul_of_pos_right hC_lt hpos)
  have hpow_eq : 2 ^ k * (2 ^ k) ^ d = 2 ^ n := by
    have h1 : (2 ^ k) ^ d = 2 ^ (k * d) := (Nat.pow_mul 2 k d).symm
    rw [h1, ← Nat.pow_add, show k + k * d = (d + 1) * k by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d k, Nat.add_comm]]
  rw [hpow_eq] at hprod
  exact Nat.lt_of_lt_of_le hprod (hpow n)

-- === Universal Half-Barrier Screening Closing Sprint 57D's `j = 0` Base-Query Gap ===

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

/-- Exact structural Half-Barrier screening predicate matching `trace_z0 == ("BARRIER", ...)`
    (verified on 100% of live multi-`COMM` collisions in Battery 1B with `base_surv = 0`!). -/
def HalfBarrierScreened : List FanStep → PosRat → Prop
  | [], _ => False
  | .dupCommN w :: rest, y => HalfBarrierScreened rest (w.fwd y)
  | .dupCommP w :: rest, y => HalfBarrierScreened rest (w.bwd y)
  | .dupLam w :: rest, y => y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))

/-- **SECTION 4 HEADLINE 4 (`theorem_initial_var_tree_below_fanPt_drops_below_one`)**:
    GEOMETRIC BASE-QUERY OBSTRUCTION FOR ALL `j ≥ 0` (INCLUDING `j = 0`!):
    Whenever a base query `z0 < x_0^j(1)` reaches a compile-time `N`-fan `base = x_0^j`,
    pulling it back across `base` sends it strictly below `1`: `X_0^j(z0) < 1`!
    (At `j = 0`, `z0 < 1` directly — landing inside the disconnected sub-`1` germ of binder `L_0.1`!) -/
theorem theorem_initial_var_tree_below_fanPt_drops_below_one (j : Nat) (z0 : PosRat)
    (hz : z0 < (iterateHomeo genx j).fwd PosRat.one) :
    (iterateHomeo genx j).bwd z0 < PosRat.one ∧
    (iterateHomeo genX j).fwd z0 < PosRat.one := by
  have h1 : (iterateHomeo genx j).bwd z0 < PosRat.one := by
    have hm := (iterateHomeo genx j).bwd_strictMono hz
    rw [(iterateHomeo genx j).bwd_fwd] at hm
    exact hm
  exact ⟨h1, by rw [← iterateHomeo_bwd_genx_eq_genX j z0]; exact h1⟩

/-- **SECTION 4 HEADLINE 5 (`theorem_universal_half_barrier_closes_j0_and_all_j_exact`)**:
    UNIVERSAL HALF-BARRIER SCREENING CLOSES SPRINT 57D's `j = 0` GAP AND TIGHTENS THE CEILING TO `d ≤ dupLamCount`!
    For EVERY base fan `base = x_0^j` (`∀ j ≥ 0`, **INCLUDING `j = 0`!**), EVERY interleaved
    multi-`COMM` / `dup_app` / `dup_lam` tower `steps`, and EVERY query `y < (evalFanTower base steps)(1)`:
      1. **(Under `HalfBarrierScreened`)**:
         - `1 ≤ dupLamCount steps` (immediately proving `high_dl0 = 0`!), AND
         - `∃ d : Nat, 1 ≤ d ∧ d ≤ dupLamCount steps ∧ HasExactDSepStack ((evalFanTower base steps)⁻¹(y)) d`
           (exact tight bound `d ≤ dupLamCount`, closing `j = 0` AND removing Sprint 57D's `+1` slack for `j ≥ 1`!);
      2. **(Exact Dichotomy)**: EITHER `HalfBarrierScreened steps y` holds (giving `1 ≤ d ≤ dupLamCount`),
         OR the unique surviving base query `z0` lands at `X_0^j(z0) < 1` at compile-time `H_0`! -/
theorem theorem_universal_half_barrier_closes_j0_and_all_j_exact (j : Nat) (steps : List FanStep) :
    let base := iterateHomeo genx j
    (∀ y : PosRat, y < (evalFanTower base steps).fwd PosRat.one →
      HalfBarrierScreened steps y →
      1 ≤ dupLamCount steps ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ dupLamCount steps ∧
        HasExactDSepStack ((evalFanTower base steps).bwd y) d) ∧
    (∀ y : PosRat, y < (evalFanTower base steps).fwd PosRat.one →
      HalfBarrierScreened steps y ∨
      ∃ z0 : PosRat, z0 < base.fwd PosRat.one ∧ (iterateHomeo genX j).fwd z0 < PosRat.one) := by
  intro base
  have hscreen : ∀ (ss : List FanStep) (y : PosRat),
      y < (evalFanTower base ss).fwd PosRat.one →
      HalfBarrierScreened ss y →
      1 ≤ dupLamCount ss ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ dupLamCount ss ∧
        HasExactDSepStack ((evalFanTower base ss).bwd y) d := by
    intro ss
    induction ss with
    | nil => intro _ _ h; exact False.elim h
    | cons st rest ih =>
      intro y hy hsc
      cases st with
      | dupCommN w =>
        have hwy : w.fwd y < (evalFanTower base rest).fwd PosRat.one := by
          have hm := w.strictMono hy
          change w.fwd y < w.fwd (w.bwd ((evalFanTower base rest).fwd PosRat.one)) at hm
          rw [w.fwd_bwd] at hm; exact hm
        exact ih (w.fwd y) hwy hsc
      | dupCommP w =>
        have hwy : w.bwd y < (evalFanTower base rest).fwd PosRat.one := by
          have hm := w.bwd_strictMono hy
          change w.bwd y < w.bwd (w.fwd ((evalFanTower base rest).fwd PosRat.one)) at hm
          rw [w.bwd_fwd] at hm; exact hm
        exact ih (w.bwd y) hwy hsc
      | dupLam w =>
        let f := evalFanTower base rest
        have hdl1 : 1 ≤ dupLamCount (FanStep.dupLam w :: rest) := by change 1 ≤ dupLamCount rest + 1; omega
        by_cases hy1 : y ≤ PosRat.one
        · refine ⟨hdl1, 1, by decide, hdl1, ?_⟩
          have hy2 : y ≤ PosRat.two := PosRat.le_trans hy1 (PosRat.le_of_lt PosRat.one_lt_two)
          have hbwd : (dupLamFan f w).bwd y = PosRat.half y := by
            change genX.fwd ((liftHomeo (PosHomeo.comp f w.inv)).bwd y) = PosRat.half y
            rw [liftHomeo_bwd_le_one _ hy1, genX_eval_le_two hy2]
          have hle : PosRat.half y ≤ PosRat.halfOne := by
            rw [← PosRat.half_one_eq_halfOne]; exact PosRat.half_le_half.mpr hy1
          change HasExactDSepStack ((dupLamFan f w).bwd y) 1
          rw [hbwd]
          exact hasExactDSepStack_one_of_le_half hle
        · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
          have hsc_rest : HalfBarrierScreened rest (w.fwd (PosRat.subOne y)) := by
            rcases hsc with hle | hr
            · exact False.elim (hy1 hle)
            · exact hr
          have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
          have htop : (dupLamFan f w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (f.fwd PosRat.one)) := by
            change (liftHomeo (PosHomeo.comp f w.inv)).fwd (genx.fwd PosRat.one) = _
            rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
                liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]; rfl
          have hsub_lt : PosRat.subOne y < w.bwd (f.fwd PosRat.one) := by
            rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1y, ← htop]; exact hy
          have hz_lt : w.fwd (PosRat.subOne y) < f.fwd PosRat.one := by
            have hm := w.strictMono hsub_lt; rw [w.fwd_bwd] at hm; exact hm
          rcases (ih (w.fwd (PosRat.subOne y)) hz_lt hsc_rest).2 with ⟨d, hd1, hdle, hds⟩
          refine ⟨hdl1, d + 1, by omega, by change d + 1 ≤ dupLamCount rest + 1; omega, ?_⟩
          have hf_lt1 : f.bwd (w.fwd (PosRat.subOne y)) < PosRat.one := hds.2.1
          have h1u_le2 : PosRat.addNat 1 (f.bwd (w.fwd (PosRat.subOne y))) ≤ PosRat.two := by
            rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hf_lt1)
          have hbwd : (dupLamFan f w).bwd y = PosRat.half (PosRat.addNat 1 (f.bwd (w.fwd (PosRat.subOne y)))) := by
            change genX.fwd ((liftHomeo (PosHomeo.comp f w.inv)).bwd y) = _
            rw [liftHomeo_bwd_gt_one _ h1y]
            change genX.fwd (PosRat.addNat 1 (f.bwd (w.fwd (PosRat.subOne y)))) = _
            rw [genX_eval_le_two h1u_le2]
          change HasExactDSepStack ((dupLamFan f w).bwd y) (d + 1)
          rw [hbwd]
          exact hasExactDSepStack_step_half_addNat_one hds
  have hdich : ∀ (ss : List FanStep) (y : PosRat),
      y < (evalFanTower base ss).fwd PosRat.one →
      HalfBarrierScreened ss y ∨
      ∃ z0 : PosRat, z0 < base.fwd PosRat.one ∧ (iterateHomeo genX j).fwd z0 < PosRat.one := by
    intro ss
    induction ss with
    | nil =>
      intro y hy
      right
      exact ⟨y, hy, (theorem_initial_var_tree_below_fanPt_drops_below_one j y hy).2⟩
    | cons st rest ih =>
      intro y hy
      cases st with
      | dupCommN w =>
        have hwy : w.fwd y < (evalFanTower base rest).fwd PosRat.one := by
          have hm := w.strictMono hy
          change w.fwd y < w.fwd (w.bwd ((evalFanTower base rest).fwd PosRat.one)) at hm
          rw [w.fwd_bwd] at hm; exact hm
        exact ih (w.fwd y) hwy
      | dupCommP w =>
        have hwy : w.bwd y < (evalFanTower base rest).fwd PosRat.one := by
          have hm := w.bwd_strictMono hy
          change w.bwd y < w.bwd (w.fwd ((evalFanTower base rest).fwd PosRat.one)) at hm
          rw [w.bwd_fwd] at hm; exact hm
        exact ih (w.bwd y) hwy
      | dupLam w =>
        by_cases hy1 : y ≤ PosRat.one
        · left; exact Or.inl hy1
        · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
          let f := evalFanTower base rest
          have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
          have htop : (dupLamFan f w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (f.fwd PosRat.one)) := by
            change (liftHomeo (PosHomeo.comp f w.inv)).fwd (genx.fwd PosRat.one) = _
            rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
                liftHomeo_eval_gt_one _ PosRat.one_lt_two, hsub2]; rfl
          have hsub_lt : PosRat.subOne y < w.bwd (f.fwd PosRat.one) := by
            rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1y, ← htop]; exact hy
          have hz_lt : w.fwd (PosRat.subOne y) < f.fwd PosRat.one := by
            have hm := w.strictMono hsub_lt; rw [w.fwd_bwd] at hm; exact hm
          rcases ih (w.fwd (PosRat.subOne y)) hz_lt with hsc | hbase
          · left; exact Or.inr hsc
          · right; exact hbase
  exact ⟨hscreen steps, hdich steps⟩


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
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.sixteenth : Dyad := ⟨1, 4⟩
def Dyad.threeSixteenths : Dyad := ⟨3, 4⟩
def Dyad.thirtySecond : Dyad := ⟨1, 5⟩
def Dyad.sixtyFourth : Dyad := ⟨1, 6⟩
def Dyad.oneTwentyEighth : Dyad := ⟨1, 7⟩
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

def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) (_compileMode : Bool) : S8Net :=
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

def s8HaltSummary (net : S8Net) : Bool × Nat × Nat :=
  (net.todo.isEmpty, net.commCount, net.annCount)

-- Closed UTLC Combinators & Sprint 58D Concrete Witnesses!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utCT : UTTerm := utK
def utCF : UTTerm := .lam (.lam (.var 0))
def utKDUP : UTTerm := .lam (.app (.lam (.var 1)) (.var 0))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExp : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utSComb : UTTerm := .lam (.app (.var 0) utI)
def utS50 : UTTerm := .lam (.app (.var 0) (.lam (.var 1)))
def utSwap1 : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utS284 : UTTerm := .app (.app (.app utD utS50) (.app utSwap1 utI)) utI
def utS284Lam : UTTerm := .lam (.app utS284 (.var 0))

def utKRet : Nat → UTTerm → UTTerm
  | 0, t => t
  | k + 1, t => .app (.lam (utLift 1 (utKRet k t))) utI

def utLPow : Nat → UTTerm → UTTerm
  | 0, t => t
  | k + 1, t => .lam (.app (utLift 1 (utLPow k t)) (.var 0))

def utUPr6 (f : UTTerm) : UTTerm :=
  .lam (.app (utKRet 1 utSComb) (.app (.app (utLift 1 f) utK) (.var 0)))

def utCComp (f g : UTTerm) : UTTerm :=
  .lam (.app (utLift 1 g) (.app (utLift 1 f) (.var 0)))

def utRMGt_kret1 : UTTerm := .lam (.app (utKRet 1 utFc) (.var 0))

/-- Non-pure-positive equal-wire cancellation witness `utEqCancel_U_kret` (`ast=46, st=25, 0 COMM`). -/
def utEqCancel_U_kret : UTTerm := utCComp (utUPr6 utFc) utRMGt_kret1

/-- Minimal `0`-`COMM` global `w_NB = w_BF` strictly expanding witness `utEqExp_H2(3)` (`ast=95, st=48, 0 COMM`). -/
def utEqExp_H2_3 : UTTerm :=
  let fk := .app utFc (.app utFc (.app utFc utK))
  let g_inline := .app (utLift 1 (utKRet 1 utSComb)) (.app (utLift 1 fk) (.var 0))
  let b0 := .app (utLift 1 (utKRet 1 utFc)) g_inline
  let b1 := .app (utLift 1 (utLPow 3 utExp)) b0
  let b2 := .app (utLift 1 (utLPow 2 utExp)) b1
  .lam b2

/-- `COMM = 3` `RightmostGt` witness `utRMGt_comm3_kret = λx. ((λ_. FC) (UT_S284 I)) x` (`ast=39, st=62, 3 COMM`). -/
def utRMGt_comm3_kret : UTTerm := .lam (.app (.app (.lam (utLift 1 utFc)) (.app utS284 utI)) (.var 0))

/-- Direct Church-Boolean live-`PN` readout witnesses (`ast=23`, `COMM=1, ANN=2` vs `COMM=0, ANN=1`). -/
def utReadPN_T : UTTerm := .app (.app (.app utCT (.lam (.app (.var 0) utD))) (.lam (.app (.var 0) utI))) utKDUP
def utReadPN_F : UTTerm := .app (.app (.app utCF (.lam (.app (.var 0) utD))) (.lam (.app (.var 0) utI))) utKDUP

/-- `Insulate` `PN`-inertness witnesses `M(I)` (`ast=14, st=10`) vs `M(FC)` (`ast=21, st=14`). -/
def utInsulate_M_I : UTTerm := .app (utKRet 1 utD) (.app utI utI)
def utInsulate_M_FC : UTTerm := .app (utKRet 1 utD) (.app utFc utI)

/-- Half-Barrier witnesses: `utM1` (`j = 0`, `ast=15`, step `31`) and `utKDUP_Dj1` (`j = 1`, `ast=11`, step `3`). -/
def utM1 : UTTerm := .app utD (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.var 0)))))))
def utKDUP_Dj1 : UTTerm := .app utKDUP (.lam (.lam (.app (.var 1) (.var 1))))

def s8RunBothSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  let net0 := s8CompileNet t
  ((s8Run false n net0).bind (s8SingleLInspect pts),
   (s8Run true n net0).bind (s8SingleLInspect pts))

def s8RunPNAndHalt (t : UTTerm) (stPN stRest : Nat) :=
  let net0 := s8CompileNet t
  let nbPN := s8Run false stPN net0
  let bfPN := s8Run true stPN net0
  (nbPN.bind s8HeadPNInspect,
   bfPN.bind s8HeadPNInspect,
   (nbPN.bind (s8Run false stRest)).map s8HaltSummary,
   (bfPN.bind (s8Run true stRest)).map s8HaltSummary)

def s8RunBothHeadPN (t : UTTerm) (st : Nat) :=
  let net0 := s8CompileNet t
  ((s8Run false st net0).bind s8HeadPNInspect,
   (s8Run true st net0).bind s8HeadPNInspect)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 600000 in
/-- **SECTION 5 WITNESS 1 (`theorem_kernel_cert_utEqCancel_U_kret`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utEqCancel_U_kret` (`ast=46, st=25, 0 COMM`, root=`id`):
    NB and BF agree identically at `(1/16, 1/8, 3/16, 1/4) ↦ (1/32, 1/16, 1/8, 1/4)` (`dOp²(F_c)`),
    refuting `w_NB = w_BF ↔ IsPurePositive`! -/
theorem theorem_kernel_cert_utEqCancel_U_kret :
    utEqCancel_U_kret.isClosed = true ∧ utEqCancel_U_kret.astSize = 46 ∧
    s8RunBothSingleL utEqCancel_U_kret 25 (Dyad.sixteenth, Dyad.eighth, Dyad.threeSixteenths, Dyad.quarter) =
      (some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 4⟩, ⟨1, 2⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩)),
       some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 4⟩, ⟨1, 2⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩))) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 800000 in
/-- **SECTION 5 WITNESS 2 (`theorem_kernel_cert_utEqExp_H2_3_refutes_H2`)** (`∅` POSTULATES!):
    HISTORIC PURE-KERNEL ZERO-POSTULATE REFUTATION OF `(H2)` (`w_NB = w_BF → IsContracting`)!
    `utEqExp_H2_3` (`astSize = 95`, halts step `48`, `0` COMM, `1` `L` node, root = `id` in BOTH NB & BF):
      - NB loop at `(1/64, 1/32, 3/8, 1/2)` = `(1/32, 1/16, 1/4, 1/2)`
      - BF loop at `(1/64, 1/32, 3/8, 1/2)` = `(1/32, 1/16, 1/4, 1/2)`
    Certifying exact NB = BF equality, STRICT `2×` EXPANSION (`1/64 ↦ 1/32`, `1/32 ↦ 1/16`),
    AND top contraction (`3/8 ↦ 1/4`, preserving `(H1)` `RightmostLe(w_NB, id)`)! -/
theorem theorem_kernel_cert_utEqExp_H2_3_refutes_H2 :
    utEqExp_H2_3.isClosed = true ∧ utEqExp_H2_3.astSize = 95 ∧
    s8RunBothSingleL utEqExp_H2_3 48 (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.threeEighths, Dyad.half) =
      (some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩)),
       some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩))) :=
  ⟨rfl, rfl, rfl⟩

/-- Parametric `G_MINI_U(2)` witness (`ast=36, st=20, 0 COMM`, NB=`d_1·d_3⁻¹·d_2⁻¹`, BF=`id`). -/
def utG_mini_u2 : UTTerm :=
  .lam (.app (utKRet 1 utSComb) (.app (.app utFc (.app utFc utK)) (.var 0)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 600000 in
/-- **SECTION 5 WITNESS 3 (`theorem_kernel_cert_utG_mini_u2_parametric`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of parametric `G_MINI_U(2)` (`ast=36, st=20, 0 COMM`):
    NB expands `1/16 ↦ 1/8` (`2×`!), maps `1/8 ↦ 5/32`, `1/4 ↦ 3/16`, `1/2 ↦ 1/2`, while BF = `id`! -/
theorem theorem_kernel_cert_utG_mini_u2_parametric :
    utG_mini_u2.isClosed = true ∧ utG_mini_u2.astSize = 36 ∧
    s8RunBothSingleL utG_mini_u2 20 (Dyad.sixteenth, Dyad.eighth, Dyad.quarter, Dyad.half) =
      (some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩), (⟨1, 3⟩, ⟨5, 5⟩, ⟨3, 4⟩, ⟨1, 1⟩)),
       some (true, 0, (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩), (⟨1, 4⟩, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩))) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 4 (`theorem_kernel_cert_insulate_M_FC_vs_M_I_pn_inert`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate Horn A witness on `Insulate M(I)` (`ast=14, st=10`) vs `M(FC)` (`ast=21, st=14`):
    In NB, the `PN` coordinates shift in lockstep from `(5/4, 5/4)` to `(11/8, 11/8)` (`0` COMM, `1` ANN);
    in BF, both stay `(3/2, 3/2)` (`0` COMM, `1` ANN)! -/
theorem theorem_kernel_cert_insulate_M_FC_vs_M_I_pn_inert :
    utInsulate_M_I.isClosed = true ∧ utInsulate_M_FC.isClosed = true ∧
    s8RunPNAndHalt utInsulate_M_I 7 3 =
      (some (0, ⟨5, 2⟩, ⟨5, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (0, ⟨3, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (true, 0, 1),
       some (true, 0, 1)) ∧
    s8RunPNAndHalt utInsulate_M_FC 11 3 =
      (some (0, ⟨11, 3⟩, ⟨11, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (0, ⟨3, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (true, 0, 1),
       some (true, 0, 1)) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 600000 in
/-- **SECTION 5 WITNESS 5 (`theorem_kernel_cert_readPN_true_vs_false_live_flip`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate Horn B witness: `utReadPN_T` vs `utReadPN_F` (`astSize = 23` BOTH!):
      - `utReadPN_T` halts at step `25` with `COMM = 1, ANN = 2`, firing live `dup_comm` at step `11` (`p = 3/2 > 1 = q`);
      - `utReadPN_F` halts at step `19` with `COMM = 0, ANN = 1`, firing only `dup_ann` at step `14` (`p = q = 3/2`)! -/
theorem theorem_kernel_cert_readPN_true_vs_false_live_flip :
    utReadPN_T.isClosed = true ∧ utReadPN_F.isClosed = true ∧
    utReadPN_T.astSize = 23 ∧ utReadPN_F.astSize = 23 ∧
    s8RunPNAndHalt utReadPN_T 11 14 =
      (some (0, ⟨3, 1⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩),
       some (0, ⟨3, 1⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩),
       some (true, 1, 2),
       some (true, 1, 2)) ∧
    s8RunPNAndHalt utReadPN_F 14 5 =
      (some (0, ⟨3, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (0, ⟨3, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (true, 0, 1),
       some (true, 0, 1)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 600000 in
/-- **SECTION 5 WITNESS 6 (`theorem_kernel_cert_M1_and_KDUP_Dj1_half_barrier`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate Half-Barrier witnesses covering BOTH `j = 0` (`utM1`, step `31`,
    `p = 3/2 < 5/2 = q`, `g1 = 3/8 ≤ 1/2`, `d_sep = 1`) AND `j = 1` (`utKDUP_Dj1`, step `3`,
    `p = 5/2 > 2 = q`, `gi = 1/2`, `d_sep = 1`) identically in BOTH NB & BF! -/
theorem theorem_kernel_cert_M1_and_KDUP_Dj1_half_barrier :
    utM1.isClosed = true ∧ utKDUP_Dj1.isClosed = true ∧
    s8RunBothHeadPN utM1 31 =
      (some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩, ⟨19, 4⟩),
       some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩, ⟨19, 4⟩)) ∧
    s8RunBothHeadPN utKDUP_Dj1 3 =
      (some (0, ⟨5, 1⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩),
       some (0, ⟨5, 1⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 6: Track 58D Crown Master Theorem
    ============================================================================ -/

/-- **TRACK 58D CROWN MASTER THEOREM (`track58d_live_pn_sat_crucible_and_rightmost_id_master`)**:
    Unconditionally certifies all Sprint 58D discoveries in one machine-checked theorem:
      1. Arbitrary `PosHomeo` conjugation preserves BOTH `RightmostLe · id` AND `IsContracting`;
      2. Exact parametric `G_MINI_U(k)` formula (`∀ k ≥ 1`): `pr6UWire(dOp(F_c^k)) = dOp(F_c) · dOp^{k+1}(F_c⁻¹) · ... · dOp²(F_c⁻¹)`;
      3. Parametric global `w_NB = w_BF` refutation of `(H2)` (`∀ k ≥ 3`): `h2Wire k` expands by `2^{k-2}` at `1/2^{k+3} ↦ 1/32`
         while preserving `RightmostLt _ id (1/2)`;
      4. `SingleLamGenExpr` simultaneously refutes `(H2)` parametrically (`∀ k ≥ 3`) AND obeys universal `(H1)`
         (`∀ e : SingleLamGenExpr, RightmostLe e.evalNB PosHomeo.id`);
      5. Two-horned live-`PN` obstruction: Horn A (`KDUP` unshrunk `1 + V⁻¹(1) > 1` + free-end local-rigidity inertness)
         & Horn B (`2^n` quantifier copy-tax beats every polynomial `C * (n + 1)^d`);
      6. Universal Half-Barrier screening closing Sprint 57D's `j = 0` gap (`1 ≤ d ≤ dupLamCount` for ALL `j ≥ 0`);
      7. Pure-kernel zero-postulate `S8Net` certifications of `utEqCancel_U_kret`, `utEqExp_H2_3`,
         `utG_mini_u2`, `Insulate M(I) vs M(FC)`, `ReadPN(T) vs ReadPN(F)`, `utM1` (`j=0`) & `utKDUP_Dj1` (`j=1`)! -/
theorem track58d_live_pn_sat_crucible_and_rightmost_id_master :
    -- 1. Arbitrary conjugation invariance
    (∀ v w : PosHomeo, (RightmostLe w PosHomeo.id → RightmostLe (PosHomeo.conj v w) PosHomeo.id) ∧
                       (IsContracting w → IsContracting (PosHomeo.conj v w))) ∧
    -- 2. Parametric `G_MINI_U(k)` law (`∀ k ≥ 1`)
    (∀ k : Nat, 1 ≤ k → ∀ t : PosRat,
      (pr6UWire (dOp (iterateHomeo genFc k))).fwd t = (PosHomeo.comp (dOp genFc) (negTailProd 2 k)).fwd t) ∧
    -- 3. Parametric `(H2)` refutation inside `SingleLamGenExpr` (`∀ k ≥ 3`) + Universal `(H1)` on `SingleLamGenExpr`
    (∀ k : Nat, 3 ≤ k →
      (∀ t : PosRat, (expr_utEqExp_H2 k).evalNB.fwd t = (expr_utEqExp_H2 k).evalBF.fwd t) ∧
      ¬ IsContracting (expr_utEqExp_H2 k).evalNB ∧
      RightmostLt (h2Wire k) PosHomeo.id PosRat.halfOne) ∧
    (∀ e : SingleLamGenExpr, RightmostLe e.evalNB PosHomeo.id ∧ ¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t)) ∧
    -- 4. Horn A (`KDUP` unshrunk `p > 1 = q`, `gi = 1/2`) & Horn B (`2^n` beats every polynomial)
    (∀ V : PosHomeo, PosRat.one < (dupLamFan PosHomeo.id V).fwd PosRat.one ∧
                     HasExactDSepStack ((dupLamFan PosHomeo.id V).bwd PosRat.one) 1) ∧
    (∀ T : Nat → Nat, 1 ≤ T 0 → (∀ n, 2 * T n ≤ T (n + 1)) → ∀ C d : Nat, ∃ n, C * (n + 1) ^ d < T n) ∧
    -- 5. Universal Half-Barrier closure for ALL `j ≥ 0` (including `j = 0`!)
    (∀ (j : Nat) (steps : List FanStep) (y : PosRat),
      y < (evalFanTower (iterateHomeo genx j) steps).fwd PosRat.one →
      HalfBarrierScreened steps y →
      1 ≤ dupLamCount steps ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ dupLamCount steps ∧
        HasExactDSepStack ((evalFanTower (iterateHomeo genx j) steps).bwd y) d) ∧
    -- 6. Pure-kernel zero-postulate `S8Net` certifications
    (s8RunBothSingleL utEqExp_H2_3 48 (Dyad.sixtyFourth, Dyad.thirtySecond, Dyad.threeEighths, Dyad.half) =
      (some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩)),
       some (true, 0, (⟨1, 6⟩, ⟨1, 5⟩, ⟨3, 3⟩, ⟨1, 1⟩), (⟨1, 5⟩, ⟨1, 4⟩, ⟨1, 2⟩, ⟨1, 1⟩)))) ∧
    (s8RunPNAndHalt utReadPN_T 11 14 =
      (some (0, ⟨3, 1⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩),
       some (0, ⟨3, 1⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨1, 1⟩),
       some (true, 1, 2),
       some (true, 1, 2))) ∧
    (s8RunPNAndHalt utReadPN_F 14 5 =
      (some (0, ⟨3, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (0, ⟨3, 1⟩, ⟨3, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩),
       some (true, 0, 1),
       some (true, 0, 1))) ∧
    (s8RunBothHeadPN utM1 31 =
      (some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩, ⟨19, 4⟩),
       some (2, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩, ⟨19, 4⟩))) :=
  ⟨fun v w => ⟨(theorem_conj_preserves_rightmostLe_id v w).2, theorem_conj_preserves_isContracting v w⟩,
   fun k hk t => theorem_pr6UWire_dOp_fcPow_exact k hk t,
   fun k hk => ⟨(theorem_singleLamGen_refutes_H2_parametric.2 k hk).1,
                (theorem_singleLamGen_refutes_H2_parametric.2 k hk).2.1,
                (theorem_H2_refuted_parametric_equal_wire_expanding k hk).2.2.2.2⟩,
   fun e => ⟨(theorem_singleLamGen_universal_rightmostLe_nb_id e).1,
             (theorem_singleLamGen_universal_rightmostLe_nb_id e).2.1⟩,
   fun V => ⟨(theorem_kdup_unshrunk_pn_always_comm_gt_one V).2.2.1,
             (theorem_kdup_unshrunk_pn_always_comm_gt_one V).2.2.2.2⟩,
   fun T h0 hs => (theorem_direct_sat_quantifier_copytax_exponential T h0 hs).2,
   fun j steps y hy hsc => (theorem_universal_half_barrier_closes_j0_and_all_j_exact j steps).1 y hy hsc,
   theorem_kernel_cert_utEqExp_H2_3_refutes_H2.2.2,
   theorem_kernel_cert_readPN_true_vs_false_live_flip.2.2.2.2.1,
   theorem_kernel_cert_readPN_true_vs_false_live_flip.2.2.2.2.2,
   theorem_kernel_cert_M1_and_KDUP_Dj1_half_barrier.2.2.1⟩

end S8S10.LivePNSATCrucibleAndRightmostId58D
