/-
  Sprint 59 — Track 59D: Operational `OpNet` `HalfBarrierScreened` Closure,
  Minimal Synthetic `OpNet` Obstructions, & Structural Algebraic Closure of
  Surviving Conjecture `(H1)` (`RightmostLe(w_NB, id)`).

  Standalone Init-only Lean 4.24.0 formalization (zero outside packages, zero proof holes,
  zero unchecked reductions, zero custom postulates, zero `Classical.choice`!).

  Architecture (6 Sections):
    SECTION 1: Constructive `PosRat`, `invPow2`, `oneMinusInvPow2`, `PosHomeo`, Thompson `F`
               operators, `HasExactDSepStack`, `FanStep`, `HalfBarrierScreened`, closed-form
               `barrierPt`, and `theorem_halfBarrierScreened_iff_le_barrierPt` +
               `theorem_barrierPt_implies_exact_dSep_le_dupLam`.
    SECTION 2: Concrete S8S10 Operational `OpNet` Machine (ALL 9/9 Core Rules: `era`x5, `beta`,
               `PA`, `LN`, `dup_ann`, `dup_comm` + 4-socket contraction + `translateOpNet`):
               - `theorem_translateOpNet_invariants`: ALL initial invariants from closed UTLC;
               - `theorem_stepOpNet_all9_preserves_invariants` & `theorem_runOpSched_all9_preserves_invariants`:
                 ALL 9/9 rules (BOTH `betaFreeBridge` & `nativeBetaBridge`) preserve `OpNetFreshWF`,
                 `HasExactRayCocycle` (`w(phi(src)+t) = phi(dst)+t` for ALL `t >= 1` AND `fanPt < phi+1`),
                 `PosFanHasDupLam` (`dl(P) >= 1` => `high_dl0 = 0` on ALL `p > q`), and `FanTowerConsistent`;
               - `theorem_stepOpNet_nonBeta8_preserves_halfBarrierInv` &
                 `theorem_runOpSched_nonBeta8_closes_dl0_and_first_comm`:
                 ALL 8/9 `NonBeta` rules preserve `OpNetNonBetaHalfBarrierInv` (`IsExpanding`, `1 <= beta(P)`,
                 `N.dl = 0 => N.fanPt <= 1`) and close `HalfBarrierScreened` + `1 <= d <= dupLamCount`
                 on ALL `dl(v) = 0` collisions (including ALL `0`-`COMM`, first-`COMM`, and `NonBeta` multi-`COMM`);
               - `theorem_opNet_fanIntervalDisjoint_closes_all9_halfBarrier`:
                 Global pairwise interval separation `FanIntervalDisjoint` (or `1 <= w(beta(u)) /\ v.fanPt <= 1`)
                 closes `HalfBarrierScreened` + `1 <= d <= dupLamCount` across ALL 9/9 rules.
    SECTION 3: Exact Necessity — Two Minimal 2-Node Synthetic `OpNet` Obstructions:
               - `theorem_synthetic_nonBeta_dl1_obstruction`: satisfies ALL local invariants
                 (`ExactRayCocycle`, `IsExpanding`, `PosFanHasDupLam`, `1 <= beta(P)`, `1 <= beta(N)`,
                 `1 <= w(beta(P))`), yet violates `HalfBarrierScreened` AND `d_sep_stack = 2 > 1 = dl`;
               - `theorem_synthetic_beta_contracting_wire_obstruction`: contracting `w = X` with `dl(v) = 0`
                 violates `high_dl0 = 0`, `HalfBarrierScreened`, AND `d_sep_stack = 2 > 0 = dl`.
    SECTION 4: Assault 2 — Surviving `(H1)` (`RightmostLe(w_NB, id)`) Structural Algebraic Closure:
               - `theorem_opNet_singleL_exact_ray_rigidity` (`w_L` fixes `[phi(L.0)+2, infty)` on ALL 9/9 traces);
               - `theorem_nb_bridge_upper_envelope_and_below_one` (`B_NB(1) < 1` & `B_NB <= B_BF` on `[2, infty)`);
               - `theorem_nbBridgeLoop_universal_rightmostLt_id` (`x * B_NB(B^{-1}) * B = 2t - 1 < t` near `1^-`);
               - `theorem_nbBridgeTwist_preserves_rightmostLe_id` (`x * B_NB(u * B^{-1}) * B <_rm id`);
               - `theorem_nbShiftBridge_universal_rightmostLt_id` (`x * [x^m * u] * X^{m+1} <_rm id` for EVERY `FixesGeOne u`, even `F_c^{-1}`!);
               - `theorem_nbDiscardLow_vs_bfDiscard_asymmetry` (`NB` preserves `RightmostLe`; `BF` breaks `(H1)` on `X`);
               - `SingleLamNBBridgeExpr` & `theorem_singleLamNBBridge_universal_H1_and_refutes_H2`.
    SECTION 5: Pure-Kernel Zero-Postulate (`{}`!) Concrete `S8Net` Certifications:
               `utT23_nbBridge` (`ast=16, st=10`), `utS509_Kx_I` (`ast=29, st=33, 1 COMM`, NB contracts vs BF breaks `(H1)`!),
               `utAdv_Capture_k2` (`ast=15`, `j=2` nested variable-capture Half-Barrier witness).
    SECTION 6: Track 59D Crown Master Theorem (`track59d_operational_half_barrier_and_h1_siege_master`).
-/

namespace S8S10.OperationalHalfBarrierAndH1Siege59D

/-! ============================================================================
    SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, `barrierPt`,
               and Closed-Form Equivalence with `HalfBarrierScreened`
    ============================================================================ -/

structure QPos where
  num : Nat
  den : Nat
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
def PosRat.thirtySecond : PosRat := PosRat.mkQ 1 32 (by decide) (by decide)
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
  unfold QPos.equiv at ha hb
  unfold QPos.leBool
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
  rw [decide_eq_true_iff, decide_eq_true_iff]
  exact Nat.le_total _ _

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
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)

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
  · simp only [h, ↓reduceIte]
    exact ⟨fun hyz => ⟨PosRat.lt_of_le_of_lt h hyz, hyz⟩, fun h' => h'.2⟩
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
    rw [hmul]; intro hle
    have h1 := Nat.le_of_mul_le_mul_right hle a.hden
    omega
  · change decide (b.num * (2 * (a.den * b.den)) ≤ (a.num * b.den + b.num * a.den) * b.den) = false
    rw [decide_eq_false_iff_not]
    have hmul : b.num * (2 * (a.den * b.den)) = (2 * (b.num * a.den)) * b.den := by
      calc b.num * (2 * (a.den * b.den))
          = 2 * (b.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * ((b.num * a.den) * b.den) := by rw [Nat.mul_assoc b.num a.den b.den]
        _ = (2 * (b.num * a.den)) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle
    have h1 := Nat.le_of_mul_le_mul_right hle b.hden
    omega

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
  rw [dif_pos hlt]
  have hsub : 1 * a.den + a.num - a.den = a.num := by omega
  dsimp only; rw [hsub]

theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) :
    PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  change decide (a.num * 1 ≤ 1 * a.den) = false at h
  rw [decide_eq_false_iff_not] at h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound
  change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne
  rw [dif_pos hlt]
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

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

theorem PosRat.subOne_lt_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x < PosRat.subOne y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.subOne_le_subOne hy hx]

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
  have h := PosRat.le_double (PosRat.half x)
  rwa [PosRat.double_half] at h

theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_halfOne : PosRat.half PosRat.halfOne = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_quarter : PosRat.double PosRat.quarter = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_threeQuarters : PosRat.double PosRat.threeQuarters = PosRat.threeHalves := by apply Quotient.sound; change _ = _; decide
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
theorem PosRat.quarter_le_one : PosRat.quarter ≤ PosRat.one := PosRat.le_trans PosRat.quarter_le_halfOne PosRat.halfOne_le_one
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
  rw [← hmid_eq]
  exact PosRat.double_lt_double.mpr h

theorem PosRat.subOne_double_lt_self {t : PosRat} (h1 : PosRat.halfOne < t) (h2 : t < PosRat.one) :
    PosRat.subOne (PosRat.double t) < t := by
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt h1
  rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1dt]
  refine Quotient.inductionOn t (fun a h2 => ?_) h2
  change decide (1 * a.den ≤ a.num * 1) = false at h2
  rw [decide_eq_false_iff_not] at h2
  change decide ((1 * a.den + a.num) * a.den ≤ (2 * a.num) * a.den) = false
  rw [decide_eq_false_iff_not]
  intro hle
  have hle' := Nat.le_of_mul_le_mul_right hle a.hden
  omega

/-- Exact dyadic power `1 / 2^n`. -/
def invPow2 (n : Nat) : PosRat :=
  PosRat.mkQ 1 (2 ^ n) (by decide) (Nat.pow_pos (by decide))

theorem invPow2_zero : invPow2 0 = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem invPow2_one : invPow2 1 = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem invPow2_two : invPow2 2 = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
theorem invPow2_three : invPow2 3 = PosRat.eighth := by apply Quotient.sound; change _ = _; decide
theorem invPow2_five : invPow2 5 = PosRat.thirtySecond := by apply Quotient.sound; change _ = _; decide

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
  PosRat.mkQ (2 ^ n - 1) (2 ^ n)
    (by
      have h2 : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
        simpa using this
      omega)
    (Nat.pow_pos (by decide))

theorem oneMinusInvPow2_congr {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = b) :
    oneMinusInvPow2 a ha = oneMinusInvPow2 b hb := by
  subst h; rfl

theorem oneMinusInvPow2_one : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := by
  apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide

theorem oneMinusInvPow2_two : oneMinusInvPow2 2 (by decide) = PosRat.threeQuarters := by
  apply Quotient.sound; change (2 ^ 2 - 1) * 4 = 3 * 2 ^ 2; decide

theorem oneMinusInvPow2_lt_one (n : Nat) (hn : 1 ≤ n) : oneMinusInvPow2 n hn < PosRat.one := by
  change decide (1 * 2 ^ n ≤ (2 ^ n - 1) * 1) = false
  rw [decide_eq_false_iff_not]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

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

/-- Constructive order-preserving bijection of `ℚ_{> 0}` (`Homeo_+(ℚ_+)`). -/
structure PosHomeo where
  fwd : PosRat → PosRat
  bwd : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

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
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr hab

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

def dOp (V : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx V) genX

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

def hopBF (W : PosHomeo) : PosHomeo := dOp (liftHomeo (dOp W))

theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) :
    genx.fwd t = PosRat.double t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) :
    genx.fwd t = PosRat.addNat 1 t := by
  by_cases h1 : t ≤ PosRat.one
  · have heq : t = PosRat.one := PosRat.le_antisymm h1 ht
    subst heq
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · change (if t ≤ PosRat.one then _ else _) = _; simp [h1]

theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) :
    genX.fwd t = PosRat.half t := by
  change (if t ≤ PosRat.two then _ else _) = _; simp [ht]

theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) :
    genX.fwd t = PosRat.subOne t := by
  by_cases h2 : t ≤ PosRat.two
  · have heq : t = PosRat.two := PosRat.le_antisymm h2 ht
    subst heq
    rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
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

theorem genx_genX (t : PosRat) : genx.fwd (genX.fwd t) = t := genx.fwd_bwd t
theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genx.bwd_fwd t

theorem genx_ge_id (t : PosRat) : t ≤ genx.fwd t := by
  by_cases h : t ≤ PosRat.one
  · rw [genx_eval_le_one h]; exact PosRat.le_double t
  · rw [genx_eval_ge_one (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h))]; exact PosRat.le_addNat 1 t

theorem genX_le_id (t : PosRat) : genX.fwd t ≤ t := by
  have h := genx_ge_id (genX.fwd t)
  rwa [genx_genX] at h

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

def IsContracting (w : PosHomeo) : Prop := ∀ t : PosRat, w.fwd t ≤ t
def IsExpanding (w : PosHomeo) : Prop := ∀ t : PosRat, t ≤ w.fwd t
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def FixesGeHalf (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.halfOne ≤ t → w.fwd t = t

theorem isExpanding_id : IsExpanding PosHomeo.id := fun _ => PosRat.le_refl _
theorem isExpanding_genx : IsExpanding genx := genx_ge_id
theorem isExpanding_comp {u v : PosHomeo} (hu : IsExpanding u) (hv : IsExpanding v) :
    IsExpanding (PosHomeo.comp u v) := fun t => PosRat.le_trans (hu t) (hv (u.fwd t))

theorem isExpanding_iterate {w : PosHomeo} (hw : IsExpanding w) (k : Nat) :
    IsExpanding (iterateHomeo w k) := by
  induction k with
  | zero => exact isExpanding_id
  | succ m ih => exact isExpanding_comp ih hw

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
              PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one 1 (by decide)), Or.inl rfl, ?_⟩
      intro _; exact hx
    · have hm1 : 1 ≤ m := by omega
      by_cases hle : x ≤ oneMinusInvPow2 m hm1
      · rcases ih hm1 hle with ⟨d, hd1, hdm, hds⟩
        exact ⟨d, hd1, Nat.le_succ_of_le hdm, hds⟩
      · have hgt : oneMinusInvPow2 m hm1 < x := PosRat.lt_iff_not_le.mpr hle
        refine ⟨m + 1, by omega, Nat.le_refl _, by omega,
                PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one (m + 1) hdl), Or.inr ?_, ?_⟩
        · intro hsub
          rw [oneMinusInvPow2_congr hsub hm1 (by omega)]
          exact hgt
        · intro _; exact hx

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

/-- Exact structural Half-Barrier screening predicate from Sprint 58D. -/
def HalfBarrierScreened : List FanStep → PosRat → Prop
  | [], _ => False
  | .dupCommN w :: rest, y => HalfBarrierScreened rest (w.fwd y)
  | .dupCommP w :: rest, y => HalfBarrierScreened rest (w.bwd y)
  | .dupLam w :: rest, y => y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))

/-- **SPRINT 59D CLOSED-FORM BARRIER THRESHOLD `beta(f)`**:
    `barrierPt fw dl = some (fw(1 - 1/2^dl))` when `dl >= 1`, and `none` when `dl = 0`! -/
def barrierPt (fw : PosHomeo) (dl : Nat) : Option PosRat :=
  if h : 1 ≤ dl then some (fw.fwd (oneMinusInvPow2 dl h)) else none

theorem barrierPt_lt_fanPt (fw : PosHomeo) (dl : Nat) {b : PosRat}
    (hb : barrierPt fw dl = some b) : b < fw.fwd PosRat.one := by
  unfold barrierPt at hb
  by_cases h : 1 ≤ dl
  · rw [dif_pos h] at hb; cases hb
    exact fw.strictMono (oneMinusInvPow2_lt_one dl h)
  · rw [dif_neg h] at hb; cases hb

theorem barrierPt_dupCommN (fw w : PosHomeo) (dl : Nat) :
    barrierPt (PosHomeo.comp fw w.inv) dl = (barrierPt fw dl).map w.bwd := by
  unfold barrierPt
  by_cases h : 1 ≤ dl
  · simp [h, PosHomeo.comp, PosHomeo.inv]
  · simp [h]

theorem barrierPt_dupCommP (fw w : PosHomeo) (dl : Nat) :
    barrierPt (PosHomeo.comp fw w) dl = (barrierPt fw dl).map w.fwd := by
  unfold barrierPt
  by_cases h : 1 ≤ dl
  · simp [h, PosHomeo.comp]
  · simp [h]

theorem barrierPt_dupLam_zero (fw w : PosHomeo) :
    barrierPt (dupLamFan fw w) 1 = some PosRat.one := by
  unfold barrierPt
  rw [dif_pos (by decide)]
  apply congrArg some
  change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd (oneMinusInvPow2 1 (by decide))) = PosRat.one
  rw [oneMinusInvPow2_one, genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
      liftHomeo_eval_le_one _ (PosRat.le_refl _)]

theorem barrierPt_dupLam_succ (fw w : PosHomeo) (dl : Nat) (hdl : 1 ≤ dl) :
    barrierPt (dupLamFan fw w) (dl + 1) =
    some (PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 dl hdl)))) := by
  unfold barrierPt
  rw [dif_pos (Nat.le_succ_of_le hdl)]
  apply congrArg some
  change (liftHomeo (PosHomeo.comp fw w.inv)).fwd
           (genx.fwd (oneMinusInvPow2 (dl + 1) (Nat.le_succ_of_le hdl))) = _
  rw [genx_eval_le_one (PosRat.le_of_lt (oneMinusInvPow2_lt_one (dl + 1) _)),
      double_oneMinusInvPow2_succ dl hdl, liftHomeo_eval_addNat_one]
  rfl

theorem barrierPt_dupLam_ge_one (fw w : PosHomeo) (dl : Nat) :
    ∃ b : PosRat, barrierPt (dupLamFan fw w) (dl + 1) = some b ∧ PosRat.one ≤ b := by
  cases dl with
  | zero =>
    exact ⟨PosRat.one, barrierPt_dupLam_zero fw w, PosRat.le_refl _⟩
  | succ m =>
    exact ⟨PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 (m + 1) (by omega)))),
           barrierPt_dupLam_succ fw w (m + 1) (by omega),
           PosRat.le_of_lt (PosRat.one_lt_addNat_one _)⟩

/-- **SECTION 1 HEADLINE 1 (`theorem_halfBarrierScreened_iff_le_barrierPt`)**:
    EXACT CLOSED-FORM EQUIVALENCE FOR ALL `base`, ALL `steps`, AND ALL `y : PosRat`:
    The recursive tower predicate `HalfBarrierScreened steps y` holds IF AND ONLY IF
    `y ≤ barrierPt (evalFanTower base steps) (dupLamCount steps)` (`y ≤ f(1 - 1/2^dl)`)! -/
theorem theorem_halfBarrierScreened_iff_le_barrierPt (base : PosHomeo) (steps : List FanStep) :
    ∀ y : PosRat,
      HalfBarrierScreened steps y ↔
      ∃ b : PosRat, barrierPt (evalFanTower base steps) (dupLamCount steps) = some b ∧ y ≤ b := by
  induction steps with
  | nil =>
    intro y
    simp only [HalfBarrierScreened, dupLamCount, barrierPt]
    constructor
    · intro h; exact False.elim h
    · rintro ⟨b, hb, _⟩; simp at hb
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
          refine ⟨b, rfl, ?_⟩
          have := w.mono hle; rwa [w.fwd_bwd] at this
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
          refine ⟨b, rfl, ?_⟩
          have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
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
          · rcases (ih _).mp hrest with ⟨b, hb, _⟩
            rw [hdl] at hb; unfold barrierPt at hb; simp at hb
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
        · rintro ⟨b, hb, hle⟩
          cases hb
          by_cases hy1 : y ≤ PosRat.one
          · exact Or.inl hy1
          · right
            rw [ih]
            refine ⟨(evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1), hbrest, ?_⟩
            have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
            have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
              rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1y]; exact hle
            have := w.mono hsub; rwa [w.fwd_bwd] at this

/-- **SECTION 1 HEADLINE 2 (`theorem_barrierPt_implies_exact_dSep_le_dupLam`)**:
    Whenever `y ≤ b` for `barrierPt fw dl = some b`, we IMMEDIATELY obtain `1 ≤ dl` AND
    an exact stack depth `1 ≤ d ≤ dl` with `HasExactDSepStack (fw.bwd y) d`! -/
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


/-! ============================================================================
    SECTION 2: Concrete S8S10 Operational `OpNet` Machine (ALL 9/9 Core Rules)
               & Operational `OpNetHalfBarrierInv` Preservation Theorems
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

def isFanTag (tg : NodeTag) : Prop :=
  tg = .posTag .dupPos ∨ tg = .negTag .dupNeg

inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  | sock (sid : Nat)
  deriving DecidableEq, Repr

/-- Concrete operational `OpNet` node carrying `id`, `tag`, `origin`, `fanWire`,
    compile-time base shift `baseJ`, and exact `FanStep` tower history `tower`. -/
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

inductive OpPlug where
  | port (ep : PortEndpoint)
  | var  (dbIdx : Nat)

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

/-- Concrete operational `OpNet` stage-1 transition covering ALL 9/9 core S8S10 rules
    (`era`x5, `beta`, `PA`, `LN`, `dup_ann`, `dup_comm`) while maintaining exact `FanStep` towers! -/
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

/-! ### Part 2.1: Core Operational `OpNet` Invariants (ALL 9/9 Rules + NonBeta 8/9 Rules) -/

structure OpNetFreshWF (net : OpNet) : Prop where
  idLt   : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodup  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ net.wires,
    (∀ id sl, e.src = .node id sl → id < net.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < net.nextId)

/-- **BRAND-NEW `ExactRayCocycle` (Refining 58C's `AInfCocycle` to Exact `PosRat` Ray Rigidity!)**:
    Preserved unconditionally across ALL 9/9 core S8S10 rules (BOTH `BF` and `NB`!), ALL schedules,
    and arbitrary multi-`COMM` traces! -/
structure ExactRayCocycle (net : OpNet) where
  phi        : PortEndpoint → Nat
  wireRay    : ∀ e ∈ net.wires, ∀ t : PosRat, PosRat.one ≤ t →
                 e.weight.fwd (PosRat.addNat (phi e.src) t) = PosRat.addNat (phi e.dst) t
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) + 1 ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0) + 1
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanPortLaw : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧
                 phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanPtLt    : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 nd.fanPt < PosRat.addNat (phi (.node nd.id .p0)) PosRat.one

def HasExactRayCocycle (net : OpNet) : Prop := Nonempty (ExactRayCocycle net)

/-- Every `dupPos` (`P`) node has passed through at least one `LN` (`1 ≤ dupLamCount`),
    unconditionally closing `high_dl0 = 0` on ALL `p > q` collisions across ALL 9/9 rules! -/
def PosFanHasDupLam (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl

/-- Exact operational correspondence between `nd.fanWire` and `evalFanTower (x^baseJ) nd.tower`. -/
def FanTowerConsistent (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, isFanTag nd.tag →
    ∀ t : PosRat, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t

/-- Exact operational `NonBeta` (`8/9`-rule) Half-Barrier Invariant! -/
structure OpNetNonBetaHalfBarrierInv (net : OpNet) : Prop where
  expWires   : ∀ e ∈ net.wires, IsExpanding e.weight
  posBetaGe1 : ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos →
                 1 ≤ nd.dl ∧ ∃ b : PosRat, nd.betaPt = some b ∧ PosRat.one ≤ b
  negDl0Le1  : ∀ nd ∈ net.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 →
                 nd.fanPt ≤ PosRat.one

/-- Exact bridge ray-shift property satisfied by BOTH `betaFreeBridge` AND `nativeBetaBridge`! -/
def BridgePreservesRay (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop :=
  ∀ (k : Nat) (w : PosHomeo) (a b : Nat),
    (∀ t : PosRat, PosRat.one ≤ t → w.fwd (PosRat.addNat a t) = PosRat.addNat b t) →
    ∀ t : PosRat, PosRat.one ≤ t →
      (bridgeOf k w).fwd (PosRat.addNat (a + 1) t) = PosRat.addNat b t

theorem betaFreeBridge_preservesRay : BridgePreservesRay (fun _ => betaFreeBridge) := by
  intro _ w a b hw t ht
  change genX.fwd ((liftHomeo w).fwd (PosRat.addNat (a + 1) t)) = PosRat.addNat b t
  have h1 : PosRat.addNat (a + 1) t = PosRat.addNat 1 (PosRat.addNat a t) := by
    rw [PosRat.addNat_add, Nat.add_comm 1 a]
  rw [h1, liftHomeo_eval_addNat_one, hw t ht]
  exact genX_eval_addNat_one (PosRat.le_trans ht (PosRat.le_addNat b t))

theorem nativeBetaBridge_preservesRay : BridgePreservesRay (fun _ => nativeBetaBridge) := by
  intro k w a b hw t ht
  dsimp only; unfold nativeBetaBridge
  by_cases h1 : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos h1]
    change w.fwd (genX.fwd (PosRat.addNat (a + 1) t)) = PosRat.addNat b t
    have hsplit : PosRat.addNat (a + 1) t = PosRat.addNat 1 (PosRat.addNat a t) := by
      rw [PosRat.addNat_add, Nat.add_comm 1 a]
    rw [hsplit, genX_eval_addNat_one (PosRat.le_trans ht (PosRat.le_addNat a t)), hw t ht]
  · rw [if_neg h1]
    exact betaFreeBridge_preservesRay k w a b hw t ht

/-- Predicate stating a step `(uid, vid)` is NOT a `beta` (`lam` vs `app`) redex. -/
def IsNonBetaStep (net : OpNet) (uid vid : Nat) : Prop :=
  ∀ u v : OpNode, findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
    ¬ (u.tag = .posTag .lam ∧ v.tag = .negTag .app)

private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩
    | false =>
      rw [hpx] at h
      obtain ⟨hmem, hpa⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hpa⟩

private theorem contractOneSocketOp_epProp (sid : Nat) (ws : List OpWire) (P : PortEndpoint → Prop)
    (hws : ∀ e ∈ ws, P e.src ∧ P e.dst) :
    ∀ e ∈ contractOneSocketOp sid ws, P e.src ∧ P e.dst := by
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
        · exact ⟨(hws e1 (mem_of_find?_eq_some hinc).1).1, (hws e2 (mem_of_find?_eq_some hout).1).2⟩
        · exact hws e (List.mem_filter.mp hrest).1

private theorem contractOneSocketOp_no_sid (sid : Nat) (ws : List OpWire) :
    ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none =>
    intro e he; have hf := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none =>
      intro e he; have hf := (List.mem_filter.mp he).2
      simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; have hf := (List.mem_filter.mp he).2
        simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop; exact hloop
        · have hf := (List.mem_filter.mp hrest).2
          simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf

private theorem contractOneSocketOp_wireRay (sid : Nat) (ws : List OpWire) (phi : PortEndpoint → Nat)
    (hws : ∀ e ∈ ws, ∀ t : PosRat, PosRat.one ≤ t →
      e.weight.fwd (PosRat.addNat (phi e.src) t) = PosRat.addNat (phi e.dst) t) :
    ∀ e ∈ contractOneSocketOp sid ws, ∀ t : PosRat, PosRat.one ≤ t →
      e.weight.fwd (PosRat.addNat (phi e.src) t) = PosRat.addNat (phi e.dst) t := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he t ht; exact hws e (List.mem_filter.mp he).1 t ht
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he t ht; exact hws e (List.mem_filter.mp he).1 t ht
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he t ht; exact hws e (List.mem_filter.mp he).1 t ht
      · rw [if_neg hloop]; intro e he t ht
        rcases List.mem_cons.mp he with rfl | hrest
        · obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc
          obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout
          have h1d : e1.dst = PortEndpoint.sock sid := beq_iff_eq.mp h1b
          have h2s : e2.src = PortEndpoint.sock sid := beq_iff_eq.mp h2b
          change e2.weight.fwd (e1.weight.fwd (PosRat.addNat (phi e1.src) t)) = PosRat.addNat (phi e2.dst) t
          rw [hws e1 h1m t ht, h1d, ← h2s, hws e2 h2m t ht]
        · exact hws e (List.mem_filter.mp hrest).1 t ht

private theorem contractOneSocketOp_expanding (sid : Nat) (ws : List OpWire)
    (hws : ∀ e ∈ ws, IsExpanding e.weight) :
    ∀ e ∈ contractOneSocketOp sid ws, IsExpanding e.weight := by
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
        · exact isExpanding_comp (hws e1 (mem_of_find?_eq_some hinc).1) (hws e2 (mem_of_find?_eq_some hout).1)
        · exact hws e (List.mem_filter.mp hrest).1

private theorem contractSockets4Op_noSock (ws : List OpWire)
    (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) :
    ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  unfold contractSockets4Op
  intro e he k
  by_cases h3 : k = 3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · by_cases h2 : k = 2
    · subst h2
      exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock 2) (contractOneSocketOp_no_sid 2 _) e he
    · by_cases h1 : k = 1
      · subst h1
        exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock 1)
          (contractOneSocketOp_epProp 2 _ (fun ep => ep ≠ .sock 1) (contractOneSocketOp_no_sid 1 _)) e he
      · by_cases h0 : k = 0
        · subst h0
          exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock 0)
            (contractOneSocketOp_epProp 2 _ (fun ep => ep ≠ .sock 0)
              (contractOneSocketOp_epProp 1 _ (fun ep => ep ≠ .sock 0) (contractOneSocketOp_no_sid 0 _))) e he
        · have hk4 : 4 ≤ k := by omega
          exact contractOneSocketOp_epProp 3 _ (fun ep => ep ≠ .sock k)
            (contractOneSocketOp_epProp 2 _ (fun ep => ep ≠ .sock k)
              (contractOneSocketOp_epProp 1 _ (fun ep => ep ≠ .sock k)
                (contractOneSocketOp_epProp 0 _ (fun ep => ep ≠ .sock k) (fun w hw => hge4 w hw k hk4)))) e he

private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat)
    (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) :
    ∀ e ∈ contractSockets4Op ws,
      (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) := by
  unfold contractSockets4Op
  exact contractOneSocketOp_epProp 3 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound)
    (contractOneSocketOp_epProp 2 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound)
      (contractOneSocketOp_epProp 1 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound)
        (contractOneSocketOp_epProp 0 _ (fun ep => ∀ id sl, ep = .node id sl → id < bound) hws)))

private theorem contractSockets4Op_wireRay (ws : List OpWire) (phi : PortEndpoint → Nat)
    (hws : ∀ e ∈ ws, ∀ t : PosRat, PosRat.one ≤ t →
      e.weight.fwd (PosRat.addNat (phi e.src) t) = PosRat.addNat (phi e.dst) t) :
    ∀ e ∈ contractSockets4Op ws, ∀ t : PosRat, PosRat.one ≤ t →
      e.weight.fwd (PosRat.addNat (phi e.src) t) = PosRat.addNat (phi e.dst) t := by
  unfold contractSockets4Op
  exact contractOneSocketOp_wireRay 3 _ phi
    (contractOneSocketOp_wireRay 2 _ phi
      (contractOneSocketOp_wireRay 1 _ phi
        (contractOneSocketOp_wireRay 0 _ phi hws)))

private theorem contractSockets4Op_expanding (ws : List OpWire)
    (hws : ∀ e ∈ ws, IsExpanding e.weight) :
    ∀ e ∈ contractSockets4Op ws, IsExpanding e.weight := by
  unfold contractSockets4Op
  exact contractOneSocketOp_expanding 3 _
    (contractOneSocketOp_expanding 2 _
      (contractOneSocketOp_expanding 1 _
        (contractOneSocketOp_expanding 0 _ hws)))

def updateRayPhi (phi : PortEndpoint → Nat) (uid vid base : Nat)
    (v0 v1 v2 v3 : PortSlot → Nat) : PortEndpoint → Nat
  | .sock 0 => phi (.node uid .p1)
  | .sock 1 => phi (.node uid .p2)
  | .sock 2 => phi (.node vid .p1)
  | .sock 3 => phi (.node vid .p2)
  | .node id sl =>
    if id = base then v0 sl
    else if id = base + 1 then v1 sl
    else if id = base + 2 then v2 sl
    else if id = base + 3 then v3 sl
    else phi (.node id sl)
  | ep => phi ep

private theorem updateRayPhi_old_node (phi : PortEndpoint → Nat) (uid vid base : Nat)
    (v0 v1 v2 v3 : PortSlot → Nat) {id : Nat} (hlt : id < base) (sl : PortSlot) :
    updateRayPhi phi uid vid base v0 v1 v2 v3 (.node id sl) = phi (.node id sl) := by
  unfold updateRayPhi
  have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem updateRayPhi_detachAux4 (phi : PortEndpoint → Nat) (uid vid base : Nat)
    (v0 v1 v2 v3 : PortSlot → Nat) (ep : PortEndpoint)
    (hnoSock : ∀ k : Nat, ep ≠ .sock k)
    (hlt : ∀ id sl, ep = .node id sl → id < base) :
    updateRayPhi phi uid vid base v0 v1 v2 v3 (detachAux4 uid vid ep) = phi ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0]; rw [beq_iff_eq.mp h0]; rfl
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1]; rw [beq_iff_eq.mp h1]; rfl
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2]; rw [beq_iff_eq.mp h2]; rfl
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3]; rw [beq_iff_eq.mp h3]; rfl
        · rw [if_neg h3]
          cases ep with
          | root => rfl
          | sock sid => exact False.elim (hnoSock sid rfl)
          | node id sl => exact updateRayPhi_old_node phi uid vid base v0 v1 v2 v3 (hlt id sl rfl) sl

private theorem baseWires_fresh_and_ray (net : OpNet) (hW : OpNetFreshWF net) (C : ExactRayCocycle net)
    (uid vid : Nat) (v0 v1 v2 v3 : PortSlot → Nat) (extra : Nat) :
    let phi' := updateRayPhi C.phi uid vid net.nextId v0 v1 v2 v3
    let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    (∀ e ∈ bw, ∀ t : PosRat, PosRat.one ≤ t →
      e.weight.fwd (PosRat.addNat (phi' e.src) t) = PosRat.addNat (phi' e.dst) t) ∧
    (∀ e ∈ bw, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
    (∀ e ∈ bw, (∀ id sl, e.src = .node id sl → id < net.nextId + extra) ∧
               (∀ id sl, e.dst = .node id sl → id < net.nextId + extra)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e he t ht
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0
    have hlt := hW.wireLt e0 he0
    dsimp only
    rw [updateRayPhi_detachAux4 C.phi uid vid net.nextId v0 v1 v2 v3 e0.src (fun k => (hns k).1) hlt.1,
        updateRayPhi_detachAux4 C.phi uid vid net.nextId v0 v1 v2 v3 e0.dst (fun k => (hns k).2) hlt.2]
    exact C.wireRay e0 he0 t ht
  · intro e he k hk
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0 k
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
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hlt := hW.wireLt e0 he0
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

private theorem baseNodes_nodup_lt (net : OpNet) (hW : OpNetFreshWF net) (uid vid extra : Nat) :
    let bn := removeOpNodes uid vid net.nodes
    (∀ nd ∈ bn, nd.id < net.nextId) ∧
    (∀ nd ∈ bn, nd.id < net.nextId + extra) ∧
    (∀ u ∈ bn, ∀ v ∈ bn, u.id = v.id → u = v) := by
  dsimp only
  refine ⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
          fun nd h => by have := hW.idLt nd (List.mem_filter.mp h).1; omega,
          fun u hu v hv heq => hW.nodup u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 heq⟩

private theorem baseWires_expanding (net : OpNet) (hE : ∀ e ∈ net.wires, IsExpanding e.weight) (uid vid : Nat) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), IsExpanding e.weight := by
  intro e he
  rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  exact hE e0 (List.mem_filter.mp he0f).1

/-- Helper: preserve `OpNetFreshWF`, `HasExactRayCocycle`, `PosFanHasDupLam`, `FanTowerConsistent`
    across `stepOpNet` for ALL 9/9 core S8S10 rules! -/
theorem theorem_stepOpNet_all9_preserves_invariants
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgePreservesRay bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hC : HasExactRayCocycle net)
    (hP : PosFanHasDupLam net) (hT : FanTowerConsistent net) (uid vid : Nat) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ HasExactRayCocycle net' ∧ PosFanHasDupLam net' ∧ FanTowerConsistent net' := by
  rcases hC with ⟨C⟩
  have hfallback :
      let n' := { net with wires := contractSockets4Op net.wires }
      OpNetFreshWF n' ∧ HasExactRayCocycle n' ∧ PosFanHasDupLam n' ∧ FanTowerConsistent n' :=
    ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
      contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
     ⟨⟨C.phi, contractSockets4Op_wireRay net.wires C.phi C.wireRay,
       C.lamLaw, C.appLaw, C.fanPortLaw, C.fanPtLt⟩⟩,
     hP, hT⟩
  unfold stepOpNet stepOpStage1
  cases hfu : findOpNode net.nodes uid with
  | none => exact hfallback
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none => exact hfallback
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hfallback
      | some em =>
        dsimp only
        obtain ⟨hu, hub⟩ := mem_of_find?_eq_some hfu
        obtain ⟨hv, hvb⟩ := mem_of_find?_eq_some hfv
        obtain ⟨hem, hemb⟩ := mem_of_find?_eq_some hfm
        have huid : u.id = uid := beq_iff_eq.mp hub
        have hvid : v.id = vid := beq_iff_eq.mp hvb
        have hemb' := Bool.and_eq_true_iff.mp hemb
        have hems : em.src = .node uid .p0 := beq_iff_eq.mp hemb'.1
        have hemd : em.dst = .node vid .p0 := beq_iff_eq.mp hemb'.2
        have hemRay : ∀ t : PosRat, PosRat.one ≤ t →
            em.weight.fwd (PosRat.addNat (C.phi (.node uid .p0)) t) =
            PosRat.addNat (C.phi (.node vid .p0)) t := by
          intro t ht; have h := C.wireRay em hem t ht; rwa [hems, hemd] at h
        have hold_laws : ∀ (v0 v1 v2 v3 : PortSlot → Nat),
            let phi' := updateRayPhi C.phi uid vid net.nextId v0 v1 v2 v3
            let bn := removeOpNodes uid vid net.nodes
            (∀ nd ∈ bn, nd.tag = .posTag .lam → phi' (.node nd.id .p1) = phi' (.node nd.id .p0) + 1 ∧ phi' (.node nd.id .p2) = phi' (.node nd.id .p0) + 1) ∧
            (∀ nd ∈ bn, nd.tag = .negTag .app → phi' (.node nd.id .p1) = phi' (.node nd.id .p0) ∧ phi' (.node nd.id .p2) = phi' (.node nd.id .p0)) ∧
            (∀ nd ∈ bn, isFanTag nd.tag → phi' (.node nd.id .p1) = phi' (.node nd.id .p0) ∧ phi' (.node nd.id .p2) = phi' (.node nd.id .p0)) ∧
            (∀ nd ∈ bn, isFanTag nd.tag → nd.fanPt < PosRat.addNat (phi' (.node nd.id .p0)) PosRat.one) := by
          intro v0 v1 v2 v3; dsimp only
          have hlt := (baseNodes_nodup_lt net hW uid vid 0).1
          refine ⟨fun nd h ht => ?_, fun nd h ht => ?_, fun nd h ht => ?_, fun nd h ht => ?_⟩
          · rw [updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h), updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h),
                updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.lamLaw nd (List.mem_filter.mp h).1 ht
          · rw [updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h), updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h),
                updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.appLaw nd (List.mem_filter.mp h).1 ht
          · rw [updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h), updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h),
                updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.fanPortLaw nd (List.mem_filter.mp h).1 ht
          · rw [updateRayPhi_old_node _ _ _ _ _ _ _ _ (hlt nd h)]
            exact C.fanPtLt nd (List.mem_filter.mp h).1 ht
        have hbn_P : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl :=
          fun nd h ht => hP nd (List.mem_filter.mp h).1 ht
        have hbn_T : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag →
            ∀ t, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t :=
          fun nd h ht => hT nd (List.mem_filter.mp h).1 ht
        -- Helper for 2-new-era-node rules (`eraPos-app`, `eraPos-dupNeg`, `lam-eraNeg`, `dupPos-eraNeg`):
        have hera2 : ∀ (tg1 tg2 : NodeTag) (hne1 : tg1 ≠ .posTag .lam ∧ tg1 ≠ .negTag .app ∧ ¬ isFanTag tg1)
            (hne2 : tg2 ≠ .posTag .lam ∧ tg2 ≠ .negTag .app ∧ ¬ isFanTag tg2)
            (v0 v1 : PortSlot → Nat) (w1 w2 : OpWire),
            let phi' := updateRayPhi C.phi uid vid net.nextId v0 v1 (fun _ => 0) (fun _ => 0)
            let bn := removeOpNodes uid vid net.nodes
            let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
            let ns := ⟨net.nextId, tg1, 0, PosHomeo.id, 0, []⟩ ::
                      ⟨net.nextId + 1, tg2, 0, PosHomeo.id, 0, []⟩ :: bn
            let ws := w1 :: w2 :: bw
            (∀ e ∈ [w1, w2], ∀ t, PosRat.one ≤ t → e.weight.fwd (PosRat.addNat (phi' e.src) t) = PosRat.addNat (phi' e.dst) t) →
            (∀ e ∈ [w1, w2], ∀ k, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) →
            (∀ e ∈ [w1, w2], (∀ id sl, e.src = .node id sl → id < net.nextId + 2) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 2)) →
            let n' : OpNet := ⟨ns, contractSockets4Op ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩
            OpNetFreshWF n' ∧ HasExactRayCocycle n' ∧ PosFanHasDupLam n' ∧ FanTowerConsistent n' := by
          intro tg1 tg2 hne1 hne2 v0 v1 w1 w2 phi' bn bw ns ws hwr hwsock hwlt
          have hbn := baseNodes_nodup_lt net hW uid vid 2
          have hbw := baseWires_fresh_and_ray net hW C uid vid v0 v1 (fun _ => 0) (fun _ => 0) 2
          have hol := hold_laws v0 v1 (fun _ => 0) (fun _ => 0)
          refine ⟨⟨?_, ?_, contractSockets4Op_noSock ws ?_, contractSockets4Op_wireLt ws (net.nextId + 2) ?_⟩,
                  ⟨⟨phi', contractSockets4Op_wireRay ws phi' ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
          · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
            · dsimp only; omega
            · rcases List.mem_cons.mp h1 with rfl | h2
              · dsimp only; omega
              · exact hbn.2.1 nd h2
          · intro a ha b hb heq
            rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
            · rfl
            · rcases List.mem_cons.mp hb1 with rfl | hb2
              · dsimp only at heq; exfalso; omega
              · have := hbn.1 b hb2; dsimp only at heq; exfalso; omega
            · rcases List.mem_cons.mp ha1 with rfl | ha2
              · dsimp only at heq; exfalso; omega
              · have := hbn.1 a ha2; dsimp only at heq; exfalso; omega
            · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
              · rfl
              · have := hbn.1 b hb2; dsimp only at heq; exfalso; omega
              · have := hbn.1 a ha2; dsimp only at heq; exfalso; omega
              · exact hbn.2.2 a ha2 b hb2 heq
          · intro e he k hk
            rcases List.mem_cons.mp he with rfl | h1
            · exact hwsock _ List.mem_cons_self k hk
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hwsock _ (List.mem_cons_of_mem _ List.mem_cons_self) k hk
              · exact hbw.2.1 e h2 k hk
          · intro e he
            rcases List.mem_cons.mp he with rfl | h1
            · exact hwlt _ List.mem_cons_self
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hwlt _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact hbw.2.2 e h2
          · intro e he t ht
            rcases List.mem_cons.mp he with rfl | h1
            · exact hwr _ List.mem_cons_self t ht
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hwr _ (List.mem_cons_of_mem _ List.mem_cons_self) t ht
              · exact hbw.1 e h2 t ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hne1.1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hne2.1 ht)
              · exact hol.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hne1.2.1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hne2.2.1 ht)
              · exact hol.2.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hne1.2.2 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hne2.2.2 ht)
              · exact hol.2.2.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hne1.2.2 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hne2.2.2 ht)
              · exact hol.2.2.2 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hne1.2.2 (Or.inl ht))
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hne2.2.2 (Or.inl ht))
              · exact hbn_P nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hne1.2.2 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hne2.2.2 ht)
              · exact hbn_T nd h2 ht
        have he1_neq : NodeTag.negTag .eraNeg ≠ .posTag .lam ∧ NodeTag.negTag .eraNeg ≠ .negTag .app ∧ ¬ isFanTag (.negTag .eraNeg) :=
          ⟨by decide, by decide, fun h => by rcases h with h | h <;> cases h⟩
        have he2_neq : NodeTag.posTag .eraPos ≠ .posTag .lam ∧ NodeTag.posTag .eraPos ≠ .negTag .app ∧ ¬ isFanTag (.posTag .eraPos) :=
          ⟨by decide, by decide, fun h => by rcases h with h | h <;> cases h⟩
        cases hut : u.tag with
        | negTag _ => exact hfallback
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hfallback
          | negTag nt =>
            cases pt with
            | lapp => exact hfallback
            | nfrcPos => exact hfallback
            | eraPos =>
              cases nt with
              | frc => exact hfallback
              | nfrcNeg => exact hfallback
              | eraNeg =>
                dsimp only
                have hbn := baseNodes_nodup_lt net hW uid vid 0
                have hbw := baseWires_fresh_and_ray net hW C uid vid (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
                have hol := hold_laws (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
                exact ⟨⟨hbn.1, hbn.2.2, contractSockets4Op_noSock _ hbw.2.1, contractSockets4Op_wireLt _ _ hbw.2.2⟩,
                       ⟨⟨_, contractSockets4Op_wireRay _ _ hbw.1, hol.1, hol.2.1, hol.2.2.1, hol.2.2.2⟩⟩, hbn_P, hbn_T⟩
              | app =>
                dsimp only
                exact hera2 (.negTag .eraNeg) (.posTag .eraPos) he1_neq he2_neq
                  (fun _ => C.phi (.node vid .p1)) (fun _ => C.phi (.node vid .p2))
                  ⟨.sock 2, .node net.nextId .p0, PosHomeo.id⟩
                  ⟨.node (net.nextId + 1) .p0, .sock 3, PosHomeo.id⟩
                  (by intro e he t _; rcases List.mem_cons.mp he with rfl | h1
                      · simp only [updateRayPhi, PosHomeo.id, ↓reduceIte]
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · simp only [updateRayPhi, PosHomeo.id, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]
                        · cases h2)
                  (by intro e he k hk; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                        · cases h2)
                  (by intro e he; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨(fun _ _ h => nomatch h), fun id sl h => by cases h; omega⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨fun id sl h => by cases h; omega, fun _ _ h => by cases h⟩
                        · cases h2)
              | dupNeg =>
                dsimp only
                exact hera2 (.posTag .eraPos) (.posTag .eraPos) he2_neq he2_neq
                  (fun _ => C.phi (.node vid .p1)) (fun _ => C.phi (.node vid .p2))
                  ⟨.node net.nextId .p0, .sock 2, PosHomeo.id⟩
                  ⟨.node (net.nextId + 1) .p0, .sock 3, PosHomeo.id⟩
                  (by intro e he t _; rcases List.mem_cons.mp he with rfl | h1
                      · simp only [updateRayPhi, PosHomeo.id, ↓reduceIte]
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · simp only [updateRayPhi, PosHomeo.id, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]
                        · cases h2)
                  (by intro e he k hk; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                        · cases h2)
                  (by intro e he; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨fun id sl h => by cases h; omega, fun _ _ h => by cases h⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨fun id sl h => by cases h; omega, fun _ _ h => by cases h⟩
                        · cases h2)
            | lam =>
              cases nt with
              | frc => exact hfallback
              | nfrcNeg => exact hfallback
              | eraNeg =>
                dsimp only
                exact hera2 (.posTag .eraPos) (.negTag .eraNeg) he2_neq he1_neq
                  (fun _ => C.phi (.node uid .p1)) (fun _ => C.phi (.node uid .p2))
                  ⟨.node net.nextId .p0, .sock 0, PosHomeo.id⟩
                  ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩
                  (by intro e he t _; rcases List.mem_cons.mp he with rfl | h1
                      · simp only [updateRayPhi, PosHomeo.id, ↓reduceIte]
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · simp only [updateRayPhi, PosHomeo.id, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]
                        · cases h2)
                  (by intro e he k hk; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                        · cases h2)
                  (by intro e he; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨fun id sl h => by cases h; omega, fun _ _ h => by cases h⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨(fun _ _ h => nomatch h), fun id sl h => by cases h; omega⟩
                        · cases h2)
              | app =>
                dsimp only
                have hbn := baseNodes_nodup_lt net hW uid vid 0
                have hbw := baseWires_fresh_and_ray net hW C uid vid (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
                have hol := hold_laws (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
                have hlam := C.lamLaw u hu hut; rw [huid] at hlam
                have happ := C.appLaw v hv hvt; rw [hvid] at happ
                have hB := hBr net.eventClock em.weight (C.phi (.node uid .p0)) (C.phi (.node vid .p0)) hemRay
                let B := bridgeOf net.eventClock em.weight
                let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ ::
                          remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
                refine ⟨⟨hbn.1, hbn.2.2, contractSockets4Op_noSock ws ?_, contractSockets4Op_wireLt ws net.nextId ?_⟩,
                        ⟨⟨_, contractSockets4Op_wireRay ws _ ?_, hol.1, hol.2.1, hol.2.2.1, hol.2.2.2⟩⟩, hbn_P, hbn_T⟩
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨by intro h; cases h; omega, by intro h; cases h; omega⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨by intro h; cases h; omega, by intro h; cases h; omega⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h⟩
                    · exact hbw.2.2 e h2
                · intro e he t ht
                  rcases List.mem_cons.mp he with rfl | h1
                  · change B.bwd (PosRat.addNat (C.phi (.node vid .p1)) t) = PosRat.addNat (C.phi (.node uid .p1)) t
                    rw [happ.1, hlam.1, ← hB t ht, B.bwd_fwd]
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · change B.fwd (PosRat.addNat (C.phi (.node uid .p2)) t) = PosRat.addNat (C.phi (.node vid .p2)) t
                      rw [hlam.2, happ.2]; exact hB t ht
                    · exact hbw.1 e h2 t ht
              | dupNeg =>
                dsimp only
                let w := em.weight
                let wNew := dupLamFan v.fanWire w
                let tNew := FanStep.dupLam w :: v.tower
                let pL := C.phi (.node uid .p0)
                let vL : PortSlot → Nat := fun sl => match sl with | .p0 => pL | .p1 => pL + 1 | .p2 => pL + 1
                let vF : PortSlot → Nat := fun _ => pL + 1
                let phi' := updateRayPhi C.phi uid vid net.nextId vL vL vF vF
                have hbn := baseNodes_nodup_lt net hW uid vid 4
                have hbw := baseWires_fresh_and_ray net hW C uid vid vL vL vF vF 4
                have hol := hold_laws vL vL vF vF
                have hlam := C.lamLaw u hu hut; rw [huid] at hlam
                have hfan := C.fanPortLaw v hv (Or.inr hvt); rw [hvid] at hfan
                have hvlt : v.fanPt < PosRat.addNat (C.phi (.node vid .p0)) PosRat.one := by
                  have h := C.fanPtLt v hv (Or.inr hvt); rwa [hvid] at h
                have hwNew_lt : wNew.fwd PosRat.one < PosRat.addNat (pL + 1) PosRat.one := by
                  have hwb : w.bwd v.fanPt < PosRat.addNat pL PosRat.one := by
                    have h1 := hemRay PosRat.one (PosRat.le_refl _)
                    rw [← h1] at hvlt
                    have h2 := w.bwd_strictMono hvlt; rwa [w.bwd_fwd] at h2
                  change (liftHomeo (PosHomeo.comp v.fanWire w.inv)).fwd (genx.fwd PosRat.one) < _
                  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one,
                      liftHomeo_eval_addNat_one]
                  have hadd : PosRat.addNat (pL + 1) PosRat.one = PosRat.addNat 1 (PosRat.addNat pL PosRat.one) := by
                    rw [PosRat.addNat_add, Nat.add_comm 1 pL]
                  rw [hadd]
                  exact (PosRat.addNat_lt_addNat 1).mpr hwb
                have htNew : ∀ t : PosRat, wNew.fwd t = (evalFanTower (iterateHomeo genx v.baseJ) tNew).fwd t := by
                  intro t
                  have hvT := hT v hv (Or.inr hvt)
                  change (liftHomeo (PosHomeo.comp v.fanWire w.inv)).fwd (genx.fwd t) =
                         (liftHomeo (PosHomeo.comp (evalFanTower (iterateHomeo genx v.baseJ) v.tower) w.inv)).fwd (genx.fwd t)
                  by_cases h1 : genx.fwd t ≤ PosRat.one
                  · rw [liftHomeo_eval_le_one _ h1, liftHomeo_eval_le_one _ h1]
                  · have hgt : PosRat.one < genx.fwd t := PosRat.lt_iff_not_le.mpr h1
                    rw [liftHomeo_eval_gt_one _ hgt, liftHomeo_eval_gt_one _ hgt]
                    change PosRat.addNat 1 (w.bwd (v.fanWire.fwd _)) = PosRat.addNat 1 (w.bwd ((evalFanTower _ _).fwd _))
                    rw [hvT]
                let ns :=
                  ⟨net.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
                  ⟨net.nextId + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
                  ⟨net.nextId + 2, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
                  ⟨net.nextId + 3, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes
                let ws :=
                  ⟨.node net.nextId .p0, .sock 2, w⟩ :: ⟨.node (net.nextId + 1) .p0, .sock 3, w⟩ ::
                  ⟨.node (net.nextId + 2) .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node (net.nextId + 3) .p0, PosHomeo.id⟩ ::
                  ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, PosHomeo.id⟩ ::
                  ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, PosHomeo.id⟩ ::
                  ⟨.node (net.nextId + 3) .p1, .node net.nextId .p2, PosHomeo.id⟩ ::
                  ⟨.node (net.nextId + 3) .p2, .node (net.nextId + 1) .p2, PosHomeo.id⟩ ::
                  remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock ws ?_, contractSockets4Op_wireLt ws (net.nextId + 4) ?_⟩,
                        ⟨⟨phi', contractSockets4Op_wireRay ws phi' ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
                · intro nd hnd
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · dsimp only; omega
                        · exact hbn.2.1 nd h4
                · intro a ha b hb heq
                  have hmem : ∀ x ∈ ns, (x.id < net.nextId ∧ x ∈ removeOpNodes uid vid net.nodes) ∨
                      x = ⟨net.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
                      x = ⟨net.nextId + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
                      x = ⟨net.nextId + 2, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ∨
                      x = ⟨net.nextId + 3, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ := by
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | h1
                    · exact Or.inr (Or.inl rfl)
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                          · exact Or.inl ⟨hbn.1 x h4, h4⟩
                  rcases hmem a ha with ⟨haL, haM⟩ | rfl | rfl | rfl | rfl <;>
                  rcases hmem b hb with ⟨hbL, hbM⟩ | rfl | rfl | rfl | rfl <;>
                  first | rfl | (exact hbn.2.2 a haM b hbM heq) | (dsimp only at heq; exfalso; omega)
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                                · exact hbw.2.1 e h8 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h; omega⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                                · exact hbw.2.2 e h8
                · intro e he t ht
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [phi', updateRayPhi, vL, ↓reduceIte, hfan.1, pL]; exact hemRay t ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [phi', updateRayPhi, vL, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte, hfan.2, pL]
                      exact hemRay t ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [phi', updateRayPhi, PosHomeo.id, vF, show net.nextId + 2 ≠ net.nextId by omega,
                                   show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte, hlam.1, pL]
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [phi', updateRayPhi, PosHomeo.id, vF, show net.nextId + 3 ≠ net.nextId by omega,
                                     show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega,
                                     ↓reduceIte, hlam.2, pL]
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · simp only [phi', updateRayPhi, PosHomeo.id, vL, vF, show net.nextId + 2 ≠ net.nextId by omega,
                                       show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · simp only [phi', updateRayPhi, PosHomeo.id, vL, vF, show net.nextId + 1 ≠ net.nextId by omega,
                                         show net.nextId + 2 ≠ net.nextId by omega, show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · simp only [phi', updateRayPhi, PosHomeo.id, vL, vF, show net.nextId + 3 ≠ net.nextId by omega,
                                           show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · simp only [phi', updateRayPhi, PosHomeo.id, vL, vF, show net.nextId + 1 ≠ net.nextId by omega,
                                             show net.nextId + 3 ≠ net.nextId by omega, show net.nextId + 3 ≠ net.nextId + 1 by omega,
                                             show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                                · exact hbw.1 e h8 t ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · simp only [phi', updateRayPhi, vL, ↓reduceIte]; exact ⟨trivial, trivial⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [phi', updateRayPhi, vL, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]; exact ⟨trivial, trivial⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [phi', updateRayPhi, vF, show net.nextId + 2 ≠ net.nextId by omega,
                                   show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]; exact ⟨trivial, trivial⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [phi', updateRayPhi, vF, show net.nextId + 3 ≠ net.nextId by omega,
                                     show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega,
                                     ↓reduceIte]; exact ⟨trivial, trivial⟩
                        · exact hol.2.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [OpNode.fanPt, phi', updateRayPhi, vF, show net.nextId + 2 ≠ net.nextId by omega,
                                   show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                        exact hwNew_lt
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [OpNode.fanPt, phi', updateRayPhi, vF, show net.nextId + 3 ≠ net.nextId by omega,
                                     show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                          exact hwNew_lt
                        · exact hol.2.2.2 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · change 1 ≤ dupLamCount v.tower + 1; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hbn_P nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact htNew
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact htNew
                        · exact hbn_T nd h4 ht
            | dupPos =>
              cases nt with
              | frc => exact hfallback
              | nfrcNeg => exact hfallback
              | eraNeg =>
                dsimp only
                exact hera2 (.negTag .eraNeg) (.negTag .eraNeg) he1_neq he1_neq
                  (fun _ => C.phi (.node uid .p1)) (fun _ => C.phi (.node uid .p2))
                  ⟨.sock 0, .node net.nextId .p0, PosHomeo.id⟩
                  ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩
                  (by intro e he t _; rcases List.mem_cons.mp he with rfl | h1
                      · simp only [updateRayPhi, PosHomeo.id, ↓reduceIte]
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · simp only [updateRayPhi, PosHomeo.id, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]
                        · cases h2)
                  (by intro e he k hk; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                        · cases h2)
                  (by intro e he; rcases List.mem_cons.mp he with rfl | h1
                      · exact ⟨(fun _ _ h => nomatch h), fun id sl h => by cases h; omega⟩
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact ⟨(fun _ _ h => nomatch h), fun id sl h => by cases h; omega⟩
                        · cases h2)
              | app =>
                dsimp only
                let w := em.weight
                let wNew := PosHomeo.comp u.fanWire w
                let tNew := FanStep.dupCommP w :: u.tower
                let pA := C.phi (.node vid .p0)
                let vA : PortSlot → Nat := fun _ => pA
                let phi' := updateRayPhi C.phi uid vid net.nextId vA vA vA vA
                have hbn := baseNodes_nodup_lt net hW uid vid 4
                have hbw := baseWires_fresh_and_ray net hW C uid vid vA vA vA vA 4
                have hol := hold_laws vA vA vA vA
                have hfan := C.fanPortLaw u hu (Or.inl hut); rw [huid] at hfan
                have happ := C.appLaw v hv hvt; rw [hvid] at happ
                have hult : u.fanPt < PosRat.addNat (C.phi (.node uid .p0)) PosRat.one := by
                  have h := C.fanPtLt u hu (Or.inl hut); rwa [huid] at h
                have hwNew_lt : wNew.fwd PosRat.one < PosRat.addNat pA PosRat.one := by
                  change w.fwd u.fanPt < PosRat.addNat pA PosRat.one
                  rw [← hemRay PosRat.one (PosRat.le_refl _)]
                  exact w.strictMono hult
                have htNew : ∀ t : PosRat, wNew.fwd t = (evalFanTower (iterateHomeo genx u.baseJ) tNew).fwd t := by
                  intro t; change w.fwd (u.fanWire.fwd t) = w.fwd ((evalFanTower _ _).fwd t)
                  rw [hT u hu (Or.inl hut) t]
                have huP : 1 ≤ u.dl := hP u hu hut
                let ns :=
                  ⟨net.nextId, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
                  ⟨net.nextId + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
                  ⟨net.nextId + 2, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ::
                  ⟨net.nextId + 3, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes
                let ws :=
                  ⟨.sock 0, .node net.nextId .p0, w⟩ :: ⟨.sock 1, .node (net.nextId + 1) .p0, w⟩ ::
                  ⟨.sock 2, .node (net.nextId + 2) .p0, PosHomeo.id⟩ :: ⟨.node (net.nextId + 3) .p0, .sock 3, PosHomeo.id⟩ ::
                  ⟨.node (net.nextId + 2) .p1, .node net.nextId .p1, PosHomeo.id⟩ ::
                  ⟨.node (net.nextId + 2) .p2, .node (net.nextId + 1) .p1, PosHomeo.id⟩ ::
                  ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, PosHomeo.id⟩ ::
                  ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, PosHomeo.id⟩ ::
                  remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
                refine ⟨⟨?_, ?_, contractSockets4Op_noSock ws ?_, contractSockets4Op_wireLt ws (net.nextId + 4) ?_⟩,
                        ⟨⟨phi', contractSockets4Op_wireRay ws phi' ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
                · intro nd hnd
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · dsimp only; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · dsimp only; omega
                        · exact hbn.2.1 nd h4
                · intro a ha b hb heq
                  have hmem : ∀ x ∈ ns, (x.id < net.nextId ∧ x ∈ removeOpNodes uid vid net.nodes) ∨
                      x = ⟨net.nextId, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
                      x = ⟨net.nextId + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
                      x = ⟨net.nextId + 2, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ∨
                      x = ⟨net.nextId + 3, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ := by
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | h1
                    · exact Or.inr (Or.inl rfl)
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                          · exact Or.inl ⟨hbn.1 x h4, h4⟩
                  rcases hmem a ha with ⟨haL, haM⟩ | rfl | rfl | rfl | rfl <;>
                  rcases hmem b hb with ⟨hbL, hbM⟩ | rfl | rfl | rfl | rfl <;>
                  first | rfl | (exact hbn.2.2 a haM b hbM heq) | (dsimp only at heq; exfalso; omega)
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                                · exact hbw.2.1 e h8 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h; omega⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h; omega⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h; omega⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h⟩
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                                · exact hbw.2.2 e h8
                · intro e he t ht
                  rcases List.mem_cons.mp he with rfl | h1
                  · simp only [phi', updateRayPhi, vA, ↓reduceIte, hfan.1, pA]; exact hemRay t ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [phi', updateRayPhi, vA, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte, hfan.2, pA]
                      exact hemRay t ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [phi', updateRayPhi, PosHomeo.id, vA, show net.nextId + 2 ≠ net.nextId by omega,
                                   show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte, happ.1, pA]
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [phi', updateRayPhi, PosHomeo.id, vA, show net.nextId + 3 ≠ net.nextId by omega,
                                     show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega,
                                     ↓reduceIte, happ.2, pA]
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · simp only [phi', updateRayPhi, PosHomeo.id, vA, show net.nextId + 2 ≠ net.nextId by omega,
                                       show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · simp only [phi', updateRayPhi, PosHomeo.id, vA, show net.nextId + 1 ≠ net.nextId by omega,
                                         show net.nextId + 2 ≠ net.nextId by omega, show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · simp only [phi', updateRayPhi, PosHomeo.id, vA, show net.nextId + 3 ≠ net.nextId by omega,
                                           show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · simp only [phi', updateRayPhi, PosHomeo.id, vA, show net.nextId + 1 ≠ net.nextId by omega,
                                             show net.nextId + 3 ≠ net.nextId by omega, show net.nextId + 3 ≠ net.nextId + 1 by omega,
                                             show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                                · exact hbw.1 e h8 t ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · simp only [phi', updateRayPhi, vA, ↓reduceIte]; exact ⟨trivial, trivial⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp only [phi', updateRayPhi, vA, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]; exact ⟨trivial, trivial⟩
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hol.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [phi', updateRayPhi, vA, show net.nextId + 2 ≠ net.nextId by omega,
                                   show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]; exact ⟨trivial, trivial⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [phi', updateRayPhi, vA, show net.nextId + 3 ≠ net.nextId by omega,
                                     show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega,
                                     ↓reduceIte]; exact ⟨trivial, trivial⟩
                        · exact hol.2.2.1 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · simp only [OpNode.fanPt, phi', updateRayPhi, vA, show net.nextId + 2 ≠ net.nextId by omega,
                                   show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                        exact hwNew_lt
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · simp only [OpNode.fanPt, phi', updateRayPhi, vA, show net.nextId + 3 ≠ net.nextId by omega,
                                     show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                          exact hwNew_lt
                        · exact hol.2.2.2 nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact huP
                        · exact hbn_P nd h4 ht
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · rcases ht with h | h <;> cases h
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rcases ht with h | h <;> cases h
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact htNew
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact htNew
                        · exact hbn_T nd h4 ht
              | dupNeg =>
                dsimp only
                let w := em.weight
                have hfanU := C.fanPortLaw u hu (Or.inl hut); rw [huid] at hfanU
                have hfanV := C.fanPortLaw v hv (Or.inr hvt); rw [hvid] at hfanV
                by_cases hann : w.fwd u.fanPt = v.fanPt
                · rw [if_pos hann]; dsimp only
                  have hbn := baseNodes_nodup_lt net hW uid vid 0
                  have hbw := baseWires_fresh_and_ray net hW C uid vid (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
                  have hol := hold_laws (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
                  let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ ::
                            remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
                  refine ⟨⟨hbn.1, hbn.2.2, contractSockets4Op_noSock ws ?_, contractSockets4Op_wireLt ws net.nextId ?_⟩,
                          ⟨⟨_, contractSockets4Op_wireRay ws _ ?_, hol.1, hol.2.1, hol.2.2.1, hol.2.2.2⟩⟩, hbn_P, hbn_T⟩
                  · intro e he k hk
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨by intro h; cases h; omega, by intro h; cases h; omega⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨by intro h; cases h; omega, by intro h; cases h; omega⟩
                      · exact hbw.2.1 e h2 k hk
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h⟩
                      · exact hbw.2.2 e h2
                  · intro e he t ht
                    rcases List.mem_cons.mp he with rfl | h1
                    · change w.fwd (PosRat.addNat (C.phi (.node uid .p1)) t) = PosRat.addNat (C.phi (.node vid .p1)) t
                      rw [hfanU.1, hfanV.1]; exact hemRay t ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · change w.fwd (PosRat.addNat (C.phi (.node uid .p2)) t) = PosRat.addNat (C.phi (.node vid .p2)) t
                        rw [hfanU.2, hfanV.2]; exact hemRay t ht
                      · exact hbw.1 e h2 t ht
                · rw [if_neg hann]; dsimp only
                  let wN := PosHomeo.comp v.fanWire w.inv
                  let wP := PosHomeo.comp u.fanWire w
                  let tN := FanStep.dupCommN w :: v.tower
                  let tP := FanStep.dupCommP w :: u.tower
                  let pU := C.phi (.node uid .p0)
                  let pV := C.phi (.node vid .p0)
                  let vU : PortSlot → Nat := fun _ => pU
                  let vV : PortSlot → Nat := fun _ => pV
                  let phi' := updateRayPhi C.phi uid vid net.nextId vU vU vV vV
                  have hbn := baseNodes_nodup_lt net hW uid vid 4
                  have hbw := baseWires_fresh_and_ray net hW C uid vid vU vU vV vV 4
                  have hol := hold_laws vU vU vV vV
                  have hult : u.fanPt < PosRat.addNat pU PosRat.one := by
                    have h := C.fanPtLt u hu (Or.inl hut); rwa [huid] at h
                  have hvlt : v.fanPt < PosRat.addNat pV PosRat.one := by
                    have h := C.fanPtLt v hv (Or.inr hvt); rwa [hvid] at h
                  have hwN_lt : wN.fwd PosRat.one < PosRat.addNat pU PosRat.one := by
                    change w.bwd v.fanPt < PosRat.addNat pU PosRat.one
                    rw [← hemRay PosRat.one (PosRat.le_refl _)] at hvlt
                    have h := w.bwd_strictMono hvlt; rwa [w.bwd_fwd] at h
                  have hwP_lt : wP.fwd PosRat.one < PosRat.addNat pV PosRat.one := by
                    change w.fwd u.fanPt < PosRat.addNat pV PosRat.one
                    rw [← hemRay PosRat.one (PosRat.le_refl _)]
                    exact w.strictMono hult
                  have htN : ∀ t : PosRat, wN.fwd t = (evalFanTower (iterateHomeo genx v.baseJ) tN).fwd t := by
                    intro t; change w.bwd (v.fanWire.fwd t) = w.bwd ((evalFanTower _ _).fwd t)
                    rw [hT v hv (Or.inr hvt) t]
                  have htP : ∀ t : PosRat, wP.fwd t = (evalFanTower (iterateHomeo genx u.baseJ) tP).fwd t := by
                    intro t; change w.fwd (u.fanWire.fwd t) = w.fwd ((evalFanTower _ _).fwd t)
                    rw [hT u hu (Or.inl hut) t]
                  have huP : 1 ≤ u.dl := hP u hu hut
                  let ns :=
                    ⟨net.nextId, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
                    ⟨net.nextId + 1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
                    ⟨net.nextId + 2, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ::
                    ⟨net.nextId + 3, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: removeOpNodes uid vid net.nodes
                  let ws :=
                    ⟨.sock 0, .node net.nextId .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩ ::
                    ⟨.node (net.nextId + 2) .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node (net.nextId + 3) .p0, .sock 3, PosHomeo.id⟩ ::
                    ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, w⟩ ::
                    ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, w⟩ ::
                    ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, w⟩ ::
                    ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, w⟩ ::
                    remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
                  refine ⟨⟨?_, ?_, contractSockets4Op_noSock ws ?_, contractSockets4Op_wireLt ws (net.nextId + 4) ?_⟩,
                          ⟨⟨phi', contractSockets4Op_wireRay ws phi' ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
                  · intro nd hnd
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · dsimp only; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · dsimp only; omega
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · dsimp only; omega
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · dsimp only; omega
                          · exact hbn.2.1 nd h4
                  · intro a ha b hb heq
                    have hmem : ∀ x ∈ ns, (x.id < net.nextId ∧ x ∈ removeOpNodes uid vid net.nodes) ∨
                        x = ⟨net.nextId, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ∨
                        x = ⟨net.nextId + 1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ∨
                        x = ⟨net.nextId + 2, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ∨
                        x = ⟨net.nextId + 3, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ := by
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | h1
                      · exact Or.inr (Or.inl rfl)
                      · rcases List.mem_cons.mp h1 with rfl | h2
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · rcases List.mem_cons.mp h2 with rfl | h3
                          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                          · rcases List.mem_cons.mp h3 with rfl | h4
                            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                            · exact Or.inl ⟨hbn.1 x h4, h4⟩
                    rcases hmem a ha with ⟨haL, haM⟩ | rfl | rfl | rfl | rfl <;>
                    rcases hmem b hb with ⟨hbL, hbM⟩ | rfl | rfl | rfl | rfl <;>
                    first | rfl | (exact hbn.2.2 a haM b hbM heq) | (dsimp only at heq; exfalso; omega)
                  · intro e he k hk
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨by intro h; cases h; omega, by intro h; cases h⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨(fun h => nomatch h), by intro h; cases h; omega⟩
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
                                  · exact hbw.2.1 e h8 k hk
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h; omega⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact ⟨(fun _ _ h => nomatch h), fun _ _ h => by cases h; omega⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h⟩
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact ⟨fun _ _ h => by cases h; omega, fun _ _ h => by cases h; omega⟩
                                  · exact hbw.2.2 e h8
                  · intro e he t ht
                    rcases List.mem_cons.mp he with rfl | h1
                    · simp only [phi', updateRayPhi, PosHomeo.id, vU, ↓reduceIte, hfanU.1, pU]
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp only [phi', updateRayPhi, PosHomeo.id, vU, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte, hfanU.2, pU]
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp only [phi', updateRayPhi, PosHomeo.id, vV, show net.nextId + 2 ≠ net.nextId by omega,
                                     show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte, hfanV.1, pV]
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · simp only [phi', updateRayPhi, PosHomeo.id, vV, show net.nextId + 3 ≠ net.nextId by omega,
                                       show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega,
                                       ↓reduceIte, hfanV.2, pV]
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · simp only [phi', updateRayPhi, vU, vV, show net.nextId + 2 ≠ net.nextId by omega,
                                         show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                              exact hemRay t ht
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · simp only [phi', updateRayPhi, vU, vV, show net.nextId + 3 ≠ net.nextId by omega,
                                           show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                                exact hemRay t ht
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · simp only [phi', updateRayPhi, vU, vV, show net.nextId + 1 ≠ net.nextId by omega,
                                             show net.nextId + 2 ≠ net.nextId by omega, show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]
                                  exact hemRay t ht
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · simp only [phi', updateRayPhi, vU, vV, show net.nextId + 1 ≠ net.nextId by omega,
                                               show net.nextId + 3 ≠ net.nextId by omega, show net.nextId + 3 ≠ net.nextId + 1 by omega,
                                               show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                                    exact hemRay t ht
                                  · exact hbw.1 e h8 t ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hol.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hol.2.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · simp only [phi', updateRayPhi, vU, ↓reduceIte]; exact ⟨trivial, trivial⟩
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp only [phi', updateRayPhi, vU, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]; exact ⟨trivial, trivial⟩
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp only [phi', updateRayPhi, vV, show net.nextId + 2 ≠ net.nextId by omega,
                                     show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]; exact ⟨trivial, trivial⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · simp only [phi', updateRayPhi, vV, show net.nextId + 3 ≠ net.nextId by omega,
                                       show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega,
                                       ↓reduceIte]; exact ⟨trivial, trivial⟩
                          · exact hol.2.2.1 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · simp only [OpNode.fanPt, phi', updateRayPhi, vU, ↓reduceIte]; exact hwN_lt
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · simp only [OpNode.fanPt, phi', updateRayPhi, vU, show net.nextId + 1 ≠ net.nextId by omega, ↓reduceIte]; exact hwN_lt
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · simp only [OpNode.fanPt, phi', updateRayPhi, vV, show net.nextId + 2 ≠ net.nextId by omega,
                                     show net.nextId + 2 ≠ net.nextId + 1 by omega, ↓reduceIte]; exact hwP_lt
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · simp only [OpNode.fanPt, phi', updateRayPhi, vV, show net.nextId + 3 ≠ net.nextId by omega,
                                       show net.nextId + 3 ≠ net.nextId + 1 by omega, show net.nextId + 3 ≠ net.nextId + 2 by omega, ↓reduceIte]
                            exact hwP_lt
                          · exact hol.2.2.2 nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact huP
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact huP
                          · exact hbn_P nd h4 ht
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · exact htN
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact htN
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact htP
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact htP
                          · exact hbn_T nd h4 ht

theorem theorem_runOpSched_all9_preserves_invariants
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgePreservesRay bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hC : HasExactRayCocycle net)
    (hP : PosFanHasDupLam net) (hT : FanTowerConsistent net) (sched : List (Nat × Nat)) :
    let netF := (runOpSched bridgeOf net sched).1
    OpNetFreshWF netF ∧ HasExactRayCocycle netF ∧ PosFanHasDupLam netF ∧ FanTowerConsistent netF := by
  induction sched generalizing net with
  | nil => exact ⟨hW, hC, hP, hT⟩
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    have h1 := theorem_stepOpNet_all9_preserves_invariants bridgeOf hBr hW hC hP hT uid vid
    exact ih h1.1 h1.2.1 h1.2.2.1 h1.2.2.2

/-- **SECTION 2 HEADLINE 2 (`theorem_stepOpNet_nonBeta8_preserves_halfBarrierInv`)**:
    ALL `8/9` NON-BETA S8S10 RULES (`era`x5, `PA`, `LN`, `dup_ann`, `dup_comm` — arbitrary multi-`COMM`!)
    UNCONDITIONALLY PRESERVE `OpNetNonBetaHalfBarrierInv` (`IsExpanding` wires, `1 <= beta(P)`,
    and `N.dl = 0 -> N.fanPt <= 1`)! -/
theorem theorem_stepOpNet_nonBeta8_preserves_halfBarrierInv
    (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet}
    (hNB : OpNetNonBetaHalfBarrierInv net) (uid vid : Nat)
    (hNoBeta : IsNonBetaStep net uid vid) :
    OpNetNonBetaHalfBarrierInv (stepOpNet bridgeOf net uid vid).1 := by
  have hfall : OpNetNonBetaHalfBarrierInv { net with wires := contractSockets4Op net.wires } :=
    ⟨contractSockets4Op_expanding net.wires hNB.expWires, hNB.posBetaGe1, hNB.negDl0Le1⟩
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
        obtain ⟨hu, _⟩ := mem_of_find?_eq_some hfu
        obtain ⟨hv, _⟩ := mem_of_find?_eq_some hfv
        obtain ⟨hem, _⟩ := mem_of_find?_eq_some hfm
        have hwExp : IsExpanding em.weight := hNB.expWires em hem
        have hbwExp := baseWires_expanding net hNB.expWires uid vid
        have hbnP : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .dupPos →
            1 ≤ nd.dl ∧ ∃ b, nd.betaPt = some b ∧ PosRat.one ≤ b :=
          fun nd h ht => hNB.posBetaGe1 nd (List.mem_filter.mp h).1 ht
        have hbnN : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 →
            nd.fanPt ≤ PosRat.one :=
          fun nd h ht hd0 => hNB.negDl0Le1 nd (List.mem_filter.mp h).1 ht hd0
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
                exact ⟨contractSockets4Op_expanding _ hbwExp, hbnP, hbnN⟩
              | app =>
                refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                · intro e he; rcases List.mem_cons.mp he with rfl | h1
                  · exact isExpanding_id
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact isExpanding_id
                    · exact hbwExp e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnP nd h2 ht
                · intro nd hnd ht hd0
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnN nd h2 ht hd0
              | dupNeg =>
                refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                · intro e he; rcases List.mem_cons.mp he with rfl | h1
                  · exact isExpanding_id
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact isExpanding_id
                    · exact hbwExp e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnP nd h2 ht
                · intro nd hnd ht hd0
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnN nd h2 ht hd0
            | lam =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                · intro e he; rcases List.mem_cons.mp he with rfl | h1
                  · exact isExpanding_id
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact isExpanding_id
                    · exact hbwExp e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnP nd h2 ht
                · intro nd hnd ht hd0
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnN nd h2 ht hd0
              | app =>
                exact False.elim (hNoBeta u v hfu hfv ⟨hut, hvt⟩)
              | dupNeg =>
                dsimp only
                refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact hwExp
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact hwExp
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact isExpanding_id
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact isExpanding_id
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact isExpanding_id
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact isExpanding_id
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact isExpanding_id
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact isExpanding_id
                                · exact hbwExp e h8
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact ⟨by change 1 ≤ dupLamCount v.tower + 1; omega,
                               barrierPt_dupLam_ge_one v.fanWire em.weight (dupLamCount v.tower)⟩
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hbnP nd h4 ht
                · intro nd hnd ht hd0
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · change dupLamCount v.tower + 1 = 0 at hd0; omega
                        · exact hbnN nd h4 ht hd0
            | dupPos =>
              have ⟨huDl, bu, hbu, hbu1⟩ := hNB.posBetaGe1 u hu hut
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                · intro e he; rcases List.mem_cons.mp he with rfl | h1
                  · exact isExpanding_id
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact isExpanding_id
                    · exact hbwExp e h2
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnP nd h2 ht
                · intro nd hnd ht hd0
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · exact hbnN nd h2 ht hd0
              | app =>
                dsimp only
                have hbwP : barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount u.tower) = some (em.weight.fwd bu) := by
                  rw [barrierPt_dupCommP]; unfold OpNode.betaPt OpNode.dl at hbu; rw [hbu]; rfl
                refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact hwExp
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact hwExp
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · exact isExpanding_id
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact isExpanding_id
                        · rcases List.mem_cons.mp h4 with rfl | h5
                          · exact isExpanding_id
                          · rcases List.mem_cons.mp h5 with rfl | h6
                            · exact isExpanding_id
                            · rcases List.mem_cons.mp h6 with rfl | h7
                              · exact isExpanding_id
                              · rcases List.mem_cons.mp h7 with rfl | h8
                                · exact isExpanding_id
                                · exact hbwExp e h8
                · intro nd hnd ht
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · cases ht
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · exact ⟨huDl, em.weight.fwd bu, hbwP, PosRat.le_trans hbu1 (hwExp bu)⟩
                        · exact hbnP nd h4 ht
                · intro nd hnd ht hd0
                  rcases List.mem_cons.mp hnd with rfl | h1
                  · cases ht
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · cases ht
                    · rcases List.mem_cons.mp h2 with rfl | h3
                      · change dupLamCount u.tower = 0 at hd0; unfold OpNode.dl at huDl; omega
                      · rcases List.mem_cons.mp h3 with rfl | h4
                        · cases ht
                        · exact hbnN nd h4 ht hd0
              | dupNeg =>
                dsimp only
                by_cases hann : em.weight.fwd u.fanPt = v.fanPt
                · rw [if_pos hann]; dsimp only
                  refine ⟨contractSockets4Op_expanding _ ?_, hbnP, hbnN⟩
                  intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact hwExp
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact hwExp
                    · exact hbwExp e h2
                · rw [if_neg hann]; dsimp only
                  have hbwP : barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount u.tower) = some (em.weight.fwd bu) := by
                    rw [barrierPt_dupCommP]; unfold OpNode.betaPt OpNode.dl at hbu; rw [hbu]; rfl
                  refine ⟨contractSockets4Op_expanding _ ?_, ?_, ?_⟩
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | h1
                    · exact isExpanding_id
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · exact isExpanding_id
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact isExpanding_id
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact isExpanding_id
                          · rcases List.mem_cons.mp h4 with rfl | h5
                            · exact hwExp
                            · rcases List.mem_cons.mp h5 with rfl | h6
                              · exact hwExp
                              · rcases List.mem_cons.mp h6 with rfl | h7
                                · exact hwExp
                                · rcases List.mem_cons.mp h7 with rfl | h8
                                  · exact hwExp
                                  · exact hbwExp e h8
                  · intro nd hnd ht
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · cases ht
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · cases ht
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · exact ⟨huDl, em.weight.fwd bu, hbwP, PosRat.le_trans hbu1 (hwExp bu)⟩
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · exact ⟨huDl, em.weight.fwd bu, hbwP, PosRat.le_trans hbu1 (hwExp bu)⟩
                          · exact hbnP nd h4 ht
                  · intro nd hnd ht hd0
                    rcases List.mem_cons.mp hnd with rfl | h1
                    · change em.weight.bwd v.fanPt ≤ PosRat.one
                      exact PosRat.le_trans (isExpanding_bwd_le hwExp v.fanPt) (hNB.negDl0Le1 v hv hvt hd0)
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · change em.weight.bwd v.fanPt ≤ PosRat.one
                        exact PosRat.le_trans (isExpanding_bwd_le hwExp v.fanPt) (hNB.negDl0Le1 v hv hvt hd0)
                      · rcases List.mem_cons.mp h2 with rfl | h3
                        · cases ht
                        · rcases List.mem_cons.mp h3 with rfl | h4
                          · cases ht
                          · exact hbnN nd h4 ht hd0

/-! ### Part 2.2: Closed-UTLC Compilation `translateOpNet` Establishes ALL Initial Invariants! -/

private structure CompileInv (st : OpCompileState) (phi : PortEndpoint → Nat) : Prop where
  idLt    : ∀ nd ∈ st.nodes, nd.id < st.nextId
  nodup   : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock  : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt  : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  wireRay : ∀ e ∈ st.wires, ∀ t : PosRat, PosRat.one ≤ t →
              e.weight.fwd (PosRat.addNat (phi e.src) t) = PosRat.addNat (phi e.dst) t
  lamLaw  : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam →
              phi (.node nd.id .p1) = phi (.node nd.id .p0) + 1 ∧ phi (.node nd.id .p2) = phi (.node nd.id .p0) + 1
  appLaw  : ∀ nd ∈ st.nodes, nd.tag = .negTag .app →
              phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧ phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanPort : ∀ nd ∈ st.nodes, isFanTag nd.tag →
              phi (.node nd.id .p1) = phi (.node nd.id .p0) ∧ phi (.node nd.id .p2) = phi (.node nd.id .p0)
  fanPtLt : ∀ nd ∈ st.nodes, isFanTag nd.tag → nd.fanPt < PosRat.addNat (phi (.node nd.id .p0)) PosRat.one
  noPosF  : ∀ nd ∈ st.nodes, nd.tag ≠ .posTag .dupPos
  fanId   : ∀ nd ∈ st.nodes, isFanTag nd.tag → nd.fanWire = PosHomeo.id ∧ nd.baseJ = 0 ∧ nd.tower = []
  expW    : ∀ e ∈ st.wires, IsExpanding e.weight

private def setNodePhi (phi : PortEndpoint → Nat) (nid : Nat) (f : PortSlot → Nat) : PortEndpoint → Nat
  | .node id sl => if id = nid then f sl else phi (.node id sl)
  | ep => phi ep

private theorem setNodePhi_old (phi : PortEndpoint → Nat) (nid : Nat) (f : PortSlot → Nat)
    {ep : PortEndpoint} (h : ∀ sl, ep ≠ .node nid sl) : setNodePhi phi nid f ep = phi ep := by
  cases ep with
  | root => rfl
  | sock _ => rfl
  | node id sl =>
    change (if id = nid then f sl else phi (.node id sl)) = phi (.node id sl)
    have hne : id ≠ nid := fun heq => h sl (by rw [heq])
    simp [hne]

private theorem addNode_compileInv (st : OpCompileState) (phi : PortEndpoint → Nat)
    (hI : CompileInv st phi) (tag : NodeTag) (orig : Nat) (f : PortSlot → Nat)
    (hL : tag = .posTag .lam → f .p1 = f .p0 + 1 ∧ f .p2 = f .p0 + 1)
    (hA : tag = .negTag .app → f .p1 = f .p0 ∧ f .p2 = f .p0)
    (hF : isFanTag tag → f .p1 = f .p0 ∧ f .p2 = f .p0 ∧ 1 ≤ f .p0)
    (hNP : tag ≠ .posTag .dupPos) :
    let res := st.addNode tag orig
    let phi' := setNodePhi phi st.nextId f
    CompileInv res.1 phi' ∧
    (∀ id < st.nextId, ∀ sl, phi' (.node id sl) = phi (.node id sl)) ∧
    phi' .root = phi .root ∧
    st.nextId < res.1.nextId := by
  dsimp only [OpCompileState.addNode]
  have hold : ∀ id < st.nextId, ∀ sl, setNodePhi phi st.nextId f (.node id sl) = phi (.node id sl) := by
    intro id hid sl; exact setNodePhi_old phi st.nextId f (fun _ h => by cases h; omega)
  have hne_ep : ∀ ep, (∀ id sl, ep = .node id sl → id < st.nextId) → setNodePhi phi st.nextId f ep = phi ep := by
    intro ep hep; exact setNodePhi_old phi st.nextId f (fun sl heq => by have := hep st.nextId sl heq; omega)
  refine ⟨⟨?_, ?_, hI.noSock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.expW⟩, hold, rfl, by omega⟩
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
  · intro e he t ht
    rw [hne_ep e.src (hI.wireLt e he).1, hne_ep e.dst (hI.wireLt e he).2]
    exact hI.wireRay e he t ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodePhi, ↓reduceIte]; exact hL ht
    · rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hI.lamLaw nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodePhi, ↓reduceIte]; exact hA ht
    · rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hI.appLaw nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodePhi, ↓reduceIte]; exact ⟨(hF ht).1, (hF ht).2.1⟩
    · rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hI.fanPort nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [OpNode.fanPt, PosHomeo.id, setNodePhi, ↓reduceIte]
      have hge1 := (hF ht).2.2
      obtain ⟨m, hm⟩ : ∃ m, f .p0 = m + 1 := ⟨f .p0 - 1, by omega⟩
      rw [hm]
      have h1 : PosRat.addNat (m + 1) PosRat.one = PosRat.addNat 1 (PosRat.addNat m PosRat.one) := by
        rw [PosRat.addNat_add, Nat.add_comm 1 m]
      rw [h1]; exact PosRat.one_lt_addNat_one _
    · rw [hold _ (hI.idLt nd h)]; exact hI.fanPtLt nd h ht
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h
    · exact hNP
    · exact hI.noPosF nd h
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · exact ⟨rfl, rfl, rfl⟩
    · exact hI.fanId nd h ht

private theorem addWire_compileInv (st : OpCompileState) (phi : PortEndpoint → Nat)
    (hI : CompileInv st phi) (src dst : PortEndpoint) (w : PosHomeo)
    (hnsS : ∀ k, src ≠ .sock k) (hnsD : ∀ k, dst ≠ .sock k)
    (hltS : ∀ id sl, src = .node id sl → id < st.nextId)
    (hltD : ∀ id sl, dst = .node id sl → id < st.nextId)
    (hray : ∀ t : PosRat, PosRat.one ≤ t → w.fwd (PosRat.addNat (phi src) t) = PosRat.addNat (phi dst) t)
    (hexp : IsExpanding w) :
    CompileInv (st.addWire src dst w) phi := by
  refine ⟨hI.idLt, hI.nodup, ?_, ?_, ?_, hI.lamLaw, hI.appLaw, hI.fanPort, hI.fanPtLt, hI.noPosF, hI.fanId, ?_⟩
  · intro e he k; rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hnsS k, hnsD k⟩
    · exact hI.noSock e h k
  · intro e he; rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hltS, hltD⟩
    · exact hI.wireLt e h
  · intro e he t ht; rcases List.mem_cons.mp he with rfl | h
    · exact hray t ht
    · exact hI.wireRay e h t ht
  · intro e he; rcases List.mem_cons.mp he with rfl | h
    · exact hexp
    · exact hI.expW e h

private theorem wireVarUsesOp_compileInv (d : Nat) (hd1 : 1 ≤ d)
    (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) (phi : PortEndpoint → Nat) (hI : CompileInv st phi)
    (hsrcS : ∀ k, srcEp ≠ .sock k) (hsrcL : ∀ id sl, srcEp = .node id sl → id < st.nextId)
    (hsrcPhi : phi srcEp = d)
    (huses : ∀ p ∈ uses, (∀ k, p.1 ≠ .sock k) ∧ (∀ id sl, p.1 = .node id sl → id < st.nextId) ∧ phi p.1 = d + p.2) :
    ∃ phi' : PortEndpoint → Nat,
      let st' := wireVarUsesOp srcEp uses st
      CompileInv st' phi' ∧ st.nextId ≤ st'.nextId ∧
      (∀ id < st.nextId, ∀ sl, phi' (.node id sl) = phi (.node id sl)) ∧
      phi' .root = phi .root := by
  induction uses generalizing srcEp st phi with
  | nil =>
    dsimp only [wireVarUsesOp]
    have h1 := addNode_compileInv st phi hI (.negTag .eraNeg) 0 (fun _ => d)
      (fun h => by cases h) (fun h => by cases h) (fun h => by rcases h with h | h <;> cases h) (by decide)
    let st1 := (st.addNode (.negTag .eraNeg) 0).1
    let phi1 := setNodePhi phi st.nextId (fun _ => d)
    have hsrc1 : phi1 srcEp = d := by
      dsimp only [phi1]; rw [setNodePhi_old phi st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcPhi]
    have h2 := addWire_compileInv st1 phi1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
      hsrcS (fun _ h => by cases h)
      (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
      (fun id sl h => by cases h; exact h1.2.2.2)
      (fun t _ => by simp only [PosHomeo.id, hsrc1, phi1, setNodePhi, ↓reduceIte])
      isExpanding_id
    exact ⟨phi1, h2, Nat.le_of_lt h1.2.2.2, h1.2.1, h1.2.2.1⟩
  | cons u rest ih =>
    rcases u with ⟨ep1, k1⟩
    cases rest with
    | nil =>
      dsimp only [wireVarUsesOp]
      have hu := huses (ep1, k1) (List.mem_cons_self ..)
      have h2 := addWire_compileInv st phi hI srcEp ep1 (iterateHomeo genx k1)
        hsrcS hu.1 hsrcL hu.2.1
        (fun t ht => by rw [hsrcPhi, hu.2.2]; exact iterateHomeo_genx_addNat k1 d ht)
        (isExpanding_iterate isExpanding_genx k1)
      exact ⟨phi, h2, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | cons u2 rest2 =>
      dsimp only [wireVarUsesOp]
      have hu1 := huses (ep1, k1) (List.mem_cons_self ..)
      have h1 := addNode_compileInv st phi hI (.negTag .dupNeg) st.nextOrigin (fun _ => d)
        (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨rfl, rfl, hd1⟩) (by decide)
      let st1 := (st.addNode (.negTag .dupNeg) st.nextOrigin).1
      let phi1 := setNodePhi phi st.nextId (fun _ => d)
      have hsrc1 : phi1 srcEp = d := by
        dsimp only [phi1]; rw [setNodePhi_old phi st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcPhi]
      have hep1 : phi1 ep1 = d + k1 := by
        dsimp only [phi1]; rw [setNodePhi_old phi st.nextId _ (fun sl heq => by have := hu1.2.1 _ sl heq; omega), hu1.2.2]
      have h2 := addWire_compileInv st1 phi1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
        hsrcS (fun _ h => by cases h)
        (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
        (fun id sl h => by cases h; exact h1.2.2.2)
        (fun t _ => by simp only [PosHomeo.id, hsrc1, phi1, setNodePhi, ↓reduceIte])
        isExpanding_id
      have h3 := addWire_compileInv _ phi1 h2 (.node st.nextId .p1) ep1 (iterateHomeo genx k1)
        (fun _ h => by cases h) hu1.1
        (fun id sl h => by cases h; exact h1.2.2.2)
        (fun id sl h => Nat.lt_trans (hu1.2.1 id sl h) h1.2.2.2)
        (fun t ht => by
          have hd_p1 : phi1 (.node st.nextId .p1) = d := by simp [phi1, setNodePhi]
          rw [hd_p1, hep1]; exact iterateHomeo_genx_addNat k1 d ht)
        (isExpanding_iterate isExpanding_genx k1)
      have hrec := ih (.node st.nextId .p2) _ phi1 h3
        (fun _ h => by cases h) (fun id sl h => by cases h; exact h1.2.2.2)
        (by simp [phi1, setNodePhi])
        (by intro p hp
            have hp0 := huses p (List.mem_cons_of_mem _ hp)
            refine ⟨hp0.1, fun id sl h => Nat.lt_trans (hp0.2.1 id sl h) h1.2.2.2, ?_⟩
            dsimp only [phi1]; rw [setNodePhi_old phi st.nextId _ (fun sl heq => by have := hp0.2.1 _ sl heq; omega), hp0.2.2])
      rcases hrec with ⟨phiF, hIF, hleF, holdF, hrootF⟩
      refine ⟨phiF, hIF, Nat.le_trans (Nat.le_of_lt h1.2.2.2) hleF, ?_, hrootF.trans h1.2.2.1⟩
      intro id hid sl
      exact (holdF id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl)

private theorem compileOpRec_compileInv (t : UTLC) :
    ∀ (d : Nat) (st : OpCompileState) (phi : PortEndpoint → Nat),
      CompileInv st phi →
      ∃ phi' : PortEndpoint → Nat,
        let res := compileOpRec t st
        CompileInv res.2.2 phi' ∧ st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, phi' (.node id sl) = phi (.node id sl)) ∧
        phi' .root = phi .root ∧
        (∀ ep, res.1 = .port ep → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧ phi' ep = d) ∧
        (∀ e ∈ res.2.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < res.2.2.nextId) ∧ phi' e.2.1 = d + e.2.2) := by
  induction t with
  | var k =>
    intro d st phi hI
    exact ⟨phi, hI, Nat.le_refl _, fun _ _ _ => rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | lam body ih =>
    intro d st phi hI
    dsimp only [compileOpRec]
    let fL : PortSlot → Nat := fun sl => match sl with | .p0 => d | .p1 => d + 1 | .p2 => d + 1
    have h1 := addNode_compileInv st phi hI (.posTag .lam) 0 fL
      (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun h => by rcases h with h | h <;> cases h) (by decide)
    let st1 := (st.addNode (.posTag .lam) 0).1
    let phi1 := setNodePhi phi st.nextId fL
    rcases ih (d + 1) st1 phi1 h1.1 with ⟨phi2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    have hlid_lt2 : st.nextId < (compileOpRec body st1).2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have hphi2_lid : ∀ sl, phi2 (.node st.nextId sl) = fL sl := by
      intro sl; rw [hold2 st.nextId h1.2.2.2 sl]; simp [phi1, setNodePhi]
    have hstep3 :
        let p := match (compileOpRec body st1).1 with
          | .port ep => ((compileOpRec body st1).2.1, (compileOpRec body st1).2.2.addWire ep (.node st.nextId .p2) PosHomeo.id)
          | .var k => ((k, .node st.nextId .p2, 0) :: (compileOpRec body st1).2.1, (compileOpRec body st1).2.2)
        CompileInv p.2 phi2 ∧ p.2.nextId = (compileOpRec body st1).2.2.nextId ∧
        (∀ e ∈ p.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p.2.nextId) ∧ phi2 e.2.1 = (d + 1) + e.2.2) := by
      cases hbp : (compileOpRec body st1).1 with
      | port ep =>
        dsimp only
        have hp := hplug2 ep hbp
        refine ⟨addWire_compileInv _ phi2 hI2 ep (.node st.nextId .p2) PosHomeo.id
                  hp.1 (fun _ h => by cases h) hp.2.1 (fun id sl h => by cases h; exact hlid_lt2)
                  (fun t _ => by simp only [PosHomeo.id, hp.2.2, hphi2_lid .p2, fL]) isExpanding_id,
                rfl, henv2⟩
      | var k =>
        dsimp only
        refine ⟨hI2, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(fun _ h => nomatch h), fun id sl h => by cases h; exact hlid_lt2, by rw [hphi2_lid .p2]; rfl⟩
        · exact henv2 e hrest
    rcases hstep3 with ⟨hI3, hnid3, henv3⟩
    let p3 := match (compileOpRec body st1).1 with
      | .port ep => ((compileOpRec body st1).2.1, (compileOpRec body st1).2.2.addWire ep (.node st.nextId .p2) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p2, 0) :: (compileOpRec body st1).2.1, (compileOpRec body st1).2.2)
    have hbound : ∀ u ∈ p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none),
        (∀ k, u.1 ≠ .sock k) ∧ (∀ id sl, u.1 = .node id sl → id < p3.2.nextId) ∧ phi2 u.1 = (d + 1) + u.2 := by
      intro u hu
      rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩
      by_cases he0 : e.1 = 0
      · rw [if_pos he0] at hfm; cases hfm; exact henv3 e he
      · rw [if_neg he0] at hfm; cases hfm
    have hwv := wireVarUsesOp_compileInv (d + 1) (by omega) (.node st.nextId .p1)
      (p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)) p3.2 phi2 hI3
      (fun _ h => by cases h) (fun id sl h => by cases h; rw [hnid3]; exact hlid_lt2)
      (hphi2_lid .p1) hbound
    rcases hwv with ⟨phi4, hI4, hle4, hold4, hroot4⟩
    have hle_tot : st.nextId ≤ (wireVarUsesOp (.node st.nextId .p1) _ p3.2).nextId :=
      Nat.le_trans (Nat.le_of_lt hlid_lt2) (by rw [← hnid3]; exact hle4)
    refine ⟨phi4, hI4, hle_tot, ?_, hroot4.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl
      exact (hold4 id (by rw [hnid3]; exact Nat.lt_trans hid hlid_lt2) sl).trans
        ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      refine ⟨(fun _ h => nomatch h), fun id sl h => by cases h; exact Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4, ?_⟩
      show phi4 (.node st.nextId .p0) = d
      rw [hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0, hphi2_lid .p0]
    · intro e he
      rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩
      by_cases h0 : e0.1 = 0
      · rw [if_pos h0] at hfm; cases hfm
      · rw [if_neg h0] at hfm; cases hfm
        have h3 := henv3 e0 he0
        refine ⟨h3.1, fun id sl h => Nat.lt_of_lt_of_le (h3.2.1 id sl h) hle4, ?_⟩
        cases hep : e0.2.1 with
        | root => dsimp only; rw [hroot4]; have := h3.2.2; rw [hep] at this; omega
        | sock sid => exact False.elim (h3.1 sid hep)
        | node id sl =>
          dsimp only; rw [hold4 id (h3.2.1 id sl hep) sl]
          have := h3.2.2; rw [hep] at this; omega
  | app fn arg ihf iha =>
    intro d st phi hI
    dsimp only [compileOpRec]
    have h1 := addNode_compileInv st phi hI (.negTag .app) 0 (fun _ => d)
      (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩) (fun h => by rcases h with h | h <;> cases h) (by decide)
    let st1 := (st.addNode (.negTag .app) 0).1
    let phi1 := setNodePhi phi st.nextId (fun _ => d)
    rcases ihf d st1 phi1 h1.1 with ⟨phi2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    let resF := compileOpRec fn st1
    rcases iha d resF.2.2 phi2 hI2 with ⟨phi3, hI3, hle3, hold3, hroot3, hplug3, henv3⟩
    let resA := compileOpRec arg resF.2.2
    have haid_lt2 : st.nextId < resF.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have haid_lt3 : st.nextId < resA.2.2.nextId := Nat.lt_of_lt_of_le haid_lt2 hle3
    have hphi3_aid : ∀ sl, phi3 (.node st.nextId sl) = d := by
      intro sl; rw [hold3 st.nextId haid_lt2 sl, hold2 st.nextId h1.2.2.2 sl]; simp [phi1, setNodePhi]
    have hphi3_eq2 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < resF.2.2.nextId) → phi3 ep = phi2 ep := by
      intro ep hns hlt; cases ep with
      | root => exact hroot3
      | sock sid => exact False.elim (hns sid rfl)
      | node id sl => exact hold3 id (hlt id sl rfl) sl
    let p4 := match resF.1 with
      | .port ep => (resF.2.1, resA.2.2.addWire ep (.node st.nextId .p0) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p0, 0) :: resF.2.1, resA.2.2)
    have hstep4 :
        CompileInv p4.2 phi3 ∧ p4.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p4.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p4.2.nextId) ∧ phi3 e.2.1 = d + e.2.2) := by
      dsimp only [p4]
      cases hfp : resF.1 with
      | port ep =>
        dsimp only
        have hp := hplug2 ep hfp
        refine ⟨addWire_compileInv resA.2.2 phi3 hI3 ep (.node st.nextId .p0) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => Nat.lt_of_lt_of_le (hp.2.1 id sl h) hle3)
                  (fun id sl h => by cases h; exact haid_lt3)
                  (fun t _ => by simp only [PosHomeo.id, hphi3_eq2 ep hp.1 hp.2.1, hp.2.2, hphi3_aid .p0])
                  isExpanding_id,
                rfl, fun e he => ?_⟩
        have he2 := henv2 e he
        exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3, by rw [hphi3_eq2 _ he2.1 he2.2.1, he2.2.2]⟩
      | var k =>
        dsimp only
        refine ⟨hI3, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(fun _ h => nomatch h), fun id sl h => by cases h; exact haid_lt3, by rw [hphi3_aid .p0]; rfl⟩
        · have he2 := henv2 e hrest
          exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3, by rw [hphi3_eq2 _ he2.1 he2.2.1, he2.2.2]⟩
    rcases hstep4 with ⟨hI4, hnid4, henv4⟩
    let p5 := match resA.1 with
      | .port ep => (resA.2.1, p4.2.addWire ep (.node st.nextId .p1) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p1, 0) :: resA.2.1, p4.2)
    have hstep5 :
        CompileInv p5.2 phi3 ∧ p5.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p5.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p5.2.nextId) ∧ phi3 e.2.1 = d + e.2.2) := by
      dsimp only [p5]
      cases hap : resA.1 with
      | port ep =>
        dsimp only
        have hp := hplug3 ep hap
        refine ⟨addWire_compileInv p4.2 phi3 hI4 ep (.node st.nextId .p1) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => by rw [hnid4]; exact hp.2.1 id sl h)
                  (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3)
                  (fun t _ => by simp only [PosHomeo.id, hp.2.2, hphi3_aid .p1]) isExpanding_id,
                hnid4, fun e he => ?_⟩
        have he3 := henv3 e he
        exact ⟨he3.1, fun id sl h => by show id < p4.2.nextId; rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
      | var k =>
        dsimp only
        refine ⟨hI4, hnid4, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(fun _ h => nomatch h), fun id sl h => by cases h; rw [hnid4]; exact haid_lt3, by rw [hphi3_aid .p1]; rfl⟩
        · have he3 := henv3 e hrest
          exact ⟨he3.1, fun id sl h => by rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
    rcases hstep5 with ⟨hI5, hnid5, henv5⟩
    refine ⟨phi3, hI5, by show st.nextId ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_of_lt haid_lt3, ?_, hroot3.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl
      exact (hold3 id (Nat.lt_trans hid haid_lt2) sl).trans ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      exact ⟨(fun _ h => nomatch h), fun id sl h => by cases h; show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3, hphi3_aid .p2⟩
    · intro e he
      rcases List.mem_append.mp he with h1' | h2'
      · have h := henv4 e h1'; exact ⟨h.1, fun id sl heq => by show id < p5.2.nextId; rw [hnid5, ← hnid4]; exact h.2.1 id sl heq, h.2.2⟩
      · exact henv5 e h2'

/-- **SECTION 2 HEADLINE 1 (`theorem_translateOpNet_invariants`)**:
    EVERY closed UTLC term `ct : ClosedTerm` compiles via `translateOpNet ct` to a concrete `OpNet`
    simultaneously satisfying `OpNetFreshWF`, `HasExactRayCocycle`, `PosFanHasDupLam`,
    `FanTowerConsistent`, AND `OpNetNonBetaHalfBarrierInv`! -/
theorem theorem_translateOpNet_invariants (ct : ClosedTerm) :
    let net := translateOpNet ct
    OpNetFreshWF net ∧ HasExactRayCocycle net ∧ PosFanHasDupLam net ∧
    FanTowerConsistent net ∧ OpNetNonBetaHalfBarrierInv net := by
  have hI0 : CompileInv ⟨[], [], 0, 1⟩ (fun _ => 0) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases compileOpRec_compileInv ct.term 0 ⟨[], [], 0, 1⟩ (fun _ => 0) hI0 with
    ⟨phi, hI, _, _, hroot, hplug, _⟩
  have hfinal : CompileInv
      (match (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
       | .port ep => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2.addWire ep .root PosHomeo.id
       | .var _ => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2) phi := by
    cases hp : (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
    | port ep =>
      have he := hplug ep hp
      exact addWire_compileInv _ phi hI ep .root PosHomeo.id he.1 (fun _ h => by cases h) he.2.1
        (fun _ _ h => by cases h) (fun t _ => by simp only [PosHomeo.id, he.2.2, hroot]) isExpanding_id
    | var _ => exact hI
  refine ⟨⟨hfinal.idLt, hfinal.nodup, hfinal.noSock, hfinal.wireLt⟩,
          ⟨⟨phi, hfinal.wireRay, hfinal.lamLaw, hfinal.appLaw, hfinal.fanPort, hfinal.fanPtLt⟩⟩,
          fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht),
          fun nd hnd ht t => by
            rcases hfinal.fanId nd hnd ht with ⟨hfw, hbj, htw⟩
            rw [hfw, hbj, htw]; rfl,
          ⟨hfinal.expW, fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht),
           fun nd hnd ht _ => by
             rcases hfinal.fanId nd hnd (Or.inr ht) with ⟨hfw, _, _⟩
             unfold OpNode.fanPt; rw [hfw]; exact PosRat.le_refl _⟩⟩

/-- Global pairwise fan-interval separation condition (`FanIntervalDisjoint`) at a live `PN` redex:
    either `p = q` (`dup_ann`), or `p <= beta(v)` (`p < q` screened), or `q <= w(beta(u))` (`p > q` screened). -/
def FanIntervalDisjoint (u v : OpNode) (em : OpWire) : Prop :=
  em.weight.fwd u.fanPt = v.fanPt ∨
  (∃ bv : PosRat, v.betaPt = some bv ∧ em.weight.fwd u.fanPt ≤ bv) ∨
  (∃ bu : PosRat, u.betaPt = some bu ∧ v.fanPt ≤ em.weight.fwd bu)

/-- **SECTION 2 HEADLINE 3 (`theorem_opNet_fanIntervalDisjoint_closes_all9_halfBarrier`)**:
    On ANY `9/9`-rule reachable `OpNet` state (BOTH `BF` and `NB`!), at ANY live `dup_comm`
    redex `(u : P, v : N, em : w)` with `em.weight.fwd u.fanPt ≠ v.fanPt`:
      1. If `FanIntervalDisjoint u v em` holds, then `HalfBarrierScreened` holds on the high fan
         AND `1 ≤ dupLamCount hi.tower` AND `∃ d, 1 ≤ d ∧ d ≤ dupLamCount hi.tower` with exact
         `HasExactDSepStack` on the `< 1` query coordinate!
      2. In particular, whenever `1 ≤ em.weight.fwd bu` (for `u.betaPt = some bu`, empirically
         `0` violations across `10,338+` `P.0` wires!) AND `v.fanPt ≤ 1` (`0`-`COMM`/first-`COMM`
         `dl = 0` `N` fan), `FanIntervalDisjoint` holds AUTOMATICALLY and closes `p > q`,
         `HalfBarrierScreened`, and `1 ≤ d_sep_stack ≤ dupLamCount`! -/
theorem theorem_opNet_fanIntervalDisjoint_closes_all9_halfBarrier
    {net : OpNet} (hT : FanTowerConsistent net)
    {u v : OpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hcomm : em.weight.fwd u.fanPt ≠ v.fanPt) :
    (FanIntervalDisjoint u v em →
      (em.weight.fwd u.fanPt < v.fanPt ∧
        HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧
        1 ≤ v.dl ∧
        ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
      (v.fanPt < em.weight.fwd u.fanPt ∧
        HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
        1 ≤ u.dl ∧
        ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d)) ∧
    ((∃ bu : PosRat, u.betaPt = some bu ∧ PosRat.one ≤ em.weight.fwd bu) → v.fanPt ≤ PosRat.one →
      v.fanPt < em.weight.fwd u.fanPt ∧
      HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
      1 ≤ u.dl ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) := by
  have huT := hT u hu (Or.inl hut)
  have hvT := hT v hv (Or.inr hvt)
  have hbetaEq : ∀ (f g : PosHomeo) (dl : Nat), (∀ t, f.fwd t = g.fwd t) → barrierPt f dl = barrierPt g dl := by
    intro f g dl hfg; unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, hfg]
  have hdisj : FanIntervalDisjoint u v em →
      (em.weight.fwd u.fanPt < v.fanPt ∧ HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧
        1 ≤ v.dl ∧ ∃ d, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
      (v.fanPt < em.weight.fwd u.fanPt ∧ HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
        1 ≤ u.dl ∧ ∃ d, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) := by
    intro hD
    rcases hD with heq | ⟨bv, hbv, hle⟩ | ⟨bu, hbu, hle⟩
    · exact False.elim (hcomm heq)
    · left
      have hlt : em.weight.fwd u.fanPt < v.fanPt :=
        PosRat.lt_of_le_of_lt hle (barrierPt_lt_fanPt v.fanWire v.dl hbv)
      have hsc : HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) := by
        rw [theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx v.baseJ) v.tower]
        refine ⟨bv, ?_, hle⟩
        rw [← hbetaEq v.fanWire (evalFanTower (iterateHomeo genx v.baseJ) v.tower) (dupLamCount v.tower) hvT]
        exact hbv
      have hds := theorem_barrierPt_implies_exact_dSep_le_dupLam v.fanWire v.dl (em.weight.fwd u.fanPt) bv hbv hle
      exact ⟨hlt, hsc, hds.1, hds.2⟩
    · right
      have hlt : v.fanPt < em.weight.fwd u.fanPt :=
        PosRat.lt_of_le_of_lt hle (em.weight.strictMono (barrierPt_lt_fanPt u.fanWire u.dl hbu))
      have hle_bwd : em.weight.bwd v.fanPt ≤ bu := by
        have hm := em.weight.bwd_mono hle; rwa [em.weight.bwd_fwd] at hm
      have hsc : HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) := by
        rw [theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx u.baseJ) u.tower]
        refine ⟨bu, ?_, hle_bwd⟩
        rw [← hbetaEq u.fanWire (evalFanTower (iterateHomeo genx u.baseJ) u.tower) (dupLamCount u.tower) huT]
        exact hbu
      have hds := theorem_barrierPt_implies_exact_dSep_le_dupLam u.fanWire u.dl (em.weight.bwd v.fanPt) bu hbu hle_bwd
      exact ⟨hlt, hsc, hds.1, hds.2⟩
  refine ⟨hdisj, fun ⟨bu, hbu, h1⟩ hv1 => ?_⟩
  have hle : v.fanPt ≤ em.weight.fwd bu := PosRat.le_trans hv1 h1
  have hlt : v.fanPt < em.weight.fwd u.fanPt :=
    PosRat.lt_of_le_of_lt hle (em.weight.strictMono (barrierPt_lt_fanPt u.fanWire u.dl hbu))
  rcases hdisj (Or.inr (Or.inr ⟨bu, hbu, hle⟩)) with hL | hR
  · exact False.elim (PosRat.lt_irrefl _ (PosRat.lt_trans hL.1 hlt))
  · exact hR

/-- **SECTION 2 HEADLINE 4 (`theorem_runOpSched_nonBeta8_closes_dl0_and_first_comm`)**:
    COMPLETE OPERATIONAL CLOSURE OF ALL `8/9`-RULE `NonBeta` MULTI-`COMM` TRACES FROM ANY CLOSED UTLC TERM!
    Starting from `translateOpNet ct`, across ANY sequence of non-beta steps (`era`x5, `PA`, `LN`,
    `dup_ann`, `dup_comm`), `OpNetFreshWF`, `HasExactRayCocycle`, `PosFanHasDupLam`, `FanTowerConsistent`,
    AND `OpNetNonBetaHalfBarrierInv` ALL hold unconditionally, AND at EVERY live `PN` redex `(u, v, em)`
    with `v.dl = 0` (including ALL first-`COMM` collisions on `NonBeta` traces!), we UNCONDITIONALLY obtain:
      `v.fanPt < em.weight.fwd u.fanPt`, `HalfBarrierScreened u.tower (em.weight.bwd v.fanPt)`,
      `1 ≤ u.dl`, and `∃ d, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd 1) d`! -/
def IsNonBetaTrace (bridgeOf : Nat → PosHomeo → PosHomeo) : OpNet → List (Nat × Nat) → Prop
  | _, [] => True
  | net, (uid, vid) :: rest =>
    IsNonBetaStep net uid vid ∧ IsNonBetaTrace bridgeOf (stepOpNet bridgeOf net uid vid).1 rest

theorem theorem_runOpSched_nonBeta8_closes_dl0_and_first_comm
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgePreservesRay bridgeOf)
    (ct : ClosedTerm) (sched : List (Nat × Nat))
    (hNBTrace : IsNonBetaTrace bridgeOf (translateOpNet ct) sched) :
    let netF := (runOpSched bridgeOf (translateOpNet ct) sched).1
    OpNetFreshWF netF ∧ HasExactRayCocycle netF ∧ PosFanHasDupLam netF ∧
    FanTowerConsistent netF ∧ OpNetNonBetaHalfBarrierInv netF ∧
    (∀ u v : OpNode, ∀ em : OpWire,
      u ∈ netF.nodes → v ∈ netF.nodes → em ∈ netF.wires →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → v.dl = 0 →
      v.fanPt < em.weight.fwd u.fanPt ∧
      HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
      1 ≤ u.dl ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) := by
  have hinit := theorem_translateOpNet_invariants ct
  have hrun : ∀ (net : OpNet) (sc : List (Nat × Nat)),
      OpNetFreshWF net → HasExactRayCocycle net → PosFanHasDupLam net →
      FanTowerConsistent net → OpNetNonBetaHalfBarrierInv net →
      IsNonBetaTrace bridgeOf net sc →
      let nf := (runOpSched bridgeOf net sc).1
      OpNetFreshWF nf ∧ HasExactRayCocycle nf ∧ PosFanHasDupLam nf ∧
      FanTowerConsistent nf ∧ OpNetNonBetaHalfBarrierInv nf := by
    intro net sc
    induction sc generalizing net with
    | nil => intro h1 h2 h3 h4 h5 _; exact ⟨h1, h2, h3, h4, h5⟩
    | cons p rest ih =>
      rcases p with ⟨uid, vid⟩
      intro h1 h2 h3 h4 h5 htr
      have ha := theorem_stepOpNet_all9_preserves_invariants bridgeOf hBr h1 h2 h3 h4 uid vid
      have hb := theorem_stepOpNet_nonBeta8_preserves_halfBarrierInv bridgeOf h5 uid vid htr.1
      exact ih _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hb htr.2
  have hF := hrun (translateOpNet ct) sched hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2.1 hinit.2.2.2.2 hNBTrace
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2, ?_⟩
  intro u v em hu hv hem hut hvt hdl0
  have ⟨_, bu, hbu, hbu1⟩ := hF.2.2.2.2.posBetaGe1 u hu hut
  have hv1 : v.fanPt ≤ PosRat.one := hF.2.2.2.2.negDl0Le1 v hv hvt hdl0
  have h1w : PosRat.one ≤ em.weight.fwd bu := PosRat.le_trans hbu1 (hF.2.2.2.2.expWires em hem bu)
  have hlt : v.fanPt < em.weight.fwd u.fanPt :=
    PosRat.lt_of_le_of_lt (PosRat.le_trans hv1 h1w) (em.weight.strictMono (barrierPt_lt_fanPt u.fanWire u.dl hbu))
  have hne : em.weight.fwd u.fanPt ≠ v.fanPt := fun heq => PosRat.lt_irrefl _ (heq ▸ hlt)
  exact (theorem_opNet_fanIntervalDisjoint_closes_all9_halfBarrier hF.2.2.2.1 hu hv hut hvt hne).2
    ⟨bu, hbu, h1w⟩ hv1


/-! ============================================================================
    SECTION 3: Exact Necessity — Two Minimal 2-Node Synthetic `OpNet` Obstructions
               (Machine-Proving WHY Both `w(beta(P)) >= 1` AND `FanIntervalDisjoint`
                Are Mathematically Necessary Beyond Local Per-Node/Per-Wire Invariants!)
    ============================================================================ -/

/-- Synthetic 2-node `NonBeta` `OpNet`: `u : P` (`base=x, [LN id]`, `dl=1, beta=1, fanPt=3`)
    wired via `id` to `v : N` (`base=id, [LN id]`, `dl=1, beta=1, fanPt=2`). -/
def obsNodeU1 : OpNode := ⟨0, .posTag .dupPos, 1, dupLamFan genx PosHomeo.id, 1, [.dupLam PosHomeo.id]⟩
def obsNodeV1 : OpNode := ⟨1, .negTag .dupNeg, 2, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩
def obsWire1  : OpWire := ⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩
def obsNet1   : OpNet  := ⟨[obsNodeU1, obsNodeV1], [obsWire1], 2, 3, 0⟩

/-- **SECTION 3 HEADLINE 1 (`theorem_synthetic_nonBeta_dl1_obstruction`)**:
    EXACT NECESSITY OF GLOBAL `FanIntervalDisjoint` (WELL-NESTED BOX BRACKETING) BEYOND LOCAL INVARIANTS!
    The 2-node synthetic `OpNet` `obsNet1` satisfies EVERY SINGLE local invariant (`OpNetFreshWF`,
    `HasExactRayCocycle`, `PosFanHasDupLam`, `FanTowerConsistent`, `OpNetNonBetaHalfBarrierInv`,
    and `1 ≤ w(beta(u))`), YET fires `dup_comm` with:
      - `p = 3 > 2 = q`, `y_in = 2 > 1 = beta(u)` (`¬ HalfBarrierScreened u.tower 2`, `base_surv`!), AND
      - `(pnQueryWire u v em)⁻¹(1) = 3/4`, giving `HasExactDSepStack _ 2` with `2 > 1 = dupLamCount u.tower`! -/
theorem theorem_synthetic_nonBeta_dl1_obstruction (bridgeOf : Nat → PosHomeo → PosHomeo) :
    OpNetFreshWF obsNet1 ∧ HasExactRayCocycle obsNet1 ∧ PosFanHasDupLam obsNet1 ∧
    FanTowerConsistent obsNet1 ∧ OpNetNonBetaHalfBarrierInv obsNet1 ∧
    (stepOpNet bridgeOf obsNet1 0 1).2 = some .comm ∧
    obsNodeV1.fanPt < obsWire1.weight.fwd obsNodeU1.fanPt ∧
    ¬ HalfBarrierScreened obsNodeU1.tower (obsWire1.weight.bwd obsNodeV1.fanPt) ∧
    (pnQueryWire obsNodeU1 obsNodeV1 obsWire1).bwd PosRat.one = PosRat.threeQuarters ∧
    HasExactDSepStack ((pnQueryWire obsNodeU1 obsNodeV1 obsWire1).bwd PosRat.one) 2 ∧
    obsNodeU1.dl < 2 := by
  have hu1_fp : obsNodeU1.fanPt = PosRat.three := by
    change (liftHomeo (PosHomeo.comp genx PosHomeo.id.inv)).fwd (genx.fwd PosRat.one) = PosRat.three
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]
    change PosRat.addNat 1 (genx.fwd PosRat.one) = PosRat.three
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_two]
  have hv1_fp : obsNodeV1.fanPt = PosRat.two := by
    change (liftHomeo (PosHomeo.comp PosHomeo.id PosHomeo.id.inv)).fwd (genx.fwd PosRat.one) = PosRat.two
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]
    exact PosRat.addNat_one_one
  have hu1_34 : obsNodeU1.fanWire.fwd PosRat.threeQuarters = PosRat.two := by
    change (liftHomeo (PosHomeo.comp genx PosHomeo.id.inv)).fwd (genx.fwd PosRat.threeQuarters) = PosRat.two
    rw [genx_eval_le_one PosRat.threeQuarters_le_one, PosRat.double_threeQuarters,
        ← PosRat.addNat_one_halfOne, liftHomeo_eval_addNat_one]
    change PosRat.addNat 1 (genx.fwd PosRat.halfOne) = PosRat.two
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne, PosRat.addNat_one_one]
  have hwf : OpNetFreshWF obsNet1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
      · decide
      · rcases List.mem_cons.mp h1 with rfl | h2
        · decide
        · cases h2
    · intro a ha b hb heq
      rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
      · rfl
      · rcases List.mem_cons.mp hb1 with rfl | hb2
        · cases heq
        · cases hb2
      · rcases List.mem_cons.mp ha1 with rfl | ha2
        · cases heq
        · cases ha2
      · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
        · rfl
        · cases hb2
        · cases ha2
        · cases ha2
    · intro e he k; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
      · cases h1
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => by cases h; decide, fun _ _ h => by cases h; decide⟩
      · cases h1
  have hray : HasExactRayCocycle obsNet1 := by
    refine ⟨⟨fun _ => 3, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro e he t _; rcases List.mem_cons.mp he with rfl | h1
      · rfl
      · cases h1
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases ht
        · cases h2
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases ht
        · cases h2
    · intro nd hnd _; rcases List.mem_cons.mp hnd with rfl | h1
      · exact ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨rfl, rfl⟩
        · cases h2
    · intro nd hnd _; rcases List.mem_cons.mp hnd with rfl | h1
      · rw [hu1_fp]; change PosRat.three < PosRat.addNat 3 PosRat.one
        have h4 : PosRat.addNat 3 PosRat.one = PosRat.four := by apply Quotient.sound; change _ = _; decide
        rw [h4]; exact PosRat.three_lt_four
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rw [hv1_fp]; change PosRat.two < PosRat.addNat 3 PosRat.one
          have h4 : PosRat.addNat 3 PosRat.one = PosRat.four := by apply Quotient.sound; change _ = _; decide
          rw [h4]; exact PosRat.lt_trans PosRat.two_lt_three PosRat.three_lt_four
        · cases h2
  have hpos : PosFanHasDupLam obsNet1 := by
    intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
    · decide
    · rcases List.mem_cons.mp h1 with rfl | h2
      · cases ht
      · cases h2
  have htw : FanTowerConsistent obsNet1 := by
    intro nd hnd _ t; rcases List.mem_cons.mp hnd with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · cases h2
  have hnb : OpNetNonBetaHalfBarrierInv obsNet1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact isExpanding_id
      · cases h1
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · exact ⟨by decide, PosRat.one, barrierPt_dupLam_zero genx PosHomeo.id, PosRat.le_refl _⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases ht
        · cases h2
    · intro nd hnd ht hd0; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · rcases List.mem_cons.mp h1 with rfl | h2
        · change (1 : Nat) = 0 at hd0; omega
        · cases h2
  have hlt : obsNodeV1.fanPt < obsWire1.weight.fwd obsNodeU1.fanPt := by
    change obsNodeV1.fanPt < obsNodeU1.fanPt; rw [hv1_fp, hu1_fp]; exact PosRat.two_lt_three
  have hne : obsWire1.weight.fwd obsNodeU1.fanPt ≠ obsNodeV1.fanPt :=
    fun h => PosRat.lt_irrefl _ (h ▸ hlt)
  have hcomm : (stepOpNet bridgeOf obsNet1 0 1).2 = some .comm := by
    have hfu : findOpNode obsNet1.nodes 0 = some obsNodeU1 := rfl
    have hfv : findOpNode obsNet1.nodes 1 = some obsNodeV1 := rfl
    have hfm : obsNet1.wires.find? (fun e => e.src == PortEndpoint.node 0 .p0 && e.dst == PortEndpoint.node 1 .p0) = some obsWire1 := rfl
    unfold stepOpNet stepOpStage1
    rw [hfu, hfv, hfm]
    dsimp only [obsNodeU1, obsNodeV1, obsWire1] at hne ⊢
    rw [if_neg hne]
  have hnotSc : ¬ HalfBarrierScreened obsNodeU1.tower (obsWire1.weight.bwd obsNodeV1.fanPt) := by
    change ¬ (obsNodeV1.fanPt ≤ PosRat.one ∨ False)
    rw [hv1_fp]; rintro (h21 | hf)
    · exact (PosRat.lt_iff_not_le.mp PosRat.one_lt_two) h21
    · exact hf
  have hq : (pnQueryWire obsNodeU1 obsNodeV1 obsWire1).bwd PosRat.one = PosRat.threeQuarters := by
    change obsNodeU1.fanWire.bwd (obsWire1.weight.bwd (obsNodeV1.fanWire.fwd PosRat.one)) = PosRat.threeQuarters
    change obsNodeU1.fanWire.bwd obsNodeV1.fanPt = PosRat.threeQuarters
    rw [hv1_fp, ← hu1_34, obsNodeU1.fanWire.bwd_fwd]
  have hds2 : HasExactDSepStack ((pnQueryWire obsNodeU1 obsNodeV1 obsWire1).bwd PosRat.one) 2 := by
    rw [hq]
    refine ⟨by decide, PosRat.threeQuarters_lt_one, Or.inr ?_, ?_⟩
    · intro _; rw [oneMinusInvPow2_one]; exact PosRat.halfOne_lt_threeQuarters
    · intro _; rw [oneMinusInvPow2_two]; exact PosRat.le_refl _
  exact ⟨hwf, hray, hpos, htw, hnb, hcomm, hlt, hnotSc, hq, hds2, by decide⟩

/-- Synthetic 2-node `Beta`-wire `OpNet`: `u : P` (`base=id, [LN x]`, `dl=1, beta=1, fanPt=3/2`)
    wired via contracting `w = X` to `v : N` (`base=id, []`, `dl=0, fanPt=1`). -/
def obsNodeU2 : OpNode := ⟨0, .posTag .dupPos, 1, dupLamFan PosHomeo.id genx, 0, [.dupLam genx]⟩
def obsNodeV2 : OpNode := ⟨1, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩
def obsWire2  : OpWire := ⟨.node 0 .p0, .node 1 .p0, genX⟩
def obsNet2   : OpNet  := ⟨[obsNodeU2, obsNodeV2], [obsWire2], 2, 3, 0⟩

/-- **SECTION 3 HEADLINE 2 (`theorem_synthetic_beta_contracting_wire_obstruction`)**:
    EXACT NECESSITY OF THE `P.0` WIRE-BARRIER INVARIANT `1 ≤ w(beta(P))` ACROSS `beta`!
    The 2-node synthetic `OpNet` `obsNet2` satisfies `OpNetFreshWF`, `HasExactRayCocycle`,
    `PosFanHasDupLam`, `FanTowerConsistent`, `1 ≤ beta(u)`, and `v.dl = 0`, YET because its
    contracting `beta`-like wire `w = X` violates `1 ≤ w(beta(u))` (`X(1) = 1/2 < 1`), it fires
    `dup_comm` with `p = 3/4 < 1 = q`, `hi = v` (`v.dl = 0` — violating BOTH `high_dl0 = 0` AND
    `HalfBarrierScreened`!), AND `HasExactDSepStack ((pnQueryWire).fwd 1) 2` (`2 > 0 = v.dl`)! -/
theorem theorem_synthetic_beta_contracting_wire_obstruction (bridgeOf : Nat → PosHomeo → PosHomeo) :
    OpNetFreshWF obsNet2 ∧ HasExactRayCocycle obsNet2 ∧ PosFanHasDupLam obsNet2 ∧
    FanTowerConsistent obsNet2 ∧
    obsNodeU2.betaPt = some PosRat.one ∧
    (stepOpNet bridgeOf obsNet2 0 1).2 = some .comm ∧
    obsWire2.weight.fwd obsNodeU2.fanPt = PosRat.threeQuarters ∧
    obsWire2.weight.fwd obsNodeU2.fanPt < obsNodeV2.fanPt ∧
    obsNodeV2.dl = 0 ∧
    ¬ HalfBarrierScreened obsNodeV2.tower (obsWire2.weight.fwd obsNodeU2.fanPt) ∧
    HasExactDSepStack ((pnQueryWire obsNodeU2 obsNodeV2 obsWire2).fwd PosRat.one) 2 := by
  have hu2_fp : obsNodeU2.fanPt = PosRat.threeHalves := by
    change (liftHomeo (PosHomeo.comp PosHomeo.id genx.inv)).fwd (genx.fwd PosRat.one) = PosRat.threeHalves
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]
    change PosRat.addNat 1 (genX.fwd PosRat.one) = PosRat.threeHalves
    rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one, PosRat.addNat_one_halfOne]
  have hp2 : obsWire2.weight.fwd obsNodeU2.fanPt = PosRat.threeQuarters := by
    change genX.fwd obsNodeU2.fanPt = PosRat.threeQuarters
    rw [hu2_fp, genX_eval_le_two (PosRat.le_of_lt PosRat.threeHalves_lt_two)]
    apply Quotient.sound; change 3 * 4 = 3 * (2 * 2); decide
  have hv2_fp : obsNodeV2.fanPt = PosRat.one := rfl
  have hlt : obsWire2.weight.fwd obsNodeU2.fanPt < obsNodeV2.fanPt := by
    rw [hp2, hv2_fp]; exact PosRat.threeQuarters_lt_one
  have hwf : OpNetFreshWF obsNet2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
      · decide
      · rcases List.mem_cons.mp h1 with rfl | h2
        · decide
        · cases h2
    · intro a ha b hb heq
      rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
      · rfl
      · rcases List.mem_cons.mp hb1 with rfl | hb2
        · cases heq
        · cases hb2
      · rcases List.mem_cons.mp ha1 with rfl | ha2
        · cases heq
        · cases ha2
      · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
        · rfl
        · cases hb2
        · cases ha2
        · cases ha2
    · intro e he k; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => nomatch h), by intro h; cases h⟩
      · cases h1
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => by cases h; decide, fun _ _ h => by cases h; decide⟩
      · cases h1
  have hray : HasExactRayCocycle obsNet2 := by
    let phi : PortEndpoint → Nat := fun ep => match ep with | .node 0 _ => 2 | _ => 1
    refine ⟨⟨phi, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro e he t ht; rcases List.mem_cons.mp he with rfl | h1
      · change genX.fwd (PosRat.addNat 2 t) = PosRat.addNat 1 t
        have h2 : PosRat.addNat 2 t = PosRat.addNat 1 (PosRat.addNat 1 t) := by rw [PosRat.addNat_add]
        rw [h2]
        exact genX_eval_addNat_one (PosRat.le_trans ht (PosRat.le_addNat 1 t))
      · cases h1
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases ht
        · cases h2
    · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
      · cases ht
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases ht
        · cases h2
    · intro nd hnd _; rcases List.mem_cons.mp hnd with rfl | h1
      · exact ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨rfl, rfl⟩
        · cases h2
    · intro nd hnd _; rcases List.mem_cons.mp hnd with rfl | h1
      · rw [hu2_fp]; change PosRat.threeHalves < PosRat.addNat 2 PosRat.one
        have h3 : PosRat.addNat 2 PosRat.one = PosRat.three := by apply Quotient.sound; change _ = _; decide
        rw [h3]; exact PosRat.lt_trans PosRat.threeHalves_lt_two PosRat.two_lt_three
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rw [hv2_fp]; change PosRat.one < PosRat.addNat 1 PosRat.one
          rw [PosRat.addNat_one_one]; exact PosRat.one_lt_two
        · cases h2
  have hpos : PosFanHasDupLam obsNet2 := by
    intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h1
    · decide
    · rcases List.mem_cons.mp h1 with rfl | h2
      · cases ht
      · cases h2
  have htw : FanTowerConsistent obsNet2 := by
    intro nd hnd _ t; rcases List.mem_cons.mp hnd with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · cases h2
  have hcomm : (stepOpNet bridgeOf obsNet2 0 1).2 = some .comm := by
    have hfu : findOpNode obsNet2.nodes 0 = some obsNodeU2 := rfl
    have hfv : findOpNode obsNet2.nodes 1 = some obsNodeV2 := rfl
    have hfm : obsNet2.wires.find? (fun e => e.src == PortEndpoint.node 0 .p0 && e.dst == PortEndpoint.node 1 .p0) = some obsWire2 := rfl
    unfold stepOpNet stepOpStage1
    rw [hfu, hfv, hfm]
    have hne2 : genX.fwd obsNodeU2.fanPt ≠ obsNodeV2.fanPt := fun h => PosRat.lt_irrefl _ (h ▸ hlt)
    dsimp only [obsNodeU2, obsNodeV2, obsWire2] at hne2 ⊢
    rw [if_neg hne2]
  have hds2 : HasExactDSepStack ((pnQueryWire obsNodeU2 obsNodeV2 obsWire2).fwd PosRat.one) 2 := by
    change HasExactDSepStack (obsWire2.weight.fwd obsNodeU2.fanPt) 2
    rw [hp2]
    refine ⟨by decide, PosRat.threeQuarters_lt_one, Or.inr ?_, ?_⟩
    · intro _; rw [oneMinusInvPow2_one]; exact PosRat.halfOne_lt_threeQuarters
    · intro _; rw [oneMinusInvPow2_two]; exact PosRat.le_refl _
  exact ⟨hwf, hray, hpos, htw, barrierPt_dupLam_zero PosHomeo.id genx, hcomm, hp2, hlt, rfl, fun h => h, hds2⟩


/-! ============================================================================
    SECTION 4: Assault 2 — Surviving `(H1)` (`RightmostLe(w_NB, id)`)
               Structural Algebraic Closure & Universal `NB`-Bridge Theorems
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

theorem theorem_conj_preserves_rightmostLe_id (v w : PosHomeo) :
    RightmostLe w PosHomeo.id → RightmostLe (PosHomeo.conj v w) PosHomeo.id := by
  intro hw
  rcases hw with heq | ⟨r, hge, a, har, hlt⟩
  · left; intro t; change v.fwd (w.fwd (v.bwd t)) = t; rw [heq]; exact v.fwd_bwd t
  · right
    refine ⟨v.fwd r, fun t ht => ?_, v.fwd a, v.strictMono har, fun t h1 h2 => ?_⟩
    · change v.fwd (w.fwd (v.bwd t)) = t
      have hbt : r ≤ v.bwd t := by have hm := v.bwd_mono ht; rwa [v.bwd_fwd] at hm
      rw [hge (v.bwd t) hbt]; exact v.fwd_bwd t
    · change v.fwd (w.fwd (v.bwd t)) < t
      have ha1 : a < v.bwd t := by have hm := v.bwd_strictMono h1; rwa [v.bwd_fwd] at hm
      have hr1 : v.bwd t < r := by have hm := v.bwd_strictMono h2; rwa [v.bwd_fwd] at hm
      have hstep : v.fwd (w.fwd (v.bwd t)) < v.fwd (v.bwd t) := v.strictMono (hlt (v.bwd t) ha1 hr1)
      rwa [v.fwd_bwd] at hstep

theorem rightmostLe_dOp_id {w : PosHomeo} (hw : RightmostLe w PosHomeo.id) :
    RightmostLe (dOp w) PosHomeo.id :=
  theorem_conj_preserves_rightmostLe_id genX w hw

theorem rightmostLe_dOpIter_id (k : Nat) {w : PosHomeo} (hw : RightmostLe w PosHomeo.id) :
    RightmostLe (dOpIter k w) PosHomeo.id := by
  induction k with
  | zero => exact hw
  | succ m ih => exact rightmostLe_dOp_id ih

/-- **SECTION 4 HEADLINE 1 (`theorem_opNet_singleL_exact_ray_rigidity`)**:
    UNIVERSAL ALL-`9/9`-RULES OPERATIONAL RAY-RIGIDITY ON CLOSED-UTLC SINGLE-`L` NORMAL FORMS!
    For EVERY closed UTLC term `ct`, EVERY schedule `sched` (even WITH arbitrary multi-`COMM`!),
    and BOTH `betaFreeBridge` and `nativeBetaBridge`: if the reduced `OpNet` contains a `lam` node
    `nd` with loop wire `em : nd.p1 -> nd.p2`, then `em.weight` fixes `[phi(nd.p0) + 2, ∞)`
    POINTWISE (`a_∞(em.weight) = 0` AND exact ray identity!) unconditionally! -/
theorem theorem_opNet_singleL_exact_ray_rigidity
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgePreservesRay bridgeOf)
    (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    let netF := (runOpSched bridgeOf (translateOpNet ct) sched).1
    ∃ phi : PortEndpoint → Nat,
      ∀ nd ∈ netF.nodes, nd.tag = .posTag .lam →
        ∀ em ∈ netF.wires, em.src = .node nd.id .p1 → em.dst = .node nd.id .p2 →
          ∀ t : PosRat, PosRat.one ≤ t →
            em.weight.fwd (PosRat.addNat (phi (.node nd.id .p0) + 1) t) =
            PosRat.addNat (phi (.node nd.id .p0) + 1) t := by
  have hinit := theorem_translateOpNet_invariants ct
  have hrun := theorem_runOpSched_all9_preserves_invariants bridgeOf hBr
    hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2.1 sched
  rcases hrun.2.1 with ⟨C⟩
  refine ⟨C.phi, fun nd hnd hlam em hem hsrc hdst t ht => ?_⟩
  have hl := C.lamLaw nd hnd hlam
  have hw := C.wireRay em hem t ht
  rwa [hsrc, hdst, hl.1, hl.2] at hw

/-- **SECTION 4 HEADLINE 2 (`theorem_nb_bridge_upper_envelope_and_below_one`)**:
    UNIVERSAL NATIVE-BETA BRIDGE DOMINANCE & STRICT SUB-`1` LAW:
      1. For EVERY `w : PosHomeo` whatsoever, `(nativeBetaBridge w).fwd 1 < 1` AND
         `1 < (nativeBetaBridge w).bwd 1`!
      2. For EVERY `w : PosHomeo` and EVERY `t ≥ 2`, `(nativeBetaBridge w).fwd t ≤ (betaFreeBridge w).fwd t`! -/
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

/-- **SECTION 4 HEADLINE 3 (`theorem_nbBridgeLoop_universal_rightmostLt_id`)**:
    UNIVERSAL `NB`-BRIDGE CANCELLATION & CONTRACTION LAW!
    For **EVERY** `B : PosHomeo` with `B.fwd 1 < 1` (in particular, `B = nativeBetaBridge w` for ANY
    `w : PosHomeo` — even arbitrarily expanding or non-`FixesGeOne`!):
      1. `FixesGeOne (nbBridgeLoop B)`;
      2. On `(mid (B.fwd 1) 1, 1)`, `B` and `B⁻¹` cancel IDENTICALLY to the universal contracting
         germ `t ↦ 2t - 1 < t`;
      3. Hence `RightmostLt (nbBridgeLoop B) PosHomeo.id 1` UNCONDITIONALLY! -/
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

/-- **SECTION 4 HEADLINE 4 (`theorem_nbBridgeTwist_preserves_rightmostLe_id`)**:
    UNIVERSAL TWISTED `NB`-BRIDGE CLOSURE!
    For EVERY `B : PosHomeo` with `B.fwd 1 < 1` AND EVERY `u : PosHomeo` with
    `FixesGeOne u ∧ RightmostLe u PosHomeo.id`:
      `FixesGeOne (nbBridgeTwist u B) ∧ RightmostLt (nbBridgeTwist u B) PosHomeo.id 1`! -/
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
  -- Find `a < 1` such that `∀ s, a < s → s < 1 → u.fwd s ≤ s`:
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

/-- **SECTION 4 HEADLINE 5 (`theorem_nbShiftBridge_universal_rightmostLt_id`)**:
    UNIVERSAL SHIFTED `NB`-BRIDGE SCREENING:
    For EVERY `m ≥ 1` and EVERY `FixesGeOne u` (**EVEN EXPANDING `u` SUCH AS `genKII = F_c⁻¹`!!**):
      `FixesGeOne (nbShiftBridge m u)` AND `RightmostLt (nbShiftBridge m u) PosHomeo.id 1`! -/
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

/-- **SECTION 4 HEADLINE 6 (`theorem_nbDiscardLow_vs_bfDiscard_asymmetry`)**:
    EXACT `NB` vs. `BF` DISCARD ASYMMETRY EXPLAINING WHY `EXP` COLLAPSES IN `NB` YET BREAKS `(H1)` IN `BF`!
      1. In `NB`, for EVERY `w` with `w.fwd 1 ≤ 1` and `RightmostLe w id`,
         `x_0 · nativeBetaBridge w = w` preserves `RightmostLe _ id` identically;
      2. In `BF`, `x_0^2 · betaFreeBridge X_0 = F_c⁻¹` (`genKII`), which satisfies
         `RightmostLt PosHomeo.id genKII 1` and `¬ RightmostLe genKII PosHomeo.id`! -/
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

-- Helper facts for `SingleLamNBBridgeExpr` (extending 58D's `SingleLamGenExpr` with ALL new NB-bridge ops!)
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
    have hdt2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt ht)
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

theorem genFc_rightmostLt_id : RightmostLt genFc PosHomeo.id PosRat.one :=
  ⟨genFc_fixesGeOne, PosRat.threeQuarters, PosRat.threeQuarters_lt_one,
   fun _ _ ht1 => genFc_strictly_contracts_below_one ht1⟩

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
  induction k with
  | zero => exact hw
  | succ m ih => exact dOp_fixesGeOne ih

theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := by
  intro t ht; change v.fwd (u.fwd t) = t; rw [hu t ht, hv t ht]

theorem iterateHomeo_fixesGeOne {w : PosHomeo} (hw : FixesGeOne w) (k : Nat) :
    FixesGeOne (iterateHomeo w k) := by
  induction k with
  | zero => intro _ _; rfl
  | succ m ih => exact comp_fixesGeOne ih hw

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
    rw [← dF.fwd_lt_iff, dF.fwd_bwd, hdF PosRat.halfOne (PosRat.le_refl _)]; exact hth
  have hlt1 : dF.bwd t < PosRat.one := PosRat.lt_trans hdFb_lt PosRat.halfOne_lt_one
  have h2lt1 : PosRat.double (dF.bwd t) < PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hdFb_lt
  rw [genx_eval_le_one (PosRat.le_of_lt hlt1), genx_eval_le_one (PosRat.le_of_lt h2lt1)]
  let u := PosRat.double (PosRat.double (dF.bwd t))
  have hu_le2 : u ≤ PosRat.two := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt h2lt1)
  by_cases hu1 : u ≤ PosRat.one
  · rw [liftHomeo_eval_le_one _ hu1]
    have hX1 : genX.fwd u = PosRat.double (dF.bwd t) := by rw [genX_eval_le_two hu_le2, PosRat.half_double]
    have hX2 : genX.fwd (PosRat.double (dF.bwd t)) = dF.bwd t := by
      rw [genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt h2lt1) (PosRat.le_of_lt PosRat.one_lt_two)), PosRat.half_double]
    rw [hX1, hX2, genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt hlt1) (PosRat.le_of_lt PosRat.one_lt_two))]
    have hq_le : PosRat.half (dF.bwd t) < PosRat.quarter := by
      rw [← PosRat.half_halfOne]; exact PosRat.half_lt_half.mpr hdFb_lt
    exact PosRat.lt_trans hq_le hqt
  · have h1u : PosRat.one < u := PosRat.lt_iff_not_le.mpr hu1
    rw [liftHomeo_eval_gt_one _ h1u]
    let s := PosRat.subOne u
    have hs_lt1 : s < PosRat.one := by
      rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1u, PosRat.addNat_one_one]
      exact PosRat.lt_of_le_of_ne hu_le2 (fun heq => by
        have h1 : PosRat.double (dF.bwd t) = PosRat.one := by
          have := congrArg PosRat.half heq; rw [PosRat.half_double, PosRat.half_two] at this; exact this
        exact PosRat.lt_irrefl _ (h1 ▸ h2lt1))
    have hXs : genX.fwd s = PosRat.half s := genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt hs_lt1) (PosRat.le_of_lt PosRat.one_lt_two))
    have hdF_lt : dF.fwd (PosRat.half s) < PosRat.halfOne := by
      have hhs_lt : PosRat.half s < PosRat.halfOne := by rw [← PosRat.half_one]; exact PosRat.half_lt_half.mpr hs_lt1
      have hm := dF.strictMono hhs_lt; rwa [hdF PosRat.halfOne (PosRat.le_refl _)] at hm
    have hstep : genx.fwd (genx.fwd (dF.fwd (PosRat.half s))) < PosRat.two := by
      rw [genx_eval_le_one (PosRat.le_of_lt (PosRat.lt_trans hdF_lt PosRat.halfOne_lt_one))]
      have h2lt1' : PosRat.double (dF.fwd (PosRat.half s)) < PosRat.one := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hdF_lt
      rw [genx_eval_le_one (PosRat.le_of_lt h2lt1'), ← PosRat.double_one]
      exact PosRat.double_lt_double.mpr h2lt1'
    have hmono : genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd s))))))) <
                 genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 PosRat.two))) := by
      rw [hXs]
      exact genX.strictMono (genX.strictMono (genX.strictMono ((PosRat.addNat_lt_addNat 1).mpr hstep)))
    have hrhs : genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 PosRat.two))) = PosRat.halfOne := by
      rw [genX_eval_addNat_one (PosRat.le_of_lt PosRat.one_lt_two),
          genX_eval_le_two (PosRat.le_refl _), PosRat.half_two,
          genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
    -- Even sharper: show `dF(half s) < t` directly via `half s < dF.bwd t`!
    have hs_lt_2b : s < PosRat.double (dF.bwd t) := by
      have hdt_half : PosRat.halfOne < PosRat.double (dF.bwd t) := by
        rw [← PosRat.double_lt_double, PosRat.double_halfOne]; exact h1u
      exact PosRat.subOne_double_lt_self hdt_half h2lt1
    have hhs_lt_b : PosRat.half s < dF.bwd t := by
      rw [← PosRat.double_lt_double, PosRat.double_half]; exact hs_lt_2b
    have hdF_lt_t : dF.fwd (PosRat.half s) < t := by
      have hm := dF.strictMono hhs_lt_b; rwa [dF.fwd_bwd] at hm
    -- Compute `genX^3(1 + x^2(v))` for `v = dF(half s) < t < 1/2`:
    let v := dF.fwd (PosRat.half s)
    have hv_half : v < PosRat.halfOne := PosRat.lt_trans hdF_lt_t hth
    have h2v_lt1 : PosRat.double v < PosRat.one := by
      rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hv_half
    have hxxv : genx.fwd (genx.fwd v) = PosRat.double (PosRat.double v) := by
      rw [genx_eval_le_one (PosRat.le_of_lt (PosRat.lt_trans hv_half PosRat.halfOne_lt_one)),
          genx_eval_le_one (PosRat.le_of_lt h2v_lt1)]
    change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd (dF.fwd (genX.fwd s))))))) < t
    rw [hXs]; change genX.fwd (genX.fwd (genX.fwd (PosRat.addNat 1 (genx.fwd (genx.fwd v))))) < t
    rw [hxxv]
    by_cases h4v1 : PosRat.one ≤ PosRat.double (PosRat.double v)
    · rw [genX_eval_addNat_one h4v1, genX_eval_le_two (PosRat.double_le_two_iff.mpr (PosRat.le_of_lt h2v_lt1)),
          PosRat.half_double, genX_eval_le_two (PosRat.le_trans (PosRat.le_of_lt h2v_lt1) (PosRat.le_of_lt PosRat.one_lt_two)),
          PosRat.half_double]
      exact hdF_lt_t
    · have h4v_lt1 : PosRat.double (PosRat.double v) < PosRat.one := PosRat.lt_iff_not_le.mpr h4v1
      have h14v_le2 : PosRat.addNat 1 (PosRat.double (PosRat.double v)) ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt h4v_lt1)
      rw [genX_eval_le_two h14v_le2]
      have hhlf_le1 : PosRat.half (PosRat.addNat 1 (PosRat.double (PosRat.double v))) ≤ PosRat.one :=
        PosRat.half_le_one_iff.mpr h14v_le2
      rw [genX_eval_le_two (PosRat.le_trans hhlf_le1 (PosRat.le_of_lt PosRat.one_lt_two))]
      have hq_le_half : PosRat.half (PosRat.half (PosRat.addNat 1 (PosRat.double (PosRat.double v)))) ≤ PosRat.halfOne := by
        rw [← PosRat.half_one]; exact PosRat.half_le_half.mpr hhlf_le1
      rw [genX_eval_le_two (PosRat.le_trans hq_le_half (PosRat.le_trans PosRat.halfOne_le_one (PosRat.le_of_lt PosRat.one_lt_two)))]
      have hle_q : PosRat.half (PosRat.half (PosRat.half (PosRat.addNat 1 (PosRat.double (PosRat.double v))))) ≤ PosRat.quarter := by
        rw [← PosRat.half_halfOne]; exact PosRat.half_le_half.mpr hq_le_half
      exact PosRat.lt_of_le_of_lt hle_q hqt

structure SubOneHomeo where
  h : PosHomeo
  h_one_le : h.fwd PosRat.one ≤ PosRat.one

structure StrictSubOneHomeo where
  h : PosHomeo
  h_one_lt : h.fwd PosRat.one < PosRat.one

structure FixesGeOneHomeo where
  h : PosHomeo
  h_fix : FixesGeOne h

/-- **SPRINT 59D EXTENDED OPERATIONAL ALGEBRA `SingleLamNBBridgeExpr`**:
    Extends Sprint 58D's `SingleLamGenExpr` with ALL FOUR newly proved Native-Beta bridge operators
    (`.nbBridgeLoop`, `.nbBridgeTwist`, `.nbShiftBridge`, `.nbDiscardLow`), covering arbitrary
    multi-`COMM` outer bridges `B` with `B(1) < 1` AND arbitrary `FixesGeOne` shifts! -/
inductive SingleLamNBBridgeExpr : Type
  | id            : SingleLamNBBridgeExpr
  | fc            : SingleLamNBBridgeExpr
  | expLam        : SingleLamNBBridgeExpr
  | liftD         : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | compC         : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | inlineComp    : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | pr6U          : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | gMiniU        : Nat → SingleLamNBBridgeExpr
  | iterC         : Nat → SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | kRet          : Nat → SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | hop           : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | commConj      : SubOneHomeo → SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | dupSelf       : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr
  | nbBridgeLoop  : StrictSubOneHomeo → SingleLamNBBridgeExpr
  | nbBridgeTwist : SingleLamNBBridgeExpr → StrictSubOneHomeo → SingleLamNBBridgeExpr
  | nbShiftBridge : Nat → FixesGeOneHomeo → SingleLamNBBridgeExpr
  | nbDiscardLow  : SingleLamNBBridgeExpr → SingleLamNBBridgeExpr

def SingleLamNBBridgeExpr.evalNB : SingleLamNBBridgeExpr → PosHomeo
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
  | .nbBridgeLoop B => S8S10.OperationalHalfBarrierAndH1Siege59D.nbBridgeLoop B.h
  | .nbBridgeTwist u B => S8S10.OperationalHalfBarrierAndH1Siege59D.nbBridgeTwist u.evalNB B.h
  | .nbShiftBridge m u => S8S10.OperationalHalfBarrierAndH1Siege59D.nbShiftBridge (m + 1) u.h
  | .nbDiscardLow e => PosHomeo.comp genx (nativeBetaBridge e.evalNB)

/-- **SECTION 4 HEADLINE 7 (`theorem_singleLamNBBridge_universal_H1`)**:
    UNIVERSAL SURVIVING `(H1)` INVARIANT ON `SingleLamNBBridgeExpr` (ZERO `Classical.choice`!):
    For EVERY `e : SingleLamNBBridgeExpr` (covering ALL of Sprint 58D's `SingleLamGenExpr`,
    `utEqExp_H2(k)` (`∀ k ≥ 3`), arbitrary `SubOneHomeo` `COMM`-conjugations, AND all four new
    `NB`-bridge operators `nbBridgeLoop`, `nbBridgeTwist`, `nbShiftBridge`, `nbDiscardLow`):
      1. `FixesGeOne e.evalNB`;
      2. `RightmostLe e.evalNB PosHomeo.id`;
      3. `¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t)`! -/
theorem theorem_singleLamNBBridge_universal_H1 (e : SingleLamNBBridgeExpr) :
    FixesGeOne e.evalNB ∧
    RightmostLe e.evalNB PosHomeo.id ∧
    ¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t) := by
  have hconjFix : ∀ (v : SubOneHomeo) (w : PosHomeo), FixesGeOne w → FixesGeOne (PosHomeo.conj v.h w) := by
    intro v w hw t ht
    change v.h.fwd (w.fwd (v.h.bwd t)) = t
    have hbt : PosRat.one ≤ v.h.bwd t := by
      have hm := v.h.bwd_mono (PosRat.le_trans v.h_one_le ht); rwa [v.h.bwd_fwd] at hm
    rw [hw (v.h.bwd t) hbt, v.h.fwd_bwd]
  have hmain : ∀ x : SingleLamNBBridgeExpr, FixesGeOne x.evalNB ∧ RightmostLe x.evalNB PosHomeo.id := by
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
      | succ m ihm => exact rightmostLe_comp_id ihm hr
    | kRet k a ih => exact ⟨dOpIter_fixesGeOne (k + 2) ih.1, rightmostLe_dOpIter_id (k + 2) ih.2⟩
    | hop a ih => exact ⟨dOp_fixesGeOne ih.1, rightmostLe_dOp_id ih.2⟩
    | commConj v a ih => exact ⟨hconjFix v _ ih.1, theorem_conj_preserves_rightmostLe_id v.h _ ih.2⟩
    | dupSelf a ih => exact ⟨comp_fixesGeOne ih.1 ih.1, rightmostLe_comp_id ih.2 ih.2⟩
    | nbBridgeLoop B =>
      have h := theorem_nbBridgeLoop_universal_rightmostLt_id B.h B.h_one_lt
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2.2⟩⟩
    | nbBridgeTwist u B ihu =>
      have h := theorem_nbBridgeTwist_preserves_rightmostLe_id u.evalNB B.h B.h_one_lt ihu.1 ihu.2
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2⟩⟩
    | nbShiftBridge m u =>
      have h := theorem_nbShiftBridge_universal_rightmostLt_id (m + 1) (by omega) u.h u.h_fix
      exact ⟨h.1, Or.inr ⟨PosRat.one, h.2⟩⟩
    | nbDiscardLow a ih =>
      have ha1 : a.evalNB.fwd PosRat.one ≤ PosRat.one := by
        rw [ih.1 PosRat.one (PosRat.le_refl _)]; exact PosRat.le_refl _
      have hd := theorem_nbDiscardLow_vs_bfDiscard_asymmetry.1 a.evalNB ha1 ih.2
      exact ⟨fun t ht => by change (PosHomeo.comp genx (nativeBetaBridge a.evalNB)).fwd t = t; rw [hd.1 t]; exact ih.1 t ht, hd.2⟩
  have he := hmain e
  refine ⟨he.1, he.2, fun hEq => ?_⟩
  have hrev := theorem_nbDiscardLow_vs_bfDiscard_asymmetry.2.2.1
  have hrmK : RightmostLe genKII PosHomeo.id := by
    rcases he.2 with h1 | ⟨r, hge, a, har, hlt⟩
    · left; intro t; rw [← hEq t, h1 t]
    · right; refine ⟨r, fun t ht => by rw [← hEq t, hge t ht], a, har, fun t h1 h2 => by rw [← hEq t]; exact hlt t h1 h2⟩
  exact not_rightmostLe_of_rightmostLt_rev hrev hrmK


/-! ============================================================================
    SECTION 5: Pure-Kernel Zero-Postulate (`∅`-Postulate!) Concrete `S8Net`
               Certifications for Sprint 59D Witnesses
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
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.threeSixteenths : Dyad := ⟨3, 4⟩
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

def s8RunBothSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  let net0 := s8CompileNet t
  ((s8Run false n net0).bind (s8SingleLInspect pts),
   (s8Run true n net0).bind (s8SingleLInspect pts))

def s8RunBothHeadPN (t : UTTerm) (st : Nat) :=
  let net0 := s8CompileNet t
  ((s8Run false st net0).bind s8HeadPNInspect,
   (s8Run true st net0).bind s8HeadPNInspect)

-- Sprint 59D Concrete Closed-UTLC Witnesses!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))

def utKRet : Nat → UTTerm → UTTerm
  | 0, t => t
  | k + 1, t => .app (.lam (utLift 1 (utKRet k t))) utI

/-- `utT23_nbBridge = λx. k_ret(1, λy. y I) (K x)` (`ast=16, st=10, 0 COMM`):
    NB produces contracting `dOp(F_c)` (`3/8 -> 1/4`) while BF produces `id`! -/
def utT23_nbBridge : UTTerm :=
  .lam (.app (utKRet 1 (.lam (.app (.var 0) utI))) (.app utK (.var 0)))

/-- `UT_S509 = λa. λb. a (a b)`? Exact `c53d.UT_S509 = [[[[1, [1, 0]]]], [[[1, [[[0, 0]], [1]]]]]]`. -/
def utS509 : UTTerm :=
  .app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
       (.lam (.lam (.app (.var 1) (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1))))))

/-- `utS509_Kx_I = λx. (UT_S509 (K x)) I` (`ast=29, st=33, 1 COMM`):
    NB obeys `(H1)` (`3/8 -> 1/4, 1/2 -> 1/2`) while BF REFUTES `(H1)` (`3/8 -> 5/8, 1/2 -> 3/4`)! -/
def utS509_Kx_I : UTTerm :=
  .lam (.app (.app utS509 (.app utK (.var 0))) utI)

/-- `utAdv_Capture_k2 = D (λx. (λz. λa. λb. z z) (λy. x))` (`ast=15`):
    Nested `j = 2` variable-capture stress test for `HalfBarrierScreened` (steps 6 & 18: `gi = 3/8 <= 1/2`)! -/
def utAdv_Capture_k2 : UTTerm :=
  .app utD (.lam (.app (.lam (.lam (.lam (.app (.var 2) (.var 2))))) (.lam (.var 1))))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 400000 in
/-- **SECTION 5 WITNESS 1 (`theorem_kernel_cert_utT23_nbBridge`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of `utT23_nbBridge` (`ast=16, st=10, 0 COMM`, root=`id`):
    NB contracts `(1/4, 3/8, 1/2, 1) -> (1/8, 1/4, 1/2, 1)` (`dOp(F_c)`), while BF = `id`! -/
theorem theorem_kernel_cert_utT23_nbBridge :
    utT23_nbBridge.isClosed = true ∧ utT23_nbBridge.astSize = 16 ∧
    s8RunBothSingleL utT23_nbBridge 10 (Dyad.quarter, Dyad.threeEighths, Dyad.half, Dyad.one) =
      (some (true, 0, (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩)),
       some (true, 0, (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩))) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 600000 in
/-- **SECTION 5 WITNESS 2 (`theorem_kernel_cert_utS509_Kx_I_nb_vs_bf_H1`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate `COMM = 1` `(H1)` NB-vs-BF separation (`ast=29, st=33, 1 COMM`, root=`id`):
      - NB loop at `(1/4, 3/8, 1/2, 1)` = `(1/64, 1/4, 1/2, 1)` (CONTRACTS at `1/2`, obeying `(H1)`!)
      - BF loop at `(1/4, 3/8, 1/2, 1)` = `(1/8, 5/8, 3/4, 1)` (EXPANDS at `1/2 -> 3/4`, refuting `(H1)` in BF!) -/
theorem theorem_kernel_cert_utS509_Kx_I_nb_vs_bf_H1 :
    utS509_Kx_I.isClosed = true ∧ utS509_Kx_I.astSize = 29 ∧
    s8RunBothSingleL utS509_Kx_I 33 (Dyad.quarter, Dyad.threeEighths, Dyad.half, Dyad.one) =
      (some (true, 1, (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 6⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩)),
       some (true, 1, (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨5, 3⟩, ⟨3, 2⟩, ⟨1, 0⟩))) :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 500000 in
/-- **SECTION 5 WITNESS 3 (`theorem_kernel_cert_utAdv_Capture_k2_half_barrier`)** (`∅` POSTULATES!):
    Pure-kernel zero-postulate certification of adversarial `j = 2` nested variable capture
    `utAdv_Capture_k2` (`ast=15`) at BOTH live `dup_comm` steps (`st = 7` and `st = 18`):
      - Step `7` (`COMM 0 -> 1`): `p = 5/2 > 3/2 = q`, `gi = 3/8 <= 1/2` (`d_sep = 1`) in BOTH NB & BF;
      - Step `18` (`COMM 1 -> 2`): `p = 19/16 > 3/4 = q`, `gi = 3/8 <= 1/2` (`d_sep = 1`) in BOTH NB & BF! -/
theorem theorem_kernel_cert_utAdv_Capture_k2_half_barrier :
    utAdv_Capture_k2.isClosed = true ∧ utAdv_Capture_k2.astSize = 15 ∧
    s8RunBothHeadPN utAdv_Capture_k2 7 =
      (some (0, ⟨5, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩),
       some (0, ⟨5, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩)) ∧
    s8RunBothHeadPN utAdv_Capture_k2 18 =
      (some (1, ⟨19, 4⟩, ⟨3, 2⟩, ⟨35, 4⟩, ⟨3, 3⟩),
       some (1, ⟨19, 4⟩, ⟨3, 2⟩, ⟨35, 4⟩, ⟨3, 3⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 6: Track 59D Crown Master Theorem (100% ZERO `Classical.choice`!)
    ============================================================================ -/

/-- **TRACK 59D CROWN MASTER THEOREM (`track59d_operational_half_barrier_and_h1_siege_master`)**:
    Unconditionally certifies all Sprint 59D breakthroughs in ONE zero-`Classical.choice` theorem:
      1. Closed-form equivalence `HalfBarrierScreened steps y <-> y <= barrierPt (evalFanTower base steps) dl`
         and direct ceiling `1 <= d <= dupLamCount`;
      2. ALL `9/9` concrete S8S10 `OpNet` rules (BOTH `betaFreeBridge` & `nativeBetaBridge`) preserve
         `OpNetFreshWF`, `HasExactRayCocycle` (`w(phi+t) = phi'+t` & `fanPt < phi+1`), `PosFanHasDupLam`,
         and `FanTowerConsistent` from `translateOpNet ct`;
      3. ALL `8/9` `NonBeta` rules preserve `OpNetNonBetaHalfBarrierInv` and unconditionally close
         `HalfBarrierScreened` + `1 <= d <= dupLamCount` on ALL `v.dl = 0` collisions;
      4. Both minimal 2-node synthetic `OpNet` obstructions (`obsNet1` & `obsNet2`) prove exact necessity
         of `FanIntervalDisjoint` (beyond local invariants) and `1 <= w(beta(P))` (across `beta`);
      5. Operational `9/9`-rule single-`L` ray rigidity (`w_L` fixes `[phi(L.0)+2, infty)`) +
         universal `NB`-bridge theorems (`B_NB(1) < 1`, `B_NB <= B_BF` on `[2, infty)`,
         `nbBridgeLoop`, `nbBridgeTwist`, `nbShiftBridge`, `nbDiscardLow` vs BF `genKII` asymmetry);
      6. Universal surviving `(H1)` law on `SingleLamNBBridgeExpr` (`FixesGeOne /\ RightmostLe _ id`);
      7. Pure-kernel zero-postulate `S8Net` certifications of `utT23_nbBridge`, `utS509_Kx_I`, & `utAdv_Capture_k2`! -/
theorem track59d_operational_half_barrier_and_h1_siege_master :
    -- 1. Closed-form `HalfBarrierScreened <-> y <= barrierPt` & direct `d <= dupLamCount`
    (∀ (base : PosHomeo) (steps : List FanStep) (y : PosRat),
      HalfBarrierScreened steps y ↔
      ∃ b : PosRat, barrierPt (evalFanTower base steps) (dupLamCount steps) = some b ∧ y ≤ b) ∧
    (∀ (fw : PosHomeo) (dl : Nat) (y b : PosRat), barrierPt fw dl = some b → y ≤ b →
      1 ≤ dl ∧ ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack (fw.bwd y) d) ∧
    -- 2. ALL 9/9 S8S10 rules (BOTH `betaFreeBridge` & `nativeBetaBridge`) preserve ExactRay + PosFanHasDupLam
    (∀ (bridgeOf : Nat → PosHomeo → PosHomeo), BridgePreservesRay bridgeOf →
      ∀ (ct : ClosedTerm) (sched : List (Nat × Nat)),
        let netF := (runOpSched bridgeOf (translateOpNet ct) sched).1
        OpNetFreshWF netF ∧ HasExactRayCocycle netF ∧ PosFanHasDupLam netF ∧ FanTowerConsistent netF) ∧
    BridgePreservesRay (fun _ => betaFreeBridge) ∧
    BridgePreservesRay (fun _ => nativeBetaBridge) ∧
    -- 3. ALL 8/9 NonBeta rules close `OpNetNonBetaHalfBarrierInv` & all `v.dl = 0` collisions
    (∀ (bridgeOf : Nat → PosHomeo → PosHomeo), BridgePreservesRay bridgeOf →
      ∀ (ct : ClosedTerm) (sched : List (Nat × Nat)),
        IsNonBetaTrace bridgeOf (translateOpNet ct) sched →
        let netF := (runOpSched bridgeOf (translateOpNet ct) sched).1
        OpNetNonBetaHalfBarrierInv netF ∧
        ∀ u v : OpNode, ∀ em : OpWire,
          u ∈ netF.nodes → v ∈ netF.nodes → em ∈ netF.wires →
          u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → v.dl = 0 →
          v.fanPt < em.weight.fwd u.fanPt ∧
          HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
          1 ≤ u.dl ∧
          ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) ∧
    -- 4. Minimal 2-node synthetic `OpNet` obstructions (necessity of `FanIntervalDisjoint` & `1 <= w(beta(P))`)
    (OpNetNonBetaHalfBarrierInv obsNet1 ∧
      ¬ HalfBarrierScreened obsNodeU1.tower (obsWire1.weight.bwd obsNodeV1.fanPt) ∧
      HasExactDSepStack ((pnQueryWire obsNodeU1 obsNodeV1 obsWire1).bwd PosRat.one) 2) ∧
    (HasExactRayCocycle obsNet2 ∧ obsNodeV2.dl = 0 ∧
      ¬ HalfBarrierScreened obsNodeV2.tower (obsWire2.weight.fwd obsNodeU2.fanPt) ∧
      HasExactDSepStack ((pnQueryWire obsNodeU2 obsNodeV2 obsWire2).fwd PosRat.one) 2) ∧
    -- 5. Universal `NB`-bridge `(H1)` laws & `SingleLamNBBridgeExpr` closure
    (∀ w : PosHomeo, (nativeBetaBridge w).fwd PosRat.one < PosRat.one ∧
      ∀ t : PosRat, PosRat.two ≤ t → (nativeBetaBridge w).fwd t ≤ (betaFreeBridge w).fwd t) ∧
    (∀ B : PosHomeo, B.fwd PosRat.one < PosRat.one → RightmostLt (nbBridgeLoop B) PosHomeo.id PosRat.one) ∧
    (∀ e : SingleLamNBBridgeExpr, FixesGeOne e.evalNB ∧ RightmostLe e.evalNB PosHomeo.id ∧
      ¬ (∀ t : PosRat, e.evalNB.fwd t = genKII.fwd t)) ∧
    -- 6. Pure-kernel zero-postulate `S8Net` witnesses
    (s8RunBothSingleL utS509_Kx_I 33 (Dyad.quarter, Dyad.threeEighths, Dyad.half, Dyad.one) =
      (some (true, 1, (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 6⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩)),
       some (true, 1, (⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 3⟩, ⟨5, 3⟩, ⟨3, 2⟩, ⟨1, 0⟩)))) ∧
    (s8RunBothHeadPN utAdv_Capture_k2 7 =
      (some (0, ⟨5, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩),
       some (0, ⟨5, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩, ⟨3, 3⟩))) :=
  ⟨theorem_halfBarrierScreened_iff_le_barrierPt,
   theorem_barrierPt_implies_exact_dSep_le_dupLam,
   fun br hBr ct sc =>
     let h0 := theorem_translateOpNet_invariants ct
     theorem_runOpSched_all9_preserves_invariants br hBr h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 sc,
   betaFreeBridge_preservesRay,
   nativeBetaBridge_preservesRay,
   fun br hBr ct sc htr =>
     let h := theorem_runOpSched_nonBeta8_closes_dl0_and_first_comm br hBr ct sc htr
     ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩,
   ⟨(theorem_synthetic_nonBeta_dl1_obstruction (fun _ => nativeBetaBridge)).2.2.2.2.1,
    (theorem_synthetic_nonBeta_dl1_obstruction (fun _ => nativeBetaBridge)).2.2.2.2.2.2.2.1,
    (theorem_synthetic_nonBeta_dl1_obstruction (fun _ => nativeBetaBridge)).2.2.2.2.2.2.2.2.2.1⟩,
   ⟨(theorem_synthetic_beta_contracting_wire_obstruction (fun _ => nativeBetaBridge)).2.1,
    (theorem_synthetic_beta_contracting_wire_obstruction (fun _ => nativeBetaBridge)).2.2.2.2.2.2.2.2.1,
    (theorem_synthetic_beta_contracting_wire_obstruction (fun _ => nativeBetaBridge)).2.2.2.2.2.2.2.2.2.1,
    (theorem_synthetic_beta_contracting_wire_obstruction (fun _ => nativeBetaBridge)).2.2.2.2.2.2.2.2.2.2⟩,
   fun w => ⟨(theorem_nb_bridge_upper_envelope_and_below_one w).1,
             (theorem_nb_bridge_upper_envelope_and_below_one w).2.2⟩,
   fun B hB => (theorem_nbBridgeLoop_universal_rightmostLt_id B hB).2.2,
   theorem_singleLamNBBridge_universal_H1,
   theorem_kernel_cert_utS509_Kx_I_nb_vs_bf_H1.2.2,
   theorem_kernel_cert_utAdv_Capture_k2_half_barrier.2.2.1⟩

end S8S10.OperationalHalfBarrierAndH1Siege59D
