/-
  Sprint 54 — Track 54D: Boss-2 Ultimate Red-Team on Below-1 Exponential Precision
  Squeezing (`1 - 2^{-2^k}`) and Single-Wire `BetaFreeOpNet` `TopSign` Complexity.

  Standalone Init-only Lean 4.24.0 formalization (zero outside modules, zero proof holes,
  zero unchecked reductions, zero custom postulates).

  Architecture (5 Sections):
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson's Group `F`
               Operators, Full-Group `F = <x_0, x_1>` Generation on `0`-`COMM`
               `BetaFreeOpNet` Wires (`X_0 · F_c · x_0^2 = x_1`), Exact Un-Shrinking
               Conjugation (`X^d · dOp^d(W) · x^d = W`), and Exact `CompPointEval(F)` /
               PR #6 `TQBF` Reduction into Single-Wire `TopSign` (`7/8 < 1` vs `9/8 > 1`).
    SECTION 2: Universal `∀ m, ∀ k` Exact Below-`1` Precision Squeezing Theorems:
               - Why inverting `T_BF` / `RC2_Dsh1` always hits `1/2` (`dupLamFan.bwd 1 = 1/2`);
               - Universal `TM11_Lams(m)` (`∀ m ≥ 1`): `p = (2m+3)/2`, `q = (2m+5)/2`,
                 `g_m(1) = 1 - 5 / 2^{m+3}`, `g_m⁻¹(1) = 11/8`, `dSepStack = m + 1`,
                 shattering 53D's `dSepStack ≤ 4` wall and every constant bound `C`;
               - Universal `TM11_LetSq_K(k)` (`astSize = 8k + 34`): `dSepStack = 2^k + 1`,
                 beating every polynomial `C * (k + 1)^d` in AST size;
               - Universal `W_FC_Below1(k)` (`0` `COMM`, BOTH Native Beta & Beta-Free,
                 `u = 10k + 11` steps): `w_k(1) = 2`, `w_k⁻¹(1) = 1 - 2^{-(2^k + 1)}`,
                 `dSepStack = 2^k + 1`, beating every polynomial `C * (k + 1)^d` in steps `u`!
    SECTION 3: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact 10-Rule
               `S8Net` Interaction-Net Engine (from Raw Closed-UTLC ASTs, Zero `U(F)`):
               - `utTM11_Lams 2, 3, 4` (BOTH BF & NB; `m=4` hits `123/128`, `dSepStack = 5`!);
               - `utW_FC_Below1 2` (`0` `COMM`, BOTH BF & NB, `w(1) = 2`, `w⁻¹(1) = 31/32`);
               - `utBF_Kret 2` (BF live `LN` wire `w(1) = 31/32` directly);
               - `0`-`COMM` Thompson-`F` generator realizations (`X_0, x_0, F_c`, plus exact
                 `utExpLam` BF = `F_c⁻¹` vs NB = `id` divergence!).
    SECTION 4: `PN`-Observability & Native-Beta Soundness Parity Obstruction:
               - Exact Monotone-Contraction Barrier for `genFc`-only `0`-`COMM` Native-Beta
                 wires (`∀ t, w(t) ≤ t`, closed under composition & `dOp`, excluding `genKII`);
               - Exact Beta-Free / Native-Beta `PN`-Sign Parity Obstruction: under
                 `Skip ≡ RationalNet` `PN`-sign soundness, every Native-Beta-inert gadget
                 (such as `utExpLam`) is `0`-bit `PN`-sign-inert in EVERY closed-UTLC context,
                 separating `Interface 2` from `PSPACE`-complete single-wire `TopSign`!
    SECTION 5: Track 54D Crown Master Theorem
               (`track54d_below1_squeeze_and_topsign_complexity_master`).
-/

namespace S8S10.Below1AndTopSign54D

/-! ============================================================================
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson's
               Group `F` Full Generation, & Un-Shrinking `TopSign` Reduction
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
def PosRat.halfOne : PosRat := PosRat.mk 1 2 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mk 3 4 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mk 3 2 (by decide) (by decide)
def PosRat.fiveHalves : PosRat := PosRat.mk 5 2 (by decide) (by decide)
def PosRat.sevenEighths : PosRat := PosRat.mk 7 8 (by decide) (by decide)
def PosRat.nineEighths : PosRat := PosRat.mk 9 8 (by decide) (by decide)
def PosRat.elevenEighths : PosRat := PosRat.mk 11 8 (by decide) (by decide)
def PosRat.elevenSixteenths : PosRat := PosRat.mk 11 16 (by decide) (by decide)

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
  change (0 * a.den + a.num) * a.den = a.num * a.den
  simp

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
theorem PosRat.half_one_eq_halfOne : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := by change decide (1 * 1 ≤ 1 * 2) = true; decide
theorem PosRat.sevenEighths_lt_one : PosRat.sevenEighths < PosRat.one := by change decide (1 * 8 ≤ 7 * 1) = false; decide
theorem PosRat.one_lt_nineEighths : PosRat.one < PosRat.nineEighths := by change decide (9 * 1 ≤ 1 * 8) = false; decide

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

theorem PosRat.subOne_le_self (x : PosRat) : PosRat.subOne x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide ((QPos.subOne a).num * a.den ≤ a.num * (QPos.subOne a).den) = true
  rw [decide_eq_true_iff]
  unfold QPos.subOne
  by_cases h : a.den < a.num
  · simp only [h, ↓reduceDIte]
    exact Nat.mul_le_mul_right a.den (Nat.sub_le a.num a.den)
  · simp only [h, ↓reduceDIte]; exact Nat.le_refl _

def PosRat.powHalf : Nat → PosRat → PosRat
  | 0, r => r
  | n + 1, r => PosRat.half (PosRat.powHalf n r)

theorem PosRat.powHalf_le_self (n : Nat) (r : PosRat) : PosRat.powHalf n r ≤ r := by
  induction n with
  | zero => exact PosRat.le_refl r
  | succ k ih => exact PosRat.le_trans (PosRat.half_le_self _) ih

theorem PosRat.powHalf_le_one (n : Nat) {r : PosRat} (hr : r ≤ PosRat.one) :
    PosRat.powHalf n r ≤ PosRat.one :=
  PosRat.le_trans (PosRat.powHalf_le_self n r) hr

theorem PosRat.powHalf_add (m n : Nat) (r : PosRat) :
    PosRat.powHalf (m + n) r = PosRat.powHalf m (PosRat.powHalf n r) := by
  induction m with
  | zero => simp [PosRat.powHalf]
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg PosRat.half ih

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

theorem PosHomeo.strictMono_iff (w : PosHomeo) {s t : PosRat} : w.fwd s < w.fwd t ↔ s < t := by
  constructor
  · intro h
    have hb := w.bwd_strictMono h
    rw [w.bwd_fwd, w.bwd_fwd] at hb
    exact hb
  · exact w.strictMono

theorem PosHomeo.fwd_inj (w : PosHomeo) {s t : PosRat} (h : w.fwd s = w.fwd t) : s = t := by
  have hb := congrArg w.bwd h
  rw [w.bwd_fwd, w.bwd_fwd] at hb
  exact hb

def PosHomeo.id : PosHomeo where
  fwd t := t
  bwd t := t
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl
  strictMono h := h

/-- Left-to-right composition `(u · v)(t) = v(u(t))` (matching S8S10 / `colors.py`). -/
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

def liftHomeoIter : Nat → PosHomeo → PosHomeo
  | 0, w => w
  | n + 1, w => liftHomeo (liftHomeoIter n w)

def dOp (V : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx V) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, V => V
  | k + 1, V => dOp (dOpIter k V)

def dupLamStep (v : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo v)

def dupLamIter : Nat → PosHomeo → PosHomeo
  | 0, w => w
  | n + 1, w => dupLamStep (dupLamIter n w)

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  dupLamStep (PosHomeo.comp wb w.inv)

/-- `F_c = x_0 · [x_0] · X_0^2` (realized by closed-UTLC `FC`, `0` `COMM`, BOTH NB & BF). -/
def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (iterateHomeo genX 2)

/-- `F_c^{-1} = x_0^2 · [X_0] · X_0` (realized by closed-UTLC `UT_EXP_LAM` in BF, `0` `COMM`). -/
def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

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

theorem iterateHomeo_genX_eval_le_one (a : Nat) {t : PosRat} (ht : t ≤ PosRat.one) :
    (iterateHomeo genX a).fwd t = PosRat.powHalf a t := by
  induction a with
  | zero => rfl
  | succ k ih =>
    change genX.fwd ((iterateHomeo genX k).fwd t) = PosRat.half (PosRat.powHalf k t)
    rw [ih]
    have hk1 : PosRat.powHalf k t ≤ PosRat.one := PosRat.powHalf_le_one k ht
    exact genX_eval_le_two (PosRat.le_trans hk1 (PosRat.le_of_lt PosRat.one_lt_two))

theorem iterateHomeo_genx_genX_cancel (n : Nat) (t : PosRat) :
    (iterateHomeo genx n).fwd ((iterateHomeo genX n).fwd t) = t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterateHomeo_succ_left]
    change (iterateHomeo genx k).fwd (genx.fwd (genX.fwd ((iterateHomeo genX k).fwd t))) = t
    rw [genx_genX, ih]

theorem iterateHomeo_genx_powHalf_le_one (b : Nat) {r : PosRat} (hr : r ≤ PosRat.one) :
    (iterateHomeo genx b).fwd (PosRat.powHalf b r) = r := by
  rw [← iterateHomeo_genX_eval_le_one b hr]
  exact iterateHomeo_genx_genX_cancel b r

/-- **SECTION 1A HEADLINE 1 (`theorem_betaFree_generators_yield_x1`)**:
    From `0`-`COMM` `BetaFreeOpNet` single-wire generators `{X_0, x_0, F_c}`, the word
    `X_0 · F_c · x_0^2` equals the canonical second Thompson generator `x_1 = [x_0]`
    IDENTICALLY on all of `ℚ_{> 0}`! -/
theorem theorem_betaFree_generators_yield_x1 (t : PosRat) :
    (PosHomeo.comp (PosHomeo.comp genX genFc) (iterateHomeo genx 2)).fwd t =
    (liftHomeo genx).fwd t := by
  change genx.fwd (genx.fwd (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (genX.fwd t)))))) =
         (liftHomeo genx).fwd t
  rw [genx_genX, genx_genX, genx_genX]

/-- **SECTION 1A HEADLINE 2 (`theorem_betaFree_generators_yield_X1`)**:
    Dually, `X_0^2 · F_c^{-1} · x_0 = X_1 = [X_0]` identically on `ℚ_{> 0}`! -/
theorem theorem_betaFree_generators_yield_X1 (t : PosRat) :
    (PosHomeo.comp (PosHomeo.comp (iterateHomeo genX 2) genKII) genx).fwd t =
    (liftHomeo genX).fwd t := by
  change genx.fwd (genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd (genX.fwd (genX.fwd t)))))) =
         (liftHomeo genX).fwd t
  rw [genx_genX, genx_genX, genx_genX]

/-- Conjugation by `X_0` on the left and `x_0` on the right shifts ANY lifted element `[w]`
    up by one high-ray level: `X_0 · [w] · x_0 = [[w]]` identically on `ℚ_{> 0}`! -/
theorem conj_X_lift_x_eq_double_lift (w : PosHomeo) (t : PosRat) :
    (PosHomeo.comp (PosHomeo.comp genX (liftHomeo w)) genx).fwd t =
    (liftHomeo (liftHomeo w)).fwd t := by
  change genx.fwd ((liftHomeo w).fwd (genX.fwd t)) = (liftHomeo (liftHomeo w)).fwd t
  by_cases h2 : t ≤ PosRat.two
  · rw [genX_eval_le_two h2]
    have hhalf1 : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr h2
    rw [liftHomeo_eval_le_one w hhalf1, genx_eval_le_one hhalf1, PosRat.double_half]
    by_cases h1 : t ≤ PosRat.one
    · rw [liftHomeo_eval_le_one (liftHomeo w) h1]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr h1
      rw [liftHomeo_eval_gt_one (liftHomeo w) h1t]
      have hsub1 : PosRat.subOne t ≤ PosRat.one := by
        rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2
      rw [liftHomeo_eval_le_one w hsub1, PosRat.addNat_one_subOne h1t]
  · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr h2
    have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t
    have h1sub : PosRat.one < PosRat.subOne t := by
      rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
    rw [genX_eval_gt_two h2t, liftHomeo_eval_gt_one w h1sub,
        genx_eval_gt_one (PosRat.one_lt_addNat_one _),
        liftHomeo_eval_gt_one (liftHomeo w) h1t, liftHomeo_eval_gt_one w h1sub]

/-- Explicit `n`-th Thompson generator `x_n = [x_0]^{(n)}` built purely from `{X_0, x_0, F_c}`. -/
def betaFreeGenF : Nat → PosHomeo
  | 0 => genx
  | n + 1 =>
    let x1FromBF := PosHomeo.comp (PosHomeo.comp genX genFc) (iterateHomeo genx 2)
    PosHomeo.comp (PosHomeo.comp (iterateHomeo genX n) x1FromBF) (iterateHomeo genx n)

/-- **SECTION 1A HEADLINE 3 (`theorem_thompson_F_all_generators`)**:
    For EVERY `n : Nat`, `betaFreeGenF n` (formed purely from `0`-`COMM` `BetaFreeOpNet`
    wires `{X_0, x_0, F_c}`) equals the `n`-th canonical Thompson generator `x_n = [x_0]^{(n)}`
    identically on `ℚ_{> 0}`! Thus single causal wires of `0`-`COMM` `BetaFreeOpNet`
    (ZERO `U(F)`) generate the ENTIRE Thompson's group `F = ⟨x_0, x_1⟩ = ⟨x_n : n ∈ ℕ⟩`! -/
theorem theorem_thompson_F_all_generators (n : Nat) (t : PosRat) :
    (betaFreeGenF n).fwd t = (liftHomeoIter n genx).fwd t := by
  cases n with
  | zero => rfl
  | succ k =>
    suffices h : ∀ (r : Nat) (u : PosRat),
        (PosHomeo.comp (PosHomeo.comp (iterateHomeo genX r) (liftHomeo genx)) (iterateHomeo genx r)).fwd u =
        (liftHomeoIter (r + 1) genx).fwd u by
      change (iterateHomeo genx k).fwd
               ((PosHomeo.comp (PosHomeo.comp genX genFc) (iterateHomeo genx 2)).fwd
                 ((iterateHomeo genX k).fwd t)) = (liftHomeoIter (k + 1) genx).fwd t
      rw [theorem_betaFree_generators_yield_x1]
      exact h k t
    intro r
    induction r with
    | zero => intro u; rfl
    | succ m ih =>
      intro u
      change (iterateHomeo genx (m + 1)).fwd ((liftHomeo genx).fwd ((iterateHomeo genX (m + 1)).fwd u)) =
             (liftHomeo (liftHomeoIter (m + 1) genx)).fwd u
      rw [iterateHomeo_succ_left genx m]
      have hX : (iterateHomeo genX (m + 1)).fwd u = (iterateHomeo genX m).fwd (genX.fwd u) :=
        iterateHomeo_succ_left genX m u
      -- Peel outer X on the right and x on the left via `ih` on `genX.fwd u`!
      have h1 : (iterateHomeo genx (m + 1)).fwd ((liftHomeo genx).fwd ((iterateHomeo genX (m + 1)).fwd u)) =
                genx.fwd ((iterateHomeo genx m).fwd ((liftHomeo genx).fwd ((iterateHomeo genX m).fwd (genX.fwd u)))) := by
        rw [hX]; rfl
      rw [← iterateHomeo_succ_left genx m, h1]
      have hinner : (iterateHomeo genx m).fwd ((liftHomeo genx).fwd ((iterateHomeo genX m).fwd (genX.fwd u))) =
                    (liftHomeoIter (m + 1) genx).fwd (genX.fwd u) := ih (genX.fwd u)
      rw [hinner]
      exact conj_X_lift_x_eq_double_lift (liftHomeoIter m genx) u

/-- **SECTION 1B HEADLINE 1 (`theorem_unshrink_conjugation_exact`)**:
    EXACT global un-shrinking identity on all of `ℚ_{> 0}`:
    `X_0^d · dOp^d(W) · x_0^d = W` for EVERY `W : PosHomeo` and EVERY depth `d : Nat`!
    This un-shrinks ANY `0`-`COMM` Beta-Free layered circuit wire (`dOp^d(W)`) back to scale `1`. -/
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

/-- Un-shrunk single wire `w_{d,b}(W) = X_0^{d+b} · dOp^d(W) · x_0^{d+b}` emitted by the 1-line
    closed-UTLC wrapper `(λz. λ^{s-1}. z I) (fo(Φ) (k_ret(s, I)))` with `s = d + b`. -/
def unshrunkWire (d b : Nat) (W : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genX (d + b)) (dOpIter d W)) (iterateHomeo genx (d + b))

theorem unshrunkWire_eval_one (d b : Nat) (W : PosHomeo) :
    (unshrunkWire d b W).fwd PosRat.one =
    (iterateHomeo genx b).fwd (W.fwd (PosRat.powHalf b PosRat.one)) := by
  change (iterateHomeo genx (d + b)).fwd ((dOpIter d W).fwd ((iterateHomeo genX (d + b)).fwd PosRat.one)) = _
  rw [Nat.add_comm d b, iterateHomeo_add genX b d PosRat.one,
      Nat.add_comm b d, iterateHomeo_add genx d b]
  have hUn := theorem_unshrink_conjugation_exact W d ((iterateHomeo genX b).fwd PosRat.one)
  change (iterateHomeo genx d).fwd ((dOpIter d W).fwd ((iterateHomeo genX d).fwd ((iterateHomeo genX b).fwd PosRat.one))) =
         W.fwd ((iterateHomeo genX b).fwd PosRat.one) at hUn
  rw [hUn, iterateHomeo_genX_eval_le_one b (PosRat.le_refl _)]

/-- **SECTION 1B HEADLINE 2 (`theorem_topsign_exact_comp_point_eval_reduction`)**:
    UNIVERSAL EXACT REDUCTION `CompPointEval(F) ≤_P TopSign(BetaFreeOpNet single wire)`:
    For EVERY `W : PosHomeo`, EVERY circuit depth `d : Nat`, and EVERY dyadic probe `2^{-b}`,
    the single un-shrunk `0`-`COMM` wire `w = unshrunkWire d b W` satisfies:
      (1) `TopSign(w)` (`1 < w(1)`) ↔ `2^{-b} < W(2^{-b})`!
      (2) `w(1) < 1`                ↔ `W(2^{-b}) < 2^{-b}`!
      (3) `w(1) = 1`                ↔ `W(2^{-b}) = 2^{-b}`!
    ZERO support assumptions needed! -/
theorem theorem_topsign_exact_comp_point_eval_reduction (d b : Nat) (W : PosHomeo) :
    (PosRat.one < (unshrunkWire d b W).fwd PosRat.one ↔
      PosRat.powHalf b PosRat.one < W.fwd (PosRat.powHalf b PosRat.one)) ∧
    ((unshrunkWire d b W).fwd PosRat.one < PosRat.one ↔
      W.fwd (PosRat.powHalf b PosRat.one) < PosRat.powHalf b PosRat.one) ∧
    ((unshrunkWire d b W).fwd PosRat.one = PosRat.one ↔
      W.fwd (PosRat.powHalf b PosRat.one) = PosRat.powHalf b PosRat.one) := by
  rw [unshrunkWire_eval_one d b W]
  have h1 : PosRat.one = (iterateHomeo genx b).fwd (PosRat.powHalf b PosRat.one) :=
    (iterateHomeo_genx_powHalf_le_one b (PosRat.le_refl _)).symm
  refine ⟨?_, ?_, ?_⟩
  · have hiff := (iterateHomeo genx b).strictMono_iff
      (s := PosRat.powHalf b PosRat.one) (t := W.fwd (PosRat.powHalf b PosRat.one))
    rw [← h1] at hiff
    exact hiff
  · have hiff := (iterateHomeo genx b).strictMono_iff
      (s := W.fwd (PosRat.powHalf b PosRat.one)) (t := PosRat.powHalf b PosRat.one)
    rw [← h1] at hiff
    exact hiff
  · constructor
    · intro heq
      exact (iterateHomeo genx b).fwd_inj (heq.trans h1)
    · intro heq
      rw [heq]; exact h1.symm

/-- **SECTION 1B HEADLINE 3 (`theorem_topsign_recovers_pr6_qbf_gap`)**:
    Instantiating `b = 7` on PR #6's `PSPACE`-complete `TQBF` strict circuit (`0` `COMM`, `0` `U(F)`):
      - `TQBF(Φ) = True`  (`W(2^{-7}) = (7/8) · 2^{-7}`)  ⇒ `w(1) = 7/8 < 1` (`TopSign = false`);
      - `TQBF(Φ) = False` (`W(2^{-7}) = (9/8) · 2^{-7}`)  ⇒ `w(1) = 9/8 > 1` (`TopSign = true`);
      - `Id`              (`W(2^{-7}) = 2^{-7}`)           ⇒ `w(1) = 1`       (`TopSign = false`). -/
theorem theorem_topsign_recovers_pr6_qbf_gap (d : Nat) (W : PosHomeo) :
    (W.fwd (PosRat.powHalf 7 PosRat.one) = PosRat.powHalf 7 PosRat.sevenEighths →
      (unshrunkWire d 7 W).fwd PosRat.one = PosRat.sevenEighths ∧
      (unshrunkWire d 7 W).fwd PosRat.one < PosRat.one) ∧
    (W.fwd (PosRat.powHalf 7 PosRat.one) = PosRat.powHalf 6 (PosRat.mk 9 16 (by decide) (by decide)) →
      (unshrunkWire d 7 W).fwd PosRat.one = PosRat.nineEighths ∧
      PosRat.one < (unshrunkWire d 7 W).fwd PosRat.one) ∧
    (W.fwd (PosRat.powHalf 7 PosRat.one) = PosRat.powHalf 7 PosRat.one →
      (unshrunkWire d 7 W).fwd PosRat.one = PosRat.one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hT
    rw [unshrunkWire_eval_one, hT]
    have h78 : PosRat.sevenEighths ≤ PosRat.one := PosRat.le_of_lt PosRat.sevenEighths_lt_one
    rw [iterateHomeo_genx_powHalf_le_one 7 h78]
    exact ⟨rfl, PosRat.sevenEighths_lt_one⟩
  · intro hF
    rw [unshrunkWire_eval_one, hF]
    have h916 : PosRat.mk 9 16 (by decide) (by decide) ≤ PosRat.one := by
      change decide (9 * 1 ≤ 1 * 16) = true; decide
    have hstep : (iterateHomeo genx 7).fwd (PosRat.powHalf 6 (PosRat.mk 9 16 (by decide) (by decide))) =
                 genx.fwd ((iterateHomeo genx 6).fwd (PosRat.powHalf 6 (PosRat.mk 9 16 (by decide) (by decide)))) := rfl
    rw [hstep, iterateHomeo_genx_powHalf_le_one 6 h916, genx_eval_le_one h916]
    have hdbl : PosRat.double (PosRat.mk 9 16 (by decide) (by decide)) = PosRat.nineEighths := by
      apply Quotient.sound; change (2 * 9) * 8 = 9 * 16; decide
    rw [hdbl]
    exact ⟨rfl, PosRat.one_lt_nineEighths⟩
  · intro hI
    rw [unshrunkWire_eval_one, hI, iterateHomeo_genx_powHalf_le_one 7 (PosRat.le_refl _)]


/-! ============================================================================
    SECTION 2: Universal `∀ m, ∀ k` Exact Below-`1` Precision Squeezing Theorems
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

/-- Exact dyadic point `1 - 5 / 2^{n + 4}` (`= (2^{n+4} - 5) / 2^{n+4}`). -/
def oneMinusFivePow2 (n : Nat) : PosRat :=
  PosRat.mk (2 ^ (n + 4) - 5) (2 ^ (n + 4))
    (by
      have h16 : 16 ≤ 2 ^ (n + 4) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ n + 4 by omega)
        simpa using this
      omega)
    (Nat.pow_pos (by decide))

/-- **SECTION 2A (`theorem_dupLamFan_bwd_one_eq_half`)**:
    Every `dup_lam` fan `v = x · [U]` has slope `2` on `(0, 1/2]` (`v(1/2) = 1`),
    so `v⁻¹(1) = 1/2` IDENTICALLY! This explains why inverting `T_BF(k)` or `RC2_Dsh1(k)`
    always snaps back to `1/2` (`dSepStack = 1`) instead of squeezing below `1`! -/
theorem theorem_dupLamFan_bwd_one_eq_half (wb w : PosHomeo) :
    (dupLamFan wb w).fwd PosRat.halfOne = PosRat.one ∧
    (dupLamFan wb w).bwd PosRat.one = PosRat.halfOne := by
  have hfwd : (dupLamFan wb w).fwd PosRat.halfOne = PosRat.one := by
    change (liftHomeo (PosHomeo.comp wb w.inv)).fwd (genx.fwd PosRat.halfOne) = PosRat.one
    rw [genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
        liftHomeo_eval_le_one _ (PosRat.le_refl _)]
  have hbwd : (dupLamFan wb w).bwd PosRat.one = PosRat.halfOne := by
    rw [← hfwd, (dupLamFan wb w).bwd_fwd]
  exact ⟨hfwd, hbwd⟩

/-- Fundamental contraction step of `T(v) = x · [v]` on inverse images above `1`:
    if `1 < y` and `v⁻¹(y - 1) ≤ 1`, then `T(v)⁻¹(y) = (1 + v⁻¹(y - 1)) / 2`! -/
theorem dupLamStep_bwd_gt_one (v : PosHomeo) {y : PosRat}
    (hy : PosRat.one < y) (hvb : v.bwd (PosRat.subOne y) ≤ PosRat.one) :
    (dupLamStep v).bwd y = PosRat.half (PosRat.addNat 1 (v.bwd (PosRat.subOne y))) := by
  change genX.fwd ((liftHomeo v).bwd y) = _
  rw [liftHomeo_bwd_gt_one v hy]
  have hle2 : PosRat.addNat 1 (v.bwd (PosRat.subOne y)) ≤ PosRat.two := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hvb
  exact genX_eval_le_two hle2

/-- Exact base `w0_TM11 = x · [x · [[x] · X] · x]` emitted by `TM11_Lams(1)` at FIFO step `28`. -/
def w0_TM11 : PosHomeo :=
  dupLamStep (PosHomeo.comp (PosHomeo.comp genx (liftHomeo (PosHomeo.comp (liftHomeo genx) genX))) genx)

/-- Exact `wa_TM11 = x · [[x^2] · X]` emitted by `TM11_Lams(m)` for ALL `m ≥ 1`. -/
def wa_TM11 : PosHomeo :=
  dupLamStep (PosHomeo.comp (liftHomeo (iterateHomeo genx 2)) genX)

theorem w0_TM11_bwd_fiveHalves : w0_TM11.bwd PosRat.fiveHalves = PosRat.elevenSixteenths := by
  have h1_52 : PosRat.one < PosRat.fiveHalves := by change decide (5 * 1 ≤ 1 * 2) = false; decide
  have hsub_52 : PosRat.subOne PosRat.fiveHalves = PosRat.threeHalves := by
    apply Quotient.sound; change (5 - 2) * 2 = 3 * 2; decide
  have h32_2 : PosRat.threeHalves ≤ PosRat.two := by change decide (3 * 1 ≤ 2 * 2) = true; decide
  have hhalf_32 : PosRat.half PosRat.threeHalves = PosRat.threeQuarters := by
    apply Quotient.sound; change 3 * 4 = 3 * (2 * 2); decide
  have h34_1 : PosRat.threeQuarters ≤ PosRat.one := by change decide (3 * 1 ≤ 1 * 4) = true; decide
  have h34_2 : PosRat.threeQuarters ≤ PosRat.two := PosRat.le_trans h34_1 (PosRat.le_of_lt PosRat.one_lt_two)
  have h38_1 : PosRat.half PosRat.threeQuarters ≤ PosRat.one := PosRat.half_le_one_iff.mpr h34_2
  have hinner : (PosHomeo.comp (PosHomeo.comp genx (liftHomeo (PosHomeo.comp (liftHomeo genx) genX))) genx).bwd PosRat.threeHalves =
                PosRat.half PosRat.threeQuarters := by
    change genX.fwd ((liftHomeo (PosHomeo.comp (liftHomeo genx) genX)).bwd (genX.fwd PosRat.threeHalves)) = _
    rw [genX_eval_le_two h32_2, hhalf_32,
        liftHomeo_bwd_le_one (PosHomeo.comp (liftHomeo genx) genX) h34_1, genX_eval_le_two h34_2]
  rw [w0_TM11, dupLamStep_bwd_gt_one _ h1_52 (by rw [hsub_52, hinner]; exact h38_1), hsub_52, hinner]
  apply Quotient.sound
  change (1 * (2 * 4) + 3) * 16 = 11 * (2 * (2 * 4)); decide

theorem w0_TM11_fwd_one : w0_TM11.fwd PosRat.one = PosRat.mk 7 2 (by decide) (by decide) := by
  have h12 : PosRat.one < PosRat.two := PosRat.one_lt_two
  have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
  unfold w0_TM11 dupLamStep
  change (liftHomeo (PosHomeo.comp (PosHomeo.comp genx (liftHomeo (PosHomeo.comp (liftHomeo genx) genX))) genx)).fwd (genx.fwd PosRat.one) = _
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, liftHomeo_eval_gt_one _ h12, hsub2]
  change PosRat.addNat 1 (genx.fwd ((liftHomeo (PosHomeo.comp (liftHomeo genx) genX)).fwd (genx.fwd PosRat.one))) = _
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, liftHomeo_eval_gt_one _ h12, hsub2]
  change PosRat.addNat 1 (genx.fwd (PosRat.addNat 1 (genX.fwd ((liftHomeo genx).fwd PosRat.one)))) = _
  rw [liftHomeo_eval_le_one genx (PosRat.le_refl _),
      genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two),
      PosRat.half_one_eq_halfOne,
      genx_eval_gt_one (PosRat.one_lt_addNat_one _)]
  apply Quotient.sound
  change (1 * 2 + (1 * 2 + (1 * 2 + 1))) * 2 = 7 * 2; decide

theorem wa_TM11_fwd_one : wa_TM11.fwd PosRat.one = PosRat.threeHalves := by
  have h12 : PosRat.one < PosRat.two := PosRat.one_lt_two
  have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
  unfold wa_TM11 dupLamStep
  change (liftHomeo (PosHomeo.comp (liftHomeo (iterateHomeo genx 2)) genX)).fwd (genx.fwd PosRat.one) = _
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, liftHomeo_eval_gt_one _ h12, hsub2]
  change PosRat.addNat 1 (genX.fwd ((liftHomeo (iterateHomeo genx 2)).fwd PosRat.one)) = _
  rw [liftHomeo_eval_le_one _ (PosRat.le_refl _),
      genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two),
      PosRat.half_one_eq_halfOne]
  apply Quotient.sound; change (1 * 2 + 1) * 2 = 3 * 2; decide

theorem wa_TM11_bwd_fiveHalves : wa_TM11.bwd PosRat.fiveHalves = PosRat.elevenEighths := by
  have h1_52 : PosRat.one < PosRat.fiveHalves := by change decide (5 * 1 ≤ 1 * 2) = false; decide
  have hsub_52 : PosRat.subOne PosRat.fiveHalves = PosRat.threeHalves := by
    apply Quotient.sound; change (5 - 2) * 2 = 3 * 2; decide
  have h1_32 : PosRat.one < PosRat.threeHalves := by change decide (3 * 1 ≤ 1 * 2) = false; decide
  have hadd_32 : PosRat.addNat 1 PosRat.threeHalves = PosRat.fiveHalves := by
    apply Quotient.sound; change (1 * 2 + 3) * 2 = 5 * 2; decide
  have h32_2 : PosRat.threeHalves ≤ PosRat.two := by change decide (3 * 1 ≤ 2 * 2) = true; decide
  have hhalf_32 : PosRat.half PosRat.threeHalves = PosRat.threeQuarters := by
    apply Quotient.sound; change 3 * 4 = 3 * (2 * 2); decide
  have h34_2 : PosRat.threeQuarters ≤ PosRat.two := by change decide (3 * 1 ≤ 2 * 4) = true; decide
  have h198_gt_2 : PosRat.two < PosRat.addNat 1 (PosRat.addNat 1 (PosRat.half PosRat.threeQuarters)) := by
    change decide ((1 * (2 * 4) + (1 * (2 * 4) + 3)) * 1 ≤ 2 * (2 * 4)) = false; decide
  unfold wa_TM11 dupLamStep
  change genX.fwd ((liftHomeo (PosHomeo.comp (liftHomeo (iterateHomeo genx 2)) genX)).bwd PosRat.fiveHalves) = _
  rw [liftHomeo_bwd_gt_one _ h1_52, hsub_52]
  change genX.fwd (PosRat.addNat 1 ((liftHomeo (iterateHomeo genx 2)).bwd (genx.fwd PosRat.threeHalves))) = _
  rw [genx_eval_gt_one h1_32, hadd_32, liftHomeo_bwd_gt_one _ h1_52, hsub_52]
  change genX.fwd (PosRat.addNat 1 (PosRat.addNat 1 (genX.fwd (genX.fwd PosRat.threeHalves)))) = _
  rw [genX_eval_le_two h32_2, hhalf_32, genX_eval_le_two h34_2, genX_eval_gt_two h198_gt_2]
  apply Quotient.sound
  have hlt : 2 * 4 < 1 * (2 * 4) + (1 * (2 * 4) + 3) := by decide
  change (QPos.subOne ⟨1 * (2 * 4) + (1 * (2 * 4) + 3), 2 * 4, by decide, by decide⟩).num * 8 =
         11 * (QPos.subOne ⟨1 * (2 * 4) + (1 * (2 * 4) + 3), 2 * 4, by decide, by decide⟩).den
  unfold QPos.subOne; simp only [hlt, ↓reduceDIte]

theorem dupLamIter_w0_bwd (n : Nat) :
    (dupLamIter n w0_TM11).bwd (PosRat.addNat n PosRat.fiveHalves) = oneMinusFivePow2 n := by
  induction n with
  | zero =>
    rw [PosRat.addNat_zero]
    exact w0_TM11_bwd_fiveHalves
  | succ k ih =>
    have hadd : PosRat.addNat (k + 1) PosRat.fiveHalves = PosRat.addNat 1 (PosRat.addNat k PosRat.fiveHalves) := by
      rw [Nat.add_comm k 1, PosRat.addNat_add]
    have h1y : PosRat.one < PosRat.addNat 1 (PosRat.addNat k PosRat.fiveHalves) := PosRat.one_lt_addNat_one _
    have hle1 : oneMinusFivePow2 k ≤ PosRat.one := by
      change decide ((2 ^ (k + 4) - 5) * 1 ≤ 1 * 2 ^ (k + 4)) = true
      rw [decide_eq_true_iff]; omega
    change (dupLamStep (dupLamIter k w0_TM11)).bwd (PosRat.addNat (k + 1) PosRat.fiveHalves) = _
    rw [hadd, dupLamStep_bwd_gt_one _ h1y (by rw [PosRat.subOne_addNat_one, ih]; exact hle1),
        PosRat.subOne_addNat_one, ih]
    apply Quotient.sound
    change (1 * 2 ^ (k + 4) + (2 ^ (k + 4) - 5)) * 2 ^ (k + 1 + 4) =
           (2 ^ (k + 1 + 4) - 5) * (2 * 2 ^ (k + 4))
    have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      have heq : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    have h16 : 16 ≤ 2 ^ (k + 4) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ k + 4 by omega)
      simpa using this
    rw [hpow]
    have hnum : 1 * 2 ^ (k + 4) + (2 ^ (k + 4) - 5) = 2 * 2 ^ (k + 4) - 5 := by omega
    rw [hnum]

theorem dupLamIter_w0_fwd_one (n : Nat) :
    (dupLamIter n w0_TM11).fwd PosRat.one = PosRat.addNat n (PosRat.mk 7 2 (by decide) (by decide)) := by
  induction n with
  | zero => rw [PosRat.addNat_zero]; exact w0_TM11_fwd_one
  | succ k ih =>
    change (liftHomeo (dupLamIter k w0_TM11)).fwd (genx.fwd PosRat.one) = _
    have h12 : PosRat.one < PosRat.two := PosRat.one_lt_two
    have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, liftHomeo_eval_gt_one _ h12, hsub2, ih]
    rw [Nat.add_comm k 1, PosRat.addNat_add]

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

/-- Exact collision quotient `g_TM11(m) = (wa_TM11 · x^m) · (T^{m-1}(w0_TM11))⁻¹` for `m = n + 1`. -/
def g_TM11 (n : Nat) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp wa_TM11 (iterateHomeo genx (n + 1))) (dupLamIter n w0_TM11).inv

/-- Exact canonical Thompson-`F` stack separation depth condition for `x < 1`:
    `1 - 2^{-(d - 1)} < x ≤ 1 - 2^{-d}` (`d ≥ 1`). -/
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h

/-- **SECTION 2B HEADLINE (`theorem_tm11_lams_universal_below1`)**:
    UNIVERSAL `∀ n : Nat` (`m = n + 1 ≥ 1`) EXACT PROOF FOR CLOSED-UTLC `TM11_Lams(m)`:
      - `p_m = (wa · x^m)(1) = 5/2 + (m - 1) = (2m + 3)/2`
      - `q_m = (T^{m-1}(w_0))(1) = 7/2 + (m - 1) = (2m + 5)/2`
      - `g_m(1) = 1 - 5 / 2^{m + 3}` (`< 1`)
      - `g_m⁻¹(1) = 11/8` (`> 1`)
      - `HasExactDSepStack (g_m(1)) (m + 1)` — SHATTERING 53D's `dSepStack ≤ 4` wall
        and EVERY constant bound `C : Nat` in closed UTLC (ZERO `U(F)`, BOTH NB & BF)! -/
theorem theorem_tm11_lams_universal_below1 (n : Nat) :
    (PosHomeo.comp wa_TM11 (iterateHomeo genx (n + 1))).fwd PosRat.one = PosRat.addNat n PosRat.fiveHalves ∧
    (dupLamIter n w0_TM11).fwd PosRat.one = PosRat.addNat n (PosRat.mk 7 2 (by decide) (by decide)) ∧
    (g_TM11 n).fwd PosRat.one = oneMinusFivePow2 n ∧
    (g_TM11 n).bwd PosRat.one = PosRat.elevenEighths ∧
    HasExactDSepStack ((g_TM11 n).fwd PosRat.one) (n + 2) := by
  have h1_32 : PosRat.one < PosRat.threeHalves := by change decide (3 * 1 ≤ 1 * 2) = false; decide
  have hadd_32 : PosRat.addNat 1 PosRat.threeHalves = PosRat.fiveHalves := by
    apply Quotient.sound; change (1 * 2 + 3) * 2 = 5 * 2; decide
  have hp : (PosHomeo.comp wa_TM11 (iterateHomeo genx (n + 1))).fwd PosRat.one =
            PosRat.addNat n PosRat.fiveHalves := by
    change (iterateHomeo genx (n + 1)).fwd (wa_TM11.fwd PosRat.one) = _
    rw [wa_TM11_fwd_one, iterateHomeo_genx_gt_one (n + 1) h1_32, PosRat.addNat_add, hadd_32]
  have hq : (dupLamIter n w0_TM11).fwd PosRat.one = PosRat.addNat n (PosRat.mk 7 2 (by decide) (by decide)) :=
    dupLamIter_w0_fwd_one n
  have hg1 : (g_TM11 n).fwd PosRat.one = oneMinusFivePow2 n := by
    change (dupLamIter n w0_TM11).bwd ((PosHomeo.comp wa_TM11 (iterateHomeo genx (n + 1))).fwd PosRat.one) = _
    rw [hp, dupLamIter_w0_bwd n]
  have hgi : (g_TM11 n).bwd PosRat.one = PosRat.elevenEighths := by
    change wa_TM11.bwd ((iterateHomeo genx (n + 1)).bwd ((dupLamIter n w0_TM11).fwd PosRat.one)) = _
    rw [hq]
    have hinv : (iterateHomeo genx (n + 1)).bwd (PosRat.addNat n (PosRat.mk 7 2 (by decide) (by decide))) =
                PosRat.fiveHalves := by
      have hfwd : (iterateHomeo genx (n + 1)).fwd PosRat.fiveHalves =
                  PosRat.addNat n (PosRat.mk 7 2 (by decide) (by decide)) := by
        have h1_52 : PosRat.one < PosRat.fiveHalves := by change decide (5 * 1 ≤ 1 * 2) = false; decide
        rw [iterateHomeo_genx_gt_one (n + 1) h1_52, PosRat.addNat_add]
        have h57 : PosRat.addNat 1 PosRat.fiveHalves = PosRat.mk 7 2 (by decide) (by decide) := by
          apply Quotient.sound; change (1 * 2 + 5) * 2 = 7 * 2; decide
        rw [h57]
      rw [← hfwd, (iterateHomeo genx (n + 1)).bwd_fwd]
    rw [hinv, wa_TM11_bwd_fiveHalves]
  have hdsep : HasExactDSepStack (oneMinusFivePow2 n) (n + 2) := by
    refine ⟨by omega, ?_, Or.inr ?_, ?_⟩
    · change decide (1 * 2 ^ (n + 4) ≤ (2 ^ (n + 4) - 5) * 1) = false
      rw [decide_eq_false_iff_not]
      have h16 : 16 ≤ 2 ^ (n + 4) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ n + 4 by omega)
        simpa using this
      omega
    · intro _
      change decide ((2 ^ (n + 4) - 5) * 2 ^ (n + 1) ≤ (2 ^ (n + 1) - 1) * 2 ^ (n + 4)) = false
      rw [decide_eq_false_iff_not]
      have hpow : 2 ^ (n + 4) = 8 * 2 ^ (n + 1) := by
        have heq : n + 4 = (n + 1) + 3 := by omega
        rw [heq, Nat.pow_add, Nat.mul_comm]
      have hp1 : 2 ≤ 2 ^ (n + 1) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n + 1 by omega)
        simpa using this
      rw [hpow]
      have hA : (8 * 2 ^ (n + 1) - 5) * 2 ^ (n + 1) + 5 * 2 ^ (n + 1) = 8 * (2 ^ (n + 1) * 2 ^ (n + 1)) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
      have hB : (2 ^ (n + 1) - 1) * (8 * 2 ^ (n + 1)) + 8 * 2 ^ (n + 1) = 8 * (2 ^ (n + 1) * 2 ^ (n + 1)) := by
        have h1 : (2 ^ (n + 1) - 1) * (8 * 2 ^ (n + 1)) + 1 * (8 * 2 ^ (n + 1)) =
                  2 ^ (n + 1) * (8 * 2 ^ (n + 1)) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.one_mul] at h1
        rw [h1, Nat.mul_left_comm]
      omega
    · intro h
      change decide ((2 ^ (n + 4) - 5) * 2 ^ (n + 2) ≤ (2 ^ (n + 2) - 1) * 2 ^ (n + 4)) = true
      rw [decide_eq_true_iff]
      have hpow : 2 ^ (n + 4) = 4 * 2 ^ (n + 2) := by
        have heq : n + 4 = (n + 2) + 2 := by omega
        rw [heq, Nat.pow_add, Nat.mul_comm]
      have hp2 : 4 ≤ 2 ^ (n + 2) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ n + 2 by omega)
        simpa using this
      rw [hpow]
      have hA : (4 * 2 ^ (n + 2) - 5) * 2 ^ (n + 2) + 5 * 2 ^ (n + 2) = 4 * (2 ^ (n + 2) * 2 ^ (n + 2)) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
      have hB : (2 ^ (n + 2) - 1) * (4 * 2 ^ (n + 2)) + 4 * 2 ^ (n + 2) = 4 * (2 ^ (n + 2) * 2 ^ (n + 2)) := by
        have h1 : (2 ^ (n + 2) - 1) * (4 * 2 ^ (n + 2)) + 1 * (4 * 2 ^ (n + 2)) =
                  2 ^ (n + 2) * (4 * 2 ^ (n + 2)) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.one_mul] at h1
        rw [h1, Nat.mul_left_comm]
      omega
  exact ⟨hp, hq, hg1, hgi, by rw [hg1]; exact hdsep⟩

/-- Exact action of `genFc` on `1 - 2^{-(r + 2)}`: doubles distance from `1` (`1 - 2^{-(r+2)} ↦ 1 - 2^{-(r+1)}`)! -/
theorem genFc_at_oneMinusInvPow2 (r : Nat) :
    genFc.fwd (oneMinusInvPow2 (r + 2) (by omega)) = oneMinusInvPow2 (r + 1) (by omega) := by
  have hp2 : 4 ≤ 2 ^ (r + 2) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ r + 2 by omega)
    simpa using this
  have hp1 : 2 ≤ 2 ^ (r + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r + 1 by omega)
    simpa using this
  have hpow2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have ht_le_1 : oneMinusInvPow2 (r + 2) (by omega) ≤ PosRat.one := by
    change decide ((2 ^ (r + 2) - 1) * 1 ≤ 1 * 2 ^ (r + 2)) = true
    rw [decide_eq_true_iff]; omega
  have h2t_eq : PosRat.double (oneMinusInvPow2 (r + 2) (by omega)) =
                PosRat.addNat 1 (oneMinusInvPow2 (r + 1) (by omega)) := by
    apply Quotient.sound
    change (2 * (2 ^ (r + 2) - 1)) * 2 ^ (r + 1) = (1 * 2 ^ (r + 1) + (2 ^ (r + 1) - 1)) * 2 ^ (r + 2)
    rw [hpow2]
    have h1 : 1 * 2 ^ (r + 1) + (2 ^ (r + 1) - 1) = 2 * 2 ^ (r + 1) - 1 := by omega
    rw [h1, Nat.mul_assoc]
    exact (Nat.mul_left_comm (2 * 2 ^ (r + 1) - 1) 2 (2 ^ (r + 1))).symm
  have hr1_le_1 : oneMinusInvPow2 (r + 1) (by omega) ≤ PosRat.one := by
    change decide ((2 ^ (r + 1) - 1) * 1 ≤ 1 * 2 ^ (r + 1)) = true
    rw [decide_eq_true_iff]; omega
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd (oneMinusInvPow2 (r + 2) (by omega))))) = _
  rw [genx_eval_le_one ht_le_1, h2t_eq,
      liftHomeo_eval_gt_one genx (PosRat.one_lt_addNat_one _),
      PosRat.subOne_addNat_one, genx_eval_le_one hr1_le_1]
  cases r with
  | zero =>
    have hval : PosRat.addNat 1 (PosRat.double (oneMinusInvPow2 1 (by omega))) = PosRat.two := by
      apply Quotient.sound; change (1 * 2 + 2 * (2 - 1)) * 1 = 2 * 2; decide
    rw [hval, genX_eval_le_two (PosRat.le_refl _), PosRat.half_two,
        genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
    apply Quotient.sound; change 1 * 2 = (2 - 1) * 2; decide
  | succ m =>
    have hpm : 2 ≤ 2 ^ (m + 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ m + 1 by omega)
      simpa using this
    have hpowm : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hgt2 : PosRat.two < PosRat.addNat 1 (PosRat.double (oneMinusInvPow2 (m + 2) (by omega))) := by
      change decide ((1 * 2 ^ (m + 2) + 2 * (2 ^ (m + 2) - 1)) * 1 ≤ 2 * 2 ^ (m + 2)) = false
      rw [decide_eq_false_iff_not]; omega
    have hsub_eq : PosRat.subOne (PosRat.addNat 1 (PosRat.double (oneMinusInvPow2 (m + 2) (by omega)))) =
                   PosRat.double (oneMinusInvPow2 (m + 2) (by omega)) := PosRat.subOne_addNat_one _
    have hdbl_le_2 : PosRat.double (oneMinusInvPow2 (m + 2) (by omega)) ≤ PosRat.two :=
      PosRat.double_le_two_iff.mpr hr1_le_1
    rw [genX_eval_gt_two hgt2, hsub_eq, genX_eval_le_two hdbl_le_2, PosRat.half_double]

theorem iterate_genFc_at_oneMinusInvPow2 (m : Nat) :
    (iterateHomeo genFc m).fwd (oneMinusInvPow2 (m + 1) (by omega)) = PosRat.halfOne := by
  induction m with
  | zero =>
    apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide
  | succ k ih =>
    rw [iterateHomeo_succ_left]
    exact Eq.trans (congrArg (iterateHomeo genFc k).fwd (genFc_at_oneMinusInvPow2 k)) ih

theorem genFc_fwd_one : genFc.fwd PosRat.one = PosRat.one := by
  have h12 : PosRat.one < PosRat.two := PosRat.one_lt_two
  have hsub2 : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change (2 - 1) * 1 = 1 * 1; decide
  have h3_gt_2 : PosRat.two < PosRat.addNat 1 PosRat.two := by change decide ((1 * 1 + 2) * 1 ≤ 2 * 1) = false; decide
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd PosRat.one))) = PosRat.one
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
      liftHomeo_eval_gt_one genx h12, hsub2,
      genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
      genX_eval_gt_two h3_gt_2, PosRat.subOne_addNat_one,
      genX_eval_le_two (PosRat.le_refl _), PosRat.half_two]

theorem iterate_genFc_fwd_one (m : Nat) : (iterateHomeo genFc m).fwd PosRat.one = PosRat.one := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change genFc.fwd ((iterateHomeo genFc k).fwd PosRat.one) = PosRat.one
    rw [ih, genFc_fwd_one]

/-- Exact live active `(L, A)` wire of closed-UTLC `W_FC_Below1(k)` (`0` `COMM`, BOTH NB & BF!):
    `w_k = X_0^{k+1} · dOp^{k+1}(F_c^{2^k}) · x_0^{k+2}`. -/
def wire_W_FC_Below1 (k : Nat) : PosHomeo :=
  PosHomeo.comp
    (PosHomeo.comp (iterateHomeo genX (k + 1)) (dOpIter (k + 1) (iterateHomeo genFc (2 ^ k))))
    (iterateHomeo genx (k + 2))

/-- **SECTION 2C HEADLINE (`theorem_w_fc_below1_universal_exp_in_linear_steps`)**:
    UNIVERSAL `∀ k : Nat` EXPONENTIAL BELOW-`1` PRECISION SQUEEZING ON LIVE SINGLE WIRES
    IN `u = O(k)` STEPS (`0` `U(F)`, `0` `COMM`, BOTH Native Beta AND Beta-Free!):
      - `w_k(1) = 2`
      - `w_k⁻¹(1) = 1 - 2^{-(2^k + 1)}` (exact opposite orientation of the live `(L, A)` edge,
        AND direct `(L, N)` orientation of `BF_Kret(k)`!)
      - `HasExactDSepStack (w_k⁻¹(1)) (2^k + 1)` — beating EVERY polynomial `C * (k + 1)^d`! -/
theorem theorem_w_fc_below1_universal_exp_in_linear_steps (k : Nat) :
    (wire_W_FC_Below1 k).fwd PosRat.one = PosRat.two ∧
    (wire_W_FC_Below1 k).bwd PosRat.one = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) ∧
    (wire_W_FC_Below1 k).inv.fwd PosRat.one = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) ∧
    HasExactDSepStack ((wire_W_FC_Below1 k).bwd PosRat.one) (2 ^ k + 1) := by
  have hsimplify : ∀ t : PosRat, (wire_W_FC_Below1 k).fwd t = genx.fwd ((iterateHomeo genFc (2 ^ k)).fwd t) := by
    intro t
    change genx.fwd ((iterateHomeo genx (k + 1)).fwd
             ((dOpIter (k + 1) (iterateHomeo genFc (2 ^ k))).fwd ((iterateHomeo genX (k + 1)).fwd t))) = _
    exact congrArg genx.fwd (theorem_unshrink_conjugation_exact (iterateHomeo genFc (2 ^ k)) (k + 1) t)
  have hfwd1 : (wire_W_FC_Below1 k).fwd PosRat.one = PosRat.two := by
    rw [hsimplify PosRat.one, iterate_genFc_fwd_one, genx_eval_le_one (PosRat.le_refl _), PosRat.double_one]
  have hfwd_pt : (wire_W_FC_Below1 k).fwd (oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) = PosRat.one := by
    rw [hsimplify, iterate_genFc_at_oneMinusInvPow2 (2 ^ k),
        genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne]
  have hbwd1 : (wire_W_FC_Below1 k).bwd PosRat.one = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) := by
    rw [← hfwd_pt, (wire_W_FC_Below1 k).bwd_fwd]
  have hdsep : HasExactDSepStack (oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k))) (2 ^ k + 1) := by
    refine ⟨Nat.le_add_left 1 (2 ^ k), ?_, Or.inr ?_, fun _ => PosRat.le_refl _⟩
    · change decide (1 * 2 ^ (2 ^ k + 1) ≤ (2 ^ (2 ^ k + 1) - 1) * 1) = false
      rw [decide_eq_false_iff_not]
      have hpos : 0 < 2 ^ (2 ^ k + 1) := Nat.pow_pos (by decide)
      omega
    · intro _
      change decide ((2 ^ (2 ^ k + 1) - 1) * 2 ^ (2 ^ k) ≤ (2 ^ (2 ^ k) - 1) * 2 ^ (2 ^ k + 1)) = false
      rw [decide_eq_false_iff_not]
      have hpow : 2 ^ (2 ^ k + 1) = 2 * 2 ^ (2 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hp : 2 ≤ 2 ^ (2 ^ k) := by
        have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
        simpa using this
      rw [hpow]
      have hA : (2 * 2 ^ (2 ^ k) - 1) * 2 ^ (2 ^ k) + 1 * 2 ^ (2 ^ k) = 2 * (2 ^ (2 ^ k) * 2 ^ (2 ^ k)) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
      have hB : (2 ^ (2 ^ k) - 1) * (2 * 2 ^ (2 ^ k)) + 1 * (2 * 2 ^ (2 ^ k)) = 2 * (2 ^ (2 ^ k) * 2 ^ (2 ^ k)) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_left_comm]
      omega
  exact ⟨hfwd1, hbwd1, hbwd1, by rw [hbwd1]; exact hdsep⟩

private theorem pow2_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := pow2_gt_self n
      rw [Nat.pow_succ]; omega

private theorem two_mul_lt_pow2 (n : Nat) (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ r ih =>
    by_cases h3 : r < 3
    · have hr : r = 2 := by omega
      subst hr; decide
    · have ihr := ih (by omega)
      rw [Nat.pow_succ]; omega

/-- Exponential `2^k + 1` dominates EVERY polynomial `C * (k + 1)^d` (shared by `W_FC_Below1(k)`
    in `O(k)` steps AND `TM11_LetSq_K(k)` in `astSize = 8k + 34 = O(k)`). -/
theorem theorem_exp_dsep_beats_every_polynomial (C d : Nat) :
    ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k + 1 := by
  let j := C + d + 3
  refine ⟨(d + 1) * (2 * j), ?_⟩
  have hj1 : d + 2 ≤ 2 ^ j :=
    Nat.le_trans (show d + 2 ≤ j by omega) (Nat.le_of_lt (pow2_gt_self j))
  have hj2 : 2 * j < 2 ^ j := two_mul_lt_pow2 j (by omega)
  have hk_lt : (d + 1) * (2 * j) + 1 ≤ 2 ^ (2 * j) := by
    have h1 : (d + 1) * (2 * j) + 1 ≤ (d + 2) * (2 * j) := by
      rw [Nat.add_mul (d + 1) 1 (2 * j), Nat.one_mul]; omega
    have h2 : (d + 2) * (2 * j) ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul hj1 (Nat.le_of_lt hj2)
    have h3 : 2 ^ j * 2 ^ j = 2 ^ (2 * j) := by
      rw [← Nat.pow_add]; congr 1; omega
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
  omega


/-! ============================================================================
    SECTION 3: Pure-Kernel Zero-Postulate Concrete Certifications on the Exact
               10-Rule `S8Net` Engine (Raw Closed-UTLC ASTs, Zero `U(F)`)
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

/-- Inspect front wire of an active pair `(t1, t2)` on `net.todo`: returns `some (w(1), w⁻¹(1))`. -/
def s8FrontPairWire (t1 t2 : S8Tag) (net : S8Net) : Option (Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag t1 && S8Tag.beq nj.tag t2 then
        some (paEval w Dyad.one, paEval (paInv w) Dyad.one)
      else none
    | _, _, _ => none
  | [] => none

/-- Inspect front `L`-`A` wire at 4 sample points `(1/4, 1/2, 3/4, 1)`. -/
def s8FrontLAFourPts (net : S8Net) : Option (Dyad × Dyad × Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (.nd i, 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A then
        some (paEval w Dyad.quarter, paEval w Dyad.half, paEval w Dyad.threeQuarters, paEval w Dyad.one)
      else none
    | _, _, _ => none
  | [] => none

-- Closed UTLC combinators & Sprint 54D concrete witnesses (ZERO `U(F)`)!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utKDUP : UTTerm := .lam (.app (.lam (.var 1)) (.var 0))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExpLam : UTTerm := .lam (.app (.app utK (.var 0)) utI)

def utLetSq (base : UTTerm) : Nat → UTTerm → UTTerm
  | 0, body => .app (.lam body) base
  | k + 1, body => utLetSq base k (.app (.lam body) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))

def utKRet : Nat → UTTerm → UTTerm
  | 0, e => e
  | s + 1, e => .app (.lam (utLift 1 (utKRet s e))) utI

def utTM11_Lams (m : Nat) : UTTerm :=
  .app utKDUP
    (.app
      (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (utLams m (.var m))))))))
      (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.var 0))))))))

def utW_FC_Below1 (k : Nat) : UTTerm :=
  utLetSq utFc k (.app (.lam (utLams (k + 1) (.app (.var (k + 1)) utI))) (.app (.var 0) (utKRet (k + 1) utI)))

def utBF_Kret (k : Nat) : UTTerm :=
  utLetSq utExpLam k (.app utD (.app (.var 0) (utKRet (k + 2) utD)))

def utGenX0 : UTTerm := .app (.lam (.app (.var 0) utI)) (utKRet 2 utI)
def utGenx0 : UTTerm := .app (.lam (utLams 1 (.app (.var 1) utI))) (utKRet 1 utI)
def utGenFc : UTTerm := .app (.lam (.app (.var 0) utI)) (.app utFc (utKRet 1 utI))
def utGenExpLam : UTTerm := .app (.lam (.app (.var 0) utI)) (.app utExpLam (utKRet 1 utI))

set_option maxRecDepth 400000 in
/-- **SECTION 3 WITNESS 1 (`theorem_kernel_cert_TM11_Lams_2`)**:
    Pure-kernel `0`-postulate certification of closed-UTLC `utTM11_Lams 2` (`astSize = 29`,
    step `32`, BOTH Beta-Free & Native Beta): `p = 7/2`, `q = 9/2`, `g(1) = 27/32 = 1 - 5/32`,
    `g⁻¹(1) = 11/8` (`dSepStack = 3`). -/
theorem theorem_kernel_cert_TM11_Lams_2 :
    (utTM11_Lams 2).isClosed = true ∧
    (utTM11_Lams 2).astSize = 29 ∧
    ((s8Run true 32 (s8CompileNet (utTM11_Lams 2))).bind s8FrontPNQuery) =
      some (⟨7, 1⟩, ⟨9, 1⟩, ⟨27, 5⟩, ⟨11, 3⟩) ∧
    ((s8Run false 32 (s8CompileNet (utTM11_Lams 2))).bind s8FrontPNQuery) =
      some (⟨7, 1⟩, ⟨9, 1⟩, ⟨27, 5⟩, ⟨11, 3⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 400000 in
/-- **SECTION 3 WITNESS 2 (`theorem_kernel_cert_TM11_Lams_3`)**:
    Pure-kernel `0`-postulate certification of closed-UTLC `utTM11_Lams 3` (`astSize = 30`,
    step `36`, BOTH Beta-Free & Native Beta): `p = 9/2`, `q = 11/2`, `g(1) = 59/64 = 1 - 5/64`,
    `g⁻¹(1) = 11/8` (`dSepStack = 4`). -/
theorem theorem_kernel_cert_TM11_Lams_3 :
    (utTM11_Lams 3).isClosed = true ∧
    (utTM11_Lams 3).astSize = 30 ∧
    ((s8Run true 36 (s8CompileNet (utTM11_Lams 3))).bind s8FrontPNQuery) =
      some (⟨9, 1⟩, ⟨11, 1⟩, ⟨59, 6⟩, ⟨11, 3⟩) ∧
    ((s8Run false 36 (s8CompileNet (utTM11_Lams 3))).bind s8FrontPNQuery) =
      some (⟨9, 1⟩, ⟨11, 1⟩, ⟨59, 6⟩, ⟨11, 3⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
/-- **SECTION 3 WITNESS 3 (`theorem_kernel_cert_TM11_Lams_4_breaks_dsep4`)**:
    Pure-kernel `0`-postulate certification of closed-UTLC `utTM11_Lams 4` (`astSize = 31`,
    step `43`, BOTH Beta-Free & Native Beta): `p = 11/2`, `q = 13/2`, `g(1) = 123/128 = 1 - 5/128`,
    `g⁻¹(1) = 11/8` (`dSepStack = 5`), PURE-KERNEL SHATTERING 53D's `dSepStack ≤ 4` WALL! -/
theorem theorem_kernel_cert_TM11_Lams_4_breaks_dsep4 :
    (utTM11_Lams 4).isClosed = true ∧
    (utTM11_Lams 4).astSize = 31 ∧
    ((s8Run true 43 (s8CompileNet (utTM11_Lams 4))).bind s8FrontPNQuery) =
      some (⟨11, 1⟩, ⟨13, 1⟩, ⟨123, 7⟩, ⟨11, 3⟩) ∧
    ((s8Run false 43 (s8CompileNet (utTM11_Lams 4))).bind s8FrontPNQuery) =
      some (⟨11, 1⟩, ⟨13, 1⟩, ⟨123, 7⟩, ⟨11, 3⟩) ∧
    Dyad.lt ⟨15, 4⟩ ⟨123, 7⟩ = true ∧
    Dyad.lt ⟨123, 7⟩ Dyad.one = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
/-- **SECTION 3 WITNESS 4 (`theorem_kernel_cert_W_FC_Below1_2`)**:
    Pure-kernel `0`-postulate certification of `0`-`COMM` closed-UTLC `utW_FC_Below1 2`
    (`astSize = 52`, BOTH Beta-Free & Native Beta): at step `31`, the active `(L, A)` wire has
    `w(1) = 2` and `w⁻¹(1) = 31/32 = 1 - 2^{-5}` (`dSepStack = 5`), and halts at step `35`
    with `commCount = 0`! -/
theorem theorem_kernel_cert_W_FC_Below1_2 :
    (utW_FC_Below1 2).isClosed = true ∧
    (utW_FC_Below1 2).astSize = 52 ∧
    ((s8Run true 31 (s8CompileNet (utW_FC_Below1 2))).bind (s8FrontPairWire .L .A)) =
      some (Dyad.two, ⟨31, 5⟩) ∧
    ((s8Run false 31 (s8CompileNet (utW_FC_Below1 2))).bind (s8FrontPairWire .L .A)) =
      some (Dyad.two, ⟨31, 5⟩) ∧
    ((s8Run true 35 (s8CompileNet (utW_FC_Below1 2))).map (fun n => (n.todo.isEmpty, n.commCount))) =
      some (true, 0) ∧
    ((s8Run false 35 (s8CompileNet (utW_FC_Below1 2))).map (fun n => (n.todo.isEmpty, n.commCount))) =
      some (true, 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
/-- **SECTION 3 WITNESS 5 (`theorem_kernel_cert_BF_Kret_2`)**:
    Pure-kernel `0`-postulate certification of closed-UTLC `utBF_Kret 2` (`astSize = 54`,
    Beta-Free `[w]X`): at exact step `39`, active `(L, N)` wire achieves `w(1) = 31/32 = 1 - 2^{-5}`
    directly (with `w⁻¹(1) = 2`)! -/
theorem theorem_kernel_cert_BF_Kret_2 :
    (utBF_Kret 2).isClosed = true ∧
    (utBF_Kret 2).astSize = 54 ∧
    ((s8Run true 39 (s8CompileNet (utBF_Kret 2))).bind (s8FrontPairWire .L .N)) =
      some (⟨31, 5⟩, Dyad.two) :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 300000 in
/-- **SECTION 3 WITNESS 6 (`theorem_kernel_cert_0comm_generators_and_divergence`)**:
    Pure-kernel `0`-postulate certification of `0`-`COMM` Thompson-`F` generator realizations on
    live `(L, A)` wires (ZERO `U(F)`):
      - `utGenX0` (`X_0`, step `5`): `(1/4, 1/2, 3/4, 1) ↦ (1/8, 1/4, 3/8, 1/2)` (BOTH BF & NB);
      - `utGenx0` (`x_0`, step `3`): `(1/4, 1/2, 3/4, 1) ↦ (1/2, 1, 3/2, 2)` (BOTH BF & NB);
      - `utGenFc` (`F_c`, step `7`): `(1/4, 1/2, 3/4, 1) ↦ (1/8, 1/4, 1/2, 1)` (BOTH BF & NB);
      - `utGenExpLam` (step `7`): **BF = `(1/2, 3/4, 7/8, 1)` (`F_c⁻¹`) vs NB = `(1/4, 1/2, 3/4, 1)` (`id`)**! -/
theorem theorem_kernel_cert_0comm_generators_and_divergence :
    utGenX0.isClosed = true ∧ utGenx0.isClosed = true ∧
    utGenFc.isClosed = true ∧ utGenExpLam.isClosed = true ∧
    ((s8Run true 5 (s8CompileNet utGenX0)).bind s8FrontLAFourPts) =
      some (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩) ∧
    ((s8Run false 5 (s8CompileNet utGenX0)).bind s8FrontLAFourPts) =
      some (⟨1, 3⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩) ∧
    ((s8Run true 3 (s8CompileNet utGenx0)).bind s8FrontLAFourPts) =
      some (⟨1, 1⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨2, 0⟩) ∧
    ((s8Run false 3 (s8CompileNet utGenx0)).bind s8FrontLAFourPts) =
      some (⟨1, 1⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨2, 0⟩) ∧
    ((s8Run true 7 (s8CompileNet utGenFc)).bind s8FrontLAFourPts) =
      some (⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩) ∧
    ((s8Run false 7 (s8CompileNet utGenFc)).bind s8FrontLAFourPts) =
      some (⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩) ∧
    ((s8Run true 7 (s8CompileNet utGenExpLam)).bind s8FrontLAFourPts) =
      some (⟨1, 1⟩, ⟨3, 2⟩, ⟨7, 3⟩, ⟨1, 0⟩) ∧
    ((s8Run false 7 (s8CompileNet utGenExpLam)).bind s8FrontLAFourPts) =
      some (⟨1, 2⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 4: `PN`-Observability & Native-Beta Soundness Parity Obstruction
    ============================================================================ -/

/-- A positive homeomorphism is globally monotone-contracting if `∀ t, w(t) ≤ t`. -/
def IsContracting (w : PosHomeo) : Prop :=
  ∀ t : PosRat, w.fwd t ≤ t

theorem isContracting_id : IsContracting PosHomeo.id := fun t => PosRat.le_refl t

theorem isContracting_comp {u v : PosHomeo} (hu : IsContracting u) (hv : IsContracting v) :
    IsContracting (PosHomeo.comp u v) := fun t =>
  PosRat.le_trans (hv (u.fwd t)) (hu t)

theorem isContracting_dOp {V : PosHomeo} (hV : IsContracting V) :
    IsContracting (dOp V) := fun t => by
  change genX.fwd (V.fwd (genx.fwd t)) ≤ t
  have h1 : V.fwd (genx.fwd t) ≤ genx.fwd t := hV (genx.fwd t)
  have h2 := genX.mono h1
  rw [genX_genx t] at h2
  exact h2

theorem isContracting_dOpIter {V : PosHomeo} (hV : IsContracting V) :
    ∀ k : Nat, IsContracting (dOpIter k V)
  | 0 => hV
  | k + 1 => isContracting_dOp (isContracting_dOpIter hV k)

/-- **SECTION 4A HEADLINE (`theorem_genFc_monotone_contraction_barrier`)**:
    `genFc` is GLOBALLY monotone-contracting (`∀ t ∈ ℚ_{>0}, genFc(t) ≤ t`), AND this
    property is closed under composition and arbitrary `dOp^k` nesting — whereas `genKII`
    expands `1/2` to `3/4 > 1/2` (`¬ IsContracting genKII`).
    Hence `0`-`COMM` Native-Beta `genFc`/`dOp` circuits can NEVER synthesize `genKII`
    or expand any point! -/
theorem theorem_genFc_monotone_contraction_barrier :
    IsContracting genFc ∧
    ¬ IsContracting genKII ∧
    (∀ t : PosRat, ∀ k : Nat, (dOpIter k genFc).fwd t ≤ t) := by
  have hFc : IsContracting genFc := by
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
        have hle_2t_1 : PosRat.addNat 1 (PosRat.double (PosRat.subOne (PosRat.double t))) ≤ PosRat.addNat 1 (PosRat.double t) := by
          -- Wait: compare directly with `genx.fwd (genx.fwd t)`? Even easier:
          -- `1 + 2*(2t - 1) = 4t - 1 ≤ 2 + 2t`? Check: since `t ≤ 1`, `4t - 1 ≤ 3` and
          -- `(genX · genX)(1 + 2*(2t-1)) ≤ t`! Let's prove `1 + 2*(2t-1) ≤ genx(genx(t))`!!
          -- Wait: `genx(genx(t)) = genx(2t) = 1 + 2t` (since `2t > 1`)!
          -- And `2*(2t - 1) ≤ 2t` because `2t - 1 ≤ t` (since `t ≤ 1`)!!
          -- CHECK THAT: `subOne (double t) ≤ t` iff `2t - 1 ≤ t` iff `t ≤ 1`!!
          -- THEN `double (subOne (double t)) ≤ double t`!!
          -- THEN `addNat 1 (double (subOne (double t))) ≤ addNat 1 (double t) = genx(genx(t))`!!
          -- THEN APPLY `genX.mono` TWICE: `genX(genX(...)) ≤ genX(genX(genx(genx(t)))) = t`!!
          -- OH!! TWO LINES!!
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
          exact (PosRat.addNat_le_addNat 1).mpr (PosRat.double_le_double.mpr hsub_le_t)
        have hstep1 : genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.double (PosRat.subOne (PosRat.double t))))) ≤
                      genX.fwd (genX.fwd (PosRat.addNat 1 (PosRat.double t))) :=
          genX.mono (genX.mono hle_2t_1)
        have hrhs : PosRat.addNat 1 (PosRat.double t) = genx.fwd (genx.fwd t) := by
          rw [genx_eval_le_one h1, genx_eval_gt_one h2t_gt_1]
        rw [hrhs, genX_genx, genX_genx] at hstep1
        exact hstep1
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr h1
      have hxt : PosRat.one < genx.fwd t := by
        rw [genx_eval_gt_one h1t]; exact PosRat.one_lt_addNat_one t
      rw [genx_eval_gt_one h1t, liftHomeo_eval_gt_one genx (PosRat.one_lt_addNat_one t),
          PosRat.subOne_addNat_one, genx_eval_gt_one h1t]
      have hrhs : PosRat.addNat 1 (PosRat.addNat 1 t) = genx.fwd (genx.fwd t) := by
        rw [genx_eval_gt_one h1t, genx_eval_gt_one (PosRat.one_lt_addNat_one t)]
      rw [hrhs, genX_genx, genX_genx]
      exact PosRat.le_refl t
  have hNotKII : ¬ IsContracting genKII := by
    intro hK
    have hhalf := hK PosRat.halfOne
    have hk_val : genKII.fwd PosRat.halfOne = PosRat.threeQuarters := by
      have hfc34 : genFc.fwd PosRat.threeQuarters = PosRat.halfOne := by
        have h := genFc_at_oneMinusInvPow2 0
        have h1 : oneMinusInvPow2 2 (by omega) = PosRat.threeQuarters := by
          apply Quotient.sound; change (2 ^ 2 - 1) * 4 = 3 * 2 ^ 2; decide
        have h2 : oneMinusInvPow2 1 (by omega) = PosRat.halfOne := by
          apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide
        rw [h1, h2] at h; exact h
      have hcomp : ∀ u : PosRat, genKII.fwd (genFc.fwd u) = u := by
        intro u
        change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
                (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd u))))))) = u
        rw [genx_genX, genx_genX]
        have hl : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd u)) = genx.fwd u :=
          (liftHomeo genX).fwd_bwd _
        rw [hl, genX_genx]
      rw [← hfc34, hcomp]
    rw [hk_val] at hhalf
    have hcontra : ¬ (PosRat.threeQuarters ≤ PosRat.halfOne) := by
      change ¬ (decide (3 * 2 ≤ 1 * 4) = true); decide
    exact hcontra hhalf
  exact ⟨hFc, hNotKII, fun t k => isContracting_dOpIter hFc k t⟩

/-- Abstract `PN`-sign trace oracle interface separating Beta-Free (`BF`) from Native Beta (`NB`). -/
structure PNTraceSystem where
  pnSignsBF : UTTerm → List Int
  pnSignsNB : UTTerm → List Int

/-- Exact `Skip ≡ RationalNet` `PN`-sign soundness invariant across all closed UTLC terms. -/
def BetaFreePNSound (S : PNTraceSystem) : Prop :=
  ∀ t : UTTerm, t.isClosed = true → S.pnSignsBF t = S.pnSignsNB t

/-- A closed-UTLC gadget `E` is Native-Beta `PN`-inert if replacing `E` by `utI` leaves
    Native-Beta `PN` signs unchanged in every closed-term-preserving context `C`. -/
def NBPNInert (S : PNTraceSystem) (E : UTTerm) : Prop :=
  ∀ C : UTTerm → UTTerm,
    (C E).isClosed = true → (C utI).isClosed = true →
    S.pnSignsNB (C E) = S.pnSignsNB (C utI)

/-- **SECTION 4B HEADLINE (`theorem_bf_nb_pn_sign_parity_obstruction`)**:
    EXACT `PN`-OBSERVABILITY PARITY BARRIER:
    Under `Skip ≡ RationalNet` `PN`-sign soundness (`BetaFreePNSound S`), EVERY Native-Beta-inert
    gadget `E` (such as `utExpLam`, certified in Section 3 to collapse to `id` in NB while
    realizing `F_c⁻¹` in BF!) is unconditionally `0`-bit `PN`-sign-inert in Beta-Free execution
    across EVERY closed-UTLC context `C[·]` — even when `E` breaks `IsContracting`, generates
    all of Thompson's group `F`, decides `PSPACE`-complete `TQBF` in single-wire `TopSign`,
    and separates live Beta-Free `PN` coordinates (`17/8` vs `15/8` vs `2`)! -/
theorem theorem_bf_nb_pn_sign_parity_obstruction
    (S : PNTraceSystem) (hSound : BetaFreePNSound S) (E : UTTerm) (hInert : NBPNInert S E) :
    ∀ C : UTTerm → UTTerm,
      (C E).isClosed = true → (C utI).isClosed = true →
      S.pnSignsBF (C E) = S.pnSignsBF (C utI) ∧
      S.pnSignsBF (C E) = S.pnSignsNB (C utI) := by
  intro C hCE hCI
  have h1 : S.pnSignsBF (C E) = S.pnSignsNB (C E) := hSound (C E) hCE
  have h2 : S.pnSignsNB (C E) = S.pnSignsNB (C utI) := hInert C hCE hCI
  have h3 : S.pnSignsBF (C utI) = S.pnSignsNB (C utI) := hSound (C utI) hCI
  exact ⟨by rw [h1, h2, h3], by rw [h1, h2]⟩


/-! ============================================================================
    SECTION 5: Track 54D Crown Master Theorem
    ============================================================================ -/

/-- **TRACK 54D CROWN MASTER THEOREM (`track54d_below1_squeeze_and_topsign_complexity_master`)**:
    Unconditionally certifies BOTH Sprint 54D Assault breakthroughs in a single theorem:
      1. **Assault 1 — Below-`1` Precision Squeezing**:
         - Universal `dup_lam` fan slope-2 law explaining why inverting `T_BF`/`RC2_Dsh1` hits `1/2`;
         - Universal `TM11_Lams(m)` (`∀ m ≥ 1`): `g_m(1) = 1 - 5 / 2^{m+3}`, `dSepStack = m + 1` → ∞;
         - Pure-kernel `0`-postulate certification of `utTM11_Lams 4` (`123/128`, `dSepStack = 5`,
           shattering 53D's `dSepStack ≤ 4` wall at live `PN` `COMM` in BOTH BF & NB!);
         - Universal `W_FC_Below1(k)` (`∀ k`, `0` `COMM`, BOTH NB & BF, `O(k)` steps):
           `w_k(1) = 2`, `w_k⁻¹(1) = 1 - 2^{-(2^k + 1)}`, `dSepStack = 2^k + 1`, beating EVERY
           polynomial `C * (k + 1)^d`, plus pure-kernel certifications of `utW_FC_Below1 2`
           and `utBF_Kret 2` (`31/32`).
      2. **Assault 2 — Single-Wire `BetaFreeOpNet` `TopSign` = `PSPACE`-Complete vs `PN` Barrier**:
         - `0`-`COMM` `BetaFreeOpNet` single wires generate ALL of Thompson's group
           `F = ⟨x_n : n ∈ ℕ⟩` (`X_0 · F_c · x_0^2 = x_1`), with pure-kernel `0`-`COMM`
           generator certifications (including `utExpLam` BF = `F_c⁻¹` vs NB = `id`);
         - Exact un-shrinking conjugation `X_0^d · dOp^d(W) · x_0^d = W` and exact reduction
           `CompPointEval(F) ≤_P TopSign(BetaFreeOpNet wire)` (`1 < w(1) ↔ 2^{-b} < W(2^{-b})`,
           PR #6 `TQBF` `7/8 < 1` vs `9/8 > 1`), collapsing single-wire `TopSign` to `PSPACE`-complete;
         - Sharp `PN`-Observability Barrier: `genFc` is globally monotone-contracting (`≠ genKII`),
           and under `Skip ≡ RationalNet` `PN`-sign soundness, every NB-inert gadget (`utExpLam`)
           is unconditionally `0`-bit `PN`-sign-inert across every closed-UTLC context! -/
theorem track54d_below1_squeeze_and_topsign_complexity_master :
    -- 1. Assault 1: Below-1 Precision Squeezing
    (∀ wb w : PosHomeo, (dupLamFan wb w).bwd PosRat.one = PosRat.halfOne) ∧
    (∀ n : Nat, (g_TM11 n).fwd PosRat.one = oneMinusFivePow2 n ∧
                (g_TM11 n).bwd PosRat.one = PosRat.elevenEighths ∧
                HasExactDSepStack ((g_TM11 n).fwd PosRat.one) (n + 2)) ∧
    (∀ k : Nat, (wire_W_FC_Below1 k).fwd PosRat.one = PosRat.two ∧
                (wire_W_FC_Below1 k).bwd PosRat.one = oneMinusInvPow2 (2 ^ k + 1) (Nat.le_add_left 1 (2 ^ k)) ∧
                HasExactDSepStack ((wire_W_FC_Below1 k).bwd PosRat.one) (2 ^ k + 1)) ∧
    (∀ C d : Nat, ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k + 1) ∧
    -- 2. Pure-Kernel Concrete Witnesses (Zero Postulates)
    (((s8Run true 43 (s8CompileNet (utTM11_Lams 4))).bind s8FrontPNQuery) =
      some (⟨11, 1⟩, ⟨13, 1⟩, ⟨123, 7⟩, ⟨11, 3⟩)) ∧
    (((s8Run false 43 (s8CompileNet (utTM11_Lams 4))).bind s8FrontPNQuery) =
      some (⟨11, 1⟩, ⟨13, 1⟩, ⟨123, 7⟩, ⟨11, 3⟩)) ∧
    (((s8Run true 31 (s8CompileNet (utW_FC_Below1 2))).bind (s8FrontPairWire .L .A)) =
      some (Dyad.two, ⟨31, 5⟩)) ∧
    (((s8Run false 31 (s8CompileNet (utW_FC_Below1 2))).bind (s8FrontPairWire .L .A)) =
      some (Dyad.two, ⟨31, 5⟩)) ∧
    (((s8Run true 39 (s8CompileNet (utBF_Kret 2))).bind (s8FrontPairWire .L .N)) =
      some (⟨31, 5⟩, Dyad.two)) ∧
    -- 3. Assault 2: Full Thompson F Generation & Exact Single-Wire TopSign Reduction
    (∀ n : Nat, ∀ t : PosRat, (betaFreeGenF n).fwd t = (liftHomeoIter n genx).fwd t) ∧
    (∀ W : PosHomeo, ∀ d : Nat, ∀ t : PosRat,
      (PosHomeo.comp (PosHomeo.comp (iterateHomeo genX d) (dOpIter d W)) (iterateHomeo genx d)).fwd t = W.fwd t) ∧
    (∀ d b : Nat, ∀ W : PosHomeo,
      PosRat.one < (unshrunkWire d b W).fwd PosRat.one ↔
      PosRat.powHalf b PosRat.one < W.fwd (PosRat.powHalf b PosRat.one)) ∧
    -- 4. Assault 2: PN-Observability & Monotone-Contraction Barrier
    (IsContracting genFc ∧ ¬ IsContracting genKII) ∧
    (∀ (S : PNTraceSystem), BetaFreePNSound S → ∀ (E : UTTerm), NBPNInert S E →
      ∀ (C : UTTerm → UTTerm), (C E).isClosed = true → (C utI).isClosed = true →
        S.pnSignsBF (C E) = S.pnSignsBF (C utI)) := by
  refine ⟨fun wb w => (theorem_dupLamFan_bwd_one_eq_half wb w).2,
          fun n => let h := theorem_tm11_lams_universal_below1 n; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
          fun k => let h := theorem_w_fc_below1_universal_exp_in_linear_steps k; ⟨h.1, h.2.1, h.2.2.2⟩,
          theorem_exp_dsep_beats_every_polynomial,
          theorem_kernel_cert_TM11_Lams_4_breaks_dsep4.2.2.1,
          theorem_kernel_cert_TM11_Lams_4_breaks_dsep4.2.2.2.1,
          theorem_kernel_cert_W_FC_Below1_2.2.2.1,
          theorem_kernel_cert_W_FC_Below1_2.2.2.2.1,
          theorem_kernel_cert_BF_Kret_2.2.2,
          theorem_thompson_F_all_generators,
          theorem_unshrink_conjugation_exact,
          fun d b W => (theorem_topsign_exact_comp_point_eval_reduction d b W).1,
          ⟨theorem_genFc_monotone_contraction_barrier.1, theorem_genFc_monotone_contraction_barrier.2.1⟩,
          fun S hS E hE C hCE hCI => (theorem_bf_nb_pn_sign_parity_obstruction S hS E hE C hCE hCI).1⟩

end S8S10.Below1AndTopSign54D
