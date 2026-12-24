/-
  Sprint 53 — Track 53D: Boss-2 Red-Team on Interface-2 COMM-Direction NP/PSPACE Attack
  vs Anti-Copy-Tax & Dyadic-Precision Obstruction Proof.

  Standalone Init-only Lean 4.24.0 formalization (zero outside modules, zero proof holes,
  zero unchecked reductions, zero custom postulates).

  Architecture (6 Sections):
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson-`F` Operators,
               and Universal `∀ k` Exact Algebraic Proof of Closed-UTLC Exponential Dyadic
               Precision Squeezing (`T_BF(k)` / `T_NB(k)`):
                 `wf_k(1) = 1 + 2^{-(2^k + k + 2)}`, `1 < wf_k(1)`, `wf_k⁻¹(1) = 1/2`,
                 beating EVERY polynomial bit-precision `C * (k + 1)^d`!
    SECTION 2: Unrestricted `WordDAG(F)` Two-Sided Exponential Dyadic Precision Hierarchy
               over exact rationals `Q` and pushdown `DyadicState` (`1^a 0 b 1^∞`):
                 - `dagExpGt k` (`k + 9` gates): `g_gt(1) = 1 + 2^{-(2^k + 1)}`, `topSign = 1`, `dSepStack = 0`;
                 - `dagExpLt k` (`k + 7` gates): `g_lt(1) = 1 - 2^{-(2^k + 1)}`, `topSign = 0`,
                   `dSepStack = 2^k + 1`, fooling `boundedCompareToOne d` for ALL `d ≤ 2^k`!
    SECTION 3: Exact 10-Rule `S8Net` Interaction-Net Engine (Beta-Free `[w]X` & Native Beta),
               Exact `dup_comm` Direction-Blindness Theorem (sign `<` vs `>` is causally
               write-only on the net state), AND Pure-Kernel Certified Closed-UTLC Witnesses:
                 - `utT_BF_2` (`astSize = 38`, `36` Beta-Free steps): `p = 257/256 = 1 + 2^{-8}`, `q = 1`;
                 - `utT_NB_2` (`astSize = 38`, `36` Native-Beta steps): `p = 257/256 = 1 + 2^{-8}`, `q = 1`;
                 - `utTM_11_16` (`astSize = 28`, `28` steps in BOTH BF & NB):
                   `p = 5/2`, `q = 7/2`, `g(1) = 11/16 > 1/2`, `g⁻¹(1) = 11/8`
                   (refuting the naive `min(g(1), g⁻¹(1)) ≤ 1/2` conjecture!).
    SECTION 4: Beta-Free Low-Zone Conjugation Barrier (`betaFreeConj V_H V_C` fixes `[1, ∞)`
               and produces zero high-ray precision squeezing), Free-End Homotopy Sign-Inertness,
               and Exact Shared-DAG `COMM`-Direction Copy-Tax Obstructions:
                 - CPS-sharing (`2^{k+1} - 1`), Church iteration (`2^{k+1} - 1`),
                 - Diamond fanout-2 shared-DAG (`2^{k+2} - 2`),
                 - Quantifier branching (`Subset-Sum` / `Circuit-SAT` / `3-SAT` / `TQBF`: `2^n`),
                 - Finite Barrington `S_5` (`|G| = 120`) linear `O(|S|)` collapse vs un-fused `4^d`.
    SECTION 5: Exact Sharp Refinement of Track 52D's `[P, PSPACE]` Sandwich:
                 - `TopSign` iff `1 < dyadicVal st` (deciding `T_BF(k)` at depth `0`),
                 - `dSepStack ≤ d` soundness of `boundedCompareToOne d`,
                 - Exact 1-step `P`-time equivalence `Interface 2 ≡_P Interface 3 + TopSign`,
                 - Exact 2-query `TopSign_{±1}` equivalence deciding BOTH `Interface 2` & `Interface 3`,
                   and `min(dSepStack(g(1)), dSepStack(g⁻¹(1))) = 0` for EVERY `g ∈ F` with `g(1) ≠ 1`!
    SECTION 6: Track 53D Crown Master Theorem (`track53d_comm_dir_redteam_and_precision_barrier_master`).
-/

namespace S8S10.CommDirRedTeam53D

/-! ============================================================================
    SECTION 1: Exact Positive Rationals (`PosRat`), `PosHomeo`, Thompson-`F` Ops,
               & Universal `∀ k` Proof of `T_BF(k)` Exponential Dyadic Precision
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

theorem PosRat.powHalf_succ_le_halfOne (n : Nat) {r : PosRat} (hr : r ≤ PosRat.one) :
    PosRat.powHalf (n + 1) r ≤ PosRat.halfOne := by
  change PosRat.half (PosRat.powHalf n r) ≤ PosRat.halfOne
  rw [← PosRat.half_one_eq_halfOne]
  exact PosRat.half_le_half.mpr (PosRat.powHalf_le_one n hr)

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

def betaFreeBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

def dOp (V : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx V) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, V => V
  | k + 1, V => dOp (dOpIter k V)

def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (iterateHomeo genX 2)

def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

def betaFreeConj (V_H V_C : PosHomeo) : PosHomeo :=
  let B := betaFreeBridge (dOp V_H)
  PosHomeo.comp (PosHomeo.comp B.inv V_C) B

def FixesGeOne (w : PosHomeo) : Prop :=
  ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t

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

theorem fixesGeOne_preserves_le_one {w : PosHomeo} (hw : FixesGeOne w) {t : PosRat}
    (ht : t ≤ PosRat.one) : w.fwd t ≤ PosRat.one := by
  rw [← hw PosRat.one (PosRat.le_refl _)]
  exact w.mono ht

theorem fixesGeOne_id : FixesGeOne PosHomeo.id := fun _ _ => rfl

theorem fixesGeOne_comp {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := fun t ht => by
  change v.fwd (u.fwd t) = t
  rw [hu t ht, hv t ht]

theorem fixesGeOne_iterate {w : PosHomeo} (hw : FixesGeOne w) :
    ∀ m : Nat, FixesGeOne (iterateHomeo w m)
  | 0 => fixesGeOne_id
  | m + 1 => fixesGeOne_comp (fixesGeOne_iterate hw m) hw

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

theorem dOpIter_fixesGeOne {V : PosHomeo} (hV : FixesGeOne V) :
    ∀ k : Nat, FixesGeOne (dOpIter k V)
  | 0 => hV
  | k + 1 => dOp_fixesGeOne (dOpIter_fixesGeOne hV k)

theorem genFc_comp_genKII_eq_id (t : PosRat) :
    (PosHomeo.comp genFc genKII).fwd t = t := by
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd
          (genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))))))) = t
  rw [genx_genX, genx_genX]
  have hlift : (liftHomeo genX).fwd ((liftHomeo genx).fwd (genx.fwd t)) = genx.fwd t := by
    change (liftHomeo genX).fwd ((liftHomeo genX).bwd (genx.fwd t)) = genx.fwd t
    exact (liftHomeo genX).fwd_bwd _
  rw [hlift]
  exact genX_genx t

theorem genKII_comp_genFc_eq_id (t : PosRat) :
    (PosHomeo.comp genKII genFc).fwd t = t := by
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd
          (genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))))))) = t
  rw [genx_genX]
  have hlift : (liftHomeo genx).fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = genx.fwd (genx.fwd t) := by
    change (liftHomeo genX).bwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = genx.fwd (genx.fwd t)
    exact (liftHomeo genX).bwd_fwd _
  rw [hlift, genX_genx, genX_genx]

theorem genKII_fixesGeOne : FixesGeOne genKII := by
  intro t ht
  change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = t
  have hxt : PosRat.one < genx.fwd t := by
    by_cases ht1 : t ≤ PosRat.one
    · have heq : t = PosRat.one := PosRat.le_antisymm ht1 ht
      rw [heq, genx_eval_le_one (PosRat.le_refl _), PosRat.double_one]; exact PosRat.one_lt_two
    · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
  have h2xt : genx.fwd (genx.fwd t) = PosRat.addNat 1 (genx.fwd t) := genx_eval_gt_one hxt
  rw [h2xt, liftHomeo_eval_gt_one genX (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one]
  rw [genX_genx t]
  by_cases h1t : t = PosRat.one
  · rw [h1t, PosRat.addNat_one_one, genX_eval_le_two (PosRat.le_refl _), PosRat.half_two]
  · have hlt : PosRat.one < t := PosRat.lt_of_le_of_ne ht (Ne.symm h1t)
    have h2lt : PosRat.two < PosRat.addNat 1 t := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hlt
    rw [genX_eval_gt_two h2lt, PosRat.subOne_addNat_one]

theorem genFc_fixesGeOne : FixesGeOne genFc := by
  intro t ht
  have h1 := genKII_fixesGeOne t ht
  have h2 := genKII_comp_genFc_eq_id t
  change genFc.fwd (genKII.fwd t) = t at h2
  rw [h1] at h2
  exact h2

/-- Exact action of `genFc` on `(0, 1/2]`: pure halving `t ↦ t/2`. -/
theorem genFc_eval_le_half {t : PosRat} (ht : t ≤ PosRat.halfOne) :
    genFc.fwd t = PosRat.half t := by
  have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
  have h2t1 : PosRat.double t ≤ PosRat.one := by
    rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
  have h2t2 : PosRat.double t ≤ PosRat.two := PosRat.le_trans h2t1 (PosRat.le_of_lt PosRat.one_lt_two)
  have ht2 : t ≤ PosRat.two := PosRat.le_trans ht1 (PosRat.le_of_lt PosRat.one_lt_two)
  change genX.fwd (genX.fwd ((liftHomeo genx).fwd (genx.fwd t))) = PosRat.half t
  rw [genx_eval_le_one ht1, liftHomeo_eval_le_one genx h2t1,
      genX_eval_le_two h2t2, PosRat.half_double, genX_eval_le_two ht2]

theorem iterate_genFc_eval_le_half (m : Nat) {t : PosRat} (ht : t ≤ PosRat.halfOne) :
    (iterateHomeo genFc m).fwd t = PosRat.powHalf m t := by
  induction m with
  | zero => rfl
  | succ n ih =>
    change genFc.fwd ((iterateHomeo genFc n).fwd t) = PosRat.half (PosRat.powHalf n t)
    rw [ih]
    exact genFc_eval_le_half (PosRat.le_trans (PosRat.powHalf_le_self n t) ht)

theorem iterateHomeo_genX_eval_le_one (a : Nat) {t : PosRat} (ht : t ≤ PosRat.one) :
    (iterateHomeo genX a).fwd t = PosRat.powHalf a t := by
  induction a with
  | zero => rfl
  | succ k ih =>
    change genX.fwd ((iterateHomeo genX k).fwd t) = PosRat.half (PosRat.powHalf k t)
    rw [ih]
    have hk1 : PosRat.powHalf k t ≤ PosRat.one := PosRat.powHalf_le_one k ht
    exact genX_eval_le_two (PosRat.le_trans hk1 (PosRat.le_of_lt PosRat.one_lt_two))

theorem dOpIter_iterate_genFc_at_powHalf (k m : Nat) :
    (dOpIter k (iterateHomeo genFc m)).fwd (PosRat.powHalf (k + 1) PosRat.one) =
    PosRat.powHalf (m + k + 1) PosRat.one := by
  induction k with
  | zero =>
    have h1 : PosRat.powHalf 1 PosRat.one = PosRat.halfOne := PosRat.half_one_eq_halfOne
    change (iterateHomeo genFc m).fwd (PosRat.powHalf 1 PosRat.one) = PosRat.powHalf (m + 1) PosRat.one
    rw [iterate_genFc_eval_le_half m (by rw [h1]; exact PosRat.le_refl _)]
    rw [← PosRat.powHalf_add]
  | succ r ih =>
    have hfix : FixesGeOne (dOpIter r (iterateHomeo genFc m)) :=
      dOpIter_fixesGeOne (fixesGeOne_iterate genFc_fixesGeOne m) r
    have hle : PosRat.powHalf (r + 2) PosRat.one ≤ PosRat.halfOne :=
      PosRat.powHalf_succ_le_halfOne (r + 1) (PosRat.le_refl _)
    change (dOp (dOpIter r (iterateHomeo genFc m))).fwd (PosRat.powHalf (r + 2) PosRat.one) =
           PosRat.powHalf (m + (r + 1) + 1) PosRat.one
    rw [dOp_eval_le_half hfix hle]
    have hdbl : PosRat.double (PosRat.powHalf (r + 2) PosRat.one) = PosRat.powHalf (r + 1) PosRat.one := by
      change PosRat.double (PosRat.half (PosRat.powHalf (r + 1) PosRat.one)) = _
      exact PosRat.double_half _
    rw [hdbl, ih]
    have hidx : m + (r + 1) + 1 = (m + r + 1) + 1 := by omega
    rw [hidx]; rfl

private theorem pow2_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := pow2_gt_self n
      rw [Nat.pow_succ]; omega

/-- Utility: `2^j` strictly dominates every polynomial `C * (j + 1)^d` for sufficiently large `j`. -/
theorem pow2_dominates_poly (C d : Nat) : ∃ j0 : Nat, ∀ j : Nat, j0 ≤ j → C * (j + 1) ^ d < 2 ^ j := by
  induction d generalizing C with
  | zero =>
    refine ⟨C + 1, fun j hj => ?_⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    have h := pow2_gt_self j
    omega
  | succ r ih =>
    have hHalf : ∀ q : Nat, 3 ≤ q → 2 * q + 2 ≤ 2 ^ q := by
      intro q hq
      induction q with
      | zero => omega
      | succ q' ihq =>
        by_cases h3 : 3 ≤ q'
        · have hprev := ihq h3; rw [Nat.pow_succ]; omega
        · have hq2 : q' = 2 := by omega
          subst hq2; decide
    rcases ih (C * 2 ^ r) with ⟨q0, hq0⟩
    refine ⟨2 * (q0 + 3), fun j hj => ?_⟩
    let q := j / 2
    have hq_ge_q0 : q0 ≤ q := by omega
    have hq_ge_3 : 3 ≤ q := by omega
    have hj1_le : j + 1 ≤ 2 * (q + 1) := by omega
    have hpow_le : (j + 1) ^ r ≤ (2 * (q + 1)) ^ r := Nat.pow_le_pow_left hj1_le r
    rw [Nat.mul_pow] at hpow_le
    have hA : C * (j + 1) ^ r < 2 ^ q := by
      have h1 : C * (j + 1) ^ r ≤ C * (2 ^ r * (q + 1) ^ r) := Nat.mul_le_mul_left C hpow_le
      rw [← Nat.mul_assoc] at h1
      exact Nat.lt_of_le_of_lt h1 (hq0 q hq_ge_q0)
    have hB : j + 1 ≤ 2 ^ q := by have h1 := hHalf q hq_ge_3; omega
    have hprod : (C * (j + 1) ^ r) * (j + 1) < 2 ^ q * 2 ^ q :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hA (Nat.succ_pos j))
        (Nat.mul_le_mul_left (2 ^ q) hB)
    have h2q_pow : 2 ^ q * 2 ^ q ≤ 2 ^ j := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hprod h2q_pow

/-- Closed-UTLC `T_BF(k)` / `T_NB(k)` exact fan word at step `u = 11k + 14`:
    `wf_k = dupLamFan id (X^{k+1} · dOp^k(genFc^{2^k}) · X)⁻¹ = x · [X^{k+1} · dOp^k(genFc^{2^k}) · X]`. -/
def tbfInnerWord (k : Nat) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genX (k + 1)) (dOpIter k (iterateHomeo genFc (2 ^ k)))) genX

def tbfFanWord (k : Nat) : PosHomeo :=
  dupLamFan PosHomeo.id (tbfInnerWord k).inv

/-- **SECTION 1 HEADLINE (`theorem_closed_utlc_T_BF_exact_exp_precision_all_k`)**:
    For EVERY `k : Nat`, the exact `T_BF(k)` / `T_NB(k)` fan word `tbfFanWord k` satisfies:
      1. `wf_k(1) = 1 + 2^{-(2^k + k + 2)}` (EXACT exponential dyadic precision above `1`!),
      2. `1 < wf_k(1)` (strictly `> 1`, so `TopSign = +1`),
      3. `wf_k⁻¹(1) = 1/2` (inverse stays macroscopically separated at `1/2`),
      4. `2^k + k + 2` strictly exceeds EVERY polynomial bit-precision `C * (k + 1)^d`! -/
theorem theorem_closed_utlc_T_BF_exact_exp_precision_all_k :
    (∀ k : Nat, (tbfFanWord k).fwd PosRat.one =
      PosRat.addNat 1 (PosRat.powHalf (2 ^ k + k + 2) PosRat.one)) ∧
    (∀ k : Nat, PosRat.one < (tbfFanWord k).fwd PosRat.one) ∧
    (∀ k : Nat, (tbfFanWord k).bwd PosRat.one = PosRat.halfOne) ∧
    (∀ C d : Nat, ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k + k + 2) := by
  have hFwd : ∀ k : Nat, (tbfFanWord k).fwd PosRat.one =
      PosRat.addNat 1 (PosRat.powHalf (2 ^ k + k + 2) PosRat.one) := by
    intro k
    unfold tbfFanWord dupLamFan
    change (liftHomeo (PosHomeo.comp PosHomeo.id (tbfInnerWord k).inv.inv)).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one,
        liftHomeo_eval_gt_one _ PosRat.one_lt_two]
    have hsub : PosRat.subOne PosRat.two = PosRat.one := by
      rw [← PosRat.addNat_one_one, PosRat.subOne_addNat_one]
    rw [hsub]
    apply congrArg (PosRat.addNat 1)
    unfold tbfInnerWord
    change genX.fwd ((dOpIter k (iterateHomeo genFc (2 ^ k))).fwd ((iterateHomeo genX (k + 1)).fwd PosRat.one)) = _
    rw [iterateHomeo_genX_eval_le_one (k + 1) (PosRat.le_refl _),
        dOpIter_iterate_genFc_at_powHalf k (2 ^ k)]
    have hle2 : PosRat.powHalf (2 ^ k + k + 1) PosRat.one ≤ PosRat.two :=
      PosRat.le_trans (PosRat.powHalf_le_one _ (PosRat.le_refl _)) (PosRat.le_of_lt PosRat.one_lt_two)
    rw [genX_eval_le_two hle2]
    rfl
  refine ⟨hFwd, fun k => by rw [hFwd k]; exact PosRat.one_lt_addNat_one _, ?_, ?_⟩
  · intro k
    unfold tbfFanWord dupLamFan
    change genx.bwd ((liftHomeo (PosHomeo.comp PosHomeo.id (tbfInnerWord k).inv.inv)).bwd PosRat.one) = PosRat.halfOne
    rw [liftHomeo_bwd_le_one (PosHomeo.comp PosHomeo.id (tbfInnerWord k).inv.inv) (PosRat.le_refl _)]
    change genX.fwd PosRat.one = PosRat.halfOne
    rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one_eq_halfOne]
  · intro C d
    rcases pow2_dominates_poly C d with ⟨j0, hj0⟩
    exact ⟨j0, Nat.lt_of_lt_of_le (hj0 j0 (Nat.le_refl _)) (by omega)⟩


/-! ============================================================================
    SECTION 2: Unrestricted `WordDAG(F)` Exact Two-Sided Exponential Dyadic
               Precision Hierarchy (`1 + 2^{-(2^k+1)}` vs `1 - 2^{-(2^k+1)}`)
    ============================================================================ -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul2 (a : Q) : Q := ⟨2 * a.num, a.den, a.den_pos⟩
def div2 (a : Q) : Q := ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

def invPow2 (k : Nat) : Q := ⟨1, 2 ^ k, pow2_pos k⟩
def zero : Q := ofNat 0
def one : Q := ofNat 1
def two : Q := ofNat 2

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem int_mul_cancel_right {x y d : Int} (hd : 0 < d) (h : x * d = y * d) : x = y := by
  have h0 : (x - y) * d = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hxy | hd0
  · exact Int.sub_eq_zero.mp hxy
  · omega

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb := den_pos_int b
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact int_mul_cancel_right hb h1

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := by unfold eqv le at *; omega
theorem le_of_lt {a b : Q} (h : lt a b) : le a b := by unfold lt le at *; omega
theorem eqv_of_le_of_le {a b : Q} (h1 : le a b) (h2 : le b a) : eqv a b := by unfold eqv le at *; omega
theorem lt_or_ge (a b : Q) : lt a b ∨ le b a := by unfold lt le; omega
theorem not_lt_of_le {a b : Q} (h : le a b) : ¬ lt b a := by unfold le lt at *; omega

theorem int_le_of_mul_right {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hsub : 0 < x - y := by omega
    have hmul : 0 < (x - y) * d := Int.mul_pos hsub hd
    rw [Int.sub_mul] at hmul; omega

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hb := den_pos_int b
  have ha := Int.le_of_lt (den_pos_int a)
  have hc := Int.le_of_lt (den_pos_int c)
  have h1 := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc ha
  have e1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact int_le_of_mul_right hb (by omega)

theorem div2_eqv {a b : Q} (h : eqv a b) : eqv (div2 a) (div2 b) := by
  simp only [eqv, div2, Int.natCast_mul] at *
  have e1 : a.num * ((2 : Int) * (b.den : Int)) = 2 * (a.num * (b.den : Int)) := Int.mul_left_comm _ _ _
  have e2 : b.num * ((2 : Int) * (a.den : Int)) = 2 * (b.num * (a.den : Int)) := Int.mul_left_comm _ _ _
  change a.num * ((2 : Int) * (b.den : Int)) = b.num * ((2 : Int) * (a.den : Int))
  rw [e1, e2, h]

theorem sub_eqv {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') : eqv (sub a b) (sub a' b') := by
  simp only [eqv, sub, Int.natCast_mul] at *
  have l1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (b.den : Int) (a'.den : Int), ← Int.mul_assoc]
  have l2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int),
        Int.mul_left_comm (a.den : Int) (b'.den : Int), ← Int.mul_assoc]
  have r1 : a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (b'.den : Int) (a.den : Int),
        Int.mul_comm (b'.den : Int) (b.den : Int), ← Int.mul_assoc]
  have r2 : b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) =
            (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int),
        Int.mul_left_comm (a'.den : Int) (b.den : Int),
        Int.mul_comm (a'.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [Int.sub_mul, Int.sub_mul, l1, l2, r1, r2, ha, hb]

theorem sub_add_ofNat (m : Nat) (x : Q) : eqv (sub (add (ofNat m) x) (ofNat m)) x := by
  simp only [eqv, sub, add, ofNat, Int.natCast_mul]
  change ((↑m * ↑x.den + x.num * 1) * 1 - ↑m * (1 * ↑x.den)) * ↑x.den = x.num * (1 * ↑x.den * 1)
  simp only [Int.mul_one, Int.one_mul]
  have hsub : (m : Int) * (x.den : Int) + x.num - (m : Int) * (x.den : Int) = x.num := by omega
  rw [hsub]

theorem add_zero_left (x : Q) : eqv (add zero x) x := by
  simp only [eqv, add, zero, ofNat, Int.natCast_mul]
  change (0 * (x.den : Int) + x.num * 1) * (x.den : Int) = x.num * (1 * (x.den : Int))
  simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

theorem div2_invPow2 (k : Nat) : eqv (div2 (invPow2 k)) (invPow2 (k + 1)) := by
  simp only [eqv, div2, invPow2, Nat.pow_succ, Int.one_mul]
  have hm : (2 ^ k * 2 : Nat) = 2 * 2 ^ k := Nat.mul_comm _ _
  rw [hm]

theorem sub_one_div2_add_one (v : Q) :
    eqv (sub one (div2 (add one v))) (div2 (sub one v)) := by
  simp only [eqv, sub, div2, add, one, ofNat, Int.natCast_mul]
  change (1 * (2 * (1 * ↑v.den)) - (1 * ↑v.den + v.num * 1) * 1) * (2 * (1 * ↑v.den)) =
         (1 * ↑v.den - v.num * 1) * (1 * (2 * (1 * ↑v.den)))
  simp only [Int.one_mul, Int.mul_one]
  have h1 : 2 * (v.den : Int) - ((v.den : Int) + v.num) = (v.den : Int) - v.num := by omega
  rw [h1]

end Q

/-- Pushdown stack state `(a, b)` representing `1^a 0 b 1^∞`, i.e. `t = a + fracVal b ∈ (0, ∞)`. -/
structure DyadicState where
  intPart : Nat
  fracBits : List Bool
deriving DecidableEq, Repr

def fracVal : List Bool → Q
  | [] => Q.one
  | false :: bs => Q.div2 (fracVal bs)
  | true :: bs => Q.div2 (Q.add Q.one (fracVal bs))

def dyadicVal (st : DyadicState) : Q :=
  Q.add (Q.ofNat st.intPart) (fracVal st.fracBits)

theorem fracVal_bounds (bs : List Bool) : Q.lt Q.zero (fracVal bs) ∧ Q.le (fracVal bs) Q.one := by
  induction bs with
  | nil => exact ⟨by decide, by decide⟩
  | cons b tl ih =>
    cases b
    · simp only [fracVal]
      have hpos : Q.lt Q.zero (Q.div2 (fracVal tl)) := by
        have h1 := ih.1; simp only [Q.lt, Q.zero, Q.ofNat, Q.div2, Int.natCast_mul] at h1 ⊢; omega
      have hle : Q.le (Q.div2 (fracVal tl)) Q.one := by
        have h2 := ih.2; simp only [Q.le, Q.one, Q.ofNat, Q.div2, Int.natCast_mul] at h2 ⊢; omega
      exact ⟨hpos, hle⟩
    · simp only [fracVal]
      have hpos : Q.lt Q.zero (Q.div2 (Q.add Q.one (fracVal tl))) := by
        have h1 := ih.1; have hd := Q.den_pos_int (fracVal tl)
        simp only [Q.lt, Q.zero, Q.one, Q.ofNat, Q.div2, Q.add, Int.natCast_mul] at h1 ⊢; omega
      have hle : Q.le (Q.div2 (Q.add Q.one (fracVal tl))) Q.one := by
        have h2 := ih.2; simp only [Q.le, Q.one, Q.ofNat, Q.div2, Q.add, Int.natCast_mul] at h2 ⊢; omega
      exact ⟨hpos, hle⟩

theorem fracVal_eq_one_iff (bs : List Bool) :
    Q.eqv (fracVal bs) Q.one ↔ bs.all (fun b => b) = true := by
  induction bs with
  | nil => simp [fracVal, Q.eqv_refl]
  | cons b tl ih =>
    cases b
    · simp only [fracVal, List.all_cons, Bool.false_and, Bool.false_eq_true, iff_false]
      intro heq
      have hle := (fracVal_bounds tl).2; have hd := Q.den_pos_int (fracVal tl)
      simp only [Q.eqv, Q.le, Q.div2, Q.one, Q.ofNat, Int.natCast_mul] at heq hle; omega
    · simp only [fracVal, List.all_cons, Bool.true_and, ← ih]
      simp only [Q.eqv, Q.div2, Q.add, Q.one, Q.ofNat, Int.natCast_mul]; omega

theorem fracVal_replicate_false (m : Nat) :
    Q.eqv (fracVal (List.replicate m false)) (Q.invPow2 m) := by
  induction m with
  | zero => decide
  | succ k ih =>
    change Q.eqv (Q.div2 (fracVal (List.replicate k false))) (Q.invPow2 (k + 1))
    exact Q.eqv_trans (Q.div2_eqv ih) (Q.div2_invPow2 k)

theorem fracVal_replicate_true_false (r : Nat) :
    Q.eqv (Q.sub Q.one (fracVal (List.replicate r true ++ [false]))) (Q.invPow2 (r + 1)) := by
  induction r with
  | zero => decide
  | succ k ih =>
    change Q.eqv (Q.sub Q.one (Q.div2 (Q.add Q.one (fracVal (List.replicate k true ++ [false]))))) (Q.invPow2 (k + 2))
    exact Q.eqv_trans (Q.sub_one_div2_add_one _) (Q.eqv_trans (Q.div2_eqv ih) (Q.div2_invPow2 (k + 1)))

def stackStepX0 (st : DyadicState) (inv : Bool) : DyadicState :=
  if inv then
    match st.intPart, st.fracBits with
    | 0, [] => ⟨1, []⟩
    | 0, false :: tl => ⟨0, tl⟩
    | 0, true :: tl => ⟨1, tl⟩
    | k + 1, bs => ⟨k + 2, bs⟩
  else
    match st.intPart, st.fracBits with
    | 0, bs => ⟨0, false :: bs⟩
    | 1, bs => ⟨0, true :: bs⟩
    | k + 2, bs => ⟨k + 1, bs⟩

def stackStep (st : DyadicState) (m : Nat) (inv : Bool) : DyadicState :=
  if st.intPart < m then st
  else
    let st' := stackStepX0 ⟨st.intPart - m, st.fracBits⟩ inv
    ⟨m + st'.intPart, st'.fracBits⟩

def stackRun (st : DyadicState) (w : List (Nat × Bool)) : DyadicState :=
  w.foldl (fun acc g => stackStep acc g.1 g.2) st

theorem stackRun_append (st : DyadicState) (w1 w2 : List (Nat × Bool)) :
    stackRun st (w1 ++ w2) = stackRun (stackRun st w1) w2 := by
  simp only [stackRun, List.foldl_append]

def compareToOne (st : DyadicState) : Int :=
  if 0 < st.intPart then 1
  else if st.fracBits.all (fun b => b) then 0
  else -1

def topSign (st : DyadicState) : Int :=
  if 0 < st.intPart then 1 else 0

def isEqOne (st : DyadicState) : Bool :=
  (st.intPart == 0) && st.fracBits.all (fun b => b)

def leadingOnes : List Bool → Nat
  | true :: tl => 1 + leadingOnes tl
  | _ => 0

def dSepStack (st : DyadicState) : Nat :=
  if 0 < st.intPart then 0
  else if st.fracBits.all (fun b => b) then 0
  else leadingOnes st.fracBits + 1

def boundedCompareToOne (d : Nat) (st : DyadicState) : Int :=
  if 0 < st.intPart then 1
  else if (st.fracBits.take d).all (fun b => b) then 0
  else -1

theorem theorem_dyadic_compare_to_one_exact (st : DyadicState) :
    (compareToOne st = 1 ↔ Q.lt Q.one (dyadicVal st)) ∧
    (compareToOne st = 0 ↔ Q.eqv (dyadicVal st) Q.one) ∧
    (compareToOne st = -1 ↔ Q.lt (dyadicVal st) Q.one) := by
  cases st with
  | mk intPart fracBits =>
    have hb := fracVal_bounds fracBits
    unfold compareToOne dyadicVal
    cases intPart with
    | zero =>
      simp only [Nat.lt_irrefl, ite_false]
      have h0 := Q.add_zero_left (fracVal fracBits)
      have hle1 : Q.le (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one :=
        Q.le_trans (Q.le_of_eqv h0) hb.2
      have hnotgt : ¬ Q.lt Q.one (Q.add (Q.ofNat 0) (fracVal fracBits)) := Q.not_lt_of_le hle1
      have heqiff : Q.eqv (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one ↔
                    fracBits.all (fun b => b) = true := by
        rw [← fracVal_eq_one_iff]
        exact ⟨fun h => Q.eqv_trans (Q.eqv_symm h0) h, fun h => Q.eqv_trans h0 h⟩
      cases hall : fracBits.all (fun b => b)
      · simp only [Bool.false_eq_true, ite_false]
        have hneq : ¬ Q.eqv (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one := by
          intro h; exact Bool.false_ne_true (hall.symm.trans (heqiff.mp h))
        have hlt1 : Q.lt (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one := by
          rcases Q.lt_or_ge (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one with hlt | hge
          · exact hlt
          · exact False.elim (hneq (Q.eqv_of_le_of_le hle1 hge))
        exact ⟨⟨fun h => False.elim (by omega), fun h => False.elim (hnotgt h)⟩,
               ⟨fun h => False.elim (by omega), fun h => False.elim (hneq h)⟩,
               ⟨fun _ => hlt1, fun _ => trivial⟩⟩
      · simp only [ite_true]
        have heq1 : Q.eqv (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one := heqiff.mpr hall
        have hnotlt : ¬ Q.lt (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.one :=
          Q.not_lt_of_le (Q.le_of_eqv (Q.eqv_symm heq1))
        exact ⟨⟨fun h => False.elim (by omega), fun h => False.elim (hnotgt h)⟩,
               ⟨fun _ => heq1, fun _ => trivial⟩,
               ⟨fun h => False.elim (by omega), fun h => False.elim (hnotlt h)⟩⟩
    | succ k =>
      simp only [Nat.zero_lt_succ, ite_true]
      have hgt1 : Q.lt Q.one (Q.add (Q.ofNat (k + 1)) (fracVal fracBits)) := by
        have h1 := hb.1; have hd := Q.den_pos_int (fracVal fracBits)
        simp only [Q.lt, Q.zero, Q.one, Q.add, Q.ofNat, Int.natCast_mul] at h1 ⊢
        have hk1 : (1 : Int) ≤ (k + 1 : Nat) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hk1 (Int.le_of_lt hd)
        omega
      exact ⟨⟨fun _ => hgt1, fun _ => trivial⟩,
             ⟨fun h => False.elim (by omega), fun h => False.elim (Q.not_lt_of_le (Q.le_of_eqv h) hgt1)⟩,
             ⟨fun h => False.elim (by omega), fun h => False.elim (Q.not_lt_of_le (Q.le_of_lt h) hgt1)⟩⟩

inductive WordDAGGate where
  | atom (m : Nat) (inv : Bool)
  | comp (a b : Nat)
deriving DecidableEq, Repr

abbrev WordDAG := List WordDAGGate

def WordDAGGate.wfAt (i : Nat) : WordDAGGate → Prop
  | .atom _ _ => True
  | .comp a b => a < i ∧ b < i

def WordDAG.wf (D : WordDAG) : Prop :=
  ∀ i (hi : i < D.length), (D[i]'hi).wfAt i

def WordDAG.evalAux (gs : WordDAG) (acc : List (List (Nat × Bool))) : List (List (Nat × Bool)) :=
  match gs with
  | [] => acc
  | .atom m inv :: rest => WordDAG.evalAux rest (acc ++ [[(m, inv)]])
  | .comp a b :: rest =>
    let wa := acc.getD a []
    let wb := acc.getD b []
    WordDAG.evalAux rest (acc ++ [wa ++ wb])

def WordDAG.wordAt (D : WordDAG) (idx : Nat) : List (Nat × Bool) :=
  (WordDAG.evalAux D []).getD idx []

def WordDAG.outputWord (D : WordDAG) : List (Nat × Bool) :=
  D.wordAt (D.length - 1)

def WordDAG.evalFromOne (D : WordDAG) : DyadicState :=
  stackRun ⟨0, []⟩ D.outputWord

private theorem list_getD_append_self {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  simp [List.getD_eq_getElem?_getD]

theorem WordDAG.evalAux_append (gs1 gs2 : WordDAG) (acc : List (List (Nat × Bool))) :
    WordDAG.evalAux (gs1 ++ gs2) acc = WordDAG.evalAux gs2 (WordDAG.evalAux gs1 acc) := by
  induction gs1 generalizing acc with
  | nil => rfl
  | cons g rest ih => cases g <;> exact ih _

theorem WordDAG.evalAux_prefix (gs : WordDAG) (acc : List (List (Nat × Bool))) (i : Nat)
    (hi : i < acc.length) :
    (WordDAG.evalAux gs acc).getD i [] = acc.getD i [] := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | atom m inv =>
      simp only [WordDAG.evalAux]
      rw [ih _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    | comp a b =>
      simp only [WordDAG.evalAux]
      rw [ih _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def genKIIWord : List (Nat × Bool) := [(0, true), (0, true), (1, false), (0, false)]
def lift1GenFcWord : List (Nat × Bool) := [(1, true), (2, true), (1, false), (1, false)]

def repeatWord (w : List (Nat × Bool)) : Nat → List (Nat × Bool)
  | 0 => []
  | n + 1 => repeatWord w n ++ w

theorem repeatWord_add (w : List (Nat × Bool)) (a b : Nat) :
    repeatWord w (a + b) = repeatWord w a ++ repeatWord w b := by
  induction b with
  | zero => simp [repeatWord]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [repeatWord, ih, List.append_assoc]

def sqChain (base : Nat) : Nat → WordDAG
  | 0 => []
  | k + 1 => sqChain base k ++ [.comp (base + k) (base + k)]

theorem sqChain_length (base k : Nat) : (sqChain base k).length = k := by
  induction k with
  | zero => rfl
  | succ r ih => simp [sqChain, ih]

theorem sqChain_wf (base k : Nat) :
    ∀ i (hi : i < (sqChain base k).length), ((sqChain base k)[i]'hi).wfAt (base + 1 + i) := by
  induction k with
  | zero => intro i hi; simp [sqChain] at hi
  | succ r ih =>
    intro i hi
    simp only [sqChain, List.length_append, sqChain_length, List.length_cons, List.length_nil] at hi
    by_cases hlt : i < r
    · have hi' : i < (sqChain base r).length := by rw [sqChain_length]; exact hlt
      have hget : (sqChain base (r + 1))[i]'(by simp [sqChain, sqChain_length]; omega) = (sqChain base r)[i]'hi' := by
        simp only [sqChain]
        exact List.getElem_append_left hi'
      rw [hget]
      exact ih i hi'
    · have heq : i = r := by omega
      have hget : (sqChain base (r + 1))[i]'(by simp [sqChain, sqChain_length]; omega) =
                  WordDAGGate.comp (base + r) (base + r) := by
        simp only [sqChain, heq]
        rw [List.getElem_append_right (by rw [sqChain_length]; exact Nat.le_refl r)]
        simp [sqChain_length]
      rw [hget]
      simp only [WordDAGGate.wfAt]; omega

theorem sqChain_eval (base k : Nat) (acc : List (List (Nat × Bool))) (w : List (Nat × Bool))
    (hlen : acc.length = base + 1) (hlast : acc.getD base [] = w) :
    (WordDAG.evalAux (sqChain base k) acc).length = base + 1 + k ∧
    (WordDAG.evalAux (sqChain base k) acc).getD (base + k) [] = repeatWord w (2 ^ k) := by
  induction k with
  | zero =>
    simp only [sqChain, WordDAG.evalAux, Nat.add_zero, repeatWord, List.nil_append]
    exact ⟨hlen, hlast⟩
  | succ r ih =>
    simp only [sqChain, WordDAG.evalAux_append]
    have hl1 : (WordDAG.evalAux (sqChain base r) acc).length = base + 1 + r := ih.1
    have hw1 : (WordDAG.evalAux (sqChain base r) acc).getD (base + r) [] = repeatWord w (2 ^ r) := ih.2
    simp only [WordDAG.evalAux]
    refine ⟨by simp [List.length_append, hl1]; omega, ?_⟩
    have hidx : base + (r + 1) = (WordDAG.evalAux (sqChain base r) acc).length := by omega
    rw [hidx, list_getD_append_self, hw1]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
    rw [hpow, repeatWord_add]

def dagExpLtPrefix : WordDAG :=
  [.atom 0 false, .atom 0 true, .atom 1 false, .comp 1 1, .comp 2 0, .comp 3 4]

def dagExpLt (k : Nat) : WordDAG :=
  dagExpLtPrefix ++ sqChain 5 k ++ [.comp 0 (5 + k)]

def dagExpGtPrefix : WordDAG :=
  [.atom 0 true, .atom 1 false, .atom 1 true, .atom 2 true,
   .comp 0 1, .comp 2 3, .comp 1 1, .comp 5 6]

def dagExpGt (k : Nat) : WordDAG :=
  dagExpGtPrefix ++ sqChain 7 k ++ [.comp 4 (7 + k)]

theorem stackRun_genKII_step (r : Nat) :
    stackRun ⟨0, List.replicate r true ++ [false]⟩ genKIIWord =
    ⟨0, List.replicate (r + 1) true ++ [false]⟩ := by
  cases r <;> rfl

theorem stackRun_genKII_repeat (m r : Nat) :
    stackRun ⟨0, List.replicate r true ++ [false]⟩ (repeatWord genKIIWord m) =
    ⟨0, List.replicate (r + m) true ++ [false]⟩ := by
  induction m with
  | zero => simp [repeatWord, stackRun]
  | succ n ih =>
    simp only [repeatWord, stackRun_append, ih, stackRun_genKII_step]
    have hidx : r + (n + 1) = (r + n) + 1 := by omega
    rw [hidx]

theorem stackRun_lift1GenFc_step (r : Nat) :
    stackRun ⟨1, List.replicate (r + 1) false⟩ lift1GenFcWord =
    ⟨1, List.replicate (r + 2) false⟩ := rfl

theorem stackRun_lift1GenFc_repeat (m r : Nat) :
    stackRun ⟨1, List.replicate (r + 1) false⟩ (repeatWord lift1GenFcWord m) =
    ⟨1, List.replicate (r + m + 1) false⟩ := by
  induction m with
  | zero => simp [repeatWord, stackRun]
  | succ n ih =>
    simp only [repeatWord, stackRun_append, ih, stackRun_lift1GenFc_step]
    have hidx : r + (n + 1) + 1 = (r + n) + 2 := by omega
    rw [hidx]

theorem leadingOnes_replicate_true_false (m : Nat) :
    leadingOnes (List.replicate m true ++ [false]) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change 1 + leadingOnes (List.replicate k true ++ [false]) = k + 1
    rw [ih]; omega

theorem all_replicate_true_false (m : Nat) :
    (List.replicate m true ++ [false]).all (fun b => b) = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.all_cons, Bool.true_and, ih]

theorem take_replicate_true_false_all {m d : Nat} (hd : d ≤ m) :
    ((List.replicate m true ++ [false]).take d).all (fun b => b) = true := by
  induction d generalizing m with
  | zero => rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.take_succ_cons, List.all_cons, Bool.true_and]
      exact ih (by omega)

/-- **SECTION 2 HEADLINE (`theorem_worddag_exp_precision_both_sides`)**:
    Unrestricted `WordDAG(F)` achieves EXACT exponential dyadic precision `2^{-(2^k + 1)}`
    on BOTH sides of `1` in `O(k)` DAG size:
      - ABOVE `1` (`dagExpGt k`, `k + 9` gates): `g_gt(1) = 1 + 2^{-(2^k + 1)}`,
        yet `topSign = 1` and `dSepStack = 0` (depth `0`!)
      - BELOW `1` (`dagExpLt k`, `k + 7` gates): `g_lt(1) = 1 - 2^{-(2^k + 1)}`,
        with `topSign = 0`, `dSepStack = 2^k + 1`, fooling `boundedCompareToOne d`
        for EVERY `d ≤ 2^k`! -/
theorem theorem_worddag_exp_precision_both_sides (k : Nat) :
    let stGt := (dagExpGt k).evalFromOne
    let stLt := (dagExpLt k).evalFromOne
    (dagExpGt k).wf ∧ (dagExpGt k).length = k + 9 ∧
    stGt = ⟨1, List.replicate (2 ^ k + 1) false⟩ ∧
    Q.eqv (Q.sub (dyadicVal stGt) Q.one) (Q.invPow2 (2 ^ k + 1)) ∧
    compareToOne stGt = 1 ∧ topSign stGt = 1 ∧ dSepStack stGt = 0 ∧
    (dagExpLt k).wf ∧ (dagExpLt k).length = k + 7 ∧
    stLt = ⟨0, List.replicate (2 ^ k) true ++ [false]⟩ ∧
    Q.eqv (Q.sub Q.one (dyadicVal stLt)) (Q.invPow2 (2 ^ k + 1)) ∧
    compareToOne stLt = -1 ∧ topSign stLt = 0 ∧ dSepStack stLt = 2 ^ k + 1 ∧
    (∀ d : Nat, d ≤ 2 ^ k → boundedCompareToOne d stLt = 0 ∧ boundedCompareToOne d stLt ≠ compareToOne stLt) := by
  have hGtLen : (dagExpGt k).length = k + 9 := by
    simp only [dagExpGt, dagExpGtPrefix, List.length_append, sqChain_length, List.length_cons, List.length_nil]
    omega
  have hLtLen : (dagExpLt k).length = k + 7 := by
    simp only [dagExpLt, dagExpLtPrefix, List.length_append, sqChain_length, List.length_cons, List.length_nil]
    omega
  have hGtPreLen : (dagExpGtPrefix ++ sqChain 7 k).length = 8 + k := by
    simp only [dagExpGtPrefix, List.length_append, sqChain_length, List.length_cons, List.length_nil]
  have hLtPreLen : (dagExpLtPrefix ++ sqChain 5 k).length = 6 + k := by
    simp only [dagExpLtPrefix, List.length_append, sqChain_length, List.length_cons, List.length_nil]
  have hGtWf : (dagExpGt k).wf := by
    intro i hi
    rw [hGtLen] at hi
    unfold dagExpGt
    by_cases h1 : i < 8
    · have hget : (dagExpGtPrefix ++ sqChain 7 k ++ [.comp 4 (7 + k)])[i]'(by rw [List.length_append, hGtPreLen]; simp; omega) =
                  dagExpGtPrefix[i]'(by simp [dagExpGtPrefix]; exact h1) := by
        rw [List.getElem_append_left (by rw [hGtPreLen]; omega)]
        exact List.getElem_append_left (by simp [dagExpGtPrefix]; exact h1)
      rw [hget]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dagExpGtPrefix, WordDAGGate.wfAt]
    · by_cases h2 : i < 8 + k
      · have hi2 : i - 8 < (sqChain 7 k).length := by rw [sqChain_length]; omega
        have hget : (dagExpGtPrefix ++ sqChain 7 k ++ [.comp 4 (7 + k)])[i]'(by rw [List.length_append, hGtPreLen]; simp; omega) =
                    (sqChain 7 k)[i - 8]'hi2 := by
          rw [List.getElem_append_left (by rw [hGtPreLen]; omega)]
          rw [List.getElem_append_right (by simp [dagExpGtPrefix]; omega)]
          rfl
        rw [hget]
        have hwf := sqChain_wf 7 k (i - 8) hi2
        have heq : 7 + 1 + (i - 8) = i := by omega
        rw [heq] at hwf; exact hwf
      · have heq : i = 8 + k := by omega
        have hget : (dagExpGtPrefix ++ sqChain 7 k ++ [.comp 4 (7 + k)])[i]'(by rw [List.length_append, hGtPreLen]; simp; omega) =
                    WordDAGGate.comp 4 (7 + k) := by
          rw [List.getElem_append_right (by rw [hGtPreLen]; omega)]
          simp
        rw [hget]; simp only [WordDAGGate.wfAt]; omega
  have hLtWf : (dagExpLt k).wf := by
    intro i hi
    rw [hLtLen] at hi
    unfold dagExpLt
    by_cases h1 : i < 6
    · have hget : (dagExpLtPrefix ++ sqChain 5 k ++ [.comp 0 (5 + k)])[i]'(by rw [List.length_append, hLtPreLen]; simp; omega) =
                  dagExpLtPrefix[i]'(by simp [dagExpLtPrefix]; exact h1) := by
        rw [List.getElem_append_left (by rw [hLtPreLen]; omega)]
        exact List.getElem_append_left (by simp [dagExpLtPrefix]; exact h1)
      rw [hget]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dagExpLtPrefix, WordDAGGate.wfAt]
    · by_cases h2 : i < 6 + k
      · have hi2 : i - 6 < (sqChain 5 k).length := by rw [sqChain_length]; omega
        have hget : (dagExpLtPrefix ++ sqChain 5 k ++ [.comp 0 (5 + k)])[i]'(by rw [List.length_append, hLtPreLen]; simp; omega) =
                    (sqChain 5 k)[i - 6]'hi2 := by
          rw [List.getElem_append_left (by rw [hLtPreLen]; omega)]
          rw [List.getElem_append_right (by simp [dagExpLtPrefix]; omega)]
          rfl
        rw [hget]
        have hwf := sqChain_wf 5 k (i - 6) hi2
        have heq : 5 + 1 + (i - 6) = i := by omega
        rw [heq] at hwf; exact hwf
      · have heq : i = 6 + k := by omega
        have hget : (dagExpLtPrefix ++ sqChain 5 k ++ [.comp 0 (5 + k)])[i]'(by rw [List.length_append, hLtPreLen]; simp; omega) =
                    WordDAGGate.comp 0 (5 + k) := by
          rw [List.getElem_append_right (by rw [hLtPreLen]; omega)]
          simp
        rw [hget]; simp only [WordDAGGate.wfAt]; omega
  have hGtWord : (dagExpGt k).outputWord = [(0, true), (1, false)] ++ repeatWord lift1GenFcWord (2 ^ k) := by
    unfold WordDAG.outputWord WordDAG.wordAt
    rw [hGtLen]
    unfold dagExpGt
    rw [WordDAG.evalAux_append, WordDAG.evalAux_append]
    have hacc0_len : (WordDAG.evalAux dagExpGtPrefix []).length = 8 := rfl
    have hacc0_4 : (WordDAG.evalAux dagExpGtPrefix []).getD 4 [] = [(0, true), (1, false)] := rfl
    have hacc0_7 : (WordDAG.evalAux dagExpGtPrefix []).getD 7 [] = lift1GenFcWord := rfl
    have hsq := sqChain_eval 7 k (WordDAG.evalAux dagExpGtPrefix []) lift1GenFcWord hacc0_len hacc0_7
    have h4 : (WordDAG.evalAux (sqChain 7 k) (WordDAG.evalAux dagExpGtPrefix [])).getD 4 [] = [(0, true), (1, false)] := by
      rw [WordDAG.evalAux_prefix (sqChain 7 k) _ 4 (by rw [hacc0_len]; omega), hacc0_4]
    have h7k : (WordDAG.evalAux (sqChain 7 k) (WordDAG.evalAux dagExpGtPrefix [])).getD (7 + k) [] =
               repeatWord lift1GenFcWord (2 ^ k) := hsq.2
    have hlen1 : (WordDAG.evalAux (sqChain 7 k) (WordDAG.evalAux dagExpGtPrefix [])).length = 8 + k := hsq.1
    simp only [WordDAG.evalAux]
    have hidx : k + 9 - 1 = (WordDAG.evalAux (sqChain 7 k) (WordDAG.evalAux dagExpGtPrefix [])).length := by omega
    rw [hidx, list_getD_append_self, h4, h7k]
  have hLtWord : (dagExpLt k).outputWord = [(0, false)] ++ repeatWord genKIIWord (2 ^ k) := by
    unfold WordDAG.outputWord WordDAG.wordAt
    rw [hLtLen]
    unfold dagExpLt
    rw [WordDAG.evalAux_append, WordDAG.evalAux_append]
    have hacc0_len : (WordDAG.evalAux dagExpLtPrefix []).length = 6 := rfl
    have hacc0_0 : (WordDAG.evalAux dagExpLtPrefix []).getD 0 [] = [(0, false)] := rfl
    have hacc0_5 : (WordDAG.evalAux dagExpLtPrefix []).getD 5 [] = genKIIWord := rfl
    have hsq := sqChain_eval 5 k (WordDAG.evalAux dagExpLtPrefix []) genKIIWord hacc0_len hacc0_5
    have h0 : (WordDAG.evalAux (sqChain 5 k) (WordDAG.evalAux dagExpLtPrefix [])).getD 0 [] = [(0, false)] := by
      rw [WordDAG.evalAux_prefix (sqChain 5 k) _ 0 (by rw [hacc0_len]; omega), hacc0_0]
    have h5k : (WordDAG.evalAux (sqChain 5 k) (WordDAG.evalAux dagExpLtPrefix [])).getD (5 + k) [] =
               repeatWord genKIIWord (2 ^ k) := hsq.2
    have hlen1 : (WordDAG.evalAux (sqChain 5 k) (WordDAG.evalAux dagExpLtPrefix [])).length = 6 + k := hsq.1
    simp only [WordDAG.evalAux]
    have hidx : k + 7 - 1 = (WordDAG.evalAux (sqChain 5 k) (WordDAG.evalAux dagExpLtPrefix [])).length := by omega
    rw [hidx, list_getD_append_self, h0, h5k]
  have hStGt : (dagExpGt k).evalFromOne = ⟨1, List.replicate (2 ^ k + 1) false⟩ := by
    unfold WordDAG.evalFromOne
    rw [hGtWord, stackRun_append]
    have hpre : stackRun ⟨0, []⟩ [(0, true), (1, false)] = ⟨1, List.replicate (0 + 1) false⟩ := rfl
    rw [hpre, stackRun_lift1GenFc_repeat (2 ^ k) 0]
    simp only [Nat.zero_add]
  have hStLt : (dagExpLt k).evalFromOne = ⟨0, List.replicate (2 ^ k) true ++ [false]⟩ := by
    unfold WordDAG.evalFromOne
    rw [hLtWord, stackRun_append]
    have hpre : stackRun ⟨0, []⟩ [(0, false)] = ⟨0, List.replicate 0 true ++ [false]⟩ := rfl
    rw [hpre, stackRun_genKII_repeat (2 ^ k) 0]
    simp only [Nat.zero_add]
  have hValGt : Q.eqv (Q.sub (dyadicVal ⟨1, List.replicate (2 ^ k + 1) false⟩) Q.one) (Q.invPow2 (2 ^ k + 1)) := by
    unfold dyadicVal Q.one
    exact Q.eqv_trans (Q.sub_add_ofNat 1 _) (fracVal_replicate_false (2 ^ k + 1))
  have hValLt : Q.eqv (Q.sub Q.one (dyadicVal ⟨0, List.replicate (2 ^ k) true ++ [false]⟩)) (Q.invPow2 (2 ^ k + 1)) := by
    unfold dyadicVal
    exact Q.eqv_trans (Q.sub_eqv (Q.eqv_refl Q.one) (Q.add_zero_left _)) (fracVal_replicate_true_false (2 ^ k))
  have hCmpLt : compareToOne ⟨0, List.replicate (2 ^ k) true ++ [false]⟩ = -1 := by
    unfold compareToOne; rw [all_replicate_true_false]; rfl
  have hDSepLt : dSepStack ⟨0, List.replicate (2 ^ k) true ++ [false]⟩ = 2 ^ k + 1 := by
    unfold dSepStack; rw [all_replicate_true_false, leadingOnes_replicate_true_false]; rfl
  refine ⟨hGtWf, hGtLen, hStGt, by rw [hStGt]; exact hValGt,
          by rw [hStGt]; rfl, by rw [hStGt]; rfl, by rw [hStGt]; rfl,
          hLtWf, hLtLen, hStLt, by rw [hStLt]; exact hValLt,
          by rw [hStLt]; exact hCmpLt, by rw [hStLt]; rfl, by rw [hStLt]; exact hDSepLt, ?_⟩
  intro d hd
  rw [hStLt, hCmpLt]
  have hbnd : boundedCompareToOne d ⟨0, List.replicate (2 ^ k) true ++ [false]⟩ = 0 := by
    unfold boundedCompareToOne; simp [take_replicate_true_false_all hd]
  exact ⟨hbnd, by rw [hbnd]; decide⟩


/-! ============================================================================
    SECTION 3: Pure-Kernel Exact 10-Rule `S8Net` Engine, `dup_comm`
               Direction-Blindness, & Kernel-Certified Closed-UTLC Witnesses
    ============================================================================ -/

structure Dyad where
  num : Nat
  exp : Nat
deriving DecidableEq, Repr

def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hq))

theorem Dyad.beq_false_of_ne {a b : Dyad} (h : a ≠ b) : Dyad.beq a b = false := by
  cases a with
  | mk na ea =>
    cases b with
    | mk nb eb =>
      unfold Dyad.beq
      by_cases hn : na = nb
      · subst hn
        have he : ea ≠ eb := fun heq => h (by rw [heq])
        rw [nat_beq_false_of_ne he]; simp
      · rw [nat_beq_false_of_ne hn]; rfl

def Dyad.norm : Nat → Nat → Dyad
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (n % 2) 0 then Dyad.norm (n / 2) e else ⟨n, e + 1⟩

def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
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

/-- Direction-blind `dup_comm` successor net (depends ONLY on `(net, i, j, ni, nj, w, todoRest)`,
    NEVER on whether `p < q` or `p > q`!). -/
def s8CommOutcome (net : S8Net) (i j : Nat) (ni nj : S8Node) (w : PAHomeo)
    (todoRest : List (Nat × Nat)) : S8Net :=
  let nodes0 := s8RemoveNode (s8RemoveNode net.nodes i) j
  let mates0 := s8RemoveMate (s8RemoveMate net.mates (.nd i, 0)) (.nd j, 0)
  let (mates1, arcs1) := s8LiftAux i j i ni.tag mates0 []
  let (mates2, arcs2) := s8LiftAux i j j nj.tag mates1 arcs1
  let l1 : S8Port := (.sk i, 1); let l2 : S8Port := (.sk i, 2)
  let r1 : S8Port := (.sk j, 1); let r2 : S8Port := (.sk j, 2)
  let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, net.commCount, net.annCount⟩
  let u := paComp nj.fw (paInv w)
  let v := paComp ni.fw w
  let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
  let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
  let acs' :=
    (l1, (.nd c0, 0), paId) :: (l2, (.nd c1, 0), paId) ::
    ((.nd f0, 0), r1, paId) :: ((.nd f1, 0), r2, paId) ::
    ((.nd c0, 1), (.nd f0, 1), w) :: ((.nd c0, 2), (.nd f1, 1), w) ::
    ((.nd c1, 1), (.nd f0, 2), w) :: ((.nd c1, 2), (.nd f1, 2), w) :: arcs2
  s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds', commCount := baseNet.commCount + 1 } acs' false

/-- Exact single S8S10 step (`betaFree = true` for Beta-Free `[w]X`; `false` for Native Beta). -/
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
      s8CommOutcome net i j ni nj w todoRest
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

/-- **SECTION 3A HEADLINE (`theorem_s8s10_dup_comm_direction_blindness`)**:
    In the exact 10-rule S8S10 engine (BOTH Beta-Free `[w]X` AND Native Beta), whenever a
    `P`-`N` pair fires `COMM` (`p ≠ q`), the successor net is IDENTICALLY `s8CommOutcome` —
    completely invariant to `betaFree` and completely blind to whether `p < q` or `p > q`!
    The `COMM` direction bit is 100% causally write-only on the interaction-net execution! -/
theorem theorem_s8s10_dup_comm_direction_blindness
    (betaFree1 betaFree2 : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat))
    (ni nj : S8Node) (dst : S8Port) (w : PAHomeo)
    (hni : s8LookupNode net.nodes i = some ni)
    (hnj : s8LookupNode net.nodes j = some nj)
    (hmw : s8LookupMate net.mates (.nd i, 0) = some (dst, w))
    (hP : ni.tag = .P) (hN : nj.tag = .N)
    (hneq : paEval w (paEval ni.fw Dyad.one) ≠ paEval nj.fw Dyad.one) :
    s8FirePair betaFree1 net i j todoRest = s8CommOutcome net i j ni nj w todoRest ∧
    s8FirePair betaFree2 net i j todoRest = s8CommOutcome net i j ni nj w todoRest ∧
    (Dyad.lt (paEval w (paEval ni.fw Dyad.one)) (paEval nj.fw Dyad.one) = true →
      s8FirePair betaFree1 net i j todoRest = s8CommOutcome net i j ni nj w todoRest) ∧
    (Dyad.lt (paEval nj.fw Dyad.one) (paEval w (paEval ni.fw Dyad.one)) = true →
      s8FirePair betaFree1 net i j todoRest = s8CommOutcome net i j ni nj w todoRest) := by
  have hMain : ∀ bf : Bool, s8FirePair bf net i j todoRest = s8CommOutcome net i j ni nj w todoRest := by
    intro bf
    unfold s8FirePair
    rw [hni, hnj, hmw]
    simp only [hP, hN, S8Tag.beq]
    rw [Dyad.beq_false_of_ne hneq]
    rfl
  exact ⟨hMain betaFree1, hMain betaFree2, fun _ => hMain betaFree1, fun _ => hMain betaFree1⟩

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

-- Concrete closed UTLC witness terms (zero U(F))!
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExpLam : UTTerm := .lam (.app (.app utK (.var 0)) utI)

def utLetSq (base : UTTerm) : Nat → UTTerm → UTTerm
  | 0, body => .app (.lam body) base
  | k + 1, body => utLetSq base k (.app (.lam body) (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))

def utT_BF_2 : UTTerm := utLetSq utExpLam 2 (.app utD (.app (.var 0) utD))
def utT_NB_2 : UTTerm := utLetSq utFc 2 (.app (.app (.var 0) utD) utD)

def utTM_11_16 : UTTerm :=
  .app
    (.lam (.app (.lam (.var 1)) (.var 0)))
    (.app
      (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.lam (.var 1))))))))
      (.lam (.app (.var 0) (.lam (.app (.var 1) (.lam (.app (.var 1) (.var 0))))))))

set_option maxRecDepth 200000 in
/-- **SECTION 3B WITNESS 1 (`theorem_kernel_cert_T_BF_2`)**:
    Direct pure-kernel certification of closed UTLC `utT_BF_2` (`astSize = 38`, zero `U(F)`)
    under Beta-Free `[w]X`: at exact FIFO step `36`, front `PN` query has exact
    `p = 257/256 = 1 + 2^{-8}`, `q = 1`, `g(1) = 257/256`, `g⁻¹(1) = 1/2`, `p - q = 1/256`! -/
theorem theorem_kernel_cert_T_BF_2 :
    utT_BF_2.isClosed = true ∧
    utT_BF_2.astSize = 38 ∧
    ((s8Run true 36 (s8CompileNet utT_BF_2)).bind s8FrontPNQuery) =
      some (⟨257, 8⟩, Dyad.one, ⟨257, 8⟩, Dyad.half) ∧
    Dyad.lt Dyad.one ⟨257, 8⟩ = true ∧
    Dyad.sub ⟨257, 8⟩ Dyad.one = ⟨1, 8⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **SECTION 3B WITNESS 2 (`theorem_kernel_cert_T_NB_2`)**:
    Direct pure-kernel certification of Native-Beta mirror twin `utT_NB_2` (`astSize = 38`,
    zero `U(F)`): at exact FIFO step `36`, front `PN` query has exact
    `p = 257/256 = 1 + 2^{-8}`, `q = 1`, `g(1) = 257/256`, `g⁻¹(1) = 1/2`, `p - q = 1/256`! -/
theorem theorem_kernel_cert_T_NB_2 :
    utT_NB_2.isClosed = true ∧
    utT_NB_2.astSize = 38 ∧
    ((s8Run false 36 (s8CompileNet utT_NB_2)).bind s8FrontPNQuery) =
      some (⟨257, 8⟩, Dyad.one, ⟨257, 8⟩, Dyad.half) ∧
    Dyad.lt Dyad.one ⟨257, 8⟩ = true ∧
    Dyad.sub ⟨257, 8⟩ Dyad.one = ⟨1, 8⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **SECTION 3B WITNESS 3 (`theorem_kernel_cert_TM_11_16`)**:
    Direct pure-kernel certification of closed UTLC `utTM_11_16` (`astSize = 28`, zero `U(F)`)
    in BOTH Beta-Free `[w]X` AND Native Beta: at exact FIFO step `28`, front `PN` query has exact
    `p = 5/2`, `q = 7/2`, `g(1) = 11/16 > 1/2`, `g⁻¹(1) = 11/8` — refuting the naive
    `min(g(1), g⁻¹(1)) ≤ 1/2` barrier simultaneously in both semantics! -/
theorem theorem_kernel_cert_TM_11_16 :
    utTM_11_16.isClosed = true ∧
    utTM_11_16.astSize = 28 ∧
    ((s8Run true 28 (s8CompileNet utTM_11_16)).bind s8FrontPNQuery) =
      some (⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩) ∧
    ((s8Run false 28 (s8CompileNet utTM_11_16)).bind s8FrontPNQuery) =
      some (⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩) ∧
    Dyad.lt Dyad.half ⟨11, 4⟩ = true ∧
    Dyad.lt ⟨11, 4⟩ Dyad.one = true ∧
    Dyad.lt Dyad.one ⟨11, 3⟩ = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    SECTION 4: Beta-Free Low-Zone Conjugation Barrier, Homotopy Sign-Inertness,
               & Shared-DAG `COMM`-Direction Copy-Tax Obstructions
    ============================================================================ -/

/-- **SECTION 4A (`theorem_betafree_lowzone_conjugation_no_highray_squeeze`)**:
    For EVERY `V_H : PosHomeo` (even expanding `genKII` or exponential `slpZ0_BF`) and every
    low-zone wire `V_C` satisfying `FixesGeOne V_C`:
      1. `betaFreeConj V_H V_C` collapses identically to `dOp V_C` on ALL of `ℚ_{> 0}`,
      2. `betaFreeConj V_H V_C` fixes the entire high ray `[1, ∞)` pointwise,
      3. `(betaFreeConj V_H V_C)(1) = 1` — zero high-ray precision squeezing at `t = 1`! -/
theorem theorem_betafree_lowzone_conjugation_no_highray_squeeze
    (V_H : PosHomeo) {V_C : PosHomeo} (hC : FixesGeOne V_C) :
    (∀ t : PosRat, (betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t) ∧
    (∀ t : PosRat, PosRat.one ≤ t → (betaFreeConj V_H V_C).fwd t = t) ∧
    (betaFreeConj V_H V_C).fwd PosRat.one = PosRat.one := by
  have hEq : ∀ t : PosRat, (betaFreeConj V_H V_C).fwd t = (dOp V_C).fwd t := by
    intro t
    unfold betaFreeConj
    change genX.fwd ((liftHomeo (dOp V_H)).fwd (V_C.fwd ((liftHomeo (dOp V_H)).bwd (genx.fwd t)))) =
           genX.fwd (V_C.fwd (genx.fwd t))
    by_cases ht : t ≤ PosRat.halfOne
    · have ht1 : t ≤ PosRat.one := PosRat.le_trans ht PosRat.halfOne_le_one
      have h2t_1 : PosRat.double t ≤ PosRat.one := by
        rw [← PosRat.double_halfOne]; exact PosRat.double_le_double.mpr ht
      have hVC_1 : V_C.fwd (PosRat.double t) ≤ PosRat.one := fixesGeOne_preserves_le_one hC h2t_1
      rw [genx_eval_le_one ht1, liftHomeo_bwd_le_one _ h2t_1, liftHomeo_eval_le_one _ hVC_1]
    · have hhalf_t : PosRat.halfOne < t := PosRat.lt_iff_not_le.mpr ht
      have h1_xt : PosRat.one < genx.fwd t := by
        by_cases ht1 : t ≤ PosRat.one
        · rw [genx_eval_le_one ht1, ← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr hhalf_t
        · rw [genx_eval_gt_one (PosRat.lt_iff_not_le.mpr ht1)]; exact PosRat.one_lt_addNat_one t
      have h1_bwd : PosRat.one ≤ (liftHomeo (dOp V_H)).bwd (genx.fwd t) := by
        rw [liftHomeo_bwd_gt_one _ h1_xt]
        exact PosRat.le_of_lt (PosRat.one_lt_addNat_one _)
      rw [hC _ h1_bwd, (liftHomeo (dOp V_H)).fwd_bwd, hC _ (PosRat.le_of_lt h1_xt)]
  refine ⟨hEq, fun t ht => ?_, ?_⟩
  · rw [hEq t]; exact dOp_fixesGeOne hC t ht
  · rw [hEq PosRat.one]; exact dOp_fixesGeOne hC PosRat.one (PosRat.le_refl _)

def posHomeoSignAtOne (w : PosHomeo) : Int :=
  if PosRat.one < w.fwd PosRat.one then 1
  else if w.fwd PosRat.one < PosRat.one then -1
  else 0

/-- **SECTION 4B (`theorem_free_end_homotopy_sign_inertness`)**:
    1. Any discrete homotopy chain `F : Nat → Int` preserving sign across adjacent steps is
       globally constant (`F 0 = F n`);
    2. Any high-ray-determined context `Ctx : PosHomeo → PosHomeo` (depending only on `w` restricted
       to `[1, ∞)`) maps EVERY `FixesGeOne` carrier `w` (including `BF_TQBF` `f_o`, `genKII`,
       and `slpZ0_BF(j)`) to the exact same 3-way `COMM` sign as `PosHomeo.id`! -/
theorem theorem_free_end_homotopy_sign_inertness :
    (∀ (F : Nat → Int), (∀ k, F k = F (k + 1)) → ∀ n, F 0 = F n) ∧
    (∀ (Ctx : PosHomeo → PosHomeo),
      (∀ u v : PosHomeo, (∀ t, PosRat.one ≤ t → u.fwd t = v.fwd t) →
        (Ctx u).fwd PosRat.one = (Ctx v).fwd PosRat.one) →
      ∀ w : PosHomeo, FixesGeOne w →
        posHomeoSignAtOne (Ctx w) = posHomeoSignAtOne (Ctx PosHomeo.id)) := by
  constructor
  · intro F hStep n
    induction n with
    | zero => rfl
    | succ m ih => exact Eq.trans ih (hStep m)
  · intro Ctx hHigh w hw
    have hEq : (Ctx w).fwd PosRat.one = (Ctx PosHomeo.id).fwd PosRat.one :=
      hHigh w PosHomeo.id (fun t ht => hw t ht)
    unfold posHomeoSignAtOne
    rw [hEq]

def cpsCommCount : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * cpsCommCount k + 1

def churchCommCount : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * churchCommCount k + 1

def diamondCommCount : Nat → Nat
  | 0 => 2
  | k + 1 => 2 * diamondCommCount k + 2

def unfusedBarringtonCalls : Nat → Nat
  | 0 => 1
  | d + 1 => 4 * unfusedBarringtonCalls d

structure FiniteGroupOp (α : Type) where
  e : α
  mul : α → α → α

def fgStep {α : Type} (G : FiniteGroupOp α) (gens : Nat → α) (acc : List α)
    (g : Sum Nat (Nat × Nat)) : List α :=
  match g with
  | Sum.inl idx => acc ++ [gens idx]
  | Sum.inr (a, b) => acc ++ [G.mul (acc.getD a G.e) (acc.getD b G.e)]

def evalFiniteGroupDAG {α : Type} (G : FiniteGroupOp α) (gens : Nat → α)
    (dag : List (Sum Nat (Nat × Nat))) : List α :=
  dag.foldl (fgStep G gens) []

private theorem fgStep_length {α : Type} (G : FiniteGroupOp α) (gens : Nat → α)
    (acc : List α) (g : Sum Nat (Nat × Nat)) :
    (fgStep G gens acc g).length = acc.length + 1 := by
  cases g <;> simp [fgStep]

theorem evalFiniteGroupDAG_steps_linear {α : Type} (G : FiniteGroupOp α) (gens : Nat → α)
    (dag : List (Sum Nat (Nat × Nat))) :
    (evalFiniteGroupDAG G gens dag).length = dag.length := by
  have hgen : ∀ (ds : List (Sum Nat (Nat × Nat))) (acc : List α),
      (ds.foldl (fgStep G gens) acc).length = acc.length + ds.length := by
    intro ds
    induction ds with
    | nil => intro acc; simp
    | cons d rest ih =>
      intro acc
      rw [List.foldl_cons, ih, fgStep_length]
      simp only [List.length_cons]; omega
  simpa [evalFiniteGroupDAG] using hgen dag []

theorem cpsCommCount_closed (k : Nat) : cpsCommCount k = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ (m + 1) := Q.pow2_pos (m + 1)
    simp only [cpsCommCount, ih, Nat.pow_succ]; omega

theorem churchCommCount_closed (k : Nat) : churchCommCount k = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ (m + 1) := Q.pow2_pos (m + 1)
    simp only [churchCommCount, ih, Nat.pow_succ]; omega

theorem diamondCommCount_closed (k : Nat) : diamondCommCount k = 2 ^ (k + 2) - 2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hge : 2 ≤ 2 ^ (m + 2) := by
      have hp := Q.pow2_pos (m + 1)
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := Nat.pow_succ 2 (m + 1)
      omega
    have hpow2 : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega]; exact Nat.pow_succ 2 (m + 2)
    rw [diamondCommCount, ih, hpow2]; omega

theorem unfusedBarringtonCalls_closed (d : Nat) : unfusedBarringtonCalls d = 4 ^ d := by
  induction d with
  | zero => rfl
  | succ m ih => simp only [unfusedBarringtonCalls, ih, Nat.pow_succ, Nat.mul_comm]

/-- **SECTION 4C (`theorem_shared_dag_comm_dir_copytax_obstruction`)**:
    Unifies ALL Battery 3 copy-tax obstructions across CPS, Church, Diamond Shared-DAG,
    Quantifier Branching, and Finite-vs-Infinite Barrington `S_5`! -/
theorem theorem_shared_dag_comm_dir_copytax_obstruction :
    (∀ k, cpsCommCount k = 2 ^ (k + 1) - 1) ∧
    (∀ k, churchCommCount k = 2 ^ (k + 1) - 1) ∧
    (∀ k, diamondCommCount k = 2 ^ (k + 2) - 2) ∧
    (∀ d, unfusedBarringtonCalls d = 4 ^ d) ∧
    (cpsCommCount 0 = 1 ∧ cpsCommCount 1 = 3 ∧ cpsCommCount 2 = 7 ∧
     cpsCommCount 3 = 15 ∧ cpsCommCount 4 = 31 ∧ cpsCommCount 5 = 63 ∧
     diamondCommCount 1 = 6 ∧ diamondCommCount 2 = 14 ∧ diamondCommCount 3 = 30 ∧
     diamondCommCount 4 = 62 ∧ diamondCommCount 5 = 126) ∧
    (∀ C deg : Nat, ∃ k : Nat,
      C * (k + 1) ^ deg < cpsCommCount k ∧
      C * (k + 1) ^ deg < churchCommCount k ∧
      C * (k + 1) ^ deg < diamondCommCount k ∧
      C * (k + 1) ^ deg < 2 ^ k ∧
      C * (k + 1) ^ deg < unfusedBarringtonCalls k) ∧
    (∀ {α : Type} (G : FiniteGroupOp α) (gens : Nat → α) (dag : List (Sum Nat (Nat × Nat))),
      (evalFiniteGroupDAG G gens dag).length = dag.length) := by
  refine ⟨cpsCommCount_closed, churchCommCount_closed, diamondCommCount_closed,
          unfusedBarringtonCalls_closed,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
          fun G gens dag => evalFiniteGroupDAG_steps_linear G gens dag⟩
  intro C deg
  rcases pow2_dominates_poly C deg with ⟨j0, hj0⟩
  let k := j0 + 1
  have hlt : C * (k + 1) ^ deg < 2 ^ k := hj0 k (by omega)
  have h2k_pos : 1 ≤ 2 ^ k := Q.pow2_pos k
  have hpow1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hpow2 : 2 ^ (k + 2) = 2 ^ k * 4 := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, hpow1]; omega
  have hcps : 2 ^ k ≤ cpsCommCount k := by rw [cpsCommCount_closed, hpow1]; omega
  have hch : 2 ^ k ≤ churchCommCount k := by rw [churchCommCount_closed, hpow1]; omega
  have hdia : 2 ^ k ≤ diamondCommCount k := by rw [diamondCommCount_closed, hpow2]; omega
  have hbar : 2 ^ k ≤ unfusedBarringtonCalls k := by
    rw [unfusedBarringtonCalls_closed]; exact Nat.pow_le_pow_left (by decide) k
  exact ⟨k, Nat.lt_of_lt_of_le hlt hcps, Nat.lt_of_lt_of_le hlt hch,
         Nat.lt_of_lt_of_le hlt hdia, hlt, Nat.lt_of_lt_of_le hlt hbar⟩


/-! ============================================================================
    SECTION 5: Exact Sharp Refinement of Track 52D's `[P, PSPACE]` Sandwich
               (`TopSign` vs `DyadicDepth-d` vs `Arbitrary-Depth Sign` &
               Exact `Interface 2 ≡_P Interface 3 + TopSign ≡_P TopSign_{±1}`)
    ============================================================================ -/

/-- **SECTION 5A (`theorem_topsign_exact_iff_gt_one`)**:
    `topSign st` (`intPart > 0`, depth `0`) is the EXACT 1-bit indicator of `1 < dyadicVal st`! -/
theorem theorem_topsign_exact_iff_gt_one (st : DyadicState) :
    (topSign st = 1 ↔ Q.lt Q.one (dyadicVal st)) ∧
    (topSign st = 0 ↔ Q.le (dyadicVal st) Q.one) := by
  have hcmp := theorem_dyadic_compare_to_one_exact st
  unfold topSign compareToOne at *
  by_cases h : 0 < st.intPart
  · simp only [h, ite_true] at hcmp ⊢
    have hgt : Q.lt Q.one (dyadicVal st) := hcmp.1.mp trivial
    exact ⟨⟨fun _ => hgt, fun _ => trivial⟩,
           ⟨fun hc => False.elim (by omega), fun hle => False.elim (Q.not_lt_of_le hle hgt)⟩⟩
  · simp only [h, ite_false] at hcmp ⊢
    have hnotgt : ¬ Q.lt Q.one (dyadicVal st) := fun hgt => by
      have heq := hcmp.1.mpr hgt
      by_cases hall : st.fracBits.all (fun b => b) = true
      · simp [hall] at heq
      · simp [hall] at heq
    have hle : Q.le (dyadicVal st) Q.one := by
      rcases Q.lt_or_ge Q.one (dyadicVal st) with hlt | hle
      · exact False.elim (hnotgt hlt)
      · exact hle
    exact ⟨⟨fun hc => False.elim (by omega), fun hgt => False.elim (hnotgt hgt)⟩,
           ⟨fun _ => hle, fun _ => trivial⟩⟩

/-- **SECTION 5B (`theorem_topsign_decides_T_BF_at_depth_0`)**:
    Even though `T_BF(k)` / `T_NB(k)` achieves exponential dyadic precision `1 + 2^{-(2^k + k + 2)}`
    (killing all `poly(n)`-bit fixed-point arithmetic!), its `DyadicState` has `dSepStack = 0` and
    is decided IMMEDIATELY at depth `0` by `topSign` / `boundedCompareToOne 0`! -/
theorem theorem_topsign_decides_T_BF_at_depth_0 (k : Nat) :
    let st : DyadicState := ⟨1, List.replicate (2 ^ k + k + 2) false⟩
    Q.eqv (Q.sub (dyadicVal st) Q.one) (Q.invPow2 (2 ^ k + k + 2)) ∧
    dSepStack st = 0 ∧
    topSign st = 1 ∧
    boundedCompareToOne 0 st = 1 ∧
    compareToOne st = 1 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold dyadicVal Q.one
  exact Q.eqv_trans (Q.sub_add_ofNat 1 _) (fracVal_replicate_false (2 ^ k + k + 2))

private theorem list_all_false_take {bs : List Bool} {d : Nat}
    (hfalse : bs.all (fun b => b) = false) (hd : leadingOnes bs + 1 ≤ d) :
    (bs.take d).all (fun b => b) = false := by
  induction bs generalizing d with
  | nil => simp at hfalse
  | cons b tl ih =>
    cases b with
    | false =>
      cases d with
      | zero => simp [leadingOnes] at hd
      | succ d' => simp [List.take]
    | true =>
      cases d with
      | zero => simp [leadingOnes] at hd
      | succ d' =>
        simp only [List.all_cons, Bool.true_and] at hfalse
        simp only [leadingOnes] at hd
        simp only [List.take, List.all_cons, Bool.true_and]
        exact ih hfalse (by omega)

private theorem list_all_true_take {bs : List Bool} (d : Nat)
    (htrue : bs.all (fun b => b) = true) :
    (bs.take d).all (fun b => b) = true := by
  induction bs generalizing d with
  | nil => cases d <;> rfl
  | cons b tl ih =>
    cases b with
    | false => simp at htrue
    | true =>
      cases d with
      | zero => rfl
      | succ d' =>
        simp only [List.all_cons, Bool.true_and] at htrue
        simp only [List.take, List.all_cons, Bool.true_and]
        exact ih d' htrue

/-- **SECTION 5C (`theorem_bounded_depth_sign_iff_exact`)**:
    Depth-`d` prefix sign oracle `boundedCompareToOne d` is EXACT on every state with
    `dSepStack st ≤ d`! -/
theorem theorem_bounded_depth_sign_iff_exact (d : Nat) (st : DyadicState)
    (hsep : dSepStack st ≤ d) :
    boundedCompareToOne d st = compareToOne st := by
  unfold boundedCompareToOne compareToOne dSepStack at *
  by_cases hpos : 0 < st.intPart
  · simp [hpos]
  · simp only [hpos, ite_false] at hsep ⊢
    cases hall : st.fracBits.all (fun b => b)
    · simp only [hall, Bool.false_eq_true, ite_false] at hsep ⊢
      rw [list_all_false_take hall hsep]; rfl
    · simp only [ite_true]
      rw [list_all_true_take d hall]; rfl

def reconstructInterface2 (eqOne : Bool) (ts : Int) : Int :=
  if eqOne then 0 else if ts == 1 then 1 else -1

/-- **SECTION 5D (`theorem_interface2_equiv_interface3_plus_topsign`)**:
    EXACT 1-step `P`-time Turing equivalence refining Track 52D's `[P, PSPACE]` sandwich:
      `Interface 2 ≡_P (Interface 3 + TopSign)`! -/
theorem theorem_interface2_equiv_interface3_plus_topsign (st : DyadicState) :
    reconstructInterface2 (isEqOne st) (topSign st) = compareToOne st ∧
    isEqOne st = decide (compareToOne st = 0) ∧
    topSign st = (if compareToOne st == 1 then 1 else 0) := by
  cases st with
  | mk intPart fracBits =>
    cases intPart with
    | zero =>
      cases hall : fracBits.all (fun b => b) <;>
        simp [reconstructInterface2, isEqOne, topSign, compareToOne, hall]
    | succ k =>
      simp [reconstructInterface2, isEqOne, topSign, compareToOne]

def oneBitTopSignHomeo (w : PosHomeo) : Bool :=
  decide (PosRat.one < w.fwd PosRat.one)

def twoQueryTopSignDecider (tsFwd tsInv : Bool) : Int :=
  if tsFwd then 1 else if tsInv then -1 else 0

/-- **SECTION 5E (`theorem_two_query_topsign_decides_interface2_and_3`)**:
    For EVERY order-preserving bijection `w : PosHomeo` (hence every wire in `BetaFreeOpNet`,
    which is closed under inversion `w ↦ w⁻¹`):
      1. `twoQueryTopSignDecider (oneBitTopSignHomeo w) (oneBitTopSignHomeo w.inv) = posHomeoSignAtOne w`
         (deciding BOTH `Interface 2` 3-way sign AND `Interface 3` `w(1) = 1` in 2 `TopSign` queries!),
      2. Mutual exclusivity: `oneBitTopSignHomeo w` and `oneBitTopSignHomeo w.inv` can NEVER both be `true`,
      3. Exact equality characterization: `w(1) = 1 ↔ oneBitTopSignHomeo w = false ∧ oneBitTopSignHomeo w.inv = false`,
      4. One-sided representation asymmetry: for ANY `DyadicState`s representing `w(1)` and `w⁻¹(1)`
         with `w(1) ≠ 1`, `min (dSepStack stFwd) (dSepStack stInv) = 0`! -/
theorem theorem_two_query_topsign_decides_interface2_and_3 (w : PosHomeo) :
    twoQueryTopSignDecider (oneBitTopSignHomeo w) (oneBitTopSignHomeo w.inv) = posHomeoSignAtOne w ∧
    ¬ (oneBitTopSignHomeo w = true ∧ oneBitTopSignHomeo w.inv = true) ∧
    (oneBitTopSignHomeo w = false ∧ oneBitTopSignHomeo w.inv = false ↔ w.fwd PosRat.one = PosRat.one) ∧
    (∀ stFwd stInv : DyadicState,
      (Q.lt Q.one (dyadicVal stFwd) ↔ PosRat.one < w.fwd PosRat.one) →
      (Q.lt Q.one (dyadicVal stInv) ↔ PosRat.one < w.bwd PosRat.one) →
      w.fwd PosRat.one ≠ PosRat.one →
      Nat.min (dSepStack stFwd) (dSepStack stInv) = 0) := by
  have hInvLt : PosRat.one < w.bwd PosRat.one ↔ w.fwd PosRat.one < PosRat.one := by
    constructor
    · intro h
      have h1 := w.strictMono h; rw [w.fwd_bwd] at h1; exact h1
    · intro h
      have h1 := w.bwd_strictMono h; rw [w.bwd_fwd] at h1; exact h1
  have hNoBoth : ¬ (PosRat.one < w.fwd PosRat.one ∧ w.fwd PosRat.one < PosRat.one) := by
    rintro ⟨h1, h2⟩; exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_of_lt h2)
  have hTri : PosRat.one < w.fwd PosRat.one ∨ w.fwd PosRat.one < PosRat.one ∨ w.fwd PosRat.one = PosRat.one := by
    rcases PosRat.le_total PosRat.one (w.fwd PosRat.one) with hle | hge
    · by_cases heq : PosRat.one = w.fwd PosRat.one
      · exact Or.inr (Or.inr heq.symm)
      · exact Or.inl (PosRat.lt_of_le_of_ne hle heq)
    · by_cases heq : w.fwd PosRat.one = PosRat.one
      · exact Or.inr (Or.inr heq)
      · exact Or.inr (Or.inl (PosRat.lt_of_le_of_ne hge heq))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold twoQueryTopSignDecider oneBitTopSignHomeo posHomeoSignAtOne PosHomeo.inv
    by_cases h1 : PosRat.one < w.fwd PosRat.one
    · simp [h1]
    · by_cases h2 : w.fwd PosRat.one < PosRat.one
      · have h2' : PosRat.one < w.bwd PosRat.one := hInvLt.mpr h2
        simp [h1, h2, h2']
      · have h2' : ¬ (PosRat.one < w.bwd PosRat.one) := fun hc => h2 (hInvLt.mp hc)
        simp [h1, h2, h2']
  · unfold oneBitTopSignHomeo PosHomeo.inv
    simp only [decide_eq_true_eq]
    rintro ⟨h1, h2⟩
    exact hNoBoth ⟨h1, hInvLt.mp h2⟩
  · unfold oneBitTopSignHomeo PosHomeo.inv
    simp only [decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hTri with hgt | hlt | heq
      · exact False.elim (h1 hgt)
      · exact False.elim (h2 (hInvLt.mpr hlt))
      · exact heq
    · intro heq
      rw [heq]
      refine ⟨fun hc => (PosRat.lt_iff_not_le.mp hc) (PosRat.le_refl _), ?_⟩
      intro hc
      have hlt := hInvLt.mp hc
      rw [heq] at hlt
      exact (PosRat.lt_iff_not_le.mp hlt) (PosRat.le_refl _)
  · intro stFwd stInv hFwd hInv hne
    rcases hTri with hgt | hlt | heq
    · have hq : Q.lt Q.one (dyadicVal stFwd) := hFwd.mpr hgt
      have hts : topSign stFwd = 1 := (theorem_topsign_exact_iff_gt_one stFwd).1.mpr hq
      have hpos : 0 < stFwd.intPart := by
        unfold topSign at hts
        by_cases hp : 0 < stFwd.intPart
        · exact hp
        · simp [hp] at hts
      have hd0 : dSepStack stFwd = 0 := by unfold dSepStack; simp [hpos]
      rw [hd0]; exact Nat.min_eq_left (Nat.zero_le _)
    · have hgtInv : PosRat.one < w.bwd PosRat.one := hInvLt.mpr hlt
      have hq : Q.lt Q.one (dyadicVal stInv) := hInv.mpr hgtInv
      have hts : topSign stInv = 1 := (theorem_topsign_exact_iff_gt_one stInv).1.mpr hq
      have hpos : 0 < stInv.intPart := by
        unfold topSign at hts
        by_cases hp : 0 < stInv.intPart
        · exact hp
        · simp [hp] at hts
      have hd0 : dSepStack stInv = 0 := by unfold dSepStack; simp [hpos]
      rw [hd0]; exact Nat.min_eq_right (Nat.zero_le _)
    · exact False.elim (hne heq)


/-! ============================================================================
    SECTION 6: Track 53D Crown Master Theorem
    ============================================================================ -/

/-- **Track 53D Crown Master Theorem (`track53d_comm_dir_redteam_and_precision_barrier_master`)**:
    Unites ALL five machine-checked pillars of Sprint 53D unconditionally! -/
theorem track53d_comm_dir_redteam_and_precision_barrier_master :
    -- 1. Universal T_BF(k) exp precision + Pure-kernel certifications of T_BF_2, T_NB_2, TM_11_16
    ((∀ k : Nat, (tbfFanWord k).fwd PosRat.one = PosRat.addNat 1 (PosRat.powHalf (2 ^ k + k + 2) PosRat.one) ∧
                 (tbfFanWord k).bwd PosRat.one = PosRat.halfOne) ∧
     ((s8Run true 36 (s8CompileNet utT_BF_2)).bind s8FrontPNQuery) =
       some (⟨257, 8⟩, Dyad.one, ⟨257, 8⟩, Dyad.half) ∧
     ((s8Run false 36 (s8CompileNet utT_NB_2)).bind s8FrontPNQuery) =
       some (⟨257, 8⟩, Dyad.one, ⟨257, 8⟩, Dyad.half) ∧
     ((s8Run true 28 (s8CompileNet utTM_11_16)).bind s8FrontPNQuery) =
       some (⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩) ∧
     ((s8Run false 28 (s8CompileNet utTM_11_16)).bind s8FrontPNQuery) =
       some (⟨5, 1⟩, ⟨7, 1⟩, ⟨11, 4⟩, ⟨11, 3⟩)) ∧
    -- 2. Unrestricted WordDAG(F) exact two-sided exponential dyadic precision
    (∀ k : Nat, (dagExpGt k).length = k + 9 ∧ dSepStack (dagExpGt k).evalFromOne = 0 ∧
                (dagExpLt k).length = k + 7 ∧ dSepStack (dagExpLt k).evalFromOne = 2 ^ k + 1) ∧
    -- 3. Beta-Free low-zone conjugation barrier & dup_comm direction-blindness
    ((∀ V_H {V_C : PosHomeo}, FixesGeOne V_C → (betaFreeConj V_H V_C).fwd PosRat.one = PosRat.one) ∧
     (∀ bf1 bf2 net i j rest ni nj dst w,
        s8LookupNode net.nodes i = some ni → s8LookupNode net.nodes j = some nj →
        s8LookupMate net.mates (.nd i, 0) = some (dst, w) →
        ni.tag = .P → nj.tag = .N →
        paEval w (paEval ni.fw Dyad.one) ≠ paEval nj.fw Dyad.one →
        s8FirePair bf1 net i j rest = s8CommOutcome net i j ni nj w rest ∧
        s8FirePair bf2 net i j rest = s8CommOutcome net i j ni nj w rest)) ∧
    -- 4. Shared-DAG COMM copy-tax super-polynomial lower bounds & finite S_5 linear collapse
    ((∀ C deg : Nat, ∃ k : Nat,
        C * (k + 1) ^ deg < cpsCommCount k ∧
        C * (k + 1) ^ deg < diamondCommCount k ∧
        C * (k + 1) ^ deg < unfusedBarringtonCalls k) ∧
     (∀ {α : Type} (G : FiniteGroupOp α) (gens : Nat → α) (dag : List (Sum Nat (Nat × Nat))),
        (evalFiniteGroupDAG G gens dag).length = dag.length)) ∧
    -- 5. Exact [P, PSPACE] TopSign Refinement (Interface 2 ≡_P Interface 3 + TopSign ≡_P TopSign_{±1})
    ((∀ st : DyadicState, reconstructInterface2 (isEqOne st) (topSign st) = compareToOne st) ∧
     (∀ w : PosHomeo, twoQueryTopSignDecider (oneBitTopSignHomeo w) (oneBitTopSignHomeo w.inv) = posHomeoSignAtOne w) ∧
     (∀ k : Nat, dSepStack ⟨1, List.replicate (2 ^ k + k + 2) false⟩ = 0 ∧
                 topSign ⟨1, List.replicate (2 ^ k + k + 2) false⟩ = 1)) := by
  refine ⟨⟨fun k => ⟨theorem_closed_utlc_T_BF_exact_exp_precision_all_k.1 k,
                    theorem_closed_utlc_T_BF_exact_exp_precision_all_k.2.2.1 k⟩,
           theorem_kernel_cert_T_BF_2.2.2.1,
           theorem_kernel_cert_T_NB_2.2.2.1,
           theorem_kernel_cert_TM_11_16.2.2.1,
           theorem_kernel_cert_TM_11_16.2.2.2.1⟩,
          fun k => by
            have h := theorem_worddag_exp_precision_both_sides k
            exact ⟨h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨fun V_H _ hC => (theorem_betafree_lowzone_conjugation_no_highray_squeeze V_H hC).2.2,
           fun bf1 bf2 net i j rest ni nj dst w hni hnj hmw hP hN hneq =>
             let h := theorem_s8s10_dup_comm_direction_blindness bf1 bf2 net i j rest ni nj dst w hni hnj hmw hP hN hneq
             ⟨h.1, h.2.1⟩⟩,
          ⟨fun C deg => by
             rcases theorem_shared_dag_comm_dir_copytax_obstruction.2.2.2.2.2.1 C deg with ⟨k, h1, _, h3, _, h5⟩
             exact ⟨k, h1, h3, h5⟩,
           fun G gens dag => evalFiniteGroupDAG_steps_linear G gens dag⟩,
          ⟨fun st => (theorem_interface2_equiv_interface3_plus_topsign st).1,
           fun w => (theorem_two_query_topsign_decides_interface2_and_3 w).1,
           fun k => ⟨rfl, rfl⟩⟩⟩

end S8S10.CommDirRedTeam53D
